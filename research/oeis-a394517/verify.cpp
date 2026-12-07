// Replay two policies for "The Snake and the Hunter", OEIS A394517.
// C++17, standard library only. Input files contain ASCII choices starting at '0'.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <iterator>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {
using Mask = std::uint64_t;
using Edge = std::pair<int, int>;
constexpr int width = 7;
constexpr int cells = width * width;

Mask bit(int vertex) { return Mask{1} << vertex; }

struct Move {
    int next;
    int other;
};

struct Region {
    Mask free;
    int size;
};

struct Board {
    std::array<std::vector<int>, cells> neighbors;
    std::array<Mask, cells> incident{};
    Mask row_image[8][width][128]{};
    std::vector<Edge> openings;
    std::set<Edge> representatives;

    Board() {
        for (int u = 0; u < cells; ++u) {
            for (int v = 0; v < cells; ++v) {
                if (std::abs(u / width - v / width) + std::abs(u % width - v % width) == 1) {
                    neighbors[u].push_back(v);
                    incident[u] |= bit(v);
                    if (u < v) openings.emplace_back(u, v);
                }
            }
        }
        for (auto [u, v] : openings) {
            Edge best{u, v};
            for (int s = 0; s < 8; ++s) {
                int a = transform(u, s), b = transform(v, s);
                best = std::min(best, Edge{std::min(a, b), std::max(a, b)});
            }
            representatives.insert(best);
        }
        if (openings.size() != 84 || representatives.size() != 12)
            throw std::logic_error("unexpected number of openings");
        for (int s = 0; s < 8; ++s)
            for (int row = 0; row < width; ++row)
                for (unsigned m = 0; m < 128; ++m)
                    for (int col = 0; col < width; ++col)
                        if (m & (1u << col))
                            row_image[s][row][m] |= bit(transform(row * width + col, s));
    }

    static int transform(int vertex, int symmetry) {
        if (vertex == cells) return cells;
        int r = vertex / width, c = vertex % width;
        if (symmetry >= 4) std::swap(r, c);
        if (symmetry % 4 >= 2) r = width - 1 - r;
        if (symmetry % 2) c = width - 1 - c;
        return r * width + c;
    }

    // The two endpoints seed the queue. All subsequently enqueued cells are free.
    Region reachable(Mask used, int a, int b) const {
        Mask free = 0;
        std::array<int, cells + 2> queue{};
        int head = 0, tail = 2;
        queue[0] = a;
        queue[1] = b;
        while (head < tail) {
            for (int v : neighbors[queue[head++]]) {
                if ((used & bit(v)) == 0) {
                    used |= bit(v);
                    free |= bit(v);
                    queue[tail++] = v;
                }
            }
        }
        return {free, tail - 2};
    }

    Mask key(Mask free, int a, int b) const {
        if (!(free & incident[a])) a = cells;
        if (!(free & incident[b])) b = cells;
        // Minimize the pair of endpoint labels, then the image of the free mask.
        // The search depth is held separately in the replay table.
        Edge best{cells, cells};
        Mask smallest = ~Mask{0};
        for (int s = 0; s < 8; ++s) {
            int x = transform(a, s), y = transform(b, s);
            Edge ends{std::min(x, y), std::max(x, y)};
            if (ends > best) continue;
            if (ends < best) { best = ends; smallest = ~Mask{0}; }
            Mask image = 0, rest = free;
            for (int row = 0; row < width; ++row) {
                image |= row_image[s][row][rest & 127];
                rest >>= width;
            }
            smallest = std::min(smallest, image);
        }
        return smallest | (Mask(best.first) << 49) | (Mask(best.second) << 55);
    }
};

class Replay {
    const Board& board;
    const bool lower;
    const int target;
    const std::string policy;
    std::size_t cursor = 0;
    std::array<std::unordered_set<Mask>, cells> checked;
    std::size_t positions = 0;


    // Both strategies use the threshold recurrence from 24 edges onward.
    // A table slot holds the complete continuation key and the Boolean result.
    static constexpr int frontier = 24;
    static constexpr unsigned slots_per_length = 1u << 18;
    std::vector<std::vector<Mask>> tail_cache;
    std::size_t tail_calls = 0;

    bool survives(Mask used, int a, int b, int length) {
        ++tail_calls;
        if (length >= target) return true;
        if (!((board.incident[a] | board.incident[b]) & ~used)) return false;
        if (length+1 == target) return true;
        Region region = board.reachable(used, a, b);
        if (length + region.size < target) return false;
        Mask key = board.key(region.free, a, b);
        Mask mixed = (key ^ (key >> 33)) * 0xff51afd7ed558ccdULL;
        auto& slot = tail_cache[length-frontier][(mixed ^ (mixed >> 29)) & (slots_per_length-1)];
        if ((slot >> 1) == key) return slot & 1;
        bool snake = length % 2 == 0, result = !snake;
        for (int endpoint : {a, b}) {
            for (int v : board.neighbors[endpoint]) {
                if (!(used & bit(v)) && survives(used | bit(v), v, endpoint == a ? b : a, length+1) == snake) {
                    result = snake;
                    break;
                }
            }
            if (result == snake) break;
        }
        slot = (key << 1) | Mask(result);
        return result;
    }

    static std::string read(const char* file) {
        std::ifstream input(file, std::ios::binary);
        if (!input) throw std::runtime_error("could not open policy file");
        return std::string(std::istreambuf_iterator<char>(input), {});
    }

    void follow(Mask used, int a, int b, int length) {
        if (length >= target) {
            if (!lower) throw std::runtime_error("upper policy allowed the target");
            return;
        }
        if (length == frontier) {
            if (survives(used, a, b, length) != lower)
                throw std::runtime_error("policy reached a suffix with the wrong minimax value");
            return;
        }
        if (a > b) std::swap(a, b);
        std::array<Move, 8> moves{};
        int count = 0;
        for (int endpoint : {a, b}) {
            for (int v : board.neighbors[endpoint]) {
                if ((used & bit(v)) == 0)
                    moves[count++] = {v, endpoint == a ? b : a};
            }
        }
        if (count == 0) {
            if (lower) throw std::runtime_error("lower policy became trapped too early");
            return;
        }
        auto region = board.reachable(used, a, b);
        if (!lower && length + region.size < target) return;
        if (!checked[length].insert(board.key(region.free, a, b)).second) return;
        ++positions;

        bool snake_turn = length % 2 == 0;
        int first = 0, last = count;
        if (snake_turn == lower && count > 1) {
            if (cursor == policy.size()) throw std::runtime_error("incomplete policy");
            first = policy[cursor++] - '0';
            if (first < 0 || first >= count) throw std::runtime_error("illegal policy choice");
            last = first + 1;
        }
        for (int j = first; j < last; ++j) {
            auto move = moves[j];
            follow(used | bit(move.next), move.next, move.other, length + 1);
        }
    }

public:
    Replay(const Board& board, bool lower, const char* file)
        : board(board), lower(lower), target(lower ? 38 : 39), policy(read(file)) {
        tail_cache.resize(target-frontier, std::vector<Mask>(slots_per_length));
    }

    void verify() {
        if (lower) {
            follow(bit(0) | bit(1), 0, 1, 1);
        } else {
            for (auto [a, b] : board.representatives)
                follow(bit(a) | bit(b), a, b, 1);
        }
        if (cursor != policy.size()) throw std::runtime_error("unused policy choices");
        std::cout << (lower ? "lower" : "upper") << " threshold " << target
                  << ", suffix calls " << tail_calls << ", positions " << positions << ", choices " << cursor << '\n';
    }
};
} // namespace

int main(int argc, char** argv) {
    if (argc != 3 || (std::string(argv[1]) != "lower" && std::string(argv[1]) != "upper")) {
        std::cerr << "Usage: verify {lower|upper} POLICY\n";
        return 2;
    }
    try {
        Board board;
        Replay(board, std::string(argv[1]) == "lower", argv[2]).verify();
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
