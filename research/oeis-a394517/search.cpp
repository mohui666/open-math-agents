// Standalone threshold minimax for the 7 by 7 Snake and Hunter. C++20.
// Runs without a policy file. The strategy checkers are separate programs.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using Mask = std::uint64_t;
using Edge = std::pair<int, int>;
constexpr int side = 7, cells = 49, inactive = cells;
constexpr Mask full = (Mask{1} << cells) - 1;
constexpr Mask bit(int v) { return Mask{1} << v; }

int take_first(Mask& m) {
    int v = std::countr_zero(m);
    m &= m - 1;
    return v;
}

int transform(int v, int s) {
    if (v == inactive) return inactive;
    int x = v % side, y = v / side;
    if (s & 1) std::swap(x, y);
    if (s & 2) x = side - 1 - x;
    if (s & 4) y = side - 1 - y;
    return side * y + x;
}

struct Orbit {
    unsigned number = 0;
    Mask symmetries = 0;
};

class Search {
    int target;
    Mask left = 0, right = 0, black = 0;
    std::array<Mask, cells + 1> adjacent{};
    Mask transformed[8][side][128]{};
    Orbit orbits[cells + 1][cells + 1]{};
    std::vector<Mask> table;
    std::set<Edge> openings;

    Mask spread(Mask v) const {
        return ((v & ~left) >> 1) | ((v & ~right) << 1) | (v >> side) | (v << side);
    }

    Mask reachable(Mask free, Mask seed) const {
        for (;;) {
            Mask next = seed | (spread(seed) & free);
            if (next == seed) return seed;
            seed = next;
        }
    }

    Mask vertices_with_two_neighbors(Mask v) const {
        Mask l = (v & ~left) >> 1, r = (v & ~right) << 1;
        Mask up = v >> side, down = v << side;
        return (l & r) | (up & down) | ((l | r) & (up | down));
    }

    Mask key(Mask free, int a, int b, int used_count) const {
        auto orbit = orbits[a][b];
        Mask best = full;
        while (orbit.symmetries) {
            int s = take_first(orbit.symmetries);
            Mask image = 0, rest = free;
            for (int row = 0; row < side; ++row) {
                image |= transformed[s][row][rest & 127];
                rest >>= side;
            }
            best = std::min(image, best);
        }
        return best | (Mask{orbit.number} << 49) | (Mask(used_count) << 57);
    }

    std::size_t slot(Mask k) const {
        k = (k ^ (k >> 30)) * 0xbf58476d1ce4e5b9ULL;
        k = (k ^ (k >> 27)) * 0x94d049bb133111ebULL;
        return (k ^ (k >> 31)) & (table.size() - 1);
    }

    // Move ordering changes runtime only. Favor mobility for the maximizing player.
    int priority(Mask free, int a, int b) const {
        Mask tips = (bit(a) | bit(b)) & full;
        int leaves = std::popcount(free & ~vertices_with_two_neighbors(free | tips));
        int da = std::popcount(adjacent[a] & free), db = std::popcount(adjacent[b] & free);
        int boundary = (a == inactive ? 0 : 4 - std::popcount(adjacent[a]))
                     + (b == inactive ? 0 : 4 - std::popcount(adjacent[b]));
        return -12 * leaves + 5 * ((da != 0) + (db != 0)) + 4 * boundary + da + db;
    }

    bool solve(Mask free, int a, int b, int used_count) {
        if (used_count - 1 >= target) return true;
        Mask from_a = adjacent[a] & free, from_b = adjacent[b] & free;
        if (!(from_a | from_b)) return false;
        if (!from_a) a = inactive;
        if (!from_b) b = inactive;
        free = reachable(free, from_a | from_b);
        int spare = used_count - 1 + std::popcount(free) - target;
        if (spare < 0) return false;

        // Each extension can consume at most one vertex of degree at most one.
        Mask tips = (bit(a) | bit(b)) & full;
        Mask leaves = free & ~vertices_with_two_neighbors(free | tips);
        if (std::popcount(leaves) > spare + std::popcount(tips)) return false;
        // An extension alternates colors, beginning opposite its original endpoint.
        int balance = 2 * std::popcount(free & black) - std::popcount(free);
        if (balance > spare + std::popcount(tips & ~black) ||
            -balance > spare + std::popcount(tips & black)) return false;

        Mask k = key(free, a, b, used_count);
        auto i = slot(k);
        if ((table[i] >> 1) == k) return table[i] & 1;
        struct Move { int next, other, order; };
        std::array<Move, 8> moves{};
        int count = 0;
        auto add = [&](Mask options, int other) {
            while (options) {
                int v = take_first(options);
                moves[count++] = {v, other, priority(free ^ bit(v), v, other)};
            }
        };
        add(from_a, b);
        add(from_b, a);
        bool snake = (used_count % 2 == 1);
        std::sort(moves.begin(), moves.begin() + count, [snake](auto x, auto y) {
            return snake ? x.order > y.order : x.order < y.order;
        });
        bool wins = !snake;
        for (int j = 0; j < count; ++j) {
            auto m = moves[j];
            if (solve(free ^ bit(m.next), m.next, m.other, used_count + 1) == snake) {
                wins = snake;
                break;
            }
        }
        table[i] = (k << 1) | Mask(wins);
        return wins;
    }

public:
    explicit Search(int q) : target(q), table(1u << 24) {
        for (int v = 0; v < cells; ++v) {
            if (v % side == 0) left |= bit(v);
            if (v % side == side - 1) right |= bit(v);
            if ((v / side + v % side) % 2 == 0) black |= bit(v);
        }
        for (int v = 0; v < cells; ++v) adjacent[v] = spread(bit(v)) & full;
        for (int s = 0; s < 8; ++s) {
            for (int row = 0; row < side; ++row) {
                for (unsigned m = 1; m < 128; ++m) {
                    int first = row * side + std::countr_zero(m);
                    transformed[s][row][m] = transformed[s][row][m & (m - 1)] | bit(transform(first, s));
                }
            }
        }
        std::map<Edge, unsigned> numbered;
        for (int a = 0; a <= inactive; ++a) {
            for (int b = a; b <= inactive; ++b) {
                Edge best{a, b};
                Mask maps = 0;
                for (int s = 0; s < 8; ++s) {
                    int x = transform(a, s), y = transform(b, s);
                    Edge pair{std::min(x, y), std::max(x, y)};
                    if (pair < best) { best = pair; maps = 0; }
                    if (pair == best) maps |= bit(s);
                }
                auto id = numbered.emplace(best, static_cast<unsigned>(numbered.size())).first->second;
                orbits[a][b] = orbits[b][a] = {id, maps};
                if (adjacent[a] & bit(b)) openings.insert(best);
            }
        }
        if (numbered.size() > 256 || openings.size() != 12)
            throw std::logic_error("unexpected size of symmetry table");
    }

    bool run() {
        for (auto [a, b] : openings) {
            bool wins = solve(full ^ bit(a) ^ bit(b), a, b, 2);
            std::cout << a << ',' << b << "  " << (wins ? "yes" : "no") << std::endl;
            if (wins) return true;
        }
        return false;
    }
};
}

int main(int argc, char** argv) {
    if (argc != 2 || (std::string(argv[1]) != "38" && std::string(argv[1]) != "39")) {
        std::cerr << "Usage: search {38|39}\n";
        return 2;
    }
    int target = std::stoi(argv[1]);
    bool wins = Search(target).run();
    std::cout << "Snake can force " << target << " edges: " << (wins ? "yes" : "no") << '\n';
}
