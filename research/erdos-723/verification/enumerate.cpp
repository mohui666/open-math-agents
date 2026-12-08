// Count all A2 completions with the nineteen support labels fixed.
// The 37 triples are unordered. No symmetry reduction or SAT solver is used.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

class ExactCover {
    struct Node {
        int left, right, above, below, column;
    };
    std::vector<Node> nodes;
    std::vector<int> columnSize;

    void cover(int column) {
        nodes[nodes[column].left].right = nodes[column].right;
        nodes[nodes[column].right].left = nodes[column].left;
        for (int row = nodes[column].below; row != column; row = nodes[row].below) {
            for (int j = nodes[row].right; j != row; j = nodes[j].right) {
                nodes[nodes[j].above].below = nodes[j].below;
                nodes[nodes[j].below].above = nodes[j].above;
                --columnSize[nodes[j].column];
            }
        }
    }

    void uncover(int column) {
        for (int row = nodes[column].above; row != column; row = nodes[row].above) {
            for (int j = nodes[row].left; j != row; j = nodes[j].left) {
                ++columnSize[nodes[j].column];
                nodes[nodes[j].above].below = j;
                nodes[nodes[j].below].above = j;
            }
        }
        nodes[nodes[column].left].right = column;
        nodes[nodes[column].right].left = column;
    }

public:
    explicit ExactCover(int columns) : nodes(columns + 1), columnSize(columns + 1) {
        for (int i = 0; i <= columns; ++i) {
            nodes[i] = {(i + columns) % (columns + 1), (i + 1) % (columns + 1), i, i, i};
        }
    }

    void addTriangle(std::array<int, 3> edges) {
        int first = static_cast<int>(nodes.size());
        for (int i = 0; i < 3; ++i) {
            int col = edges[i];
            int above = nodes[col].above;
            int index = first + i;
            nodes.push_back({first + (i + 2) % 3, first + (i + 1) % 3, above, col, col});
            nodes[above].below = index;
            nodes[col].above = index;
            ++columnSize[col];
        }
    }

    uint64_t count() {
        int edge = nodes[0].right;
        if (edge == 0) return 1;
        // Every completion contains exactly one candidate covering this edge.
        for (int col = nodes[edge].right; col != 0; col = nodes[col].right) {
            if (columnSize[col] < columnSize[edge]) edge = col;
        }
        if (columnSize[edge] == 0) return 0;
        uint64_t total = 0;
        cover(edge);
        for (int row = nodes[edge].below; row != edge; row = nodes[row].below) {
            for (int j = nodes[row].right; j != row; j = nodes[j].right) cover(nodes[j].column);
            total += count();
            for (int j = nodes[row].left; j != row; j = nodes[j].left) uncover(nodes[j].column);
        }
        uncover(edge);
        return total;
    }
};

uint64_t countChart(const std::string& path) {
    std::ifstream input(path);
    std::array<int, 19> masks{};
    std::string row;
    for (int i = 0; i < 6; ++i) {
        if (!std::getline(input, row) || row.size() < 19) throw std::runtime_error(path);
        for (int p = 0; p < 19; ++p) {
            if (row[p] == '1') masks[p] |= 1 << i;
            else if (row[p] != '0') throw std::runtime_error("invalid chart entry");
        }
    }
    int edge[19][19] = {};
    int edges = 0;
    for (int p = 0; p < 19; ++p) for (int q = p + 1; q < 19; ++q) {
        if ((masks[p] & masks[q]) == 0) edge[p][q] = ++edges;
    }
    if (edges != 111) throw std::runtime_error("expected 111 uncovered pairs");
    ExactCover instance(edges);
    for (int p = 0; p < 19; ++p) for (int q = p + 1; q < 19; ++q) {
        for (int r = q + 1; r < 19; ++r) {
            if (edge[p][q] && edge[p][r] && edge[q][r])
                instance.addTriangle({edge[p][q], edge[p][r], edge[q][r]});
        }
    }
    return instance.count();
}

int main(int argc, char** argv) {
    try {
        if (argc != 2) throw std::runtime_error("usage: enumerate WEIGHT19_DIRECTORY");
        std::cout << "paper\tlabelled_A2\n";
        for (int paper = 1; paper <= 66; ++paper) {
            auto path = std::string(argv[1]) + "/a2/initial/" + std::to_string(paper) + ".initial";
            std::cout << paper << '\t' << countChart(path) << std::endl;
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
