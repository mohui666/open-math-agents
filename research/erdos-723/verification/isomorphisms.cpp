// Check the explicit permutations in Bright's A2 archive (Zenodo 4310317).
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using Matrix = std::array<uint32_t, 43>;
struct MatrixHash {
    size_t operator()(const Matrix& matrix) const {
        size_t hash = 0;
        for (uint32_t row : matrix) hash = hash * 16777619u ^ row;
        return hash;
    }
};

std::vector<int> parse(const std::string& line, size_t offset) {
    std::vector<int> values;
    auto cursor = line.data() + offset, end = line.data() + line.size();
    while (cursor != end) {
        if (*cursor == ' ' || *cursor == '\r' || *cursor == '\t') { ++cursor; continue; }
        int n;
        auto p = std::from_chars(cursor, end, n);
        if (p.ec != std::errc{}) throw std::runtime_error("invalid integer");
        values.push_back(n);
        cursor = p.ptr;
    }
    return values;
}

Matrix permute(const std::string& matrixLine, const std::string& labelLine) {
    if (matrixLine.empty() || matrixLine[0] != 'a') throw std::runtime_error("missing record header");
    auto ids = parse(matrixLine, 1);
    auto labels = parse(labelLine, 0);
    if (ids.empty() || ids.back() != 0 || labels.size() != 62)
        throw std::runtime_error("incomplete record or permutation");
    ids.pop_back();
    std::array<bool, 62> used{};
    std::array<int, 19> newColumn{};
    for (int i = 0; i < 62; ++i) {
        int label = labels[i];
        if (label < 0 || label >= 62 || used[label] || ((i < 43) != (label < 43)))
            throw std::runtime_error("invalid permutation");
        used[label] = true;
        if (i >= 43) newColumn[label - 43] = i - 43;
    }
    Matrix columns{}, result{};
    for (int v : ids) {
        if (v < 101 || v > 4319) throw std::runtime_error("invalid incidence variable");
        int row = (v - 1) / 100 - 1;
        int p = (v - 1) % 100;
        if (p >= 19 || (columns[row] & (1u << newColumn[p])))
            throw std::runtime_error("invalid recorded incidence");
        columns[row] |= 1u << newColumn[p];
    }
    for (int i = 0; i < 43; ++i) result[i] = columns[labels[i]];
    return result;
}

int main(int argc, char** argv) {
    try {
        if (argc != 2) throw std::runtime_error("usage: isomorphisms A2_CERTIFICATE_DIRECTORY");
        std::cout << "paper\trecorded\trejected\n";
        for (int n = 1; n <= 66; ++n) {
            std::unordered_set<Matrix, MatrixHash> known;
            std::array<size_t, 2> counts{};
            for (int kind = 0; kind < 2; ++kind) {
                std::string stem = std::string(argv[1]) + "/out/a2." + std::to_string(n) +
                    (kind ? ".rejected" : ".recorded");
                std::ifstream matrices(stem), labels(stem + ".lab");
                if (!matrices || !labels) throw std::runtime_error("missing input " + stem);
                std::string matrixLine, labelLine;
                while (std::getline(matrices, matrixLine)) {
                    if (!std::getline(labels, labelLine)) throw std::runtime_error("missing label");
                    auto canonical = permute(matrixLine, labelLine);
                    if (!kind) known.insert(canonical);
                    else if (!known.count(canonical)) throw std::runtime_error("no matching representative");
                    ++counts[kind];
                }
                if (std::getline(labels, labelLine)) throw std::runtime_error("extra label");
            }
            std::cout << n << '\t' << counts[0] << '\t' << counts[1] << '\n';
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
