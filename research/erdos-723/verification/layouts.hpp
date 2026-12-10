#pragma once
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using Mask = uint32_t;
using Rows = std::array<Mask, 6>;
using Triples = std::array<Mask, 37>;
int count(Mask mask) { return __builtin_popcount(mask); }

Rows parseHeavy(const std::string& path) {
    std::ifstream file(path);
    Rows heavy{};
    for (Mask& row : heavy) {
        std::string line;
        if (!std::getline(file, line) || line.size() < 19) throw std::runtime_error(path);
        for (int p = 0; p < 19; ++p) {
            if (line[p] == '1') row |= 1u << p;
            else if (line[p] != '0') throw std::runtime_error("invalid A1 entry");
        }
        if (count(row) != 5) throw std::runtime_error("expected five points on each heavy row");
    }
    return heavy;
}

void verifyLabels(const Rows& heavy, uint64_t key, const std::array<int, 6>& perm,
                  const std::array<int, 19>& colperm) {
    std::vector<int> masks;
    for (int m = 0; m < 64; ++m) if ((key >> m) & 1) masks.push_back(m);
    for (int i = 0; i < 6; ++i) {
        int missing = 5;
        for (int m : masks) if (m & (1 << i)) --missing;
        if (missing < 0) throw std::runtime_error("invalid key");
        masks.insert(masks.end(), missing, 1 << i);
    }
    if (masks.size() > 19) throw std::runtime_error("too many support points");
    masks.resize(19, 0);
    auto permutation = [](auto values) {
        std::sort(values.begin(), values.end());
        for (size_t i = 0; i < values.size(); ++i) if (values[i] != static_cast<int>(i)) return false;
        return true;
    };
    if (!permutation(perm) || !permutation(colperm)) throw std::runtime_error("not a permutation");
    for (int r = 0; r < 6; ++r) for (int p = 0; p < 19; ++p) {
        if (((heavy[r] >> p) & 1u) != ((masks[colperm[p]] >> perm[r]) & 1u))
            throw std::runtime_error("registry/author label mismatch");
    }
}

std::array<Mask, 19> coveredPairs(const Rows& heavy) {
    std::array<Mask, 19> covered{};
    for (Mask row : heavy) {
        for (int p = 0; p < 19; ++p) if ((row >> p) & 1) {
            Mask neighbours = row ^ (1u << p);
            if (covered[p] & neighbours) throw std::runtime_error("two shared heavy rows");
            covered[p] |= neighbours;
        }
    }
    return covered;
}

Triples readTriples(const std::string& line, std::array<Mask, 19> covered) {
    Triples rows{};
    if (line.empty() || line.front() != 'a') throw std::runtime_error("A2 record header");
    auto cursor = line.data() + 1, end = line.data() + line.size();
    bool terminated = false;
    while (cursor != end) {
        if (*cursor == ' ' || *cursor == '\t' || *cursor == '\r') { ++cursor; continue; }
        int value;
        auto parsed = std::from_chars(cursor, end, value);
        if (terminated || parsed.ec != std::errc{}) throw std::runtime_error("invalid A2 literal");
        cursor = parsed.ptr;
        if (!value) { terminated = true; continue; }
        int row = value / 100 - 7, point = value % 100 - 1;
        if (row < 0 || row >= 37 || point < 0 || point >= 19 || ((rows[row] >> point) & 1))
            throw std::runtime_error("invalid incidence in A2");
        rows[row] |= 1u << point;
    }
    if (!terminated) throw std::runtime_error("missing zero terminator");
    for (Mask triple : rows) {
        if (count(triple) != 3) throw std::runtime_error("wrong number of points on a three-secant");
        for (Mask rest = triple; rest; rest &= rest - 1) {
            int p = __builtin_ctz(rest);
            Mask neighbours = triple ^ (1u << p);
            if (covered[p] & neighbours) throw std::runtime_error("pair was already covered");
            covered[p] |= neighbours;
        }
    }
    for (int p = 0; p < 19; ++p)
        if (covered[p] != (((1u << 19) - 1) ^ (1u << p))) throw std::runtime_error("uncovered pair");
    return rows;
}
