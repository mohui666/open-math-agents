// Replay every published A2 row table and test a necessary exterior matching condition.
// Build: c++ -std=c++17 -O3 audit.cpp -o audit
#include "layouts.hpp"

bool pairRemaining(const std::array<Mask, 12>& adjacency, Mask remaining) {
    if (!remaining) return true;
    int first = __builtin_ctz(remaining);
    remaining ^= 1u << first;
    for (Mask choices = adjacency[first] & remaining; choices; choices &= choices - 1) {
        Mask partner = choices & -choices;
        if (pairRemaining(adjacency, remaining ^ partner)) return true;
    }
    return false;
}

bool exteriorMatching(Mask heavy, const Triples& triples) {
    std::array<Mask, 12> missed{}, adjacency{};
    int length = 0;
    for (Mask triple : triples) if (!(triple & heavy)) {
        if (length == 12) return false;  // Six exterior points on a heavy line, each on at most two three-secants.
        missed[length++] = triple;
    }
    if (length % 2) return false;
    for (int i = 0; i < length; ++i) for (int j = i + 1; j < length; ++j) {
        if (!(missed[i] & missed[j])) {
            adjacency[i] |= 1u << j;
            adjacency[j] |= 1u << i;
        }
    }
    return pairRemaining(adjacency, (1u << length) - 1);
}

using LineMask = uint64_t;

// A choice consists of a pair of three-secants assigned to one five-secant.
// The same pair cannot meet on a second five-secant.
struct SimultaneousMatching {
    std::array<LineMask, 6> remaining{};
    std::array<LineMask, 37> partners{}, used{};

    bool possible() {
        int minimum = 38, heavy = 0, first = -1;
        LineMask available = 0;
        for (int h = 0; h < 6; ++h) {
            for (LineMask bits = remaining[h]; bits; bits &= bits - 1) {
                int t = __builtin_ctzll(bits);
                LineMask candidates = remaining[h] & partners[t] & ~used[t];
                int length = __builtin_popcountll(candidates);
                if (length == 0) return false;
                if (length < minimum) {
                    minimum = length;
                    heavy = h;
                    first = t;
                    available = candidates;
                }
            }
        }
        if (first < 0) return true;
        LineMask left = LineMask{1} << first;
        for (LineMask bits = available; bits; bits &= bits - 1) {
            int second = __builtin_ctzll(bits);
            LineMask right = LineMask{1} << second;
            remaining[heavy] ^= left | right;
            used[first] ^= right;
            used[second] ^= left;
            if (possible()) return true;
            used[second] ^= left;
            used[first] ^= right;
            remaining[heavy] ^= left | right;
        }
        return false;
    }
};

bool simultaneousMatching(const Rows& heavy, const Triples& triples) {
    SimultaneousMatching test;
    for (int t = 0; t < 37; ++t) {
        for (int u = 0; u < t; ++u) {
            if ((triples[t] & triples[u]) == 0) {
                test.partners[t] |= LineMask{1} << u;
                test.partners[u] |= LineMask{1} << t;
            }
        }
        for (int h = 0; h < 6; ++h)
            if ((heavy[h] & triples[t]) == 0) test.remaining[h] |= LineMask{1} << t;
    }
    return test.possible();
}

int main(int argc, char** argv) {
    try {
        if (argc != 3) throw std::runtime_error("usage: audit WEIGHT19_DIRECTORY LABELS_TSV");
        std::string root = argv[1];
        std::ifstream labels(argv[2]);
        if (!labels) throw std::runtime_error("cannot open labels");
        std::string line;
        std::getline(labels, line);
        int charts = 0, total = 0;
        std::cout << "registry\tpaper\tA2_checked\tfail_exterior_matching\textra_fail_simultaneous\n";
        while (std::getline(labels, line)) {
            std::istringstream record(line);
            int registry, paper, expected;
            std::string key;
            std::array<int, 6> perm{};
            std::array<int, 19> colperm{};
            if (!(record >> registry >> paper >> key >> expected)) throw std::runtime_error("invalid chart");
            for (int& v : perm) record >> v;
            for (int& v : colperm) record >> v;
            if (!record || registry != ++charts) throw std::runtime_error("incomplete chart labels");
            auto heavy = parseHeavy(root + "/a2/initial/" + std::to_string(paper) + ".initial");
            verifyLabels(heavy, std::stoull(key, nullptr, 16), perm, colperm);
            auto covered = coveredPairs(heavy);
            std::ifstream witnesses(root + "/main/a2s/" + std::to_string(paper) + ".complete");
            if (!witnesses) throw std::runtime_error("missing .complete file");
            int passed = 0, rejected = 0, extra = 0;
            std::string entry;
            while (std::getline(witnesses, entry)) {
                auto triples = readTriples(entry, covered);
                ++passed;
                if (std::any_of(heavy.begin(), heavy.end(), [&](Mask row) { return !exteriorMatching(row, triples); }))
                    ++rejected;
                else if (!simultaneousMatching(heavy, triples)) ++extra;
            }
            if (passed != expected) throw std::runtime_error("unexpected number of records");
            total += passed;
            std::cout << registry << '\t' << paper << '\t' << passed << '\t' << rejected << '\t' << extra << '\n';
        }
        if (charts != 66 || total != 650370) throw std::runtime_error("incomplete catalogue");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
