// Compare both deposited lists and count each orbit under the exact A1 automorphism group.
#include "layouts.hpp"
#include <numeric>
#include <unordered_map>
using Label = std::array<int, 19>;
using Index = uint16_t;
using Layout = std::array<Index, 37>;
constexpr int tripleCount = 969;
using Action = std::array<Index, tripleCount>;

struct TripletIndex {
    std::array<std::array<int, 3>, tripleCount> points{};
    std::vector<Index> index = std::vector<Index>(1 << 19);
    std::array<uint64_t, tripleCount> weight{};

    TripletIndex() {
        int t = 0;
        for (int a = 0; a < 19; ++a) for (int b = a + 1; b < 19; ++b) {
            for (int c = b + 1; c < 19; ++c, ++t) {
                points[t] = {a,b,c};
                index[(1 << a) | (1 << b) | (1 << c)] = t;
                // Hashes only select comparisons. Every hit is checked as a full sorted layout.
                uint64_t x = (t + 1) * UINT64_C(0x9e3779b97f4a7c15);
                x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
                x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
                weight[t] = x ^ (x >> 31);
            }
        }
    }

    Layout layout(const Triples& rows) const {
        Layout result;
        std::transform(rows.begin(), rows.end(), result.begin(), [&](Mask m) { return index[m]; });
        std::sort(result.begin(), result.end());
        return result;
    }
};

using Fibres = std::array<std::vector<int>,64>;
void extendPoints(const Fibres& source, const Fibres& target, int fibre, Label& perm,
                  const TripletIndex& table, std::vector<Action>& actions) {
    while (fibre < 64 && source[fibre].empty()) ++fibre;
    if (fibre == 64) {
        Action action;
        for (int t = 0; t < tripleCount; ++t) {
            auto p = table.points[t];
            action[t] = table.index[(1 << perm[p[0]]) | (1 << perm[p[1]]) | (1 << perm[p[2]])];
        }
        actions.push_back(action);
        return;
    }
    auto choices = target[fibre];
    do {
        for (size_t j = 0; j < choices.size(); ++j) perm[source[fibre][j]] = choices[j];
        extendPoints(source, target, fibre + 1, perm, table, actions);
    } while (std::next_permutation(choices.begin(), choices.end()));
}

std::vector<Action> automorphisms(const Rows& heavy, const TripletIndex& table) {
    Fibres source;
    for (int p = 0; p < 19; ++p) {
        int mask = 0;
        for (int i = 0; i < 6; ++i) if (heavy[i] & (1u << p)) mask |= 1 << i;
        source[mask].push_back(p);
    }
    std::array<int,6> rows = {0,1,2,3,4,5};
    std::vector<Action> actions;
    do {
        Fibres target;
        bool fits = true;
        for (int m = 0; m < 64; ++m) {
            int image = 0;
            for (int i = 0; i < 6; ++i) if (m & (1 << i)) image |= 1 << rows[i];
            if (source[m].size() != source[image].size()) { fits = false; break; }
            target[m] = source[image];
        }
        Label perm;
        if (fits) extendPoints(source, target, 0, perm, table, actions);
    } while (std::next_permutation(rows.begin(), rows.end()));
    return actions;
}

void checkChart(int paper, const std::string& root, const std::string& certificates,
                const TripletIndex& table) {
    const auto id = std::to_string(paper);
    auto heavy = parseHeavy(root + "/a2/initial/" + id + ".initial");
    auto covered = coveredPairs(heavy);
    auto group = automorphisms(heavy, table);
    std::ifstream mainList(root + "/main/a2s/" + id + ".complete");
    std::ifstream records(certificates + "/out/a2." + id + ".recorded");
    if (!mainList || !records) throw std::runtime_error("missing chart data for " + id);
    std::string prefix = "a ";
    for (int i = 0; i < 6; ++i) for (int p = 0; p < 19; ++p)
        if (heavy[i] & (1u << p)) prefix += std::to_string(101 + 100*i + p) + " ";
    std::vector<Layout> main;
    std::unordered_multimap<uint64_t,size_t> lookup;
    std::string line;
    while (std::getline(mainList, line)) {
        auto layout = table.layout(readTriples(line, covered));
        uint64_t hash = 0;
        for (auto t : layout) hash += table.weight[t];
        lookup.emplace(hash, main.size());
        main.push_back(layout);
    }
    std::vector<bool> seen(main.size());
    size_t count = 0;
    uint64_t total = 0;
    while (std::getline(records, line)) {
        if (std::count(line.begin(), line.end(), ' ') != 142) continue;
        if (line.compare(0, prefix.size(), prefix) != 0) throw std::runtime_error("wrong A1 prefix");
        auto layout = table.layout(readTriples("a " + line.substr(prefix.size()), covered));
        size_t match = main.size(), hits = 0;
        for (const auto& action : group) {
            uint64_t hash = 0;
            for (Index t : layout) hash += table.weight[action[t]];
            auto range = lookup.equal_range(hash);
            if (range.first == range.second) continue;
            Layout transformed;
            std::transform(layout.begin(), layout.end(), transformed.begin(), [&](Index t) { return action[t]; });
            std::sort(transformed.begin(), transformed.end());
            for (auto it = range.first; it != range.second; ++it) {
                if (main[it->second] != transformed) continue;
                if (match != main.size() && match != it->second) throw std::runtime_error("duplicate main orbit");
                match = it->second;
                ++hits;
            }
        }
        if (!hits || group.size() % hits || seen[match]) throw std::runtime_error("unmatched or repeated orbit");
        seen[match] = true;
        ++count;
        // Maps to one fixed representative form a coset of its stabilizer.
        total += group.size() / hits;
    }
    if (count != main.size()) throw std::runtime_error("unmatched main record");
    std::cout << paper << '\t' << group.size() << '\t' << count << '\t' << total << std::endl;
}

int main(int argc, char** argv) {
    try {
        if (argc != 3) throw std::runtime_error("usage: orbits WEIGHT19_DIRECTORY A2_CERTIFICATE_DIRECTORY");
        const TripletIndex table;
        std::cout << "paper\tautomorphisms\tA2_orbits\tlabelled_A2\n";
        for (int n = 1; n <= 66; ++n) checkChart(n, argv[1], argv[2], table);
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
