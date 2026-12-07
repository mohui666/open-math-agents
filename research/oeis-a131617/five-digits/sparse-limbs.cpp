#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <string>

using Big = mpz_class;
using Word = std::uint64_t;
constexpr int width = 720, nlimbs = width / 6;
constexpr unsigned radix = 1000000;
struct Factor {
    int shift;
    std::array<unsigned, nlimbs> digits;
};
std::array<std::array<Factor, 10>, width> factors;
std::array<signed char, radix> table;
std::array<int, 92> threshold;
std::array<Word, 6> nodes{};
int weight;

void initialize(const char *file) {
    std::ifstream input(file);
    for (auto &x : threshold)
        if (!(input >> x) || x < 2 || x >= width)
            throw std::runtime_error("invalid cutoffs");
    table.fill(-1);
    for (unsigned d = 0; d < radix; ++d) {
        unsigned z = d;
        for (int i = 0; i < 6; ++i, z /= 10)
            if (z % 10 == 5) {
                table[d] = i;
                break;
            }
    }
    Big M, B = 1, F = 3;
    mpz_ui_pow_ui(M.get_mpz_t(), 10, width);
    for (int j = 0; j < width; ++j) {
        int start = j < 2 ? 0 : (j + 1) / 6;
        if (j >= 2 && (j + 1) % 6 == 0)
            B *= radix;
        Big prod = 1;
        for (int a = 1; a <= 9; ++a) {
            prod = prod * F % M;
            Big d = prod - 1;
            if (d % B != 0)
                throw std::runtime_error("period failure");
            d /= B;
            auto &f = factors[j][a];
            f.shift = start;
            for (auto &x : f.digits)
                x = mpz_tdiv_q_ui(d.get_mpz_t(), d.get_mpz_t(), radix);
            if (d != 0)
                throw std::runtime_error("factor overflow");
        }
        mpz_powm_ui(F.get_mpz_t(), F.get_mpz_t(), 10, M.get_mpz_t());
    }
}

// Cache the consecutive low limbs of the prefix power. A child requests only the limbs it reads.
struct Prefix {
    Prefix *previous;
    const Factor *factor;
    std::array<unsigned, nlimbs> digits;
    int filled = 0;
    Word carry = 0;
    void ensure(int n) {
        if (filled >= n)
            return;
        previous->ensure(n);
        int shift = factor->shift;
        if (filled < shift) {
            int stop = std::min(n, shift);
            std::copy(previous->digits.begin() + filled, previous->digits.begin() + stop,
                      digits.begin() + filled);
            filled = stop;
        }
        for (; filled < n; ++filled) {
            int k = filled - shift;
            Word sum = previous->digits[filled] + carry;
            for (int i = 0; i <= k; ++i)
                sum += static_cast<Word>(previous->digits[i]) * factor->digits[k - i];
            carry = sum / radix;
            digits[filled] = static_cast<unsigned>(sum - carry * radix);
        }
    }
    int first(int lower) {
        for (int i = lower; i < nlimbs; ++i) {
            ensure(i + 1);
            int d = table[digits[i]];
            if (d >= 0)
                return 6 * i + d;
        }
        return -1;
    }
};

// Every position below this factor is inherited. Stop at the first changed limb containing five.
bool leaf(Prefix &parent, const Factor &f) {
    Word carry = 0;
    for (int i = f.shift; i < nlimbs; ++i) {
        parent.ensure(i + 1);
        int k = i - f.shift;
        Word sum = parent.digits[i] + carry;
        for (int j = 0; j <= k; ++j)
            sum += static_cast<Word>(parent.digits[j]) * f.digits[k - j];
        carry = sum / radix;
        if (table[sum - carry * radix] >= 0)
            return true;
    }
    return false;
}

// Higher-position extensions preserve the existing witness and can be omitted from this subtree.
void visit(Prefix &parent, int small, int last, int depth, int limit) {
    for (int j = last + 1; j < limit; ++j)
        for (int a = 1; a <= 9; ++a) {
            ++nodes[depth + 1];
            const auto &f = factors[j][a];
            if (depth + 1 == weight) {
                if (!leaf(parent, f))
                    throw std::runtime_error("no terminal witness");
                continue;
            }
            int nextSmall = small > 91 || j >= 2 ? 92 : std::min(92, small + a * (j == 0 ? 1 : 10));
            Prefix child;
            child.previous = &parent;
            child.factor = &f;
            int pos = child.first(f.shift);
            if (pos < 0 && nextSmall > 91)
                throw std::runtime_error("no intermediate witness");
            int bound = pos < 0 ? threshold[nextSmall] : std::max(pos, 2);
            if (nextSmall <= 91)
                bound = std::min(bound, threshold[nextSmall]);
            visit(child, nextSmall, j, depth + 1, bound);
        }
}
int main(int argc, char **argv) {
    if (argc != 5)
        return 2;
    weight = std::stoi(argv[1]);
    int begin = std::stoi(argv[2]), end = std::stoi(argv[3]);
    if ((weight != 4 && weight != 5) || begin < 0 || begin >= end)
        return 2;
    initialize(argv[4]);
    if (end > threshold[0])
        return 2;
    Prefix root;
    root.digits.fill(0);
    root.digits[0] = 1;
    root.filled = nlimbs;
    for (int j = begin; j < end && j < threshold[0]; ++j) {
        for (int a = 1; a <= 9; ++a) {
            ++nodes[1];
            const auto &f = factors[j][a];
            Prefix child;
            child.previous = &root;
            child.factor = &f;
            int small = j >= 2 ? 92 : a * (j == 0 ? 1 : 10), pos = child.first(f.shift);
            if (pos < 0 && small > 91)
                throw std::runtime_error("no first witness");
            int bound = pos < 0 ? threshold[small] : std::max(pos, 2);
            if (small <= 91)
                bound = std::min(bound, threshold[small]);
            visit(child, small, j, 1, bound);
        }
        std::cout << "position " << j << " cumulative " << nodes[weight] << std::endl;
    }
    std::cout << "PASS " << weight << " " << begin << " " << end;
    for (int d = 1; d <= weight; ++d)
        std::cout << " " << nodes[d];
    std::cout << std::endl;
}
