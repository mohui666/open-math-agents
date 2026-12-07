#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <stdexcept>
#include <vector>

using Z = mpz_class;
// Every root and finite count is evaluated modulo this many decimal places.
constexpr int W = 310;
std::array<Z, W + 4> ten;
Z modulus;

int firstFive(const Z &x) {
    char s[2 * W + 16];
    mpz_get_str(s, 10, x.get_mpz_t());
    int n = static_cast<int>(std::strlen(s));
    for (int p = 0; p < n; ++p)
        if (s[n - 1 - p] == '5')
            return p;
    return -1;
}
Z residuePower(const Z &b, const Z &e, const Z &m) {
    Z x;
    mpz_powm(x.get_mpz_t(), b.get_mpz_t(), e.get_mpz_t(), m.get_mpz_t());
    return x;
}
struct Powers {
    std::vector<std::array<Z, 256>> digits;
    Powers(Z base, unsigned upper) {
        while (upper) {
            digits.emplace_back();
            auto &v = digits.back();
            v[0] = 1;
            for (unsigned i = 1; i < 256; ++i)
                v[i] = v[i - 1] * base % modulus;
            base = v.back() * base % modulus;
            upper >>= 8;
        }
    }
    Z at(unsigned exponent) const {
        Z result = 1;
        unsigned i = 0;
        while (exponent) {
            unsigned v = exponent & 255;
            if (v)
                result = result * digits[i][v] % modulus;
            exponent >>= 8;
            ++i;
        }
        return result;
    }
};
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    const unsigned lower = std::stoul(argv[1]), upper = std::stoul(argv[2]);
    if (lower == 0 || upper < lower || upper > 1000000000)
        return 2;
    ten[0] = 1;
    for (unsigned i = 1; i < ten.size(); ++i)
        ten[i] = 10 * ten[i - 1];
    modulus = ten[W];
    Z three = 3, phi = 4 * ten[W - 1];
    std::vector<std::vector<unsigned>> pending(W);
    Z y = residuePower(3, Z(lower), modulus);
    Z C = residuePower(3, ten[W + 2], ten[W + 3] * modulus) / ten[W + 3];
    unsigned long long pairs = 0, shortCases = 0;
    int maxCut = 0, maxRoot = 0;
    // First bound the padding widths that require a separate calculation.
    for (unsigned a = lower; a <= upper; ++a) {
        int p = firstFive(y), cut;
        if (p >= 0)
            cut = std::max(2, p);
        else {
            if (a > 91)
                throw std::runtime_error("missing base power above 91 at " + std::to_string(a));
            Z complete;
            mpz_ui_pow_ui(complete.get_mpz_t(), 3, a);
            if (complete != y)
                throw std::runtime_error("small power mismatch");
            int h = firstFive(complete * a * C % modulus);
            if (h < 0)
                throw std::runtime_error("missing stable multiplier");
            cut = std::max(h + 3, static_cast<int>(complete.get_str().size()));
        }
        maxCut = std::max(cut, maxCut);
        if (cut > W)
            throw std::runtime_error("width exhausted");
        for (int width = static_cast<int>(std::to_string(a).size()); width < cut; ++width)
            pending[width].push_back(a);
        y = 3 * y % modulus;
    }
    // For each remaining width, a modular (10^width-1)-st root controls all counts.
    for (int width = 1; width < W; ++width) {
        if (pending[width].empty())
            continue;
        Z d = ten[width] - 1, e;
        if (!mpz_invert(e.get_mpz_t(), d.get_mpz_t(), phi.get_mpz_t()))
            throw std::runtime_error("denominator");
        Z g = residuePower(three, e, modulus), inv;
        if (residuePower(g, d, modulus) != 3)
            throw std::runtime_error("root");
        if (!mpz_invert(inv.get_mpz_t(), g.get_mpz_t(), modulus.get_mpz_t()))
            throw std::runtime_error("inverse");
        unsigned last = pending[width].back();
        Powers root(inv, last);
        std::vector<Powers> atCount;
        Z lifted = g;
        for (unsigned a : pending[width]) {
            ++pairs;
            if (a == d)
                continue; // Every repetition is an all-nines exponent.
            int p = firstFive(root.at(a));
            if (p < 0)
                throw std::runtime_error("unresolved period at " + std::to_string(a) + " / " +
                                         std::to_string(width));
            maxRoot = std::max(p, maxRoot);
            int count = (std::max(2, p) - 1) / width;
            while (static_cast<int>(atCount.size()) < count) {
                for (int j = 0; j < width; ++j)
                    mpz_powm_ui(lifted.get_mpz_t(), lifted.get_mpz_t(), 10, modulus.get_mpz_t());
                atCount.emplace_back(lifted * inv % modulus, last);
            }
            for (int n = 1; n <= count; ++n) {
                ++shortCases;
                if (n == 1 && a <= 91)
                    continue;
                if (a <= 91 && width * n < 4) {
                    Z actual = Z(a) * (ten[width * n] - 1) / d;
                    if (actual <= 91)
                        continue;
                }
                if (firstFive(atCount[n - 1].at(a)) < 0)
                    throw std::runtime_error("finite period at " + std::to_string(a) + " / " +
                                             std::to_string(width) + " / " + std::to_string(n));
            }
        }
    }
    std::cout << "PASS " << lower << " " << upper << " width_pairs " << pairs << " finite_counts "
              << shortCases << " largest_cutoff " << maxCut << " largest_root_five " << maxRoot
              << std::endl;
}
