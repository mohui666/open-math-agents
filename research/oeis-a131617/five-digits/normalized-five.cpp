#include <algorithm>
#include <array>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>

// Test only digits 0 through 319. Four extra padding places simplify limb alignment.
using Big = mpz_class;
constexpr int places = 320, count = (places + 5) / 6, base = 1000000;
using Digits = std::array<unsigned, count>;
std::array<signed char, base> table;
std::array<Digits, places> increments;
std::array<int, 6> maxima{};
std::array<std::uint64_t, 6> visits{};

Digits unpack(Big value) {
    Digits result{};
    for (auto &x : result)
        x = mpz_tdiv_q_ui(value.get_mpz_t(), value.get_mpz_t(), base);
    return result;
}
int first(const Digits &n) {
    for (int i = 0; i < count; ++i)
        if (table[n[i]] >= 0) {
            int p = 6 * i + table[n[i]];
            if (p < places)
                return p;
        }
    return -1;
}
int visit(const Digits &word, int from, int depth, int cap) {
    int p = first(word);
    if (p < 0)
        throw std::runtime_error("increase precision");
    ++visits[depth];
    maxima[depth] = std::max(maxima[depth], p);
    if (depth == cap)
        return p;
    int largest = p;
    for (int g = from + 1; g <= p; ++g)
        for (unsigned d = 1; d <= 9; ++d) {
            const auto &delta = increments[g];
            const int start = g / 6;
            if (depth + 1 == cap) {
                unsigned carry = 0;
                int pos = -1;
                for (int i = start; i < count; ++i) {
                    unsigned t = word[i] + d * delta[i] + carry;
                    carry = t / base;
                    int off = table[t - carry * base];
                    if (off >= 0) {
                        pos = 6 * i + off;
                        break;
                    }
                }
                if (pos < 0 || pos >= places)
                    throw std::runtime_error("increase terminal precision");
                largest = std::max(largest, pos);
                maxima[cap] = std::max(maxima[cap], pos);
                ++visits[cap];
            } else {
                Digits child = word;
                unsigned carry = 0;
                for (int i = start; i < count; ++i) {
                    unsigned t = child[i] + d * delta[i] + carry;
                    carry = t / base;
                    child[i] = t - carry * base;
                }
                largest = std::max(largest, visit(child, g, depth + 1, cap));
            }
        }
    return largest;
}
int main() {
    table.fill(-1);
    for (int x = 0; x < base; ++x) {
        int d = x;
        for (int i = 0; i < 6; ++i, d /= 10)
            if (d % 10 == 5) {
                table[x] = i;
                break;
            }
    }
    Big scale, modulus, exponent, residue, mod;
    mpz_ui_pow_ui(scale.get_mpz_t(), 10, places + 3);
    mpz_ui_pow_ui(mod.get_mpz_t(), 10, places);
    modulus = scale * mod;
    exponent = scale / 10;
    Big three = 3;
    mpz_powm(residue.get_mpz_t(), three.get_mpz_t(), exponent.get_mpz_t(), modulus.get_mpz_t());
    if (residue % scale != 1)
        throw std::runtime_error("period failure");
    Big coefficient = residue / scale, y = 1;
    std::array<int, 92> cutoffs{};
    for (int r = 0; r <= 91; ++r, y *= 3) {
        int found = first(unpack(y));
        if (found >= 0) {
            cutoffs[r] = std::max(2, found);
            continue;
        }
        Big step = y * coefficient % mod;
        Big inc = step;
        for (int g = 0; g < places; ++g) {
            increments[g] = unpack(inc);
            inc = inc * 10 % mod;
        }
        int cap = 5 - (r % 10 != 0) - (r / 10 != 0), largest = -1;
        for (int a = 1; a <= 9; ++a)
            largest = std::max(largest, visit(unpack(step * a % mod), 0, 1, cap));
        cutoffs[r] = std::max(largest + 3, static_cast<int>(y.get_str().size()));
    }
    std::cout << "maxima";
    for (int j = 1; j <= 5; ++j)
        std::cout << " " << maxima[j];
    std::cout << "\nvisits";
    for (int j = 1; j <= 5; ++j)
        std::cout << " " << visits[j];
    std::cout << "\n";
    for (int c : cutoffs)
        std::cout << c << " ";
    std::cout << "\n";
}
