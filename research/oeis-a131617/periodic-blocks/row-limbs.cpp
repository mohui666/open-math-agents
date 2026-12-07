#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

using Z = mpz_class;
using Word = std::uint64_t;
constexpr unsigned radix = 1000000, places = 360, limbs = places / 6;
using Number = std::array<unsigned, limbs>;
std::array<std::array<Number, 10>, places> increments;
std::array<signed char, radix> firstFive;
std::array<unsigned, 7> tens = {1, 10, 100, 1000, 10000, 100000, 1000000};

Number unpack(Z value) {
    Number result{};
    for (auto &x : result)
        x = mpz_tdiv_q_ui(value.get_mpz_t(), value.get_mpz_t(), radix);
    if (value != 0)
        throw std::runtime_error("too many base-10 digits");
    return result;
}

template <unsigned divisor> unsigned slice(unsigned left, unsigned right) {
    return left / divisor + (right % divisor) * (radix / divisor);
}

unsigned readAt(const Number &n, unsigned position) {
    if (position >= places)
        return 0;
    auto q = position / 6, a = n[q], b = (q + 1 < limbs ? n[q + 1] : 0);
    switch (position % 6) {
    case 0:
        return a;
    case 1:
        return slice<10>(a, b);
    case 2:
        return slice<100>(a, b);
    case 3:
        return slice<1000>(a, b);
    case 4:
        return slice<10000>(a, b);
    default:
        return slice<100000>(a, b);
    }
}

void nextPower(Number &y) {
    unsigned carry = 0;
    for (auto &digit : y) {
        unsigned t = 3 * digit + carry;
        carry = (t >= radix) + (t >= 2 * radix);
        digit = t - carry * radix;
    }
}

int rightmost(const Number &n) {
    for (unsigned i = 0; i < limbs; ++i)
        if (firstFive[n[i]] >= 0)
            return static_cast<int>(6 * i + firstFive[n[i]]);
    return -1;
}

int extension(const Number &y, unsigned pos, const Number &increment,
              const std::array<unsigned, 6> &first) {
    Word carry = 0;
    for (unsigned k = 0; pos + 6 * k < places; ++k) {
        Word sum = carry + (k < first.size() ? first[k] : readAt(y, pos + 6 * k));
        for (unsigned i = 0; i <= k; ++i)
            sum += static_cast<Word>(y[i]) * increment[k - i];
        carry = sum / radix;
        auto d = firstFive[sum - carry * radix];
        if (d >= 0 && pos + 6 * k + static_cast<unsigned>(d) < places)
            return static_cast<int>(pos + 6 * k + d);
    }
    return -1;
}

int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    Word lo = std::stoull(argv[1]), hi = std::stoull(argv[2]);
    if (lo < 92 || hi < lo || hi > 1000000000000ULL)
        return 2;
    firstFive.fill(-1);
    for (unsigned v = 0; v < radix; ++v) {
        unsigned x = v;
        for (int j = 0; j < 6; ++j) {
            if (x % 10 == 5) {
                firstFive[v] = j;
                break;
            }
            x /= 10;
        }
    }
    Z M, D = 10, base = 3, seed, e(std::to_string(lo)), three = 3;
    mpz_ui_pow_ui(M.get_mpz_t(), 10, places);
    for (unsigned j = 0; j < places; ++j) {
        Z f = 1;
        for (unsigned a = 1; a <= 9; ++a) {
            f = f * base % M;
            if (j < 2)
                continue;
            if (f % D != 1)
                throw std::runtime_error("power period");
            increments[j][a] = unpack((f - 1) / D);
        }
        D *= 10;
        mpz_powm_ui(base.get_mpz_t(), base.get_mpz_t(), 10, M.get_mpz_t());
    }
    mpz_powm(seed.get_mpz_t(), three.get_mpz_t(), e.get_mpz_t(), M.get_mpz_t());
    auto y = unpack(seed);
    unsigned digits = std::to_string(lo).size();
    Word next = 1;
    for (unsigned i = 0; i < digits; ++i)
        next *= 10;
    std::array<Word, places> histogram{};
    int largestBase = -1, largestExtension = -1;
    Word count = 0;
    for (Word r = lo; r <= hi; ++r) {
        if (r == next) {
            ++digits;
            next *= 10;
        }
        int p = rightmost(y);
        if (p < 0)
            throw std::runtime_error("missing base " + std::to_string(r));
        largestBase = std::max(largestBase, p);
        for (unsigned j = digits; j < static_cast<unsigned>(p); ++j) {
            std::array<unsigned, 6> first;
            for (unsigned u = 0; u < first.size(); ++u)
                first[u] = readAt(y, j + 1 + 6 * u);
            for (unsigned a = 1; a <= 9; ++a) {
                int found = extension(y, j + 1, increments[j][a], first);
                if (found < 0)
                    throw std::runtime_error("unresolved " + std::to_string(r) + " " +
                                             std::to_string(a) + " " + std::to_string(j));
                ++count;
                ++histogram[found];
                largestExtension = std::max(largestExtension, found);
            }
        }
        nextPower(y);
    }
    Z endExponent(std::to_string(hi + 1));
    mpz_powm(seed.get_mpz_t(), three.get_mpz_t(), endExponent.get_mpz_t(), M.get_mpz_t());
    if (unpack(seed) != y)
        throw std::runtime_error("end residue");
    std::cout << "PASS " << lo << " " << hi << " extensions " << count << " max_base "
              << largestBase << " max_witness " << largestExtension << "\nhist";
    for (int i = 0; i <= largestExtension; ++i)
        std::cout << " " << histogram[i];
    std::cout << std::endl;
}
