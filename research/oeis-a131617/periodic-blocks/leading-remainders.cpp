#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <stdexcept>
#include <string>

// Cover every leading position j for each r in a continuous interval.
// All recorded positions are zero-based, measured from the units digit.
using Z = mpz_class;
using Word = std::uint64_t;
constexpr int precision = 340;
constexpr int window = 15;
std::array<Word, window + 1> tenSmall;
std::array<bool, 1000> chunkFive;
std::array<Word, precision> slope;
std::array<std::array<Z, 10>, precision> factors;

struct Digits {
    std::array<char, precision + 2> text{};
    int length;
    explicit Digits(const Z &x) {
        mpz_get_str(text.data(), 10, x.get_mpz_t());
        length = static_cast<int>(std::strlen(text.data()));
    }
    int at(int position) const { return position < length ? text[length - 1 - position] - '0' : 0; }
    int firstFive() const {
        for (int p = 0; p < length; ++p)
            if (at(p) == 5)
                return p;
        return -1;
    }
    Word block(int position, int width) const {
        Word value = 0;
        for (int p = position + width - 1; p >= position; --p)
            value = 10 * value + at(p);
        return value;
    }
};

bool hasFive(Word value) {
    do {
        if (chunkFive[value % 1000])
            return true;
        value /= 1000;
    } while (value);
    return false;
}

int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    const Word lower = std::stoull(argv[1]), upper = std::stoull(argv[2]);
    if (lower <= 91 || upper < lower || upper > 1000000000000ULL)
        return 2;
    std::array<Z, precision + 1> ten;
    ten[0] = 1;
    for (int p = 1; p <= precision; ++p)
        ten[p] = 10 * ten[p - 1];
    tenSmall[0] = 1;
    for (int p = 1; p <= window; ++p)
        tenSmall[p] = 10 * tenSmall[p - 1];
    for (int i = 0; i < 1000; ++i)
        chunkFive[i] = i % 10 == 5 || i / 10 % 10 == 5 || i / 100 == 5;
    Z base = 3;
    for (int j = 0; j < precision; ++j) {
        factors[j][0] = 1;
        for (int a = 1; a <= 9; ++a)
            factors[j][a] = factors[j][a - 1] * base % ten[precision];
        if (j >= 2) {
            if (base % ten[j + 1] != 1)
                throw std::runtime_error("incorrect period");
            int width = std::min({window, j + 1, precision - j - 1});
            Z s = base / ten[j + 1] % ten[width];
            slope[j] = std::stoull(s.get_str());
        }
        mpz_powm_ui(base.get_mpz_t(), base.get_mpz_t(), 10, ten[precision].get_mpz_t());
    }
    Z y, start(std::to_string(lower)), three = 3;
    mpz_powm(y.get_mpz_t(), three.get_mpz_t(), start.get_mpz_t(), ten[precision].get_mpz_t());
    Word cases = 0, fullProducts = 0;
    int maxBase = -1, maxWitness = -1;
    for (Word r = lower; r <= upper; ++r) {
        Digits digits(y);
        int p = digits.firstFive();
        if (p < 0)
            throw std::runtime_error("unresolved base " + std::to_string(r));
        maxBase = std::max(maxBase, p);
        const int first = static_cast<int>(std::to_string(r).size());
        if (first < p) {
            Word low = digits.block(0, window);
            int currentWidth = 0;
            Word high = 0;
            for (int j = first; j < p; ++j) {
                int width = std::min({window, j + 1, precision - j - 1});
                const Word modulus = tenSmall[width];
                if (currentWidth != width) {
                    high = digits.block(j + 1, width);
                    currentWidth = width;
                } else {
                    high = high / 10 + tenSmall[width - 1] * digits.at(j + width);
                }
                Word step =
                    static_cast<Word>(static_cast<unsigned __int128>(low) * slope[j] % modulus);
                Word candidate = high;
                for (int a = 1; a <= 9; ++a) {
                    ++cases;
                    candidate += step;
                    if (candidate >= modulus)
                        candidate -= modulus;
                    if (hasFive(candidate))
                        continue;
                    ++fullProducts;
                    Z product = y * factors[j][a] % ten[precision];
                    int pos = Digits(product).firstFive();
                    if (pos < 0)
                        throw std::runtime_error("unresolved extension: " + std::to_string(r) +
                                                 " " + std::to_string(a) + " " + std::to_string(j));
                    maxWitness = std::max(maxWitness, pos);
                }
            }
        }
        y = 3 * y;
        if (y >= ten[precision])
            y -= ten[precision];
        if (y >= ten[precision])
            y -= ten[precision];
    }
    std::cout << "PASS " << lower << " " << upper << " extensions " << cases << " full_products "
              << fullProducts << " max_base " << maxBase << " max_full_witness " << maxWitness
              << std::endl;
}
