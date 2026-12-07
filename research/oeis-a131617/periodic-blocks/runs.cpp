#include <gmpxx.h>
#include <array>
#include <map>
#include <tuple>
#include <algorithm>
#include <string>
#include <iostream>
#include <stdexcept>
using Z = mpz_class;
constexpr int stablePrecision = 330, finitePrecision = 710;
std::array<Z, finitePrecision + 1> ten;
std::array<std::array<Z, 19>, finitePrecision> powers;
std::array<Z, finitePrecision> slope, shortModulus;
Z coefficient;
int maxRuns, shard, parts;
unsigned long long normalizedVisits = 0, visits = 0, terminals = 0;
std::array<std::pair<int, int>, 10> path;
std::map<std::tuple<int, int, int>, int> bounds;
Z mod(const Z &digit, const Z &position) {
    Z residue;
    mpz_mod(residue.get_mpz_t(), digit.get_mpz_t(), position.get_mpz_t());
    return residue;
}
int five(const Z &x) {
    char nextDigit[2 * finitePrecision + 5];
    mpz_get_str(nextDigit, 10, x.get_mpz_t());
    int offset = static_cast<int>(std::char_traits<char>::length(nextDigit));
    for (int i = 0; i < offset; ++i)
        if (nextDigit[offset - 1 - i] == '5')
            return i;
    return -1;
}
Z numerator(int depth) {
    Z residue = 0;
    for (int i = 0; i <= depth; ++i)
        residue += path[i].first * ten[path[i].second];
    return residue;
}
// Test the moving block after a large first gap. Later gaps beyond a found five preserve it.
void normalized(const Z &residue, const Z &step, int last, int digit, int remaining, int &record) {
    ++normalizedVisits;
    int position = five(residue);
    if (position < 0)
        throw std::runtime_error("stable precision");
    record = std::max(record, position);
    if (remaining == 0 || (digit == 0 && remaining == 1))
        return;
    for (int place = last + 1; place <= position; ++place) {
        Z delta = step * ten[place] % ten[stablePrecision];
        int end = remaining == 1 ? 1 : 10;
        for (int nextDigit = 0; nextDigit < end; ++nextDigit)
            if (nextDigit != digit)
                normalized(mod(residue + (digit - nextDigit) * delta, ten[stablePrecision]), step,
                           place, nextDigit, remaining - 1, record);
    }
}
// A missing five in a short prefix needs a uniform threshold for the next position.
int stable(int offset, int digit, int remaining) {
    auto key = std::make_tuple(offset, digit, remaining);
    if (bounds.count(key))
        return bounds[key];
    Z residue = 1;
    int denominator = 1;
    if (offset >= 0)
        mpz_ui_pow_ui(residue.get_mpz_t(), 3, offset);
    else {
        for (int place = 0; place < -offset; ++place)
            denominator *= 3;
        Z den = denominator;
        mpz_invert(residue.get_mpz_t(), den.get_mpz_t(), ten[stablePrecision].get_mpz_t());
    }
    Z step = mod(residue * coefficient, ten[stablePrecision]);
    int unit = 1 % denominator, maxPosition = -1;
    do {
        int z = 0;
        while ((z * unit + 1) % denominator)
            ++z;
        int end = remaining == 1 ? 1 : 10;
        for (int nextDigit = 0; nextDigit < end; ++nextDigit)
            if (nextDigit != digit)
                normalized(mod((digit - nextDigit) * step - z * residue, ten[stablePrecision]),
                           step, 0, nextDigit, remaining - 1, maxPosition);
        unit = 10 * unit % denominator;
    } while (unit != 1 % denominator);
    return bounds[key] = std::max(maxPosition + 3,
                                  offset >= 0 ? static_cast<int>(residue.get_str().size()) : 2);
}
// Each transition contributes (current digit - next digit) times a power of ten.
void visit(const Z &residue, int last, int digit, int remaining, int depth, int root) {
    ++visits;
    if (!remaining || (digit == 0 && remaining == 1)) {
        if (digit == 0 && five(residue) < 0 && numerator(depth) > 819)
            throw std::runtime_error("bad termination");
        return;
    }
    int position = five(residue);
    if (position >= 0)
        position = std::max(2, position);
    else {
        Z prefix = numerator(depth);
        if (prefix % 9 != 0 || prefix < -27 || prefix > 819)
            throw std::runtime_error("unclassified prefix at " + std::to_string(last));
        position = stable(prefix.get_si() / 9, digit, remaining);
    }
    if (position >= finitePrecision)
        throw std::runtime_error("finite precision");
    for (int place = last + 1; place < position; ++place) {
        if (depth == 0 && (10 * place + root) % parts != shard)
            continue;
        if (remaining == 1) {
            ++terminals;
            if (place >= 2) {
                Z block = (residue / ten[place + 1] +
                           digit * (residue % shortModulus[place]) * slope[place]) %
                          shortModulus[place];
                if (five(block) >= 0)
                    continue;
            }
            Z nextResidue = residue * powers[place][9 + digit] % ten[finitePrecision];
            if (five(nextResidue) < 0 && numerator(depth) + digit * ten[place] > 819)
                throw std::runtime_error("bad terminal");
            continue;
        }
        for (int nextDigit = 0; nextDigit < 10; ++nextDigit)
            if (nextDigit != digit) {
                path[depth + 1] = {digit - nextDigit, place};
                Z nextResidue =
                    residue * powers[place][9 + digit - nextDigit] % ten[finitePrecision];
                visit(nextResidue, place, nextDigit, remaining - 1, depth + 1, root);
            }
    }
}
int main(int argc, char **argv) {
    if (argc != 4)
        return 2;
    maxRuns = std::stoi(argv[1]);
    shard = std::stoi(argv[2]);
    parts = std::stoi(argv[3]);
    if (maxRuns < 1 || maxRuns > 8 || parts < 1 || shard < 0 || shard >= parts)
        return 2;
    ten[0] = 1;
    for (int place = 1; place <= finitePrecision; ++place)
        ten[place] = 10 * ten[place - 1];
    Z inverseExponent, nine = 9, phi = 4 * ten[finitePrecision - 1], positiveRoot = 3, inverseRoot;
    mpz_invert(inverseExponent.get_mpz_t(), nine.get_mpz_t(), phi.get_mpz_t());
    mpz_powm(positiveRoot.get_mpz_t(), positiveRoot.get_mpz_t(), inverseExponent.get_mpz_t(),
             ten[finitePrecision].get_mpz_t());
    mpz_invert(inverseRoot.get_mpz_t(), positiveRoot.get_mpz_t(), ten[finitePrecision].get_mpz_t());
    if (mod(positiveRoot * positiveRoot * positiveRoot * positiveRoot * positiveRoot *
                positiveRoot * positiveRoot * positiveRoot * positiveRoot,
            ten[finitePrecision]) != 3)
        throw std::runtime_error("root");
    for (int place = 0; place < finitePrecision; ++place) {
        auto &shifts = powers[place];
        shifts[9] = 1;
        for (int i = 1; i <= 9; ++i) {
            shifts[9 + i] = shifts[8 + i] * positiveRoot % ten[finitePrecision];
            shifts[9 - i] = shifts[10 - i] * inverseRoot % ten[finitePrecision];
        }
        if (place >= 2) {
            if (positiveRoot % ten[place + 1] != 1)
                throw std::runtime_error("low modulus");
            shortModulus[place] = ten[std::min({72, place + 1, finitePrecision - place - 1})];
            slope[place] = positiveRoot / ten[place + 1] % shortModulus[place];
        }
        mpz_powm_ui(positiveRoot.get_mpz_t(), positiveRoot.get_mpz_t(), 10,
                    ten[finitePrecision].get_mpz_t());
        mpz_powm_ui(inverseRoot.get_mpz_t(), inverseRoot.get_mpz_t(), 10,
                    ten[finitePrecision].get_mpz_t());
    }
    coefficient = powers[stablePrecision + 2][10] / ten[stablePrecision + 3] % ten[stablePrecision];
    for (int digit = 0; digit < 10; ++digit) {
        path[0] = {-digit, 0};
        visit(powers[0][9 - digit], 0, digit, maxRuns, 0, digit);
        std::cout << "digit " << digit << " normalized " << normalizedVisits << " prefixes "
                  << visits << " terminals " << terminals << std::endl;
    }
    std::cout << "PASS " << maxRuns << " " << shard << " " << parts << " " << visits << " "
              << terminals << " " << normalizedVisits << std::endl;
}
