#include <algorithm>
#include <array>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>

using Z = mpz_class;
constexpr int stableWidth = 280, suffixWidth = 620;
std::array<Z, suffixWidth + 1> ten;
std::array<std::array<Z, 10>, suffixWidth> positivePower, negativePower;
std::array<Z, suffixWidth> slope, blockModulus;
std::map<int, int> offsetCutoff;
std::array<std::pair<int, int>, 5> path{};
std::array<std::uint64_t, 6> visits{}, stableCounts{};
int weight = 4, shard = 0, parts = 1, divisor = 1;

Z mod(const Z &x, const Z &q) {
  Z y;
  mpz_mod(y.get_mpz_t(), x.get_mpz_t(), q.get_mpz_t());
  return y;
}
int firstFive(const Z &x) {
  char buf[2 * suffixWidth + 5];
  mpz_get_str(buf, 10, x.get_mpz_t());
  int n = static_cast<int>(std::char_traits<char>::length(buf));
  for (int i = 0; i < n; ++i)
    if (buf[n - 1 - i] == '5')
      return i;
  return -1;
}
Z prefixExponent(int depth) {
  Z a = 0;
  for (int i = 0; i < depth; ++i)
    a += path[i].first * ten[path[i].second];
  return a;
}
void failBranch(const char *why, int d) {
  std::cerr << why << " terms";
  for (int i = 0; i < d; ++i)
    std::cerr << " " << path[i].first << "*10^" << path[i].second;
  std::cerr << std::endl;
  throw std::runtime_error(why);
}
void shift(Z &x, const Z &step, int direction, const Z &q) {
  if (direction > 0) {
    x += step;
    if (x >= q)
      x -= q;
  } else {
    x -= step;
    if (x < 0)
      x += q;
  }
}
void checkNormalized(const Z &x, const Z &step, int j, int depth, int limit,
                     int &record) {
  int p = firstFive(x);
  if (p < 0)
    failBranch("stable precision exhausted", depth);
  record = std::max(record, p);
  ++stableCounts[depth];
  if (depth == limit)
    return;
  // Larger gaps leave the witness at position p unchanged.
  for (int g = j + 1; g <= p; ++g) {
    Z del = step * ten[g] % ten[stableWidth];
    for (int sign : {1, -1}) {
      Z z = x;
      for (int a = 1; a <= 9; ++a) {
        shift(z, del, sign, ten[stableWidth]);
        path[depth] = {sign * a, g};
        checkNormalized(z, step, g, depth + 1, limit, record);
      }
    }
  }
}
void prepare() {
  ten[0] = 1;
  for (int i = 1; i <= suffixWidth; ++i)
    ten[i] = ten[i - 1] * 10;
  Z inverseExponent, phi = 4 * ten[suffixWidth - 1], divZ = divisor, three = 3;
  if (!mpz_invert(inverseExponent.get_mpz_t(), divZ.get_mpz_t(),
                  phi.get_mpz_t()))
    throw std::runtime_error(
        "denominator must be a unit in the exponent period");
  mpz_powm(positivePower[0][1].get_mpz_t(), three.get_mpz_t(),
           inverseExponent.get_mpz_t(), ten[suffixWidth].get_mpz_t());
  Z check;
  mpz_powm_ui(check.get_mpz_t(), positivePower[0][1].get_mpz_t(), divisor,
              ten[suffixWidth].get_mpz_t());
  if (check != 3)
    throw std::runtime_error("base root verification");
  if (!mpz_invert(negativePower[0][1].get_mpz_t(),
                  positivePower[0][1].get_mpz_t(),
                  ten[suffixWidth].get_mpz_t()))
    throw std::runtime_error("inverse of three");
  for (int j = 0; j < suffixWidth; ++j) {
    if (j)
      for (auto *table : {&positivePower, &negativePower})
        mpz_powm_ui((*table)[j][1].get_mpz_t(), (*table)[j - 1][1].get_mpz_t(),
                    10, ten[suffixWidth].get_mpz_t());
    for (auto *table : {&positivePower, &negativePower})
      for (int a = 2; a <= 9; ++a)
        (*table)[j][a] = (*table)[j][a - 1] * (*table)[j][1] % ten[suffixWidth];
    if (j >= 2) {
      if (positivePower[j][1] % ten[j + 1] != 1)
        throw std::runtime_error("period");
      blockModulus[j] = ten[std::min({72, j + 1, suffixWidth - j - 1})];
      slope[j] = (positivePower[j][1] / ten[j + 1]) % blockModulus[j];
    }
  }
  // The base is a divisor-th root of three in the modular unit group.
  Z C = positivePower[stableWidth + 2][1] / ten[stableWidth + 3] %
        ten[stableWidth];
  for (int r = -3; r <= 91; ++r) {
    Z d = 1, value = 1;
    if (r >= 0)
      mpz_ui_pow_ui(value.get_mpz_t(), 3, r);
    else {
      mpz_ui_pow_ui(d.get_mpz_t(), 3, -r);
      mpz_invert(value.get_mpz_t(), d.get_mpz_t(),
                 ten[stableWidth].get_mpz_t());
    }
    if (r >= 0 && firstFive(value) >= 0)
      continue;
    int record = -1;
    Z step = mod(value * C, ten[stableWidth]);
    // z * 10^(j+1) = -1 modulo d. All powers of ten form a cycle as d is
    // coprime to ten. For a negative offset the block starts with a carry from
    // division by 3^(-r).
    int denominator = d.get_si(), unit = 1 % denominator;
    do {
      int z = 0;
      while ((1 + z * unit) % denominator)
        ++z;
      Z intercept = mod(-value * z, ten[stableWidth]);
      for (int sign : {1, -1}) {
        Z x = intercept;
        for (int a = 1; a <= 9; ++a) {
          shift(x, step, sign, ten[stableWidth]);
          path[0] = {sign * a, 0};
          checkNormalized(x, step, 0, 1, r == 0 ? weight : weight - 1, record);
        }
      }
      unit = (10 * unit) % denominator;
    } while (unit != 1 % denominator);
    offsetCutoff[divisor * r] = std::max(
        record + 3, r >= 0 ? static_cast<int>(value.get_str().size()) : 2);
  }
  std::cout << "stable offset classes " << offsetCutoff.size()
            << " root cutoff " << offsetCutoff.at(0) << " divisor " << divisor
            << " stable tests";
  for (int k = 1; k <= weight; ++k)
    std::cout << " " << stableCounts[k];
  std::cout << std::endl;
}
void terminal(const Z &y, int j, int depth) {
  Z high, chg;
  // Since the increment is 1 modulo 10^(j+1), only its linear term enters this
  // block.
  if (j >= 2) {
    high = y / ten[j + 1] % blockModulus[j];
    chg = (y % blockModulus[j]) * slope[j] % blockModulus[j];
  }
  // A positive exponent must have a positive leading signed coefficient.
  for (int a = 1; a <= 9; ++a) {
    ++visits[depth];
    path[depth - 1] = {a, j};
    if (j >= 2) {
      shift(high, chg, 1, blockModulus[j]);
      if (firstFive(high) >= 0)
        continue;
    }
    Z full = y * positivePower[j][a] % ten[suffixWidth];
    if (firstFive(full) < 0) {
      Z n = prefixExponent(depth);
      if (n > 91 * divisor && n % divisor == 0)
        failBranch("unresolved terminal", depth);
    }
  }
}
void visitPrefix(const Z &y, int last, int depth) {
  int p = firstFive(y), limit;
  if (p >= 0)
    limit = std::max(2, p);
  else {
    Z r = prefixExponent(depth);
    if (r < -3 * divisor || r > 91 * divisor || !offsetCutoff.count(r.get_si()))
      failBranch("unresolved prefix", depth);
    limit = offsetCutoff.at(r.get_si());
  }
  if (limit >= suffixWidth)
    failBranch("increase suffix precision", depth);
  for (int j = last + 1; j < limit; ++j) {
    if (depth == 0 && j % parts != shard)
      continue;
    if (depth + 1 == weight) {
      terminal(y, j, weight);
      continue;
    }
    for (int sign : {1, -1})
      for (int a = 1; a <= 9; ++a) {
        ++visits[depth + 1];
        path[depth] = {sign * a, j};
        Z next = y * (sign > 0 ? positivePower[j][a] : negativePower[j][a]) %
                 ten[suffixWidth];
        visitPrefix(next, j, depth + 1);
      }
    if (depth == 0 && j % (10 * parts) < parts)
      std::cout << "first " << j << " terminal " << visits[weight] << std::endl;
  }
}
int main(int argc, char **argv) {
  if (argc != 5)
    return 2;
  weight = std::stoi(argv[1]);
  shard = std::stoi(argv[2]);
  parts = std::stoi(argv[3]);
  divisor = std::stoi(argv[4]);
  if ((divisor != 1 && divisor != 9) || weight < 2 || weight > 4 ||
      parts <= 0 || shard < 0 || shard >= parts)
    return 2;
  prepare();
  visitPrefix(1, -1, 0);
  std::cout << "PASS signed " << weight << " shard " << shard << "/" << parts
            << " visits";
  for (int i = 1; i <= weight; ++i)
    std::cout << " " << visits[i];
  std::cout << std::endl;
}
