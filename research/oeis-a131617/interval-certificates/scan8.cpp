#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <string>

using u32 = std::uint32_t;
using u64 = std::uint64_t;
constexpr u32 base = 100000000;
constexpr unsigned limbs = 12;
std::array<unsigned char, 10000> lowest;
using Digits = std::array<u32, limbs>;

// Process a batch by multiplying its first residue by small powers of three.
constexpr unsigned batchSize = 16;
const std::array<u32, batchSize + 1> multipliers = [] {
  std::array<u32, batchSize + 1> a{};
  a[0] = 1;
  for (unsigned i = 1; i < a.size(); ++i)
    a[i] = 3 * a[i - 1];
  return a;
}();
inline void stepBatch(Digits &v, u32 factor) {
  u64 carry = 0;
  for (u32 &limb : v) {
    const u64 x = static_cast<u64>(limb) * factor + carry;
    carry = x / base;
    limb = static_cast<u32>(x - carry * base);
  }
}
inline int firstProduct(const Digits &v, u32 factor) {
  u64 carry = 0;
  for (unsigned i = 0; i < limbs; ++i) {
    const u64 x = static_cast<u64>(v[i]) * factor + carry;
    carry = x / base;
    const u32 value = static_cast<u32>(x - carry * base);
    const u32 lo = lowest[value % 10000], hi = lowest[value / 10000];
    if (lo < 4)
      return 8 * i + lo;
    if (hi < 4)
      return 8 * i + 4 + hi;
  }
  return -1;
}
mpz_class power(u64 k, const mpz_class &modulus) {
  mpz_class y = 3, n(std::to_string(k));
  mpz_powm(y.get_mpz_t(), y.get_mpz_t(), n.get_mpz_t(), modulus.get_mpz_t());
  return y;
}
Digits blocks(mpz_class y) {
  Digits v{};
  for (u32 &x : v) {
    x = mpz_tdiv_q_ui(y.get_mpz_t(), y.get_mpz_t(), base);
  }
  return v;
}
int main(int argc, char **argv) {
  if (argc < 3 || argc > 4)
    return 2;
  const unsigned batch = argc == 4 ? std::stoul(argv[3]) : batchSize;
  if (batch == 0 || batch > batchSize)
    return 2;
  u64 left = std::stoull(argv[1]), right = std::stoull(argv[2]);
  if (right < left || right == UINT64_MAX)
    return 2;
  for (unsigned i = 0; i < lowest.size(); ++i) {
    unsigned x = i;
    lowest[i] = 4;
    for (unsigned j = 0; j < 4; ++j) {
      if (x % 10 == 5) {
        lowest[i] = j;
        break;
      }
      x /= 10;
    }
  }
  mpz_class modulus;
  mpz_ui_pow_ui(modulus.get_mpz_t(), 10, 400);
  Digits state = blocks(power(left, modulus));
  std::array<u64, 400> hist{};
  u64 recordK = 0, fallback = 0;
  int record = -1;
  auto start = std::chrono::steady_clock::now();
  for (u64 begin = left; begin <= right;) {
    const auto len =
        static_cast<unsigned>(std::min<u64>(batch, right - begin + 1));
    for (unsigned off = 0; off < len; ++off) {
      const u64 k = begin + off;
      int p = firstProduct(state, multipliers[off]);
      if (p < 0) {
        ++fallback;
        std::string s = power(k, modulus).get_str();
        auto i = s.rfind('5');
        if (i == std::string::npos) {
          std::cout << "uncertified " << k << std::endl;
          return 1;
        }
        p = static_cast<int>(s.size() - 1 - i);
      }
      if (p > record) {
        record = p;
        recordK = k;
      }
      ++hist[p];
    }
    stepBatch(state, multipliers[len]);
    begin += len;
  }
  if (state != blocks(power(right + 1, modulus))) {
    std::cerr << "end residue mismatch\n";
    return 1;
  }
  std::cout << "PASS " << left << " " << right << " record " << record
            << " first_exponent " << recordK << " fallback " << fallback
            << " seconds "
            << std::chrono::duration<double>(std::chrono::steady_clock::now() -
                                             start)
                   .count()
            << "\nhist";
  for (int i = 0; i <= record; ++i)
    std::cout << " " << hist[i];
  std::cout << std::endl;
}
