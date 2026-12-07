#include <array>
#include <chrono>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <string>

using u64 = std::uint64_t;
using u32 = std::uint32_t;
constexpr u32 radix = 1000000000;
using Number = std::array<u32, 11>;
std::array<u32, 1000> place;
mpz_class mod;
// Independent repeated squaring modulo 10^420.
mpz_class exact(u64 k) {
  mpz_class result = 1, factor = 3;
  while (k) {
    if (k % 2)
      result = result * factor % mod;
    k /= 2;
    if (k)
      factor = factor * factor % mod;
  }
  return result;
}
Number split(mpz_class number) {
  Number parts{};
  for (auto &part : parts) {
    part = mpz_fdiv_ui(number.get_mpz_t(), radix);
    number /= radix;
  }
  return parts;
}
void advance(Number &x) {
  u32 carry = 0;
  for (auto &a : x) {
    u32 v = 3 * a + carry;
    carry = static_cast<u32>(v >= radix) + static_cast<u32>(v >= 2 * radix);
    a = v - carry * radix;
  }
}
int findFive(const Number &x) {
  for (unsigned limb = 0; limb < x.size(); ++limb) {
    u32 v = x[limb];
    for (unsigned offset = 0; offset < 9; offset += 3) {
      u32 p = place[v % 1000];
      if (p < 3)
        return limb * 9 + offset + p;
      v /= 1000;
    }
  }
  return -1;
}
int main(int argc, char **argv) {
  if (argc != 3)
    return 2;
  const u64 lower = std::stoull(argv[1]), upper = std::stoull(argv[2]);
  if (upper < lower || upper == UINT64_MAX)
    return 2;
  for (u32 i = 0; i < 1000; ++i) {
    if (i % 10 == 5)
      place[i] = 0;
    else if (i / 10 % 10 == 5)
      place[i] = 1;
    else if (i / 100 == 5)
      place[i] = 2;
    else
      place[i] = 3;
  }
  mpz_ui_pow_ui(mod.get_mpz_t(), 10, 420);
  Number v = split(exact(lower));
  std::array<u64, 420> hist{};
  int best = -1;
  u64 at = 0, fallback = 0;
  auto t = std::chrono::steady_clock::now();
  for (u64 k = lower; k <= upper; ++k) {
    int location = findFive(v);
    if (location < 0) {
      ++fallback;
      mpz_class x = exact(k);
      for (unsigned j = 0; j < hist.size(); j += 3) {
        u32 rem = mpz_fdiv_q_ui(x.get_mpz_t(), x.get_mpz_t(), 1000);
        if (place[rem] != 3) {
          location = j + place[rem];
          break;
        }
      }
      if (location < 0) {
        std::cerr << "no witness at " << k << std::endl;
        return 1;
      }
    }
    ++hist[location];
    if (location > best) {
      best = location;
      at = k;
    }
    advance(v);
  }
  if (v != split(exact(upper + 1)))
    return 1;
  std::cout << "PASS " << lower << " " << upper << " record " << best
            << " first_exponent " << at << " fallback " << fallback
            << " seconds "
            << std::chrono::duration<double>(std::chrono::steady_clock::now() -
                                             t)
                   .count()
            << "\nhist";
  for (int j = 0; j <= best; ++j)
    std::cout << " " << hist[j];
  std::cout << std::endl;
}
