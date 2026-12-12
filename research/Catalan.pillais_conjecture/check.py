"""Finite cross-check of the Hall polynomial family in PillaiHeights.lean.

Run with Python 3.10 or later and assertions enabled. No dependencies.
The unbounded assertion is proved separately in Lean.
"""

from fractions import Fraction
from math import gcd, isqrt, prod


def prime_table(limit):
    flags = bytearray([1]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            for j in range(p * p, limit + 1, p):
                flags[j] = 0
    return [p for p in range(2, limit + 1) if flags[p]]


def support(n, primes):
    result = set()
    for p in primes:
        if p * p > n:
            break
        if n % p == 0:
            result.add(p)
            while n % p == 0:
                n //= p
    if n > 1:
        result.add(n)
    return result


def check(N=1000):
    primes = prime_table(14 * N)
    classes = {p: set() for p in primes}
    good = []
    for i in range(N):
        t = 6 * i + 7
        x, q, c = t * t - 2, t * t - 3, 3 * t * t - 8
        y = t * q
        A, B = x**3, y**2
        assert A == B + c and gcd(B, c) == 1
        factors = (t, x, q, c)
        assert max(factors) <= (14 * N)**2
        excluded = False
        for p in primes:
            pp = p * p
            if pp > c:
                break
            if any(z % pp == 0 for z in factors):
                assert p >= 5
                classes[p].add(t % pp)
                excluded = True
        radical = prod(set().union(*(support(z, primes) for z in factors)))
        assert (radical == x * y * c) == (not excluded)
        ratio = Fraction(radical**6, c**6 * A**5)
        assert ratio < 1
        if not excluded:
            assert ratio == Fraction(B, A)**3
            good.append((t, x, y, c, ratio))
    assert max(map(len, classes.values())) <= 7
    assert 8 * (N - len(good)) <= 7 * N + 56 * len(primes)
    print(f"{len(good)} of {N} indices have squarefree x*y*c, starting at t=7")
    for t, x, y, c, ratio in good[:3] + good[-1:]:
        print(f"t={t} x={x} y={y} c={c} ratio={float(ratio):.15f}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    check()
