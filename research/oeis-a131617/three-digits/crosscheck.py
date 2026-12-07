"""Independent certificate with other cutoffs, modular recurrence, and base-1000 digit tests."""
from itertools import product

WIDTH, FIRST, SECOND, THIRD, PRECISION = 136, 138, 192, 300, 360
MOD = 10**PRECISION
BAD = {h*100 + t*10 + u for h, t, u in product(range(10), repeat=3) if 5 in (h, t, u)}


def has_five(x):
    while x:
        x, chunk = divmod(x, 1000)
        if chunk in BAD:
            return True
    return False


def factors(n, modulus):
    """Entry j is 3^(10^j) computed by consecutive tenth powers."""
    values = []
    value = 3
    for _ in range(n):
        values.append(value)
        value = value**10 % modulus
    return values


def stable():
    P = 10**WIDTH
    D = 10**(FIRST + 1)
    c, rem = divmod(factors(FIRST + 1, P*D)[-1], D)
    assert rem == 1
    # A gap of 65 already preserves the known one- and two-term 65-place witnesses.
    # These tables include the clipped boundary and use padded, least nonnegative residues.
    ten = [10**g for g in range(66)]
    for r, a in product(range(92), range(1, 10)):
        slope = c * 3**r
        assert has_five(a * slope % 10**65)
        for g in range(1, 66):
            low = a * slope
            for b in range(1, 10):
                v = (low + b * ten[g] * slope) % P
                assert has_five(v), (r, a, b, g)
                if r == 0:
                    assert has_five(v % 10**65)
                    for h in range(g + 1, 66):
                        for d in range(1, 10):
                            assert has_five((v + d*ten[h]*slope) % P), (a, b, d, g, h)


def finite():
    ten = [10**i for i in range(THIRD + 1)]
    f = factors(THIRD, MOD)
    checked = 0
    for i in range(FIRST):
        low = 1
        for a in range(1, 10):
            low = low * f[i] % MOD
            r = a*ten[i]
            assert r <= 91 or has_five(low % ten[SECOND])
            for j in range(i + 1, SECOND):
                if j >= 2 and has_five(low % ten[j + 1]):
                    break
                mid = low
                for b in range(1, 10):
                    mid = mid * f[j] % MOD
                    if r + b*ten[j] <= 91:
                        continue
                    assert has_five(mid % ten[THIRD])
                    for ell in range(j + 1, THIRD):
                        if has_five(mid % ten[ell + 1]):
                            break
                        child = mid
                        for c in range(1, 10):
                            child = child * f[ell] % MOD
                            # Every lower place has already been tested above.
                            assert has_five(child // ten[ell + 1]), (a, b, c, i, j, ell)
                            checked += 1
    print("Independent rectangle certificate:", checked, "terminal checks passed.")


if __name__ == "__main__":
    stable()
    finite()
