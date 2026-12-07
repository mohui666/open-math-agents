"""Exact finite certificates for the OEIS A131617 three-nonzero-digit theorem."""
from itertools import product

WIDTH = 160
START = WIDTH + 2
MIDDLE_LIMIT = 200
TOP_LIMIT = 266
SUFFIX_DIGITS = 480


def first_five(value):
    """Zero-based position from the right, or -1 if there is no five."""
    return str(value)[::-1].find("5")


def stable_tables():
    modulus = 10**WIDTH
    denominator = 10**(START + 1)
    seed = pow(3, 10**START, denominator * modulus)
    coefficient, remainder = divmod(seed, denominator)
    assert remainder == 1

    counts = [0, 0, 0]
    maxima = [-1, -1, -1]

    def check(level, value, parameters):
        p = first_five(value % modulus)
        assert p >= 0, parameters
        counts[level] += 1
        maxima[level] = max(maxima[level], p)
        return p

    for r, a in product(range(92), range(1, 10)):
        slope = pow(3, r, modulus) * coefficient % modulus
        x = a * slope % modulus
        p = check(0, x, (r, a))
        # If g > p, b*10**g cannot change the five at position p.
        for g in range(1, p + 1):
            for b in range(1, 10):
                y = (x + b * slope * 10**g) % modulus
                q = check(1, y, (r, a, b, g))
                if r == 0:
                    for h in range(g + 1, q + 1):
                        for c in range(1, 10):
                            check(2, y + c * slope * 10**h, (a, b, c, g, h))
    assert counts == [828, 79965, 58104] and maxima == [64, 132, 134]
    print("Stable block checks and maximum rightmost indices:", counts, maxima, flush=True)


def bounded_positions():
    modulus = 10**SUFFIX_DIGITS
    ten = [10**i for i in range(TOP_LIMIT)]
    residues = [[pow(3, a * place, modulus) for a in range(10)] for place in ten]
    pairs = 0
    triples = 0
    worst = (-1, None)
    for i, a in product(range(START), range(1, 10)):
        r = a * ten[i]
        x = residues[i][a]
        p = first_five(x)
        assert r <= 91 or 0 <= p < MIDDLE_LIMIT, (a, i)
        for j in range(i + 1, MIDDLE_LIMIT):
            if j >= 2 and 0 <= p <= j:
                break  # This five survives both remaining insertions.
            for b in range(1, 10):
                s = r + b * ten[j]
                if s <= 91:
                    continue  # The previously proved small_remainder theorem applies.
                y = x * residues[j][b] % modulus
                q = first_five(y)
                pairs += 1
                assert 0 <= q < TOP_LIMIT, (a, b, i, j)
                for ell in range(j + 1, q):
                    for c in range(1, 10):
                        z = y * residues[ell][c] % modulus
                        v = first_five(z)
                        assert v >= 0, (a, b, c, i, j, ell)
                        triples += 1
                        if v > worst[0]:
                            worst = v, (a, b, c, i, j, ell)
    assert (pairs, triples, worst) == (133172, 10776636, (299, (3, 4, 6, 0, 199, 248)))
    print(f"Checked {pairs:,} unresolved pairs and {triples:,} terminal triples.")
    print("Maximum rightmost position and attaining parameters:", worst)


if __name__ == "__main__":
    stable_tables()
    bounded_positions()
