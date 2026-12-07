"""Replay the finite checks for the two-nonzero-digit exponent theorem using Python integers."""
from itertools import product


WIDTH = 65
COEFFICIENT = 72716601826712349001982311284857649343931485069328008084427865522


def rightmost_five(value):
    return str(value)[::-1].find("5")


def main():
    modulus = 10**WIDTH
    divisor = 10**68
    assert pow(3, 10**67, divisor * modulus) == 1 + divisor * COEFFICIENT

    # A gap of 65 represents every gap at least 65 in this modulus.
    cluster = [rightmost_five(((a + b * 10**g) * COEFFICIENT) % modulus)
               for g, a, b in product(range(66), range(1, 10), range(10))]
    shifted = [rightmost_five((3**r * b * COEFFICIENT) % modulus)
               for r, b in product(range(92), range(1, 10))]
    assert min(cluster) >= 0 and min(shifted) >= 0
    print(f"Stable multiplier and shifted blocks: {len(cluster)}, {len(shifted)} passed.")

    suffix = 10**160
    # Compute each residue independently by Python's binary modular exponentiation.
    residues = [[pow(3, a * 10**i, suffix) for a in range(10)] for i in range(92)]
    checked = 0
    largest = (-1, None)
    for i in range(67):
        for a in range(10):
            r = a * 10**i
            if r > 91:
                assert rightmost_five(residues[i][a] % 10**92) >= 0, (a, i)
            for j in range(i, 92):
                for b in range(10):
                    if r + b * 10**j <= 91:
                        continue
                    digit = rightmost_five(residues[i][a] * residues[j][b] % suffix)
                    assert digit >= 0, (a, b, i, j)
                    checked += 1
                    if digit > largest[0]:
                        largest = (digit, (a, b, i, j))
    print(f"Finite rectangle: {checked} ordered parameter sets above 91 passed.")
    print(f"Largest rightmost index: {largest[0]}, attained at (a,b,i,j)={largest[1]}.")

    offsets = [rightmost_five((3**r * residues[j][b]) % suffix)
               for j, r, b in product(range(67), range(92), range(1, 10))
               if r + b * 10**j > 91]
    assert min(offsets) >= 0
    print(f"Small offsets: {len(offsets)} parameter sets passed, largest rightmost index {max(offsets)}.")

    # Test the proposed induction at the next weight. This diagnoses the 65-place filter.
    m = 82
    base = 10**(m+1)
    block = pow(3, 668 * 10**m, base * 10**80) // base
    assert rightmost_five((668 * COEFFICIENT) % modulus) == -1
    assert rightmost_five(block) == 77
    print("For 668 times 10^82 the moving block first hits five at offset 77.")


if __name__ == "__main__":
    main()
