"""Exact weighted transfer estimate for the decimal mask missing five."""
from fractions import Fraction
from math import isqrt
from fourier_bound import DIGITS, SCALE, ceiling, cos_upper, pi_bounds

CELLS = 2400
BOUND = Fraction(253, 125)


def mask_bounds():
    """Bounds for |G| on each of the 10*CELLS closed inverse cells."""
    lower_pi, upper_pi = pi_bounds()
    modulus = 20*CELLS
    cosines = [cos_upper(j, modulus, lower_pi) for j in range(modulus//2+1)]
    pairs = [sum(d+h in DIGITS for d in DIGITS) for h in range(1, 10)]
    margin = ceiling(SCALE*4*upper_pi/CELLS)
    table = []
    for k in range(10*CELLS):
        # The cell has midpoint (2k+1)/(20*CELLS).
        square = len(DIGITS)*SCALE
        for h, multiplicity in enumerate(pairs, 1):
            j = (2*k+1)*h % modulus
            square += 2*multiplicity*cosines[min(j, modulus-j)]
        assert square >= 0
        v = square*SCALE
        root = isqrt(v)
        table.append(root+(root*root < v)+margin)
    return table


def main():
    mask = mask_bounds()

    def apply(weights):
        return [sum(mask[k]*weights[k//10] for k in range(i, 10*CELLS, CELLS))
                for i in range(CELLS)]

    # These iterations find positive integer weights. Only the final exact
    # inequalities are needed to prove the estimate.
    weights = [SCALE]*CELLS
    for _ in range(16):
        image = apply(weights)
        largest = max(image)
        weights = [max(1, z*SCALE//largest) for z in image]
    image = apply(weights)
    assert min(weights) > 0
    upper = max(Fraction(z, 10*SCALE*w) for z, w in zip(image, weights))
    assert upper < BOUND
    print("cells", CELLS, "positive weight range", min(weights), max(weights))
    print("maximum certified row ratio", upper)
    print("strict transfer bound", BOUND)


if __name__ == "__main__":
    main()
