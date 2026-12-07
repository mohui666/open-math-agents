"""An exact ceiling for the one-digit Fourier mask, using rational arithmetic only."""
from fractions import Fraction
from math import factorial, isqrt

DIGITS = tuple(d for d in range(10) if d != 5)
GRID = 2048
SCALE = 10**9


def ceiling(x):
    return -(-x.numerator // x.denominator)


def arctan_bounds(inverse, terms=8):
    """Alternating arctan(1/inverse) partial sums bracket the true value."""
    assert terms % 2 == 0
    lower = sum(Fraction((-1)**i, (2*i + 1) * inverse**(2*i + 1)) for i in range(terms))
    return lower, lower + Fraction(1, (2*terms + 1) * inverse**(2*terms + 1))


def pi_bounds():
    # Machin's identity follows from tan(4 arctan(1/5) - arctan(1/239)) = 1.
    a, b = arctan_bounds(5)
    c, d = arctan_bounds(239)
    lower, upper = Fraction(314159, 100000), Fraction(22, 7)
    assert lower < 16*a - 4*d and 16*b - 4*c < upper
    return lower, upper


def cos_upper(k, modulus, pi_lower):
    """Upper bound scaled by SCALE, for cos(2*pi*k/modulus) on half the circle."""
    x = 2*pi_lower*k/modulus
    # Cosine decreases on [0,pi]. The even Taylor truncation at degree 20 is an upper bound.
    polynomial = sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(11))
    return ceiling(SCALE*polynomial)


def main():
    pi_lower, pi_upper = pi_bounds()
    modulus = 10*GRID
    cosines = [cos_upper(k, modulus, pi_lower) for k in range(modulus//2 + 1)]
    pairs = [sum(d+h in DIGITS for d in DIGITS) for h in range(1, 10)]

    def upper_norm(k):
        square = len(DIGITS)*SCALE
        for h, multiplicity in enumerate(pairs, start=1):
            j = k*h % modulus
            square += 2*multiplicity*cosines[min(j, modulus-j)]
        assert square >= 0
        scaled_square = square*SCALE
        root = isqrt(scaled_square)
        return root + (root*root < scaled_square)

    table = [upper_norm(k) for k in range(modulus)]
    grid_max = max(sum(table[t+a*GRID] for a in range(10)) for t in range(GRID))
    # Every t is within 1/(2*GRID) of a grid point on the circle. The average
    # mask has Lipschitz constant at most 2*pi*sum(DIGITS)/10 = 8*pi.
    continuous = Fraction(grid_max, 10*SCALE) + 4*pi_upper/GRID
    assert continuous < Fraction(127, 50)
    print("Grid maximum at scale 10*SCALE:", grid_max)
    print("Uniform rational upper bound:", continuous)
    print("Certified mask average < 127/50.")


if __name__ == "__main__":
    main()
