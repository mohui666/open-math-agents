"""Rational enclosure for the maximum of the rectangular L-shape score."""
from fractions import Fraction as F


def log_inverse_bounds(x, terms=40):
    """Enclose log(1/x), for 0 < x < 1, using the atanh series."""
    u = (1 - x) / (1 + x)
    lower = 2 * sum(u ** (2*j + 1) / (2*j + 1) for j in range(terms))
    tail = 2 * u ** (2*terms + 1) / ((2*terms + 1) * (1 - u*u))
    return lower, lower + tail


def atan_bounds(x, terms=24):
    partial = sum((-1)**j * x**(2*j + 1) / (2*j + 1) for j in range(terms))
    next_sum = partial + (-1)**terms * x**(2*terms + 1) / (2*terms + 1)
    return min(partial, next_sum), max(partial, next_sum)


def derivative_and_q_bounds(x):
    lo, hi = log_inverse_bounds(x)
    q_lo, q_hi = 1 - x*x*(1 + hi)/2, 1 - x*x*(1 + lo)/2
    assert q_lo > 0
    slope = 1 - 2*x/(1+x) - x/(2+x)
    return (slope - x*x*(1+2*hi)/(2*q_lo),
            slope - x*x*(1+2*lo)/(2*q_hi), q_lo, q_hi)


def main():
    left, right = F('0.39762480870'), F('0.39762480872')
    dl, _, q_lo, q_hi = derivative_and_q_bounds(left)
    _, dr, _, _ = derivative_and_q_bounds(right)
    assert dl > 0 > dr
    a, b = atan_bounds(F(1,5))
    c, d = atan_bounds(F(1,239))
    pi_lo, pi_hi = 16*a - 4*d, 16*b - 4*c
    denominator = 2*(1+left)**2*(2+left)
    lower = pi_lo*left*q_lo/denominator
    upper = pi_hi*right*q_hi/denominator
    assert F('0.1130961572') < lower <= upper < F('0.1130961573')
    print('0.39762480870 < maximising x < 0.39762480872')
    print('0.1130961572 < maximum score < 0.1130961573')


if __name__ == '__main__':
    main()
