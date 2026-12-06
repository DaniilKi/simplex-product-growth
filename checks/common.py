"""Shared exact helpers for the simplex-08 hardening checks (independent of the paper's scripts)."""
from fractions import Fraction
from math import factorial, lgamma, log
import itertools

def c_exact(d):
    return Fraction((d + 1) * d ** d, factorial(d))

def a_float(d):
    # log c_d in double precision via lgamma (no sharing with the paper's code, which uses mpmath)
    return log(d + 1) + d * log(d) - lgamma(d + 1)

# W = c11 c12^4 / (c14 c15^3); kappa = log W / 59
def W_exact():
    return c_exact(11) * c_exact(12) ** 4 / (c_exact(14) * c_exact(15) ** 3)

def kappa_float():
    return (a_float(11) + 4 * a_float(12) - a_float(14) - 3 * a_float(15)) / 59

def residue_rule(n):
    """Towell's rule, valid (and used by Theorem 3) for n >= 100."""
    q, s = divmod(n, 13)
    if s <= 8:
        return tuple(sorted([14] * s + [13] * (q - s)))
    return tuple(sorted([12] * (13 - s) + [13] * (q + s - 12)))
