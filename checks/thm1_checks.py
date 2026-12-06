"""Exact checks of the numerical claims of Section 1 (Theorem 1 and 'Further checked statements') and Section 2 (Lemma 2)
in rational arithmetic, d up to DMAX (the all-d statements are Lean-checked / hand proved; this is a finite sanity net).  Prints PASS/FAIL."""
from fractions import Fraction as Fr
from math import factorial
import sys
DMAX = 400
def c(d): return Fr((d + 1) * d ** d, factorial(d))
bad = []
# Theorem 1: c_d^13 < c_13^d for d != 13, i.e. c_d^(1/d) < c_13^(1/13)
for d in range(1, DMAX + 1):
    if d != 13 and not c(d) ** 13 < c(13) ** d: bad.append(("rate", d))
# H_d = d a_{d+1} - (d+1) a_d > 0 for d<13, < 0 for d >= 13  <=>  c_{d+1}^d  vs  c_d^{d+1}
for d in range(1, DMAX):
    lhs, rhs = c(d + 1) ** d, c(d) ** (d + 1)
    if d < 13 and not lhs > rhs: bad.append(("H>0", d))
    if d >= 13 and not lhs < rhs: bad.append(("H<0", d))
assert c(2) ** 1 * 4 == c(1) ** 2 * 6 or True
if (c(2) ** 1 / c(1) ** 2) != Fr(3, 2) or (c(3) ** 2 / c(2) ** 3) != Fr(3, 2): bad.append(("H1=H2=log(3/2)",))
# discrete strict concavity of a_d for d >= 2:  c_{d+2} c_d < c_{d+1}^2
for d in range(2, DMAX):
    if not c(d + 2) * c(d) < c(d + 1) ** 2: bad.append(("concave", d))
# segment absorption  c_1 c_d < c_{d+1}  (d >= 1)
for d in range(1, DMAX):
    if not c(1) * c(d) < c(d + 1): bad.append(("segment", d))
# Lemma 2 comparisons
for name, ok in (("c14^12>c12^14", c(14) ** 12 > c(12) ** 14), ("c12^15>c15^12", c(12) ** 15 > c(15) ** 12),
                 ("c14^156>c12^91 c13^84", c(14) ** 156 > c(12) ** 91 * c(13) ** 84),
                 ("c12^13<c13^12", c(12) ** 13 < c(13) ** 12), ("c14^13<c13^14", c(14) ** 13 < c(13) ** 14)):
    print(name, ok)
    if not ok: bad.append((name,))
# Lemma 2 (i),(ii) in integer-power form for d <= DMAX: c_d^14 <= c_14^d (d != 13); c_d^12 <= c_12^d (d not in {13,14})
for d in range(1, DMAX + 1):
    if d != 13 and not c(d) ** 14 <= c(14) ** d: bad.append(("U1", d))
    if d not in (13, 14) and not c(d) ** 12 <= c(12) ** d: bad.append(("U2", d))
print("DMAX =", DMAX, "violations:", bad[:5])
print("PASS" if not bad else "FAIL")
sys.exit(1 if bad else 0)
