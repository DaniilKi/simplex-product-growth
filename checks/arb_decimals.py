"""Independent re-derivation of every decimal of paper 08 with python-flint (arb balls, certified), not mpmath.
Checks: kappa, gamma, gamma_12, the case (c) values, the table of kappa_s (exchanges), the case (d) minimum, the factor 8.7,
V(P)/M_59, and that every claimed decimal is reproduced to the printed number of digits with rigorous enclosures.
Exact rational DP (python Fractions) supplies B_F(m); arb supplies the logarithms.   Prints PASS / FAIL."""
import sys
from fractions import Fraction as Fr
from math import factorial
from functools import lru_cache
from itertools import product
from collections import Counter
from flint import arb, fmpq, ctx
ctx.prec = 400

def c(d): return Fr((d + 1) * d ** d, factorial(d))
def A_(x): return arb(fmpq(x.numerator, x.denominator))
def lg(x): return A_(x).log()
def lgc(d): return lg(c(d))
fails = []
def chk(name, val, printed, digits):
    """val: arb ball; printed: decimal string.  Rigorous: |val - printed| < half a unit in the last printed digit."""
    from decimal import Decimal
    dp = Decimal(printed)
    e = int(dp.as_tuple().exponent)
    pv = arb(int(dp.scaleb(-e))) * arb(10) ** e          # the printed number as an arb
    ok = abs(val - pv) < arb(1) / 2 * arb(10) ** e
    print(f"{name:28s} computed {val.str(25, radius=False)}  printed {printed}  {'ok' if ok else 'MISMATCH'}")
    if not ok: fails.append(name)

W = c(11) * c(12) ** 4 / (c(14) * c(15) ** 3)
kappa = lg(W) / 59
chk("kappa", kappa, "0.00000106345670400913587", 0)
gam = lgc(14) / 14 * -1 + lgc(13) / 13        # gamma_14 = log(rho13/rho14)
gam12 = lgc(13) / 13 - lgc(12) / 12
chk("gamma = gamma_14", gam, "0.0000553873636", 0)
chk("gamma_12", gam12, "0.000120710972", 0)
print("gamma_14 < gamma_12 :", gam < gam12, "; gamma_12 > 2 gamma_14 :", gam12 > 2 * gam)
assert gam < gam12 and gam12 > 2 * gam
# case (c): gamma - 12 a gamma_12 / (182 - 14 a)
for a, pr in zip((1, 2, 3, 4), ("0.000046765", "0.000036575", "0.000024347", "0.0000094022")):
    v = gam - 12 * a * gam12 / (182 - 14 * a)
    chk(f"case (c) a={a}", v, pr, 0)
# table of exchanges
ex = {"0-6": ({13: 14}, {14: 13}), "7": ({14: 7}, {12: 6, 13: 2}), "8": ({14: 8}, {12: 5, 13: 4}), "9": ({12: 4, 13: 6}, {14: 9}),
      "10": ({12: 3, 13: 8}, {14: 10}), "11": ({12: 2, 13: 10}, {14: 11}), "12": ({12: 1, 13: 12}, {14: 12})}
prn = {"0-6": ("0.0000553873636", 182), "7": ("0.0000332982482", 98), "8": ("0.0000092792283", 112), "9": ("0.0000094022316", 126),
       "10": ("0.0000243473995", 140), "11": ("0.0000365752642", 154), "12": ("0.0000467651514", 168)}
kap = {}
for k, (src, tgt) in ex.items():
    ds = sum(d * m for d, m in src.items()); dt = sum(d * m for d, m in tgt.items())
    assert ds == dt == prn[k][1], (k, ds, dt)
    num = sum(m * lgc(d) for d, m in src.items()) - sum(m * lgc(d) for d, m in tgt.items())
    kap[k] = num / ds
    chk("kappa_s " + k, kap[k], prn[k][0], 0)
ratio = min(kap.values()) / kappa
print("min kappa_s / kappa =", ratio.str(12), "(paper: at least 8.7)")
assert ratio > arb("8.7")
# V(P)/M_59
r = (c(14) * c(15) ** 3) / (c(11) * c(12) ** 4)
chk("V(P)/M_59", A_(r), "0.99993725802", 0)

# case (d) minimum over the finite family, rigorous enclosure of each log, exact B_F by DP
@lru_cache(None)
def B(m, F):
    if m == 0: return Fr(1)
    best = Fr(0)
    for d in range(1, m + 1):
        if d in F: continue
        r_ = B(m - d, F)
        if r_: best = max(best, c(d) * r_)
    return best
fam = []
for b, a in ((14, 8), (12, 4)):
    for u in range(1, a + 1):
        fam.append(((b,), (u,)))               # A = b^u, v = 0 ; T avoids b
for a in range(1, 5):
    for u in range(1, a + 1):
        for v in range(1, 14 - 2 * a):
            fam.append(((12, 13), (u, v)))
mn = None
for F, mult in fam:
    A = {F[i]: mult[i] for i in range(len(F))}
    m = sum(d * k for d, k in A.items())
    vA = Fr(1)
    for d, k in A.items(): vA *= c(d) ** k
    bt = B(m, frozenset(F))
    val = lg(vA / bt) / m
    if mn is None or val < mn[0]: mn = (val, A, m)
print("case (d): number of (A,F) in family, counted once per residue s:", len(fam))
_distinct = {(F, mult) for F, mult in fam}
print("case (d): number of distinct (A,F):", len(_distinct))
assert len(fam) == 82 and len(_distinct) == 44
chk("case (d) min", mn[0], "0.0000092792283", 0)
print("  attained at A =", mn[1])
assert mn[1] == {14: 8}
print("PASS" if not fails else "FAIL " + str(fails))
sys.exit(1 if fails else 0)
