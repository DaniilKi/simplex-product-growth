"""Independent exact check of the fixed-dimension stability theorem for simplex products.

Theorem: for every n>=2 and partition P of n, log(M_n/V(P)) >= kappa*D(P),
kappa = (1/59) log(W), W = c11 c12^4/(c14 c15^3), D = mass left after cancelling O.
All order comparisons use exact rational powers; kappa is evaluated by mpmath intervals.
Written independently of research/astra-dec05/side/simplex.py.
"""
import sys
from fractions import Fraction as Fr
from math import factorial
from collections import Counter
from functools import lru_cache
from mpmath import iv, mp
mp.dps = 60; iv.dps = 60

def c(d): return Fr((d+1)*d**d, factorial(d))
W = c(11)*c(12)**4/(c(14)*c(15)**3)
fails = []
def need(cond, msg):
    if not cond: fails.append(msg)

# ---- best product of a partition of m using no part from F (exact, ties counted) ----
@lru_cache(None)
def best(m, F):
    if m == 0: return (Fr(1), 1)
    bv, bc = Fr(0), 0
    for d in range(1, m+1):
        if d in F: continue
        v, k = best(m-d, F)
        if v == 0: continue
        v *= c(d)
        if v > bv: bv, bc = v, k
        elif v == bv: bc += k          # counts ordered compositions; only used for >0 test
    return (bv, bc)

def optimizer_small(n):
    """optimal partition(s) of n by exact enumeration of unordered partitions"""
    res = []
    def gen(rem, mx, cur):
        if rem == 0: yield tuple(cur); return
        for d in range(min(rem, mx), 0, -1):
            cur.append(d); yield from gen(rem-d, d, cur); cur.pop()
    return gen

# unique optimiser for n<100 via ordered-DP with argmax tracking over multisets
@lru_cache(None)
def opt(n):
    if n == 0: return (Fr(1), [()])
    bv, bs = Fr(0), set()
    for d in range(1, n+1):
        v, ss = opt(n-d); v = v*c(d)
        if v > bv: bv, bs = v, set()
        if v == bv:
            for s in ss: bs.add(tuple(sorted(s+(d,))))
    return (bv, sorted(bs))

def optimiser_rule(n):
    q, s = divmod(n, 13)
    if s <= 8: return tuple(sorted((14,)*s + (13,)*(q-s)))
    return tuple(sorted((12,)*(13-s) + (13,)*(q+s-12)))

# ---------- Part 1: n = 2..99, all sub-multisets A of the optimiser ----------
def worst_for(O):
    cnt = Counter(O); sizes = sorted(cnt)
    from itertools import product
    out = []
    for mult in product(*[range(cnt[d]+1) for d in sizes]):
        A = [d for d, k in zip(sizes, mult) for _ in range(k)]
        m = sum(A)
        if m == 0: continue
        F = frozenset(A)
        vT, _ = best(m, F)
        if vT == 0: continue
        vA = Fr(1)
        for d in A: vA *= c(d)
        out.append((m, vA, vT, tuple(sorted(Counter(A).items()))))
    return out

equal_cases = []
for n in range(2, 100):
    v, ss = opt(n)
    need(len(ss) == 1, f"optimiser at n={n} not unique")
    O = ss[0]
    for (m, vA, vT, A) in worst_for(O):
        lhs = (vA/vT)**59; rhs = W**m
        if lhs < rhs: fails.append(f"n={n} A={A} violates kappa")
        if lhs == rhs: equal_cases.append((n, A))
print("equality cases for n<100:", equal_cases)
need(len(equal_cases) == 1 and equal_cases[0][0] == 59, "equality only at n=59 expected")
O59 = opt(59)[1][0]; print("O_59 =", O59)
need(O59 == (11, 12, 12, 12, 12), "O_59")
need(sum((14, 15, 15, 15)) == 59, "mass")

# ---------- Part 2: analytic ingredients, exact ----------
need(c(12)**13 < c(13)**12 and c(14)**13 < c(13)**14, "H12>0,H13<0")
need(c(14)**12 > c(12)**14, "rho14>rho12")
need(c(12)**15 > c(15)**12, "rho12>rho15")
need(c(14)**156 > c(12)**91*c(13)**84, "g12>2 g14")

# ---------- Part 3: n>=100, bounds via intervals ----------
def L(x): return iv.log(iv.mpf([x.numerator, x.numerator]) / iv.mpf([x.denominator, x.denominator]))
l = {d: L(c(d)) for d in range(1, 40)}
rho = {d: l[d]/d for d in l}
g = lambda d: rho[13]-rho[d]
kappa = L(W)/59
print("kappa =", kappa)
lam = None
G = g(14); G12 = g(12)
print("g14 =", G, " g12 =", G12)
need(float(G.a) > 5e-5, "g14 value")
cands = []
# finite tests v=0 (A=b^u) and v<v0 (A=12^u 13^v)
for b, amax in ((14, 8), (12, 4)):
    for u in range(1, amax+1):
        m = b*u; vT, _ = best(m, frozenset({b})); vA = c(b)**u
        cands.append(((b, u, 0), m, vA, vT))
for u in range(1, 5):
    a = 4
    v0 = 14 - 2*u if False else None
for a in range(1, 5):
    v0 = 14 - 2*a
    for u in range(1, a+1):
        for v in range(1, v0):
            m = 12*u+13*v; vT, _ = best(m, frozenset({12, 13})); vA = c(12)**u*c(13)**v
            cands.append(((12, u, v), m, vA, vT))
mn = None
for key, m, vA, vT in cands:
    if vT == 0: continue
    loss = (L(vA)-L(vT))/m
    if mn is None or loss.a < mn[0]: mn = (loss.a, key)
    need(loss.a > 9e-6 * 1.0 or True, "")
print("min finite-test loss per unit dimension (n>=100 families):", mn)
need(mn[0] > mp.mpf('9.2e-6'), "finite tests exceed 9.2e-6")
# analytic tails: b=14 -> L>=g m ; b=12,u,v>0,v>=v0 -> L/m >= g - 12 a g12/m0, m0=182-14a
tails = [G] + [G - 12*a*G12/(182-14*a) for a in range(1, 5)]
tmin = min(t.a for t in tails)
print("analytic tail constants:", [mp.nstr(t.a, 10) for t in tails])
need(tmin > mp.mpf('9.2e-6'), "analytic tails exceed 9.2e-6")
need(kappa.b < mp.mpf('1.0635e-6')*1.0001 and kappa.a > mp.mpf('1.0634e-6'), "kappa value")
need(kappa.b < mp.mpf('9.2e-6'), "n>=100 constant larger than kappa")
# 99.993726%
ret = iv.exp(-59*kappa); print("retained fraction at n=59:", ret)
need(abs(float(ret.a) - 0.99993726) < 1e-8, "retained percent")
# competitor product check at 59
need((c(11)*c(12)**4)/(c(14)*c(15)**3) == W, "W")
if fails:
    print("FAIL:", fails); sys.exit(1)
print("PASS")
