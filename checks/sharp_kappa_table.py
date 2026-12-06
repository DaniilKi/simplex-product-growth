"""Exact sharp stability constant kappa*(n) for every n in [2, NMAX]  (extension of Theorem 3).
   kappa*(n) = min over P != O_n of  log(V(O_n)/V(P)) / D(P)
             = min over non-empty sub-multisets A of O_n of  log( V(A) / B_{supp A}(sum A) ) / sum A,
   where B_F(m) = max V(T) over lists T of sum m avoiding the values in F (exact Fractions, exact DP).
   The logarithms are python-flint arb balls (400 bits); minima are certified (ball comparison) or reported as ties.
   O_n is recomputed by an exact DP over all positive parts (and compared with Towell's residue rule for n >= 100).
   Independent of the paper's scripts and of rebuild_knapsack.py (which finds the same numbers by bisection in floating point).
   Usage: python -X utf8 sharp_kappa_table.py [NMAX]  -> prints a table, writes sharp_kappa_table.json, PASS/FAIL."""
import sys, json, itertools
from fractions import Fraction as Fr
from collections import Counter
from functools import lru_cache
from flint import arb, fmpq, ctx
from common import c_exact as c, residue_rule
ctx.prec = 400
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 330
def lg(x): return arb(fmpq(x.numerator, x.denominator)).log()

# exact optimiser by DP over all positive parts: value and the set of maximisers
best = [(Fr(1), {()})]
for n in range(1, NMAX + 1):
    bv, bs = Fr(0), set()
    for d in range(1, n + 1):
        v = best[n - d][0] * c(d)
        if v > bv: bv, bs = v, set()
        if v == bv:
            for s in best[n - d][1]: bs.add(tuple(sorted(s + (d,))))
    best.append((bv, bs))
O = {}
for n in range(2, NMAX + 1):
    assert len(best[n][1]) == 1, f"non-unique optimiser n={n}"
    O[n] = list(next(iter(best[n][1])))
    if n >= 100: assert tuple(O[n]) == residue_rule(n), f"residue rule fails n={n}"
print("optimisers O_n computed exactly for 2 <= n <=", NMAX, "(unique; = residue rule for n >= 100)")

tabs = {}
def B(F, m):
    F = frozenset(F)
    if F not in tabs:
        t = [(Fr(1), ())]
        for mm in range(1, NMAX + 1):
            bv, arg = Fr(0), None
            for d in range(1, mm + 1):
                if d in F or t[mm - d][0] == 0: continue
                v = t[mm - d][0] * c(d)
                if v > bv: bv, arg = v, t[mm - d][1] + (d,)
            t.append((bv, arg))
        tabs[F] = t
    return tabs[F][m]

res = {}; fails = []
for n in range(2, NMAX + 1):
    cnt = Counter(O[n]); ks = sorted(cnt)
    cand = []
    for mult in itertools.product(*[range(cnt[k] + 1) for k in ks]):
        if not sum(mult): continue
        A = {k: m for k, m in zip(ks, mult) if m}
        m = sum(k * mm for k, mm in A.items())
        bt, arg = B(A.keys(), m)
        if bt == 0: continue
        vA = Fr(1)
        for k, mm in A.items(): vA *= c(k) ** mm
        val = lg(vA / bt) / m
        cand.append((val, A, m, arg))
    # certified minimum
    cand.sort(key=lambda t: float(t[0].mid()))
    mn = cand[0]
    close = [t for t in cand[1:] if not (t[0] > mn[0])]      # balls not separated from the minimum
    # such a candidate must be an exact tie (e.g. A = u copies of a block whose best rival is u copies of one rival): difference < 1e-80
    for t in close:
        if not (abs(t[0] - mn[0]) < arb(10) ** -80): fails.append(("unseparated minimum", n))
    res[n] = dict(kstar=float(mn[0].mid()), kstar_str=mn[0].str(20, radius=False), A=sorted(mn[1].items()), D=mn[2], T=sorted(Counter(mn[3]).items()))
json.dump(res, open('sharp_kappa_table.json', 'w'))
# cross-check against the floating-point knapsack (independent method)
try:
    kn = json.load(open('knapsack_results.json'))
    worst = 0
    for n in range(2, min(NMAX, max(int(k) for k in kn)) + 1):
        if res[n]['kstar'] < 5e-4:           # the knapsack bisection is capped at 1e-3
            worst = max(worst, abs(kn[str(n)]['kstar'] - res[n]['kstar']))
    print("max |kstar(exact) - kstar(knapsack bisection)| over common n:", worst)
    if worst > 2e-9: fails.append(("knapsack mismatch", worst))
except FileNotFoundError:
    print("knapsack_results.json not found: cross-check skipped")
mn = min(res.items(), key=lambda kv: kv[1]['kstar'])
print("global minimum of kstar(n): n =", mn[0], mn[1]['kstar_str'], "A =", mn[1]['A'], "T =", mn[1]['T'])
second = sorted((v['kstar'], n) for n, v in res.items() if n != 59)[:3]
print("next smallest:", second)
for n in (59, 72, 99, 100, 111, 112, 126, 140, 154, 168, 182):
    if n <= NMAX: print(" n=%3d kstar=%s D=%d A=%s T=%s" % (n, res[n]['kstar_str'], res[n]['D'], res[n]['A'], res[n]['T']))
# per residue (n >= 100): stabilisation
for s in range(13):
    seq = [(n, res[n]['kstar_str'][:12]) for n in range(100, NMAX + 1) if n % 13 == s]
    vals = []
    for n, k in seq:
        if not vals or vals[-1][1] != k: vals.append((n, k))
    print("s=%2d: constants by first n:" % s, vals)
print("PASS" if not fails else "FAIL %s" % fails[:5])
sys.exit(1 if fails else 0)
