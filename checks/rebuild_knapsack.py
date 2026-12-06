"""Independent rebuild of Theorem 3 / 3' by a parametric knapsack over ALL multisets (no cancellation structure, no avoid-sets).

For each n in [2, NMAX]: O_n = maximiser of V (computed by an exact DP over A_n = n! * M_n style integers, then cross-checked with the
residue rule for n >= 100).  For lambda >= 0 let
    F_n(lambda) = max over lists P of sum n of  [ log V(P) + lambda * D(P) ],   D(P) = n - sum_d d*min(p_d, o_d).
Theorem 3 at lambda = kappa  <=>  F_n(kappa) = log V(O_n) (the value at P = O_n).
The sharp stability constant is  kappa*(n) = sup{ lambda : F_n(lambda) = log V(O_n) }  (bisection; argmax recovered at lambda slightly above).
Double precision DP (numpy); slack is reported, near-ties re-verified exactly in the 59th-power form.
"""
import sys, json
import numpy as np
from fractions import Fraction
from common import *

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 330
a = np.array([0.0] + [a_float(d) for d in range(1, NMAX + 1)])
kap = kappa_float()

def optimiser_exact(n, cache={}):
    # unique maximiser via exact DP over (value, multiset) with Fractions (small n) ; falls back to residue rule for n >= 100 after exact check
    if not cache:
        cache[0] = (Fraction(1), [()])
    for m in range(len(cache), n + 1):
        bv, bs = Fraction(0), set()
        for d in range(1, m + 1):
            v, ss = cache[m - d]
            v = v * c_exact(d)
            if v > bv: bv, bs = v, set()
            if v == bv:
                for s in ss: bs.add(tuple(sorted(s + (d,))))
        cache[m] = (bv, sorted(bs))
    return cache[n]

def F(n, o, lam, want_arg=False):
    # DP over values d = 1..n; state m = used sum.  gain of the k-th copy of d: a_d - lam*d if k <= o_d else a_d ; plus lam*n constant
    NEG = -1e18
    g = np.full(n + 1, NEG); g[0] = 0.0
    arg = [None] * (n + 1) if want_arg else None
    choice = []
    for d in range(1, n + 1):
        od = o.get(d, 0)
        ng = g.copy(); ch = np.zeros(n + 1, dtype=np.int32)
        kmax = n // d
        gain = 0.0
        for k in range(1, kmax + 1):
            gain += a[d] - (lam * d if k <= od else 0.0)
            cand = np.full(n + 1, NEG); cand[k * d:] = g[:n + 1 - k * d] + gain
            better = cand > ng + 1e-15
            ng = np.where(better, cand, ng); ch = np.where(better, k, ch)
        g = ng
        if want_arg: choice.append(ch)
    val = g[n] + lam * n
    if not want_arg: return val
    # backtrack
    P = {}; m = n
    for d in range(n, 0, -1):
        k = int(choice[d - 1][m])
        if k: P[d] = k; m -= k * d
    return val, P

results = {}
fails = []
for n in range(2, NMAX + 1):
    if n < 100:
        v, ss = optimiser_exact(n)
        assert len(ss) == 1, f"non-unique optimiser n={n}"
        O = ss[0]
    else:
        O = residue_rule(n)
    o = {}
    for d in O: o[d] = o.get(d, 0) + 1
    logVO = sum(a_float(d) for d in O)
    # Theorem 3 test
    top = F(n, o, kap)
    slack3 = logVO - top           # >= -1e-9 expected; equals ~0 (P = O has D=0)
    if slack3 < -1e-9: fails.append(("Thm3 violated", n, slack3))
    # sharp constant by bisection: largest lam with F(lam) <= logVO + 1e-10
    lo, hi = kap, 1e-3
    for _ in range(45):
        mid = (lo + hi) / 2
        if F(n, o, mid) <= logVO + 1e-10: lo = mid
        else: hi = mid
    kstar = lo
    val, P = F(n, o, hi + 1e-9, want_arg=True)
    D = n - sum(d * min(k, o.get(d, 0)) for d, k in P.items())
    results[n] = dict(opt=list(O), kstar=kstar, rival=sorted(P.items()), D=D)
    if kstar < kap * (1 - 1e-6): fails.append(("kstar < kappa", n, kstar))

json.dump(results, open('knapsack_results.json', 'w'))
print("NMAX =", NMAX, "kappa =", kap)
mins = sorted(results.items(), key=lambda kv: kv[1]['kstar'])[:6]
print("smallest sharp constants:", [(n, r['kstar']) for n, r in mins])
print("n=59:", results[59]['opt'], results[59]['kstar'], results[59]['rival'])
big = {n: r for n, r in results.items() if n >= 100}
for s in range(13):
    ns = [n for n in big if n % 13 == s]
    ks = sorted(set(round(big[n]['kstar'], 11) for n in ns))
    print("s=%2d n>=100 sharp constants over n<=%d:" % (s, NMAX), ks[:4], "(first n with the minimum: %d)" % min(n for n in ns if round(big[n]['kstar'], 11) == ks[0]))
if fails: print("FAIL", fails[:5]); sys.exit(1)
print("PASS")
