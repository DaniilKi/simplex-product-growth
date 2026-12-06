"""Per-residue sharp constants for n>=100 (terminal lists with h=14 thirteens) and
an independent knapsack cross-check of the global theorem (floating point, margin 1e-4*kappa)."""
import sys
from fractions import Fraction as Fr
from math import factorial, log
from itertools import product
from collections import Counter
from functools import lru_cache
def c(d): return Fr((d+1)*d**d, factorial(d))
@lru_cache(None)
def best(m, F):
    if m == 0: return Fr(1)
    b = Fr(0)
    for d in range(1, m+1):
        if d in F: continue
        r = best(m-d, F)
        if r: b = max(b, r*c(d))
    return b
def lg(x): return log(x.numerator)-log(x.denominator) if x.numerator < 10**300 and x.denominator < 10**300 else float(__import__('mpmath').log(__import__('mpmath').mpf(x.numerator)/x.denominator))
from mpmath import mp, mpf, log as mlog
mp.dps = 40
def mlg(x): return mlog(mpf(x.numerator)/mpf(x.denominator))
kappa = mlg(c(11)*c(12)**4/(c(14)*c(15)**3))/59
rows = []
for s in range(13):
    if s <= 8: a, b = s, 14
    else: a, b = 13-s, 12
    O = (b,)*a + (13,)*14
    cnt = Counter(O); sizes = sorted(cnt); best_loss = None
    for mult in product(*[range(cnt[d]+1) for d in sizes]):
        A = [d for d, k in zip(sizes, mult) for _ in range(k)]
        m = sum(A)
        if not m: continue
        vT = best(m, frozenset(A))
        if not vT: continue
        vA = Fr(1)
        for d in A: vA *= c(d)
        loss = mlg(vA/vT)/m
        if best_loss is None or loss < best_loss[0]: best_loss = (loss, m, tuple(sorted(Counter(A).items())))
    rows.append((s, sum(O), best_loss)); 
    print(s, "n=", sum(O), "D=", best_loss[1], "loss/dim=", mp.nstr(best_loss[0], 12), "A=", best_loss[2])
    assert best_loss[0] > kappa
# global minimum over residues
print("min over residues:", mp.nstr(min(r[2][0] for r in rows), 12))
# knapsack cross-check: max over partitions P of  log V(P) + k * D(P)  <= log M_n, k = kappa*(1-1e-4)
import math
lc = [0.0]+[float(mlg(c(d))) for d in range(1, 400)]
k = float(kappa)*(1-1e-4)
def rule(n):
    q, s = divmod(n, 13)
    if n < 100: return None
    return Counter({14: s, 13: q-s}) if s <= 8 else Counter({12: 13-s, 13: q+s-12})
def optimal(n):
    # unconstrained DP for log-optimal partition (floats) with reconstruction
    return None
N = int(sys.argv[1]) if len(sys.argv) > 1 else 120
bestlog = [0.0]+[0.0]*N; choice = [0]*(N+1)
for n in range(1, N+1):
    bv = -1
    for d in range(1, n+1):
        v = bestlog[n-d]+lc[d]
        if v > bv+1e-12: bv, choice[n] = v, d
    bestlog[n] = bv
def Opart(n):
    cnt = Counter(); 
    while n: cnt[choice[n]] += 1; n -= choice[n]
    return cnt
bad = 0
for n in range(2, N+1):
    O = Opart(n)
    NEG = -1e18
    dp = [NEG]*(n+1); dp[0] = 0.0
    for d in range(1, n+1):
        o = O.get(d, 0); new = dp[:]
        for tot in range(0, n+1):
            if dp[tot] == NEG: continue
            p = 1
            while tot+p*d <= n:
                val = dp[tot]+p*lc[d]+k*d*abs(p-o)/2
                if val > new[tot+p*d]: new[tot+p*d] = val
                p += 1
        # parts with p=0 contribute k*d*o/2
        dp = [ (x + k*d*o/2) if x != NEG else NEG for x in dp ] if False else new
        # add the p=0 penalty separately: handled below
    # recompute properly: include p=0 term
    dp = [NEG]*(n+1); dp[0] = 0.0
    for d in range(1, n+1):
        o = O.get(d, 0); new = [NEG]*(n+1)
        for tot in range(0, n+1):
            if dp[tot] == NEG: continue
            p = 0
            while tot+p*d <= n:
                val = dp[tot]+p*lc[d]+k*d*abs(p-o)/2
                if val > new[tot+p*d]: new[tot+p*d] = val
                p += 1
        dp = new
    if dp[n] > bestlog[n]+1e-9: bad += 1; print("VIOLATION at n", n, dp[n]-bestlog[n])
print("knapsack cross-check n=2..%d: violations %d" % (N, bad))
assert bad == 0
print("PASS")
