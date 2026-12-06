"""Independent rebuild of Theorem 3 for 2 <= n <= NMAX by FULL ENUMERATION of all partitions (no DP, no cancellation structure).

For each n: enumerate every partition P of n (parts >= 1), find the maximisers of V by exact Fraction comparison of the
leading candidates, then check  log V(O_n) - log V(P) >= kappa * D(P)  for every P, D(P) = n - sum_d d*min(p_d,o_d).
Doubles screen (slack < 1e-9 flagged); every flagged partition is re-checked in exact rational arithmetic in the 59th-power form
(V(O)/V(P))^59 >= W^D.   Prints PASS/FAIL.
"""
import sys
from fractions import Fraction
from math import log
from common import *

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 56
kap = kappa_float()
W = W_exact()
a = [0.0] + [a_float(d) for d in range(1, NMAX + 1)]
bad = []; flagged_total = 0; eq_cases = []; minslack = {}

def partitions(n, mx):
    # yields partitions as lists of (part, mult) pairs, parts decreasing
    if n == 0:
        yield []
        return
    for d in range(min(n, mx), 0, -1):
        for k in range(n // d, 0, -1):
            for rest in partitions(n - d * k, d - 1):
                yield [(d, k)] + rest

for n in range(2, NMAX + 1):
    # pass 1: maximiser(s) by float, then exact
    best = -1.0; cands = []
    for P in partitions(n, n):
        v = sum(k * a[d] for d, k in P)
        if v > best + 1e-9: best = v; cands = [P]
        elif v > best - 1e-9: cands.append(P)
    def exactV(P):
        r = Fraction(1)
        for d, k in P: r *= c_exact(d) ** k
        return r
    cands.sort(key=exactV, reverse=True)
    O = cands[0]
    assert len(cands) == 1 or exactV(cands[0]) > exactV(cands[1]), f"optimiser not unique at n={n}"
    o = dict(O); VO = exactV(O)
    ms = None
    for P in partitions(n, n):
        D = n - sum(d * min(k, o.get(d, 0)) for d, k in P)
        if D == 0:
            if P != O and True:
                # P == O as multiset iff D == 0 (equal sums)
                bad.append(("D=0 but P!=O", n, P))
            continue
        loss = best - sum(k * a[d] for d, k in P)
        slack = loss - kap * D
        if ms is None or slack < ms[0]: ms = (slack, P, D)
        if slack < 1e-9:
            flagged_total += 1
            lhs = (VO / exactV(P)) ** 59; rhs = W ** D
            if lhs < rhs: bad.append(("exact violation", n, P))
            if lhs == rhs: eq_cases.append((n, P))
    minslack[n] = ms
print("NMAX =", NMAX, " kappa(double) =", kap)
print("equality cases (n, P) found:", eq_cases)
worst = min(minslack.items(), key=lambda kv: kv[1][0])
print("smallest slack over n<=NMAX:", worst[0], worst[1][0], worst[1][1])
print("flagged near-ties re-checked exactly:", flagged_total)
if NMAX >= 59:
    assert any(n == 59 for n, _ in eq_cases), "expected equality at n=59"
if bad: print("FAIL", bad[:5]); sys.exit(1)
print("PASS")
