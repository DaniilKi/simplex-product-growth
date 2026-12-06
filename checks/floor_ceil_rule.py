"""Item 21: the 'exact rule for every n' of the repository note docs/fixed-dimension.md (compare only the balanced partitions with
k = floor(n/13) and k = ceil(n/13) factors, k >= 1) against the exact optimiser O_n (exact DP over all positive parts), 2 <= n <= NMAX.
This gives a uniform description of O_n without the 'table for n <= 99'.  Prints PASS/FAIL."""
import sys
from fractions import Fraction as Fr
from common import c_exact as c
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 330
best = [(Fr(1), {()})]
for n in range(1, NMAX + 1):
    bv, bs = Fr(0), set()
    for d in range(1, n + 1):
        v = best[n - d][0] * c(d)
        if v > bv: bv, bs = v, set()
        if v == bv:
            for s in best[n - d][1]: bs.add(tuple(sorted(s + (d,))))
    best.append((bv, bs))
bad = []
for n in range(2, NMAX + 1):
    ks = sorted({k for k in (n // 13, -(-n // 13)) if k >= 1})
    cands = []
    for k in ks:
        m, j = divmod(n, k)
        P = tuple(sorted([m] * (k - j) + [m + 1] * j))
        v = Fr(1)
        for d in P: v *= c(d)
        cands.append((v, P))
    cands.sort(reverse=True)
    assert len(best[n][1]) == 1
    O = next(iter(best[n][1]))
    if cands[0][1] != O or (len(cands) > 1 and cands[0][0] == cands[1][0]): bad.append((n, O, cands[0][1]))
print("NMAX =", NMAX, " mismatches:", bad[:5])
print("PASS" if not bad else "FAIL")
sys.exit(1 if bad else 0)
