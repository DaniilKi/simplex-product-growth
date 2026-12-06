"""Exact finite checks of the individual steps of the hand proof in ../FLOOR_CEIL_PROOF.md (floor/ceil rule, all n).
Each step of the proof is a statement for all d (resp. all n); the proof gives the all-d argument, this script re-checks
it with exact rational arithmetic for d <= DMAX and n <= NMAX and prints PASS/FAIL.
S1  r(d) = c_{d+1}/c_d = (d+2)(d+1)^(d-1)/d^d (closed form), r(1) = r(2) = 3
S2  r(d+1) < r(d) for d >= 2 (strict), r(d) > 5/2 (so r(d) > e > sqrt 6 > 2.449 is not needed beyond r > 5/2 > sqrt 6)
S3  merging: c_{d+1} > 2 c_d and c_{d+2} > 6 c_d  (no maximiser with >= 2 parts has a part 1 or 2)
S4  balancing: for 3 <= b <= a-2: c_{a-1} c_{b+1} > c_a c_b ; (tie only for (a,b) = (3,1): c_2^2 = c_3 c_1)
S5  slope signs: s_m = (m+1) a_m - m a_{m+1} < 0 iff c_m^(m+1) < c_{m+1}^m iff m <= 12 (never = 0), s_m increasing in m
S6  F_n(k) (balanced value with k parts) is strictly increasing in k up to floor(n/13)... check unimodality with peak at floor or ceil
S7  global optimum over ALL partitions (n <= 45) is balanced with k in {floor, ceil}, parts >= 3 when >= 2 parts
"""
import sys
from fractions import Fraction as Fr
from math import factorial
DMAX = 400; NMAX = 400
def c(d): return Fr((d+1)*d**d, factorial(d))
def r(d): return c(d+1)/c(d)
ok = True
def chk(name, cond):
    global ok
    print(name, 'ok' if cond else 'FAIL'); ok &= bool(cond)
chk('S1 closed form', all(r(d) == Fr((d+2)*(d+1)**(d-1), d**d) for d in range(1, DMAX+1)) and r(1) == 3 == r(2))
chk('S2 strict decrease d>=2', all(r(d+1) < r(d) for d in range(2, DMAX)))
chk('S2 r(d) > 5/2', all(r(d) > Fr(5, 2) for d in range(1, DMAX+1)))
chk('S3 merging', all(c(d+1) > 2*c(d) and c(d+2) > 6*c(d) for d in range(1, DMAX)))
chk('S4 balancing (b>=3)', all(c(a-1)*c(b+1) > c(a)*c(b) for b in range(3, 60) for a in range(b+2, 80)))
chk('S4 tie (3,1)', c(2)**2 == c(3)*c(1))
neg = [c(m)**(m+1) < c(m+1)**m for m in range(1, DMAX)]
pos = [c(m)**(m+1) > c(m+1)**m for m in range(1, DMAX)]
chk('S5 sign pattern', all(neg[m-1] for m in range(1, 13)) and all(pos[m-1] for m in range(13, DMAX)))
# s_m increasing: s_{m+1}-s_m = (m+1)(log r(m) - log r(m+1)) >= 0  <=> r(m) >= r(m+1)
chk('S5 monotone slopes', all(r(m) >= r(m+1) for m in range(1, DMAX)))
def F(n, k):
    m, j = divmod(n, k)
    return c(m)**(k-j) * c(m+1)**j
bad = []
for n in range(2, NMAX+1):
    vals = [F(n, k) for k in range(1, n+1)]
    kmax = max(range(1, n+1), key=lambda k: vals[k-1])
    fl, ce = n//13, -(-n//13)
    # strictly increasing up to fl (if fl>=1) and strictly decreasing from ce on
    inc = all(vals[k-1] < vals[k] for k in range(1, max(fl, 1)))
    dec = all(vals[k-1] > vals[k] for k in range(max(ce, 1), n))
    if not (inc and dec and kmax in {max(fl, 1), max(ce, 1)}): bad.append(n)
chk('S6 unimodal, peak at floor/ceil, n<=%d' % NMAX, not bad)
# S7: all partitions, n <= 45
def parts(n, mx=None):
    if mx is None: mx = n
    if n == 0: yield (); return
    for a in range(min(n, mx), 0, -1):
        for rest in parts(n-a, a): yield (a,)+rest
good = True
for n in range(2, 46):
    best = None; arg = []
    for P in parts(n):
        v = Fr(1)
        for d in P: v *= c(d)
        if best is None or v > best: best, arg = v, [P]
        elif v == best: arg.append(P)
    P = arg[0]
    k = len(P)
    bal = tuple(sorted([n//k]*(k-n % k) + [n//k+1]*(n % k), reverse=True))
    good &= (len(arg) == 1 and P == bal and (k == 1 or min(P) >= 3) and k in {max(n//13,1), max(-(-n//13),1)})
chk('S7 all partitions n<=45', good)
print('PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
