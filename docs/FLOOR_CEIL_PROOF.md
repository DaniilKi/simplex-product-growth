# Hand rebuild of the floor/ceiling rule for every n (round 2, 6 December 2026)

Source rebuilt: the repository note `docs/fixed-dimension.md`, paragraphs "Exact rule for every n>=1" and "Why only two". The same route (concavity, balancing, slope in the number of factors) is in Y. Zhang, preprint 005 v1.1, Theorem 1.1, github.com/mxym/math, commit e6c776c; the note does not cite it. I rebuilt the argument from the statement alone, step by step; where the note is terse the missing step is marked **gap in the note**. All numbered facts marked (check) are re-verified by exact rational arithmetic in `checks/floor_ceil_proof_steps.py` (output `checks/floor_ceil_proof_steps.out`, PASS) for d <= 400, n <= 400; the proof gives the all-d argument. Status: hand proof, written by a Claude agent, no second reader. The statement is in addition Lean-checked for every n >= 2 as a corollary of Theorem 3 (`S08f.rule_eq`; lean/S08/Res4a.lean and Res4b.lean, outputs lean/out/S08.Res4a.out and S08.Res4b.out), which does not use the argument below.

## Statement
Notation: c_d = (d+1)d^d/d!, a_d = log c_d, r(d) = c_{d+1}/c_d, V(P) = prod c_d. For n >= 2 and k >= 1 let m = floor(n/k), j = n - km (so 0 <= j < k) and B(n,k) the balanced list with k - j parts m and j parts m+1 (for k <= n all parts are >= 1), F_n(k) = c_m^(k-j) c_{m+1}^j. Let K = {floor(n/13), ceil(n/13)} minus {0}.

**Claim.** Every maximiser of V over lists of positive integers with sum n equals B(n,k) for some k in K. Hence M_n = max_{k in K} F_n(k), and the winner is the better of the two (or the single) candidate(s). If the two candidates tie in value, both are maximisers (uniqueness of O_n, which is Theorem 3, excludes ties; check: no tie for n <= 400, `floor_ceil_rule.py`).

## Step 1. The ratio r(d). (check S1, S2)
r(d) = c_{d+1}/c_d = (d+2)(d+1)^(d-1)/d^d = (d+2)/(d+1) * (1+1/d)^d. Direct: r(1) = 6/2 = 3, r(2) = 18/6 = 3.
For real x >= 2, d/dx log r = 1/(x+2) - 2/(x+1) + log(1+1/x) = log(1+1/x) - (x+3)/((x+1)(x+2)). By convexity of 1/t, log(1+1/x) = int_x^(x+1) dt/t < (1/x + 1/(x+1))/2 = (2x+1)/(2x(x+1)); and (2x+1)(x+2) <= 2x(x+3) iff x >= 2. So the derivative is < 0 on [2, infinity): r is strictly decreasing for d >= 2, and r(1) = r(2). Limit: r(d) -> e (from (1+1/d)^d -> e and (d+2)/(d+1) -> 1). Hence r(d) > e > 5/2 for all d >= 1 (r(1) = r(2) = 3 > e; for d >= 2 strictly decreasing to e).
*Gap in the note:* none; it states this (differently worded) and it is correct.

## Step 2. A maximiser with at least two parts has no part 1 or 2.
Let P be a maximiser with >= 2 parts, and suppose it has a part 1 and another part d. Merging them gives a list of the same sum with value c_{d+1} = r(d) c_d > e c_d > 2 c_d = c_1 c_d: strictly larger, contradiction. Same for a part 2 and another part d: c_{d+2} = r(d) r(d+1) c_d > e^2 c_d > 7 c_d > 6 c_d = c_2 c_d. (check S3.) So all parts are >= 3.

## Step 3. A maximiser is balanced.
Let a >= b + 2 be two parts of a maximiser, so b >= 3 by Step 2. Replacing (a, b) by (a-1, b+1) multiplies V by c_{a-1} c_{b+1}/(c_a c_b) = r(b)/r(a-1). Since 3 <= b < a-1 and r is strictly decreasing from d = 2 on, r(b) > r(a-1): strictly larger, contradiction. (check S4.) So any two parts differ by at most 1, i.e. P = B(n,k) with k = number of parts.
*Gap in the note:* it says "balancing any two parts differing by at least two cannot reduce their product" and then uses strictness after excluding 1 and 2. That is right, but it matters: balancing is NOT strict in general, because r(1) = r(2) gives the tie c_3 c_1 = c_2 c_2 = 36 (check S4); the strictness comes only from Step 2.
Consequently the set of maximisers is contained in {B(n,k): k >= 1} and M_n = max_{k >= 1} F_n(k) (a single part is B(n,1)).

## Step 4. The function k -> log F_n(k) in k.
For real k with n/(m+1) <= k <= n/m (m a positive integer) put G(k) = n log r(m) + k (a_m - m log r(m)). At integer k with m = floor(n/k) this is log F_n(k): indeed F = c_m^(k-j) c_{m+1}^j = c_m^k r(m)^j and j = n - km. The pieces agree at the break points k = n/m (value (n/m) a_m from both sides), so G is continuous and piecewise linear on [1, n]. The slope on the piece m is
s_m = a_m - m log r(m) = a_m - m (a_{m+1} - a_m) = (m+1) a_m - m a_{m+1} = -H_m,
where H_m = m a_{m+1} - (m+1) a_m is the quantity of Theorem 1 of the paper. Theorem 1's proof (Lean-checked in the published project) gives H_m > 0 for m <= 12 and H_m < 0 for m >= 13 (equivalently c_m^(m+1) < c_{m+1}^m iff m <= 12; check S5). Hence s_m < 0 for m <= 12 and s_m > 0 for m >= 13.
The piece m is the interval of k between n/(m+1) and n/m; m >= 13 means k <= n/13 and m <= 12 means k >= n/13 (when n/13 is a break point both adjacent pieces are involved and the signs are consistent). So G is strictly increasing on [1, n/13] (if n >= 13) and strictly decreasing on [max(1, n/13), n]. (The slopes are also nondecreasing in m, s_{m+1} - s_m = (m+1)(log r(m) - log r(m+1)) >= 0, so G is concave; this is not needed.)
*Gap in the note:* it asserts "the slopes increase" (concavity) and the sign at m = 12, 13; the sign for ALL m (m <= 12 negative, m >= 13 positive) is needed and is exactly Theorem 1's sign pattern for H_m; the note cites "the exact rate comparisons at 12, 13, 14", which is that statement. The extension to real k is not needed for correctness; only the monotonicity of G on the two sides of n/13, evaluated at integers, is used.

## Step 5. Conclusion.
For integer k: if n >= 13, F_n(k) < F_n(k+1) for k+1 <= floor(n/13) (G increasing on [1, n/13]) and F_n(k) > F_n(k+1) for k >= ceil(n/13); so the integer maximum of F_n over k >= 1 lies in {floor(n/13), ceil(n/13)} (these two are the only integers adjacent to the peak; if 13 divides n they coincide). If n < 13 then floor = 0, G is strictly decreasing on [1, n], the maximum is at k = 1 = ceil(n/13). Together with Step 3: the maximisers are among B(n,k), k in K. QED.

(check S6: unimodality with these peak positions for 2 <= n <= 400; check S7: exhaustive enumeration of all partitions for n <= 45 confirms: unique maximiser, balanced, parts >= 3 or a single part, k in K.)

## Consequences and what this adds
* For n >= 100 the rule gives the residue rule: n = 13q + s. If s <= 8 take k = q: n/q = 13 and n mod q = s (needs s < q, true for q >= 9; for q = 8 = s, n = 112, the list is 14^8, which agrees with "s fourteens, q - s thirteens"); if s >= 9 take k = q + 1: n/(q+1) = 12, remainder q + s - 12. The choice between k = q and k = q + 1 is decided by Theorem 3 / by the exact comparison at s = 8, 9 in the note; this comparison step (the "tangent-segment" argument of the note's residue paragraph) was NOT rebuilt here; the Lean theorem `S08f.rule_eq` (corollary of `opt_unique`) makes it unnecessary for the floor/ceil statement.
* This hand proof is independent of Theorem 3 and of the tables; it is only as strong as Theorem 1's sign pattern of H_m and the Step 1 calculus. It does not by itself give uniqueness of the maximiser (ties between the two candidates are excluded by Theorem 3, or by exact evaluation).
