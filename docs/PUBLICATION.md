# Products of simplices: the exponential rate and a sharp fixed-dimension stability bound

**Daniil Kiselev** · 6 December 2026 (revision of the note of 7 October 2026)

## Abstract

Let $c_d=(d+1)d^d/d!$. By the OpenAI manuscript cited below, the normalized projection-body volume of a product of simplices of dimensions $d_1,\dots,d_k$ is $\prod_i c_{d_i}$. We record three statements about the numbers $\prod c_{d_i}$. (1) The integer maximum of $c_d^{1/d}$ is attained only at $d=13$, so $\prod c_{d_i}\le\beta^{n}$ with $\beta=c_{13}^{1/13}\approx 2.8099647$ and $n=\sum d_i$ (Lean-checked). (2) For every fixed total dimension $n$ the unique optimal list of dimensions is known; this is due to A. R. Towell, and we only restate it. (3) A stability bound: if $O_n$ is the optimal list and $P$ is any list of total dimension $n$, then $\log(V(O_n)/V(P))\ge\kappa D$, where $D$ is the total dimension of the factors not shared by $P$ and $O_n$, and $\kappa=\tfrac1{59}\log\bigl(c_{11}c_{12}^4/(c_{14}c_{15}^3)\bigr)=1.06345670400913587\ldots\times10^{-6}$. The constant is sharp, with equality at $n=59$. Statement (3) is the only new content of this revision; it is proved by hand together with exact rational and interval computations, not in Lean.

## 0. Prior work and what is ours

This section is precise on purpose; please read it before the mathematics.

* **OpenAI** (*A product counterexample to the simplex maximum for projection-body volume*, 24 September 2026, [pinned manuscript](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-product-counterexample-to-the-simplex-maximum-for-projection-body-volume-September-24-2026/paper.pdf)) supplies the scalar formula $c_d$, the Cartesian-product rule, affine invariance, and the exponential-growth construction with dimension-10 blocks (a product of two 10-dimensional simplices beats the 20-dimensional simplex). None of this is ours.
* **A. R. Towell** (Zenodo) proved, for products of simplices, the sharp exponential rate $c_{13}^{1/13}$, with $M_n\le c_{13}^{n/13}$ and equality exactly when $13\mid n$ ([record 10.5281/zenodo.23633115](https://doi.org/10.5281/zenodo.23633115), version 1.1.0, dated 25 October 2026, with GitHub disclosures on 24 and 25 October 2026). Later versions of his archive ([10.5281/zenodo.23639110](https://doi.org/10.5281/zenodo.23639110) and v1.3.0, [10.5281/zenodo.23647750](https://doi.org/10.5281/zenodo.23647750)) classify the unique optimal partition in **every** fixed dimension: a finite table through $n=99$, and for $n=13q+s\ge100$ the explicit residue rule restated in Section 3, with minimal uniform cutoff 100. His first record, dated 24 October 2026, [10.5281/zenodo.23627947](https://doi.org/10.5281/zenodo.23627947), treats dimensions 2 to 40. The fixed-dimension theorem is stronger than anything proved here, and it is his.
* **Chronology and what is ours.** The sharp exponential rate (the unique maximum of $c_d^{1/d}$ at $d=13$, the bound $\beta^n$ with equality exactly for factors all of dimension 13) was published in the author's Zenodo record [*The optimal exponential rate for products of simplices*, v1, doi:10.5281/zenodo.23227126](https://doi.org/10.5281/zenodo.23227126), dated 7 October 2026 and derived from commit `7e9a60d` of the repository; that record says explicitly that it does not determine exact fixed-dimension maxima. A. R. Towell's first Zenodo record on products of simplices is dated 24 October 2026 (finite thresholds, dimensions 2 to 40, [doi:10.5281/zenodo.23627947](https://doi.org/10.5281/zenodo.23627947)) and his record containing the sharp rate is dated 25 October 2026 ([doi:10.5281/zenodo.23633115](https://doi.org/10.5281/zenodo.23633115)), that is 17 and 18 days after ours. Towell proved the same rate independently, as far as we know, and, beyond it, the unique optimal product in every fixed dimension. Accordingly: priority for the rate rests on the dated record of 7 October 2026, subject to any earlier work we have not found; the fixed-dimension optimizer theorem is Towell's; the stability bound (Theorem 3) is new here, as far as we have found. What we regard as ours is: the rate theorem with its Lean 4 formalisation and geometric corollary (record of 7 October 2026); an independent derivation of the fixed-dimension optimizer that falls out of Theorem 3 below; and Theorem 3 itself. A dated record is not a certificate of priority, and we did not search exhaustively. For Theorem 3 we found no statement of this kind in Towell's archive or in a bounded literature search.

## 1. The rate

Put $a_d=\log c_d$ and $\beta=c_{13}^{1/13}$.

**Theorem 1.** For every integer $d\ge1$, $c_d^{1/d}\le\beta$, with equality iff $d=13$. Hence for every finite list $d_1,\dots,d_k$ of positive integers with $n=\sum d_i$, $\prod_i c_{d_i}\le\beta^n$, with equality iff all $d_i=13$.

*Proof.* Let $g(x)=\log(x+2)+(x-1)\log(x+1)-x\log x$. The factorial recurrence gives $a_{d+1}-a_d=g(d)$, and
```math
g'(x)=\log\frac{x+1}{x}-\frac{x+3}{(x+1)(x+2)}.
```
For $y\gt 1$, $\log y\lt \tfrac12(y-y^{-1})$ (the difference vanishes at $y=1$ and has derivative $(y-1)^2/(2y^2)\gt 0$). With $y=(x+1)/x$ and $x\ge2$,
```math
\log\frac{x+1}{x}\lt \frac{2x+1}{2x(x+1)}\le\frac{x+3}{(x+1)(x+2)},
```
so $g$ is strictly decreasing on $[2,\infty)$. Put $H_d=da_{d+1}-(d+1)a_d$. Then $H_{d+1}-H_d=(d+1)(g(d+1)-g(d))$, so $H_d$ strictly decreases for $d\ge2$. Direct evaluation gives $H_1=H_2=\log(3/2)\gt 0$, and the two exact rational comparisons
```math
c_{12}^{13}\lt c_{13}^{12},\qquad c_{14}^{13}\lt c_{13}^{14}
```
give $H_{12}\gt 0\gt H_{13}$. Hence $H_d\gt 0$ for $d\lt 13$ and $H_d\lt 0$ for $d\ge13$. Since $a_{d+1}/(d+1)-a_d/d=H_d/(d(d+1))$, the sequence $a_d/d$ increases strictly up to $d=13$ and decreases strictly afterwards. Exponentiating gives the first claim; multiplying $c_d\le\beta^d$ over the list gives the second, and positivity makes it strict unless every $d_i=13$. $\square$

**Geometric corollary** (formalised in Lean). Let $K$ be a finite Cartesian product of full-dimensional simplices of positive dimensions $d_i$, or an invertible affine image of one. With $\Pi K$ the projection body and $V_n$ volume in $\mathbb R^n$, $R_n(K)=V_n(\Pi K)/V_n(K)^{n-1}=\prod c_{d_i}\le\beta^n$, with equality exactly when all factors have dimension 13. This concerns this class only, not all convex bodies.

**Further checked statements.** Among lists with fixed length, fixed sum and all entries $\ge2$, a maximizer has entries differing by at most 1 (strict discrete concavity of $a_d$ for $d\ge2$, from $g(d+1)\lt g(d)$). A segment is absorbed: $c_1c_d\lt c_{d+1}$ for $d\ge1$.

## 2. Consequences for the logarithmic profile

Write $\rho_d=c_d^{1/d}$ and $\gamma_d=\log(\rho_{13}/\rho_d)\ge0$. By Theorem 1, $\gamma_d\gt 0$ for $d\ne13$, $\gamma_d$ strictly decreases on $1\le d\le13$ and strictly increases on $d\ge13$. Three exact comparisons of rational numbers (checked in exact arithmetic by the script of Section 4) are used:

```math
c_{14}^{12}\gt c_{12}^{14},\qquad c_{12}^{15}\gt c_{15}^{12},\qquad c_{14}^{156}\gt c_{12}^{91}c_{13}^{84}.
```

The first says $\gamma_{14}\lt \gamma_{12}$, the second $\gamma_{12}\lt \gamma_{15}$, and the third (exponents $156=2\cdot1092/14$, $91=1092/12$, $84=1092/13$) says $\gamma_{12}\gt 2\gamma_{14}$. Put $\gamma=\gamma_{14}$. With the monotonicity this gives:

**Lemma 2.** (i) $\gamma_d\ge\gamma$ for every $d\ne13$. (ii) $\gamma_d\ge\gamma_{12}\gt 2\gamma$ for every $d\notin\{13,14\}$. Numerically $\gamma=5.53873636\ldots\times10^{-5}$ and $\gamma_{12}=1.20710972\ldots\times10^{-4}$.

## 3. Fixed dimension: the optimizer (Towell) and the stability bound

For a list $P$ of positive integers with sum $n$ put $V(P)=\prod c_d$ over its entries, and $M_n=\max V(P)$. For $n=13q+s$, $0\le s\le12$, let

* $O_n$ be the unique maximizing list when $2\le n\le99$ (computed by exact enumeration, below);
* for $n\ge100$, $O_n$ consists of $s$ fourteens and $q-s$ thirteens if $s\le8$, and of $13-s$ twelves and $q+s-12$ thirteens if $s\ge9$.

**Towell's theorem** (records above): for parts $\ge2$ and all $n\ge2$, $O_n$ is the unique maximizer. Our Theorem 3 reproves this, for lists with arbitrary positive parts, as a by-product.

**Cancellation.** Given $P$ of total $n$, remove from both $P$ and $O_n$ their common entries with multiplicity. What remains of $O_n$ is a sub-multiset $A$; what remains of $P$ is $T$. They have equal sum $m=D(P)$, which equals $\tfrac12\sum_d d\,|p_d-o_d|$ for the multiplicities $p_d,o_d$, and no entry value occurs in both. Then $V(O_n)/V(P)=V(A)/V(T)$ and, because $T$ and $A$ have the same sum,
```math
\log\frac{V(O_n)}{V(P)}=\sum_{d\in T}d\gamma_d-\sum_{d\in A}d\gamma_d.\tag{1}
```

**Theorem 3.** For every $n\ge2$ and every list $P$ of positive integers with sum $n$,
```math
\log\frac{V(O_n)}{V(P)}\ \ge\ \kappa\,D(P),\qquad\kappa=\frac1{59}\log\frac{c_{11}c_{12}^4}{c_{14}c_{15}^3}=1.06345670400913587\ldots\times10^{-6}.
```
In particular $O_n$ is the unique maximizer of $V$ for every $n\ge2$ (so $M_n=V(O_n)$). The constant is sharp: for $n=59$, $O_{59}=(11,12,12,12,12)$ and $P=(14,15,15,15)$ have $D=59$ and equality, and $V(P)/M_{59}=c_{14}c_{15}^3/(c_{11}c_{12}^4)=0.99993725802\ldots$. Consequently $V(P)\ge e^{-\varepsilon}M_n$ forces $D(P)\le\varepsilon/\kappa$.

**Theorem 3′ (sharper constants for $n\ge100$).** For $n=13q+s\ge100$ the bound holds with $\kappa$ replaced by the constant $\kappa_s$ in the table, the logarithm of source over target divided by $D$ for the displayed exchange (superscripts are multiplicities). It is attained whenever $O_n$ contains the source, which for $s\le6$ needs $q-s\ge14$ and for $s\ge9$ needs $q+s-12\ge2s-12$, that is $q\ge s$; for other $n$ it is a valid bound, not attained.

| $s$ | exchange (source $\to$ target) | $D$ | $\kappa_s$ |
|---|---|---:|---:|
| 0–6 | $13^{14}\to14^{13}$ | 182 | 0.0000553873636 |
| 7 | $14^{7}\to12^{6}13^{2}$ | 98 | 0.0000332982482 |
| 8 | $14^{8}\to12^{5}13^{4}$ | 112 | 0.0000092792283 |
| 9 | $12^{4}13^{6}\to14^{9}$ | 126 | 0.0000094022316 |
| 10 | $12^{3}13^{8}\to14^{10}$ | 140 | 0.0000243473995 |
| 11 | $12^{2}13^{10}\to14^{11}$ | 154 | 0.0000365752642 |
| 12 | $12^{1}13^{12}\to14^{12}$ | 168 | 0.0000467651514 |

Every $\kappa_s$ exceeds $\kappa$ by a factor of at least $8.7$, so the global minimum is at $n=59$.

### Proof of Theorem 3

By (1) it suffices to show $\sum_Td\gamma_d-\sum_Ad\gamma_d\ge\kappa m$ for every $m\ge1$, every sub-multiset $A$ of $O_n$ of sum $m$, and every list $T$ of sum $m$ sharing no entry value with $A$. Strictness then gives uniqueness of $O_n$, since $P\ne O_n$ means $m\ge1$.

**Case $2\le n\le99$ (finite, exact).** For each $n$ we compute $M_n$ and all maximizing lists by the recurrence $V^\ast(n)=\max_dc_dV^\ast(n-d)$ over all positive parts, in rational arithmetic, and find the maximizer unique. For each of the few sub-multisets $A$ of $O_n$ with support $F$, let $B_F(m)$ be the largest product of a list of sum $m$ with no entry in $F$ (zero if none), computed by $B_F(0)=1$, $B_F(m)=\max_{d\le m,\,d\notin F}c_dB_F(m-d)$. Every admissible $T$ has $V(T)\le B_F(m)$, so the claim becomes $(V(A)/B_F(m))^{59}\ge W^{m}$ with $W=c_{11}c_{12}^4/(c_{14}c_{15}^3)$, a comparison of integers. It holds for every $n\le99$ and every $A$, with equality exactly for $n=59$, $A=O_{59}$.

**Case $n\ge100$.** Here $A$ consists of $u\le a$ copies of $b$ and $v\le h$ copies of 13, where $(b,a,h)=(14,s,q-s)$ or $(12,13-s,q+s-12)$; so $b\in\{12,14\}$, with $a\le8$ resp. $a\le4$. By (1) and $\gamma_{13}=0$ the loss is $\Lambda=\sum_Td\gamma_d-ub\gamma_b$, with $m=ub+13v$.

*(a) $u=0$.* Then $v\ge1$ and $T$ has no 13, so Lemma 2(i) gives $\Lambda\ge\gamma m$.

*(b) $b=14$, $u\ge1$, $v\ge1$.* $T$ has no 13 and no 14, so by Lemma 2(ii) $\Lambda\ge\gamma_{12}m-14u\gamma\gt 2\gamma m-\gamma m=\gamma m$, since $14u\lt m$.

*(c) $b=12$, $u\ge1$, $v\ge v_0:=14-2a$.* $T$ has no 13, so $\Lambda\ge\gamma m-12u\gamma_{12}$. The ratio $12u/(12u+13v)$ increases in $u$ and decreases in $v$, so with $u\le a$, $v\ge v_0$ and $m_0=12a+13v_0=182-14a$,
```math
\Lambda/m\ \ge\ \gamma-\frac{12a\,\gamma_{12}}{182-14a}.
```
For $a=1,2,3,4$ this equals $4.6765\times10^{-5},\,3.6575\times10^{-5},\,2.4347\times10^{-5},\,9.4022\times10^{-6}$, the table entries for $s=12,11,10,9$ (interval arithmetic with 60 digits).

*(d) The remaining cases are finite:* $v=0$ with $1\le u\le a$ ($T$ avoids $b$), and $b=12$ with $u\ge1$, $1\le v\lt 14-2a$ ($T$ avoids 12 and 13). They involve only $b\in\{12,14\}$, $u\le8$, $v\le11$, independent of $q$. We evaluate $B_F(m)$ exactly for each and compute $\log(V(A)/B_F(m))/m$ by interval arithmetic. The minimum over all of them is $9.2792283\times10^{-6}$, at $A=14^8$.

Hence for $n\ge100$ one has $\Lambda/m\ge9.279\times10^{-6}\gt \kappa$ in all cases. Together with the finite case this proves the inequality for every $n\ge2$ and the uniqueness of $O_n$. Theorem 3′ is the minimum of (a)–(d) within each residue; the sharpness claims are the listed exchanges, which are legal rivals when $O_n$ contains the source, and the per-residue minima over all sub-multisets of the terminal lists were recomputed directly. Sharpness of $\kappa$ was shown at $n=59$. $\square$

*Remark.* The case $n\ge100$ does not use Towell's theorem, and the finite case enumerates all lists. As a cross-check, an independent dynamic program maximizing $\log V(P)+0.9999\,\kappa D(P)$ over all lists found no violation for $2\le n\le130$.

## 4. Verification

* **Theorem 1 and the geometric corollary** carry Lean 4.34.1 proofs (mathlib pinned in `BUILD.md`) on top of unchanged OpenAI geometry files; see `formalization/` and `evidence/` in the repository. Declarations include `Kiselev.Simplex.root_le_beta`, `root_eq_beta_iff`, `dimensionProduct_le_beta_pow`, `normalizedProjectionVolume_le_beta_pow` and `standardSimplex_thirteen_attains_bound`. Axioms: `propext`, `Classical.choice`, `Quot.sound` only. Compiled mathlib is a trusted cache and a separate kernel replay is not claimed.
* **Theorem 3 and 3′** are *not* formalised. `scripts/check_stability.py` uses rational arithmetic for every order comparison and 60-digit interval arithmetic for logarithms, and prints `PASS`; `scripts/residue_table.py` recomputes the table and runs the dynamic-programming cross-check; `scripts/check_simplex_fixed_dimension.py` checks the optimizer rule against a full recurrence through $n=210$. The first two were written for this revision independently of the earlier research script that first found the constant.

## 5. Status and scope

Theorem 1 is a hand proof with a Lean 4 formalisation. Theorem 3 and its refinement are hand proofs whose finite parts ($n\le99$ and the finite family in case (d)) are exact computations, with interval computations for the displayed decimals; none of this is formalised in Lean. The scope is lists of positive integers, that is products of full-dimensional simplices and their invertible affine images with every factor of positive dimension (a segment included, $c_1=2$), not general convex bodies. The geometric product rule, including the segment case, is imported from the OpenAI manuscript and its formalisation. The review so far is internal: the work was produced with AI research agents (OpenAI Codex and GPT agents for the original note and the first computation of the constant; Anthropic Claude for this revision, the independent rebuild and the check scripts), directed by the author, and no outside specialist has reviewed it. Prior work overlaps as described in Section 0: OpenAI for the formula and construction, Towell for the same rate (later than our record of 7 October 2026) and for the fixed-dimension optimizer.

## References

1. OpenAI, *A product counterexample to the simplex maximum for projection-body volume*, 24 September 2026, [github.com/openai/math](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a), commit adc7f124.
2. A. R. Towell, *Exact finite thresholds and sharp asymptotic growth for products of simplices*, Zenodo, 25 October 2026, [doi:10.5281/zenodo.23633115](https://doi.org/10.5281/zenodo.23633115).
3. A. R. Towell, *Exact optimizers and sharp asymptotic growth for products of simplices*, Zenodo, [doi:10.5281/zenodo.23639110](https://doi.org/10.5281/zenodo.23639110); and *Exact simplex-product optimization with a kernel-checked capped recurrence*, v1.3.0, [doi:10.5281/zenodo.23647750](https://doi.org/10.5281/zenodo.23647750).
4. A. R. Towell, *Exact finite threshold and optimal factor partitions for products of simplices*, Zenodo, [doi:10.5281/zenodo.23627947](https://doi.org/10.5281/zenodo.23627947).
5. D. Kiselev, *The optimal exponential rate for products of simplices*, Zenodo, v1, 7 October 2026, [doi:10.5281/zenodo.23227126](https://doi.org/10.5281/zenodo.23227126).
6. N. S. Brannen, *Volumes of projection bodies*, Mathematika 43 (1996), [doi:10.1112/S002557930001175X](https://doi.org/10.1112/S002557930001175X) (the simplex-maximum conjecture; abstract only seen).
