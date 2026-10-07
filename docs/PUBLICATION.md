# The optimal exponential rate for products of simplices

**Author: Daniil Kiselev. Lean-verified research note.** The theorem and geometric-corollary statements below passed the recorded serial Lean checks and standard-axiom audit. The contribution is an elementary sharp scalar optimization and addendum to the cited work; compiler acceptance does not establish priority. See PRIOR-WORK.md for the bounded prior-art review.

Let

```math
c_d=\frac{(d+1)d^d}{d!}\quad(d\in\mathbb N,\ d\ge1),
\qquad \beta=c_{13}^{1/13}.
```

**Theorem 1.** For every positive integer $d$,

```math
c_d^{1/d}\le\beta,
\qquad c_d^{1/d}=\beta\ \Longleftrightarrow\ d=13.
```

Consequently, for every finite list of positive integers $d_1,\ldots,d_k$, with $n=\sum_i d_i$,

```math
\prod_i c_{d_i}\le\beta^n,
\qquad \prod_i c_{d_i}=\beta^n\ \Longleftrightarrow\ (\forall i,\ d_i=13).
```

The empty list is permitted in the numerical statement, with product 1 and total 0.

**Geometric corollary.** Let $K$ be a finite nonempty Cartesian product of full-dimensional simplices of positive dimensions $d_i$, or an invertible affine image of such a product. Define the projection body through its support inequalities using orthogonal projection volumes. Write $V_n$ for $n$-dimensional volume and set

```math
R_n(K)=\frac{V_n(\Pi K)}{V_n(K)^{n-1}}.
```

Then $R_n(K)=\prod_i c_{d_i}\le\beta^n$, with equality exactly when every factor dimension is 13. A 13-dimensional standard simplex attains $\beta^{13}$. These statements concern this specified class of simplex products. They do not assert an optimum over all convex bodies.

The scalar formula, multiplicativity, affine invariance, and exponential growth using dimension-10 blocks already occur in OpenAI's manuscript and are credited to that work and its sources. This note proves the unique maximizing integer dimension 13 and thereby determines the optimal uniform exponential envelope and its simplex-product equality case. It does not claim to introduce the product geometry.

**Further checked numerical claim.** Among products with a fixed number of factors, a fixed total dimension, and every dimension at least 2, any maximizer has all factor dimensions differing by at most 1. Absorbing a segment factor into any positive-dimensional simplex strictly increases the product: $c_1c_d\lt c_{d+1}$ for $d\ge1$. Strict discrete concavity starts at dimension 2; indeed $c_1c_3=c_2^2$.

## Proof of the integer maximum

Write $a_d=\log c_d$ and define, for $x\gt 0$,

```math
g(x)=\log(x+2)+(x-1)\log(x+1)-x\log x.
```

The factorial recurrence gives $a_{d+1}-a_d=g(d)$. Differentiation yields

```math
g'(x)=\log\frac{x+1}{x}-\frac{x+3}{(x+1)(x+2)}.
```

For $y\gt 1$,

```math
\log y\lt \frac{y-y^{-1}}2.
```

To prove this inequality, the difference $(y-y^{-1})/2-\log y$ vanishes at 1 and has derivative $(y-1)^2/(2y^2)\gt 0$ for $y\gt 1$. Substituting $y=(x+1)/x$ gives, for $x\ge2$,

```math
\log\frac{x+1}{x}
 \lt \frac{2x+1}{2x(x+1)}
 \le\frac{x+3}{(x+1)(x+2)}.
```

Thus $g$ is strictly decreasing on $[2,\infty)$. Now put

```math
H_d=d a_{d+1}-(d+1)a_d.
```

The exact identity

```math
H_{d+1}-H_d=(d+1)(g(d+1)-g(d))
```

shows that $H_d$ is strictly decreasing for $d\ge2$. The initial values satisfy $H_1=H_2=\log(3/2)\gt 0$. The two exact rational comparisons

```math
c_{12}^{13}\lt c_{13}^{12},\qquad c_{14}^{13}\lt c_{13}^{14}
```

give $H_{12}\gt 0$ and $H_{13}\lt 0$. Hence $H_d\gt 0$ for $1\le d\lt 13$, and $H_d\lt 0$ for $d\ge13$. Since

```math
\frac{a_{d+1}}{d+1}-\frac{a_d}{d}=\frac{H_d}{d(d+1)},
```

the logarithmic density increases strictly to dimension 13 and decreases strictly thereafter. Exponentiation proves Theorem 1. Multiplying the inequalities $c_d\le\beta^d$ proves the product bound; positivity makes it strict if any factor has dimension other than 13. This is an infinite proof, not a bounded numerical scan.

For balancing, $g(d+1)\lt g(d)$ establishes strict discrete concavity of $a_d$ for $d\ge2$. If $p\ge q+2$ and $q\ge2$, replacing $(p,q)$ with $(p-1,q+1)$ preserves total dimension and factor count and strictly increases the product. A maximizing list must therefore be balanced. The segment-merging inequality follows from the exact successor formula and Bernoulli's inequality.

## Formal certificate and scope

Lean 4.34.1 and mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612` are pinned. The source theorem names are:

| Statement | Lean declaration |
|---|---|
| Unique integer root maximum | `Kiselev.Simplex.root_le_beta`, `root_eq_beta_iff` |
| Minimal positive uniform exponential constant | `Kiselev.Simplex.beta_le_of_uniform_bound` |
| Product bound and equality | `Kiselev.Simplex.dimensionProduct_le_beta_pow`, `dimensionProduct_eq_beta_pow_iff` |
| Balanced maximizing lists | `Kiselev.Simplex.simplex_product_maximizer_balanced` |
| Strict segment absorption | `Kiselev.Simplex.segment_merge_strict` |
| True geometric product identity | `Kiselev.Geometry.SimplexProduct.normalizedProjectionVolume_eq_product` |
| Geometric bound and equality | `Kiselev.Geometry.SimplexProduct.normalizedProjectionVolume_le_beta_pow`, `normalizedProjectionVolume_eq_beta_pow_iff` |
| Invertible affine invariance | `Kiselev.Geometry.SimplexProduct.affine_image_normalizedProjectionVolume_eq_product` |
| Attainment | `Kiselev.Geometry.standardSimplex_thirteen_attains_bound` |

The accepted historical checks, exact source hashes, compilation receipts, and 29 root axiom reports are summarized in `../evidence/proof-audit.json`; source identity is recorded in `../provenance/source-hashes.json`. Readable compiler-printed theorem types and geometric definitions are in `../evidence/theorem-statements-utf8.txt`. The accepted proof dependencies are only `propext`, `Classical.choice`, and `Quot.sound`. Geometric definitions are independent volume/projection definitions; the geometric functional is not defined to equal the numerical product. Official compiled mathlib dependencies are trusted cache artifacts; mathlib was not rebuilt entirely from source, and separate independent kernel replay is not claimed. See `../BUILD.md` for reproduction instructions.

This note does not classify exact fixed-dimension maxima, optimize over arbitrary convex bodies, or assert an eventual residue classification, Stirling asymptotics, rigidity, or an algebra extension. The unchanged audited `ExactCertificates.lean` contains separately checked arithmetic helper lemmas; those do not certify any broader classification.

## Attribution, assistance, and priority

Base source: OpenAI, *A product counterexample to the simplex maximum for projection-body volume*, September 24, 2026. The exact manuscript BibTeX is preserved in `../UPSTREAM-CITATION.bib`; see its [pinned citation instructions](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-product-counterexample-to-the-simplex-maximum-for-projection-body-volume-September-24-2026/README.md). Sources and 35 unchanged Lean geometry dependencies are pinned to [OpenAI/math commit adc7f124](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a); provenance records their original hashes. The pinned projection family is 088; the unchanged `OAI.Paper092` Lean namespace is independent of catalogue numbering. Original OpenAI results are not presented as the author's discovery.

AI systems substantially assisted with candidate analysis, exposition, Lean proof construction, integration, and verification, including GPT-6.1 Sol lemma agents and an AI integrator. Daniil Kiselev directed the project and is the project author. See `../AI-ASSISTANCE.md`. The preserved `Kiselev` namespace is only a Lean code identifier. Compiler acceptance establishes the displayed formal consequences under the recorded definitions and assumptions, not novelty.

The contribution is a modest optimization/addendum to the cited work. The stated bound is a uniform exponential envelope within simplex products, not a complete solution of the optimum in each fixed dimension. The bounded prior-art review is documented in PRIOR-WORK.md. No exhaustive priority verification is claimed.
