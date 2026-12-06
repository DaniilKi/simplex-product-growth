# The optimal exponential rate for products of simplices

**Contents.** (1) The rate note: 13-dimensional simplices give the best exponential rate in products of simplices (Lean-checked). (2) [Fixed-dimension exposition](docs/fixed-dimension.md): the optimal product in every fixed dimension, which is the theorem of Alexander Richard Towell. (3) A sharp fixed-dimension **stability bound** (new in the December 2026 revision, exact computation and hand proof, not in Lean): [paper, Section 3](docs/PUBLICATION.md) ([PDF](docs/PUBLICATION.pdf)); checkers in [scripts/](scripts/).

**Prior work, in one paragraph.** OpenAI's manuscript (September 2026) supplies the formula, product rule and the dimension-10 construction. Towell (Zenodo [10.5281/zenodo.23633115](https://doi.org/10.5281/zenodo.23633115), 25 October 2026, and later versions [10.5281/zenodo.23647750](https://doi.org/10.5281/zenodo.23647750)) proved the same sharp rate and, in addition, the unique optimal product in every fixed dimension. This repository's rate note carries a git date of 7 October 2026, but we make no claim to have discovered the optimum first; see [docs/PRIOR-WORK.md](docs/PRIOR-WORK.md).


**Project author: Daniil Kiselev.** Substantial AI assistance is disclosed in [AI-ASSISTANCE.md](AI-ASSISTANCE.md).

## What this means

A **simplex** is a triangle or tetrahedron generalized to higher dimensions. The original paper builds products from 10-dimensional simplices. This note proves that **13-dimensional simplices uniquely give the best exponential growth rate per dimension** within products of simplices: about **2.8099647**.

This identifies the optimal building-block dimension for a precise uniform bound and supplies reusable, machine-checked proofs. The rate note does not itself determine the best product in a fixed dimension (that is Towell's theorem, restated in the fixed-dimension exposition) or the best shape among all convex bodies.

No direct real-world application has been demonstrated. This work does not establish improvements in AI, imaging, or engineering.

## Precise statement

Define the simplex constant and the optimal rate by

```math
c_d=\frac{(d+1)d^d}{d!},\qquad \beta=c_{13}^{1/13}\approx 2.8099647.
```

The Lean proofs establish that $c_d^{1/d}\le\beta$ for every positive integer $d$, with equality exactly at $d=13$. Thus $\beta$ is the smallest positive constant satisfying $c_d\le\beta^d$ in every positive dimension.

Using the previously established simplex formula, Cartesian-product identity, and affine invariance, this gives the sharp bound for finite nonempty products of full-dimensional, positive-dimensional simplices and their invertible affine images:

```math
R_n(K)=\frac{V_n(\Pi K)}{V_n(K)^{n-1}}\le\beta^n.
```

Here $V_n$ denotes $n$-dimensional volume, and $\Pi K$ is the projection body of $K$.

Equality holds exactly when all simplex factor dimensions are 13. The statement does not optimize over all convex bodies.

The scalar optimization and the resulting rate and equality case are an elementary result that **Towell also proved** (see above), and no first-discovery claim is made. The scalar formula, product geometry, affine invariance, and the exponential-growth construction using dimension-10 blocks are in OpenAI's cited work and are not ours. What is ours is the Lean formalisation of the rate theorem and, in the revision, the stability bound: for every n and every product P, log(M_n/V(P)) >= kappa D, with kappa = (1/59) log(c11 c12^4/(c14 c15^3)) = 1.0634567040e-6, sharp at dimension 59, where D is the unmatched dimension left after cancelling factors shared with the optimum. We have not found this statement in the literature we searched (weak evidence only; no priority claim). The bounded prior-work record and access gaps are in [docs/PRIOR-WORK.md](docs/PRIOR-WORK.md). Formal verification alone cannot establish novelty or priority.

Read the [mathematical note](docs/PUBLICATION.md) for the infinite proof, exact hypotheses, and further checked balancing and segment-absorption lemmas. The note restates (and credits to Towell) the eventual residue classification of the fixed-dimension optimizer, and proves the stability bound; it claims no algebra extension. The checkers in `scripts/` need Python 3 with `mpmath` (`python scripts/check_stability.py` prints PASS).

## Verification and reproduction

The recorded local checks cover 44 source modules, including 35 unchanged OpenAI geometry modules. All 29 root axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx`, custom axiom, or `Lean.ofReduceBool` is accepted. This relies on the pinned official Lean release and compiled mathlib dependencies; a full mathlib source rebuild and separate independent kernel replay are not claimed.

- Lean: **4.34.1**.
- mathlib: **`d13f23b723b8a846827a245b89c10fc7d3f11612`**.
- OpenAI source: **`adc7f1241b42e322a6451854ab7e4b4c146bf78a`**.

Follow [BUILD.md](BUILD.md) to verify source hashes, fetch the pinned dependency cache, and check the selected sources serially. Source hash checks and lexical scans are not proofs; the Lean compiler and axiom inspection provide the formal evidence.

`Kiselev` is an internal Lean code identifier retained to preserve the audited source bytes. It is not a proposed mathematical name.

## Attribution and license

Prior fixed-dimension and rate work: A. R. Towell, Zenodo records [10.5281/zenodo.23633115](https://doi.org/10.5281/zenodo.23633115), [10.5281/zenodo.23639110](https://doi.org/10.5281/zenodo.23639110), [10.5281/zenodo.23647750](https://doi.org/10.5281/zenodo.23647750), [10.5281/zenodo.23627947](https://doi.org/10.5281/zenodo.23627947).

Base manuscript: OpenAI, *A product counterexample to the simplex maximum for projection-body volume*, September 24, 2026. [Pinned manuscript](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-product-counterexample-to-the-simplex-maximum-for-projection-body-volume-September-24-2026/paper.pdf), [pinned citation instructions](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-product-counterexample-to-the-simplex-maximum-for-projection-body-volume-September-24-2026/README.md).

The pinned catalogue labels the projection family **088**. The preserved Lean namespace `OAI.Paper092` is independent of catalogue numbering; it must not be used as the manuscript's catalogue number. The exact title and pinned links identify the source.

The 35 copied upstream sources retain their exact bytes and attribution. See [NOTICE](NOTICE), [LICENSE](LICENSE), [UPSTREAM-CITATION.bib](UPSTREAM-CITATION.bib), and [provenance/upstream.json](provenance/upstream.json). The authored additions and documentation are distributed under Apache-2.0. Dependency sources and toolchain binaries are fetched separately and retain their own licenses.
