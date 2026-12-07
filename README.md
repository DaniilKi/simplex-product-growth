# The optimal exponential rate for products of simplices

Archived on Zenodo: version 2 of the rate note, with the priority correction, [doi:10.5281/zenodo.24897320](https://doi.org/10.5281/zenodo.24897320) (all versions: [doi:10.5281/zenodo.23227125](https://doi.org/10.5281/zenodo.23227125)).

**Contents.** (1) The rate note: 13-dimensional simplices give the best exponential rate in products of simplices (Lean-checked here; the rate itself is due to Y. Zhang, see the priority note below). (2) [Fixed-dimension exposition](docs/fixed-dimension.md): the optimal product in every fixed dimension, a theorem of Y. Zhang (preprint of 7 October 2026) and, for parts of dimension at least 2, of Alexander Richard Towell. (3) A sharp fixed-dimension **stability bound** relative to the optimizer (Theorem 3, hand proof plus exact computation, and Lean-checked for all n >= 2 in rational form in the hardened revision of December 2026): [paper](docs/PUBLICATION.md) ([PDF](docs/PUBLICATION.pdf)); Lean files in [formalization/S08/](formalization/S08/) with compiler outputs in [lean/out/](lean/out/); checks in [checks/](checks/) and [scripts/](scripts/).

**Priority correction and prior work (6 December 2026).** OpenAI's manuscript (24 September 2026) supplies the formula, the product rule and the dimension-10 construction. The sharp exponential rate (the unique maximum of c_d^(1/d) at d = 13, the bound beta^n with equality exactly for factors all of dimension 13) and the unique optimal product in every fixed dimension are due to Y. Zhang (GitHub `mxym/math`, preprint 005, *Exact projection-volume optimization over Cartesian products of simplices*, version 1.1, release `density-simplex-20261007-v1.1`; Zenodo copy [doi:10.5281/zenodo.23248296](https://doi.org/10.5281/zenodo.23248296)). The release was published on 7 October 2026 at 01:03 UTC, about 21 hours before the first commit of this repository (7 October 2026, 21:58 UTC). A. R. Towell's Zenodo records (first record 24 October 2026, [doi:10.5281/zenodo.23627947](https://doi.org/10.5281/zenodo.23627947); sharp rate 25 October 2026, [doi:10.5281/zenodo.23633115](https://doi.org/10.5281/zenodo.23633115); fixed-dimension classification in later versions, [doi:10.5281/zenodo.23647750](https://doi.org/10.5281/zenodo.23647750)) follow. The author's earlier Zenodo record [doi:10.5281/zenodo.23227126](https://doi.org/10.5281/zenodo.23227126) (7 October 2026) claims to be first for the rate; that claim is superseded by this correction, and that published record cannot be edited. This repository claims no priority for the rate or for the fixed-dimension optimizer. What is ours: the Lean formalisations (the rate theorem, and in the hardened revision the stability bound, its sharp constant, the per-residue constants for n >= 100, the period-13 behaviour of the rate and the floor/ceiling form of the optimizer, all in rational form and relative to the trust boundary stated in the paper) and Theorem 3, the stability bound relative to the optimizer O_n with the sharp constant kappa = (1/59) log(c11 c12^4/(c14 c15^3)) = 1.0634567040e-6, sharp at dimension 59. A different stability statement, measured from the list of 13s, is in Zhang's preprint (Theorem 6.2). We have not found Theorem 3 in the literature we searched (weak evidence only). Formal verification alone cannot establish novelty or priority. See [docs/PRIOR-WORK.md](docs/PRIOR-WORK.md).


**Project author: Daniil Kiselev.** Substantial AI assistance is disclosed in [AI-ASSISTANCE.md](AI-ASSISTANCE.md).

## What this means

A **simplex** is a triangle or tetrahedron generalized to higher dimensions. The original paper builds products from 10-dimensional simplices. This note proves that **13-dimensional simplices uniquely give the best exponential growth rate per dimension** within products of simplices: about **2.8099647**.

This identifies the optimal building-block dimension for a precise uniform bound and supplies reusable, machine-checked proofs. The rate note does not itself determine the best product in a fixed dimension (that is Zhang's theorem, restated in the fixed-dimension exposition) or the best shape among all convex bodies.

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

The scalar formula, product geometry, affine invariance, and the exponential-growth construction using dimension-10 blocks are in OpenAI's cited work and are not ours. The rate, the equality case at dimension 13 and the fixed-dimension optimizer are due to Zhang (preprint of 7 October 2026, before this repository's first commit) and were proved independently later by Towell. What is ours: the Lean formalisations (the rate theorem, and in the hardened revision the stability bound, its sharp constant, the per-residue constants for n >= 100, the period-13 behaviour of the rate and the floor/ceiling form of the optimizer, all in rational form and relative to the trust boundary stated in the paper) and Theorem 3, the stability bound relative to the optimizer O_n with the sharp constant kappa = (1/59) log(c11 c12^4/(c14 c15^3)) = 1.0634567040e-6, sharp at dimension 59. A different stability statement, measured from the list of 13s, is in Zhang's preprint (Theorem 6.2). We have not found Theorem 3 in the literature we searched (weak evidence only). Formal verification alone cannot establish novelty or priority. The bounded prior-work record and access gaps are in [docs/PRIOR-WORK.md](docs/PRIOR-WORK.md).

Read the [mathematical note](docs/PUBLICATION.md) for the infinite proof, exact hypotheses, and further checked balancing and segment-absorption lemmas. The note restates (and credits to Zhang and Towell) the eventual residue classification of the fixed-dimension optimizer, and proves the stability bound; it claims no algebra extension. The checkers in `scripts/` need Python 3 with `mpmath` (`python scripts/check_stability.py` prints PASS).

## Verification and reproduction

The recorded local checks cover 44 source modules, including 35 unchanged OpenAI geometry modules. All 29 root axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx`, custom axiom, or `Lean.ofReduceBool` is accepted. This relies on the pinned official Lean release and compiled mathlib dependencies; a full mathlib source rebuild and separate independent kernel replay are not claimed.

- Lean: **4.34.1**.
- mathlib: **`d13f23b723b8a846827a245b89c10fc7d3f11612`**.
- OpenAI source: **`adc7f1241b42e322a6451854ab7e4b4c146bf78a`**.

Follow [BUILD.md](BUILD.md) to verify source hashes, fetch the pinned dependency cache, and check the selected sources serially. Source hash checks and lexical scans are not proofs; the Lean compiler and axiom inspection provide the formal evidence.

**Hardened revision (S08).** The Lean files for Theorem 3 and its companions are in `formalization/S08/` (22 files, 2,273 lines), placed beside `Kiselev/`; they were compiled one file at a time with Lean 4.35.0-rc3 and mathlib `c55e6e78`, which is not this repository's pin above, and `S08` is not in the lakefile. Compiler outputs, with local path prefixes removed, are in `lean/out/`; every `#print axioms` line shows only `propext`, `Classical.choice`, `Quot.sound`. Python checks and `checks/run_all.sh` (about 4 minutes, needs SymPy and python-flint) are in `checks/`; the hand proof of the floor/ceiling rule is [docs/FLOOR_CEIL_PROOF.md](docs/FLOOR_CEIL_PROOF.md). Review is internal, by AI agents (two referee rounds); no outside specialist has reviewed it. The trust boundary is stated in Section 4 of the paper.

`Kiselev` is an internal Lean code identifier retained to preserve the audited source bytes. It is not a proposed mathematical name.

## Attribution and license

Prior rate and fixed-dimension work: Y. Zhang, GitHub `mxym/math` preprint 005, release `density-simplex-20261007-v1.1` (7 October 2026), Zenodo copy [10.5281/zenodo.23248296](https://doi.org/10.5281/zenodo.23248296). Later and independent: A. R. Towell, Zenodo records [10.5281/zenodo.23633115](https://doi.org/10.5281/zenodo.23633115), [10.5281/zenodo.23639110](https://doi.org/10.5281/zenodo.23639110), [10.5281/zenodo.23647750](https://doi.org/10.5281/zenodo.23647750), [10.5281/zenodo.23627947](https://doi.org/10.5281/zenodo.23627947).

Base manuscript: OpenAI, *A product counterexample to the simplex maximum for projection-body volume*, September 24, 2026. [Pinned manuscript](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-product-counterexample-to-the-simplex-maximum-for-projection-body-volume-September-24-2026/paper.pdf), [pinned citation instructions](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-product-counterexample-to-the-simplex-maximum-for-projection-body-volume-September-24-2026/README.md).

The pinned catalogue labels the projection family **088**. The preserved Lean namespace `OAI.Paper092` is independent of catalogue numbering; it must not be used as the manuscript's catalogue number. The exact title and pinned links identify the source.

The 35 copied upstream sources retain their exact bytes and attribution. See [NOTICE](NOTICE), [LICENSE](LICENSE), [UPSTREAM-CITATION.bib](UPSTREAM-CITATION.bib), and [provenance/upstream.json](provenance/upstream.json). The authored additions and documentation are distributed under Apache-2.0. Dependency sources and toolchain binaries are fetched separately and retain their own licenses.
