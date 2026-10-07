# The optimal exponential rate for products of simplices

**Project author: Daniil Kiselev.** Substantial AI assistance is disclosed in [AI-ASSISTANCE.md](AI-ASSISTANCE.md).

For the simplex constant

$$
c_d=\frac{(d+1)d^d}{d!},\qquad \beta=c_{13}^{1/13},
$$

the Lean proofs establish that $c_d^{1/d}\le\beta$ for every positive integer $d$, with equality exactly at $d=13$. Thus $\beta$ is the smallest positive constant satisfying $c_d\le\beta^d$ in every positive dimension.

Using the previously established simplex formula, Cartesian-product identity, and affine invariance, this gives the sharp bound

$$
\frac{\operatorname{vol}_n(\Pi K)}{\operatorname{vol}_n(K)^{n-1}}\le\beta^n
$$

for finite nonempty products of full-dimensional, positive-dimensional simplices and their invertible affine images. Equality holds exactly when all simplex factor dimensions are 13. The statement does not optimize over all convex bodies.

The contribution is the **sharp scalar optimization and its resulting sharp simplex-product rate and equality case**, an elementary optimization/addendum. The scalar formula, product geometry, affine invariance, and an exponential-growth construction using dimension-10 blocks are already in OpenAI's cited work. They are not claimed as discoveries of this project. We did not locate this precise optimization in the sources reviewed; no claim of exhaustive priority verification is made. The bounded prior-work record and access gaps are in [docs/PRIOR-WORK.md](docs/PRIOR-WORK.md). Formal verification alone cannot establish novelty or priority.

Read the [mathematical note](docs/PUBLICATION.md) for the infinite proof, exact hypotheses, and further checked balancing and segment-absorption lemmas. The note does not claim an eventual residue classification or a secondary algebra extension.

## Verification and reproduction

The recorded local checks cover 44 source modules, including 35 unchanged OpenAI geometry modules. All 29 root axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx`, custom axiom, or `Lean.ofReduceBool` is accepted. This relies on the pinned official Lean release and compiled mathlib dependencies; a full mathlib source rebuild and separate independent kernel replay are not claimed.

- Lean: **4.34.1**.
- mathlib: **`d13f23b723b8a846827a245b89c10fc7d3f11612`**.
- OpenAI source: **`adc7f1241b42e322a6451854ab7e4b4c146bf78a`**.

Follow [BUILD.md](BUILD.md) to verify source hashes, fetch the pinned dependency cache, and check the selected sources serially. Source hash checks and lexical scans are not proofs; the Lean compiler and axiom inspection provide the formal evidence.

`Kiselev` is an internal Lean code identifier retained to preserve the audited source bytes. It is not a proposed mathematical name.

## Attribution and license

Base manuscript: OpenAI, *A product counterexample to the simplex maximum for projection-body volume*, September 24, 2026. [Pinned manuscript](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-product-counterexample-to-the-simplex-maximum-for-projection-body-volume-September-24-2026/paper.pdf), [pinned citation instructions](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-product-counterexample-to-the-simplex-maximum-for-projection-body-volume-September-24-2026/README.md).

The pinned catalogue labels the projection family **088**. The preserved Lean namespace `OAI.Paper092` is independent of catalogue numbering; it must not be used as the manuscript's catalogue number. The exact title and pinned links identify the source.

The 35 copied upstream sources retain their exact bytes and attribution. See [NOTICE](NOTICE), [LICENSE](LICENSE), [UPSTREAM-CITATION.bib](UPSTREAM-CITATION.bib), and [provenance/upstream.json](provenance/upstream.json). The authored additions and documentation are distributed under Apache-2.0. Dependency sources and toolchain binaries are fetched separately and retain their own licenses.
