# Bounded prior-work review

**Chronology (revised 6 December 2026, checked against the Zenodo record pages).** The October reviews below did not find Towell's work. The sharp exponential rate (the unique maximum of $c_d^{1/d}$ at $d=13$, the bound $\beta^n$ with equality exactly for factors all of dimension 13) was published in the author's Zenodo record [*The optimal exponential rate for products of simplices*, v1, doi:10.5281/zenodo.23227126](https://doi.org/10.5281/zenodo.23227126), dated 7 October 2026 and derived from commit `7e9a60d` of the repository; that record says explicitly that it does not determine exact fixed-dimension maxima. A. R. Towell's first Zenodo record on products of simplices is dated 24 October 2026 (finite thresholds, dimensions 2 to 40, [doi:10.5281/zenodo.23627947](https://doi.org/10.5281/zenodo.23627947)) and his record containing the sharp rate is dated 25 October 2026 ([doi:10.5281/zenodo.23633115](https://doi.org/10.5281/zenodo.23633115)), that is 17 and 18 days after ours. Towell proved the same rate independently, as far as we know, and, beyond it, the unique optimal product in every fixed dimension. Accordingly: priority for the rate rests on the dated record of 7 October 2026, subject to any earlier work we have not found; the fixed-dimension optimizer theorem is Towell's; the stability bound (Theorem 3) is new here, as far as we have found. Towell's record 10.5281/zenodo.23633115 (version 1.1.0) states $M_n\le c_{13}^{n/13}$ for $n\ge2$ with equality exactly when 13 divides $n$; later versions (10.5281/zenodo.23639110; v1.3.0 10.5281/zenodo.23647750, with a kernel-checked capped recurrence) classify the optimal product in every fixed dimension (table through 99; residue rule from 100, minimal uniform cutoff 100). The October text below is kept as the historical record of the bounded search.

Two independent AI-assisted prior-art reviews reported their findings on **October 7, 2026**. Neither found a direct duplicate of the exact integer dimension-13 optimization. This is a bounded search result, not a proof of novelty or priority, and it is superseded by the chronology above.

The known base source is OpenAI, *A product counterexample to the simplex maximum for projection-body volume*, September 24, 2026, at audited commit `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

- [Pinned manuscript](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-product-counterexample-to-the-simplex-maximum-for-projection-body-volume-September-24-2026/paper.pdf).
- [Pinned source and citation instructions](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-product-counterexample-to-the-simplex-maximum-for-projection-body-volume-September-24-2026/README.md).
- [Pinned formalization scope](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/docs/088.md).
- [Pinned manuscript TeX](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-product-counterexample-to-the-simplex-maximum-for-projection-body-volume-September-24-2026/build/main.tex).

That work already supplies the scalar formula `c_d`, multiplicativity, affine invariance, and an exponential-growth argument using dimension-10 blocks. These are excluded from this project's novelty claim. The contribution evaluated is the exact maximizing integer dimension 13, the minimal uniform exponential rate, and the induced sharp simplex-product equality statement.

The pinned source's internal namespace `OAI.Paper092` is preserved for proof identity. Catalogue numbering is distinct from that namespace; cite the exact title and commit-pinned links rather than relying on `092` as a paper number.

The reviews returned the following source-level evidence. The entries summarize the reviewers' reported inspections rather than claiming that every cited full text was accessible.

| Source | Reported inspection and result | Limit |
| --- | --- | --- |
| OpenAI manuscript, September 24, 2026 | Pinned full TeX inspected: the scalar formula, multiplicativity, affine invariance, and dimension-10 construction are present; the dimension-13 optimum was not located. | This identifies the base result, not global priority. |
| [Feng–Hu–Liu–Xu, 2026](https://archive.ymsc.tsinghua.edu.cn/pacm_download/743/12781--2026.8.26.pdf) | Relevant full-PDF sections inspected; no matching dimension-13 scalar optimization located. The reported counterexamples concern dimensions at least 9. | Relevant-section review, not a guarantee about every consequence. |
| [Saroglou, arXiv:1409.4347](https://arxiv.org/pdf/1409.4347) | Relevant full-text sections searched; no matching dimension-13 optimization located. | Negative search evidence only. |
| [Brannen, 1996, DOI 10.1112/S002557930001175X](https://doi.org/10.1112/S002557930001175X) | Accessible abstract reviewed. | Legal full text was not found; this is an explicit access gap. |
| [Henk, 2025](https://link.springer.com/article/10.1007/s10473-025-0107-9) | Accessible abstract reviewed. | Legal full text was not found; this is an explicit access gap. |

The scalar reviewer additionally reported exact-decimal searches, factorial/Gamma-root searches, OEIS-indexed searches, and projection/dimension-13 searches, with no direct duplicate found. This is weak negative evidence. Exact search strings and returned-result archives were not supplied with the review handoff, so they are not reconstructed or invented here. The official OpenAI/math repository had issues and discussions disabled at review time, so no repository discussion stream was available for comparison.

Superseded wording (October 2026; see the chronology above): **We determine the optimal uniform exponential bound within the class of Cartesian products of simplices by showing that $((d+1)d^d/d!)^{1/d}$ has its unique integer maximum at $d=13$. The geometric consequence follows from the known simplex formula and product identity. We did not locate this optimization in the sources reviewed; no claim of exhaustive priority verification is made.**

The accessible-source limits, elementary character of the addendum, and incomplete priority verification remain material.
