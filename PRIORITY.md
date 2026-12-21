# Literature and priority review

Review date 20 December 2026. See also [Section 13 and the full bibliography](paper/earlybreak.pdf).

## Assessment

The broad observation that EARLYBREAK can be slow is old. The quadratic worst case appears in the original publication. The role of overlap and the failure of intersection removal for general point sets were discussed explicitly in 2017. The issue with the printed threshold update was already recognized in the SciPy project. Those findings have prior claimants.

I found no earlier proof in the material reviewed of any of the following specific claims about the corrected shared-list scan.

- The $\sim n^2/\log n$ work law for independent uniform samples in a square, including its leading constant, second term and limiting fluctuations.
- The limit for the **best** shared ordering chosen after seeing both samples, including the planar interval for its leading coefficient.
- The fixed-translation laws for a whole face, an edge or a corner, including the positive pooled hit probability with polynomially growing cost per row.
- The sharp permutation-average maximum under distinct row minima, or the direction reversal preserving the global distance distribution and both final thresholds.

Priority remains provisional. The strongest defensible phrasing is that the cited literature already identifies the small-distance problem and this paper gives a quantitative refutation of a general near-linear interpretation under explicit probability models. I would avoid claiming the first criticism or the first counterexample of any kind.

## What the sources support

| Source | Relevance and boundary |
|---|---|
| Taha and Hanbury, [IEEE TPAMI 2015](https://doi.org/10.1109/TPAMI.2015.2408351), [readable copy](https://www.researchgate.net/publication/276681327_An_Efficient_Algorithm_for_Calculating_the_Exact_Hausdorff_Distance) | Sections 3.1–3.5, Algorithms 2–3, equations (3)–(9), and Section 5. The conclusion describes a formal near-linear average runtime. The authors recognize small distances and discuss intersection removal. A fixed-probability waiting-time calculation needs an input model to control the conditional probabilities. Their random swaps need not implement a uniform shuffle. |
| SciPy [0.19.0](https://docs.scipy.org/doc/scipy-0.19.0/reference/generated/generated/scipy.spatial.distance.directed_hausdorff.html) and [1.18.0](https://docs.scipy.org/doc/scipy/reference/generated/scipy.spatial.distance.directed_hausdorff.html) | The Notes give a qualitative average-time description. They also state the quadratic worst case. No specific average over continuous samples is named. |
| Chen, He, Wu and Hou, [Pattern Recognition 2017](https://doi.org/10.1016/j.patcog.2017.02.013) | The [accessible text](https://www.sciencedirect.com/science/article/abs/pii/S0031320317300559) discusses partial overlap, zero distance and limits of intersection removal. A query-dependent start position changes the algorithm. This is a particularly close predecessor. |
| Zhang et al., [Integrated Computer-Aided Engineering 2017](https://journals.sagepub.com/doi/10.3233/ICA-170544) | Their review of EARLYBREAK discusses the pooled probability calculation, including equations (6)–(7), and explicitly identifies the zero-distance case. |
| Zhang et al., [IEEE Access 2018](https://doi.org/10.1109/ACCESS.2017.2778745), [Ryu and Kamata 2021](https://doi.org/10.1016/j.patcog.2021.107857), [Rodrigues 2021](https://doi.org/10.1016/j.patcog.2021.107989) | Diffusion search, ruling out queries and locality-oriented searches change how work is avoided. The common-list hypothesis matters here. |
| Parikh, [2023 thesis](https://repository.lib.ncsu.edu/server/api/core/bitstreams/714fbc3f-8acc-4238-9156-7c4e55d58dc5/content), especially Section 3.2 | Surveys exact search heuristics and discusses ordering, including greedy permutations. Early threshold discovery is already a known idea. |
| Sáez de Ocáriz Borde et al., [NeurIPS 2023](https://openreview.net/pdf?id=Gij638d76O), Section 3.2 | An example of the runtime characterization being used in subsequent work. This review does not reassess the experimental findings of that paper. |
| [Domínguez et al.](https://lbd.udc.es/Repository/Publications/Drafts/1756900776268_preprint_Efficient_algorithms_to.pdf) and [Chubet et al. 2025](https://doi.org/10.57717/cgt.v4i2.62) | Indexed computation and approximate queries with preprocessing address different cost models. The present lower bounds concern a specific scan, without any lower bound on the general Hausdorff problem. |
| [Penrose 2023](https://doi.org/10.1007/s00440-022-01182-5), [Higgs, Penrose and Yang 2025](https://doi.org/10.1007/s11009-025-10165-7) | The first studies coverage of a region. The second studies one sample covering another, including the Gumbel limit of the final two-sample radius in a square. The paper claims no priority for that endpoint law. Work depends on the prefix thresholds and on the first-hit positions in a common list. |
| [Feige, Lovász and Tetali 2004](https://doi.org/10.1007/s00453-004-1110-5), [G. Fejes Tóth 2007](https://doi.org/10.1007/s00454-007-1337-4) | Min-sum set cover is an established objective. The convex-domain partial covering theorem supplies the pointwise planar bound. The new steps proposed here are the transfer between finite random samples and ordered continuum coverings, integration of the prefix bound and a single nested ordering for the upper construction. |

## Implementation history

The source comparison used [v1.17.0](https://github.com/scipy/scipy/blob/v1.17.0/scipy/spatial/_hausdorff.pyx), [v1.18.0](https://github.com/scipy/scipy/blob/v1.18.0/scipy/spatial/_hausdorff.pyx) and the [development path](https://github.com/scipy/scipy/blob/main/scipy/spatial/distance/_hausdorff.pyx) at review time. The Cython file had Git blob `d6858beaebd05922cffbc75bc1e640cbd16c0ebb` at all three paths. The default-call experiments use 1.17.0. Historical and development paths may differ.

The GitHub review included [#6649](https://github.com/scipy/scipy/pull/6649), [#8132](https://github.com/scipy/scipy/pull/8132), [#10020](https://github.com/scipy/scipy/pull/10020), [#12822](https://github.com/scipy/scipy/pull/12822), [#13468](https://github.com/scipy/scipy/issues/13468), [#14719](https://github.com/scipy/scipy/issues/14719), [#15261](https://github.com/scipy/scipy/pull/15261), [#20144](https://github.com/scipy/scipy/pull/20144), [#22717](https://github.com/scipy/scipy/issues/22717) and [#23850](https://github.com/scipy/scipy/pull/23850). The implementation's handling of an early exit and the earlier printed update discrepancy are separate from the runtime analysis. I found no derivation of the same stochastic work law in the discussions reviewed.

## Search scope and limitations

The search used the exact article title, DOI, author names and algorithm names, references from the papers, indexed publisher material, arXiv full-text search, thesis repositories, web-indexed preprints including Zenodo, SciPy manuals and SciPy issue and pull request search. Representative combinations for replication included the following.

- `"EARLYBREAK" Hausdorff average complexity quadratic`, `"early break" "Taha" Hausdorff counterexample`, `"directed_hausdorff" average runtime`.
- `Hausdorff random point sets expected running time`, `"Hausdorff" "n^2/log n" early break`, `EARLYBREAK overlap intersection small distance`.
- `two sample coverage radius random points square Gumbel`, `Hausdorff early break variance Gumbel Taha Hanbury`, `sum of running maxima extremal process`.
- `Hausdorff greedy permutations search order`, `min sum set cover disks`, `best partial covering convex domain congruent circles`.

Full text was available for the original claim and several crucial mathematical references. Some publisher results, including the local-start article, exposed only abstracts, introductions or section previews. A preview cannot rule out a theorem elsewhere in the article. Search indexing and citation coverage vary across languages and venues. This was not an exhaustive search of licensed citation databases, unpublished manuscripts, private correspondence or all non-English literature. The review cannot establish an absolute publication priority date.
