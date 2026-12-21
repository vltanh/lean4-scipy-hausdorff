# Prior work on the early-break Hausdorff scan

[Manuscript, §13](paper/context.tex) · [Results and proof coverage](results.md) · [Search scope](#search-scope)

The cost studied here is the number of entries inspected in a matrix $d(X_i,Y_j)$ to compute $\max_i\min_j d(X_i,Y_j)$. Each row starts at the beginning of the **same** column order and ends at the first entry strictly below the running maximum, or at exhaustion. This description links the question to game-tree search, finite sampling, random coverage and geometric ordering.

## Max-min search and random permutations

The closest precedent for the growth rate comes from game trees. Regard the root as a maximizer choosing a row and each child as a minimizer choosing a column. A leaf below the incumbent proves that its row cannot improve the root value. With iid continuous leaves equality has probability zero, so strict and weak cutoffs have the same cost almost surely.

| Source | What it establishes | Relation to the scan |
| --- | --- | --- |
| [Knuth and Moore, *An analysis of alpha-beta pruning* (1975)](https://doi.org/10.1016/0004-3702(75)90019-3), [Theorem 3, pp. 315–316](https://kodu.ut.ee/~ahto/eio/2011.07.11/ab.pdf#page=23) | An exact sum of visit probabilities and $\Theta(n^2/\log n)$ expected leaf visits in a random uniform tree of degree $n$ and height two. | The same rate occurs for iid continuous matrix entries. Distances in a row share a query, and distances in a column share a target. The geometric coefficient, covariance and common-order optimization depend on this structure. |
| [Y. Zhang, *On the Optimality of Randomized Alpha-Beta Search* (1995)](https://doi.org/10.1137/S009753979223037X) | A bound on the expected number of leaves in randomized search of uniform game trees in terms of degree and height. | Randomized tree traversal is a natural comparison for permutations of fixed data. The abstract leaves open a comparison of exact finite formulas. |
| [O’Neill, *The Distribution of Order Statistics Under Sampling Without Replacement* (2025)](https://doi.org/10.1007/s44199-025-00125-y), [open version](https://arxiv.org/abs/2207.00270) | Distribution and moments of ranks in a simple random sample from a finite population. | In equation (1), $b>0$ strict hits occupy a uniform $b$-subset of the $n$ positions. Its minimum has mean $(n+1)/(b+1)$. With no hit the entire list costs $n$. |

In Theorem 9.1 the expected number of record rows under a uniform row permutation is $\sum_{i=1}^n1/i$. Each record costs $n$. The costliest nonrecord has a single strict witness. The geometric part is simultaneous attainment of these costs by disjoint line sets with every cross-distance distinct, together with the exact minimum over orders on those sets. A priority claim for the waiting time or harmonic record count alone would be unwarranted.

## From image matching to the SciPy routine

| Source | Search strategy and scope |
| --- | --- |
| [Huttenlocher, Klanderman and Rucklidge (1993)](https://doi.org/10.1109/34.232073) | Directed and partial Hausdorff distances in image comparison, with distance transforms for efficient geometric matching. A precomputed distance field changes the cost of finding the nearest target. |
| [Tsinghua computational geometry archive, Fall 2000](https://dsa.cs.tsinghua.edu.cn/~deng/cg/project/index.htm), [course report, p. 9](https://dsa.cs.tsinghua.edu.cn/~deng/cg/project/2000f/2000f-m.pdf#page=9) | The report on approximate geometric matching under rigid motion describes stopping a nearest-neighbor search when a candidate beats a preceding query’s point-to-set distance. This is an early use of a lower bound on the maximum to eliminate a query. |
| [Taha and Hanbury (2015)](https://doi.org/10.1109/TPAMI.2015.2408351), [article text](https://www.researchgate.net/publication/276681327_An_Efficient_Algorithm_for_Calculating_the_Exact_Hausdorff_Distance) | Sections 3.1–3.5 and 5 combine early termination, random swaps and possible removal of shared points. The authors identify the quadratic worst case and the difficulty of small distances. Their average-time argument uses a geometric wait and an averaged probability of a short pair. |
| [SciPy 0.19.0](https://docs.scipy.org/doc/scipy-0.19.0/reference/generated/generated/scipy.spatial.distance.directed_hausdorff.html) and [SciPy 1.18.0](https://docs.scipy.org/doc/scipy-1.18.0/reference/generated/scipy.spatial.distance.directed_hausdorff.html) | The Notes describe the worst case and a tendency toward linear average runtime. They do not prescribe a probability law for the input clouds. |
| [Sáez de Ocáriz Borde et al., NeurIPS 2023, §3.2](https://proceedings.neurips.cc/paper_files/paper/2023/file/78efbc5386c5a7c241e7fcc482d3c3dc-Paper-Conference.pdf) | The Hausdorff runtime characterization appears in a downstream discussion of manifold comparison. This citation illustrates how the runtime claim was used. |

### Which average?

**Fixed data.** Fix the query order and draw a uniform target permutation. In Theorem 9.1 the query permutation is independently uniform as well. The threshold entering a row depends on the preceding queries and the full target set. Its value is invariant under target permutation. This justifies using the marginal distribution of the first hit on each row despite the shared permutation. Uniform permutations are an explicit assumption. In Algorithm 3 of Taha and Hanbury a full-range random swap at every position gives $3^3$ choice strings at length three, which cannot give equal probability to all six permutations.

**Random inputs.** For iid clouds a fixed permutation preserves their joint law. At a *deterministic* radius and for a given query, the waiting time on independent targets is geometric, capped at $n$. The relevant mean averages the capped waiting time over the query location. The reciprocal of the pooled success probability can be much smaller. Even for disjoint clouds the reversal in Theorem 2.1 keeps the cross-distance multiset and final threshold unchanged while the mean costs have different orders of growth.

**Best orders.** Finding a large threshold early helps. Even an exact threshold leaves a geometric problem of how soon each query can encounter a witness in one order shared by all rows.

### Source and implementation evidence

The [v1.17.0 source](https://github.com/scipy/scipy/blob/v1.17.0/scipy/spatial/_hausdorff.pyx#L31-L74), [v1.18.0 source](https://github.com/scipy/scipy/blob/v1.18.0/scipy/spatial/_hausdorff.pyx) and [development source](https://github.com/scipy/scipy/blob/main/scipy/spatial/distance/_hausdorff.pyx) shared Git blob `d6858beaebd05922cffbc75bc1e640cbd16c0ebb` on 21 December 2026. The loop compares squared distances strictly and guards the update after a break. A hit can leave the partial minimum at infinity. The source comment and [pull request 15261](https://github.com/scipy/scipy/pull/15261) discuss the printed Algorithm 2 update.

Relevant discussions include the [initial implementation](https://github.com/scipy/scipy/pull/6649), speed experiments [8132](https://github.com/scipy/scipy/pull/8132) and [10020](https://github.com/scipy/scipy/pull/10020), [shuffle behavior](https://github.com/scipy/scipy/issues/13468), [concurrent execution](https://github.com/scipy/scipy/issues/14719), [further speedups](https://github.com/scipy/scipy/issues/22717) and [alternative algorithms and overlap benchmarks](https://github.com/scipy/scipy/issues/24932). The review also consulted [12822](https://github.com/scipy/scipy/pull/12822), [20144](https://github.com/scipy/scipy/pull/20144) and [23850](https://github.com/scipy/scipy/pull/23850). The [experiments](../experiments/) use the default call in SciPy 1.17.0. A separate counter supplies work, while the public call supplies distance, witness indices and elapsed time.

## Overlap and changes to the algorithm

| Source | How the algorithm or question differs |
| --- | --- |
| [Chen, He, Wu and Hou (2017)](https://doi.org/10.1016/j.patcog.2017.02.013), [publisher preview](https://www.sciencedirect.com/science/article/abs/pii/S0031320317300559) | The authors identify poor performance on overlapping sets and the limits of removing intersections on general data. Their local-start algorithm uses spatial locality to change where a row begins. |
| [D. Zhang et al. (2017)](https://doi.org/10.3233/ICA-170544), [article text](https://www.researchgate.net/publication/318252923_An_efficient_approach_to_directly_compute_the_exact_Hausdorff_distance_for_3D_point_sets) | Equations (6)–(7) discuss the average breaking probability. The paper addresses overlap and the zero-distance obstruction in three-dimensional point sets. |
| [D. Zhang et al. (2018)](https://doi.org/10.1109/ACCESS.2017.2778745) | Diffusion search exploits spatial structure to choose candidates. |
| [Ryu and Kamata (2021)](https://doi.org/10.1016/j.patcog.2021.107857) and [Rodrigues (2021)](https://doi.org/10.1016/j.patcog.2021.107989) | Ruling out queries, systematic sampling, locality and morphological operations change which tests have to be made. |
| [Parikh, *Computing the Hausdorff Distance* (2023), §3.2](https://repository.lib.ncsu.edu/server/api/core/bitstreams/714fbc3f-8acc-4238-9156-7c4e55d58dc5/content) | The thesis surveys early breaks and studies greedy permutations to promote rapid convergence of the outer maximum. |
| [Domínguez et al., GeoInformatica (2025)](https://doi.org/10.1007/s10707-025-00557-9), [open manuscript](https://lbd.udc.es/Repository/Publications/Drafts/1756900776268_preprint_Efficient_algorithms_to.pdf) | HDKP1 and HDKP2 query compact $k^2$-tree representations of the sets. The index changes the access model. |
| [Chubet, Parikh, Sheehy and Sheth (2025)](https://cgt-journal.org/index.php/cgt/article/view/62) | Greedy trees support linear-time approximate queries for fixed accuracy and doubling dimension after preprocessing. |

Thus the quadratic worst case, the slowdown near overlap, intersection removal and the benefit of good query orders have precedents. The lower bounds here impose a common restart position and count tests in one directed scan. They give no lower bound for the general nearest-neighbor or Hausdorff distance problem.

## Coverage, extrema and ordered covers

| Source | Connection to the manuscript |
| --- | --- |
| [Penrose, *Random Euclidean coverage from within* (2023)](https://doi.org/10.1007/s00440-022-01182-5) | Coverage of a whole region by random balls can be controlled by its boundary. The sample-to-sample problem tests coverage only at query points. |
| [Higgs, Penrose and Yang, *Covering One Point Process with Another* (2025), Theorem 2.2](https://link.springer.com/article/10.1007/s11009-025-10165-7) | In a unit square with $n$ targets and $\lfloor tn\rfloor$ queries, fixed $t>0$, single coverage gives the limiting distribution $\exp(-t e^{-x})$ at $x$ for $n\pi H_{\lfloor tn\rfloor}^2-\log n$. Thus the final Gumbel law and fixed positive time marginals have a direct precedent. |
| [Lamperti, *On Extreme Order Statistics* (1964)](https://doi.org/10.1214/aoms/1177700395) | Partial maxima of iid variables give extremal processes. Here the law of a row minimum conditional on the shared targets depends on their uncovered area. Section 8 controls that area, proves block convergence and transfers the integrated running maximum to the pair count with moment control. |
| [Feige, Lovász and Tetali, *Approximating Min Sum Set Cover* (2004)](https://doi.org/10.1007/s00453-004-1110-5), [open paper](https://tetali.math.gatech.edu/PUBLIS/mssc_final.pdf) | Associate to each target the queries strictly inside its ball at the final threshold. After charging rows with no hit the full list length, optimizing the remaining first-hit sum is min-sum set cover. Lean proves the maximizing-row reduction. |
| [G. Fejes Tóth, *Best Partial Covering of a Convex Domain by Congruent Circles of a Given Total Area* (2007)](https://link.springer.com/content/pdf/10.1007/s00454-007-1337-4.pdf#page=3) | The convex-domain result bounds the area covered by each prefix of $j\ge2$ congruent disks. Integrating the uncovered fraction gives the hexagonal lower bound $5\pi/(18\sqrt3)$. The upper construction uses a single ordering of lattice color classes and edge midpoints. |

The distinction between covering time and scan work is essential. The former records a radius. The latter adds the first-hit costs at a sequence of random radii using the same target order. A separate optimizer for each prefix need not arise from a single list. The exact planar optimum and the crossover for translations shrinking with sample size remain open in the manuscript.

## Formal precedents

| Development | Formal object |
| --- | --- |
| [Mathlib, Hausdorff distance](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/MetricSpace/HausdorffDistance.html) | Infimum distances and the Hausdorff distance of sets in metric and extended metric spaces. |
| [Nipkow, *Alpha-Beta Pruning Verified* (ITP 2024)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2024.1) | Isabelle proofs of pruning algorithms for game trees, including fail-hard and fail-soft variants. |
| [Isabelle AFP, *KD Tree*](https://isa-afp.org/entries/KD_Tree.html) and [*Nearest Neighbors You Can Rely On*](https://arxiv.org/abs/2311.10965) | Verified construction and search for nearest neighbors via spatial trees in Isabelle and Coq. |

The [Lean library](../Hausdorff/) uses the standard library and an explicit recurrence returning a threshold and a work count. The search located no separate formal proof of the same finite ordering and cell-average bounds. The related developments above supply context and are independent of this proof.

## Search scope

Search date **21 December 2026**. The review followed citations and references from the algorithm papers, the survey thesis and the mathematical sources. It covered publisher pages and author copies, arXiv, thesis archives, indexed preprints, SciPy documentation and GitHub discussions. Searches for formal proofs included GitHub, Mathlib, Lean Zulip, the Palomar registry and the Isabelle Archive of Formal Proofs.

| Question | Representative queries |
| --- | --- |
| Does the scan have a distribution-specific complexity law? | `"EARLYBREAK" Hausdorff average complexity quadratic`, `"directed_hausdorff" runtime uniform`, `Hausdorff random point sets expected comparisons`, the manuscript title |
| Does the same cutoff occur elsewhere? | `alpha beta pruning height 2 expected leaves log`, `randomized alpha beta branching factor`, `order statistics without replacement first position` |
| What changes the work? | `early break overlap intersection removal`, `Hausdorff local start greedy permutations diffusion`, `Hausdorff early termination nearest neighbor` |
| Which laws describe the radius and cost? | `two sample coverage square Gumbel`, `translated cubes Hausdorff random samples`, `integrated extremal process running maxima`, `min sum set cover disks`, `best partial covering congruent circles` |
| Which results have mechanized proofs? | `Hausdorff language:Lean`, `directed Hausdorff early break Lean`, `alpha beta pruning Isabelle`, `verified nearest neighbor Coq` |

The search did not locate the same geometric fluctuation law for work, fixed-translation coefficients, reversal construction or ordered-cover transfer. The comparison with Y. Zhang relies on the abstract, and some publisher material, including Chen et al., was available only in preview. Indexing varies by language and venue. These limits rule out an absolute priority claim.
