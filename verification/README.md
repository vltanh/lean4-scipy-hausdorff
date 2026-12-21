# Proof audit and scope

This is an internal verification using independent derivations, a Lean development and executable comparisons. It has not received external peer review. The [paper](../paper/earlybreak.pdf) contains the mathematical proofs. [lean.txt](lean.txt) is the output from a clean build and the axiom checks in [Audit.lean](../Audit.lean).

## Lean theorem index

All declarations are in namespace `HD`. The development uses natural-number distance codes, exact counts and cross-multiplied finite sums. The cost counts every tested pair, including a terminating hit. With a sentinel above the relevant minima the scan computes the correct directed distance code. The worst-case lower bounds also hold for a smaller sentinel where indicated in the code.

| Module | Principal checks |
|---|---|
| [Scan](../Hausdorff/Scan.lean) | `row_spec` and `scan_spec` characterize the computed threshold through all upper cuts. `row_short`, `scan_bound` and `scan_le` control its work. |
| [Order](../Hausdorff/Order.lean) | `oracle_lower`, `oracle_attain` and `maximizing_first` establish the fixed-threshold reduction, including ties. `line_attain` proves exact attainment on the distinct-distance family. `tied_full` proves $n^2$ comparisons on the disjoint tied family in all orders. |
| [Line](../Hausdorff/Line.lean) | `matching`, `line_tie_free` and `line_lower` give the distinct-distance construction and its universal lower bound $2T\ge n(n+1)$. |
| [Cells](../Hausdorff/Cells.lean) | `grid_order` bounds all scans with within-cell coverage, charging heavily occupied cells via collision counts. |
| [Sum](../Hausdorff/Sum.lean) and [Sampling](../Hausdorff/Sampling.lean) | Multiplicity-aware sums, size of the full word space, exact missing-label and ordered collision totals. |
| [Average](../Hausdorff/Average.lean) | `charge` and `average_lower` combine these statements over every pair of independent uniform words, even when the ordering and in-cell assignments use both words. |
| [Square](../Hausdorff/Square.lean) | `square_lower` instantiates integer squared Euclidean distance for any valid in-cell decoration. `lattice_lower` specializes it to two independent uniform lattice samples with replacement. |
| [Distinct](../Hausdorff/Distinct.lean) | `sprinkle_distinct`, `sprinkle_disjoint` and `distinct_lower` spread the sampled labels within cells. The two lists are disjoint with no repeated points, and every choice of two permutations is covered. |

For each integer $k\ge0$ let $q=1600\cdot4^k$, $t=13+2k$, $n=qt$. The formal square inequality is

$$
n^2(q^n)^2 \ \le\ 3200t\sum_{x,y} T(x,y)
$$

over all pairs of length-$n$ cell words on $q$ labels. Dividing by the positive word count gives $\mathbb E T\ge n^2/(3200t)$. Since $t$ grows logarithmically with $n$, this family alone rules out any uniform bound of order $n^{2-\epsilon}$ for fixed $\epsilon>0$ in that model. The asymptotic interpretation is on paper. The distinct example uses position-dependent offsets. Only the cell labels are iid there. On continuous samples the conditioning on cells and within-cell uniform positions is a mathematical step outside Lean.

The formalization stops at the finite statements above. It does not certify Cython, floating-point comparisons, the exact random-permutation mean, the analytic limit and fluctuation theorems, or the continuum covering constants. No proof placeholders or user-defined axioms are used. The printed declarations depend only on subsets of `propext`, `Classical.choice` and `Quot.sound`.

## Independent checks and corrections

1. **Threshold and work.** The threshold after a prefix is independent of the target order. A fixed row with positive hit count has finite waiting time given by the first marked position of a random subset. Summing the survival probabilities or counting weak compositions of the gaps gives the same mean. When it has zero hits the cost is exactly the list length. Treating this case as an ordinary geometric wait would be incorrect.
2. **Square rate.** Section 3 gives a direct double grid argument without Poissonization. The finite cell proof instead bounds heavy cells by the sum of squared occupancies. The general analytic proof uses cap volumes and prefix extremes. For an independent check on the leading radius, the two-sample coverage theorem of Higgs, Penrose and Yang yields $n\pi H_n^2/\log n\to1$ in probability for the same square.
3. **Radius convention corrected.** In the earlier draft the coincident-support case used a radius where a squared radius was required. With $\alpha=d/2$, the ball volume is $\omega_d\delta^\alpha$ only for radius $\sqrt\delta$. The revised proof uses this radius when there are no shifted coordinates, and $D+\delta$ for a nonzero shift. Both give tangential width of order $\sqrt\delta$. The square leading term is unchanged.
4. **Correlated scans.** Shared targets cause dependent waits. The joint survival function gives a covariance of the sign of the excess intersection probability. Disjoint hit regions have nonpositive covariance. The proof uses unconditional deterministic-radius estimates on either side of the adaptive scan, without conditioning a geometric waiting time on an observed threshold.
5. **Fluctuations.** The blocked query maxima follow from conditional void fractions. Uniform grid estimates over both radius and prefix length permit random block boundaries. Averaged fourth moments control clipping and the Taylor remainder. Nested numerical integration of the original two-time tail, before evaluating its time integral symbolically, yields variance one. A direct Poisson simulation and finite-size results are in [fluctuations.txt](../experiments/fluctuations.txt). Simulation is a check, not a proof.
6. **Ordering.** Moving a maximizing query to the front leaves the cost of that row fixed and can only shorten the others. This statement is checked in Lean. A subset dynamic program independently solves the resulting minimum sum problem and agrees with exhaustive scan optimization for all tested small matrices. In the continuum argument the half-step correction follows by averaging the interleaved rank $(i-1)P+j$ over the $P$ copies.
7. **Nested samples.** Enlarging the target set may improve an optimal permutation. The proof uses rectangular bounds between consecutive geometric sample sizes. Its lower bound grants all later candidate targets to the earlier query sample. Its upper construction uses only the earlier sample of target centers to serve the later query sample. This corrects a monotonicity gap found during review.
8. **Planar bounds.** Rescaling the partial disk-covering theorem gives the unit-area hexagon formula for each prefix. Integrating it gives $5\pi/(18\sqrt3)$. For the upper construction the three color classes lose zero, three and six nearest-neighbor lenses per disk. The residual triangles can be assigned to horizontal-edge midpoints. The score at spacing 1.9 is below 0.529. See the interval check in the paper and the numerical reevaluation in [independent.py](../experiments/independent.py).

## Rebuild

From the repository root, with the pinned Lean toolchain and Tectonic available, run

```sh
lake clean
lake build
lake env lean Audit.lean
(cd paper && tectonic --keep-logs earlybreak.tex)
```

See [experimental verification](../experiments/README.md) for the Python and C checks.
