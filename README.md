# Nearly quadratic average work in the early-break Hausdorff scan, in Lean 4

[![Lean Action CI](https://github.com/formal-audit/lean4-scipy-hausdorff/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/formal-audit/lean4-scipy-hausdorff/actions/workflows/lean.yml?query=branch%3Amain)

The [SciPy documentation for `directed_hausdorff`](https://docs.scipy.org/doc/scipy-1.18.0/reference/generated/scipy.spatial.distance.directed_hausdorff.html) suggests near-linear average runtime without specifying how the point clouds are sampled. For two independent samples of $n$ points drawn uniformly from the same square, the scan does **nearly quadratic work on average**. The [manuscript](docs/paper/main.pdf) shows that the expected number of distance tests is asymptotic to $n^2/\log n$ for any ordering independent of the coordinates, including SciPy’s default shuffle.

In the [square experiments](experiments/square.csv), doubling the sample size from 32,000 to 64,000 points per cloud increased the median number of tests by a factor of **3.8**. At the larger size, the [instrumented scan](experiments/README.md) still skipped over 90% of all pairs in the median run.

How much can a better ordering save? Each query starts at the front of the same target list. Even the best choice of both permutations after seeing the samples retains between **50.38% and 52.9%** of the leading term.

**Lean proves a finite lower bound** that holds even when the orders and the positions within cells depend on both samples. With $q=1600\cdot4^k$ cells, $t=13+2k$ and $n=qt$, independent uniform cell labels give

$$
\mathbb E T_n \ge \frac{n^2}{3200t}.
$$

Here $T_n$ counts tested point pairs. The finite theorem covers both a lattice with replacement and a construction with disjoint clouds and no repeated points. The continuous limits, the harmonic permutation mean and the implementation of SciPy are outside the Lean proof.

[Manuscript (PDF)](docs/paper/main.pdf) · [LaTeX source](docs/paper/) · [Result map](docs/results.md) · [Experiments](experiments/) · [SciPy routine](https://docs.scipy.org/doc/scipy/reference/generated/scipy.spatial.distance.directed_hausdorff.html)

![For a sentinel of at least 5, increasing row minima require 25 tests. Putting the maximum first requires 15.](docs/figures/line.svg)

*Both panels assume a sentinel of at least 5. Each row shows its incoming threshold $h$. An orange entry is the first distance strictly below $h$ and counts as a test. The right panel starts with $X_4$, setting $h=5$ for the remaining rows. Both scans return 5.*

## Definitions

For nonempty query and target lists $A,B$, the directed Hausdorff distance is

$$
H(A,B)=\max_{x\in A}\min_{y\in B}d(x,y).
$$

For the work bounds, the scan starts with threshold $h=0$ and uses a finite sentinel $c$ (`cap` in Lean). The first distance strictly below $h$ ends the row without changing $h$. If there is no such hit, the scan visits every target and sets $h$ to the smaller of $c$ and the row minimum.

After any nonempty query prefix $P$, the threshold is $h=\min\{c,H(P,B)\}$. If $c\ge H(A,B)$, it tracks the largest row minimum seen so far and finishes at $H(A,B)$. If $c=0$, the threshold stays zero and the scan tests every pair. [Lean definitions](Hausdorff/Defs.lean) · [Scan invariant](Hausdorff/Scan.lean)

## Results

The [Challenge](Palomar/Challenge.lean) states the finite results independently. The [Solution](Palomar/Solution.lean) proves them from the library. The names below belong to `HD.Results`.

| Declaration | Statement |
| --- | --- |
| `scan_spec`, `scan_le` | Characterize the threshold with a finite sentinel and bound work by the product of the list lengths. |
| `oracle_lower`, `oracle_attain`, `maximizing_first` | For a fixed target order, the sum of first-hit ranks at $H$ is a lower bound for every sentinel. If $c\ge H$, putting any maximizing query first attains the bound, even with ties. |
| `line_tie_free`, `line_lower`, `line_attain` | The separated line family has distinct cross-distances. For every sentinel and every pair of orders, the scan costs at least $n(n+1)/2$ tests. If $c\ge n$, the order illustrated in the right panel attains the bound. |
| `tied_full` | A disjoint line family with tied minima costs $n^2$ in every order. |
| `mem_words`, `words_nodup`, `word_size` | The finite average uses every length-$n$ word on $q$ labels exactly once. |
| `missing_total`, `collision_total` | Count missing labels and ordered pairs of equal labels over the word space. |
| `charge`, `average_lower` | A deterministic occupancy inequality gives $\mathbb E T_n\ge nj/4$ under the [cell hypotheses](docs/results.md#finite-cell-bound). |
| `grid_injective`, `square_lower`, `lattice_lower` | Valid grid encodings are unique. The square bound applies to arbitrary decorations and to independent lattice draws. |
| `sprinkle_ok`, `sprinkle_distinct`, `sprinkle_disjoint`, `distinct_lower` | Offsets encode position and sample identity. The bound holds for any choice of both permutations. |

### Manuscript results

| Location | Result |
| --- | --- |
| §§1, 3 | Uniform cube work has leading coefficient $d/2^{d-1}$ at scale $n^2/\log n$. Every ordering costs at least half that leading term up to a vanishing error with high probability. |
| §2 | Reversing the direction can change mean work from order $n\log n$ to order $n^2$, with both directed distances equal to one. |
| §§4–7 | The farthest face controls the translation law. For uniform squares, shifting one axis gives order $n^{4/3}/(\log n)^{1/3}$ and shifting both gives leading term $2n\log n$. |
| §8 | In the square the next mean term is $(1-\gamma_{\rm E})n^2/\log^2 n$. The limit is the negative time integral of a Poisson extremal process. This integral has variance one. |
| §9 | The permutation mean has a sharp harmonic maximum for distinct row minima. The cell bound averages over inputs with arbitrary ordering. |
| §10 | Ordered covers determine the optimum. With $b$ target lists and a unique maximizing row, the optimum lies between $T_n^*/b$ and $T_n^*/b+2n$. |
| §11 | Nested samples give almost-sure limits. Common supports with two-sided power bounds on ball masses have mean work of order $n^2/\log n$. |
| §12 | A C counter, exhaustive permutations, indexed searches and simulations test the predictions against [recorded data](experiments/README.md). |

The [result map](docs/results.md) gives precise hypotheses, auxiliary results, constants and proof coverage.

## Proof outline

The threshold never exceeds $H$, so a row cannot stop before the first target at distance strictly below $H$. If there is no such target, the row costs the full list length. A query with row minimum $H$ therefore visits every target. When $c\ge H$, putting that query first sets $h=H$ for all remaining rows.

On the separated line, $X_i$ lies at distance $i+1$ from $Y_i$ and more than $n$ from every other target. Thus $H=n$, and each query must reach its matching target regardless of the sentinel. The target ranks sum to $n(n+1)/2$. For $c\ge n$, put $X_{n-1}$ first and keep the remaining queries and all targets in increasing index order. The first row reaches $Y_{n-1}$ last and sets $h=n$. Every subsequent row stops at its matching target.

For the square, the first $j$ targets can only serve queries in nearby cells. A cell with many queries contributes many equal-label pairs. The proof charges those pairs and missing target cells separately, then averages the resulting inequality over both words.

| Stage | Lean |
| --- | --- |
| Count tests and compare orders | [Scan](Hausdorff/Scan.lean), [Order](Hausdorff/Order.lean), [Line](Hausdorff/Line.lean) |
| Bound occupancy and take the finite average | [Cells](Hausdorff/Cells.lean), [Sum](Hausdorff/Sum.lean), [Sampling](Hausdorff/Sampling.lean), [Average](Hausdorff/Average.lean) |
| Realize square samples | [Square](Hausdorff/Square.lean), [Distinct](Hausdorff/Distinct.lean) |

## Prior work

[Knuth and Moore](https://doi.org/10.1016/0004-3702(75)90019-3) obtained order $n^2/\log n$ for depth-two alpha-beta search with iid continuous leaf values. Here the distances share endpoints. [Taha and Hanbury](https://doi.org/10.1109/TPAMI.2015.2408351) analyze early termination for Hausdorff distance, and [Chen et al.](https://doi.org/10.1016/j.patcog.2017.02.013) discuss degradation on overlapping clouds. [Higgs, Penrose and Yang](https://doi.org/10.1007/s11009-025-10165-7) give the two-sample coverage law. Counting tests requires following the running threshold and the shared list. [Literature and formal precedents](docs/prior-work.md)

## Verification

Lean `v4.37.1` with its standard library suffices for the proofs. Run from the repository root. [Verification guide](docs/verification.md)

```sh
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_sync.py
lake env lake comparator --config=Palomar/comparator.json
```

The [experimental checks](experiments/README.md) use NumPy, SciPy and a C compiler. [Comparator configuration](Palomar/comparator.json) · [Palomar metadata](Palomar/formalization.yaml)

## Layout

```text
Hausdorff/    finite scan, order, sampling and grid proofs
Palomar/      Challenge, Solution, Comparator configuration and metadata
docs/         manuscript, figure, results, prior work and verification
experiments/  numerical checks, instrumented counter and reference data
scripts/      axiom audit, consistency checks, experiment runner and figure
```

[Library entry point](Hausdorff.lean) · [Repository guide](docs/layout.md)

## Credits

The-Anh Vu-Le maintains the repository. [Credits](docs/CREDITS.md)

## License

[Apache-2.0](LICENSE).
