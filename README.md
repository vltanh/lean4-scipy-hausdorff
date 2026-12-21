# Nearly quadratic average work in the early-break Hausdorff scan

[Read the paper](paper/earlybreak.pdf) · [AMS source](paper/earlybreak.tex) · [Lean proofs](Hausdorff) · [Proof audit](verification/README.md) · [Priority review](PRIORITY.md) · [Experiments](experiments)

How much work does `scipy.spatial.distance.directed_hausdorff(a, b)` do on two independent sets of points sampled uniformly in the same square? For $n$ points in each sample, let $T_n$ count point-pair evaluations in the intended early-break loop. The default fixed shuffle is covered.

$$
\mathbb E T_n = \frac{n^2}{\log n}+
(1-\gamma_{\mathrm E}+o(1))\frac{n^2}{(\log n)^2},
\qquad
\operatorname{sd}(T_n)\sim\frac{n^2}{(\log n)^2}.
$$

Here $\gamma_{\mathrm E}$ denotes Euler's constant. The mathematical model uses real distances. Elapsed time also depends on hardware and implementation.

Even if an oracle sees both clouds and selects both permutations, it must retain at least **50.38%** of the leading cost in the square. A construction uses less than **52.9%** asymptotically. The restriction is that each query restarts at the beginning of one common target list. A spatial index or a different starting position per query can change the conclusion.

## What this addresses

[Taha and Hanbury (2015)](https://doi.org/10.1109/TPAMI.2015.2408351) describe a formal near-linear average runtime. [SciPy's notes](https://docs.scipy.org/doc/scipy/reference/generated/scipy.spatial.distance.directed_hausdorff.html) repeat a qualitative average-time characterization. Neither source specifies a universal distribution of inputs. The paper disproves the general inference under two explicit interpretations of average, including ordinary independent uniform samples with no points in common almost surely. It concerns runtime. It does not claim an error in SciPy's computed distance.

## Main results

| Paper | What is proved |
|---|---|
| 1.1, 11.1 | For fixed dimension $d$ in the uniform cube, $T_n\log n/n^2\to d/2^{d-1}$ in mean absolute error and in probability. Also almost surely for nested samples in their fixed order. |
| 2.1 | Swapping the roles of two disjoint sets with the same directed distance both ways can change expected work from order $n\log n$ to order $n^2$. |
| 4.1 | Sharp constants for translated cubes with strictly positive continuous densities. In a square a shift along one axis gives order $n^{4/3}/(\log n)^{1/3}$. Shifts along both axes give $2n\log n$ to first order for uniform samples. |
| 8.1 | The second-order work in a square has a limiting distribution given by the negative time integral of a Poisson extremal process. Its mean is $1-\gamma_{\mathrm E}$ and its variance is one. |
| 9.1–9.2 | Exact maximum expected work over uniform permutations when row minima are distinct. A separate finite counting proof gives an average lower bound for adaptive orderings. |
| 10.1 | The optimal leading constant is a continuum ordered-covering problem. With $b$ available lists and a unique maximizing row the optimum lies between $T_n^*/b$ and $T_n^*/b+2n$, where $T_n^*$ uses one list. |
| 11.2 | The order $n^2/\log n$ extends to common supports with two-sided power bounds on ball probabilities. |

## Verification

The [Lean development](Hausdorff) uses Lean 4.19.0 and its standard library. It checks the finite scan, the reduction to first-hit ranks, the sharp line examples and a finite average lower bound on an unbounded sequence of square models. It does not check the continuous limit theorems or the compiled SciPy implementation. See the [theorem index and corrections](verification/README.md) for exact scope.

```sh
lake clean
lake build
lake env lean Audit.lean
```

Build the manuscript with Tectonic and run the primary checks from the repository root.

```sh
(cd paper && tectonic earlybreak.tex)
cd experiments
python -m pip install -r requirements.txt
python independent.py
python check.py
python validate.py
python replay.py
python fluctuations.py
```

The [experiment notes](experiments/README.md) give versions, runtime assumptions and raw data. The 189 public SciPy calls were checked against a separate work counter. SciPy does not expose its internal pair count. An independent radius-query implementation reproduced all 99 unshifted counts.

This is a research draft. Earlier authors had already reported poor performance on overlapping sets and quadratic worst cases. The [search record](PRIORITY.md) distinguishes those observations from the specific proposed contributions.
