# Reproducing the numerical results

[Manuscript, §12](../docs/paper/main.pdf) · [Proof coverage](../docs/results.md) · [Verification](../docs/verification.md) · [Prior work](../docs/prior-work.md)

## Environment

The reference run used Linux, Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0 and a C11 compiler available as `cc`. The C counter is built in a temporary directory. Use nonempty arrays of equal length and finite coordinates small enough to avoid overflow. Leave Python assertions enabled.

From the repository root, with a Python environment active, run

```sh
python3 -m pip install -r experiments/requirements.txt
bash scripts/check.sh
```

## Evidence by result

| Result | Reproduction | Reference output |
| --- | --- | --- |
| Permutation means and optimal orders (§§9–10) | [independent.py](independent.py) enumerates order pairs for the line examples, compares optima with a subset dynamic program on integer matrices including ties, and evaluates the planar bounds. | [Exact means and bounds](independent.txt) |
| Reversal and conditional waiting time (§2) | [check.py](check.py) compares the Python recurrence, the C scan and the conditional mean over permutations, then checks separation and reverse costs on the perturbed rings. | [Order checks](checks.txt) |
| Public SciPy calls (§12) | [replay.py](replay.py) regenerates each sample in temporary files and compares work and witness indices exactly, with relative tolerance $10^{-14}$ on distance. Timings depend on the machine and are excluded. | [Replay](replay.txt) |
| Independent count reconstruction (§12) | [validate.py](validate.py) recovers row minima with a tree and finds the earliest witness by shuffled rank. It checks the unshifted data and a tied example. | [Radius queries](validation.txt) |
| Fluctuations (§8) | [fluctuations.py](fluctuations.py) integrates the difference tail numerically, simulates the Poisson integral to a time cutoff of $10^{-12}$ and compares finite scans with the running radius statistic. | [Moments and correlations](fluctuations.txt) |

[reproduce.py](reproduce.py) calls `directed_hausdorff(a, b)` without an explicit seed. It checks the distance against an exact nearest-neighbor query and checks the returned distance and witnesses against [count.c](count.c). The C loop records one evaluation per pair. The public SciPy result does not expose this count.

The fixed shuffle uses NumPy `RandomState(0)` as in the [SciPy 1.17.0 Cython source](https://github.com/scipy/scipy/blob/v1.17.0/scipy/spatial/_hausdorff.pyx). A unique witness alone cannot identify the permutation. The radius check uses a tied farthest row to test the first target and shrinks each positive query radius by one representable step for the strict comparison. Translated data can return quadratically many neighbors, so this check uses unshifted samples.

## Reference data

| Sample | Target shift | Leading work | CSV |
| --- | --- | --- | --- |
| Uniform square | $(0,0)$ | $n^2/\log n$ | [square.csv](square.csv) |
| Uniform cube | $(0,0,0)$ | $3n^2/(4\log n)$ | [cube.csv](cube.csv) |
| Square, edge | $(0,2)$ | $2(3/K^2)^{1/3}n^{4/3}/(\log n)^{1/3}$ with $K=8/3$ | [shifted.csv](shifted.csv) |
| Square, corner | $(2,2)$ | $2n\log n$ | [diagonal.csv](diagonal.csv) |

For a given size and replicate the planar runs share the underlying sample. CSV columns record size per cloud, dimension, replicate, tested pairs, distance, zero-based witness indices and public-call and tree times in milliseconds. Tree time includes construction and queries. Neither timing includes the separate counter.

The fluctuation table uses `Z = pairs * (log(n)/n)**2 - log(n)`. The proxy is the negative average of the centered squared running radii reconstructed from a tree, including the initial zero radius. The table reports means, sample standard deviations and the correlation of these quantities on separate finite trials.

## Generating CSVs

Run from this directory. The output path must be unused.

```sh
python3 reproduce.py --out new-square.csv
python3 reproduce.py --dim 3 --sizes 1000 4000 16000 64000 --out new-cube.csv
python3 reproduce.py --shift 2 --sizes 1000 4000 16000 64000 256000 --out new-shifted.csv
python3 reproduce.py --shift 2 --axes 2 --sizes 1000 4000 16000 64000 256000 --out new-diagonal.csv
```
