# Reproducing the early-break Hausdorff results

These checks accompany [the manuscript](../paper/earlybreak.pdf). The [verification record](../verification/README.md) distinguishes the mathematical proofs, Lean theorems, and experimental evidence.

## Environment

The reference run used Linux, Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0 and a C11 compiler available as `cc`. The small C shared object is built in a temporary directory. Leave Python assertions enabled. The script assumes nonempty, equal-length arrays of finite, modest coordinates with no numerical overflow.

To recreate the two dependency versions in a fresh Python 3.12 virtual environment, run

```sh
python -m pip install -r requirements.txt
```

## Quick checks

```sh
python independent.py
python check.py
python reproduce.py --sizes 1000 4000 --reps 2 --out small.csv
python validate.py
```

- `independent.py` enumerates order pairs for two line families at each size from 1 to 6. It compares the minimum over both orders against a separate subset dynamic program on these examples and 600 additional matrices. It also evaluates the two planar bounds. See [independent.txt](independent.txt).
- `check.py` enumerates all 43,200 order pairs across three five-point tests. It compares a Python implementation, the C loop and the exact finite conditional expectation. It also checks a numerical version of the reversal example. `checks.txt` records the output.
- `reproduce.py` calls the public function without a seed argument. It checks the distance against a separate exact tree query, and checks both witness indices and the distance against the C loop in `count.c`. The latter counts one evaluation per point pair. Matching unique witnesses alone does not verify the shuffle.
- `validate.py` independently reconstructs the unshifted counts from exact row minima, prefix maxima and radius queries. It checks that all 99 counts match the bundled CSVs, with a tie test for the first target of the default permutation. `validation.txt` records the result. The code uses a one-step smaller representable radius for the strict test, which is appropriate for these continuous samples. Translated-cloud radius queries can return a quadratic number of neighbors and are skipped here.

## All 189 random trials

Run `python replay.py` from this directory for an automated comparison using temporary files. This checks exact pair counts and witness indices, with a relative distance tolerance of 1e-14. It excludes timings. See [replay.txt](replay.txt).

To retain fresh CSVs, run the following commands from the directory containing these scripts. These commands write fresh CSVs and leave the reference data intact.

```sh
python reproduce.py --out new-square.csv
python reproduce.py --dim 3 --sizes 1000 4000 16000 64000 --out new-cube.csv
python reproduce.py --shift 2 --sizes 1000 4000 16000 64000 256000 --out new-shifted.csv
python reproduce.py --shift 2 --axes 2 --sizes 1000 4000 16000 64000 256000 --out new-diagonal.csv
```

Each size uses nine input seeds. The square, shifted and diagonal runs use the same underlying samples for each matching size and replicate, with shifts (0,0), (0,2) and (2,2). The cube run is unshifted. The fixed shuffle uses NumPy RandomState(0), as in the [SciPy 1.17.0 Cython source](https://github.com/scipy/scipy/blob/v1.17.0/scipy/spatial/_hausdorff.pyx) with the RNG argument omitted. Other versions may change that behavior.

Reference files are `square.csv`, `cube.csv`, `shifted.csv` and `diagonal.csv`. Columns give sample size per cloud, dimension, replicate starting at zero, counted pairs, distance, two zero-based witness indices, public SciPy milliseconds and tree milliseconds. The console summaries give size, median work, median work divided by the theoretical leading term, median SciPy milliseconds and median tree milliseconds. Timings include setup and vary with load. They do not include the independent counter.

## Second-order law

Run `python fluctuations.py` to check the limiting variance by nested numerical quadrature, simulate the limiting Poisson integral and compare finite scan work with the running radius statistic. [fluctuations.txt](fluctuations.txt) records the results. The Poisson simulation uses 250,000 paths and stops when the remaining time interval is shorter than 1e-12.

The final table summarizes an additional 3,425 independent trials of the C counter in the square. The work variable is `Z = pairs * (log(n)/n)**2 - log(n)`. The proxy is the negative average of the centered squared running radii reconstructed from a tree. It includes the initial zero radius. The correlation measures their association in each sample. These extra trials are separate from the 189 public SciPy calls. They illustrate a limiting theorem whose finite-size errors can be appreciable.

See the [priority review](../PRIORITY.md) for the scope of the literature search.
