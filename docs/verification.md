# Verification guide

[Result map](results.md) · [Manuscript](paper/main.pdf) · [Reproducibility notes](../experiments/README.md)

## Proofs

Run in a fresh checkout with Elan, Python 3 and bubblewrap on Linux. The [toolchain](../lean-toolchain) pins Lean 4.37.1. The [manifest](../lake-manifest.json) contains no external packages.

```sh
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_sync.py
lake env lake comparator --config=Palomar/comparator.json
```

| Check | What it establishes |
| --- | --- |
| [Lake](../lakefile.toml) | The library, Challenge and Solution elaborate. Deliberate `sorry` warnings belong only to [Challenge](../Palomar/Challenge.lean). |
| [Axiom audit](../scripts/Audit.lean) | The script imports each proof module with `import all` and checks every declaration, including private and auxiliary constants. It fails on dependencies outside `propext`, `Quot.sound` and `Classical.choice`. |
| [Source checks](../scripts/check_sync.py) | Check the definitions against [Defs](../Hausdorff/Defs.lean), the compared statements against the Solution and metadata, the audit imports, the manuscript and library indexes, local links and the figure. |
| [Comparator](../Palomar/comparator.json) | Check the type of each named theorem in the independent Challenge against the [Solution](../Palomar/Solution.lean) and replay the proofs with Lean and NanoDa. The success message is `Your solution is okay!` |

The proofs follow the finite arguments in §§2, 9 and 10. The [result map](results.md) specifies the sentinel assumptions, strict test, word sampling, grid encoding and scope of each statement.

## Mathematical checks

| Question | Independent check |
| --- | --- |
| How long does a row last? | For a fixed query order and a uniform target permutation, summing the survival probabilities agrees with counting the gaps around a uniform subset of hit positions. With no strict hit the row costs the full list length. |
| Which radius sets the scale? | For coincident cubes a radius of $\sqrt\delta$ yields volume $\omega_d\delta^{d/2}$. For a positive translation of norm $D$ the radius is $D+\delta$. Both have tangential width of order $\sqrt\delta$. The [two-sample coverage theorem](https://doi.org/10.1007/s11009-025-10165-7) independently yields $n\pi H_n^2/\log n\to 1$ in probability for the uniform square. |
| How does sharing targets affect the estimate? | At a deterministic radius, the joint survival probability gives nonpositive covariance for disjoint hit sets. The adaptive proof compares work at deterministic radii on either side of the running threshold. |
| What gives the variance? | Integrating the two-time tail before simplifying the time integral gives variance one for the integrated limit. [Simulation](../experiments/fluctuations.txt) checks the resulting moments and compares the centered scan with a statistic of the running radius. |
| How does the optimum scale? | A subset dynamic program agrees with exhaustive optimization on the tested matrices. Interleaving $P$ copies of a cover replaces rank $i$ by $(i-1)P+j$ in copy $j$. Averaging over $j$ gives the half-step correction in equation (12). |
| What bounds the planar coefficient? | Integrating the prefix bound from [partial disk covering](https://doi.org/10.1007/s00454-007-1337-4) gives $5\pi/(18\sqrt3)$. The ordered lattice construction at spacing $1.9$ gives a score below $0.529$. [Numerical evaluation](../experiments/independent.py) checks both constants. |
| How do the almost-sure bounds pass between sample sizes? | Extra targets can improve an optimal order. The rectangular lower bound grants the later targets to the earlier queries. The upper bound serves the later queries with centers from the earlier sample. |

## Manuscript

Tectonic builds [main.tex](paper/main.tex) with its included sections. For a local check, place the outputs under `.lake`.

```sh
mkdir -p .lake/paper
(cd docs/paper && tectonic --keep-logs -o ../../.lake/paper main.tex)
```

Check `.lake/paper/main.log` for unresolved citations, unresolved references or overfull boxes. The [CI workflow](../.github/workflows/lean.yml) builds the manuscript with pdfLaTeX. The [line figure](figures/line.svg) is generated from the line coordinates and stopping rule by `python3 scripts/line_figure.py`.

## Numerical checks

Install the [pinned dependencies](../experiments/requirements.txt) in a Python environment with a C11 compiler and leave assertions enabled.

```sh
python3 -m pip install -r experiments/requirements.txt
bash scripts/check.sh
```

The [runner](../scripts/check.sh) checks the permutation and geometric examples, reconstructs work from radius queries, replays the reference experiments and evaluates the fluctuation law. These checks cover finite inputs and numerical approximations. The public routine returns a distance and witnesses. Pair counts come from a separate implementation.

## Palomar

The [metadata](../Palomar/formalization.yaml) records the formal scope and maps the comparison targets to the manuscript. The [manual workflow](../.github/workflows/palomar-preflight.yml) pins the [verification pipeline](https://github.com/PalomarRegistry/PalomarSubmission/tree/3b141ab0924673aa660985e7c1b3ac51442e5663) and names both repository-relative paths.

| Field | Value |
| --- | --- |
| Repository | `formal-audit/lean4-scipy-hausdorff` |
| Comparator | `Palomar/comparator.json` |
| Metadata | `Palomar/formalization.yaml` |
| Challenge | `Palomar.Challenge` |
| Solution | `Palomar.Solution` |

The [mechanical preflight](https://github.com/PalomarRegistry/PalomarSubmission#readme) uses an exact public commit and the selected authorization relationship. It runs only by manual dispatch. The report applies to that commit. Local checks and the remote mechanical report are separate from editorial review and registration.

[Historical Lean build log](history/lean-4.19.txt) · [Credits](CREDITS.md)
