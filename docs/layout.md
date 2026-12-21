# Repository layout

[Hausdorff.lean](../Hausdorff.lean) imports the ordering and sampling branches of the library. The diagram shows how the proofs depend on one another, with arrows pointing toward results.

```text
Defs → Sum → Scan → Line → Order
                └→ Cells → Sampling → Average → Square → Distinct
```

| Path | Contents |
| --- | --- |
| [Hausdorff/](../Hausdorff/) | Definitions, finite sums, threshold invariant, ordering argument, geometric examples and average lower bounds in namespace `HD` |
| [Palomar/](../Palomar/) | Self-contained [Challenge](../Palomar/Challenge.lean), [Solution](../Palomar/Solution.lean) from the library, [Comparator targets](../Palomar/comparator.json) and [scope and alignment](../Palomar/formalization.yaml) |
| [docs/paper/](paper/) | [Manuscript PDF](paper/main.pdf) and [AMS source](paper/main.tex) with sections on [fluctuations](paper/fluctuations.tex), [finite bounds](paper/finite.tex), [optimal orders](paper/optimal.tex), [extensions](paper/extensions.tex) and [prior work](paper/context.tex) |
| [docs/figures/](figures/) | [Line example](figures/line.svg) from [its generator](../scripts/line_figure.py) |
| [docs/results.md](results.md) | Theorem index, hypotheses, proof correspondence and scope |
| [docs/prior-work.md](prior-work.md) | Search models, mathematical and formal precedents, software sources and search limitations |
| [experiments/](../experiments/) | Finite enumeration, independent C counter, reference CSVs, SciPy replay, radius queries and fluctuation checks |
| [scripts/](../scripts/) | [Axiom audit](../scripts/Audit.lean), [consistency checks](../scripts/check_sync.py) and [experimental runner](../scripts/check.sh) |
| [.github/workflows/](../.github/workflows/) | [Continuous integration](../.github/workflows/lean.yml) and [manual mechanical preflight](../.github/workflows/palomar-preflight.yml) |

[Verification guide](verification.md) · [Credits](CREDITS.md)
