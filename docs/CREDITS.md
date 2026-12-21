# Credits

The-Anh Vu-Le maintains the project. The [manuscript](paper/main.pdf) and the [finite Lean proofs](../Hausdorff/) describe the mathematical model. [Prior work](prior-work.md) gives the sources for the algorithms, coverage theory and related formalizations.

## Integration and review on 21 December 2026

The integration and review from 08:16:34 to 08:39:32 Pacific time took 22 minutes 58 seconds, excluding final packaging and clean verification. Codex CLI 0.178.0 with GPT-6 used the [formalize-math-paper workflow 4.8.1](https://github.com/vltanh/formalize-math-paper/tree/768ec76957ee8cfbec4ca0b2c12983c9b8889a9c). Integration covered the Lean module system, finite sample enumeration, grid coordinates, Palomar statements, experiment replay, bibliography and manuscript.

Separate automated reviews compared the finite statements and proof arguments with the manuscript, checked the analytic result summaries and examined the cited literature. The [verification guide](verification.md) gives the reproducible checks. No independent human review is claimed.

The local environment used Lean 4.37.1, Tectonic 0.17.0, Python 3.14.10 and the [pinned numerical dependencies](../experiments/requirements.txt). The [reference experiments](../experiments/README.md) record their own environment. Total development time, token use and expenditure were not tracked.
