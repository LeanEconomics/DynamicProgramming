# Third-party notices

This project's original Lean source, scripts and explanatory prose are released
under the Apache License 2.0 (see `LICENSE`). This does not change the licenses
of external components.

* Lean 4 and Mathlib retain their upstream licenses (Apache 2.0 and other notices
  applicable to their dependencies). Their source and binaries are not vendored.
* The papers and books cited in `docs/source-map.md` retain their own copyright.
  None of them is bundled in this repository. The Lean statements and
  documentation cite them by author, year and result, and paraphrase rather
  than reproduce them.

## Vendored Lean sources

The following files are copied from
`FiniteStates/MarkovDecisionProcesses/MarkovDecisionProcesses/` in this
repository at commit `0d9ef27d23dede6661b9ffeb71d653cf37a426cc`, under the same
Apache License 2.0 and the copyright header of Robert Kirkby. `Basics.lean` is
included because `MDP.lean` imports it. The only changes are the import paths,
from `MarkovDecisionProcesses.Basics` and `MarkovDecisionProcesses.MDP` to
`BlackwellOptimality.Basics` and `BlackwellOptimality.MDP`.

| File in this project | Source path |
| --- | --- |
| `BlackwellOptimality/Basics.lean` | `FiniteStates/MarkovDecisionProcesses/MarkovDecisionProcesses/Basics.lean` |
| `BlackwellOptimality/MDP.lean` | `FiniteStates/MarkovDecisionProcesses/MarkovDecisionProcesses/MDP.lean` |
| `BlackwellOptimality/Bellman.lean` | `FiniteStates/MarkovDecisionProcesses/MarkovDecisionProcesses/Bellman.lean` |
