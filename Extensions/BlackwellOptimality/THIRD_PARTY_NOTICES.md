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

Each entry below is one file copied from this repository at commit
`0d9ef27d23dede6661b9ffeb71d653cf37a426cc`, under the Apache License 2.0 and the
copyright header of Robert Kirkby.

### `Basics.lean`

* File in this project: `BlackwellOptimality/Basics.lean`
* Source path: `FiniteStates/MarkovDecisionProcesses/MarkovDecisionProcesses/Basics.lean`
* Source SHA: `0d9ef27d23dede6661b9ffeb71d653cf37a426cc`
* Licence: Apache License 2.0, copyright Robert Kirkby
* Note: copied verbatim. `MDP.lean` imports it.

### `MDP.lean`

* File in this project: `BlackwellOptimality/MDP.lean`
* Source path: `FiniteStates/MarkovDecisionProcesses/MarkovDecisionProcesses/MDP.lean`
* Source SHA: `0d9ef27d23dede6661b9ffeb71d653cf37a426cc`
* Licence: Apache License 2.0, copyright Robert Kirkby
* Note: the only change is the import path, from `MarkovDecisionProcesses.Basics` to `BlackwellOptimality.Basics`.

### `Bellman.lean`

* File in this project: `BlackwellOptimality/Bellman.lean`
* Source path: `FiniteStates/MarkovDecisionProcesses/MarkovDecisionProcesses/Bellman.lean`
* Source SHA: `0d9ef27d23dede6661b9ffeb71d653cf37a426cc`
* Licence: Apache License 2.0, copyright Robert Kirkby
* Note: the only change is the import path, from `MarkovDecisionProcesses.MDP` to `BlackwellOptimality.MDP`.
