# Source map

Blackwell, D. (1962), "Discrete Dynamic Programming", *Annals of Mathematical Statistics* 33(2): 719–726, DOI `10.1214/aoms/1177704593`.

* Theorem 1, p. 720 (page unverified).
* Theorem 5 and its proof, pp. 725–726 (page unverified).

Blackwell optimality for stationary policies, on the finite MDP of Sargent and Stachurski,
*Dynamic Programming*, Volume 1. Lean names are relative to
`SargentStachurski.MarkovDecisionProcesses.MDP`. Where the Lean statement departs from the
published one, see [departures from the sources](corrections.md).

## Vendored development

Each file below is copied from this repository at commit
`0d9ef27d23dede6661b9ffeb71d653cf37a426cc`. The only edits are the import paths
`MarkovDecisionProcesses.Basics` → `BlackwellOptimality.Basics` and
`MarkovDecisionProcesses.MDP` → `BlackwellOptimality.MDP`.

### `Basics.lean`

* Lean file: `BlackwellOptimality/Basics.lean`
* Source path: `FiniteStates/MarkovDecisionProcesses/MarkovDecisionProcesses/Basics.lean`
* Source SHA: `0d9ef27d23dede6661b9ffeb71d653cf37a426cc`
* Why: `MDP.lean` imports it (`IsMarkov`, contractions, the fixed-point lemmas). The file is copied verbatim.

### `MDP.lean`

* Lean file: `BlackwellOptimality/MDP.lean`
* Source path: `FiniteStates/MarkovDecisionProcesses/MarkovDecisionProcesses/MDP.lean`
* Source SHA: `0d9ef27d23dede6661b9ffeb71d653cf37a426cc`
* Why: policies, `Tσ`, `vσ`, and `vσ = (I − βPσ)⁻¹ rσ`. The only edit is the import path.

### `Bellman.lean`

* Lean file: `BlackwellOptimality/Bellman.lean`
* Source path: `FiniteStates/MarkovDecisionProcesses/MarkovDecisionProcesses/Bellman.lean`
* Source SHA: `0d9ef27d23dede6661b9ffeb71d653cf37a426cc`
* Why: `v*`, optimality, and `exists_isOptimal`. The only edit is the import path.

## Blackwell (1962), Theorem 5

The printed theorem compares a policy with every policy, including nonstationary ones. The
theorems below are **Partial**: `τ` ranges only over stationary deterministic feasible policies.

| Source | Claim | Lean |
| --- | --- | --- |
| — | The same MDP at a new discount in `(0, 1)`; feasibility does not depend on `β` | `withDiscount`, `IsFeasible_withDiscount`, `Policy_withDiscount`, `vσ_withDiscount_indep` |
| Cramer's rule | `vσ(β) = Nσ(β) / Dσ(β)`, with `Dσ = det(I − X Pσ)` and `Nσ = adj(Aσ) rσ` polynomial in the discount | `Aσ`, `Dσ`, `Nσ`, `Aσ_eval`, `Dσ_eval`, `Nσ_eval`, `Dσ_eval_pos`, `vσ_eq_div`, `vσ_withDiscount` |
| — | On `(0, 1)` the sign of `vσ − vτ` is the sign of the numerator polynomial | `Rnum`, `diff_eq`, `sign_eq` |
| — | That polynomial has a last root in `(0, 1)` strictly below 1, or none | `unitRoots`, `lastRoot`, `lastRoot_lt_one` |
| Theorem 5 | One threshold `β̄ < 1`, the supremum of those roots over feasible policies and states | `feasibleTriples`, `feasibleTriples_nonempty`, `βbar`, `βbar_lt_one`, `βbar_nonneg`, `lastRoot_le_βbar` |
| Theorem 5 | On `(β̄, 1)` the sign no longer depends on the discount | `eval_sign_const`, `sign_const` |
| Theorem 5 (ii) | A stationary policy optimal at one discount in `(β̄, 1)` is optimal throughout the interval | `blackwell_uniform_threshold` |
| Theorem 5 (i) | Some stationary deterministic feasible policy is Blackwell optimal | `IsBlackwellOptimal`, `exists_isBlackwellOptimal` |

## The two-state check

Constructed for this file (illustration).

| Source | Claim | Lean |
| --- | --- | --- |
| — | Patient and impatient values cross at discount `1 / 2`; the patient policy is Blackwell optimal | `ex`, `patientVal`, `impatientVal`, `vσ_patient`, `vσ_impatient`, `patientVal_ge`, `impatient_better_below`, `patient_isBlackwellOptimal` |

## Not formalised

| Source | Content | Reason |
| --- | --- | --- |
| Blackwell (1962), Theorem 5 | Comparison with nonstationary policies | This formalisation is Partial: stationary deterministic feasible policies only. |
