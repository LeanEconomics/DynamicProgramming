# Source map: Ljungqvist and Sargent, Chapter 10 (Ricardian Equivalence)

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 10, printed pp. 379–389. All Lean names are in the namespace
`LS.RicardianEquivalence`, except `concave_tangent`, which is
`DPExtensions.EulerTransversality.concave_tangent` from the `EulerTransversality` dependency.
Departures and printed errors are in [corrections](corrections.md). The chapter has no
end-of-chapter exercises.

Conventions. `fwdPV R x t = ∑ⱼ R⁻¹ʲ x_{t+j}`. Plans are sequences `c b : ℕ → ℝ`. `NatFeasible` is
feasibility under the natural debt limit and `NBFeasible` under no borrowing. `Utility` holds the
preferences of p. 380 and `Utility.lifetime` is (10.2.1). Throughout `βR = 1`.

## §10.1 Borrowing limits and Ricardian equivalence

| Source | Claim | Lean |
|---|---|---|
| §10.1, p. 379 | Overview of the chapter; general-equilibrium chapters 11 and 13 | not formalised (narrative) |
| p. 379, footnote 1 | Barro (1974) | not formalised (citation) |

## §10.2 Infinitely lived agent economy

| Source | Claim | Lean |
|---|---|---|
| (10.2.1), p. 380 | Preferences `∑ βᵗ u(c_t)`; `u` increasing, strictly concave, Inada | `Utility`, `Utility.lifetime`, `sqrtUtility` |
| p. 380 | Lifetime utility is a well-defined sum on budget sets | `Utility.summable_utility`, `Utility.u_bounds` |
| p. 380 | Properties of `u'` used throughout | `Utility.tangent`, `Utility.tangent_strict`, `Utility.du_pos`, `Utility.du_strictAnti`, `Utility.du_anti`, `Utility.du_inj` |
| (10.2.2), p. 380 | Budget constraint | `NBFeasible`, `NatFeasible` (with `τ = 0`) |
| (10.2.3), p. 380 | Natural debt limit `b̃_t = −∑ R^{-j} y_{t+j}` from `c = 0` and (10.2.4) | `natDebtLimit`, `eq_10_2_3`, `natDebtLimit_budget` |
| (10.2.4), p. 380 | Transversality condition; forward solutions | `forward_solution`, `basic_iterate_eq`, `fwdPV_succ`, `fwdPV_tvc`, `fwdPV_scaled` |
| (10.2.4), p. 380 | Inequality form of the forward solution | `partial_le`, `forward_le` |
| (10.2.5), p. 380 | `b_t ≥ b̃_t` is weaker than `b_t ≥ 0` ("`b̃_t` typically negative") | `natDebtLimit_nonpos`, `nbFeasible_natFeasible` |
| p. 380, footnote 2 | With `c ≥ 0` the consumer cannot repay more than `b̃_t` | `footnote_2` |
| p. 380, footnote 3 | Relation to Chapter 8's debt limits | not formalised (cross-reference) |
| — | Present-value algebra | `basic_summable_shift`, `fwdPV_zero`, `fwdPV_add`, `fwdPV_sub`, `fwdPV_nonneg` |

### §10.2.1 Optimal consumption/savings when `b_{t+1} ≥ 0`

| Source | Claim | Lean |
|---|---|---|
| p. 381 | The no-borrowing problem | `NBFeasible`, `NBOptimal`, `nb_pv_le` |
| (10.2.6a), (10.2.6b), p. 381 | First-order conditions are sufficient | `kkt_sufficient` |
| (10.2.6a), p. 381 | Necessity of (10.2.6a) | `eq_10_2_6a_necessary` |
| (10.2.6b), p. 381 | Necessity of (10.2.6b); interior Euler equation | `eq_10_2_6b_necessary`, `euler_interior` |
| p. 381 | Perturbation argument used for necessity | `perturbC`, `perturbB`, `perturb_feasible`, `perturb_lifetime`, `perturb_le`, `perturb_hasDerivAt` |
| p. 381 | `c_{t+1} = c_t` when `b_{t+1} > 0`; constrained: `b_{t+1} = 0`, `y_t + b_t = c_t < c_{t+1}` | `eq_10_2_6_consequences` |
| p. 380 | Role of the Inada condition (`c ≥ 0` never binds after positive consumption) | `inada_forward`, `inada_backward` |
| Example 1, p. 381 | PV `(y_h + βy_l)/(1 − β²)`, `c̄ = (y_h + βy_l)/(1 + β)` | `example_1_pv`, `examples_alt_hasSum`, `ex1y` |
| Example 1, p. 381 | `c_t = c̄`, savings `(y_h − y_l)/(1 + β)` at even `t`, `0` at odd `t`; optimal and unique | `example_1`, `ex1b` |
| Example 1, footnote 4, p. 381 | Never constrained; `b_t = 0` does not mean constrained; multiplier | `example_1_unconstrained`, `multiplier` |
| Example 2, p. 381 | `c₀ = y_l`, `b₁ = 0`, then Example 1 | `example_2`, `ex2y`, `ex2c`, `ex2b` |
| Example 2, p. 381 | Constrained in the first period only | `example_2_constrained` |
| p. 381, footnote 5 | Constraint matters until the period of highest remaining annuity value | not formalised (forward reference to Chapter 17's general result; imprecise as stated here) |
| Example 3, p. 382 | `λβ < 1` | `example_3_lam_beta` |
| Example 3, p. 382 | `c_t = λᵗ`, `b_t = 0` optimal; always constrained | `example_3` |

### §10.2.2 Optimal consumption/savings when `b_{t+1} ≥ b̃_{t+1}`

| Source | Claim | Lean |
|---|---|---|
| Example 4, p. 382 | PV `1/(1 − λβ)`, `ĉ = (1 − β)/(1 − λβ)` | `example_4_pv`, `ex4c` |
| (10.2.7), p. 382 | `b_t = (1 − λᵗ)/(1 − βλ)`, the forward solution of the budget | `eq_10_2_7`, `ex4b`, `examples_lam_summable` |
| Example 4, p. 382 | `ĉ` optimal under the natural limit; `b_t > b̃_t = −λᵗ/(1 − βλ)` | `example_4`, `example_4_natDebtLimit` |
| Example 4, p. 382 | "more and more debt"; the plan violates no borrowing | `example_4_debt` |
| Example 5, p. 382 | `λ < 1`: `b_t ≥ 0`, `ĉ` optimal under no borrowing | `example_5` |
| — | `R⁻¹ = β`, `R > 0` | `examples_inv`, `examples_R_pos` |

## §10.3 Government finance

| Source | Claim | Lean |
|---|---|---|
| (10.3.1), p. 383 | Government budget constraint | `GovBudget`, `GovFeasible` |
| (10.3.2), p. 383 | Forward solution under no-Ponzi, and its converse | `eq_10_3_2`, `eq_10_3_2_converse` |
| p. 383 | The no-Ponzi condition is needed | `govBudget_ponzi` |
| (10.3.3), p. 383 | Tax-adjusted budget | `NatFeasible`, `NBFeasible` |
| (10.3.4), p. 383 | Forward solution of the household budget | `eq_10_3_4` |
| (10.3.4), p. 384 | "a single intertemporal budget constraint" | `natFeasible_iff`, `natural_partial_le`, `natural_pv_split`, `natFeasible_of_pv` |
| (10.3.5), p. 383 | Natural debt limit with taxes | `natDebtLimit`, `natDebtLimit_budget` |
| p. 384 | The budget set depends only on the PV of taxes | `natConsSet_eq` |
| Definition, p. 384 | Equilibrium | `NatEquilibrium`, `NatOptimal`, `GovFeasible` |
| Proposition 1, (10.3.6)–(10.3.8), p. 384 | Ricardian equivalence under the natural debt limit | `proposition_1`, `adjustedAssets` |
| p. 385 | The adjusted borrowing plan satisfies (10.2.4) | `proposition_1_tvc` |
| p. 385, footnote 6 | Backward solution `b_k = ∑_{j=1}^{k} Rʲ(y − τ − c)_{k−j} + Rᵏ b₀` | `footnote_6_backward` |
| p. 385, footnote 6 | `b̄_k − b̂_k` and `R^{1−k}(b̄_k − b̂_k) = R ∑_{t<k} R^{-t}(τ̂_t − τ̄_t)` | `footnote_6_difference` |
| p. 385, footnote 6 | Transversality carries over to `b̂` | `footnote_6_tvc` |
| p. 386 | Under no borrowing a PV-preserving tax change can break equivalence | `prop_1_fails_no_borrowing`, `cexTax` |
| Proposition 2, p. 386 | As printed (without (10.3.6)): false | `proposition_2_printed_false`, `cexTransfer` |
| Proposition 2, p. 386 | Corrected (with (10.3.6) and (10.2.4)), with proof | `proposition_2` |
| Proposition 2 (proof) | The budget binds at an optimum | `nb_budget_binds` |
| Proposition 2 (proof) | Interior bequests make consumption constant | `nb_interior_constant` |
| — | Utility of a one-date change; optimality of constant consumption | `Utility.lifetime_update`, `Utility.lifetime_update_lt`, `Utility.lifetime_const`, `Utility.constant_optimal` |

## §10.4 Linked generations interpretation

| Source | Claim | Lean |
|---|---|---|
| p. 387 | Dynasty preferences `u(c_t) + βV(b_{t+1})`, bequests `b_{t+1} ≥ 0` | `DynastyFeasible`, `dynastyValue` |
| (10.4.1)–(10.4.2), p. 387 | Recursion for `V` | `eq_10_4_1` |
| (10.4.1), p. 387 | Supporting bounds and concatenation | `dynastyBound`, `dynasty_summable`, `dynasty_le_bound`, `dynasty_ge_bound`, `dynasty_bddAbove`, `dynastyValue_le_bound`, `dynasty_rhs_bddAbove`, `dynasty_nonempty`, `dynasty_tail`, `dynasty_cons`, `dynasty_shift`, `lifetime_split` |
| p. 387 | "equivalent in consumption outcomes" to the no-borrowing model | `linked_generations_optimal`, `linked_generations_converse` |
| p. 387 | Restricted Ricardian proposition with an operative bequest motive | `linked_generations_ricardian` |

## §10.5 Concluding remarks

| Source | Claim | Lean |
|---|---|---|
| §10.5, pp. 388–389 | Government lending abroad; general-equilibrium preview (Chapter 13); literature (Seater, Diamond, Blanchard, Barro, Bernheim–Bagwell, Barsky–Mankiw–Zeldes, Kimball–Mankiw, Bassetto–Kocherlakota) | not formalised (narrative; the breakdown under no borrowing is `prop_1_fails_no_borrowing`) |
