# Heer and Maußner Chapter 7: Discrete State Space Value Function Iteration, in Lean

This is the `HeerMaussner/ValueFunctionIteration` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 7 of Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling:
Computational Methods and Applications*, 3rd edition (Springer, 2024), cited by the printed pages
(369–409), including Problems 7.1–7.3. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 7 solves the Ramsey model and the stochastic growth model by value function iteration on a
finite grid: the choice of grid and initial values, the stopping rule, monotone and binary
search, policy and modified policy iteration, interpolation between grid points, the linear
programming formulation of Trick and Zin, irreversible investment and the benchmark business cycle
model. The discrete problems are built as Markov decision processes of Sargent and Stachurski, so
the contraction, convergence, policy-improvement and Newton results come from the
`MarkovDecisionProcesses` and `PolicyIterationNewton` libraries; the chapter-specific mathematics
is proved here. Printed errors are corrected with Lean counterexamples: the binary search of
Algorithm 7.2.1 never stops for `n = 2` (or `n = 3` with the maximum at the end), Kremer's
`log₂ n` bound fails at `n = 7`, the stopping rule does not bound the policy's error by `ε`, a
missing inverse in policy evaluation, the rate `β^{k+1}` of modified policy iteration, the
Gauss–Hermite width `µ`, the order of `V⁰ = U(I − βP′)⁻¹`, the continuity conditions of the
spline LP, the capping trick for irreversible investment, the scaling of Problem 7.2 and the
interest-rate hint of Problem 7.3 (see [corrections](docs/corrections.md)). Tables, figures,
timings and code are listed as not formalised in the [source map](docs/source-map.md). The
library contains **152 theorems**.

* **The discrete Ramsey model** (§§7.1–7.2): the grid problem as an MDP (`ramseyMDP`), its
  Bellman equation (`grids_bellman`), contraction and convergence (`grids_contraction`,
  `grids_vfi_converges`, `grids_vfi_linear_rate`), uneven and logarithmic grids
  (`grids_uneven_last`, `grids_log_last`), initial values (`grids_T_zero`,
  `grids_stationary_value`), the curse of dimensionality.
* **Stopping rule** (p. 373): `‖v^s − v*‖ < ε` (`stopping_rule_value`), the greedy-policy bound
  `2βε/(1 − β)` (`stopping_rule_policy`) and a counterexample to `< ε`
  (`stopping_rule_policy_counterexample`).
* **Monotonicity, concavity, interpolation** (pp. 374–378): the monotone search restriction for
  every iterate (`gridsearch_monotone_argmax`, `gridsearch_search_restriction`), concave
  sequences have a peak (`gridsearch_concave_hasPeak`), the bracket `[K_{j−1}, K_{j+1}]`
  (`gridsearch_bracket`, `gridsearch_bracket_strict`), linear interpolation (7.5).
* **Binary search** (Algorithm 7.2.1): the printed loop never stops for `n ≤ 3`
  (`algorithm_7_2_1_printed_loops_two`, `algorithm_7_2_1_printed_loops_three`), is correct for
  `n ≥ 4` (`algorithm_7_2_1_printed_correct`); the corrected search terminates and is correct
  (`algorithm_7_2_1_correct`), with between `⌊log₂(n − 2)⌋` and `⌈log₂(n − 2)⌉` passes (`bsSteps_le`,
  `bsSteps_ge`, `algorithm_7_2_1_kremer_counterexample`, `algorithm_7_2_1_thousand`).
* **Policy iteration** (pp. 376–377): (7.3) (`eq_7_3`), sparsity of `I − βQ` (`pi_nonzeros_le`,
  `pi_nonzeros_eq`), improvement, Newton form and termination (`pi_improvement`, `pi_newton`,
  `pi_terminates`), modified policy iteration (7.4) and its rate (`eq_7_4`, `mpi_rate_settled`,
  `mpi_rate_counterexample`).
* **Stochastic models** (§7.3): the discrete problem (7.7) (`stochMDP`, `eq_7_7`, `eq_7_9`), the
  employment chain, the Gauss–Hermite grid width (`stoch_gh_grid_condition`, `stoch_gh_mu`,
  `stoch_gh_mu_value`), per-shock steady states (7.10) and `K(z)` (`eq_7_10_monotone`,
  `stoch_steadyK_spec`), `V⁰ = U(I − βP′)⁻¹` (`eq_V0`), the vectorised `Q` and (7.12)
  (`stoch_vec_eq`, `eq_7_12`), the interpolated iteration (7.13) as a contraction
  (`eq_7_13_contraction`), `P₁ ⊗ P₂` (`stoch_kronecker_isMarkov`).
* **Linear programming** (§7.3.7): `v*` is the least feasible vector and the unique minimiser of
  the Trick–Zin LP (`lp_feasible_ge_vstar`, `lp_vstar_unique_min`), the matrix `A` and index of
  (7.14) (`eq_7_14_A`, `lp_row_index`, `eq_7_14_solution`), the spline-reduced LP
  (`lp_spline_variables`, `lp_spline_continuity_iff`).
* **Irreversible investment** (§7.4.1): the feasible set (7.15), the search start, what the
  capping trick (7.16) does and does not do (`irr_capped_correct`, `irr_capped_counterexample`,
  `irr_capped_zero_value`).
* **The benchmark model** (§7.4.2): `β̃ = βa^{1−η}` (`bm_discount`), the scaled resource
  constraint, the hours condition (7.17) (`bm_hasDerivAt`, `eq_7_17`) and its unique solution
  (`eq_7_17_unique`).
* **Problems**: KKT, envelope and Euler equation for Problem 7.1, the recursive utility by
  iterated expectations and the corrected scaling for Problem 7.2, and the analytic parts of the
  Erosa–Ventura model of Problem 7.3.

All names are in the namespace `HM.ValueFunctionIteration`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Grids](HMValueFunctionIteration/Grids.lean) | 19 | The discrete Ramsey model as an MDP, grids, initial values (HM §§7.1–7.2, pp. 369–374) |
| [StoppingRule](HMValueFunctionIteration/StoppingRule.lean) | 6 | The stopping rule and the greedy-policy bound (HM p. 373) |
| [GridSearch](HMValueFunctionIteration/GridSearch.lean) | 17 | Monotone search, concave sequences, brackets, linear interpolation (HM pp. 374–378) |
| [BinarySearch](HMValueFunctionIteration/BinarySearch.lean) | 17 | Algorithm 7.2.1 as printed and corrected, pass counts (HM p. 375) |
| [PolicyIteration](HMValueFunctionIteration/PolicyIteration.lean) | 18 | (7.3), sparsity, policy iteration, modified policy iteration (7.4) (HM pp. 376–377) |
| [Stochastic](HMValueFunctionIteration/Stochastic.lean) | 32 | (7.7)–(7.13), Gauss–Hermite width, steady states, `V⁰`, Kronecker chains (HM §7.3, pp. 383–396) |
| [LinearProgramming](HMValueFunctionIteration/LinearProgramming.lean) | 13 | The Trick–Zin LP (7.14) and its spline reduction (HM §7.3.7, pp. 391–392) |
| [Irreversible](HMValueFunctionIteration/Irreversible.lean) | 7 | (7.15)–(7.16), nonnegative investment (HM §7.4.1, pp. 398–401) |
| [Benchmark](HMValueFunctionIteration/Benchmark.lean) | 8 | Scaling and the hours condition (7.17) (HM §7.4.2, pp. 401–404) |
| [Problems](HMValueFunctionIteration/Problems.lean) | 15 | Problems 7.1–7.3 (HM pp. 405–409) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
