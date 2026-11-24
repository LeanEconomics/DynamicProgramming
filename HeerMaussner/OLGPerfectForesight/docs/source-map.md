# Source map: Heer and Maußner Chapter 10

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling: Computational Methods and
Applications*, 3rd edition (Springer, 2024), Chapter 10, Overlapping Generations Models with
Perfect Foresight, pp. 543–625 (printed pages), including Appendix A.10 and Problems 10.1–10.8.
Lean names are relative to `HM.OLGPerfectForesight`. Departures from the book are in
[corrections](corrections.md). The chapter has no numbered theorems, propositions or definitions.

Reused from dependencies. `HMFunctionApproximation`: `HM.FunctionApproximation.chebXiInv`,
`HM.FunctionApproximation.eq_13_28` (the map `ξ^{−1}`). `HMNonlinearEquations`:
`HM.NonlinearEquations.newtonMap` (15.13), `HM.NonlinearEquations.broydenUpdate`,
`HM.NonlinearEquations.eq_15_14` (Broyden's secant condition). Mathlib: `Matrix.inv_kronecker`,
`Matrix.kronecker_apply`, `intermediate_value_Icc`, `Finset.sum_fiberwise`,
`ContinuousLinearMap.inverse_equiv`. Results stated in the dependencies and cited, not re-proved:
convergence of the secant update of p. 554 (`HM.NonlinearEquations.eq_15_11_converges`), local
convergence of Newton (`HM.NonlinearEquations.theorem_15_3_1`), the inverse Broyden update (15.17)
(`HM.NonlinearEquations.eq_15_17`), Gauss–Seidel (`HM.NonlinearEquations.gauss_seidel_converges_exact`).

## §10.1 Introduction (pp. 543–545)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 543–545, fns 1–4 | Literature, perpetual youth, Auerbach–Kotlikoff | narrative |

## §10.2.1 An elementary model (pp. 545–549) — `Utility`, `Elementary`

| Source | Claim | Lean |
| --- | --- | --- |
| (10.1), p. 545 | Lifetime utility `Σβ^{s−1}u` | definition of the problem; `pathValue` |
| (10.2), p. 546 | Utility `((c(1 − l)^γ)^{1−η} − 1)/(1 − η)` | `akUtil`, `akUtil_eq` |
| p. 546, fn 7 | `R(c, l) = η − γ(1 − η)` (Swanson (1.51)) | `swansonRRA`, `akUtil_partials_c`, `akUtil_rra`, `akUtil_hasDerivAt_cc`, `akUtil_hasDerivAt_cl`; IES condition `akUtil_swanson_lambda` |
| (10.3)–(10.5), p. 546 | Budgets of workers and retirees, income `y^s` | `elemIncome`, `elem_income_sum` |
| (10.6a)–(10.6c), p. 547 | First-order conditions; marginal utilities of (10.2) | `akUtil_hasDerivAt_c`, `akUtil_hasDerivAt_l` |
| (10.7a), p. 547 | `u_{1−l}/u_c = γc/(1 − l) = (1 − τ)w` | `eq_10_7a`, `eq_10_7a_ratio` |
| (10.7b), p. 547 | `1/β = (u_c^{s+1}/u_c^s)(1 + r)` | `eq_10_7b` |
| (10.8), p. 547 | Cobb–Douglas output | `cdOutput` |
| (10.9a)–(10.9b), p. 548 | Factor prices are marginal products | `cdWage`, `cdRate`, `eq_10_9a`, `eq_10_9b` |
| (10.10), p. 548 | `τwL = (T^R/T)pen`; tax adjusts | `eq_10_10_tax_closed_form` |
| (10.11a)–(10.11c), p. 548 | Recursive household problem | `bwdValue` (backward Bellman recursion); age range of (10.11b) corrected (correction 1) |
| (10.12a)–(10.12b), p. 549 | Aggregation | hypotheses `hL`, `hK` of `eq_10_13_walras` |
| (10.13), p. 549 | Goods-market clearing | `eq_10_13_walras` (Walras' law, from budgets, (10.10), (10.12), (10.9)), `elem_euler_theorem` |
| p. 549 | Calibration | not formalised (calibration) |

## §10.2.2 Computational methods (pp. 550–552) — `Elementary`

| Source | Claim | Lean |
| --- | --- | --- |
| Algorithm 10.2.1, p. 550 | Fixed point in `(K, L)` | as for Algorithm 10.4.1: `transGap`, `transition_root_iff_fixed`; steps 2–3: `shooting_*` |
| p. 551 | `2⁴⁰ ≈ 1.1·10¹²` histories at age 40 | `elem_history_count` |
| pp. 551–552 | Direct computation vs dynamic programming; literature | narrative |

## §10.2.3 Direct computation (pp. 552–555) — `Shooting`

| Source | Claim | Lean |
| --- | --- | --- |
| (10.14a), p. 552 | Labour condition with budget | `eq_10_14a_income` |
| (10.14b), p. 552 | Worker Euler equation | `eq_10_14b_power`, `euler_power_iff` |
| (10.15), p. 553 | Euler equation at `T^W` | `eq_10_15_power` |
| (10.16), p. 553 | Retiree Euler equation | `eq_10_16_power`, `euler_power_iff` |
| p. 553 | 99 equations in 99 unknowns | narrative (count); the system is `shooting_backward_unique` |
| p. 553 | Backward iteration from a guess of `k⁶⁰`; steady state iff `k¹ = 0` | `shootC`, `shootK`, `shooting_backward_unique`, `shooting_backward_spec`, `shooting_steady_state_iff` |
| p. 553 | Cannot iterate forward with endogenous labour | refuted in exact arithmetic: `shooting_forward_determined`, `shooting_forward_endogenous`, `euler_forward_unique` (correction 2) |
| p. 554 | Secant update for `k⁶⁰`; root exists | `shooting_continuous`, `shooting_root_exists`; secant convergence in the dependency (`HM.NonlinearEquations.eq_15_11_converges`) |
| p. 554–555, Figs 10.1–10.2 | `K = 0.940`, `L = 0.237`, `pen`, `r`, `τ = 13.0%` | `elem_tax_benchmark` (`τ = 3/23`); other numbers not formalised (solver output) |

## §10.2.4 Policy functions (pp. 556–561) — `PolicyFunctions`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 556 | Policy functions on `[k_min, k_max]`; profile from `k¹ = 0` | `pathValue`, `backward_induction_attained` |
| p. 557 | One backward sweep from known `v^T`, no initial guess | `bwdValue`, `backward_induction_upper`, `backward_induction_attained` |
| p. 557 | `(c, l)` in closed form given `(k, k′)` | `policy_closed_form` |
| p. 558 | Storage `2·T·n_k + T^W·n_k = 800` | `policy_storage_count` (it is 8000; correction 3) |
| p. 559 | `ξ^{−1}(k) = (2k − k_min − k_max)/(k_max − k_min)` | `policy_xi_inv` |
| p. 559 | Chebyshev collocation, Algorithm 13.8.1 | not formalised here (method of Chapter 13; `HMFunctionApproximation`) |
| p. 560 | "60 times faster" | `policy_speed_ratio` (6.2 and 14 times; correction 4) |
| Table 10.1, pp. 558–561 | Runtimes, accuracy | not formalised (numerical output) |

## §10.3 The Laffer curve (pp. 561–578) — `Demographics`, `Utility`, `Laffer`

| Source | Claim | Lean |
| --- | --- | --- |
| (10.17), p. 562 | `N_t = Σ N_t μ^s` | `eq_10_17` |
| fn 22, p. 562 | Stationary population grows at `n` (general `T`) | `fn22_cohort_growth`, `fn22_population_growth` |
| (10.18), p. 563 | `μ^s = φ^{s−1}μ^{s−1}/(1 + n)`; normalisation | `eq_10_18`, `ageWeight`, `ageShare`, `ageWeight_closed_form`, `ageWeight_pos`, `ageShare_sum`, `ageShare_recursion` |
| (10.19), p. 563 | Lifetime utility with survival | definition of the problem |
| (10.20), p. 563 | Trabandt–Uhlig utility | `tuUtil`, `tuUtilLog` |
| (10.21)–(10.22), p. 564 | Non-capital income and budget | `appendix_10_income_sum`; hypothesis of `eq_10_36` |
| (10.23a), p. 565 | `λ(1 + τ^c) = u_c` | `tuUtil_hasDerivAt_c`, `tuUtilLog_hasDerivAt_c` |
| (10.23b), p. 565 | Labour condition | `tuUtil_hasDerivAt_l`, `tuUtilLog_hasDerivAt_l` |
| (10.23c)–(10.23d), p. 565 | Equal returns; portfolio indeterminate | `eq_10_23_no_arbitrage`, `eq_10_23_portfolio_indeterminate` |
| (10.24)–(10.27), p. 566 | Technology, firm conditions | `eq_10_9a`, `eq_10_9b` with `A_tL_t` |
| (10.28)–(10.33), pp. 566–567 | Government, bequests, taxes, aggregation, pensions, goods market | hypotheses of `appendix_10_bequests`; stationary forms below |
| (10.34a)–(10.34b), p. 568 | Stationary factor prices | `eq_10_34a`, `eq_10_34b` |
| (10.35)–(10.36), p. 568 | Stationary budget | `eq_10_36` |
| (10.37a)–(10.37d), p. 568 | Stationary first-order conditions, `λ̃ = λA^η` | `eq_10_37a`, `eq_10_37b`, `eq_10_37cd` |
| (10.38), p. 568 | Stationary government budget | `eq_10_38` |
| (10.39), p. 569 | Stationary pension budget | `eq_10_39` |
| (10.40), p. 569 | Stationary resource constraint | `eq_10_40` |
| (10.41a), (10.41c), p. 571 | `Ω̃ = Σμ^sã^s`, `K̃ = Ω̃ − B̃` | `eq_10_41c` |
| (10.41b), p. 571 | `L̃ = Σμ^sȳ^sl^s` | definition (hypothesis `hL` of `appendix_10_aggregate_identity`) |
| (10.41d), p. 571 | Transfers | `eq_10_41d`, `eq_10_41d_printed_iff`, `eq_10_41d_printed_counterexample` (correction 5) |
| (10.41e), p. 571 | `τ^p` | `eq_10_41e` |
| p. 571 | 119 equations and unknowns | narrative (count) |
| p. 572 | Initial `K̃ = 0.0499` from `r − δ = 0.04` | `laffer_initial_K_counterexample` (correction 6) |
| p. 572 | Approximation `β ≈ (1 + g_A)^η/R^b` | follows from `eq_10_37cd` with a flat profile; not separately stated |
| p. 573 | Homotopy over `T^R`, dampening | not formalised (numerical procedure; no convergence claim) |
| p. 575 | Consumption falls when `βφ^s < R^b` | `laffer_retiree_consumption_falls_iff`, `laffer_printed_criterion_vacuous` (correction 7) |
| p. 576 | s-Laffer: transfers absorb revenue; budget "(10.33)" | `laffer_s_transfers` (reference corrected, correction 8) |
| pp. 576–578, Figs 10.3–10.9, Tables 10.2–10.3 | Laffer peaks 66.9%/70.9%, parallel computing, runtimes | not formalised (numerical output, calibration) |

## §10.4 The transition path (pp. 579–589) — `Elementary`, `Transition`

| Source | Claim | Lean |
| --- | --- | --- |
| Example 10.4.1, pp. 580–581 | 6-period model; `τwL = pen/3` | `eq_10_10_tax_closed_form` with `T^R/T = 1/3`; `eq_10_13_walras` |
| p. 582 | `τ` falls from 13.04% to 9.09% | `elem_tax_benchmark`, `elem_tax_six_period_new` |
| Algorithm 10.4.1, p. 582 | Transition as a fixed point | `transGap`, `transition_root_iff_fixed` |
| (10.42a)–(10.42b), p. 583 | Cohort first-order conditions | `eq_10_7a`, `eq_10_7b`, `eq_10_14b_power` along a price path |
| p. 584 | First guess `(0.663, 0.667, …)` | `transition_initial_guess` (correction 9) |
| pp. 584–585 | Cohorts alive at `t = 1` use old choices; `K₁ = K₀` (p. 587) | `transition_unexpected_K1` |
| p. 586 | Linear update with `φ = 0.8` | `transLinearUpdate`, `transition_linear_update_fixed_iff` |
| p. 587 | Newton–Raphson on `g`, 40 × 40 Jacobian | `transition_newton_fixed_iff`, `transition_dimensions` |
| pp. 587–588 | Broyden; Ludwig's diagonal initial Jacobian | `transition_broyden_secant`, `transition_kronecker_block_diagonal` |
| Table 10.4, Figs 10.10–10.12 | Runtimes, iterations | not formalised (numerical output) |

## §10.5 The demographic transition (pp. 589–613) — `Utility`, `Demographics`, `ExogenousLabour`, `Transition`

| Source | Claim | Lean |
| --- | --- | --- |
| (10.43)–(10.44), p. 592 | Lifetime utility; Cobb–Douglas utility | `cdUtil`, `cdUtil_eq` |
| (10.45)–(10.52), pp. 593–595 | Firms, government, pensions, goods market | as in §10.3 (`eq_10_9a`, `eq_10_9b`, `eq_10_13_walras`) |
| (10.53a), p. 596 | Labour condition | `cdUtil_hasDerivAt_l`, `eq_10_53a_ratio` |
| (10.53b), p. 596 | Euler equation | `cdUtil_hasDerivAt_c`, `eq_10_53b_linear` |
| p. 596, items 1–8 | Equilibrium definition | definitions; item 3 index corrected (correction 10) |
| p. 596, item 9 | Distribution dynamics | `item9Next`, `item9_mass_one`, `item9_inverse_form` (correction 10) |
| fn 41, p. 597 | Frisch elasticity `(1 − γ(1 − η))/η·(1 − l)/l = 1.48` | `frischElasticity`, `frisch_linear_system`, `fn41_frisch` (value 1.46; correction 11) |
| Algorithm 10.5.1, p. 598 | Transition with Broyden | `transGap`, `transition_root_iff_fixed`, `transition_broyden_secant` |
| (10.54), p. 599 | Cohort recursion | `eq_10_54_cohort`, `eq_10_54_growth_after_lifetime` |
| pp. 600–602 | Two-generation example `g₁ = n`, `1 + g₂ = (2 + 2n)/(2 + n)`, `g₃ = 0` | `demog_two_generation_example` |
| p. 602 | Dependency ratio 44% ⇒ 2.3 workers per retiree | `demog_workers_per_retiree` |
| p. 603 | Exogenous labour: `c̃^s = κc̃^{s+1}`, linear system | `eq_10_53b_linear`, `exog_lifetime_budget`, `exogTheta`, `exogTheta_pos`, `exog_consumption_profile`, `exog_linear_system_unique`, `exog_linear_system_exists` |
| p. 603 | "another 73 linear equations" | `exog_equation_count` (correction 12) |
| p. 603 | Flat-consumption guess `1/β = φ^s(1 + (1 − τ^k)r)`; `K̃ = 7.01` | `exog_flat_consumption`, `exog_flat_consumption_no_growth` (correction 13) |
| pp. 604–606 | Nested steady-state computation, tâtonnement, non-steady initial states | not formalised (numerical procedure) |
| p. 608, fn 48–49 | Oldest household born `t = −68`; Jacobian `I₃₀₀ ⊗ J_ss` | `transition_dimensions`, `transition_kronecker_block_diagonal`, `transition_kronecker_inverse` |
| p. 609 | Line search (Algorithm 15.3.3), tâtonnement `ψ = 0.9` | `transition_linear_update_fixed_iff`; line search in the dependency |
| fn 52, p. 612 | `r`, `w` monotone in `k = K/(AL)` | `fn52_rate_ratio`, `fn52_wage_ratio`, `fn52_rate_strictAnti`, `fn52_wage_strictMono` |
| §10.5.2–10.5.4, Figs 10.13–10.23 | Calibration, Ginis, results | not formalised (data, numerical output) |

## §10.6 Conclusion (pp. 614–617)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 614–617 | Literature survey | narrative |

## Appendix A.10 (pp. 618–619) — `Bequests`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 618 | Summed budgets, pensions eliminated, Euler's theorem | `appendix_10_income_sum`, `appendix_10_aggregate_identity` |
| p. 619 | `μ^{s+1}_{t+1} = φ^sμ^s_t/(1 + n)`, newborns hold nothing | `appendix_10_next_assets` |
| p. 619 | `B̃eq = (1 + g_A)Σμ^s(1 − φ^s)(k̃^{s+1} + b̃^{s+1})` | `appendix_10_bequests` |
| (10.29), p. 567 | Its stationary pendant | `eq_10_29_stationary` |

## Problems (pp. 620–625) — `Problems`

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 10.1 | Newton on `k¹(k⁶⁰) = 0` | `problem_10_1_newton_fixed_iff`; the computation is not formalised |
| Problem 10.2 | Earnings-related pensions: labour first-order condition | `problem_10_2_pension_deriv`, `problem_10_2_objective_deriv`, `problem_10_2_foc`; the employment/welfare comparison is computational |
| Problem 10.3 | Laffer curve in 2050 | computational, not formalised |
| Problem 10.4 | Money-age distribution: `π = μ`; money demand | `problem_10_4_inflation`, `problem_10_4_money_deriv`, `problem_10_4_mrs`; steady state, Ginis, correlations computational |
| Problem 10.5 | 6-period model by VFI; anticipated policy | computational, not formalised |
| Problem 10.6 | Demographic transition variants | computational, not formalised |
| Problem 10.7 | Gauss–Seidel for the transition | computational; Gauss–Seidel convergence under Carnahan's condition is in the dependency (`HM.NonlinearEquations.gauss_seidel_converges_exact`); the book states no convergence claim |
| Problem 10.8 | Boppart–Krusell: BGP growth `1.6%`, `−0.4%`; Frisch elasticity | `bkUtil`, `problem_10_8_uc`, `problem_10_8_ul`, `problem_10_8_ull`, `problem_10_8_ulc`, `problem_10_8_ucc`, `problem_10_8_powers`, `problem_10_8_intratemporal`, `problem_10_8_bgp`, `problem_10_8_rates`, `problem_10_8_frisch`; recalibration computational |

## Beyond the text, deferred

| Item | Status |
| --- | --- |
| Existence of the OLG steady state (of a root of `k^T ↦ k¹` or of Algorithm 10.2.1's fixed point) | beyond the text, deferred (the book claims none); `shooting_root_exists` gives a root under a sign change |
| Existence of the transition path (fixed point of the 1500-dimensional map) | beyond the text, deferred |
| Saddle-point stability of the steady states (p. 583, referred to §11.3) | beyond the text, deferred |
| Broyden superlinear convergence | beyond the text, deferred (as in Chapter 15) |
