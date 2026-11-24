# Source map: Heer and Maußner Chapter 7

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling: Computational Methods and
Applications*, 3rd edition (Springer, 2024), Chapter 7, Discrete State Space Value Function
Iteration, pp. 369–409 (printed pages), including Problems 7.1–7.3. Lean names are relative to
`HM.ValueFunctionIteration`. Departures from the book are in [corrections](corrections.md).

Reused from dependencies. Sargent–Stachurski `MarkovDecisionProcesses`
(`SargentStachurski.MarkovDecisionProcesses`): `MDP`, `MDP.T`, `MDP.Tσ`, `MDP.vσ`, `MDP.vstar`,
`MDP.isContractionOn_T`, `MDP.isFixedPt_T_vstar`, `MDP.tendsto_iterate_T`,
`MDP.norm_iterate_T_sub_vstar_le`, `MDP.vσ_eq_inv`, `MDP.vσ_le_vσ_of_isGreedy`,
`MDP.isOptimal_of_hpi_fixed`, `MDP.newton_step_eq_vσ`, `MDP.tendsto_opi_inner`, `IsMarkov`,
`IsContractionOn`. `PolicyIterationNewton` (`DPExtensions.PolicyIterationNewton`):
`FiniteMDP.exists_pi_terminates_finite`, `PolicyModel.quadratic_rate`, `PolicyModel.pb_bound`.
`MonotonePolicies` (`DPExtensions.MonotonePolicies`): Topkis's theorem `topkis_strict`, cited for
comparison (the grid statement here is proved directly, under strict concavity on `[0, ∞)` only).
`HMNonlinearEquations`: `algorithm_15_4_1_golden` (golden-section search). `HMFunctionApproximation`:
the cubic-spline theorems `spline_cubic_*`. `AKMMComputationalTools` (transitive):
`linInterp_kink_not_differentiable`. `HMBasicModels`: the continuous Ramsey model of Ch. 1.

## §7.1 Introduction (pp. 369–371) — `Grids`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 370 | VI on a discrete state space converges to the exact value function of the discrete problem | `grids_vfi_converges`, `eq_7_9` |
| p. 370 | Curse of dimensionality: `nᵈ` grid points | `grids_curse_of_dimensionality` |
| p. 370 | Parallelisation, GPUs, Kirkby (2017) | narrative |

## §7.2 Deterministic models (pp. 371–382)

| Source | Claim | Lean |
| --- | --- | --- |
| (7.1), p. 371 | Bellman equation of the Ramsey model; on the grid | `ramseyMDP`, `grids_bellman`, `grids_T_apply`, `grids_B_apply`, `grids_mem_Γ` |
| p. 372 | The optimal path approaches `K*` monotonically, `βf′(K*) = 1` | Ch. 1 result (`HMBasicModels`), not re-proved |
| p. 372 | The stationary solution of the discrete problem differs from `K*` | not formalised (qualitative) |
| p. 372 | Uneven grid `Kᵢ = K₁ + Δ(i − 1)²`, `Δ = (Kₙ − K₁)/(n − 1)²` | `unevenGrid`, `grids_uneven_first`, `grids_uneven_last`, `grids_uneven_strictMono`, `grids_uneven_spacing` |
| p. 372 | Grid with constant logarithmic distance | `logGrid`, `grids_log_last`, `grids_log_spacing` |
| p. 372 | "Neither grid type dominates uniformly" | not formalised (numerical) |
| p. 373 | Discrete Bellman iteration on `Dᵢ = {K ∈ K : K ≤ f(Kᵢ)}`, convergence by the contraction mapping theorem (fn 3, Judd Thm 12.1.1) | `grids_contraction`, `grids_vfi_converges`, `grids_vfi_geometric` |
| p. 373 | Start: `max u(f(K) − K′) + β·0` is solved by `K′ = 0`, `vᵢ⁰ = u(f(Kᵢ))` | `grids_initial_zero_continuation`; on the grid `grids_T_zero` |
| p. 373 | Stopping rule `‖v^{s+1} − v^s‖ < ε(1 − β)` ⇒ `‖v^s − v*‖ < ε` | `stopping_rule_value`, `stopping_rule_next`, `stopping_rule_aposteriori` |
| p. 373 | "the error in accepting `h^s` … is smaller than `ε`" | false: `stopping_rule_policy_counterexample`; corrected `stopping_rule_policy`, `stopping_rule_greedy_loss` (correction 6) |
| p. 373 | Built-in max routines, parallel outer loop | narrative |
| p. 374 | `V(K*) = u(f(K*) − K*)/(1 − β)` as initial value | `grids_stationary_value`, `grids_stationary_value_tsum` |
| p. 374 | Monotone policy ⇒ search from `j*_{i−1}` | `gridsearch_monotone_argmax`, `gridsearch_search_restriction`, `gridsearch_four_point` |
| (7.2), p. 374 | `φ(K′)` strictly concave (fn 4) | on the grid under explicit hypotheses: `gridsearch_phi_concave` (departure 16) |
| p. 374 | A concave grid function is increasing then decreasing | `IsConcaveSeq`, `HasPeak`, `gridsearch_concave_hasPeak`, `gridsearch_peak_max`, `gridsearch_peak_increasing`, `gridsearch_peak_decreasing` |
| p. 375 | Kremer: at most `log₂(n)` steps | false for `n = 7`: `algorithm_7_2_1_kremer_counterexample`; true bound `algorithm_7_2_1_log_bound`, `bsSteps_le`, `bsSteps_ge` (correction 5) |
| p. 375 | "instead of 1000 function evaluations … no more than 13" | `algorithm_7_2_1_thousand` (correction 5) |
| Alg. 7.2.1, p. 375 | Binary search | `bsStep`, `bsStep_cases`, `bsStep_gap`, `bsStep_peak`, `best3`, `best3_spec`; printed: `algorithm_7_2_1_printed_loops_two`, `algorithm_7_2_1_printed_loops_three`, `algorithm_7_2_1_printed_loops_three_concave`, `algorithm_7_2_1_printed_correct`, `bsSteps_printed`; corrected: `bsSearch`, `bsSteps`, `bestOf`, `bestOf_spec`, `bsSearch_spec`, `algorithm_7_2_1_correct` (correction 5) |
| p. 375 | Stop when the policy is unchanged for several iterations | heuristic, no claim; not formalised |
| Alg. 7.2.2, pp. 375–376 | VI 1: grid, initial value, monotone binary search, stopping | composition of `grids_*`, `gridsearch_search_restriction`, `algorithm_7_2_1_correct`, `stopping_rule_value` |
| p. 376 | VI converges linearly at rate `β`: `‖v^{s+1} − v*‖ ≤ β‖v^s − v*‖` | `grids_vfi_linear_rate` |
| p. 376 | PI is akin to Newton's method (Puterman–Brumelle), quadratic convergence under conditions | `pi_newton`; rates reused: `PolicyModel.quadratic_rate`, `PolicyModel.pb_bound` |
| p. 376 | Improvement and termination of policy iteration | `pi_improvement`, `pi_stops_optimal`, `pi_terminates`, `toFiniteMDP`, `pi_vstar_eq` |
| (7.3), pp. 376–377 | `v = u + βQv`, `v = [I − βQ]⁻¹u` | `policyQ`, `pi_policyQ_isMarkov`, `pi_policyQ_mulVec`, `pi_isUnit`, `eq_7_3` |
| p. 377 | "we set `v¹ = [Iₙ − βQ¹]u¹`" | false: `pi_printed_v1_counterexample` (correction 1) |
| p. 377 | `Iₙ − βQ` has at most `2n` nonzero entries, `2n` when the diagonal of `Q` is zero | `pi_row_nonzero`, `pi_nonzeros`, `pi_nonzeros_le`, `pi_nonzeros_eq` |
| p. 377 | Memory: `10⁸` elements, `0.8` GB; `2n × 3` sparse storage, `480` KB | `pi_memory_figures` |
| (7.4), p. 377 | Modified policy iteration `w^{s+1} = u + βQ¹w^s`, `v¹ = w^{k+1}` | `mpiInner`, `eq_7_4` |
| p. 377 | Puterman–Shin: linear convergence at rate `β^{k+1}` near the optimum | settled-policy form `mpi_rate_settled`; `β^{k+1}` refuted for (7.4)'s indexing: `mpi_rate_counterexample` (correction 15); Puterman–Shin asymptotics beyond the text, deferred |
| p. 378 | The exact maximiser lies in `[K_{j−1}, K_{j+1}]` | `gridsearch_bracket`, `gridsearch_bracket_left`, `gridsearch_bracket_right`, `gridsearch_bracket_strict` |
| (7.5), p. 378 | Linear interpolation is continuous (not differentiable at nodes); cubic splines are `C¹` | `linInterp`, `gridsearch_linInterp_left`, `gridsearch_linInterp_right`, `gridsearch_linInterp_continuous`, `gridsearch_linInterp_convex`, `gridsearch_linInterp_nonexpansive`; kinks and cubic splines reused (AKMM `linInterp_kink_not_differentiable`, `HMFunctionApproximation` `spline_cubic_*`) |
| p. 378 | Golden-section search handles boundary and interior optima | reused: `HMNonlinearEquations` `algorithm_15_4_1_golden` |
| pp. 379–382 | Six algorithms, parameters, Tables 7.1–7.2, language comparison, fn 5–9, Heer–Maußner (2011) | not formalised (numerical results, code); slip on `k` recorded (correction 7) |

## §7.3 Stochastic models (pp. 383–397)

| Source | Claim | Lean |
| --- | --- | --- |
| (7.6), p. 383 | Bellman equation with `D_{K,Z} = {0 ≤ K′ ≤ Zf(K) + (1 − δ)K}` | definition; grid feasibility `stoch_growth_feasible_nonempty` |
| p. 384 | Employment chain determined by `p₁₂`, `p₂₁` | `employmentP`, `stoch_employment_isMarkov_iff`, `stoch_employment_unique` |
| (7.7), p. 384 | Discrete Bellman equation with a Markov chain | `stochMDP`, `stoch_B_apply`, `eq_7_7` |
| (7.8), p. 384 | AR(1) for `ln Z`; Markov chain by Algorithms 16.4.1/16.4.2 | definition; chains in `HMDifferenceEquations` (`hmTauchen`, `hmRouwenhorst`) |
| p. 384 | Conditional expectation as a normal integral | definition, not formalised |
| p. 385 | Gauss–Hermite nodes stay in the grid iff `z̄ ≥ √2σ_εx̄/(1 − ρ_z)` | `stoch_gh_grid_condition` |
| p. 385 | `|z̄ − z̲| = 2√2σ_εx̄` | false: `stoch_gh_width_printed` (correction 2) |
| p. 385 | `µ = 2√2 x̄ √(1 − ρ_z)/(1 − ρ_z)`; increasing in `ρ_z`; `µ ≈ 18` at `ρ = 0.82`, `x̄ = 2.02`; six times `3σ_z` | corrected `ghMu`, `stoch_gh_mu`, `stoch_gh_mu_sq`, `stoch_gh_mu_strictMonoOn`, `stoch_gh_mu_value`; printed value `stoch_gh_mu_printed_value` (correction 2) |
| p. 385 | Heer–Maußner (2008): Markov chains are faster | not formalised (numerical) |
| (7.9), p. 385 | Iteration on (7.7) | `eq_7_9` |
| p. 386 | Policy matrix `H`, concavity and monotonicity used as in §7.2 | `gridsearch_*` apply column by column |
| (7.10), p. 386 | Per-shock steady states, `K*₁` and `K*_m` bound the grid | `eq_7_10_unique`, `eq_7_10_monotone` |
| p. 387 | `vᵢⱼ⁰ = u(Z_jf(Kᵢ) − δKᵢ)` | definition |
| p. 387 | `V⁰ = (I − βP′)⁻¹U` | corrected `eq_V0`; `V0_printed_counterexample` (correction 3) |
| p. 387 | `u(f(K*) − δK*)/(1 − β)`; coarse-to-fine initialisation | `grids_stationary_value`; narrative |
| (7.11), p. 387 | Interpolated right-hand side `φ̂` | definition (`linInterp` per column) |
| p. 388 | `vec V = vec U + βQ vec V`; `Q` from `H` and `P`, row `(i − 1)m + j`, columns `(h_{ij} − 1)m + l` | `stochQ`, `stoch_Q_eq_Pσ`, `stoch_Q_isMarkov`, `stoch_vec_eq`, `stoch_vec_index` (minor note in correction 14) |
| (7.12), p. 388 | Modified policy iteration in vec form | `eq_7_12` with `eq_7_4`, `mpi_rate_settled` |
| (7.13), p. 389 | Modified policy iteration with interpolation | `interpStep`, `interpKernel`, `stoch_interpKernel_isMarkov`, `eq_7_13_contraction`, `eq_7_13_converges` |
| Alg. 7.3.1, pp. 389–390 | VI 2 and its stopping rule | `algorithm_7_3_1_stop`, `eq_7_9` |
| p. 390 | Independent shocks: `P = P₁ ⊗ P₂` | `stoch_kronecker_isMarkov` |
| p. 390 | Two endogenous states via the Cartesian product; correlated shocks | narrative |
| p. 391 | Six methods of SGM_VI | code, not formalised |
| p. 391 | Trick–Zin: `v` satisfies `n²m` constraints; the smallest such `v` minimises `∑vᵢⱼ` | `IsLPFeasible`, `lp_feasible_iff`, `lp_vstar_feasible`, `lp_feasible_ge_vstar`, `lp_vstar_unique_min` |
| (7.14), pp. 391–392 | The LP, the vector `u`, the index `r(i, j, l)`, the matrix `A` | `lpA`, `vecCM`, `lp_A_entries`, `eq_7_14_A`, `eq_7_14_feasible_iff`, `lp_row_index`, `eq_7_14_solution` |
| p. 392 | Trick–Zin speed factors (80, 13) | not formalised (numerical) |
| p. 392 | Spline-reduced LP: `2pm` variables, `9000 → 360` | `lp_spline_variables` |
| p. 392 | Continuity conditions `a_{l,j} = a_{l+1,j}`, `b_{l,j}K_{l,l+1} = b_{l+1,j}K_{l,l+1}` | corrected `lp_spline_continuity_iff`; `lp_spline_printed_forces_equal`, `lp_spline_printed_counterexample` (correction 4) |
| p. 393 | Cai et al. (2017) | narrative |
| p. 393 | `K(z) = ((1 − β(1 − δ))/(αβe^z))^{1/(α−1)}` | `steadyK`, `stoch_steadyK_spec`, `stoch_steadyK_unique`, `stoch_steadyK_strictMono` |
| pp. 393–397 | Runtime and accuracy, Tables 7.3–7.4, Euler residuals, Fig 7.1, VI versus LP | not formalised (numerical); exact arithmetic on printed table entries: `table_7_3_mpi_factors`, `table_7_4_cubic_factor` (corrections 8, 9) |

## §7.4 Further applications (pp. 397–404)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 398–399 | Perturbation and extended path cannot handle binding constraints | narrative |
| (7.15), p. 399 | `D_{K,Z} = [(1 − δ)K, Zf(K) + (1 − δ)K]` | `irr_feasible_set` |
| p. 400 | The search start `K_{k+r} ≥ (1 − δ)Kᵢ` always exists | `irr_search_start` |
| (7.16), p. 400 | Capped consumption | `cappedC`, `irr_cappedC_eq_min`, `irr_capped_eq_on_feasible` |
| p. 400 | "this indeed imposes the constraint"; with `V⁰ = 0` the search selects `k*`; `V¹` increasing ⇒ no violations later | true form `irr_capped_correct`; refuted `irr_capped_counterexample`, `irr_capped_zero_value` (correction 10) |
| p. 400 | Without the constraint `C = Z_jKᵢ^α − δK₁` | slip, recorded (correction 10) |
| p. 400–401 | Fig 7.2, `σ_ε = 0.05`, `m = 21`, `n = 500` | not formalised (numerical) |
| p. 402 | Scaled problem, `β̃ = βa^{1−η}` | `bm_discount`, `bm_utility_scaling`, `bm_resource` |
| (7.17), p. 402 | Hours first-order condition | `bmCons`, `bm_hasDerivAt`, `eq_7_17` |
| p. 402 | Unique solution in `(0, 1)` for `k′ < (e^zkᵅ + (1 − δ)k)/a` | `bmPhi`, `bm_phi_strictMonoOn`, `eq_7_17_unique`, `eq_7_17_infeasible` |
| (7.18), p. 402 | AR(1) for `z` | definition |
| pp. 402–404 | Calibration, runtimes, accuracy, Table 7.5 | not formalised (numerical); slip `r_x = 0.45` recorded (correction 11) |

## Problems (pp. 405–409) — `Problems`

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 7.1.1 | KKT/Euler equation of (7.15) | `problem_7_1_kkt`, `problem_7_1_touching`, `problem_7_1_envelope_binding`, `problem_7_1_envelope_slack`, `problem_7_1_W_deriv`, `problem_7_1_euler` |
| Problem 7.1.2 | Procedure for Euler residuals | computational, not formalised |
| Problem 7.1.3 | Modify SGM_VI for interpolation | computational, not formalised |
| Problem 7.2.1 | `U_t = u_t + βE_tU_{t+1}` by iterated expectations | `problem_7_2_recursive` |
| Problem 7.2.2 | Scaled recursion and Bellman equation | corrected `utilNoConst`, `problem_7_2_scaling`; `problem_7_2_printed_counterexample` (correction 12); the VI solution is computational |
| Problem 7.2.3 | Simulation, second moments, "why first differences" | computational / qualitative, not formalised |
| Problem 7.3 (model) | Firm FOCs, Euler's theorem, `0 < s < 1`, market clearing | `problem_7_3_firm_foc`, `problem_7_3_euler_theorem`, `creditCost`, `problem_7_3_cutoff`, `problem_7_3_walras` |
| Problem 7.3.1 hint | `r = 1/β` | corrected `problem_7_3_steady_rate` (correction 13) |
| Problem 7.3 fn 13 | Leibniz's rule | `problem_7_3_leibniz` (variable limits; the `∂f/∂x` term not formalised) |
| Problem 7.3.1–3 | VI over `(k, m)`, the two-step procedure, inflation 1% → 2% | computational, not formalised |
