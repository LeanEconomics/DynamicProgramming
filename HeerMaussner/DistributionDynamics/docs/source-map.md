# Source map: Heer and Maußner Chapter 9

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling: Computational Methods and
Applications*, 3rd edition (Springer, 2024), Chapter 9, Dynamics of the Distribution Function,
pp. 485–542 (printed pages), including Problems 9.1–9.5. Lean names are relative to
`HM.DistributionDynamics`. Departures from the book are in [corrections](corrections.md). The
chapter has no numbered theorems, propositions or definitions, and no appendix.

Reused from dependencies. `IncompleteMarkets` (Miao, §17.3.2): `Miao.IncompleteMarkets.bw_ksLaw`,
`eq_17_12`, `bw_ksUpdate`, `bw_ksSample`, `bw_ksConsistent`, `bw_mean`, `bw_rsq`, `bw_ols_exact`,
`bw_rsq_exact`, `bw_ks_fixed_point_of_exact` (the Krusell–Smith outer loop as a fixed point of the
OLS update for a fixed simulated shock path). `HMStationaryDistributions` (Ch 8):
`lotteryWeight`, `lottery_nonneg`, `lottery_sum_one`, `lotteryKernel`, `alg_8_4_3_mass`,
`alg_8_4_3_mean` (the lottery kernel), `alg_8_4_1_initial_value`, `fn22_duration`.
`HMDifferenceEquations` (Ch 16): `twoState`, `twoState_stationary`, `sigmaY`, `hmTauchen`,
`algorithm_16_4_1_markov`, `hmRouwenhorst`, `rwGridHM`, `algorithm_16_4_2_cond_var`. Mathlib:
`ContractingWith` (Banach fixed point), `tendsto_pow_atTop_nhds_zero_iff`, `mul_neg_geom_sum`,
`ConcaveOn.le_map_sum`, `AntitoneOn.concaveOn_of_deriv`, `strictMonoOn_of_deriv_pos`,
`Real.rpow_inv_natCast_pow`. `HMValueFunctionIteration` and `HMNonlinearEquations` are declared
dependencies but not used: the Bellman contraction with interpolation weights and the damped
update are proved here in the form the chapter needs.

## §9.1 Introduction (p. 485) — narrative

| Source | Claim | Lean |
| --- | --- | --- |
| p. 485 | Overview of the chapter | narrative |

## §9.2 Motivation (pp. 486–489) — `Motivation`, `TransitionModel`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.1)–(9.2), p. 486 | Budget constraint and employment chain | budget as hypothesis of `p524_budget_mean`; chain as `pr` throughout |
| (9.3), p. 486 | `K = Σ_ε ∫ a f(ε, a) da` | `dd_aggK` (grid distributions) |
| (9.4), p. 486 | Balanced budget `τY = b(1 − N)` | `p492_tax_closed_form` |
| (9.5), p. 487 | Law of motion `F′ = G(F)` as push-forward | `dd_push`, `eq_9_5_nonneg`, `eq_9_5_mass`, `eq_9_5_mean` |
| (9.5), p. 487 | Inverse-policy form with an invertible policy | `eq_9_5` (departure 1) |
| (9.6)–(9.7), p. 487 | Prices `w(K, L)`, `r(K, L)` | `tm_w`, `tm_r`, `ex_9_3_1_factor_income` |
| (9.8), p. 487 | Euler equation | not formalised separately: the Bellman form (9.11) is formalised (`pb_T`) |
| p. 488, fn 4 | Same mean, different next-period means; affine policies aggregate | `fn4_same_mean_different_next`, `fn4_affine_policy` |
| (9.9), p. 488 | Bellman equation on `(ε, a, F)` | not formalised: infinite-dimensional state; the bounded-rationality version (9.11) is `pb_T` |
| fn 1, p. 487 | `L = N` constant drops from the policy | narrative |

## §9.3 Example 9.3.1 (pp. 489–490) — `TransitionModel`

| Source | Claim | Lean |
| --- | --- | --- |
| Ex 9.3.1, p. 489 | Prices `r = α(L/K)^{1−α} − δ`, `w = (1 − α)(K/L)^α` | `tm_r`, `tm_w`, `ex_9_3_1_factor_income` |
| Ex 9.3.1, p. 490 | Tax `T = τ(wL + rK)` versus `τY` of p. 492 | `ex_9_3_1_tax_base`, `ex_9_3_1_tax_rates_differ` (correction 2) |
| Ex 9.3.1, p. 490 | Replacement rate `ζ = b/((1 − τ)w)`, `T = B` | `p492_tax_closed_form` |
| Ex 9.3.1, p. 489 | Distribution dynamics with `a′⁻¹` | `eq_9_5`, `dd_push` |

## §9.3.1 Partial information (pp. 490–500) — `TransitionModel`, `LogLinearLaw`, `PerceivedBellman`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.10), p. 491 | Perceived law `m′ = H_I(m)` | `Miao.IncompleteMarkets.bw_ksLaw` (`I = 1`) |
| (9.11), p. 491 | Bellman equation with the perceived law | `pb_T`, `pb_T_dist_le`, `pb_T_contracting`, `pb_vfi_converges` |
| p. 492 | `τ` and `b` from `T = B` and `ζ`; `0 ≤ τ < 1` | `p492_tax_closed_form`, `p492_tax_unit_interval` |
| p. 492 | `b = ζ(1 − τ)(1 − α)(K/L)^{−α}` | `p492_b_printed` (correction 3) |
| (9.12), p. 492 | `ln K′ = γ₀ + γ₁ ln K`; fixed point | `eq_9_12_fixed_point`, `eq_9_12_iterate`, `eq_9_12_converges_iff` |
| Alg 9.3.1, Steps 1–3, p. 492 | Initial distribution, order, functional form | definitions (inputs) |
| Alg 9.3.1, Step 4, pp. 494–495 | VFI on `(ε, aᵢ, K_j)` with linear interpolation in `K` | `pb_interpKernel`, `pb_interpKernel_nonneg`, `pb_interpKernel_sum`, `alg_9_3_1_step4_contraction` |
| Alg 9.3.1, Step 5, p. 497 | Simulate the distribution (Step 3 of Alg 8.4.2) | `dd_push`, `eq_9_5_mean`; lottery version `alg_9_3_2_step5` |
| Alg 9.3.1, Steps 6–7, p. 498 | OLS update, iterate to convergence; `R² = 1` | `alg_9_3_1_consistent_of_exact`, `alg_9_3_1_fixed_point_instance` |
| Alg 9.3.1, Step 8, p. 493 | Test the fit | `ks_fixed_point_not_exact` (a fixed point need not be exact) |
| p. 493 | Calibration `α, β, η, δ`, matrix, `ζ = 25.88%` "computed in Example 9.3.1" | numbers not formalised; reference error, correction 4 |
| p. 494 | Initial value `Σβᵗu(y) = u(y)/(1 − β)` | `p494_initial_value` |
| p. 494, fn 11 | Initial `(γ₀, γ₁)`; `γ₀ = (1 − γ₁) ln K̄`; "stability condition `γ₁ < 1`" | `fn11_intercept`, `eq_9_12_converges_iff`, `fn11_stability_printed` (correction 5) |
| p. 494 | `0.031 · ln(243.7) = 0.170` | not formalised: transcendental arithmetic, consistent |
| pp. 495–498, Figs 9.1–9.4 | Value functions, savings, density dynamics, runtime | not formalised: numerical output |
| p. 497 | `K̄ = 246.9` after 1,000 iterations | not formalised: numerical output |
| pp. 497–498 | Faster convergence of the mean than in Ch 8 | not formalised: numerical observation |
| (9.13), p. 499 | `ln K′ = 0.0425835 + 0.9922636 ln K`; `K̄ = 245.8`; `γ₀ = 0.04262` gives `246.9` | not formalised: numerical output (consistent with `eq_9_12_fixed_point`) |
| p. 499 | Small errors in `γᵢ` give large errors in `K̄` when `γ₁ ≈ 1` | `p499_sensitivity` |
| (9.14), p. 499 | Utility with leisure; intratemporal condition | `eq_9_14_foc`, `eq_9_14_labour_supply` |
| (9.15), p. 499 | `L = ∫ l(a) f(e, a) da` depends on the distribution | `eq_9_14_labour_wealth` |
| (9.16)–(9.17), p. 500 | Forecasting laws for `L` | log-linear laws as `bw_ksLaw`; `eq_9_12_fixed_point` applies to `ln L′ = ψ₀ + ψ₁ ln L` |

## §9.3.2 Guessing a finite time path (pp. 500–505) — `PriceShooting`

| Source | Claim | Lean |
| --- | --- | --- |
| Alg 9.3.2, Steps 1–3, p. 501 | `T`, terminal stationary distribution, price guess | inputs of `ps_value`, `ps_damp` |
| Alg 9.3.2, Step 4, (9.19), p. 502 | Backward induction from `v_T` | `ps_back`, `ps_value`, `ps_value_terminal`, `eq_9_19`, `alg_9_3_2_step4_unique`, `alg_9_3_2_stationary` |
| (9.18), p. 502 | Euler-equation (projection) alternative | not formalised: projection methods are Ch 13–14 |
| Alg 9.3.2, Step 5, p. 502 | Forward simulation of the distribution | `alg_9_3_2_step5` |
| Alg 9.3.2, Step 6, p. 503 | Damped update `Kⁱ = (1 − φ)Kⁱ⁻¹ + φK̃ⁱ` | `ps_damp`, `p503_damped_fixed_iff`, `ps_damp_dist_le`, `ps_damp_converges`, `ps_damping_example` |
| p. 503 | Newton alternative for `{K_t}` | not formalised here (Newton in `HMNonlinearEquations`) |
| Alg 9.3.2, Step 7, p. 502 | Compare `F_T` with `F̃` | not formalised: numerical test |
| pp. 503–505, Figs 9.5–9.6 | 26 iterations, runtimes, 0.1% deviation | not formalised: numerical output |

## §9.4.1 The economy (pp. 505–508) — `AggregateRisk`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.20)–(9.21), p. 506 | `Y = ZK^αL^{1−α}`; prices | `eq_9_21_factor_income` |
| Ex 9.4.1, p. 507 | Four-state chain `Γ`, distribution dynamics | `ks_chain`, `dd_push` (with `E = Z × {e, u}`) |
| (9.22a)–(9.23e), p. 507 | Prices and aggregation; `T = τ(wL + rK)` | `eq_9_21_factor_income`, `dd_aggK`, `dd_mass`; tax base as in correction 2 |

## §9.4.2 Computation (pp. 508–513) — `AggregateRisk`, `LogLinearLaw`, `PerceivedBellman`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.24), p. 508 | Restriction implies unemployment `u_{Z′}` | `ar_nextU`, `ar_nextE`, `eq_9_24_mass`, `eq_9_24_path` |
| fn 21, p. 508 | `p_{ZZ′}` from the block of `Γ` | `fn21_row`, `fn21_block_sum`, `fn21_printed` (correction 6) |
| fn 22, p. 509 | `L` depends on `Z` only | `eq_9_24_path` |
| p. 509 | Bellman equation on `(ε, a, Z, m)` | `pb_T`, `alg_9_3_1_step4_contraction` (with `ε` replaced by `(Z, ε)`) |
| p. 509 | Policy converges faster than value function | not formalised: numerical observation |
| (9.25)–(9.26), p. 509 | `m′ = H_I(m, Z)`; two-regime log-linear law | `Miao.IncompleteMarkets.bw_ksLaw` with `Z = Bool` |
| p. 510 | Initial `K` from `1/β − δ = α(L/K)^{1−α}` | `p510_initial_K_printed`, `p510_initial_K_values` (correction 7) |
| p. 510 | 5,000 agents, 3,000 periods, split samples | `bw_ksSample` (regime subsamples); simulation not formalised |
| p. 511 | Imposing the law of large numbers by switching agents | not formalised: simulation device (the LLN masses are `ar_nextU`, `ar_nextE`) |
| Alg 9.4.1, Steps 1–8, pp. 511–512 | Krusell–Smith algorithm | Step 1 `eq_9_24_path`; Step 4 `alg_9_3_1_step4_contraction`; Steps 6–7 `alg_9_4_1_consistent_of_exact`, `ks_fixed_point_not_exact` |
| p. 512 | `R²` and `σ̂_u` are weak accuracy measures | `ks_fixed_point_not_exact` (fixed point with imperfect fit); Den Haan's 14% not formalised |
| p. 512 | One-step forecast `K̂_{t′+1} = H(K_{t′}, Z_{t′})` | `eq_9_27_one_step` |
| (9.27a), p. 513 | `K̃_{t′} = K_{t′}` | `dh_tilde`, `eq_9_27a` |
| (9.27b), p. 513 | `n`-period forecast recursion | `eq_9_27b`; printed `dh_printed`, `eq_9_27b_printed_index`, `eq_9_27b_printed_lhs` (correction 8) |
| p. 513 | Accuracy measure `|ln K̃_t − ln K_t|` | `dh_error_bound` |

## §9.4.3 Calibration and numerical results (pp. 513–517) — `AggregateRisk`, `LogLinearLaw`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.28), p. 513 | `Γ_Z`; booms and recessions last 5 years | `eq_9_28_duration`, `ks_pZ` |
| p. 513 | `Γ(ε′|g, g)`: second row sums to `1.0073`; `u_g = 3.86%` | `ks_good_row_printed`, `ks_ug`, `ks_ug_printed` (correction 9) |
| p. 513 | `Γ(ε′|b, b)`; `u_b = 10.73%` | `ks_ub` |
| p. 514 | `p_{(g,e),(b,e)}/p_{gb} = (1 − u_b)/(1 − u_g)` | `ks_calib_gb`, `ks_calib_feasible` |
| p. 514 | Bad-to-good: employed stay employed, (9.24) | `ks_calib_bg`, `ks_calib_feasible` |
| pp. 513–514 | The calibrated four-state chain | `ks_u`, `ks_chain`, `ks_chain_stochastic`, `ks_chain_restriction` |
| p. 514 | Grids, `ζ = 25%`, `α, β, δ, η`; iteration counts, runtime | not formalised: calibration and numerical output |
| p. 514, Fig 9.7 | `K̄ = 4.30`, `K_{3000} = 4.08`, wealth distribution | not formalised: numerical output |
| (9.30), p. 515 | Estimated law, `R² = 1.0000` | not formalised: numerical output |
| p. 515, Fig 9.8 | Errors accumulate from 1.06% to 7.36% (max 4.34% to 19.21%) and level off beyond `n = 25` | `dh_error_bound`, `dh_error_le`, `dh_bound_saturates`; the numbers are not formalised |
| p. 516, Fig 9.9 | `σ_K`, `σ_Y`, `σ_C` | not formalised: numerical output |

## §9.5.1 Costs of business cycles (pp. 517–526) — `Applications`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.31)–(9.33), p. 518 | Preferences, home production, storage budget | budget as hypothesis of `p522_storage_consumption` |
| p. 519 | Intermediation: `r_b > r_l`, private costs | `p524_resource_identity` |
| (9.34), p. 519 | Employment chain without cycles | `HM.DifferenceEquations.twoState` |
| p. 519 | Durations 10 and 14 weeks; phases 24 months | `eq_9_36_durations` |
| (9.35), p. 520 | Transition matrix without cycles | `eq_9_35_printed`, `eq_9_35_corrected` (correction 10) |
| (9.36), p. 520 | Transition matrix with cycles; `4.28%`, `11.78%` | `imr_P`, `imr_pi`, `eq_9_36_stochastic`, `eq_9_36_stationary`; row 3 Z-marginal `0.9376` noted (correction 11) |
| (9.37), p. 520 | Bellman equation `v(a, s)` | `pb_T`, `pb_vfi_converges` (finite grid) |
| p. 521 | Savings negative beyond 3.76, ergodic set `[0, 3.76]` | not formalised: numerical output |
| (9.38), p. 522 | Density update with `a′⁻¹` and the lottery | `eq_9_5`, `HM.StationaryDistributions.lotteryKernel`, `p522_stationary_mean` |
| p. 522 | `ā = 2.35`; `ȳ = 0.92 · 1 + 0.08 · 0.25 = 0.94` | `p522_mean_income`; `ā` not formalised |
| p. 522 | Average consumption equals average income (storage) | `p522_storage_consumption`, `p524_budget_mean` |
| pp. 523–524 | Borrowed `0.510`, saved `0.287`; `c̄ = 0.935 < 0.940 = ȳ`, difference `r_b ×` borrowed | `p524_resource_identity`, `p524_numbers` |
| fn 33, p. 522 | İmrohoroğlu's spikes are artefacts | narrative |
| pp. 524–525 | Welfare gains 0.3%, 1.5%, 0.05% of consumption | `ce_homogeneous`, `ce_formula`; numbers not formalised |
| pp. 525–526, fns 34–36 | Literature | narrative |

## §9.5.2 Income distribution and the business cycle (pp. 526–540) — `Applications`

| Source | Claim | Lean |
| --- | --- | --- |
| (9.39)–(9.40), pp. 527–528 | Preferences | narrative (as (9.31)–(9.32)) |
| p. 528 | Type mobility independent of `Z`; product transition probabilities | modelling assumption |
| p. 529 | `N_i(Z)` history-independent; `L(Z) = Σζᵢh(Z)Nᵢ(Z)` | `castaneda_employment_constant`; notation, correction 15 |
| (9.41)–(9.43), p. 529 | Production and prices | `eq_9_21_factor_income` |
| (9.44)–(9.45), p. 530 | Recursive problem and budget | not formalised: as (9.9); bounded-rationality version `pb_T` |
| p. 530 | `π(Z′|Z)` with persistence `0.9722`: 4.5 years | `p532_duration` |
| (9.46), p. 531 | Five-year earnings mobility matrix | `eq_9_46_row_sums` (correction 13) |
| (9.47), p. 531, (12.31) | Matrix root `P^{1/40}` | `mr_conj_pow`, `eq_9_47_root_pow`, `eq_9_47_root_rowsum` (diagonalisable case) |
| fn 44, p. 531 | Clip negative entries and renormalise | `fn44_root_negative`, `fn44_clipped_not_root` |
| (9.47) numbers, p. 531 | The six-week matrix | not formalised: numerical output |
| p. 532, Table 9.1 | Efficiency factors, employment rates | not formalised: calibration |
| p. 532 | Rows sum to `π(Z|Z)`; `π((u, g)|(u, g)) = 0.4π(g|g)` (10 weeks) | `p532_duration`, `castaneda_within` |
| p. 533 | `π₁(ε′|ε)`; ergodic `0.8612`, 10 weeks, rows sum to one | `p533_pi1_printed` (correction 12) |
| p. 533 | Good-to-bad conditions | `castaneda_gb` |
| p. 533 | Bad-to-good conditions | `castaneda_bg` |
| p. 533 | Within-regime ergodic employment | `castaneda_within` |
| p. 534 | `1/β = 1 + r − δ` for the initial guess | `p534_euler_printed` (correction 14) |
| pp. 534–537, Steps 1–8 | Krusell–Smith algorithm with types | as §9.4.2; simulation and LLN switching not formalised |
| (9.49), p. 535 | Two-regime law | `Miao.IncompleteMarkets.bw_ksLaw` |
| (9.50), p. 537 | Estimated law; `K = 228` | not formalised: numerical output |
| pp. 537–540, Table 9.2, Figs 9.16–9.17 | Ginis, Lorenz curves, correlations | not formalised: numerical output (Gini/Lorenz definitions in `Miao.IncompleteMarkets.ay_gini`, `ay_lorenz`) |

## Problems (pp. 541–542) — `Problems`

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 9.1, part 1 | Two moments do not improve accuracy | not formalised: computational |
| Problem 9.1, part 2 | Transition to a 40% replacement rate; Ginis | not formalised: computational (`p492_tax_closed_form` gives the budget-balancing tax) |
| Problem 9.1, part 3 | Leisure with `θ = 0.5`, `ln L′ = ψ₀ + ψ₁ ln L` | `problem_9_1_3_labour`; law as `eq_9_12_fixed_point`; computation not formalised |
| Problem 9.1, part 4 | Algorithm 9.3.2 with weighted residuals | not formalised: computational |
| Problem 9.2, part 1 | Two moments with aggregate risk | not formalised: computational |
| Problem 9.2, part 2 | Tauchen and Rouwenhorst, 5 and 9 states | `problem_9_2_2_variance`, `problem_9_2_2_tauchen`, `problem_9_2_2_rouwenhorst`; model solution not formalised (departure 16) |
| Problem 9.2, part 3 | Adjusting the program | not formalised: programming question |
| Problem 9.3 | Stochastic `β`; invariant distribution | `p93_Pi`, `problem_9_3_stationary`, `problem_9_3_printed_not_stationary`, `problem_9_3_family`, `problem_9_3_corrected` (correction 17); Gini computation not formalised |
| Problem 9.4, part 1 | Welfare gain in İmrohoroğlu's model | not formalised: computational (`ce_formula` gives the measure); citation, correction 18 |
| Problem 9.4, part 2 | Perfect insurance | `problem_9_4_crra`, `problem_9_4_ce_nonneg`, `problem_9_4_perfect_insurance`; size of the reduction computational |
| Problem 9.5 | Modified matrices; `L′ = L′(L, Z, Z′)` | `problem_9_5_printed`, `problem_9_5_recursion`, `problem_9_5_not_function_of_Z` (correction 19); Ginis and correlations computational |

## Beyond the text, deferred

| Item | Status |
| --- | --- |
| Recursive equilibrium on the measure-valued state `(ε, a, F)` of (9.9) and its existence | deferred (finite-grid distributions used; the Krusell–Smith existence theory is in LeanEconomics `KrusellSmith/*`, not imported) |
| Convergence of the Krusell–Smith coefficient iteration (Steps 6–7) | deferred (the book claims none; fixed points characterised only) |
| Convergence of Algorithm 9.3.2 without a contraction hypothesis on the guess-to-simulation map | deferred (the book claims none) |
| Matrix roots of non-diagonalisable stochastic matrices (Jordan normal form) | beyond the text, deferred |
| Existence of a nonnegative root of (9.46) | deferred (numerical) |
