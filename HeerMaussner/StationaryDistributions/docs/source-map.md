# Source map: Heer and Maußner Chapter 8

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling: Computational Methods and
Applications*, 3rd edition (Springer, 2024), Chapter 8, Computation of Stationary Distributions,
pp. 413–484 (printed pages), including Problems 8.1–8.7. Lean names are relative to
`HM.StationaryDistributions`. Departures from the book are in [corrections](corrections.md). The
chapter has no numbered theorems, propositions or definitions.

Reused from dependencies. `HMDifferenceEquations`: `HM.DifferenceEquations.twoState`,
`HM.DifferenceEquations.employment_stationary` (the chain (8.39)),
`HM.DifferenceEquations.markov_ergodic` (convergence of Algorithm 8.4.3). `HMNonlinearEquations`:
`HM.NonlinearEquations.secantStep`, `HM.NonlinearEquations.eq_15_11`,
`HM.NonlinearEquations.eq_15_11_converges` (the secant update (8.53)). `IncompleteMarkets`:
`Miao.IncompleteMarkets.ay_gini`, `Miao.IncompleteMarkets.ay_lorenz` (the Gini (8.16)); through it
`MarkovProcesses`: `Miao.MarkovProcesses.mc_exists_stationary`, `Miao.MarkovProcesses.mc_IsStationary`.
`Extensions/StationaryDistributions`: `DPExtensions.StationaryDistributions.cdf` (grid CDFs).
Mathlib: `StrictConvexOn.map_sum_lt`, `one_add_mul_self_le_rpow_one_add`,
`rpow_one_add_le_one_add_mul_self`, `Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero`,
`hasSum_coe_mul_geometric_of_norm_lt_one`, `integral_id`. Miao's `ay_beta_R_lt_one` (iid income)
covers the same conclusion as `stationary_beta_R_lt_one` for a different income process and is
not used.

## §8.1 Introduction (pp. 413–415) — `EasyAggregation`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 413, fn 1 | Convex saving: the mean-income household understates aggregate saving | `fn1_jensen` |
| pp. 413–415 | Overview of the chapter | narrative |

## §8.2.1 A numerical example (pp. 415–425) — `EasyAggregation`

| Source | Claim | Lean |
| --- | --- | --- |
| (8.1)–(8.3), p. 415 | Measures, utility, budget | `gpUtil`, `gpUtil_eq`; budget as hypothesis of `eq_8_12` |
| (8.4a), p. 416 | `λ = c^{−η}(1 − l)^{γ(1−η)}` is `u_c` | `eq_8_4a` |
| (8.4b), p. 416 | `γc^{1−η}(1 − l)^{γ(1−η)−1}` is `−u_l` | `eq_8_4b` |
| (8.4c), p. 416 | Euler equation in `(c, 1 − l)` | `eq_8_4c_euler` |
| (8.5), p. 416 | `γc/(1 − l) = (1 − τ)w` | `eq_8_5` |
| (8.6), p. 416 | Consumption growth common to all households | `eq_8_6`, `eq_8_6_common` |
| (8.7), p. 416 | Leisure growth `(1 + g^c)/(1 + g^w)` | `eq_8_7` |
| p. 416 | Labour does not grow at a common rate unless leisure constant or equal | `labour_growth_not_common` |
| (8.8)–(8.9), p. 417 | Factor prices; payments exhaust output | `gp_factor_shares` |
| (8.10)–(8.12), p. 417 | Aggregation of budgets (with productivities, p. 425) | `eq_8_12` |
| (8.13), p. 417 | Transfers `τ(K^αL^{1−α} − δK)` | `eq_8_13` |
| (8.14), p. 417 | Aggregate capital law | `eq_8_14` |
| p. 418, p. 425 | Aggregate (efficient) leisure law | `eq_8_15_leisure` |
| (8.15), p. 418 | `1 − L′ = (βR′)^{1/D}(1 + g^w)^{−η/D}(1 − L)` | `eq_8_15` |
| p. 418 | `β = 1/(1 + (1 − τ)r)` | `gp_steady_beta` |
| p. 418 | `K = L(α/(r + δ))^{1/(1−α)}`; printed value omits `L` | `gp_steady_capital`, `gp_steady_K_value` |
| p. 419 | `C = Y − δK = 0.4134` (correct `0.43136`) | `gp_steady_C_value` |
| p. 419 | `γ = (1 − τ)w(1 − L)/C = 1.618` | `gp_steady_gamma`, `gp_steady_gamma_value` |
| pp. 419–420 | Reverse shooting with Newton–Raphson, 70 periods, Fig. 8.1 | not formalised: computation |
| p. 420, fn 4 | Why not forward shooting | not formalised: question to the reader |
| p. 421 | Calibration targets; bottom-40% share (`0.54%`, not `1.35%`) | `gp_bottom_share_value` |
| (8.16), p. 421 | Discrete Gini; equal weights = Lorenz Gini | `weightedGini`, `cumWealth`, `eq_8_16_equal_weights` |
| p. 421 | The three-type solution: Gini `0.78`, mean, mean/median `3.61` | `gp_three_types` |
| (8.17), p. 422 | Steady-state labour | `eq_8_17` |
| p. 422 | Wealth-rich households work less (income effect) | `eq_8_17_antitone` |
| p. 422 | Labour values `(0.328, 0.321, 0.146)`; Ginis 0.04, 0.07, 0.03 | not formalised: numerical output |
| p. 423 | Backward recursions for `lᵢₜ`, `kᵢₜ` | `gp_backward_leisure`, `gp_backward_capital` |
| pp. 423–424, Figs 8.2–8.3 | Gini dynamics | not formalised: numerical output |
| pp. 424–425 | Heterogeneous productivities: (8.5), (8.11), (8.12), leisure aggregation | `eq_8_7` (with `a`), `eq_8_12`, `eq_8_15_leisure` |

## §8.2.2 Gorman preferences (pp. 425–429) — `Gorman`

| Source | Claim | Lean |
| --- | --- | --- |
| (8.18), p. 426 | Budget; iterated budget in present value | `gormanPrice`, `eq_8_18_pv`, `gormanPrice_succ` |
| p. 426 | `pₜ` "in units of the good at time 0" (`p₀ = 1/(1 + r₀)`) | `gormanPrice_zero` |
| (8.19), p. 427 | Intertemporal budget under the TVC | `eq_8_19` |
| (8.20)–(8.22), p. 427 | Lagrangian; FOCs sufficient | `gorman_foc_sufficient` |
| (8.23)–(8.24), p. 427 | FOC and multiplier | `eq_8_24` |
| (8.25), p. 427 | `cₜ = βᵗ(1 − β)W/pₜ`, budget and optimality | `gormanLogPlan`, `eq_8_25_budget`, `log_tangent`, `eq_8_25_optimal` |
| (8.26), p. 428 | Aggregate consumption depends on aggregate wealth | `eq_8_26`, `gormanLogPlan_linear`, `gorman_mean_wealth` |
| p. 428 | CRRA "also fulfills" Gorman | `crra_bernoulli`, `crra_tangent`, `gormanCrraPlan`, `gorman_crra_foc`, `gorman_crra_budget`, `gorman_crra_optimal`, `gormanCrraPlan_linear` |
| pp. 428–429 | Caselli–Ventura, Maliar–Maliar extensions | not formalised: cited literature (the productivity case of §8.2.1 is `eq_8_12`) |

## §8.3 A heterogeneous-agent model (pp. 429–436) — `HeterogeneousModel`, `PrecautionaryRate`

| Source | Claim | Lean |
| --- | --- | --- |
| (8.27)–(8.29), pp. 430–431 | Preferences, employment chain | hypotheses of `example_8_4_1_beta_R_lt_one` |
| (8.30), p. 432 | Budget | hypothesis `hbud` of `eq_8_37_walras` |
| (8.31), p. 432 | Euler equation (inequality at the constraint) | hypothesis `heul` of `stationary_beta_R_lt_one` |
| (8.32)–(8.33), p. 433 | Production, factor prices | `gp_factor_shares` |
| (8.34), p. 433 | `B = T` | hypothesis `hgov` of `eq_8_37_walras`; `alg_8_4_1_step7` |
| (8.35), p. 434 | Bellman equation | not formalised separately (value-function iteration is in `HMValueFunctionIteration`) |
| (8.36), p. 435 | Aggregates | sums in `eq_8_37_walras` |
| (8.37), p. 435 | Goods-market clearing | `eq_8_37_walras` |
| (8.38), p. 435 | Stationary distribution | `IsStationaryFin`, `stationaryFin_closed`; CDF form `eq_8_42` |
| (8.39), p. 436 | Employment chain; duration 2, unemployment 8% | `eq_8_39_employment`, `fn22_duration` |
| p. 436 | `b = 1.199` = one fourth of the RA wage | `calibration_b_value` |
| p. 436, fn 23 | Replacement rate `≈ 25.6%` | `replacement_rate_value` (at the equilibrium values of p. 445) |

## §8.4 The stationary equilibrium (pp. 436–449) — `HeterogeneousModel`, `CDFIteration`

| Source | Claim | Lean |
| --- | --- | --- |
| Example 8.4.1, pp. 437–438 | The equilibrium conditions | as in §8.3 |
| Algorithm 8.4.1, p. 438 | Outer fixed point | Steps 1, 7, 8: `eq_8_41_stationary`, `alg_8_4_1_step7`, `damped_fixed_iff` |
| (8.41), p. 439 | `Lₜ` law and `L = p_ue/(1 + p_ue − p_ee) = 0.91996` | `eq_8_41_stationary`, `eq_8_41_converges`, `eq_8_39_employment` |
| p. 439 | Initial `K = (α/(1/β − 1 + δ))^{1/(1−α)}L = 247.62` | `alg_8_4_1_initial_K`, `alg_8_4_1_initial_K_value` |
| p. 439 | Representative household "`1 − L` employed" | text correction (corrections 15) |
| p. 439 | Initial `τ = 2%` | not formalised: heuristic guess |
| p. 440 | Initial value `u(c)/(1 − β)` | `alg_8_4_1_initial_value` |
| pp. 439–441 | Golden-section search, grids, Fig. 8.4 | not formalised: computation |
| Algorithm 8.4.2, pp. 442–443 | CDF iteration | `invIdx`, `invIdx_spec`, `lt_invIdx`, `invIdx_le`, `invIdx_filter` |
| (8.42), p. 443 | `F′ = Σπ F(a′^{−1})` with generalised inverse | `eq_8_42_inverse`, `eq_8_42`, `cdfAt`, `cdfAt_grid` |
| p. 444 | Boundary conventions; normalisation | `invIdx_eq_zero`, `invIdx_eq_top`, `eq_8_42_mass`, `cdf_normalize` |
| (8.43), p. 444 | Uniform-cell integral | `eq_8_43`, `eq_8_43_mass` |
| (8.44), p. 445 | Capital formula | `eq_8_44` |
| p. 445 | Equilibrium values `K = 243.7`, `w = 4.770`, `r = 0.513%`, `τ = 1.724%` | not formalised: numerical output |
| p. 445 | `β ≈ 1/(1 + r(1 − τ))` "round-off"; "always larger" | `example_8_4_1_printed_rate`, `example_8_4_1_beta_R_lt_one`, `stationary_beta_R_le_one`, `stationary_beta_R_lt_one`, `stationary_beta_R_instance`, `affine_orbit_bounded` |
| pp. 445–448 | Convergence failures, Figs 8.5–8.7 | not formalised: the book makes no convergence claim |
| p. 448 | Density from the CDF | `eq_8_43_mass` |
| p. 449 | "Skewed to the left" | not formalised: figure (note in corrections) |

## §8.4.2–8.4.3 Density and Monte Carlo (pp. 449–453) — `Lottery`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 449 | Two-point lottery between grid points | `lotteryWeight`, `exists_cell`, `lottery_nonneg`, `lottery_sum_one`, `lottery_mean`, `lottery_cell_indep` |
| Algorithm 8.4.3, Step 3, p. 450 | The update as `f_iQ` | `lotteryKernel`, `alg_8_4_3_step3`, `lotteryKernel_row`, `lotteryKernel_rowsum`, `lotteryKernel_stochastic` |
| Algorithm 8.4.3, Step 4, p. 450 | Iterate until `f` converges | `alg_8_4_3_mass`, `alg_8_4_3_mean`, `alg_8_4_3_exists_stationary`, `alg_8_4_3_converges` |
| p. 450, Fig. 8.8 | Equal means `243.7` | not formalised: numerical output (both methods target `∫a′dF`: `alg_8_4_3_mean`) |
| Table 8.1, p. 452 | Means, run times, iterations | not formalised: numerical output |
| Algorithm 8.4.4, pp. 452–453 | Monte Carlo simulation with re-assignment of employment | not formalised: simulation, no claim beyond numerical output |

## §8.4.4 Function approximation (pp. 453–456) — `ExponentialFamily`

| Source | Claim | Lean |
| --- | --- | --- |
| (8.45), p. 453 | Exponential family | `expFamily`, `expFamily_pos`, `expFamily_sum`, `expFamily_log_ratio` |
| p. 454 | "The first `n` moments capture the same information as the `n + 1` coefficients" | `gibbs_le`, `gibbs_eq`, `expFamily_moments_inj`, `expFamily_coeff_inj`, `moments_determine_coefficients` |
| (8.46a)–(8.46c), p. 454 | Moment equations | `expFamily_sum` (mass), `moments_determine_coefficients` |
| Algorithm 8.4.5, pp. 454–455 | Moment iteration | not formalised: no property claimed, no convergence claim |
| p. 455 | Initialisation `ρ₁ = ρ₂ = 0`, `ρ₀ = 1/(a_max − a_min)` | `eq_8_46a_divergent`, `uniform_init_mass` |
| pp. 455–456 | `K = 246.6`, recommendations | not formalised: numerical output, narrative |

## §8.5 The risk-free rate (pp. 456–463) — `Huggett`

| Source | Claim | Lean |
| --- | --- | --- |
| (8.47)–(8.48), p. 457 | Preferences | hypotheses of `huggett_rate_lt_time_preference` |
| (8.49), p. 458 | Budget, `r = 1/q − 1` | `eq_8_49_budget` |
| (8.50), p. 458 | Bellman equation | not formalised separately |
| (8.51a)–(8.51b), p. 458 | Market clearing; (8.51a) follows from (8.51b) | `eq_8_51a_of_8_51b` |
| (8.52), p. 458 | Stationary distribution | `IsStationaryFin` |
| p. 459 | Unemployment 13%, `β⁶ = 0.96`, one year's endowment `5.3`, duration 2 | `huggett_calibration`, `fn22_duration` |
| (8.53), p. 462 | Secant update; damping `φ = 0.5` | `eq_8_53`, `eq_8_53_converges`, `damped_fixed_iff` |
| p. 462, Figs 8.9–8.12 | Policies and distribution | not formalised: numerical output |
| Table 8.2, p. 463 | Rate lower for a stricter limit | `huggett_rate_mono_limit` (given monotone excess demand) |
| Table 8.2, p. 463 | Prices `p = (1 + r)^{−1/6}` | `sixth_root_bounds`, `price_pow_six`, `table_8_2_prices` |
| p. 463 | RA rate `(1 − β)/β = 0.682%`, annual `4.16%` | `huggett_calibration` |
| p. 463 | Risk-free rate strictly below the time-preference rate | `huggett_rate_lt_time_preference` |
| p. 463 | Rate approaches the RA rate as the limit loosens | not formalised: numerical finding |

## §8.6 Income distribution (pp. 463–480) — `IncomeDistribution`

| Source | Claim | Lean |
| --- | --- | --- |
| §8.6.1, pp. 464–467, Fig. 8.13 | Empirical inequality facts | not formalised: data |
| (8.54), p. 468 | US mobility; diagonal row maxima in `[0.409, 0.858]` | `mobilityUS`, `eq_8_54_diagonal` |
| (8.55), p. 468 | German mobility; diagonal row maxima | `mobilityDE`, `eq_8_55_diagonal`, `eq_8_54_8_55_sums` |
| (8.56)–(8.57), pp. 469–470 | AR(1) earnings processes | not formalised: literature (AR(1) facts in `HMDifferenceEquations`) |
| (8.58), p. 471 | Productivity chain | `heerTredeP` |
| (8.59), p. 471 | Productivities average one | `eq_8_59_mean` |
| p. 472 | Unemployment `10.95%`; `π(ε₂|0)` | `eq_8_60_unemployment`, `eq_8_60_reentry` |
| (8.60), p. 472 | Transition matrix | `heerTredeP`, `eq_8_60_row_sums` |
| p. 472 | 5-year matrix `P⁵`, diagonals `0.27–0.37`; `0.409–0.885` | `eq_8_54_diagonal` (range); `P⁵` values not formalised: numerical |
| (8.61)–(8.62), p. 473 | Budget, taxable income | hypothesis `hbud` of `eq_8_71_walras` |
| (8.63)–(8.64), p. 473 | Separable utility and its derivatives | `htUtil`, `eq_8_64_deriv_c`, `eq_8_64_deriv_l` |
| (8.65), p. 474 | Labour condition | `eq_8_65`, `eq_8_65_solution`, `eq_8_65_unique`, `eq_8_65_corner` |
| p. 474 | Constant hours with growth: `η = 1` or `g = 0` | `balanced_growth_eta_one` |
| (8.66)–(8.68), pp. 474–475 | Production, factor prices, government | hypotheses of `eq_8_71_walras` |
| (8.69a)–(8.69e), p. 475 | Aggregates | sums in `eq_8_71_walras` |
| (8.70), p. 475 | Bellman equation; `v` increasing in `k` (p. 477) | `value_monotone_in_k` |
| (8.71), p. 476 | Goods market | `eq_8_71_walras` |
| (8.72), p. 476 | Stationary distribution | `IsStationaryFin` |
| p. 476 | Ergodic distribution `(0.1095, …)`; wage Gini `0.254` | `eq_8_60_printed_ergodic`, `productivity_gini_values` |
| p. 476 | Calibration `η, γ₀, γ₁, β, τ, b` | not formalised: calibration |
| p. 477 | `c` increasing, `l` decreasing in `k` | not formalised: needs supermodularity (Extensions/MonotonePolicies) |
| p. 478 | Residuals `R₁`, `R₂` | `residual_R1_zero_iff`; `R₂` (Euler) not formalised separately |
| pp. 478–479 | Accuracy, run time | not formalised: numerical output |
| Table 8.3, p. 479; p. 480 | `K/Y = 4.57` ⇒ `r = 3.88%` | `table_8_3_rate`; other entries not formalised |

## Problems (pp. 481–484) — `Problems`

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 8.1 | Linearise (8.14)–(8.15): steady state is a fixed point | `problem_8_1_steady_state`; the linear dynamics and comparison are computational |
| Problem 8.2 | Initial instead of final distribution | not formalised: computational (calibration solved numerically) |
| Problem 8.3 | Exponential function of order 3 | not formalised: computational (`moments_determine_coefficients` covers every order) |
| Problem 8.4, part 1 | Rate decreases with a more binding constraint | `problem_8_4_rate_mono` (given monotone excess supply) |
| Problem 8.4, part 2 | Huggett with `η = 3` | not formalised: computational |
| Problem 8.5 | Unemployment insurance and moral hazard | not formalised: computational |
| Problem 8.6, part 1 | Labour from (8.65) with `0 ≤ l ≤ 1` | `problem_8_6_labour`, `eq_8_65_corner` |
| Problem 8.6, part 2 | Off-grid `k′`, golden-section search | not formalised: computational |
| Problem 8.7, part 1 | Recursive stationary equilibrium | `SidrauskiSteadyState` (homogeneous case); heterogeneous definition not formalised |
| Problem 8.7, part 2 | Superneutrality in the homogeneous case | `problem_8_7_exists`, `problem_8_7_superneutral`, `problem_8_7_printed_timing`, `problem_8_7_resource` |
| Problem 8.7, part 3 | Non-superneutrality with heterogeneity | not formalised: computational |

## Beyond the text, deferred

| Item | Status |
| --- | --- |
| Existence of the stationary equilibrium of Example 8.4.1 and of Huggett's economy | deferred (the book claims none; Miao's `IncompleteMarkets` has the iid-income case) |
| Stationary distributions with continuous densities on `[a_min, ∞)` | deferred (finite support used, departure 1) |
| Monotonicity of aggregate asset demand in `(r, ā)` | deferred (departure 5) |
