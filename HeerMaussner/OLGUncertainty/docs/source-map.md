# Source map: Heer and Maußner Chapter 11

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling: Computational Methods and
Applications*, 3rd edition (Springer, 2024), Chapter 11, OLG Models with Uncertainty, pp. 627–724
(printed pages), including Appendices A.11–A.13 and Problems 11.1–11.5. Lean names are relative to
`HM.OLGUncertainty`. Departures from the book are in [corrections](corrections.md). The chapter
has no numbered theorems, propositions or definitions.

Reused from dependencies. `HMOLGPerfectForesight` (Chapter 10): `cdUtil`, `cdUtil_eq`,
`cdUtil_hasDerivAt_c`, `cdUtil_hasDerivAt_l` (the utility (11.3)), `eq_10_53a_ratio`,
`eq_10_23_no_arbitrage`, `ageShare`, `ageShare_sum`, `ageShare_recursion`, `eq_10_18`,
`appendix_10_bequests`, `appendix_10_aggregate_identity`, `tuUtil_hasDerivAt_c`,
`tuUtil_hasDerivAt_l`. `HMDifferenceEquations` (Chapter 16): `hmTauchen`, `stdNormalCdf`,
`sigmaY`, `algorithm_16_4_1_grid`, `twoState`, `twoState_stationary`,
`vecMul_pow_of_stationary`. `IncompleteMarkets` (Miao): `theorem_4_10` (Benveniste–Scheinkman),
`bw_olsIntercept`, `bw_olsSlope`, `bw_mean`, `bw_ols_exact`. Mathlib: `gaussianReal_map_neg`,
`gaussianReal_add_gaussianReal_of_indepFun`, `iIndepFun.indepFun_finsetSum_of_notMem`,
`ConcaveOn.slope_le_of_hasDerivAt`, `hasSum_coe_mul_geometric_of_norm_lt_one`,
`rpow_one_add_le_one_add_mul_self`.

## §11.1 Introduction (pp. 627–628)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 627–628, fn 1 | Overview; VFI versus nonlinear solvers | narrative |

## §11.2 intro and §11.2.1 The model (pp. 628–642) — `Preferences`, `Earnings`, `Household`, `Distribution`, `Shocks`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 628–630, fns 2–4 | Wealth concentration, model features, literature | narrative |
| (11.1), p. 630 | Newborn cohort grows at `n_t` | cohort law, Chapter 10 (`eq_10_54_cohort`); stationary shares below |
| (11.2), p. 630 | Lifetime utility with survival | `eq_11_2_detrended`, `survProb` |
| (11.3), p. 631 | `u = (c^γ(1 − l)^{1−γ})^{1−η}/(1 − η)` | Chapter 10's `cdUtil`; homogeneity `cdUtil_homogeneous`; index form `cdUtil_index_strictMono` |
| fn 6, p. 631 | IES `1/(1 − γ(1 − η))` | `fn6_log_marginal_utility`, `fn6_ies` |
| fn 7, p. 631 | Age-independent transition matrix | modelling assumption |
| (11.4), p. 632 | Accumulated average earnings | `accEarn`, `eq_11_4`, `eq_11_4_mean` |
| fn 8, p. 632 | `x̃` constant in retirement | `fn8_retirement_constant` |
| (11.5)–(11.6), p. 632 | Income and budget | hypotheses of `eq_11_14` |
| (11.7)–(11.8), p. 633 | Cobb–Douglas, factor prices | Chapter 10's `eq_10_9a`, `eq_10_9b`; `ksPrices` |
| (11.9)–(11.11), p. 633 | Government and social-security budgets | definitions (used in `appendix_10_bequests`) |
| p. 634 | Portfolio indeterminate; `a = k + b` | `eq_11_19`, `eq_11_14` (Chapter 10's `eq_10_23_portfolio_indeterminate`) |
| (11.12), p. 634 | Bellman equation in levels | `appendix_11_detrended_objective`, `appendix_11_recursive` |
| (11.13)–(11.14), p. 635 | Stationary Bellman equation and budget, `β̃ = (1 + g_A)^{γ(1−η)}β` | `eq_11_14`; `appendix_11_detrended_objective` |
| fns 9–11, p. 635 | `ṽ = v/A^{γ(1−η)}`; lump-sum pensions | `appendix_11_detrended_objective` |
| pp. 635–636, fns 12–13 | Distribution `F`, density `f` on a grid | `cohortNext` |
| Items 1–2, (11.15), p. 636 | Shares, growth | `eq_11_27`, `eq_11_28` |
| Item 3, p. 636 | Optimal policies | `appendix_12_foc_c`, `appendix_12_foc_l` |
| Item 4, (11.16), p. 637 | Factor prices | Chapter 10's `eq_10_34a`, `eq_10_34b` |
| Items 5–6, (11.17)–(11.18), p. 637 | Aggregation of labour and wealth | definitions (sums over the grid) |
| Item 7, (11.19), p. 637 | No arbitrage | `eq_11_19` |
| Item 8, (11.20), p. 637 | `Ω̃ = B̃ + K̃` | `eq_11_37` |
| Item 9, (11.21), p. 637, fn 15 | Accidental bequests | `eq_11_21`, `eq_11_21_printed_misses_age_one`, `p653_age_one_bequest_pos` (correction 9) |
| Item 10, (11.22)–(11.23), p. 637 | Goods market, consumption | `eq_11_22_steady_state`; Walras' law `appendix_10_aggregate_identity` |
| Item 11, p. 638, fns 16–17 | Law of motion of `F`, newborns | `cohortNext`, `cohortNext_mass`, `newborn_mass`; the generalised inverse of fn 16 is replaced by the push-forward form (not formalised) |
| p. 639, Table 11.1 | Calibration | not formalised (calibration) |
| (11.24), p. 640 | AR(1) for `ln θ` | `p640_lognormal_preserved` |
| p. 640 | Log-normality preserved | `p640_lognormal_preserved` (departure 22) |
| p. 641 | Grid `±0.7576` | `p641_grid_halfwidth` (correction 4) |
| p. 641 | `ν(θ)` | not formalised (normal probabilities; correction 5) |
| (11.25), p. 641 | Tauchen matrix | `tauchen_centrosymmetric`, `hmTauchen_centrosymmetric`, `stdNormalCdf_neg`, `eq_11_25_printed_not_tauchen` (correction 6) |
| (11.26), p. 642 | Huggett–Ventura pensions; declining marginal rates | `penHV`, `eq_11_26_min`, `eq_11_26_concave`, `eq_11_26_monotone`, `eq_11_26_continuous`, `eq_11_26_slope_low`, `eq_11_26_slope_mid`, `eq_11_26_slope_high` |
| p. 642 | Replacement rate 50.5% | not formalised (model output; correction 16) |

## §11.2.2 Computation of the stationary equilibrium (pp. 642–663) — `Household`, `Distribution`, `Envelope`, `Earnings`

| Source | Claim | Lean |
| --- | --- | --- |
| Algorithm 11.2.1, pp. 642–643 | Outer fixed point with damping | `algorithm_11_2_1_damped_fixed_iff` (no convergence claim in the book) |
| p. 643, Table 11.2 | Grids, runtimes, accuracy | not formalised (numerical output) |
| (11.27)–(11.28), pp. 644–645 | Shares sum to one; recursion | `eq_11_27`, `eq_11_28` |
| (11.29)–(11.30), p. 645 | Derivation of (11.28) | `eq_11_28_derivation` |
| p. 646 | Initial guesses (`K̃ = 1.708`) | not formalised (solver input) |
| (11.31), p. 646 | Stationary factor prices | Chapter 10's `eq_10_34a`, `eq_10_34b` |
| (11.32)–(11.33), p. 647 | Terminal value and consumption | `eq_11_32`, `eq_11_33` |
| p. 647, fns 24–25 | Golden-section search with corner checks | method of Chapter 15 (not formalised here) |
| (11.34), p. 648 | Labour condition | `eq_11_34_ratio`; derived in `appendix_12_static_labour` |
| (11.35), p. 649 | Closed-form labour, `τ^c` cancels | `eq_11_35`, `eq_11_35_converse` |
| p. 649 | Bounds `0 ≤ l ≤ l_max` | `labourIndex`, `labour_index_le`, `eq_11_35_constrained` (departure 21) |
| (11.36), p. 650 | Euler residual | `eq_11_36`, `eq_11_36_residual` |
| pp. 650–651, fn 30 | Santos (2000) accuracy | cited result, not formalised |
| p. 652 | `475,000` grid points | `p652_p664_grid_counts` |
| pp. 652–653 | Newborn measure; worked example | `newborn_mass`, `p653_example` |
| p. 653 | Lottery between grid points | `linLottery`, `linLottery_sum`, `linLottery_mean`, `linLottery_nonneg`, `lottery_instance`, `lottery_mean_exact` |
| (11.37), p. 654 | `K̃ = Ω̃ − B̃` | `eq_11_37` |
| p. 654 | Goods market redundant by Walras | `eq_11_22_steady_state`, Chapter 10's `appendix_10_aggregate_identity` |
| pp. 654–655 | Damped update 0.2/0.8 | `algorithm_11_2_1_damped_fixed_iff` |
| pp. 656–657 | `Ω̃ = 1.824`, `K̃ = 1.486`, shares | `p656_aggregates` (arithmetic only) |
| pp. 656–663, Figs 11.1–11.7 | Profiles, Lorenz curves, Ginis, list of missing channels | not formalised (numerical output, narrative) |

## §11.2.3 Multi-dimensional individual state space (pp. 663–672) — `Earnings`, `Envelope`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 664 | `950,000` grid points | `p652_p664_grid_counts` |
| (11.38), p. 665 | Labour condition with `∂ṽ/∂x̃′` | `eq_11_38`, `appendix_12_foc_l`, `eq_A_12_1d_deriv`; instance `appendix_12_instance_pension` |
| p. 665 | Linear interpolation makes `∂ṽ/∂x̃′` discontinuous | not formalised (method; see Chapter 13) |
| p. 667 | `Δx̃ = 4.60·10⁻⁵`, `n_x = 16,310`, `1.6·10⁹` points | `p667_spacing`, `p652_p664_grid_counts` (correction 7) |
| pp. 667–672, Figs 11.8–11.10, Table 11.3 | Policy functions, runtimes, `K̃ = 1.376`, Gini 0.64 | not formalised (numerical output) |

## §11.3 intro and §11.3.1 Perturbation (pp. 672–675) — `KrusellSmithOLG`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 673 | `2^n` transition paths | `p673_shock_paths` |
| pp. 672–675, fns 51–54 | Literature | narrative |

## §11.3.2 The OLG model with quarterly periods (pp. 675–685) — `Household`, `Gini`, `KrusellSmithOLG`

| Source | Claim | Lean |
| --- | --- | --- |
| Example 11.3.1, (11.39)–(11.51), pp. 675–677 | The model | definitions; budgets in `eq_11_52_worker`, `eq_11_52_retiree`; bequests (11.45) as A.10 |
| p. 678, fn 56 | Calibration, CoRRAM | not formalised |
| (11.52), p. 679 | Stationary budgets | `eq_11_52_worker`, `eq_11_52_retiree` |
| (11.53a), p. 679 | Stationary labour condition | `eq_11_53a` |
| (11.53b), p. 679 | Stationary Euler equation | `eq_11_53b`, `eq_11_53b_printed_counterexample` (correction 1) |
| pp. 679–680 | 464 equations in 464 unknowns | `p680_p685_counts` |
| pp. 680–682, fns 57–60 | Homotopy over lifetime and labour | not formalised (numerical procedure; no claim) |
| p. 682, Fig 11.11 | Steady-state values | not formalised |
| (11.54), p. 683 | Gini coefficient | `giniS`, `giniPrinted`, `giniPairs`, `gini_trapezoid_identity`, `eq_11_54_signed`, `gini_abs_pairs`, `eq_11_54_sorted`, `eq_11_54_nonneg`, `eq_11_54_by_age_counterexample` (correction 3) |
| p. 684, fn 64 | 755 equations, 280 states, 473 controls, 194 static | `p680_p685_counts` (the 194 static equations are not itemised in the text) |
| p. 685, fn 65 | 282 stable roots = predetermined variables | `p680_p685_counts`; Blanchard–Kahn in the dependencies (Miao `RationalExpectations`) |

## §11.3.3 Business cycle dynamics (pp. 685–693) — `Shocks`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 685–689, Figs 11.12–11.13, Table 11.4 | Impulse responses, moments | not formalised (numerical output) |
| p. 690 | `ρ_Z = 0.96`; annual `0.815`, `0.0142`, `0.573`, `0.0266` | `p690_quarterly_rho`, `appendix_13_values` (correction 10) |
| fn 71, p. 690 | `1.00754^{1/4} − 1 = 0.1880%` | `fn71_quarterly_growth` |
| pp. 691–693, Table 11.5 | Annual moments | not formalised (numerical output) |

## §11.3.4 Krusell–Smith for OLG (pp. 693–714) — `KrusellSmithOLG`, `Shocks`, `Household`, `Distribution`

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 693–695 | Literature, mechanism | narrative |
| (11.55), p. 695 | Two-state productivity chain | `eq_11_59_halves` |
| (11.56), p. 696 | Retiree budget | as (11.52) (`eq_11_52_retiree`) |
| (11.57)–(11.58), pp. 696–697 | Technology chain; stationary `(1/2, 1/2)`, `Z̄ = 1`, cycle of 6 years | `eq_11_58_stationary`, `eq_11_58_mean`, `markov_expected_duration`, `eq_11_58_cycle` |
| Item 4, fns 77, 86, pp. 696, 704 | Pensions with `l̄`; `(Z, K̃)` sufficient | `ksPrices`, `ks_olg_state_sufficient` |
| Table 11.6, p. 697 | Calibration | not formalised |
| (11.59), p. 698 | Productivity chain; means one | `eq_11_59_halves`, `p711_lowest_productivity` |
| Algorithm 11.3.1, pp. 698–699 | Krusell–Smith for OLG | `ksOLGUpdate`, `ksOLGEquilibrium`, `ksOLGDamped`, `ksOLG_damped_fixed_iff`, `ksOLG_fixed_point_of_exact` (departure 20) |
| p. 699 | `L̃ = 0.78 · 0.30 = 0.234` | `p699_p705_numbers` |
| (11.60), p. 700 | Euler residual | `uc_homogeneous`, `eq_11_60_iff`, `eq_11_60_detrended_reading_counterexample` (correction 14) |
| (11.61a)–(11.61b), p. 700 | Clipped labour, consumption | `eq_11_61a`, `eq_11_35` |
| p. 700 | Corner test at `k̃′ = 0` | `p700_negative_residual_not_corner`, `p700_corner_test_counterexample`, `p700_corner_test_corrected` (correction 2) |
| p. 701 | Five initial guesses for the solver | not formalised (numerical procedure) |
| pp. 701–702 | Distribution update with lottery | `cohortNext`, `cohortNext_mass`, `lottery_mean_exact` |
| p. 702 | Mean exact "only if linear" | `lottery_mean_exact` (correction 15) |
| (11.62)–(11.65), p. 704 | Laws of motion with regime dummies | `lawDummy`, `lawDummy_good`, `lawDummy_bad`, `toDummy`, `lawDummy_of_regimes`, `toDummy_regimes`, `ksRegimeSample`, `ksRegimeOLS`, `ksRegimeOLS_exact` |
| p. 705, fn 87 | Final `ω_K`, `ω_L`, `ω_Tr` | `ks_exp_le_inv`, `ks_exp_le_inv8`, `p705_omegaK_printed_inconsistent`, `p705_omegaK_swapped_consistent` (correction 13) |
| p. 705 | `[0.8K̃, 1.2K̃] = [1.456, 2.184]` | `p699_p705_numbers` |
| p. 706 | `28,000` grid points | `p706_grid_count` (correction 8) |
| pp. 706–707 | Simulation of the distribution | `cohortNext` |
| p. 708 | Sampling households vs the distribution | `eq_11_59_halves` (the distribution keeps exact halves) |
| p. 708 | OLS, 30% update, `R² > 0.9999` | `ksOLGDamped`, `ksOLG_damped_fixed_iff`; `R²` not formalised (numerical) |
| p. 711 | `e₁θ₁ȳ¹ = 0.247` | `p711_lowest_productivity` |
| pp. 708–714, Figs 11.14–11.16, Tables 11.7–11.8 | Profiles, income shares, correlations | not formalised (numerical output) |

## Appendix A.11 (pp. 715–717) — `Preferences`, `Earnings`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 715 | `ψ^{s,s+i}` recursion | `survProb`, `survProb_zero`, `survProb_succ`, `survProb_succ'` |
| p. 715 | Sequence problem; accumulated net earnings | `appendix_11_net_earnings_differs` (correction 12) |
| p. 716 | Detrended objective, `β̃` | `appendix_11_detrended_objective`, `cdUtil_homogeneous` |
| p. 716 | Recursive form via A.8 | `appendix_11_recursive` |
| (A.11.1), p. 717 | Stationary dynamic program | `A12Data`, `A12Data.rhs`, `eq_11_14`, `eq_A_12_1d` |

## Appendix A.12 (pp. 718–719) — `Envelope`

| Source | Claim | Lean |
| --- | --- | --- |
| (A.12.1a)–(A.12.1d), p. 718 | Stationary problem | `A12Data`, `A12Data.nextA`, `A12Data.nextX`, `A12Data.rhs`, `eq_A_12_1d`, `eq_A_12_1d_deriv` |
| (A.12.2), p. 718 | First-order condition in `c̃` | `appendix_12_foc_c` |
| (A.12.3), p. 718 | First-order condition in `l` | `appendix_12_foc_l`, `a12_linear_apply` |
| p. 718 | Envelope theorem | `a12_rhs_hasDerivAt_a`, `appendix_12_envelope`, `appendix_12_envelope_concave`, `appendix_12_envelope_uc` |
| p. 719 | Euler equation | `eq_11_36` |
| p. 719 | (11.38) | `eq_11_38` |
| p. 719 | Static labour condition with lump-sum pensions | `appendix_12_static_labour` |
| p. 719 | `E` as a finite sum over `θ′` | the finite sums in `eq_11_36` |
| Differentiability (not in the book) | Instances | `appendix_12_envelope_terminal`, `a12_instance_util`, `appendix_12_instance_retiree`, `appendix_12_instance_pension` (departure 18) |

## Appendix A.13 (p. 720) — `Shocks`

| Source | Claim | Lean |
| --- | --- | --- |
| p. 720 | Iterating the quarterly AR(1) | `appendix_13_sampling` |
| p. 720 | `ρ = ρ_q⁴`, `σ² = (1 + ρ_q² + ρ_q⁴ + ρ_q⁶)σ_q²` (Gaussian) | `gaussian_weighted_sum`, `appendix_13_law` |
| p. 720 | Intermediate variance line | `appendix_13_intermediate_line_wrong` (correction 11) |
| p. 720 | `ρ = 0.814`, `σ = 0.0142` | `appendix_13_values` |

## Problems (pp. 721–724) — `Problems`

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 11.1(1)–(3) | Borrowing limit, higher pensions, demographics 2100 | computational, not formalised |
| Problem 11.1(4) | Perfect annuities: budget with `R/φ^s`, `Beq = 0`, inequality rises | `problem_11_1_annuity_zero_profit`, `problem_11_1_annuity_premium`; the inequality result is computational |
| Problem 11.1(5) | Bequest motive `ω₀beq^{1−η}/(1 − η)` | `problem_11_1_bequest_deriv`, `problem_11_1_bequest_foc`; calibration and the interest-rate result computational |
| Problem 11.1(6) | Trabandt–Uhlig utility | `problem_11_1_tu_mrs` (with Chapter 10's derivatives); the comparison computational |
| Problem 11.2 | Newton on (11.38) between grid points | computational; the equation is `eq_11_38` |
| Problem 11.3(1) | Skilled and unskilled workers | computational |
| Problem 11.3(2) | Lagged pension indexation | `problem_11_3_pension_indexation` |
| Problem 11.3(3), (P.11.3.1) | Nested CES: returns to scale, wages, skill premium, `σ > ρ` complementarity, KORV values | `korvY`, `problem_11_3_crs`, `problem_11_3_wage_low`, `problem_11_3_wage_high`, `korvPremium`, `problem_11_3_skill_premium`, `korvPremium_hasDerivAt`, `problem_11_3_complementarity`, `problem_11_3_substitutability`, `problem_11_3_korv_parameters`; calibration and moments computational |
| Problem 11.4 | Quarterly recalibration of `β`, `δ` | `problem_11_4_quarterly`; the rest computational |
| Problem 11.5 | Stochastic government spending; Tauchen with middle point at the steady state | `problem_11_5_mean`, `problem_11_5_middle_point`; the rest computational |

## Beyond the text, deferred

| Item | Status |
| --- | --- |
| Existence of the stationary equilibrium (fixed point of Algorithm 11.2.1) | beyond the text, deferred (the book claims none) |
| Existence of a Krusell–Smith fixed point (Algorithm 11.3.1) | beyond the text, deferred (the book claims none) |
| Differentiability/concavity of `ṽ` under the borrowing limit and earnings-indexed pensions | assumed with proved instances (departure 18); a general Benveniste–Scheinkman argument for (A.12.1) deferred |
| Saddle-path stability of Example 11.3.1 | beyond the text, deferred (the book reports the eigenvalue count) |
