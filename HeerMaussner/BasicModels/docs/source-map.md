# Source map: Heer and Maußner Chapter 1

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling: Computational Methods
and Applications*, 3rd edition (Springer, 2024), Chapter 1, Basic Models, printed pp. 3–78. Page
references are the printed pages. Lean names are relative to `HM.BasicModels`. Departures from
the book are in [corrections](corrections.md).

Reused from dependencies. `Extensions/EulerTransversality`
(`DPExtensions.EulerTransversality`): `concave_tangent`, `GrowthModel`, `growth_tvc_necessary`,
`optimal_iff_tvc`. SLP `RecursiveMethods/DeterministicApplications`
(`StokeyLucasPrescott.DeterministicApplications`): `GrowthHyp`, `ex_5_1ab`, `ex_5_1c`,
`theorem_4_6`. AKMM `DynamicOptimization` (`AKMM.DynamicOptimization`): `eq_4_23`,
`example_4_7_iterate`, `example_4_7`, `vfe_log_max`, `saddle_logCobbDouglas`,
`crra_tendsto_log`. AKMM `LaborSupply` (`AKMM.LaborSupply`): `eq_12_A_2`, `eq_12_37_only_if`,
`kpr_homog`, `kprUC`, `kprUl`.

## §1.1–1.2 Introduction and the finite-horizon Ramsey model (pp. 3–9)

| Source | Claim | Lean |
| --- | --- | --- |
| §1.1, pp. 3–4 | Narrative | not formalised (no claim) |
| (1.1)–(1.3), pp. 5–6 | The production function and problem (1.3) | definitions in the statements of `eq_1_6`, `eq_1_6_sufficient` |
| p. 7 | Concave function below its tangent plane (used by Thm 1.2.1) | `fh_concave_le_fderiv` |
| Theorem 1.2.1, p. 7, "if" | KKT conditions with concave `f`, `hᵢ` are sufficient | `theorem_1_2_1_if`, `theorem_1_2_1_if_components` |
| Theorem 1.2.1, p. 7, "only if" | Necessity under the Slater condition | not formalised: KKT with Slater, beyond the text, deferred (decision 5) |
| (1.4)–(1.5f), p. 8 | Lagrangian and first-order conditions | hypotheses of `eq_1_6` |
| (1.6a)–(1.6c), p. 9 | Interior solution: binding constraints, `K_{T+1} = 0`, Euler equations | `eq_1_6` |
| p. 9 | (1.6) characterises the optimum (concavity) | `eq_1_6_sufficient` |

## §1.3 The deterministic infinite-horizon Ramsey model (pp. 9–24)

| Source | Claim | Lean |
| --- | --- | --- |
| (1.7)–(1.8), p. 10 | Iterating recursive utility | `eq_1_8_finite`, `eq_1_8` |
| p. 11 | `U_t < ∞` if `g_u < 1/β` | `eq_1_8_summable` (for `u ≥ 0`, correction 12) |
| (1.10), p. 11 | `K ≤ K^α ⇔ K ≤ 1`, `K̄ = 1` | `eq_1_10` |
| p. 11 | Admissible capital bounded by `max{K̄, K₀}`, consumption by `f(K_max)` | `ih_capital_bounded` |
| Figure 1.1, p. 12 | Zero-consumption paths approach `K̄` | `fig_1_1_converges` |
| (1.11)–(1.13), pp. 12–13 | Euler equation from the Lagrangian | `eq_1_13` |
| (1.14), p. 13 | Transversality is necessary | `eq_1_14_necessary` |
| p. 13 | (1.13), `K_t` and (1.14) determine the optimal path | `eq_1_13_eq_1_14_iff` |
| (1.15)–(1.16), p. 14 | Bellman equation | statement of `ih_bellman_properties` |
| p. 15, properties 1)–3) | `v` exists, strictly increasing, strictly concave; policy continuous; VFI from `v₀ = 0` converges | `ih_bellman_properties` (differentiability: SLP `ex_5_1d`; `h` increasing: not restated) |
| Example 1.3.1, p. 15 | `v = a + b ln K`, policy `αβK^α` | `example_1_3_1` |
| (1.17)–(1.18), p. 16 | Envelope condition | `eq_1_18` |
| p. 16 | Euler equation from dynamic programming | `ih_euler_from_dp` |
| (1.19), p. 17 | The first-order system | hypotheses of `sp_consumption_arrows`, `sp_tvc_violated` |
| p. 17 | `C_{t+1} = C_t` locus at `K*` and vertical arrows | `sp_consumption_arrows` |
| p. 18 | `K_{t+1} = K_t` locus, horizontal arrows, maximum at `f′(K_m) = 1` | `sp_capital_arrows`, `sp_golden_rule` |
| Figure 1.3, pp. 19–20 | `Δ₁ < Δ₂`: no path leaves `A₂` | `fig_1_3` |
| p. 20 | `f′(K̄) < 1/β` | `sp_deriv_lt_one_at_Kbar` |
| p. 20 | Paths converging to `K̄` violate (1.14) | `sp_tvc_violated`, `sp_not_optimal` |
| pp. 18–20 | Paths to `C = f(K)` or in `A₄` are infeasible in finite time; only the saddle path is optimal | general case not formalised ("tedious argument", see corrections); log/Cobb–Douglas: `eq_1_20_saddle` |
| (1.20), p. 21 | `K_{t+1} = αβK_t^α` | `example_1_3_1`, `eq_1_20_saddle` |
| Figure 1.4, p. 21 | Convergence to `K* = (αβ)^{1/(1−α)}` | `fig_1_4_converges` (figure numbers not formalised) |
| (1.21), p. 22 | Hercowitz–Sampson transition, partial derivatives | `hs_partials` |
| p. 22 | `K′ = k₀K^{k₁}`, `C = (1 − k₀^{1/δ})K^α` | `hs_policy`, `hs_bellman` |
| pp. 22–23 | Benhabib–Rustichini `s = [βa₁ + β²a₂δ^{1−ε}]^{1/ε}`, `K₁′ = sY` | `br_bellman` (with `an_ces_max`) |
| p. 23 | Antony–Maußner savings rate | `am_bellman`, `am_series`; printed formula wrong: `am_printed_false` (correction 1) |
| (1.22a)–(1.22b), p. 24 | LQ system | `eq_1_22b` |
| (1.23a)–(1.23b), p. 24 | Undetermined coefficients | `eq_1_23` (correction 9) |
| p. 24 | `h(K) = K/(βA) − c₁`, `K*`, `C* = u₁/u₂` | `lq_steady` |
| p. 24 | Convergence for `A > 1/β`, TVC holds | `lq_converges` |

## §1.4 The stochastic Ramsey model (pp. 25–31)

| Source | Claim | Lean |
| --- | --- | --- |
| Example 1.4.1, p. 25 | Derivative and first-order condition | `example_1_4_1` |
| (1.24), p. 26 | The stochastic problem | hypotheses of `eq_1_27` |
| (1.25)–(1.27), pp. 27–28 | Stochastic Euler equation | `eq_1_27` |
| (1.28), p. 28 | Stochastic transversality and Kamihigashi (2005) necessity | not formalised (cited result) |
| p. 29 | Stochastic Bellman equation, Markov chain expectation | `sto_envelope`, `sto_euler_from_dp` |
| p. 29 | Density expectation | not restated (same computation with an integral) |
| Example 1.4.2, pp. 29–30 | `K′ = αβZK^α` satisfies (1.27) | `example_1_4_2`, `example_1_4_2_iff` |
| Figure 1.5, pp. 30–31 | Simulated stationary distribution | not formalised (simulation) |
| p. 31 | `K(Z) = (αβZ)^{1/(1−α)}` for fixed `Z` | `sto_fixed_Z_converges` |
| p. 31 | `E(K_t) ≠ K*` in general | `sto_mean_log_capital`, `sto_mean_log_capital_lt` (for `ln K`, see corrections) |

## §1.5 Labour supply, growth and the decentralised economy (pp. 31–47)

| Source | Claim | Lean |
| --- | --- | --- |
| §1.5.1, pp. 31–32 | Substitution of leisure | not formalised (narrative) |
| (1.31)–(1.32), p. 33 | Labour-augmenting progress | `a2_labour_augmenting`, `eq_A_2_1` |
| (1.33), p. 34 | `Y = A Z̄ F(K/A, L)` | `eq_1_33` |
| (1.34), p. 34 | Log-difference of output | `eq_1_34` |
| p. 34 | Trend / difference stationarity | not formalised (covariance stationarity of the rightmost term is asserted informally) |
| (1.35)–(1.38), pp. 35–36 | First-order conditions | `eq_1_37_1_38` |
| p. 36 | `F₁` homogeneous of degree zero | `gr_F1_hom0` (and `gr_F2_hom0`) |
| p. 36 | `g_K = Y/K − C/K + 1 − δ` | `gr_gK` |
| (1.39), p. 36 | KPR preferences necessary and sufficient | `eq_1_39_if`, `eq_1_39_only_if`, `eq_A_2_7` |
| p. 36 | (1.49a) strictly concave iff `η > θ/(1 + θ)` | `eq_1_49a_concave` |
| (1.40), p. 37 | Trend in hours, `g_Y = a^{1−ψ}`, `h` constant | `eq_1_40` |
| (1.41), p. 38 | Boppart–Krusell preferences | `bkU`, `bk_partials`, `eq_1_41_if` (necessity cited, not formalised) |
| (1.42), p. 38 | Static condition in stationary variables | `eq_1_42` |
| (1.43), p. 38 | Intertemporal condition in stationary variables | `eq_1_43` |
| (1.44), p. 38 | Resource constraint in stationary variables | `eq_1_44` |
| p. 39 | Stationary system | `gr_steady_resource`; printed sign wrong: `gr_steady_resource_printed_false` (correction 5) |
| p. 39 | Equivalent detrended problem with `β̃ = βa^{1−η}` | `gr_detrended`; printed objective: `gr_detrended_printed_false` (correction 6) |
| pp. 39–41 | Risk aversion, certainty equivalent | `pr_risk_aversion` |
| (1.45), p. 41 | CRRA, `R(C) = η` | `eq_1_45` |
| Footnote 19, p. 41 | Log limit | `fn_19` |
| (1.46), Footnote 21, p. 42 | IES `= −u′/(Cu″) = 1/R` | `eq_1_46`, `eq_1_46_crra` |
| (1.47)–(1.48), Footnote 22, p. 42 | Frisch elasticity | `eq_1_48` (correction 10) |
| p. 42 | Strict concavity makes it positive | `pr_frisch_pos` |
| (1.49a)–(1.49b), pp. 42–43 | KPR-type utilities as power utility | `pwU`, `eq_1_49a_form`, `eq_1_49b_form`, `pw_partials` |
| (1.49c), p. 43 | GHH utility | `ghhU`, `ghh_partials` |
| (1.49d), p. 43 | Separable utility | `sepU`, `sep_partials` |
| (1.50a)–(1.50b), p. 43 | Frisch elasticities | `pw_frisch_swanson`, `eq_1_50a_1_52a`, `eq_1_50b_1_52b` |
| (1.50c), p. 43 | Frisch `1/ν₁` | `eq_1_50c` |
| (1.50d), p. 43 | Frisch `(1 − L)/(γ₁L)` | `eq_1_50d` |
| (1.51)–(1.52b), p. 43 | Swanson's `R`, `λ` | `pw_frisch_swanson`, `eq_1_50a_1_52a`, `eq_1_50b_1_52b` |
| p. 43 | IES `= 1/R` iff `λ = (L̄ − L)/C` (Swanson) | iff not formalised (cited); `λ = (1 − L)/C` for (1.49a), (1.49b): `pw_frisch_swanson` |
| (1.53), p. 44 | Firm first-order condition | `eq_1_53` |
| Footnote 25, p. 44 | Uniqueness of `k̃` | `dc_ratio_unique` |
| p. 45, Footnote 26 | Profit identity, Euler's theorem | `dc_profit`, `fn_26` |
| (1.54), p. 45 | Factor prices | `eq_1_58` (corrected); `eq_1_54_printed_false` (correction 3) |
| p. 46 | Representative household | `dc_representative` |
| (1.55)–(1.57), p. 46 | Household problem and first-order conditions | `eq_1_57b`, `eq_1_57b_printed_false` (correction 4) |
| (1.58a)–(1.58c), p. 47 | Decentralised = planner | `eq_1_58` |
| p. 44 | Welfare theorems in infinite dimensions (Debreu) | not formalised (cited) |

## §1.6 Model calibration and evaluation (pp. 47–62)

| Source | Claim | Lean |
| --- | --- | --- |
| Example 1.6.1, (1.59)–(1.62), pp. 48–49 | Benchmark model; firm's conditions | `ex_1_6_1_firm` |
| (1.63a)–(1.63c), p. 49 | Household first-order conditions | hypotheses of `eq_1_64a`, `eq_1_64b`, `eq_1_64h` |
| (1.64a), p. 49 | Scaled marginal utility | `eq_1_64a` |
| (1.64b), p. 50 | Labour condition | `eq_1_64b` |
| (1.64c)–(1.64e), p. 50 | Production and factor prices | `eq_1_64cde` |
| (1.64f)–(1.64g), p. 50 | Resource constraint and accumulation | `eq_1_64fg` |
| (1.64h), p. 50 | Scaled Euler equation | `eq_1_64h` |
| (1.65a)–(1.65d), pp. 50–51 | Stationary solution | `eq_1_65` |
| p. 51 | The system determines `L` uniquely | `eq_1_65_unique` (correction 11) |
| (1.66), p. 52 | AR(1) in the growth of `ln K` | `eq_1_66` (correction 8) |
| pp. 51–56, Table 1.1 | Calibration (`a`, `α`, `δ`, `ρ_Z`, `σ_ε`, `η`, `β`, `L`) | not formalised (calibration numbers) |
| pp. 52–53 | OLS estimates `α ≈ 0.94`, `a = 0.00015` | not formalised (estimation) |
| Figures 1.7–1.8, pp. 56–59 | Impulse responses (model, SVAR) | not formalised (simulation) |
| Table 1.2, pp. 59–61 | Second moments | not formalised (simulation) |
| p. 61 | Labour supply `w = θλ^{−1/η}(1 − L)^{θ(1−η)/η−1}` | `bm_labour_supply` |
| p. 61, Footnote 38 | Upward sloping iff `η > θ/(1 + θ)` | `bm_labour_supply_slope` |
| p. 61 | Labour demand downward sloping | `bm_labour_demand` (correction 11) |
| Figure 1.9, p. 62 | Productivity shock in the labour market | not formalised (figure narrative; the two schedules are `bm_labour_supply_slope`, `bm_labour_demand`) |

## §1.7 Numerical solution methods (pp. 63–67)

| Source | Claim | Lean |
| --- | --- | --- |
| §1.7.1, pp. 63–65 | Overview of methods | not formalised (narrative; the methods are Chapters 2–7) |
| p. 64 | Extended path system determines `T` capital stocks | not formalised (Chapter 6) |
| p. 66 | Second moments as accuracy measure | not formalised (simulation) |
| p. 67 | Residual `R(x) = G(ĥ(x))`; Judd–Guu residual | statement of `eq_1_67` |
| (1.67a)–(1.67c), p. 67 | Christiano–Fisher residual; both vanish together | `eq_1_67`, `eq_1_67_crra` |
| p. 67 | Accuracy comparisons (Heer and Maußner 2008) | not formalised (numerical) |

## Appendix A.1 Solution to Example 1.3.1 (pp. 68–69)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 68 | `v₁ = α ln K`, `K′ = 0` | `appendix_a_1_first_step` |
| p. 68 | `v₂`, `A₁`, `v₃`, `A₂`; policy in step `s` | `appendix_a_1_step`, `appendix_a_1_coeff` (definitions `lxB`, `lxG`, `lxA`, `lxV`) |
| p. 68 | Policy converges to `αβK^α` | `appendix_a_1_policy_limit` |
| p. 68 | `v = lim v_s` | `appendix_a_1_value_limit` (with `lx_linear_rec_tendsto`) |
| p. 69 | Undetermined coefficients `a`, `b` | `appendix_a_1_coefficients`, `example_1_3_1` |

## Appendix A.2 Restrictions on technology and preferences (pp. 70–74)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 70 | `g_K = (S/Y)(Y/K) + 1 − δ`; `g_K = g_Y` | `gr_gK` (the argument `g_K = g_Y` is informal and not formalised) |
| (A.2.1a)–(A.2.1b), p. 70 | Factorisation `g_Y = bg_Kg_F`, `g_X` | `eq_A_2_1` |
| pp. 70–71, case i | `g_L = 1` since `L` is bounded | not formalised (informal limit argument) |
| p. 71 | Constant ratio for all `X₀` ⇒ constant elasticity | false as stated: `a2_printed_false`; corrected `a2_elasticity_of_cauchy` (correction 7) |
| p. 71 | Constant elasticity ⇒ `f = ZX^{1−α}` | `a2_power_of_elasticity` |
| p. 71 | Cobb–Douglas progress is labour-augmenting | `a2_labour_augmenting` |
| (A.2.2), p. 72 | `u₂/u₁ = Cp(1 − L)` | `eq_A_2_2` |
| (A.2.3)–(A.2.7), pp. 72–73 | `Cu₁₁/u₁ = −η`, `u₁ = C^{−η}v₁`, the two forms | `eq_A_2_7` |
| pp. 73–74 | `v₂′ = 0` (`η ≠ 1`), `v₁′ = 0` (`η = 1`), hence (1.39) | `eq_1_39_only_if` (and AKMM `eq_12_A_3_log` for `η = 1`) |

## Problems (pp. 75–77)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 1.1 | (1.3) meets the assumptions of Theorem 1.2.1 | `problem_1_1_concave`, `problem_1_1_slater` |
| Problem 1.2.1 | Swanson's `R` for (1.49d) | `problem_1_2_1` (`sep_swanson`) |
| Problem 1.2.2 | Consumption-only `R` for (1.49c) | `problem_1_2_2` (`ghh_swanson`) |
| Problem 1.3.1 | Lagrangian and first-order conditions | `hs_partials`, `problem_1_3_1` |
| Problem 1.3.2 | Investment and consumption policies | `problem_1_3_2` |
| Problem 1.3.3 | `c₀`, `c₁`, `k₀`, `k₁` | `hs_policy`, `problem_1_3_4` |
| Problem 1.3.4 | `k₀ = (αβδ/(1 − β(1 − δ)))^δ` | `problem_1_3_4`, `hs_bellman` |
| Problem 1.4.1 | Dynamic programming first-order conditions | `an_ces_max` (first-order condition and maximum), `br_bellman` |
| Problem 1.4.2 | `K₁′ = sY` solves the problem | `problem_1_4`; printed `1 − s`: `problem_1_4_printed_false` (correction 2) |
| Problem 1.5 | Stochastic DP gives (1.27) | `sto_envelope`, `problem_1_5` |
| Problem 1.6 | `k′ = (αβ/a)Zk^αL^{1−α}`, constant hours | `problem_1_6` |
| Problem 1.7 | Coefficients of the log-linear policies | `problem_1_7`, `problem_1_3_4` |
