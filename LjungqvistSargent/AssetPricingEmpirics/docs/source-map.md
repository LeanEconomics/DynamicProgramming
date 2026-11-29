# Source map: Ljungqvist and Sargent, Chapter 14 (Asset Pricing Empirics)

Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition (MIT Press,
2018), Chapter 14, printed pp. 549–630. All Lean names are in the namespace
`LS.AssetPricingEmpirics`. Results used from dependencies are marked with their project: Miao's
`RecursiveUtility` (namespace `Miao.RecursiveUtility`). Departures and printed errors are in
[corrections](corrections.md).

## Tools

| Source | Claim | Lean |
|---|---|---|
| Property, p. 563 | `log X ∼ N(µ, v)` ⇒ `E X = exp(µ + v/2)`, `std X = E X (e^v − 1)^{1/2}` | `lognormal_integral_exp`, `lognormal_integral_exp_affine`, `lognormal_hasLaw_affine`, `lognormal_memLp_exp`, `lognormal_variance`, `lognormal_std` |
| p. 563, (14.8.10), (14.11.6) | `(e^{x²} − 1)^{1/2} ≈ |x|` | `lognormal_sqrt_approx` |
| — | Independent `N(0, 1)` shock vectors: MGF and covariances (reindexing Miao's `pa_integral_exp_shocks`, `pa_cov_shocks`) | `lognormal_integral_exp_shocks`, `lognormal_cov_shocks` |
| p. 574 | Twisting `N(0, 1)` by `exp(wε − w²/2)` gives `N(w, 1)` | `lognormal_lr`, `lognormal_twist`, `lognormal_integral_twist` |
| fn. 6, p. 556 | Cauchy–Schwarz for covariances | `lognormal_sq_cov_le`, `lognormal_cov_ge_neg_sd` |

## §14.1–§14.2 Interpretation of the risk-aversion parameter

| Source | Claim | Lean |
|---|---|---|
| (14.1.1)–(14.1.2) | The CRRA discount factor and `E_t(mR) = 1` | definitional (used throughout; `eq_14_6_4`) |
| p. 550 | CRRA `u`, `u'`, `u''`, `γ = −Cu''/u'` | `pratt_crra`, `pratt_crra_hasDerivAt`, `pratt_crra_hasDerivAt₂`, `pratt_crra_rra` |
| (14.2.1) | The premium `∆_C(y, C)`: existence, closed form, uniqueness (CRRA) | `pratt_premium`, `eq_14_2_1`, `pratt_crra_strictMonoOn`, `pratt_premium_unique` |
| (14.2.2) | Taylor expansion of `u(C − ∆_C)` (mean-value form) | `eq_14_2_2` |
| (14.2.3)–(14.2.4) | Expected utility of the fair lottery (mean-value form) | `eq_14_2_4` |
| p. 551 | `∆_C ≈ ½y²(−u''/u')` | `pratt_premium_tendsto` |
| (14.2.5) | `∆_C/y ≈ ½γ(y/C)` | `eq_14_2_5` |
| Table 14.2.1 | `γ = 2` row exact; corrected `y = 10` and `(5, 100)` entries | `pratt_premium_gamma_two`, `table_14_2_1_gamma_two`, `pratt_crra_nat`, `pratt_premium_nat_eq`, `pratt_premium_bracket`, `table_14_2_1_g5_y10`, `table_14_2_1_g10_y10`, `table_14_2_1_g5_y100` |
| Table 14.2.1, other entries | `.2, 1, 20, 50, 100, 500, 1217, 2212` | numerical (checked by `notes/scratch/ch14_pratt.py`), not formalised |
| p. 551 | Cochrane's experiment, "prejudice that `γ` should not be much higher than 2 or 3" | narrative, not formalised |

## §14.3 The equity premium puzzle

| Source | Claim | Lean |
|---|---|---|
| Table 14.3.1 | Data | data, not formalised |
| (14.3.1)–(14.3.3) | Euler equations, lognormal consumption growth and returns | setting of `eq_14_3_4` (Miao's `pa_JointGaussian`, instance `pa_jointGaussian_rank_one`) |
| p. 553 | Means of `C'/C` and `1 + r` are `c̄` and `1 + r̄` | `equity_quad_two`, `equity_integral_exp`, `equity_mean_growth` |
| (14.3.4) | `βE[(1+r)(C'/C)^{−γ}] = β(1+r̄)c̄^{−γ}exp((1+γ)γσ_c²/2 − γcov)` | `eq_14_3_4` |
| (14.3.5) | Log form | `eq_14_3_5` |
| p. 554 | Risk neutrality: `1 + r̄ = 1/β` | `equity_risk_neutral` |
| fn. 3 | Safe rate eventually decreasing in `γ` | `equity_fn3_eventually_decreasing` |
| (14.3.6)–(14.3.7) | The premium `γ[cov(ε_s, ε_c) − cov(ε_b, ε_c)]` | `eq_14_3_6`, `eq_14_3_7` |
| p. 554 | A 6% premium needs `γ ≈ 27` (Table 14.3.1 covariance) | `equity_gamma_27` |
| fn. 5 | `γ ≥ 27` from bonds; post-war `γ > 200` | numerical (data), not formalised |
| fns. 2, 4 | Literature, Kocherlakota's quote | narrative, not formalised |

## §14.4 Market price of risk

| Source | Claim | Lean |
|---|---|---|
| (14.4.1) | `q = E(mp) = E m E p + cov(m, p)` | `eq_14_4_1` |
| (14.4.2) | `q/E m ≥ E p − (σ(m)/E m)σ(p)` | `eq_14_4_2` |
| (14.4.3) | `E R ≤ R_f + (σ(m)/E m)σ(R)` | `eq_14_4_3` |
| fn. 7 | Sharpe ratio ≤ market price of risk; the bound is attained on the frontier | `mpr_sharpe_le`, `mpr_bound_attained` |

## §14.5 Hansen–Jagannathan bounds

| Source | Claim | Lean |
|---|---|---|
| p. 558 | Payoff space `P = {c · x}` | `hj_payoff` |
| (14.5.1) | Law of one price ⇔ well-defined price functional; linearity | `hj_loop_iff`, `eq_14_5_1` |
| p. 558 | Returns: `φ(c · x) = c · 1` | `hj_returns_price` |
| (14.5.2)–(14.5.3) | Stochastic discount factors price every portfolio | `hj_IsSDF`, `eq_14_5_2`, `hj_integral_payoff_mul` |
| p. 559 | `φ(p) = E y E p + cov(y, p)`, `φ(1) = E y` | `hj_price_cov`, `hj_price_one` |
| p. 559 | No-arbitrage ⇒ positive SDF (Kreps) | narrative (not imposed in the text), not formalised |
| p. 560 | `U(C) = (1 − γ)C^{1−γ}` (printed) | `pratt_p560_printed_utility` (correction 2) |
| fn. 10 | `y* = x′(Exx′)^{−1}q` is an SDF; `y* + e`, `e ⊥ x`; differences ⊥ `x`; uniqueness in `P` | `hj_gram`, `hj_ystar`, `hj_ystar_isSDF`, `hj_sdf_add_orth`, `hj_sdf_sub_orth`, `hj_sdf_unique_in_payoffs` |
| (14.5.5)–(14.5.6) | The regression `y = a + x′b + e`, `b = cov(x, x)^{−1}[q − E(y)E(x)]` | `hj_cov`, `hj_b`, `hj_cov_xy`, `hj_cov_payoff_left`, `hj_payoff_memLp`, `eq_14_5_5`, `eq_14_5_6` |
| p. 561 | `var(y) = var(x′b) + var(e)` | `hj_variance_decomposition` |
| (14.5.7) | `[var(x′b)]^{1/2} ≤ σ(y)` | `eq_14_5_7` |
| (14.5.8) | Returns: `b = cov(x, x)^{−1}[1 − E(y)E(x)]` | `eq_14_5_8` |
| (14.5.9) | `(b′cov(x, x)b)^{1/2} ≤ σ(y)` | `hj_var_payoff`, `eq_14_5_9` |
| p. 562 | The bound is a parabola in `E y` | `hj_bound_parabola` |
| fn. 12 | Another bound imposing positivity | cited only (Hansen–Jagannathan 1991), not formalised |
| fn. 13 | Risk-free return ⇒ `E y = 1/z` | `hj_fn13` |
| Fig. 14.6.1 | HJ bound for NYSE/T-bill data | numerical, not formalised |

## §14.6 Failure of CRRA to attain the HJ bound

| Source | Claim | Lean |
|---|---|---|
| (14.6.1)–(14.6.4) | `m = β(C'/C)^{−γ} = β exp(−γµ − γσ_cε)` | `eq_14_6_4` |
| (14.6.5) | `log m ∼ N(log β − γµ, γ²σ_c²)` | `eq_14_6_5` |
| (14.6.6) | `E m = β exp(−γµ + σ_c²γ²/2)` | `eq_14_6_6` |
| (14.6.7) | `σ(m) = E(m)(exp(σ_c²γ²) − 1)^{1/2}`; market price `≈ σ_cγ` | `eq_14_6_7`, `crra_market_price`, `lognormal_sqrt_approx` |
| fn. 14 | `E m` is `β` times an MGF; derivatives at 0 are the moments | `crra_fn14`, `crra_gaussian_integrableExpSet` |
| (14.6.8)–(14.6.9) | Short-rate form; `E m = e^{−r}` | `eq_14_6_8`, `crra_short_rate` |
| p. 565, item 1 | Market price rises with `γ` | `crra_market_price_strictMono` |
| p. 565, item 2 | The two terms of `E m` and their monotonicity (label corrected) | `crra_Em_terms`, `crra_Em_strictAnti`, `crra_Em_strictMono` |
| Table 14.6.1 | `µ/σ_c² ∈ (194, 195)` (the turning point) | `crra_table_14_6_1` |
| fn. 15 | Kocherlakota: any `E(m)` by adjusting `β` | `crra_fn15` |
| Fig. 14.6.1 | CRRA loci | numerical, not formalised |

## §14.7 Non-expected utility

| Source | Claim | Lean |
|---|---|---|
| (14.7.1)–(14.7.3) | Aggregator and certainty equivalent; `γ = η` gives power utility | `tallarini_W`, `tallarini_ce`, `tallarini_ez_additive` |
| (14.7.2) | Concavity of `f` (corrected) | `tallarini_ce_rescale`, `tallarini_f_concave_small`, `tallarini_f_not_concave`, `tallarini_f_scaled_concave_two` |
| (14.7.4) | Log form of Tallarini's recursion | `eq_14_7_4` |
| (14.7.5)–(14.7.6) | `θ`; the risk-sensitive recursion | `tallarini_theta`, `tallarini_inv_theta`, `eq_14_7_6`, `tallarini_rs` |
| p. 568 | `θ = ∞` gives expected utility (L'Hôpital) | `tallarini_rs_gaussian`, `tallarini_rs_tendsto`; finite-state: Miao's `aa_riskSensitive_tendsto` (`robust_theta_infinity`) |
| (14.7.7)–(14.7.9) | Guess and verify `U = k₀ + k₁c` | `eq_14_7_9`, `tallarini_linear_unique` |
| (14.7.10)–(14.7.11) | Variance form | `eq_14_7_10`, `eq_14_7_11` |
| p. 569, Figs. 14.7.1–14.7.2 | Early resolution, persistence | see ResolutionTrees below |
| fns. 17–20 | Tallarini's `σ`; Duffie–Epstein; Kreps–Porteus | narrative, not formalised |
| (14.7.12)–(14.7.13) | The discount factor, two forms | `eq_14_7_13`; derivation: `appB_rs_deriv_next`, `appB_rs_sdf` |
| (14.7.14)–(14.7.16) | `g = exp(wε − w²/2)`, `w = −σ_c/(θ(1−β)) = σ_c(1−γ)` | `eq_14_7_14`, `eq_14_7_16` |
| (14.7.17)–(14.7.18) | `m` and `log m ∼ N(·, γ²σ_c²)` | `eq_14_7_17`, `eq_14_7_18` |
| (14.7.19)–(14.7.20) | `E m`, `σ(m)/E m` | `eq_14_7_19`, `eq_14_7_20` |
| (14.7.21)–(14.7.23) | Short-rate form; `σ_c − w = σ_cγ` | `eq_14_7_21`, `eq_14_7_22`, `eq_14_7_23` |
| p. 573 | `γ` barely moves `r` | `tallarini_rate_slope` |
| Fig. 14.7.3 | Tallarini's loci | numerical, not formalised |
| p. 574 | Twisted density `N(w, 1)` | `lognormal_twist` |
| (14.7.24) | The twisted consumption model | `eq_14_7_24` |
| (14.7.25) | Twisted Euler equation | `eq_14_7_25` |

### Figures 14.7.1–14.7.2 (timing and persistence of risk)

| Source | Claim | Lean |
|---|---|---|
| p. 569 | The risk-sensitive operator on fair lotteries | `trees_T`, `trees_E`, `trees_T_const`, `trees_T_add` |
| Fig. 14.7.1 | `0 < θ < ∞`: plan A ≻ plan B; `θ = ∞`: indifferent | `trees_planA`, `trees_planB`, `fig_14_7_1`, `fig_14_7_1_eu` |
| Fig. 14.7.2 | `0 < θ < ∞`: plan C ≻ plan D; `θ = ∞`: indifferent | `trees_planC`, `trees_planD`, `fig_14_7_2`, `fig_14_7_2_eu` |

## §14.8 Reinterpretation of the utility recursion

| Source | Claim | Lean |
|---|---|---|
| §14.8, §14.8.1 | Lucas's quote; risk vs model misspecification | narrative, not formalised |
| (14.8.1), (14.8.3) | Joint densities and likelihood ratios on an event tree | `robust_F` |
| (14.8.2) | `F̃ = GF` | `eq_14_8_2` |
| p. 576 | `E[g | s^t] = 1`; `G` is a martingale | `robust_lr_mean_one`, `eq_14_8_3` |
| (14.8.4) | Relative entropy; `≥ 0`, `= 0` at `g = 1` | `robust_ent`, `robust_ent_eq_klDiv`, `robust_ent_nonneg`, `robust_ent_one`; Gaussian: `robust_ent_gaussian`, `robust_integral_affine_gaussian` |
| fn. 26, §14.8.7 | Entropy and detection | narrative, not formalised |
| (14.8.5), (14.8.7) | `min_g E[gZ] + θ ent(g) = −θ log E exp(−Z/θ)` | `eq_14_8_7` (from Miao's `aa_multiplier_isLeast`); Gaussian: `robust_gaussian_value` |
| (14.8.6) | The minimiser | `eq_14_8_6`; Gaussian: `robust_gaussian_minimiser` |
| fn. 27 | `∫Zφg ≥ T(Z) − θ ent(g)` | `robust_fn27` |
| p. 579 | `θ = ∞` gives expected utility | `robust_theta_infinity` |
| (14.8.8) | Multiplier recursion = (14.7.6) | `eq_14_8_8` |
| p. 580 | `γ = 1 + θ^{−1}/(1−β)` | `robust_gamma_of_theta` |
| fns. 28–29 | Terminology; Ellsberg | narrative, not formalised |
| (14.8.9) | `m = β exp(−(c' − c))g` | `eq_14_7_17` |
| (14.8.10) | `E g = 1`, `std(g) = (e^{w²} − 1)^{1/2} ≈ |w|` | `eq_14_8_10`, `lognormal_sqrt_approx` |
| fn. 30 | `std(g)` with `w = (1 − γ)σ_c` | `robust_fn30` |
| (14.8.11) | The worst-case model | `eq_14_8_11` |
| p. 583 | `γ = 1` ⇒ `w = 0`, the two models coincide | `robust_w_zero` |
| p. 583, Fig. 14.8.1 | Detection error probabilities | simulation, not formalised |

## §14.9 Costs of aggregate fluctuations

| Source | Claim | Lean |
|---|---|---|
| (14.9.1) | `E exp(µ + σ_cε) = exp(µ + σ_c²/2)` | `eq_14_9_1` |
| (14.9.2) | `U` in terms of `γ` | `eq_14_9_2`, `fluct_deterministic_value` |
| (14.9.3) | `c₀ − c₀^d = β/(1−β) · γσ_c²/2` | `eq_14_9_3` |
| Fig. 14.9.1, fns. 33–35 | Barillas–Hansen–Sargent costs; De Santis | numerical / narrative, not formalised |

## §14.10 Reverse-engineered consumption heterogeneity

| Source | Claim | Lean |
|---|---|---|
| (14.10.1)–(14.10.2) | Setting | definitional |
| (14.10.3) | Factorisation of `mR` | `eq_14_10_3` |
| (14.10.4) | `E[δ'/δ | y] = 1` | `cd_share_mean` |
| p. 589 | `E exp(−γ(ηy − y²/2)) = exp(γ(γ+1)y²/2)` | `cd_gaussian_identity` |
| (14.10.6)–(14.10.7) | Choice of `y²` | `eq_14_10_7` |
| fn. 39 | Nonnegativity condition | `cd_fn39` |
| (14.10.5) | Every consumer's Euler equation holds | `cd_cross_section_mean`, `eq_14_10_5` |
| fn. 40 | `δ_t → 0` a.s. (constant volatility) | `cd_fn40` |
| p. 590, fns. 41–42 | Incomplete-markets no-trade equilibrium; literature | narrative, not formalised |
| (14.10.8)–(14.10.10) | `β̂`, `γ̂` | `eq_14_10_10`, `eq_14_10_9` |
| p. 591 | `b < 0` ⇒ `γ̂ > γ` | `cd_gamma_hat_gt` |

## §14.11 Affine risk prices

| Source | Claim | Lean |
|---|---|---|
| (14.11.1)–(14.11.4) | VAR, short rate, risk prices, `log m` | `affine_next`, `affine_logm`, `affine_integral_exp` |
| (14.11.5) | `E_t m = exp(−r_t)` | `eq_14_11_5` |
| (14.11.6) | `std_t m = E_t m (exp(λ′λ) − 1)^{1/2}` | `eq_14_11_6` |
| (14.11.7)–(14.11.9) | Returns `R = exp(ν − ½α′α + α′ε)`, `E R = e^ν` | `eq_14_11_8` |
| (14.11.10) | `ν = r + α′λ` | `eq_14_11_10` |
| (14.11.11) | `p_t(n+1) = E_t(m p_{t+1}(n))` | `eq_14_11_11`, `affine_price` |
| (14.11.12) | `p_t(1) = exp(−r_t)`; initial conditions | `eq_14_11_12` |
| (14.11.13)–(14.11.15) | Exponential-affine prices and the recursions | `affine_Abar`, `affine_price_step`, `eq_14_11_13` |
| (14.11.16)–(14.11.17) | Affine yields | `eq_14_11_17` |
| p. 594 | Maximum-likelihood estimation | not formalised (estimation) |

## §14.12–§14.13 Risk-neutral probabilities and distorted beliefs

| Source | Claim | Lean |
|---|---|---|
| (14.12.1) | `ξ'/ξ` is lognormal with mean one | `rn_lr`, `eq_14_12_1` |
| p. 595 | Physical law `N(µ + φz, CC′)` | `rn_physical_mgf` |
| (14.12.2) | Risk-neutral law `N(µ − Cλ₀ + (φ − Cλ_z)z, CC′)` | `rn_twist_mgf`, `rn_mean_shift`, `eq_14_12_2` |
| §14.12.1 | `m = (ξ'/ξ)e^{−r}`; `E^Q R = e^r` | `rn_sdf_factor`, `rn_nutshell` |
| (14.13.1) | Survey regression | data, not formalised |
| (14.13.2) | Subjective law | `eq_14_13_2` |
| (14.13.3)–(14.13.4) | Subjective pricing; `r = r* − λ*′κ` | `eq_14_13_4`, `rn_econometrician` |
| fn. 46 | `ξ^S` is a likelihood ratio | `eq_14_12_1` |
| fn. 47 | Product of two likelihood ratios | `rn_fn47` |
| §14.14 | Concluding remarks | narrative, not formalised |

## Appendix A: Riesz representation theorem

| Source | Claim | Lean |
|---|---|---|
| Theorem 14.A.1, (14.A.1) | Riesz representation; `L²` form `φ(x) = E(yx)` | `theorem_14_A_1`, `theorem_14_A_1_L2` |
| p. 599 | `N(φ)` closed; a nonzero `x₁ ∈ N⊥` | `riesz_ker_closed`, `riesz_exists_x1`, `riesz_phi_x1_ne` |
| pp. 599–600 | `N⊥` is one-dimensional | `riesz_orth_one_dim` |
| (14.A.2) | The candidate `y` (normalisation corrected) | `eq_14_A_2`, `riesz_printed_counterexample` |
| (14.A.3)–(14.A.4) | Regression residual in `N` | `eq_14_A_3` |
| p. 600 | `φ(x) = aφ(y) = ⟨x, y⟩` | `riesz_book_proof` |
| Remark, pp. 600–601 | Representers on a subspace: `y + M⊥`; many when `M ≠ X` | `riesz_remark`, `riesz_remark_many` |

## Appendix B: Computing stochastic discount factors

| Source | Claim | Lean |
|---|---|---|
| p. 601 | Time-separable: derivatives and `m = βC_t/C_{t+1,j}` | `appB_ts_deriv_now`, `appB_ts_deriv_next`, `appB_ts_sdf` |
| pp. 601–602 | Risk-sensitive: derivative and (14.7.12) | `appB_rs_deriv_next`, `appB_rs_sdf` |

## Appendix C: A lognormal bond pricing model

| Source | Claim | Lean |
|---|---|---|
| (14.C.1) | The model | `bz_path`, `bz_W` |
| p. 603 | Mapping into §14.11.2 (corrected) | `bz_mapping` |
| (14.C.2) | `log E_t m_{t+1}` | `eq_14_C_2`, `bz_dot_mulVec`, `bz_norm_sq` |
| (14.C.3) | Iterated sum | `bz_S`, `bz_path_eq`, `eq_14_C_3` |
| (14.C.4a)–(14.C.4c) | `µ_{nt}`, `σ_n²` and its recursion | `bz_u`, `bz_sigma2`, `bz_u_sq`, `eq_14_C_4b`, `eq_14_C_4c`, `eq_14_C_4` |
| fn. 50 | `I + A + ⋯ + A^{n−1} = (I − A)^{−1}(I − A^n)` | programming remark, not formalised |
| (14.C.5) | Yields | `eq_14_C_5` |
| (14.C.6) | Expectations theory (index corrected) | `bz_W_mean`, `bz_expected_logm`, `bz_expected_short_yield`, `eq_14_C_6`, `bz_short_yield_printed_counterexample` |
| (14.C.7) | State-space form; `A_o` has eigenvalue 1 | `bz_Ao`, `bz_X`, `bz_C`, `eq_14_C_7`, `bz_Ao_eigenvalue_one` |
| §14.C.1 | Mean term structure and slope | `bz_mean_yield`, `bz_slope` |
| (14.C.8) | Variance decomposition; upward slope ⇒ negative serial correlation | `bz_sigma2_two`, `bz_cov_affine`, `bz_logm_two`, `bz_cov_logm`, `eq_14_C_8`, `bz_upward_slope_neg_cov` |
| (14.C.9), §14.C.2 | Backus–Zin `A_z`, `C_z`, `e_z`; eigenvalues, zeros, state labelling | `bz_Az`, `bz_charpoly`, `bz_eigenvalues_lt_one`, `bz_phi_zeros`, `bz_theta_real_zeros`, `bz_state_label_printed`, `bz_arma_state`, `bz_Az_rows` |
| §14.C.3 | GMM estimates; `θ(L)/φ(L) ≈ 1`; features (a), (b) | estimation / narrative, not formalised |
| Figs. 14.C.1–14.C.5 | Mean term structure, impulse responses, `bigshow3` | numerical, not formalised |

## Exercises

All in `LSAssetPricingEmpirics/Exercises1.lean` … `Exercises12.lean`. Dependencies used: LSTimeSeries'
Jovanovic recursion (`LS.TimeSeries.jov_Sigma`, `LS.TimeSeries.jov_closed`) in Exercise 14.12; Miao's
`RecursiveUtility` through `lognormal_integral_exp_shocks`.

| Source | Claim | Lean |
|---|---|---|
| Exercise 14.1(a)–(b) | HJ bound for the Mehra–Prescott returns; CRRA points from `epdata.m` | numerical (data, plots), not formalised; the bound is `eq_14_5_9`, `hj_bound_parabola` |
| Exercise 14.2(a) | One-period bond price and short rate | `ex142_integral_exp`, `ex142_q1`, `exercise_14_2_a` |
| Exercise 14.2(b) | Two-period price `q₁(s)∑P(s, s')q₁(s')` | `ex142_P`, `ex142_q2`, `exercise_14_2_b`, `ex142_q2_zero`, `ex142_q2_one` |
| Exercise 14.2(c)–(d) | Short rates procyclical (log spread `γα₁`) | `exercise_14_2_d` |
| Exercise 14.2(e) | Long rates procyclical for every `P`; swing ≤ short swing; > half iff `π₀ + π₁ > 1` | `exercise_14_2_e`, `exercise_14_2_e_amplitude`, `exercise_14_2_e_permanence` |
| Exercise 14.3(a) | Competitive equilibrium with traded shares | the Euler equations of (b) |
| Exercise 14.3(b) | Price after the stop `βd/(1 − β)`; growing-state price `kd`; not Markov in `d` unless `γ = 1` | `exercise_14_3_stopped`, `exercise_14_3_stopped_sum`, `ex143_k`, `ex143_rpow`, `exercise_14_3_b`, `exercise_14_3_b_unique`, `ex143_k_sub`, `exercise_14_3_b_not_markov` |
| Exercise 14.3(c)–(d) | `p_{T−1} > p_T` iff `γ < 1` (crash); rise iff `γ > 1` | `exercise_14_3_c`, `exercise_14_3_c_rise`; (d) is interpretation of (c) |
| Exercise 14.4(a) | Equilibrium; lognormal shock with mean 1, variance `σ²` | `ex144_shock_mean`, `ex144_shock_variance`, `ex144_path`, `ex144_path_closed` |
| Exercise 14.4(b) | Term structure `R̃_j = −log β + b_jc_t + a_j` | `exercise_14_4_b`, `ex144_b`, `exercise_14_4_b_yield`, `ex144_b_eq` |
| Exercise 14.4(c) | Economist A wrong: short yields the more variable | `ex144_avg_strictAnti`, `ex144_b_sq_strictAnti`, `exercise_14_4_c` |
| Exercise 14.4(d) | Economist B right: `|b_j| < |b_1|` | `exercise_14_4_d` |
| Exercise 14.4(e) | Low rates with high consumption (`b_j < 0`): correlation, not policy | `exercise_14_4_e` |
| Exercise 14.4(f) | `ϕ → 1` ⇒ `b_j → 0` | `exercise_14_4_f` |
| Exercise 14.5(a) | `k₀, k₁` of the linear guess (iff) | `exercise_14_5_a` (from `eq_14_7_9`, `tallarini_linear_unique`) |
| Exercise 14.5(b) | Variance form (3); plans A–D | `exercise_14_5_b`; the plan comparisons are `fig_14_7_1`, `fig_14_7_2` |
| Exercise 14.5(c) | `∂U_t/∂C_t = k₁/C_t`, `∂U_t/∂C_{t+1}` | `exercise_14_5_c_now`, `exercise_14_5_c_next`, `exercise_14_5_c_density` |
| Exercise 14.5(d) | `g = exp(wε − w²/2)`, `w = −σ_c/(θ(1 − β))` | `exercise_14_5_d` (from `eq_14_7_14`, `eq_14_7_16`) |
| Exercise 14.6(a) | `E_tR = exp ν` | `exercise_14_6_a` (from `eq_14_11_8`) |
| Exercise 14.6(b)–(c) | `ν = r + α′Λ` | `exercise_14_6_b` (from `eq_14_11_10`) |
| Exercise 14.6(d) | Consumption making the CRRA SDF exponential affine | `exercise_14_6_d` |
| Exercise 14.7(a) | `U₀ = C₀^{1−γ}/((1 − γ)(1 − βA))`; existence iff `βA < 1` | `ex147_path`, `ex147_path_closed`, `ex147_moment`, `exercise_14_7_a_summable_iff`, `exercise_14_7_a` |
| Exercise 14.7(b) | The recursion | `exercise_14_7_b` |
| Exercise 14.8(a) | SDF `βy_s/y_{s'}`; risk-free rate | `ex148_m`, `exercise_14_8_a`, `exercise_14_8_a_riskfree` |
| Exercise 14.8(b) | `p(s) = βy_s/(1 − β)`, unique | `exercise_14_8_b`, `ex148_homog_zero`, `ex148_pricing_unique`, `exercise_14_8_b_unique` |
| Exercise 14.8(c) | Return `y_{s'}/(βy_s)` | `exercise_14_8_c` |
| Exercise 14.8(d) | Perpetual bond value | `ex148_D`, `ex148_det_pos`, `ex148_xL`, `ex148_xH`, `ex148_B`, `exercise_14_8_d`, `exercise_14_8_d_unique` |
| Exercise 14.8(e) | Equity value `p − B` | `exercise_14_8_e` |
| Exercise 14.8(f) | Modigliani–Miller | `exercise_14_8_f` |
| Exercise 14.9(a)–(c) | SDF, `E_tm'`, `E_t(m'm'')` | `exercise_14_9_a`, `exercise_14_9_b`, `exercise_14_9_c` |
| Exercise 14.9(d) | Yields move with `z_t`, long ones less | `exercise_14_9_d` |
| Exercise 14.9(e) | Value function exists if `β exp((1 − γ)µ + (1 − γ)²(σ_c + σ_z/(1 − ρ))²/2) < 1` | `ex149_z`, `ex149_c`, `ex149_z_closed`, `ex149_c_closed`, `ex149_moment`, `ex149_geom_bound`, `exercise_14_9_e` |
| Exercise 14.10(a) | `k₀, k₁, k₂` (existence and uniqueness) | `exercise_14_10_a`, `exercise_14_10_a_unique` |
| Exercise 14.10(b) | SDF likelihood ratio, `w = −(k₁σ_c + k₂σ_z)/θ` | `exercise_14_10_b` |
| Exercise 14.11(a)–(c) | SDF, `E_tm'`; lower rate in the volatile state | `ex1411_q1`, `exercise_14_11_b`, `exercise_14_11_c`, `exercise_14_11_c_vol` |
| Exercise 14.11(d)–(e) | `E_t(m'm'')`; long rates lower in the volatile state | `ex1411_q2`, `exercise_14_11_d`, `exercise_14_11_e` |
| Exercise 14.11(f) | Hidden state: belief-weighted price; Hamilton filter | `exercise_14_11_f_price`, `ex1411_filter`, `exercise_14_11_f_filter` |
| Exercise 14.12(a) | SDF `β exp(−∆c)`; conjugate updating; `E_tm'` under the predictive law | `exercise_14_12_conjugate`, `ex1412_mean`, `ex1412_mean_eq`, `exercise_14_12_a`; posterior variances `LS.TimeSeries.jov_Sigma`, `LS.TimeSeries.jov_closed` |
| Exercise 14.12(b) | Risk-free rate path: expected to rise | `ex1412_Sigma_strictAnti`, `exercise_14_12_b`, `ex1412_integral_affine`, `exercise_14_12_b_martingale`, `exercise_14_12_b_drift`; `LS.TimeSeries.jov_tendsto_zero` |
| Exercise 14.13(a) | Kalman step with correlated noise; SDF | `ex1413_Omega`, `ex1413_cov`, `ex1413_K`, `ex1413_err`, `exercise_14_13_orth`, `exercise_14_13_riccati`, `exercise_14_13_a` |
| Exercise 14.13(b) | Matlab simulation | numerical, not formalised |
| Exercise 14.14 | Affine bond-price recursion | `exercise_14_14` (from `eq_14_11_12`, `affine_price_step`, `eq_14_11_13`) |
| Exercise 14.15(a)–(c) | `η_j`, `η₁`, `η_j − η₁ = γσ_cα_j` | `exercise_14_15_a`, `exercise_14_15_b`, `exercise_14_15_c` |
| Exercise 14.15(d)–(e) | Tallarini preferences; `γ = 1` log utility | `exercise_14_15_d`, `exercise_14_15_e` |
| Exercise 14.15(f) | `γ` governs risk aversion, not intertemporal substitution | interpretation; the rate's dependence on `γ` is `tallarini_rate_slope`, `θ^{−1}` is `tallarini_inv_theta` |
| Exercise 14.16(a) | Personal SDFs, different across consumers | `exercise_14_16_a`, `exercise_14_16_a_differ` |
| Exercise 14.16(b) | No-trade equilibrium, `r = ρ + γµ − ½σ²γ²` | `ex1416_Em`, `exercise_14_16_b` |
| Exercise 14.16(c) | Many SDFs, one bond price | `exercise_14_16_c` |
| Exercise 14.17 | `r_t = ρ + γ(µ + x_t) − ½σ²γ²`, varies with `x_t` | `exercise_14_17_a`, `exercise_14_17_b` |
| Exercise 14.18 | `r_t = ρ + γµ − ½σ_t²γ²`, low in volatile periods | `exercise_14_18_a`, `exercise_14_18_b` |
| Exercise 14.19(a) | VAR representation | `exercise_14_19_a`, `ex1419_hasLaw_of_mgf` |
| Exercise 14.19(b)–(c) | `l` lognormal with mean one; a likelihood ratio | `exercise_14_19_b`, `exercise_14_19_c` |
| Exercise 14.19(d) | Twisted law `N(µ + φx − Cλ, CC′)` | `exercise_14_19_d` |
| Exercise 14.19(e) | `ε ∼ N(−λ, I)` under the twist; entropy `λ′λ/2` | `exercise_14_19_e_twist`, `ex1419_mgf`, `ex1419_integral_mul_exp`, `exercise_14_19_e` |
| Exercise 14.20(a) | Closed form; `log ξ_t ∼ N(−tλ′λ/2, tλ′λ)`; `Eξ_t = 1` | `ex1420_xi`, `exercise_14_20_a`, `ex1420_mgf`, `ex1420_aemeasurable`, `exercise_14_20_a_law`, `exercise_14_20_a_mean` |
| Exercise 14.20(b) | Martingale | `exercise_14_20_b` |
| Exercise 14.20(c) | Mean, median, std, mode, variance, skewness | `exercise_14_20_a_mean`, `exercise_14_20_c_variance`, `ex1420_gaussian_median`, `exercise_14_20_c_median`, `ex1420_lognormal_mode`, `exercise_14_20_c_skewness` |
| Exercise 14.20(d) | `ξ_t → 0` in distribution although `Eξ_t = 1` (the CDF program is numerical) | `exercise_14_20_d` |
| Exercise 14.21(a) | Roles of `ρ` and `w`: `E m` and market price of risk | `exercise_14_21_a` |
| Exercise 14.21(b) | Rational-expectations SDF `m*·exp(wε − w²/2)` | `exercise_14_21_b` (from `eq_14_7_25`) |
| Exercise 14.21(c) | Tallarini with `γ = 1 − w/σ_c` | `exercise_14_21_c`, `exercise_14_21_c_pessimism` |
| Exercise 14.22(a) | `E_tC_{t+j}`, `std_tC_{t+j}` | `ex1422_hasLaw`, `exercise_14_22_a` |
| Exercise 14.22(b)–(c) | `U^P`, `U^S` | `exercise_14_22_b`, `exercise_14_22_c` |
| Exercise 14.22(d)–(e) | `g^P`, `g^S` and comparative statics | `exercise_14_22_d`, `exercise_14_22_e`, `exercise_14_22_de_mono` |
| Exercise 14.22(f)–(g) | `C̃₀^P = C̃₀^S = C₀ exp(−βσ_c²/(2(1 − β)))` | `ex1422_det_value`, `exercise_14_22_f`, `exercise_14_22_g` |
| Exercise 14.22(h) | Price of becoming type `P` | `exercise_14_22_h` |
| Exercise 14.23(1) | Printed kernel not integrable; corrected kernel | `exercise_14_23_printed_not_integrable`, `ex1423_Q` |
| Exercise 14.23(a) | Representative CRRA consumer with log random-walk endowment | `exercise_14_23_a` |
| Exercise 14.23(b) | Sense of a representative agent | interpretation of (a), not formalised |
| Exercise 14.23(c) | Risk-free yield `ρ + γµ − γ²σ_x²/2` | `exercise_14_23_c` |
| Exercise 14.23(d) | SDF given the physical law; not identified by `Q` alone | `exercise_14_23_d`, `exercise_14_23_d_not_unique` |
| Exercise 14.23(e) | Market price of risk | `exercise_14_23_e`, `crra_market_price_strictMono` |
| Exercise 14.24(a)–(b) | `E_tR = exp ν`; `ν = r + α′λ` | `ex1424_dot`, `exercise_14_24_a`, `exercise_14_24_b` |
| Exercise 14.24(c)–(d) | Priced vs unpriced exposures | `exercise_14_24_d` |
