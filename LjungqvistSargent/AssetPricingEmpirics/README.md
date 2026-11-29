# Ljungqvist and Sargent Chapter 14: Asset Pricing Empirics, in Lean

This is the `LjungqvistSargent/AssetPricingEmpirics` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 14 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 14 confronts the consumption-based stochastic discount factor `m = β(C'/C)^{−γ}` with
asset returns. The chapter text and its three appendices are formalised: Pratt's premium and its
local approximation, the Hansen–Singleton lognormal equity premium, the market price of risk and
the Hansen–Jagannathan bound (the law of one price, the discount factor `y* = x′(Exx′)^{−1}q` and
the regression bound), the CRRA and Tallarini discount factors with their means and volatilities,
the risk-sensitive recursion and its guess-and-verify solution, early resolution and persistence of
risk on the trees of Figures 14.7.1–14.7.2, the robustness reading (likelihood-ratio martingales,
relative entropy, the multiplier problem, worst-case models), Tallarini's cost of fluctuations,
the Constantinides–Duffie construction (with almost-sure immiseration by the strong law), affine
risk prices and the affine term structure, risk-neutral and distorted beliefs, the Riesz
representation theorem by the book's own proof, the differentiation of utility recursions, and the
Backus–Zin lognormal bond model. Data, simulations, estimation and figures are listed as not
formalised in the [source map](docs/source-map.md). The analytic parts of all 24 end-of-chapter
exercises are formalised (Exercise 14.1 and the simulations of 14.13(b) and 14.20(d) are numerical).
Nine printed errors are corrected, with Lean counterexamples to four entries of Table 14.2.1, the
concavity of `f(z) = z^{1−γ}` in (14.7.2), the normalisation in the proof of Theorem 14.A.1, the
claim that the eigenvalues of `A_o` are less than one, the labelling of the Backus–Zin state and
the expected one-period yield behind (14.C.6); in the exercises the kernel of Exercise 14.23 is
shown non-integrable as printed and the slips of 14.3, 14.5, 14.12, 14.21 and 14.24 are corrected,
as recorded in [corrections](docs/corrections.md).
The project depends on Miao's `RecursiveUtility` and on the earlier Ljungqvist–Sargent project
`TimeSeries`. The library contains
**371 theorems**.

* **Lognormal calculus** (pp. 553, 563, 574): `E e^Y`, `std e^Y` (`lognormal_integral_exp`,
  `lognormal_std`), `(e^{x²} − 1)^{1/2} ≈ |x|` (`lognormal_sqrt_approx`), independent normal shock
  vectors (`lognormal_integral_exp_shocks`, `lognormal_cov_shocks`), the twisted density
  (`lognormal_twist`) and Cauchy–Schwarz for covariances (`lognormal_cov_ge_neg_sd`).
* **Pratt** (§14.2): CRRA relative risk aversion (`pratt_crra_rra`), the premium (14.2.1)
  (`eq_14_2_1`, `pratt_premium_unique`), (14.2.2)–(14.2.4) (`eq_14_2_2`, `eq_14_2_4`), the limit
  `∆_C/y² → −u''/(2u')` (`pratt_premium_tendsto`), (14.2.5) (`eq_14_2_5`) and Table 14.2.1
  (`table_14_2_1_gamma_two`, `table_14_2_1_g5_y10`, `table_14_2_1_g10_y10`,
  `table_14_2_1_g5_y100`).
* **Equity premium** (§14.3): (14.3.4)–(14.3.7) (`eq_14_3_4`, `eq_14_3_5`, `eq_14_3_6`,
  `eq_14_3_7`), fn. 3 (`equity_fn3_eventually_decreasing`), `γ ≈ 27` (`equity_gamma_27`).
* **Market price of risk** (§14.4): (14.4.1)–(14.4.3) (`eq_14_4_1`, `eq_14_4_2`, `eq_14_4_3`),
  Sharpe ratios (`mpr_sharpe_le`, `mpr_bound_attained`).
* **Hansen–Jagannathan** (§14.5): the law of one price (`hj_loop_iff`, `eq_14_5_1`), discount
  factors (`hj_ystar_isSDF`, `eq_14_5_2`, `hj_sdf_unique_in_payoffs`), the regression and bound
  (`eq_14_5_5`, `eq_14_5_6`, `hj_variance_decomposition`, `eq_14_5_7`, `eq_14_5_8`, `eq_14_5_9`),
  the parabola (`hj_bound_parabola`), fn. 13 (`hj_fn13`).
* **CRRA** (§14.6): (14.6.4)–(14.6.9) (`eq_14_6_4` … `eq_14_6_8`, `crra_short_rate`), fn. 14
  (`crra_fn14`), the two effects of `γ` (`crra_market_price_strictMono`, `crra_Em_terms`,
  `crra_Em_strictAnti`, `crra_Em_strictMono`, `crra_table_14_6_1`), fn. 15 (`crra_fn15`).
* **Tallarini** (§14.7): the Epstein–Zin aggregator (`tallarini_ez_additive`,
  `tallarini_f_not_concave`), (14.7.4)–(14.7.6) (`eq_14_7_4`, `eq_14_7_6`), `θ → ∞`
  (`tallarini_rs_tendsto`), (14.7.9) (`eq_14_7_9`, `tallarini_linear_unique`), (14.7.10)–(14.7.25)
  (`eq_14_7_10` … `eq_14_7_25`, `tallarini_rate_slope`).
* **Timing and persistence of risk** (Figs. 14.7.1–14.7.2): `fig_14_7_1`, `fig_14_7_2` and
  their `θ = ∞` versions.
* **Robustness** (§14.8): likelihood-ratio martingales (`eq_14_8_2`, `eq_14_8_3`), entropy
  (`robust_ent_nonneg`, `robust_ent_gaussian`), the multiplier problem (14.8.5)–(14.8.7)
  (`eq_14_8_6`, `eq_14_8_7`, `robust_fn27`, `robust_gaussian_value`), (14.8.8)–(14.8.11)
  (`eq_14_8_8`, `robust_gamma_of_theta`, `eq_14_8_10`, `robust_fn30`, `eq_14_8_11`).
* **Costs of fluctuations** (§14.9): (14.9.1)–(14.9.3) (`eq_14_9_1`, `eq_14_9_2`, `eq_14_9_3`).
* **Constantinides–Duffie** (§14.10): (14.10.3)–(14.10.10) (`eq_14_10_3`, `eq_14_10_5`,
  `eq_14_10_7`, `eq_14_10_9`, `eq_14_10_10`), fns. 39–40 (`cd_fn39`, `cd_fn40`),
  `γ̂ > γ` (`cd_gamma_hat_gt`).
* **Affine risk prices** (§14.11): (14.11.5)–(14.11.17) (`eq_14_11_5`, `eq_14_11_6`,
  `eq_14_11_10`, `eq_14_11_13`, `eq_14_11_17`).
* **Risk-neutral and distorted beliefs** (§§14.12–14.13): (14.12.1)–(14.12.2), (14.13.2),
  (14.13.4), fn. 47 (`eq_14_12_1`, `eq_14_12_2`, `rn_nutshell`, `eq_14_13_2`, `eq_14_13_4`,
  `rn_econometrician`, `rn_fn47`).
* **Appendix A** (Riesz): `theorem_14_A_1`, `theorem_14_A_1_L2`, the book's proof
  (`riesz_book_proof`, `eq_14_A_2`, `eq_14_A_3`), the remark (`riesz_remark`, `riesz_remark_many`).
* **Appendix B** (computing SDFs): `appB_ts_sdf`, `appB_rs_deriv_next`, `appB_rs_sdf`.
* **Appendix C** (Backus–Zin): (14.C.2)–(14.C.8) (`eq_14_C_2` … `eq_14_C_8`, `bz_mapping`,
  `bz_upward_slope_neg_cov`), `A_o` and `A_z` (`bz_Ao_eigenvalue_one`, `bz_charpoly`,
  `bz_eigenvalues_lt_one`), zeros and state (`bz_phi_zeros`, `bz_theta_real_zeros`,
  `bz_arma_state`).
* **Exercises 14.2–14.3**: regime-switching term structure (`exercise_14_2_b`, `exercise_14_2_d`,
  `exercise_14_2_e`, `exercise_14_2_e_permanence`); growth slowdowns and crashes
  (`exercise_14_3_b`, `exercise_14_3_b_not_markov`, `exercise_14_3_c`).
* **Exercises 14.4–14.5**: AR(1) consumption and yields (`exercise_14_4_b_yield`,
  `exercise_14_4_c`, `exercise_14_4_d`, `exercise_14_4_f`); multiplier preferences
  (`exercise_14_5_a`, `exercise_14_5_c_next`, `exercise_14_5_d`).
* **Exercises 14.6, 14.7, 14.14**: exponential affine SDFs (`exercise_14_6_b`, `exercise_14_6_d`),
  the CRRA value function (`exercise_14_7_a_summable_iff`, `exercise_14_7_a`), the affine bond
  recursion (`exercise_14_14`).
* **Exercise 14.8**: the two-state Lucas tree (`exercise_14_8_b_unique`, `exercise_14_8_d`) and
  Modigliani–Miller (`exercise_14_8_f`).
* **Exercises 14.9–14.11**: long-run risk (`exercise_14_9_c`, `exercise_14_9_e`,
  `exercise_14_10_a`, `exercise_14_10_a_unique`), stochastic volatility (`exercise_14_11_d`,
  `exercise_14_11_e`, `exercise_14_11_f_filter`).
* **Exercises 14.12–14.13**: learning (`exercise_14_12_conjugate`, `exercise_14_12_b_drift`,
  `exercise_14_13_orth`, `exercise_14_13_riccati`).
* **Exercises 14.15–14.18**: reverse engineering Tallarini (`exercise_14_15_a`,
  `exercise_14_15_d`); incomplete markets with personal SDFs (`exercise_14_16_b`,
  `exercise_14_16_c`, `exercise_14_17_b`, `exercise_14_18_b`).
* **Exercises 14.19–14.20**: laws from moment generating functions (`ex1419_hasLaw_of_mgf`),
  relative entropy `λ′λ/2` (`exercise_14_19_e`), the likelihood-ratio process
  (`exercise_14_20_a_law`, `exercise_14_20_b`, `exercise_14_20_c_skewness`, `exercise_14_20_d`).
* **Exercises 14.21–14.24**: distorted beliefs (`exercise_14_21_a`, `exercise_14_21_c`), costs of
  fluctuations under two beliefs (`exercise_14_22_a`, `exercise_14_22_h`), the Arrow kernel
  (`exercise_14_23_printed_not_integrable`, `exercise_14_23_c`, `exercise_14_23_d_not_unique`),
  unpriced risk (`exercise_14_24_b`, `exercise_14_24_d`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Lognormal](LSAssetPricingEmpirics/Lognormal.lean) | 13 | Lognormal moments, shock vectors, twisted density, Cauchy–Schwarz (LS pp. 553, 556, 563, 574) |
| [Pratt](LSAssetPricingEmpirics/Pratt.lean) | 19 | (14.2.1)–(14.2.5), Table 14.2.1, p. 560 (LS §§14.1–14.2, pp. 549–552) |
| [EquityPremium](LSAssetPricingEmpirics/EquityPremium.lean) | 10 | (14.3.1)–(14.3.7), fn. 3 (LS §14.3, pp. 552–555) |
| [MarketPriceOfRisk](LSAssetPricingEmpirics/MarketPriceOfRisk.lean) | 5 | (14.4.1)–(14.4.3), fn. 7 (LS §14.4, pp. 555–556) |
| [HansenJagannathan](LSAssetPricingEmpirics/HansenJagannathan.lean) | 23 | (14.5.1)–(14.5.9), fns. 10, 13 (LS §14.5, pp. 557–562) |
| [CRRAFailure](LSAssetPricingEmpirics/CRRAFailure.lean) | 15 | (14.6.1)–(14.6.9), fns. 14–15, Table 14.6.1 (LS §14.6, pp. 562–566) |
| [Tallarini](LSAssetPricingEmpirics/Tallarini.lean) | 27 | (14.7.1)–(14.7.25) (LS §14.7, pp. 566–574) |
| [ResolutionTrees](LSAssetPricingEmpirics/ResolutionTrees.lean) | 6 | Figures 14.7.1–14.7.2 (LS p. 570) |
| [Robustness](LSAssetPricingEmpirics/Robustness.lean) | 20 | (14.8.1)–(14.8.11), fns. 27, 30 (LS §14.8, pp. 575–584) |
| [Fluctuations](LSAssetPricingEmpirics/Fluctuations.lean) | 4 | (14.9.1)–(14.9.3) (LS §14.9, pp. 584–587) |
| [ConstantinidesDuffie](LSAssetPricingEmpirics/ConstantinidesDuffie.lean) | 11 | (14.10.3)–(14.10.10), fns. 39–40 (LS §14.10, pp. 587–591) |
| [AffineRiskPrices](LSAssetPricingEmpirics/AffineRiskPrices.lean) | 10 | (14.11.1)–(14.11.17) (LS §14.11, pp. 591–595) |
| [RiskNeutral](LSAssetPricingEmpirics/RiskNeutral.lean) | 11 | (14.12.1)–(14.13.4), fn. 47 (LS §§14.12–14.13, pp. 595–598) |
| [Riesz](LSAssetPricingEmpirics/Riesz.lean) | 12 | Theorem 14.A.1, (14.A.1)–(14.A.4), remark (LS Appendix A, pp. 599–601) |
| [ComputingSDF](LSAssetPricingEmpirics/ComputingSDF.lean) | 5 | Appendix B (LS pp. 601–602) |
| [BackusZin](LSAssetPricingEmpirics/BackusZin.lean) | 33 | (14.C.1)–(14.C.9) (LS Appendix C, pp. 602–610) |
| [Exercises1](LSAssetPricingEmpirics/Exercises1.lean) | 18 | Exercises 14.2–14.3 (LS pp. 611–613) |
| [Exercises2](LSAssetPricingEmpirics/Exercises2.lean) | 18 | Exercises 14.4–14.5 (LS pp. 613–615) |
| [Exercises3](LSAssetPricingEmpirics/Exercises3.lean) | 9 | Exercises 14.6, 14.7, 14.14 (LS pp. 615–616, 621) |
| [Exercises4](LSAssetPricingEmpirics/Exercises4.lean) | 12 | Exercise 14.8 (LS pp. 616–617) |
| [Exercises5](LSAssetPricingEmpirics/Exercises5.lean) | 12 | Exercises 14.9–14.10 (LS pp. 618–619) |
| [Exercises6](LSAssetPricingEmpirics/Exercises6.lean) | 7 | Exercise 14.11 (LS pp. 619–620) |
| [Exercises7](LSAssetPricingEmpirics/Exercises7.lean) | 11 | Exercises 14.12–14.13 (LS pp. 620–621) |
| [Exercises8](LSAssetPricingEmpirics/Exercises8.lean) | 14 | Exercises 14.15–14.18 (LS pp. 621–624) |
| [Exercises9](LSAssetPricingEmpirics/Exercises9.lean) | 9 | Exercise 14.19 (LS pp. 624–625) |
| [Exercises10](LSAssetPricingEmpirics/Exercises10.lean) | 12 | Exercise 14.20 (LS pp. 625–626) |
| [Exercises11](LSAssetPricingEmpirics/Exercises11.lean) | 15 | Exercises 14.21–14.22 (LS pp. 626–628) |
| [Exercises12](LSAssetPricingEmpirics/Exercises12.lean) | 10 | Exercises 14.23–14.24 (LS pp. 628–630) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
