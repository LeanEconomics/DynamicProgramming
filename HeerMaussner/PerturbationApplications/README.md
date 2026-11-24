# Heer and Maußner Chapter 4: Perturbation Methods: Model Evaluation and Applications, in Lean

This is the `HeerMaussner/PerturbationApplications` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 4 of Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling:
Computational Methods and Applications*, 3rd edition (Springer, 2024), cited by the printed pages
(155–230), including Appendices A.7–A.9 and the analytic parts of Problems 4.1–4.4. Run the
commands below from this directory. [Return to the library index](../../README.md).

Chapter 4 evaluates perturbation solutions and applies them. Formalised: the second moments of
the first-order solution (the Lyapunov equation and its vec form, autocovariances, rescaling), the
unconditional means of the second-order solution (exact for the pruned system), the frequency
domain (real spectrum, inversion, the filter rule, vector spectra and the matrix filter rule, the
partitioned inverse (4.19), the HP gain, periodicity and exactness of the inverse DFT), the
third-order Ramsey example of Figure 4.1 (the coefficients, the spurious fixed point `K₂`,
convergence from `(0, K₂)` and divergence beyond it), the mean-square stability of the pruned
second- and third-order systems, the bias of averaged short-sample covariances and the
consistency of grand-mean estimators (by the strong law), trends and impulse responses with
deterministic and endogenous growth, Euler-equation residuals, the time-to-build model as an LQ
problem with its steady state, and the New Keynesian model: CES demand and zero profits, optimal
markups (a global maximum by Bernoulli's inequality), aggregation, the household's conditions,
the resource constraint, the scaled system and steady state, neutrality of interest-rate shocks,
Calvo price and wage staggering with indexation (the recursive sums, indices, dispersion and
steady states), the log-linearisation and the hybrid New Keynesian Phillips curve, and habits,
investment adjustment costs and capacity utilisation. Simulations, tables, figures and
calibrations are listed as not formalised in the [source map](docs/source-map.md). Thirteen
printed errors are corrected, with Lean counterexamples to the filter rule, (4.27), the
grand-mean consistency claim, the markup comparative statics, (4.77b), (4.78q), (4.78x) and the
dispersion recursion of Appendix A.8, as recorded in [corrections](docs/corrections.md). The
project depends on Heer–Maußner `DifferenceEquations`, AKMM `RealBusinessCycles` and
`NominalFrictions`, and Miao's `RationalExpectations`. The library contains **203 theorems**.

* **Second moments, time domain** (§4.2.1–4.2.2): (4.1)–(4.3) (`eq_4_1`, `eq_4_2`, `eq_4_3`), the
  Lyapunov equation (`eq_4_5`) and its vec form (`eq_4_6`, `eq_4_6_isUnit`), (4.7)–(4.8)
  (`eq_4_7`, `eq_4_8`, `eq_4_8_neg`, `eq_4_8_rescaled`), footnote 13 (`fn_13_sigma_z`), the
  unconditional means (`eq_4_10_trace`, `eq_4_10`, `eq_4_10_pruned`, `eq_4_11`).
* **Frequency domain** (§4.2.3): `eq_4_13_real`, `eq_4_13_inversion`, the corrected filter rule
  (`eq_4_14_filter`, `eq_4_14_printed_false`), vector spectra (`eq_4_16`, `eq_4_17`,
  `spec_white_noise`, `eq_4_18`), (4.19) (`resolvent_isUnit`, `eq_4_19_inv`,
  `eq_4_19_inv_transpose`, `eq_4_19`), the HP gain (`eq_4_20`, `eq_4_20_bounds`, `eq_4_21`) and
  (4.22) (`spec_periodic`, `eq_4_22_period`, `dft_orth`, `eq_4_22_exact`).
* **Figure 4.1** (§4.2.4): `ramsey_a1`–`ramsey_a3`, `hhat_strictMono`, `hhat_K2`,
  `hhat_fixed_iff`, `hhat_converges`, `hhat_diverges`.
* **Pruning** (§4.2.4): `pruned_iterate`, `pruned_linear_bounded`, `fn_8_symm`, `fn_9_cross`,
  `eq_4_24c_bounded`, `eq_4_24e_bounded`.
* **Consistency** (§4.2.4): `eq_4_26`, `double_sum_diff`, the corrected (4.27) (`eq_4_27`,
  `eq_4_27_printed_false`, `eq_4_27_biased`, `eq_4_27_plim`) and grand means (`grand_cov_limit`,
  `grand_cov_consistent`).
* **Trends and impulse responses** (§4.2.4, §4.3): `eq_4_28_log`, `eq_4_28_hp`, `eq_4_29_log`,
  `hp_cycle_eq_zero_iff`, `eq_4_30`, `irf_det`, `irf_endog`, `fn_12_deriv`, `fn_12_bounds`,
  `eq_4_31_linear`.
* **Benchmark model** (§4.4): `euler_ch`, `euler_ch_unique`, `euler_residual_zero_iff`,
  `table_4_1_ratios`, `table_4_1_percent`, `table_4_1_grid_label`.
* **Time to build** (§4.5): `ttb_discount`, `ttb_scaling`, `eq_4_35a`, `eq_4_35b`, `eq_4_35e`,
  `eq_4_36`, `eq_4_37`, `ttb_ik`, `ttb_kL`, `ttb_L`.
* **Monopolistic competition** (§4.6.1, A.7): `eq_4_38`, `eq_4_40`, `eq_4_39_41`, `appx_7_foc`,
  `markup_optimal`, `eq_4_45`, `eq_4_52`, `eq_4_49_kappa`, `eq_4_50`, `nk_ac_eq_mc`, `eq_4_53`,
  `eq_4_60a`, `eq_4_60b`, `nk_labour_supply`, `nk_resource`, `eq_4_61a`–`eq_4_61i`,
  `eq_4_62ab`–`eq_4_62h`, the corrected comparative statics (`eq_4_62h_antitone`,
  `nk_mpk_strictMono`, `nk_mpl_strictAnti`) and neutrality (`nk_neutrality`).
* **Price staggering** (§4.6.2, A.8): `appx_8_2`, `eq_4_63`, `eq_4_65_term`, `eq_4_66a`–`eq_4_66f`,
  `appx_8_printed_false`, `eq_4_68ab`, `eq_4_68c`, `loglin_two`, `appx_8_4b`–`appx_8_4d`,
  `appx_8_pc`, `appx_8_nkpc`.
* **Wage staggering** (§4.6.3–4.6.4, A.9): `eq_4_70`, `eq_4_71_term`, `eq_4_72a`, `appx_9_xi1`,
  `appx_9_xi2`, `union_real_profit`, `wage_discount_corrected`, `eq_4_72d`–`eq_4_72f`, `eq_4_74`,
  `eq_4_74c`.
* **Real frictions** (§4.6.5): `eq_4_77a`–`eq_4_77d`, `eq_4_77b_printed_false`, `eq_4_78a`,
  `eq_4_78b`, `eq_4_78p`, `eq_4_78x`, `eq_4_78x_printed_false`, `eq_4_78q_printed_false`,
  `nk_full_ss_q`, `nk_full_ss_u`, `nk_full_ss_L`, `nk_full_omega2`.
* **Problems 4.1–4.4**: `problem_4_1_*`, `problem_4_2_*`, `problem_4_3_*`, `problem_4_4_*`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Moments](HMPerturbationApplications/Moments.lean) | 16 | (4.1)–(4.11): VAR form, Lyapunov equation, autocovariances, unconditional means (HM §4.2.1–4.2.2, pp. 156–159) |
| [Pruning](HMPerturbationApplications/Pruning.lean) | 12 | (4.24a)–(4.24f): mean-square stability of the pruned systems, footnotes 8–9 (HM §4.2.4, pp. 166–169) |
| [Spectrum](HMPerturbationApplications/Spectrum.lean) | 19 | (4.12)–(4.23): spectra, filters, (4.19), HP gain, inverse DFT (HM §4.2.3, pp. 159–165) |
| [Ramsey](HMPerturbationApplications/Ramsey.lean) | 23 | Figure 4.1: the third-order Ramsey policy, `K₂`, convergence and divergence (HM §4.2.4, pp. 166–167) |
| [Consistency](HMPerturbationApplications/Consistency.lean) | 9 | (4.25)–(4.27): bias of averaged short-sample covariances, grand means (HM §4.2.4, pp. 169–171) |
| [Trends](HMPerturbationApplications/Trends.lean) | 10 | (4.28)–(4.31): trends, HP cycles, impulse responses with growth (HM §4.2.4, §4.3, pp. 172–176) |
| [Benchmark](HMPerturbationApplications/Benchmark.lean) | 6 | Euler-equation residuals, Table 4.1 (HM §4.4, pp. 176–181) |
| [TimeToBuild](HMPerturbationApplications/TimeToBuild.lean) | 13 | (4.32)–(4.37): the time-to-build model (HM §4.5, pp. 181–186) |
| [NKFlex](HMPerturbationApplications/NKFlex.lean) | 31 | (4.38)–(4.62), A.7: the monopolistically competitive economy (HM §4.6.1, pp. 186–199, 217–218) |
| [NKPrices](HMPerturbationApplications/NKPrices.lean) | 23 | (4.63)–(4.68), A.8: price staggering and the hybrid NKPC (HM §4.6.2, pp. 199–201, 219–222) |
| [NKWages](HMPerturbationApplications/NKWages.lean) | 13 | (4.69)–(4.74), A.9: wage staggering (HM §4.6.3–4.6.4, pp. 202–206, 223–224) |
| [NKFull](HMPerturbationApplications/NKFull.lean) | 15 | (4.75)–(4.78): habits, adjustment costs, utilisation (HM §4.6.5, pp. 206–213) |
| [Problems](HMPerturbationApplications/Problems.lean) | 13 | Problems 4.1–4.4 (HM pp. 225–230) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
