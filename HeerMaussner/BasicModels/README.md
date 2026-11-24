# Heer and Maußner Chapter 1: Basic Models, in Lean

This is the `HeerMaussner/BasicModels` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 1 of Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling:
Computational Methods and Applications*, 3rd edition (Springer, 2024), cited by the printed pages
(3–78). Run the commands below from this directory. [Return to the library index](../../README.md).

Chapter 1 builds the Ramsey model step by step: the finite-horizon problem and the KKT theorem,
the infinite-horizon model with its Euler equation, transversality condition, Bellman equation and
saddle path, the models with analytical solutions, the stochastic growth model, labour supply and
the restrictions on technology and preferences that balanced growth requires, risk aversion and
Frisch elasticities, the decentralised economy, the benchmark business cycle model and Euler
equation residuals, with Appendices A.1 (value function iteration for the log model) and A.2
(balanced-growth restrictions) and all seven Problems. Twelve printed errors are corrected with
Lean counterexamples where the statement is false: the Antony–Maußner savings rate, Problem
1.4's savings rate, (1.54), (1.57b), the sign of the stationary resource constraint, the detrended
objective, the "constant elasticity" step of Appendix A.2, the shock dating in (1.66), the missing
root of (1.23), footnote 22, cross-references, and the finiteness condition of (1.8)
([corrections](docs/corrections.md)). The project uses SLP's `DeterministicApplications` (the
Bellman equation of the growth model), `Extensions/EulerTransversality` (Euler and
transversality), AKMM's `DynamicOptimization` (the log model, CRRA) and `LaborSupply` (KPR
preferences). The library contains **135 theorems**.

* **Finite horizon** (§1.2): the tangent-plane inequality (`fh_concave_le_fderiv`), Theorem 1.2.1
  "if" (`theorem_1_2_1_if`, `theorem_1_2_1_if_components`), (1.5) ⇒ (1.6) (`eq_1_6`) and
  sufficiency of (1.6) (`eq_1_6_sufficient`); the Slater direction is deferred.
* **Infinite horizon** (§1.3.1–1.3.3): (1.8) (`eq_1_8_finite`, `eq_1_8`, `eq_1_8_summable`),
  (1.10) (`eq_1_10`, `ih_capital_bounded`, `fig_1_1_converges`), (1.13) (`eq_1_13`), (1.14)
  (`eq_1_14_necessary`, `eq_1_13_eq_1_14_iff`), properties 1)–3) of the Bellman equation
  (`ih_bellman_properties`), (1.18) (`eq_1_18`, `ih_euler_from_dp`).
* **Saddle path** (§1.3.4): arrows (`sp_consumption_arrows`, `sp_capital_arrows`,
  `sp_golden_rule`), Figure 1.3 (`fig_1_3`), paths to `K̄` violate (1.14) (`sp_deriv_lt_one_at_Kbar`,
  `sp_tvc_violated`, `sp_not_optimal`).
* **Example 1.3.1 and Appendix A.1**: value function iteration from `v₀ = 0` and its limit
  (`appendix_a_1_first_step`, `appendix_a_1_step`, `appendix_a_1_policy_limit`,
  `appendix_a_1_value_limit`), undetermined coefficients (`appendix_a_1_coefficients`,
  `example_1_3_1`), (1.20) as the saddle path (`eq_1_20_saddle`), Figure 1.4 (`fig_1_4_converges`).
* **Analytical solutions** (§1.3.5): Hercowitz–Sampson (`hs_partials`, `hs_bellman`, `hs_policy`),
  Benhabib–Rustichini (`an_ces_max`, `br_bellman`), Antony–Maußner corrected (`am_bellman`,
  `am_series`, `am_printed_false`), the LQ model (`eq_1_22b`, `eq_1_23`, `lq_steady`,
  `lq_converges`).
* **Stochastic Ramsey model** (§1.4): Example 1.4.1 (`example_1_4_1`), (1.27) (`eq_1_27`),
  stochastic dynamic programming (`sto_envelope`, `sto_euler_from_dp`), Example 1.4.2
  (`example_1_4_2`, `example_1_4_2_iff`), the distribution of capital (`sto_fixed_Z_converges`,
  `sto_mean_log_capital`, `sto_mean_log_capital_lt`).
* **Growth** (§1.5.2): (1.33)–(1.38) (`eq_1_33`, `eq_1_34`, `eq_1_37_1_38`, `gr_F1_hom0`,
  `gr_F2_hom0`, `gr_gK`), (1.40)–(1.41) (`eq_1_40`, `bk_partials`, `eq_1_41_if`), (1.42)–(1.44)
  (`eq_1_42`, `eq_1_43`, `eq_1_44`), the stationary system and the detrended problem, corrected
  (`gr_steady_resource`, `gr_steady_resource_printed_false`, `gr_detrended`,
  `gr_detrended_printed_false`).
* **Appendix A.2**: technology (`eq_A_2_1`, `a2_power_of_elasticity`, `a2_elasticity_of_cauchy`,
  `a2_printed_false`, `a2_labour_augmenting`) and preferences (`eq_A_2_2`, `eq_A_2_7`,
  `eq_1_39_only_if`, `eq_1_39_if`).
* **Elasticities** (§1.5.3): risk aversion (`pr_risk_aversion`, `eq_1_45`, `fn_19`), the IES
  (`eq_1_46`, `eq_1_46_crra`), the Frisch elasticity (`eq_1_48`, `pr_frisch_pos`), the four utility
  forms (`pw_partials`, `pw_frisch_swanson`, `eq_1_49a_form`, `eq_1_49b_form`,
  `eq_1_50a_1_52a`, `eq_1_50b_1_52b`, `eq_1_49a_concave`, `ghh_partials`, `eq_1_50c`,
  `ghh_swanson`, `sep_partials`, `eq_1_50d`, `sep_swanson`).
* **Decentralised economy** (§1.5.4): (1.53) (`eq_1_53`, `dc_ratio_unique`), Euler's theorem
  (`fn_26`, `dc_profit`), (1.54) corrected (`eq_1_54_printed_false`), households
  (`dc_representative`, `eq_1_57b`, `eq_1_57b_printed_false`), (1.58) (`eq_1_58`).
* **Benchmark model and residuals** (§1.6–1.7): (1.64) (`ex_1_6_1_firm`, `eq_1_64a`, `eq_1_64b`,
  `eq_1_64cde`, `eq_1_64fg`, `eq_1_64h`), (1.65) (`eq_1_65`, `eq_1_65_unique`), the labour market
  (`bm_labour_supply`, `bm_labour_supply_slope`, `bm_labour_demand`), (1.66) (`eq_1_66`), (1.67)
  (`eq_1_67`, `eq_1_67_crra`).
* **Problems 1.1–1.7** (`problem_1_1_concave`, `problem_1_1_slater`, `problem_1_2_1`,
  `problem_1_2_2`, `problem_1_3_1`, `problem_1_3_2`, `problem_1_3_4`, `problem_1_4`,
  `problem_1_4_printed_false`, `problem_1_5`, `problem_1_6`, `problem_1_7`).

Not formalised: calibration, tables, simulations and figures (Tables 1.1–1.2, Figures 1.5,
1.7–1.9), the KKT theorem with Slater (deferred), and results the book only cites (Kamihigashi's
stochastic transversality, Boppart and Krusell's necessity theorem, Swanson's IES criterion,
Debreu's welfare theorem). See the [source map](docs/source-map.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [FiniteHorizon](HMBasicModels/FiniteHorizon.lean) | 5 | Theorem 1.2.1 ("if"), (1.5) ⇒ (1.6), sufficiency of (1.6) (HM §1.2, pp. 4–9) |
| [InfiniteHorizon](HMBasicModels/InfiniteHorizon.lean) | 12 | (1.7)–(1.18): recursive utility, boundedness, Euler, transversality, Bellman properties, envelope (HM §1.3.1–1.3.3, pp. 10–16) |
| [SaddlePath](HMBasicModels/SaddlePath.lean) | 7 | Phase diagram arrows, Figure 1.3, paths to `K̄` violate (1.14) (HM §1.3.4, pp. 17–20) |
| [LogExample](HMBasicModels/LogExample.lean) | 10 | Example 1.3.1, (1.20), Figure 1.4, Appendix A.1 (HM pp. 15, 21, 68–69) |
| [AnalyticSolutions](HMBasicModels/AnalyticSolutions.lean) | 12 | Hercowitz–Sampson, Benhabib–Rustichini, Antony–Maußner, LQ model (HM §1.3.5, pp. 21–24) |
| [Stochastic](HMBasicModels/Stochastic.lean) | 9 | Example 1.4.1, (1.27), stochastic DP, Example 1.4.2, distribution of capital (HM §1.4, pp. 25–31) |
| [Growth](HMBasicModels/Growth.lean) | 16 | (1.33)–(1.44), Boppart–Krusell, stationary system, detrended problem (HM §1.5.2, pp. 32–39) |
| [AppendixA2](HMBasicModels/AppendixA2.lean) | 9 | Restrictions on technology and preferences, (1.39) (HM App. A.2, pp. 70–74) |
| [Preferences](HMBasicModels/Preferences.lean) | 20 | Risk aversion, IES, Frisch elasticities (1.48)–(1.50), Swanson (1.51)–(1.52) (HM §1.5.3, pp. 39–43) |
| [Decentralized](HMBasicModels/Decentralized.lean) | 9 | (1.53)–(1.58), Euler's theorem (HM §1.5.4, pp. 44–47) |
| [Benchmark](HMBasicModels/Benchmark.lean) | 14 | Example 1.6.1, (1.64)–(1.67), labour market (HM §1.6–1.7, pp. 47–67) |
| [Problems](HMBasicModels/Problems.lean) | 12 | Problems 1.1–1.7 (HM pp. 75–77) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
