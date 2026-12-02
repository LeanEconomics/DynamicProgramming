# Pissarides Chapter 3: Long-Run Equilibrium and Balanced Growth, in Lean

This is the `Pissarides/BalancedGrowth` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 3 of Christopher A. Pissarides, *Equilibrium Unemployment Theory*, 2nd edition (MIT Press,
2000), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 3 rederives the job creation condition from a large firm with linear,
tightness-dependent costs of adjusting employment, makes imputed unemployment income
proportional to permanent income so that wages are proportional to productivity, and studies
growth: disembodied progress with an exogenous interest rate (the capitalization effect), an
endogenous interest rate with a constant saving rate or Ramsey consumers, and embodied progress
with creative job destruction. The large firm's balanced-growth path is proved optimal by a
Mangasarian argument for its two-state, linear-control problem. All the chapter's derivations
and claims are proved, with equilibrium existence and uniqueness, comparative statics by
comparing equilibria, and derivative formulas along differentiable solution paths. Seven
printed errors are corrected, each with a theorem refuting the printed form, including an explicit
equilibrium path (built with the inverse function theorem) on which the printed sign formula
(3.36) is wrong. Narrative and the literature notes are listed as not formalised in the
[source map](docs/source-map.md); errors, imprecise claims and formalisation choices are in
[corrections](docs/corrections.md). The project depends on Chapter 1 (`LaborMarket`), Miao's
`SearchAndMatching`, and AKMM's `ContinuousTime` (with Solow1956's neoclassical growth model).
The library contains **114 theorems**.

* **Large firms** (§3.1): the hiring cost (`eq_3_1_cost`, `largefirm_cost_mono`), the Euler
  conditions and the steady state (3.3)–(3.8) (`eq_3_3_6`, `largefirm_costate`, `eq_3_7`,
  `eq_3_8`), constant returns (3.9)–(3.11) (`eq_3_9_11`, `largefirm_F1_ratio`,
  `largefirm_same_ratio`), (3.12)–(3.14) (`eq_3_12_13`, `eq_3_14`), and optimality
  (`largefirm_mangasarian`, `largefirm_optimal_growth`, `largefirm_cd_support`,
  `largefirm_optimal_cd`).
* **Unemployment income** (§3.2): (3.15)–(3.21) corrected (`eq_3_16_17`, `eq_3_18`,
  `eq_3_18_assets`, `eq_3_19_20`, `eq_3_21`, with `eq_3_18_printed_false`,
  `eq_3_20_printed_false`, `eq_3_21_printed_false`), the job creation residual (`income_jc`,
  `income_jc_eq_gap`, `income_jc_strictAnti`, `income_jc_unique`, `income_jc_exists`),
  tightness independent of productivity (`income_theta_indep_p`, `income_system`,
  `income_zeta_p`), and the effects of `ζ` and of nonhuman wealth (`income_wage_factor_mono`,
  `income_statics_zeta`, `income_nonhuman_wealth`).
* **The capitalization effect** (§3.3): (3.22)–(3.27) (`eq_3_22`, `eq_3_24`,
  `eq_3_24_printed_iff`, `eq_3_25_26`, `eq_3_27`, `eq_3_27_printed_false`), the balanced path
  (`capitalization_balanced_path`, `capitalization_z_growth`, `capitalization_existsUnique`),
  `θ` rising with `g` (`capitalization_theta_g`), and the role of `r − g`
  (`capitalization_r_minus_g`, `capitalization_r_minus_g_counterexample`).
* **Constant saving rate** (§3.4): (3.28)–(3.32) (`eq_3_28`, `eq_3_29`, `eq_3_30`,
  `eq_3_31_32`), the KE and JC curves (`solow_KE_range`, `solow_KE_strictAnti`,
  `solow_KE_slope`, `solow_KE_two_roots`, `solow_KE_stability`, `solow_mpl_strictMono`,
  `solow_JC_slope`, `solow_unique`), the classical case (3.33)–(3.35) (`eq_3_33`, `eq_3_34`,
  `eq_3_35`, `solow_classical_instance`, `solow_classical_exceeds_unity`,
  `solow_classical_theta`), and the sign of the growth effect (3.36)–(3.37) (`eq_3_36_linear`,
  `solow_cramer`, `solow_corrected_form`, `eq_3_36`, `eq_3_36_printed`,
  `solow_growth_lowers_theta`, `solow_positive_effect`, `eq_3_37`, `solow_plausible_values`,
  `solow_plausible_range`, `solow_plausible_negative`, `solowcex_root`, `solowcex_derivs`,
  `eq_3_36_printed_counterexample`).
* **Ramsey consumers** (§3.4): (3.38)–(3.41) (`eq_3_38_39`, `ramsey_dr_dg`, `eq_3_40`,
  `ramsey_existsUnique`, `ramsey_gamma_ge_one`, `eq_3_41`, `ramsey_instance`,
  `eq_3_41_printed_false`, `ramsey_gamma_threshold`).
* **Creative job destruction** (§3.5): values and wages (3.42)–(3.49) (`eq_3_47_gains`,
  `eq_3_48`, `eq_3_48_printed_false`, `eq_3_49`, `creative_wages`), the optimal life
  (3.50)–(3.52) (`creative_value`, `eq_3_50_solves`, `eq_3_50_integrate`, `eq_3_51`, `eq_3_52`,
  `creative_life_mono`), job creation (3.53)–(3.57) (`eq_3_53`, `creative_J0`, `eq_3_54`,
  `eq_3_54_printed_false`, `eq_3_55`, `creative_J0_max`, `creative_envelope`,
  `creative_J0_anti`, `creative_L`, `eq_3_56_57`, `creative_L_lt`, `creative_L_mono`),
  equilibrium (`creative_exists`, `creative_unique`, `creative_statics_g`), and flows and
  unemployment (3.58)–(3.60) (`creative_survival`, `eq_3_58_59`, `eq_3_60`,
  `creative_steady_flows`, `creative_unemployment`).

All names are in the namespace `Pissarides.BalancedGrowth`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [LargeFirm](PISBalancedGrowth/LargeFirm.lean) | 17 | (3.1)–(3.14), (3.24): the large firm, Euler conditions, Mangasarian sufficiency (Pissarides §3.1, pp. 68–70, and p. 75) |
| [UnemploymentIncome](PISBalancedGrowth/UnemploymentIncome.lean) | 18 | (3.15)–(3.21): imputed income, wages proportional to productivity (Pissarides §3.2, pp. 70–74) |
| [Capitalization](PISBalancedGrowth/Capitalization.lean) | 10 | (3.22)–(3.27): disembodied growth, the capitalization effect (Pissarides §3.3, pp. 75–77) |
| [SolowClosure](PISBalancedGrowth/SolowClosure.lean) | 18 | (3.28)–(3.35): constant saving rate, KE and JC, the classical case (Pissarides §3.4, pp. 77–80) |
| [SolowSign](PISBalancedGrowth/SolowSign.lean) | 11 | (3.36)–(3.37): the sign of the growth effect (Pissarides §3.4, pp. 80–81) |
| [SolowCounterexample](PISBalancedGrowth/SolowCounterexample.lean) | 3 | A differentiable equilibrium path refuting the printed (3.36) (Pissarides §3.4, p. 80) |
| [RamseyClosure](PISBalancedGrowth/RamseyClosure.lean) | 9 | (3.38)–(3.41): Ramsey consumers (Pissarides §3.4, pp. 81–82) |
| [CreativeValues](PISBalancedGrowth/CreativeValues.lean) | 10 | (3.42)–(3.52): vintage values, wages, the optimal life of a job (Pissarides §3.5, pp. 82–86) |
| [CreativeEquilibrium](PISBalancedGrowth/CreativeEquilibrium.lean) | 18 | (3.53)–(3.60): job creation, equilibrium, flows, unemployment (Pissarides §3.5, pp. 86–89) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
