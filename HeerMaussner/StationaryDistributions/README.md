# Heer and Maußner Chapter 8: Computation of Stationary Distributions, in Lean

This is the `HeerMaussner/StationaryDistributions` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 8 of Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling:
Computational Methods and Applications*, 3rd edition (Springer, 2024), cited by the printed pages
(413–484), including the analytic parts of Problems 8.1–8.7. Run the commands below from this
directory. [Return to the library index](../../README.md).

Chapter 8 opens Part II with heterogeneous-agent economies: easy aggregation in a
García-Peñalosa–Turnovsky economy and Gorman preferences; the stationary equilibrium of an
Aiyagari economy with unemployment risk and four ways of computing its invariant distribution;
Huggett's risk-free-rate economy; and the Heer–Trede model of the income distribution. The chapter
has no numbered theorems; the formalisation proves the aggregation results (common growth of
consumption and leisure, aggregate laws (8.12)–(8.15) free of the distribution), the
intertemporal budget and the optimality of the Gorman consumption rules for log and CRRA utility,
Walras' law in all three economies, the distribution operators as maps on grids (the generalised
inverse of a monotone policy in (8.42), the exact cell integrals (8.43)–(8.44), Young's lottery as
a mean-preserving stochastic matrix with a stationary density), the injectivity of the moment map
of the exponential family, and — correcting the book's p. 445 — that `β(1 + r) < 1` in every
stationary equilibrium with finitely supported distribution and income risk. Sixteen printed
errors are recorded, including the "always larger" interest-rate statement and the reported
`β(1 + (1 − τ)r) = 1.000016`, the consumption `C = 0.4134`, the re-employment probability of
(8.60), the wage Gini `0.254`, a Table 8.2 price, and the seigniorage timing of Problem 8.7, as
recorded in [corrections](docs/corrections.md). Simulation numbers, tables, timings and figures
are listed as not formalised in the [source map](docs/source-map.md). The project depends on
`HMDifferenceEquations`, `HMNonlinearEquations`, Miao's `IncompleteMarkets` (and, through it,
`MarkovProcesses`) and `Extensions/StationaryDistributions`. The library contains
**140 theorems**.

* **Easy aggregation** (§8.2.1): the FOCs as derivatives (`eq_8_4a`, `eq_8_4b`), (8.5)
  (`eq_8_5`), the Euler equation (`eq_8_4c_euler`), common growth (8.6)–(8.7) (`eq_8_6`,
  `eq_8_6_common`, `eq_8_7`, `labour_growth_not_common`), aggregation (8.12)–(8.15) with
  heterogeneous productivities (`eq_8_12`, `eq_8_13`, `eq_8_14`, `eq_8_15_leisure`, `eq_8_15`),
  the steady state and (8.17) (`gp_steady_beta`, `gp_steady_capital`, `gp_steady_gamma`,
  `eq_8_17`, `eq_8_17_antitone`), the Gini (8.16) (`weightedGini`, `eq_8_16_equal_weights`,
  `gp_three_types`), footnote 1 (`fn1_jensen`).
* **Gorman preferences** (§8.2.2): (8.18)–(8.19) (`eq_8_18_pv`, `eq_8_19`), FOC sufficiency
  (`gorman_foc_sufficient`), log utility (8.23)–(8.25) (`eq_8_24`, `eq_8_25_budget`,
  `eq_8_25_optimal`), CRRA (`crra_tangent`, `gorman_crra_foc`, `gorman_crra_budget`,
  `gorman_crra_optimal`), aggregation (8.26) (`eq_8_26`, `gorman_mean_wealth`).
* **The stationary interest rate** (pp. 445, 463): stationarity in test-function form
  (`IsStationaryFin`, `stationaryFin_closed`), `βR ≤ 1` (`stationary_beta_R_le_one`) and
  `βR < 1` (`stationary_beta_R_lt_one`, `stationary_beta_R_instance`).
* **Example 8.4.1** (§8.3–8.4): employment (8.39)–(8.41) (`eq_8_41_stationary`,
  `eq_8_41_converges`, `eq_8_39_employment`, `fn22_duration`), Walras (8.37) (`eq_8_37_walras`),
  Algorithm 8.4.1 (`alg_8_4_1_step7`, `damped_fixed_iff`, `alg_8_4_1_initial_K`,
  `alg_8_4_1_initial_value`), the rate (`example_8_4_1_beta_R_lt_one`,
  `example_8_4_1_printed_rate`).
* **Distribution function** (§8.4.1): the generalised inverse and (8.42) (`invIdx_filter`,
  `eq_8_42_inverse`, `eq_8_42`, `eq_8_42_mass`, `invIdx_eq_zero`, `invIdx_eq_top`), (8.43)–(8.44)
  (`eq_8_43_mass`, `eq_8_43`, `eq_8_44`).
* **Density function** (§8.4.2): the lottery (`exists_cell`, `lottery_sum_one`, `lottery_mean`,
  `lottery_cell_indep`), Algorithm 8.4.3 (`lotteryKernel_stochastic`, `alg_8_4_3_mass`,
  `alg_8_4_3_mean`, `alg_8_4_3_exists_stationary`, `alg_8_4_3_converges`).
* **Exponential family** (§8.4.4): Gibbs (`gibbs_le`, `gibbs_eq`), moments determine the
  distribution and the coefficients (`expFamily_moments_inj`, `expFamily_coeff_inj`,
  `moments_determine_coefficients`), (8.46a) diverges (`eq_8_46a_divergent`).
* **The risk-free rate** (§8.5): (8.49) (`eq_8_49_budget`), Walras (8.51)
  (`eq_8_51a_of_8_51b`), `r < (1 − β)/β` (`huggett_rate_lt_time_preference`), credit-limit
  comparative statics (`huggett_rate_mono_limit`), the secant update (8.53) (`eq_8_53`,
  `eq_8_53_converges`), calibration and Table 8.2 (`huggett_calibration`, `table_8_2_prices`).
* **Income distribution** (§8.6): mobility matrices (`eq_8_54_diagonal`, `eq_8_55_diagonal`),
  (8.59)–(8.60) (`eq_8_59_mean`, `eq_8_60_row_sums`, `eq_8_60_reentry`, `eq_8_60_unemployment`,
  `eq_8_60_printed_ergodic`), Ginis (`productivity_gini_values`), (8.64)–(8.65)
  (`eq_8_65`, `eq_8_65_solution`, `eq_8_65_unique`, `eq_8_65_corner`), balanced growth
  (`balanced_growth_eta_one`), Walras (8.71) (`eq_8_71_walras`), monotone value function
  (`value_monotone_in_k`).
* **Problems**: 8.1 (`problem_8_1_steady_state`), 8.4 (`problem_8_4_rate_mono`), 8.6
  (`problem_8_6_labour`), 8.7 (`SidrauskiSteadyState`, `problem_8_7_exists`,
  `problem_8_7_superneutral`, `problem_8_7_printed_timing`, `problem_8_7_resource`).

All names are in the namespace `HM.StationaryDistributions`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [EasyAggregation](HMStationaryDistributions/EasyAggregation.lean) | 29 | FOCs, common growth, aggregation (8.4)–(8.17), Gini (8.16), footnote 1 (HM §8.1–8.2.1, pp. 413–425) |
| [Gorman](HMStationaryDistributions/Gorman.lean) | 18 | Intertemporal budget, log and CRRA Gorman rules, (8.18)–(8.26) (HM §8.2.2, pp. 425–429) |
| [PrecautionaryRate](HMStationaryDistributions/PrecautionaryRate.lean) | 5 | Stationarity on a finite support, `β(1 + r) < 1` (HM pp. 445, 463) |
| [HeterogeneousModel](HMStationaryDistributions/HeterogeneousModel.lean) | 14 | Example 8.4.1: employment, Walras (8.37), Algorithm 8.4.1 (HM §8.3–8.4, pp. 429–449) |
| [CDFIteration](HMStationaryDistributions/CDFIteration.lean) | 14 | Algorithm 8.4.2: generalised inverse, (8.42)–(8.44) (HM §8.4.1, pp. 442–449) |
| [Lottery](HMStationaryDistributions/Lottery.lean) | 13 | Algorithm 8.4.3: the lottery kernel and its stationary density (HM §8.4.2, pp. 449–451) |
| [ExponentialFamily](HMStationaryDistributions/ExponentialFamily.lean) | 10 | Algorithm 8.4.5: moments determine the coefficients, (8.45)–(8.46) (HM §8.4.4, pp. 453–456) |
| [Huggett](HMStationaryDistributions/Huggett.lean) | 10 | The risk-free rate, (8.49)–(8.53), Table 8.2 (HM §8.5, pp. 456–463) |
| [IncomeDistribution](HMStationaryDistributions/IncomeDistribution.lean) | 20 | Mobility, (8.54)–(8.72), the Heer–Trede model (HM §8.6, pp. 463–480) |
| [Problems](HMStationaryDistributions/Problems.lean) | 7 | Problems 8.1, 8.4, 8.6, 8.7 (HM pp. 481–484) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
