# Heer and Maußner Chapter 6: Simulation-Based Methods, in Lean

This is the `HeerMaussner/SimulationMethods` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 6 of Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling:
Computational Methods and Applications*, 3rd edition (Springer, 2024), cited by the printed
pages. Run the commands below from this directory. [Return to the library index](../../README.md).

Chapter 6 presents two families of methods that solve a model on or near its ergodic set: the
extended path method and generalized stochastic simulation (GSS). The chapter states no numbered
theorems; the mathematics behind the methods and the economics of the applications are
formalised. A solution of the finite-horizon Euler system with positive consumption is the unique
optimum, both with terminal capital zero (6.3) and with the stationary stock as terminal value
(6.7), the extended path's system; the extended path is certainty equivalent. The small open
economy's no-Ponzi condition is equivalent to intertemporal solvency, its scaled first-order
conditions, balanced growth path and unit root are derived. For GSS the least-squares update,
the fixed points of the damped iteration, the exact analytic solution and the law-of-large-numbers
justification of long simulations are proved. In the limited participation model the steady state,
the condition for a binding cash-in-advance constraint, non-superneutrality of money and the
well-posedness of the solution procedure are proved. Simulations, tables, figures and code are
listed as not formalised in the [source map](docs/source-map.md). Eight printed errors are
corrected, with Lean counterexamples to the AR(1) forecast, the starting-vector claim and the
budget constraint of Problem 6.2, and exact arithmetic on Table 6.4 for a misquoted ratio, as
recorded in [corrections](docs/corrections.md). The extended-path turnpike is beyond the text and
deferred. The project uses the earlier Heer–Maußner chapters `WeightedResiduals`
(adjustment costs, Gauss–Hermite residuals, basis counts), `NonlinearEquations` (genetic search)
and `DifferenceEquations` (ergodic sample moments), Miao's least-squares lemmas and
Meyn–Tweedie's `LimitTheorems` (the Harris LLN). The library contains **114 theorems**.

* **The finite-horizon Ramsey model** (§6.2.1): sufficiency and uniqueness of the Euler path
  (`fh_euler_optimal`, `fh_euler_unique`), strict concavity of CRRA utility by Bernoulli's
  inequality (`fh_crra_tangent_strict`), (6.3) and (6.7) (`eq_6_3_unique`, `eq_6_7_unique`), the
  stationary stock (6.4) (`eq_6_4`), starting values (`fh_initial_Ct_iff`,
  `fh_initial_counterexample`, `fh_small_K0_C0_neg`, `fh_small_K0_CT_neg`).
* **The extended path** (§6.2.1–6.2.3): AR(1) forecasts (`ep_ar1_iterate`, `ep_ar1_condexp`,
  `ep_printed_forecast_false`), the VAR path and certainty equivalence (`ep_var_iterate`,
  `ep_certainty_equivalence`), equation counts (`algorithm_6_2_1_count`, `eq_6_7_count`,
  `eq_6_11_count`), the reduction (6.10) → (6.11) (`eq_6_11a_iff`, `eq_6_11b_iff`).
* **The small open economy** (§6.2.4): solvency (`eq_6_14`, `eq_6_14_iff`,
  `eq_6_14_iff_expectation`), GHH first-order conditions and no income effect
  (`soe_ghh_partials`, `eq_6_19b`, `soe_hours_unique`), the scaled system (`eq_6_19a`–`eq_6_19g`),
  the calibration of `Φ` (`soe_phi_calibration`), balanced growth (`eq_6_20a`–`eq_6_20c`,
  `soe_bgp_indeterminate`), the unit root (`soe_unit_root`), the debt-elastic rate
  (`soe_debt_elastic`), the count on p. 331 (`soe_count`).
* **Generalized stochastic simulation** (§6.3.1–6.3.3): policies (6.22), simulation (6.24) and
  residuals (6.25)–(6.26) (`eq_6_24`, `gss_one_node_residual`, `eq_6_26`), the OLS update and
  damping (`eq_6_28_optimal`, `eq_6_28_normal`, `gss_exact_is_fixed_point`, `eq_6_31_fixed_iff`,
  `eq_6_31_step`), the analytic solution (`gss_analytic_solution`), counts
  (`gss_basis_counts`, `gss_net_param_count`), the law of large numbers
  (`gss_moments_in_probability`, `gss_harris_in_probability`), normalisation (`gss_normalise`),
  elitism in genetic search (`gss_genetic_elitism`), Table 6.4 (`gss_table_6_4_ratios`).
* **The limited participation model** (§6.3.4): bank and producer (`eq_6_32`, `eq_6_36`), the
  household's conditions (`eq_6_42a`, `eq_6_42b`, `eq_6_42cde`, `eq_6_42f`), the wage bill,
  cash in advance and the resource constraint (`eq_6_43`, `eq_6_44`, `eq_6_45`), the steady state
  (`eq_6_46a`–`eq_6_46e`, `lp_cia_binds_iff`, `lp_not_superneutral`), the solution procedure
  (`lp_hours_from_wagebill`, `lp_cia_solution`).
* **Problems** 6.2, 6.4, 6.5, 6.6 (analytic parts): `problem_6_2_budget`,
  `problem_6_2_budget_printed`, `problem_6_4_labour`, `problem_6_4_euler`,
  `problem_6_5_bgp_euler`, `problem_6_5_ces_homogeneous`, `problem_6_6_calibrate_a`,
  `problem_6_6_home_factor_ratio` and others.

All names are in the namespace `HM.SimulationMethods`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [FiniteHorizon](HMSimulationMethods/FiniteHorizon.lean) | 19 | (6.1)–(6.4), (6.7): the finite-horizon Ramsey model, unique optimum, starting values (HM §6.2.1, pp. 312–317) |
| [ExtendedPath](HMSimulationMethods/ExtendedPath.lean) | 11 | AR(1)/VAR forecasts, certainty equivalence, Algorithm 6.2.1 counts, (6.10)–(6.11) (HM §6.2.1–6.2.3, pp. 317–322) |
| [SmallOpenEconomy](HMSimulationMethods/SmallOpenEconomy.lean) | 24 | (6.12)–(6.20), solvency, unit root, debt-elastic rate (HM §6.2.4, pp. 323–335) |
| [GSS](HMSimulationMethods/GSS.lean) | 19 | (6.21)–(6.31), Algorithm 6.3.1, LLN, bases and networks (HM §6.3.1–6.3.3, pp. 336–349) |
| [LimitedParticipation](HMSimulationMethods/LimitedParticipation.lean) | 22 | (6.32)–(6.46), the solution procedure (HM §6.3.4, pp. 349–357) |
| [Problems](HMSimulationMethods/Problems.lean) | 19 | Problems 6.2, 6.4, 6.5, 6.6 (HM pp. 362–368) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
