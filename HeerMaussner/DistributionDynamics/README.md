# Heer and Maußner Chapter 9: Dynamics of the Distribution Function, in Lean

This is the `HeerMaussner/DistributionDynamics` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 9 of Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling:
Computational Methods and Applications*, 3rd edition (Springer, 2024), cited by the printed pages
(485–542), including the analytic parts of Problems 9.1–9.5. Run the commands below from this
directory. [Return to the library index](../../README.md).

Chapter 9 computes heterogeneous-agent economies outside the stationary state: transitions after a
policy change (bounded rationality with a log-linear law for capital, Algorithm 9.3.1, and
Ríos-Rull's guessed price path, Algorithm 9.3.2), aggregate risk with the Krusell–Smith algorithm
(Algorithm 9.4.1) and Den Haan's accuracy test, İmrohoroğlu's costs of business cycles and the
Castañeda–Díaz-Giménez–Ríos-Rull income distribution over the cycle. The chapter has no numbered
theorems; the formalisation proves the law of motion of a grid distribution as a push-forward, the
steady state and stability of the perceived law, the Krusell–Smith outer loop as a fixed point of
the OLS update for a fixed simulated shock path (exactness, `R² = 1`, and a fixed point that is not
exact), the contraction of the household's Bellman operator with interpolation in `K`, backward
induction and damped updating of price paths, the employment restriction (9.24) and its
calibration, a corrected four-state Krusell–Smith chain satisfying it, Den Haan's error
accumulation bound, the resource identities of the storage and intermediation economies, matrix
roots of stochastic matrices, and the history independence of employment in the Castañeda
calibration. Nineteen corrections are recorded, among them footnote 21 (the `2 × 2` block of
`Γ` sums to `2p_{ZZ′}`), the initial capital stock of p. 510, Den Haan's recursion (9.27b), the
row of the Krusell–Smith matrix summing to `1.0073`, (9.35), `π₁(ε′|ε)`, and the invariant
distribution of Problem 9.3, as recorded in [corrections](docs/corrections.md). Simulation
numbers, tables, timings and figures are listed as not formalised in the
[source map](docs/source-map.md). The project depends on `HMStationaryDistributions`,
`HMDifferenceEquations` and Miao's `IncompleteMarkets`. The library contains **108 theorems**.

* **The distribution as a state** (§9.2): the push-forward (9.5) (`dd_push`, `eq_9_5_nonneg`,
  `eq_9_5_mass`, `eq_9_5_mean`), the inverse-policy form (`eq_9_5`), footnote 4
  (`fn4_same_mean_different_next`, `fn4_affine_policy`).
* **Example 9.3.1** (§9.3): prices (`ex_9_3_1_factor_income`), the tax base
  (`ex_9_3_1_tax_base`, `ex_9_3_1_tax_rates_differ`), the budget (`p492_tax_closed_form`,
  `p492_tax_unit_interval`, `p492_b_printed`), the initial value (`p494_initial_value`), labour
  supply (9.14) (`eq_9_14_foc`, `eq_9_14_labour_supply`, `eq_9_14_labour_wealth`).
* **The perceived law** (§9.3.1, §9.4.2): (9.12) (`eq_9_12_fixed_point`, `fn11_intercept`,
  `eq_9_12_iterate`, `eq_9_12_converges_iff`, `fn11_stability_printed`, `p499_sensitivity`), the
  Krusell–Smith update (`alg_9_3_1_consistent_of_exact`, `alg_9_4_1_consistent_of_exact`,
  `alg_9_3_1_fixed_point_instance`, `ks_fixed_point_not_exact`), Den Haan's test (9.27)
  (`dh_tilde`, `eq_9_27a`, `eq_9_27b`, `eq_9_27_one_step`, `eq_9_27b_printed_index`,
  `eq_9_27b_printed_lhs`, `dh_error_bound`, `dh_error_le`, `dh_bound_saturates`).
* **The household problem** (9.11): `pb_T`, `pb_T_dist_le`, `pb_T_contracting`,
  `pb_vfi_converges`, interpolation in `K` (`pb_interpKernel_nonneg`, `pb_interpKernel_sum`,
  `alg_9_3_1_step4_contraction`).
* **Guessing the price path** (§9.3.2): backward induction (9.19) (`eq_9_19`,
  `alg_9_3_2_step4_unique`, `alg_9_3_2_stationary`), forward simulation (`alg_9_3_2_step5`),
  damping (`p503_damped_fixed_iff`, `ps_damp_dist_le`, `ps_damp_converges`, `ps_damping_example`).
* **Aggregate risk** (§9.4): prices (`eq_9_21_factor_income`), footnote 21 (`fn21_row`,
  `fn21_block_sum`, `fn21_printed`), (9.24) (`eq_9_24_mass`, `eq_9_24_path`), calibration
  (`ks_calib_gb`, `ks_calib_bg`, `ks_calib_feasible`, `ks_good_row_printed`, `ks_ug`,
  `ks_ug_printed`, `ks_ub`, `eq_9_28_duration`, `ks_chain_stochastic`, `ks_chain_restriction`),
  p. 510 (`p510_initial_K_printed`, `p510_initial_K_values`).
* **Applications** (§9.5): (9.35)–(9.36) (`eq_9_35_printed`, `eq_9_35_corrected`,
  `eq_9_36_stochastic`, `eq_9_36_stationary`, `eq_9_36_durations`), resource identities
  (`p522_mean_income`, `p524_budget_mean`, `p522_storage_consumption`, `p524_resource_identity`,
  `p524_numbers`, `p522_stationary_mean`), consumption equivalents (`ce_homogeneous`,
  `ce_formula`), matrix roots (`eq_9_47_root_pow`, `eq_9_47_root_rowsum`, `fn44_root_negative`,
  `fn44_clipped_not_root`), the Castañeda calibration (`castaneda_within`, `castaneda_gb`,
  `castaneda_bg`, `castaneda_employment_constant`, `p532_duration`, `p533_pi1_printed`,
  `eq_9_46_row_sums`, `p534_euler_printed`).
* **Problems**: 9.1 (`problem_9_1_3_labour`), 9.2 (`problem_9_2_2_variance`,
  `problem_9_2_2_tauchen`, `problem_9_2_2_rouwenhorst`), 9.3 (`problem_9_3_stationary`,
  `problem_9_3_printed_not_stationary`, `problem_9_3_family`, `problem_9_3_corrected`), 9.4
  (`problem_9_4_crra`, `problem_9_4_ce_nonneg`, `problem_9_4_perfect_insurance`), 9.5
  (`problem_9_5_printed`, `problem_9_5_recursion`, `problem_9_5_not_function_of_Z`).

All names are in the namespace `HM.DistributionDynamics`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Motivation](HMDistributionDynamics/Motivation.lean) | 6 | The law of motion (9.5) of a grid distribution, (9.3), footnote 4 (HM §9.2, pp. 486–489) |
| [TransitionModel](HMDistributionDynamics/TransitionModel.lean) | 10 | Example 9.3.1: prices, tax base, budget, initial value, labour supply (9.14) (HM §9.3, pp. 489–500) |
| [LogLinearLaw](HMDistributionDynamics/LogLinearLaw.lean) | 18 | (9.12), the Krusell–Smith update, Den Haan's test (9.27) (HM §9.3.1, §9.4.2, pp. 490–515) |
| [PerceivedBellman](HMDistributionDynamics/PerceivedBellman.lean) | 7 | (9.11) with interpolation in `K` as a contraction (HM pp. 491–495, 508–509) |
| [PriceShooting](HMDistributionDynamics/PriceShooting.lean) | 9 | Algorithm 9.3.2: backward induction (9.19), simulation, damping (HM §9.3.2, pp. 500–505) |
| [AggregateRisk](HMDistributionDynamics/AggregateRisk.lean) | 18 | Example 9.4.1, footnote 21, (9.24), the Krusell–Smith calibration (HM §9.4, pp. 505–517) |
| [Applications](HMDistributionDynamics/Applications.lean) | 26 | İmrohoroğlu (9.35)–(9.38), resource identities, matrix roots, Castañeda et al. (HM §9.5, pp. 517–540) |
| [Problems](HMDistributionDynamics/Problems.lean) | 14 | Problems 9.1–9.5 (HM pp. 541–542) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
