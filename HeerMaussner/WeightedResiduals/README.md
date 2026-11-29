# Heer and Maußner Chapter 5: Weighted Residuals Methods, in Lean

This is the `HeerMaussner/WeightedResiduals` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 5 of Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling:
Computational Methods and Applications*, 3rd edition (Springer, 2024), cited by the printed pages
(231–310). Run the commands below from this directory. [Return to the library index](../../README.md).

Chapter 5 presents projection (weighted residuals) methods: the residual function of a model
reduced to one policy function, the weighted space `L²_w`, least squares, Galerkin and collocation,
Chebyshev bases and Gauss–Chebyshev evaluation of the Galerkin integrals, and applications to the
deterministic growth model, the benchmark business cycle model, the search and matching model and
a sequence of rare-disaster asset-pricing models with Epstein–Zin preferences and adjustment costs.
The formalisation proves the framework in `L²(µ)` ((5.3)–(5.6), the projection, least-squares,
Galerkin and collocation conditions), the illustration `x' + x = 0`, the basis counts, the exactness
of (5.18), the matrix form of the Galerkin conditions with the fixed-point form of p. 271, the
reductions, residuals and steady states of every model, the Nash wage and the stationary search
equilibrium with the existence and uniqueness of the calibrated matching elasticity, the
Epstein–Zin algebra (5.47)–(5.55), Jermann's adjustment costs (5.62)–(5.67) with the inverse
function, the lognormal disaster size and the disaster chains, and the analytic parts of
Problems 5.1–5.4. Twenty-four printed errors are recorded, with Lean counterexamples to the hours
equation of p. 249, (5.15), the double discounting in (5.30), (5.31d), (5.32g), the disaster
residual of p. 282, the riskless-rate argument of p. 284, the weights of (5.60) and of p. 301, the
monomial node count, Table 5.5, and Problems 5.2 and 5.4, as recorded in
[corrections](docs/corrections.md); the [source map](docs/source-map.md) lists every item. The
project depends on Heer–Maußner `FunctionApproximation` and `DifferentiationIntegration` and on
Miao's `SearchAndMatching` (and, through them, `NumericalMethods`). The library contains
**131 theorems**.

* **Framework** (§5.1–5.2.3): least squares as projection (`fw_ols_projection`), (5.3)–(5.6)
  (`eq_5_3`, `fw_norm_eq_zero_iff`, `eq_5_4`, `eq_5_4_density`, `fw_residual_bound`, `eq_5_5`,
  `eq_5_6`, `eq_5_6_L2`), projection, least squares, Galerkin, collocation
  (`fw_projection_iff`, `fw_least_squares_foc`, `eq_5_10`, `eq_5_11`).
* **Illustration** (§5.2.5): (5.13)–(5.14), the collocation solution `(−5/7, 1/7)`, the finite
  element recursion and footnote 7 (`eq_5_13`, `ill_collocation_unique`, `eq_5_14`,
  `ill_fe_closed`, `ill_cubic_unique`).
* **Bases and integration** (§5.3.2, §5.3.4): tensor and complete counts, (5.16), the Jacobian,
  (5.18) (`bs_tensor_card`, `bs_complete_card`, `bs_complete_23_card`, `eq_5_16`, `bs_jacobian`,
  `eq_5_18`, `bs_node_counts`).
* **Galerkin matrices** (§5.5, §5.6.3): (5.24)–(5.25), discrete orthogonality, the fixed-point
  form (`eq_5_24`, `eq_5_25`, `gm_orthogonality`, `gm_galerkin_fixed_point`).
* **Residuals and growth** (§5.2.1, §5.3.3, §5.4): (5.1) reduction, conditional expectation,
  Gauss–Hermite, (5.15) corrected, steady state, (5.21), EER, the hours equation corrected
  (`eq_5_1_reduction`, `res_condexp_minimises`, `res_gauss_hermite`, `eq_5_15_same_zeros`,
  `eq_5_15_printed_counterexample`, `dg_steady_state`, `eq_5_21`, `dg_eer_residual`,
  `res_hours_printed_counterexample`, `rbc_hours_at_most_one`).
* **Search and matching** (§5.6): the matching function, unique `τ`, resource constraint, (5.30)
  corrected, Nash wage (5.31g), stationary system (5.32) (`sm_match_le_min`,
  `sm_tau_existsUnique`, `sm_calibration`, `eq_5_31d_printed_counterexample`, `eq_5_30`,
  `eq_5_31i`, `eq_5_31g`, `eq_5_32`, `eq_5_32g_printed`).
* **Disaster risk** (§5.7.1–5.7.2): Table 5.5, (5.38), (5.39), the residual and the riskless rate
  (`dis_table_5_5`, `eq_5_38`, `eq_5_39b`, `eq_5_39c`, `eq_5_39de`, `dis_residual_printed`,
  `eq_5_45`, `dis_riskless_deterministic`, `dis_riskless_numbers`).
* **Generalized expected utility** (§5.7.3): (5.48a), (5.50)–(5.55), the weights of (5.60)
  (`eq_5_48a`, `eq_5_51`, `ez_chi_values`, `eq_5_50`, `eq_5_53`, `eq_5_54_factor`, `eq_5_55`,
  `ez_weights_printed`).
* **Adjustment costs** (§5.7.4): (5.62)–(5.67) and the stationary solution (`eq_5_63`,
  `adj_strictMono`, `adj_inv_deriv`, `eq_5_64`, `eq_5_66`, `eq_5_67`, `adj_steady_state`).
* **Extensions** (§5.7.5–5.7.6): (5.69), (5.75), (5.77), the weights and node counts
  (`eq_5_69`, `dx_expected_size`, `eq_5_75_stationary`, `eq_5_75_iid_iff`, `eq_5_77`,
  `dx_weights_printed`, `dx_monomial_count`).
* **Problems** 5.1–5.4 (`problem_5_1_residual_iff`, `problem_5_2_1`, `problem_5_2_2`,
  `problem_5_2_2_printed`, `problem_5_2_3`, `problem_5_3_foc`, `problem_5_3_unique`,
  `problem_5_3_price`, `problem_5_4_2`, `problem_5_4_3_wage`, `problem_5_4_3_bracket`,
  `problem_5_4_phi_printed`).

All names are in the namespace `HM.WeightedResiduals`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Framework](HMWeightedResiduals/Framework.lean) | 13 | `L²_w`, (5.3)–(5.6), projection, least squares, Galerkin, collocation (HM §5.1–5.2.3, pp. 231–240) |
| [Illustration](HMWeightedResiduals/Illustration.lean) | 9 | `x' + x = 0`: (5.13)–(5.14), collocation and finite elements (HM §5.2.5, pp. 241–243) |
| [Bases](HMWeightedResiduals/Bases.lean) | 11 | Tensor and complete bases, (5.16), the Jacobian, (5.18) (HM §5.3.2, §5.3.4, pp. 246–255) |
| [GalerkinMatrix](HMWeightedResiduals/GalerkinMatrix.lean) | 4 | (5.24)–(5.25) and the Galerkin fixed point (HM §5.5, §5.6.3, pp. 261–272) |
| [Residuals](HMWeightedResiduals/Residuals.lean) | 11 | Conditional expectations, (5.15), the growth model (5.20)–(5.21), EER (HM §5.2.1, §5.3.3, §5.4, pp. 234–260) |
| [RBCReduction](HMWeightedResiduals/RBCReduction.lean) | 5 | (5.1)–(5.2): the benchmark model reduced to hours (HM §5.2.1, §5.3.3, pp. 232–249) |
| [SearchMatching](HMWeightedResiduals/SearchMatching.lean) | 15 | The search and matching model (5.26)–(5.32) (HM §5.6, pp. 264–272) |
| [Disaster](HMWeightedResiduals/Disaster.lean) | 13 | Disaster risk (5.34)–(5.46), Table 5.5 (HM §5.7.1–5.7.2, pp. 275–285) |
| [EpsteinZin](HMWeightedResiduals/EpsteinZin.lean) | 12 | Generalized expected utility (5.47)–(5.60) (HM §5.7.3, pp. 285–291) |
| [AdjustmentCosts](HMWeightedResiduals/AdjustmentCosts.lean) | 10 | Jermann's adjustment costs (5.61)–(5.67) (HM §5.7.4, pp. 291–294) |
| [DisasterExtensions](HMWeightedResiduals/DisasterExtensions.lean) | 11 | Variable size, conditional and time-varying probability (5.68)–(5.78) (HM §5.7.5–5.7.6, pp. 294–304) |
| [Problems](HMWeightedResiduals/Problems.lean) | 17 | Problems 5.1–5.4 (HM pp. 305–310) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
