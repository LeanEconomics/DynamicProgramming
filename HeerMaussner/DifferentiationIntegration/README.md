# Heer and Maußner Chapter 14: Differentiation and Integration, in Lean

This is the `HeerMaussner/DifferentiationIntegration` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 14 of Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling:
Computational Methods and Applications*, 3rd edition (Springer, 2024), cited by the printed pages.
Run the commands below from this directory. [Return to the library index](../../README.md).

Chapter 14 collects the numerical derivatives and integrals that the model chapters use: finite
differences and Richardson extrapolation, the central-difference Jacobian and Hessian, Newton–Cotes
and Gaussian quadrature, the change of variables, Gauss–Chebyshev and Gauss–Hermite rules, the
Golub–Welsch construction of nodes and weights, and Stroud's monomial rules on the cube and for
Gaussian expectations. The theorems behind the methods are proved: the error orders of all
difference formulas and the optimal steps, Richardson's order gain by induction over the table, the
four-point mixed-partial formula with Young's theorem, Newton–Cotes exactness via Lagrange
interpolation, the existence of Gaussian rules for a general positive weight (real simple zeros of
the orthogonal polynomial, positive weights, exactness to degree `2m − 1` and no further), Hermite
interpolation and the general Gaussian remainder with the Gauss–Chebyshev and Gauss–Hermite
constants, Golub–Welsch (nodes are exactly the eigenvalues of the Jacobi matrix, weights from its
eigenvectors), the standardisation (14.29) of a Gaussian expectation, and the degrees of all six
monomial rules through a fully symmetric rule calculus. The chapter has no Problems. Eleven printed
errors are corrected, with Lean counterexamples to the round-off bound, the four-point formula
(14.14), the prefactor of (14.22), the Gaussian density (14.27), `var(x) := E(xxᵀ)`, the node of
(14.38) and the weight of (14.41), as recorded in [corrections](docs/corrections.md); the
[source map](docs/source-map.md) lists every item. The project depends on Heer–Maußner
`FunctionApproximation` and, through it, Miao's `NumericalMethods`. The library contains
**153 theorems**.

* **Finite differences** (§14.2.1): (14.1)–(14.5) (`eq_14_2`, `fd_backward_error`, `eq_14_4_bound`,
  `eq_14_5_bound`, `eq_14_5_bound_C4`), round-off and the steps (14.6)–(14.7)
  (`fd_roundoff_bound`, `eq_14_6`, `eq_14_7_bound`, `eq_14_7`, `eq_14_7_printed`), the Jacobian
  and Hessian diagonal (`eq_14_9`, `eq_14_10`, `eq_14_11`).
* **Richardson** (§14.2.1): (14.8) (`eq_14_8`, `eq_14_8_coeffs`) and Algorithm 14.2.1
  (`algorithm_14_2_1_table`, `algorithm_14_2_1`).
* **Mixed partials** (§14.2.2): (14.12)–(14.14) (`eq_14_12`, `eq_14_13`, `eq_14_14`,
  `eq_14_14_order`, `eq_14_14_printed_counterexample`).
* **Newton–Cotes** (§14.3.1): (14.15)–(14.18) (`eq_14_15`, `eq_14_16`, `eq_14_16_error`,
  `eq_14_17`, `simpson_weights`, `eq_14_18`, `eq_14_18_cubic`).
* **Gaussian quadrature** (§14.3.2): general theory (`gq_roots`, `gq_exact_of_roots`,
  `gq_weight_pos`, `gq_exists`, `gq_not_exact`) and the remainder (`gr_hermite_exists`,
  `gr_hermite_error`, `gr_remainder`).
* **Gauss–Chebyshev** (§14.3.2): Theorem 14.3.1 (`theorem_14_3_1`, `eq_13_32_gauss`,
  `theorem_14_3_1_remainder`), Lobatto (14.20) (`eq_14_20`, `eq_14_20_exact`), (14.21)–(14.23)
  (`eq_14_21`, `gcv_interval`, `eq_14_22`, `eq_14_22_printed`, `eq_14_23`).
* **Monomial rules on the cube** (§14.3.3): the symmetric-rule calculus (`ms_rule_odd`,
  `ms_even_classify`, `ms_exact3`, `ms_exact5`), (14.25)–(14.26) (`eq_14_25`, `eq_14_26`).
* **Gaussian expectations** (§14.4.1): (14.27)–(14.29) (`eq_14_27_mass`, `eq_14_27_printed`,
  `eq_14_28_standardise`, `eq_14_29`).
* **Gauss–Hermite** (§14.4.2): existence and (14.30)–(14.31) (`gh_exists`, `eq_14_30`,
  `eq_14_31`, `gh_second_moment`), Golub–Welsch and (14.32) (`gw_eigen_of_root`,
  `gw_root_of_eigen`, `gw_weight`, `eq_14_32`, `eq_14_32_nodes_weights`), (14.33) (`eq_14_33`).
* **Monomial rules for expectations** (§14.4.3): (14.34)–(14.41) (`eq_14_34` … `eq_14_37`,
  `eq_14_38`, `eq_14_38_card`, `eq_14_38_printed_counterexample`, `eq_14_39`, `eq_14_40`,
  `eq_14_41`, `eq_14_41_printed_counterexample`).

All names are in the namespace `HM.DifferentiationIntegration`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [FiniteDifferences](HMDifferentiationIntegration/FiniteDifferences.lean) | 24 | (14.1)–(14.7), (14.9)–(14.11) (HM §14.2.1–14.2.2, pp. 792–796) |
| [Richardson](HMDifferentiationIntegration/Richardson.lean) | 4 | (14.8), Algorithm 14.2.1 (HM §14.2.1, pp. 794–795) |
| [MixedPartial](HMDifferentiationIntegration/MixedPartial.lean) | 8 | (14.12)–(14.14) (HM §14.2.2, pp. 796–797) |
| [NewtonCotes](HMDifferentiationIntegration/NewtonCotes.lean) | 9 | (14.15)–(14.18) (HM §14.3.1, pp. 798–799) |
| [GaussQuadrature](HMDifferentiationIntegration/GaussQuadrature.lean) | 9 | Gaussian rules for a general weight (HM §14.3.2, p. 799) |
| [GaussRemainder](HMDifferentiationIntegration/GaussRemainder.lean) | 6 | Hermite interpolation, the Gaussian remainder (HM pp. 800, 805) |
| [GaussChebyshev](HMDifferentiationIntegration/GaussChebyshev.lean) | 10 | Theorem 14.3.1, remainder, (14.20) (HM §14.3.2, pp. 799–800) |
| [ChangeOfVariables](HMDifferentiationIntegration/ChangeOfVariables.lean) | 6 | (14.21)–(14.23) (HM §14.3.2, pp. 800–801) |
| [MonomialRules](HMDifferentiationIntegration/MonomialRules.lean) | 18 | (14.24), fully symmetric rules (HM §14.3.3, §14.4.3) |
| [MonomialCube](HMDifferentiationIntegration/MonomialCube.lean) | 7 | (14.25)–(14.26) (HM §14.3.3, pp. 801–803) |
| [GaussianExpectation](HMDifferentiationIntegration/GaussianExpectation.lean) | 6 | (14.27)–(14.29) (HM §14.4.1, pp. 803–804) |
| [GaussHermite](HMDifferentiationIntegration/GaussHermite.lean) | 12 | (14.30)–(14.31), (14.33) (HM §14.4.2, pp. 804–806) |
| [MonomialGauss](HMDifferentiationIntegration/MonomialGauss.lean) | 12 | Gaussian moments, (14.34)–(14.37) (HM §14.4.3, p. 807) |
| [MonomialGaussFive](HMDifferentiationIntegration/MonomialGaussFive.lean) | 7 | (14.38)–(14.41) (HM §14.4.3, pp. 807–809) |
| [GolubWelsch](HMDifferentiationIntegration/GolubWelsch.lean) | 15 | Golub–Welsch, (14.32) (HM §14.4.2, pp. 805–806) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
