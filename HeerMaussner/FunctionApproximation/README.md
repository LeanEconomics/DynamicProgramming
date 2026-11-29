# Heer and Maußner Chapter 13: Function Approximation, in Lean

This is the `HeerMaussner/FunctionApproximation` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 13 of Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling:
Computational Methods and Applications*, 3rd edition (Springer, 2024), cited by the printed pages.
Run the commands below from this directory. [Return to the library index](../../README.md).

Chapter 13 collects the tools for approximating functions that the model chapters use: function
spaces, Taylor's theorem and the implicit function theorem, Lagrange and spline interpolation,
orthogonal polynomials, Chebyshev polynomials and Chebyshev regression, and the multivariate
tensor, complete and Smolyak constructions. The theorems behind the methods are proved, among them
the interpolation-error formula (by the generalised Rolle theorem), the `n`-variable Taylor theorem
with Lagrange remainder, the three-term recurrence of any orthogonal family, the Hermite norms,
discrete orthogonality on the Gauss–Lobatto points, the exactness of Chebyshev regression in one,
two and `d` dimensions, the Chebyshev truncation bound, the stars-and-bars count of the complete
polynomials and the unique solvability of the 13 × 13 Smolyak system. The chapter has no
Problems. Twelve printed errors are corrected, with Lean counterexamples to the `L²` norm (13.4),
the linear-spline conditions, the truncation theorem "for all `f`", both Chebyshev evaluation
algorithms (13.8.2 and Clenshaw 13.8.3) and the 2-D Gram matrix index ranges, as recorded in
[corrections](docs/corrections.md). Theorem 13.7.1 (Erdős–Turán) and general Smolyak exactness are
listed as beyond the text and deferred in the [source map](docs/source-map.md). The project
depends on Miao's `NumericalMethods`. The library contains **154 theorems**.

* **Function spaces** (§13.2): the `L¹`, sup and `L²` norms (`eq_13_1_norm`, `eq_13_2`,
  `eq_13_4_norm`, `fs_l2_triangle`, `fs_cauchy_schwarz`), uniform convergence
  (`eq_13_2_uniform`), the printed (13.4) refuted (`eq_13_4_printed_counterexample`).
* **Taylor** (§13.3): Theorems 13.3.1–13.3.2 (`theorem_13_3_1`, `taylor_line`,
  `theorem_13_3_2`), the Hessian form and the quadratic and linear approximations (`eq_13_5`,
  `eq_13_6`, `eq_13_7`), the Jacobian (`eq_13_9`, `eq_13_10_entry`).
* **Implicit functions** (§13.4): Theorem 13.4.1 and (13.12) (`theorem_13_4_1`, `eq_13_12`,
  `eq_13_12_matrix`).
* **Lagrange interpolation** (§13.5): Weierstrass (`theorem_13_5_1`), Vandermonde and Lagrange
  forms (`eq_13_15`, `eq_13_17`, `eq_13_18`, `eq_13_18_eq_vandermonde`), the error formula
  (`lagrange_error`), Runge (`lagrange_equispaced_not_convergent`).
* **Splines** (§13.6): linear splines corrected and shape preserving (`spline_linear_coeffs`,
  `spline_linear_monotone`, `spline_linear_convex`), quadratic splines' one free parameter
  (`spline_quadratic_iff`, `spline_quadratic_both_ends`), cubic splines (`spline_cubic_tridiagonal`,
  `spline_cubic_clamped`, `spline_cubic_secant_hermite`, `spline_cubic_natural`,
  `spline_cubic_notAKnot`).
* **Orthogonal polynomials** (§13.7): continuous least squares (`eq_13_20`,
  `eq_13_20_orthogonal`), the three-term recurrence (`eq_13_22`, `orth_chebyshev_recurrence`),
  Hermite (`eq_13_23`, `eq_13_24`).
* **Chebyshev polynomials** (§13.8): (13.25)–(13.33) (`eq_13_25` … `eq_13_33`), regression
  (`cheb_ls_coeffs`, `eq_13_35_exact`, `eq_13_35_interp`, `eq_13_36_exact`,
  `algorithm_13_8_1_exact`, `eq_13_39`), truncation (`theorem_13_8_1`,
  `theorem_13_8_1_counterexample`), evaluation and Clenshaw corrected (`algorithm_13_8_2`,
  `algorithm_13_8_3`) with the printed versions refuted.
* **Multivariate** (§13.9.1–13.9.3): tensor and complete counts (`multi_tensor_card`,
  `multi_complete_card`, `multi_complete_card_two`), bilinear interpolation (`eq_13_42_corners`,
  `eq_13_42_coeffs`), the Gram matrix corrected (`cheb2_gram`), (13.43)–(13.45) (`eq_13_43_exact`,
  `eq_13_44`, `eq_13_45_exact`).
* **Smolyak** (§13.9.4): nested grids (`smolyak_G_nested`, `smolyak_G_card`), (13.49)
  (`eq_13_49`), the weights and the 13 terms (`eq_13_51_weights`, `eq_13_51_terms`), unique
  solvability of (13.53) (`eq_13_53_unisolvent`, `eq_13_53`).
* **Neural networks** (§13.9.5): the networks and the sigmoid (`nn_hidden_one`,
  `nn_sigmoid_deriv`, `nn_sigmoid_strictMono`).

All names are in the namespace `HM.FunctionApproximation`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [FunctionSpaces](HMFunctionApproximation/FunctionSpaces.lean) | 10 | `L¹`, sup and `L²` norms, (13.1)–(13.4) (HM §13.2, pp. 748–749) |
| [Taylor](HMFunctionApproximation/Taylor.lean) | 10 | Theorems 13.3.1–13.3.2, (13.5)–(13.10) (HM §13.3, pp. 749–752) |
| [ImplicitFunction](HMFunctionApproximation/ImplicitFunction.lean) | 3 | Theorem 13.4.1, (13.12) (HM §13.4, pp. 752–753) |
| [Lagrange](HMFunctionApproximation/Lagrange.lean) | 16 | Weierstrass, (13.14)–(13.18), the interpolation error (HM §13.5, pp. 753–758) |
| [Splines](HMFunctionApproximation/Splines.lean) | 21 | Linear, quadratic and cubic splines (HM §13.6, pp. 758–762) |
| [Orthogonal](HMFunctionApproximation/Orthogonal.lean) | 11 | Least squares, (13.19)–(13.22) (HM §13.7, pp. 762–766) |
| [Hermite](HMFunctionApproximation/Hermite.lean) | 5 | (13.23)–(13.24) (HM §13.7.4, p. 766) |
| [Chebyshev](HMFunctionApproximation/Chebyshev.lean) | 16 | (13.25)–(13.33) (HM §13.8.1–13.8.3, pp. 766–771) |
| [ChebyshevRegression](HMFunctionApproximation/ChebyshevRegression.lean) | 12 | (13.34)–(13.39), Algorithm 13.8.1, Theorem 13.8.1 (HM §13.8.4, pp. 771–774) |
| [ChebyshevEvaluation](HMFunctionApproximation/ChebyshevEvaluation.lean) | 10 | Algorithms 13.8.2–13.8.3 (HM §13.8.5, pp. 774–775) |
| [Multivariate](HMFunctionApproximation/Multivariate.lean) | 14 | (13.41)–(13.45), bilinear interpolation (HM §13.9.1–13.9.3, pp. 777–783) |
| [Smolyak](HMFunctionApproximation/Smolyak.lean) | 20 | (13.46)–(13.53) (HM §13.9.4, pp. 783–787) |
| [NeuralNetworks](HMFunctionApproximation/NeuralNetworks.lean) | 6 | Networks and the sigmoid (HM §13.9.5, pp. 788–789) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
