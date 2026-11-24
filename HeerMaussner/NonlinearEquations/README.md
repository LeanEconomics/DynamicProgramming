# Heer and Maußner Chapter 15: Nonlinear Equations and Optimization, in Lean

This is the `HeerMaussner/NonlinearEquations` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 15 of Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling:
Computational Methods and Applications*, 3rd edition (Springer, 2024), cited by the printed pages
(811–846). Run the commands below from this directory. [Return to the library index](../../README.md).

Chapter 15 is the book's toolbox for solving nonlinear equations and optimisation problems:
stopping criteria and rates of convergence, bisection, Newton–Raphson and the secant method,
Gauss–Seidel iteration, Newton's method for systems and its convergence theorem (Theorem 15.3.1),
Broyden's secant update, line search and the dogleg trust region, golden-section search,
Gauss–Newton, Newton's method for minimisation and the BFGS update, and genetic algorithms. The
formalisation proves the mathematics behind each method: Theorem 15.3.1 (local quadratic
convergence of multivariate Newton, not in Mathlib), local convergence of the secant method and of
Gauss–Seidel under Carnahan's condition, the uniqueness and Frobenius minimality of Broyden's
update with its `n(n − 1)`-dimensional secant space, Sherman–Morrison and (15.17), the line-search
formulas (15.18)–(15.22) with termination of Algorithm 15.3.3, the Cauchy and dogleg steps,
golden-section search as a convergent bracketing scheme, the Gauss–Newton descent property, the
BFGS secant and positive-definiteness properties with the inverse update (15.31), and the
elementary properties of the genetic operators. Broyden and BFGS superlinear convergence and
line-search global convergence are listed as beyond the text and deferred in the
[source map](docs/source-map.md). Fifteen printed errors are corrected, with Lean counterexamples
for the rate definition (15.3), the example after (15.8), bisection uniqueness for merely monotone
functions, the backtracking step on the boundary, `λ₂ = 1/[2(1 − α)]`, the polynomial-Lipschitz
argument, the second-order conditions, sigma scaling and the linear-crossover child, as recorded in
[corrections](docs/corrections.md). The chapter has no end-of-chapter Problems. The project depends
on AKMM's `ComputationalTools`. The library contains **124 theorems**.

* **Stopping criteria** (§15.1–15.2): roots minimise `∑fᵢ²` (`root_minimises_sumsq`), rates of
  convergence (`ConvergesAtRate`, `rate_one_tendsto`, `quadratic_superlinear`,
  `superlinear_rate_one`, `rate_two_printed_counterexample`), (15.4) (`eq_15_4_example`), the
  stopping rule (15.7) (`eq_15_7`, `eq_15_7_contracting`), scale behaviour of (15.8)–(15.9)
  (`eq_15_8_scale_f`, `eq_15_8_example`, `eq_15_9_invariant`).
* **Single equations** (§15.3.1): bisection uniqueness (`bisection_unique_root`,
  `bisection_monotone_counterexample`), Algorithm 15.3.1 (`algorithm_15_3_1_converges`,
  `algorithm_15_3_1_terminates`), (15.10) (`eq_15_10`, `eq_15_10_converges`), (15.11)
  (`eq_15_11`, `eq_15_11_secant_line`) and secant convergence (`secant_step_bound`,
  `eq_15_11_converges`).
* **Gauss–Seidel** (§15.3.2): Carnahan's condition makes `x − f(x)` a sup-norm contraction
  (`carnahan_lipschitz`), the univariate equations are solvable (`gs_univariate_exists`), and both
  sweeps converge to `x*` (`gauss_seidel_converges_exact`, `gauss_seidel_converges_fixed`).
* **Newton for systems** (§15.3.2): (15.13) (`eq_15_13`), the Taylor bound
  (`newton_taylor_remainder`), **Theorem 15.3.1** (`theorem_15_3_1`), Algorithm 15.3.2
  (`algorithm_15_3_2_backtrack`, `algorithm_15_3_2_backtrack_boundary`).
* **Broyden** (§15.3.2): (15.14)–(15.16) (`eq_15_14`, `eq_15_15`, `eq_15_16_unique`), Frobenius
  minimality (`broyden_frobenius_min`), the `n(n − 1)`-dimensional secant space
  (`broyden_secant_dim`), Sherman–Morrison and (15.17) (`sherman_morrison`, `eq_15_17`).
* **Line search** (§15.3.2): (15.18) (`eq_15_18`), Newton descent (`newton_descent`), (15.19)
  (`eq_15_19_small_steps`), (15.20) (`eq_15_20_min`, `eq_15_20_half`, `eq_15_20_bound`), (15.21)–
  (15.22) (`eq_15_21_exists`, `eq_15_21_unique`, `eq_15_22`, `eq_15_22_real`), Algorithm 15.3.3
  (`algorithm_15_3_3_terminates`, `lambda_min_spec`).
* **Trust region** (§15.3.2): the Cauchy step (`cauchy_step_min`, `sd2_on_boundary`) and the
  dogleg (`dogleg_quadratic`, `dogleg_root_exists`, `dogleg_root_unique`,
  `dogleg_norm_monotone`).
* **Golden-section search** (§15.4.1): (15.23)–(15.26) (`eq_15_23`, `eq_15_26`,
  `eq_15_25_unique`, `gss_p_eq_inv_goldenRatio`, `gss_self_similar`), Algorithm 15.4.1
  (`algorithm_15_4_1_golden`, `algorithm_15_4_1_length`, `algorithm_15_4_1_bracket`,
  `algorithm_15_4_1_converges`, `algorithm_15_4_1_terminates`).
* **Gauss–Newton** (§15.4.2): the gradient and (15.28) (`gn_gradient`, `eq_15_28`), the normal
  equations (`gn_normal_equations_min`, `gn_step_exists`), descent (`gn_descent`), Algorithm
  15.4.2 (`algorithm_15_4_2_step`), and the Lipschitz correction
  (`gn_polynomial_gradient_not_lipschitz`).
* **Quasi-Newton** (§15.4.3): (15.29) (`eq_15_29_decrease`, `eq_15_29_min`,
  `eq_15_29_converges`), second-order conditions (`second_order_sufficient`,
  `second_order_nbhd_not_necessary`), BFGS (15.30) (`bfgs_secant`, `bfgs_symmetric`,
  `bfgs_posDef`) and its inverse (15.31) (`eq_15_31`).
* **Genetic algorithms** (§15.4.4): Algorithms 15.4.4–15.4.5 (`algorithm_15_4_4_prob`,
  `algorithm_15_4_5_count`), sigma scaling (`sigma_scaling_sum`, `sigma_scaling_negative`),
  crossover (`crossover_swap`, `arithmetical_crossover`, `blx_interval`, `linear_crossover`,
  `linear_crossover_printed_counterexample`), mutation (15.32)–(15.33) (`eq_15_32`, `eq_15_33`),
  elitism (`elitism_best_monotone`).

All names are in the namespace `HM.NonlinearEquations`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Stopping](HMNonlinearEquations/Stopping.lean) | 17 | Rates of convergence, (15.3)–(15.9) (HM §15.1–15.2, pp. 811–815) |
| [SingleEquations](HMNonlinearEquations/SingleEquations.lean) | 10 | Bisection, Algorithm 15.3.1, (15.10), (15.11) (HM §15.3.1, pp. 815–818) |
| [Secant](HMNonlinearEquations/Secant.lean) | 4 | Local convergence of the secant method (HM p. 818, fn. 2) |
| [GaussSeidel](HMNonlinearEquations/GaussSeidel.lean) | 8 | Gauss–Seidel under Carnahan's condition (HM §15.3.2, pp. 819–820) |
| [NewtonSystems](HMNonlinearEquations/NewtonSystems.lean) | 8 | (15.13), Theorem 15.3.1, Algorithm 15.3.2 (HM §15.3.2, pp. 819–822) |
| [Broyden](HMNonlinearEquations/Broyden.lean) | 10 | (15.14)–(15.17), Sherman–Morrison (HM §15.3.2, pp. 822–823) |
| [LineSearch](HMNonlinearEquations/LineSearch.lean) | 15 | (15.18)–(15.22), Algorithm 15.3.3 (HM §15.3.2, pp. 824–827) |
| [TrustRegion](HMNonlinearEquations/TrustRegion.lean) | 7 | Cauchy and dogleg steps (HM §15.3.2, pp. 827–828) |
| [GoldenSection](HMNonlinearEquations/GoldenSection.lean) | 12 | (15.23)–(15.26), Algorithm 15.4.1 (HM §15.4.1, pp. 829–831) |
| [GaussNewton](HMNonlinearEquations/GaussNewton.lean) | 7 | (15.27)–(15.28), Algorithm 15.4.2 (HM §15.4.2, pp. 831–834) |
| [QuasiNewton](HMNonlinearEquations/QuasiNewton.lean) | 11 | (15.29)–(15.31), second-order conditions (HM §15.4.3, pp. 835–838) |
| [Genetic](HMNonlinearEquations/Genetic.lean) | 15 | Algorithms 15.4.4–15.4.5, (15.32)–(15.33), crossover, elitism (HM §15.4.4, pp. 838–846) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
