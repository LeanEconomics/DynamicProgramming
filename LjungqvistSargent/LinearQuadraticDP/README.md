# Ljungqvist and Sargent Chapter 5: Linear Quadratic Dynamic Programming, in Lean

This is the `LjungqvistSargent/LinearQuadraticDP` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 5 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), printed pp. 129–155. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 5 studies the optimal linear regulator: the Bellman equation with a quadratic value
function and the algebraic Riccati equation, value-function and policy iteration, discounting,
the stochastic regulator and certainty equivalence, shadow prices and stability, the Lagrangian
formulation with its symplectic matrix and the invariant-subspace formula `P = V₂₁V₁₁⁻¹`, and the
Kalman filter as the dual problem. The library proves every numbered equation and claim of the
text, the convergence of LQ policy iteration and the identification of the stable invariant
subspace of `M` with the graph of the stabilising Riccati solution (beyond the text, decision 5),
Appendix A, and the analytic parts of Exercises 5.1–5.14, including a complete analysis of the
dynamic Laffer curve of Exercise 5.7. It imports Miao's Chapter 9 (`EconomicDynamics/LinearQuadratic`),
Ljungqvist and Sargent's Chapter 2 (`LjungqvistSargent/TimeSeries`) and Heer and Maußner's linear
algebra and Sylvester equations. Printed errors are corrected with Lean counterexamples: the
recursion for `W_{12,t}` on p. 140, the last factor of (5.6.3b) and the Hall–Friedman condition of
Exercise 5.9; all departures are in [corrections](docs/corrections.md), and every book item is in
the [source map](docs/source-map.md). The library contains **131 theorems**.

* **The regulator** (§5.2–§5.2.2): the Riccati operator and gain as Miao's `T` and `F`
  (`ric`, `gainF`, `reg_T_eq`, `reg_F_eq`); the Bellman equation (5.2.2)–(5.2.6) (`eq_5_2_2`,
  `eq_5_2_3`, `eq_5_2_6`); convergence of the Riccati iteration (5.2.7)/(5.2.9) (`eq_5_2_7`,
  `eq_5_2_7_detectable`, `eq_5_2_9`, `footnote_5_2`); removing the discount
  (`eq_5_2_9_scaling`, `reg_discount_rescale`); optimality of `u = −Fx` (`reg_optimal`).
* **Policy iteration** (§5.2.3): the series and Lyapunov equation (5.2.10) (`pval`,
  `pval_hasSum`, `eq_5_2_10`, `eq_5_2_10_value`), the improvement step (5.2.11) (`eq_5_2_11`) and
  convergence (`policy_iteration`, `pi_converges`).
* **The stochastic regulator** (§5.3): (5.3.4)–(5.3.6) (`eq_5_3_4`, `eq_5_3_6`,
  `eq_5_3_expectation`, `eq_5_3_trace`) and certainty equivalence
  (`certainty_equivalence_5_3`).
* **Shadow prices and stability** (§5.4): (5.4.1) (`eq_5_4_1`, `eq_5_4_1_variation`), the closed
  loop and eigenvalues (`stab_closed_loop`, `stab_eigen_stable_iff`), Propositions 1–2 and
  assumption A.2 (`proposition_5_1`, `proposition_5_1_closed_loop`, `assumption_A2`,
  `proposition_5_2`), stabilizability and the stability theorem (`definition_5_4_stabilizable`,
  `theorem_5_4`).
* **The Lagrangian formulation** (§5.5): (5.5.2)–(5.5.4) (`eq_5_5_2`, `eq_5_5_3_system`,
  `eq_5_5_4`), symplecticity and reciprocal eigenvalues (`eq_5_5_5`, `eq_5_5_6`,
  `symp_reciprocal`, `eq_5_5_reciprocal`), the powers (5.5.8)–(5.5.9) with the corrected
  recursion (`eq_5_5_8`, `eq_5_5_9`, `eq_5_5_9_printed_false`), and `P = V₂₁V₁₁⁻¹` with the
  stable subspace as the graph of `P` (`lag_stable_graph`, `eq_5_5_12_identity`, `lag_M_graph`,
  `eq_5_5_13`, `lag_example`).
* **The Kalman filter** (§5.6): (5.6.2)–(5.6.5) (`eq_5_6_2`, `eq_5_6_3a`, `eq_5_6_3b`,
  `eq_5_6_3b_printed_false`, `eq_5_6_4`, `eq_5_6_innov`, `eq_5_6_5`) and the duality with the
  regulator (`kalman_dual`, `kalman_dual_iterate`).
* **Appendix A**: gradients and matrix derivatives (`appA_grad_quad`, `appA_hessian`,
  `appA_deriv_A`, `appA_deriv_B`), the discrete Sylvester and Lyapunov equations
  (`appA_sylvester`, `appA_lyapunov`).
* **Exercises**: the cross-term regulator (`exercise_5_1_a`, `exercise_5_1_a_riccati`), policy
  improvement (`exercise_5_2`), regulator forms of the household, firm and planning problems
  (`exercise_5_3_a`, `exercise_5_4_a`, `exercise_5_8_a`, `exercise_5_9_a`, `exercise_5_10_a`,
  `exercise_5_11_a`, `exercise_5_12_a`, `exercise_5_13_a`, `exercise_5_14_a`), forecasting
  (`exercise_5_5`), finding the state (`exercise_5_6_a`, `exercise_5_6_b`), dynamic Laffer curves
  (`exercise_5_7_b`, `exercise_5_7_c`, `exercise_5_7_d`, `exercise_5_7_e`,
  `exercise_5_7_numbers`), certainty equivalence (`exercise_5_9_b`) and the corrected
  Hall–Friedman condition (`exercise_5_9_return`).

All names are in the namespace `LS.LinearQuadraticDP`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Regulator](LSLinearQuadraticDP/Regulator.lean) | 18 | (5.2.1)–(5.2.9): Bellman, Riccati, value iteration, discounting (LS §5.2–5.2.2, pp. 130–132) |
| [PolicyIteration](LSLinearQuadraticDP/PolicyIteration.lean) | 18 | (5.2.10)–(5.2.11) and convergence of policy iteration (LS §5.2.3, p. 132) |
| [Stochastic](LSLinearQuadraticDP/Stochastic.lean) | 6 | (5.3.1)–(5.3.6), certainty equivalence (LS §5.3, pp. 133–135) |
| [Stability](LSLinearQuadraticDP/Stability.lean) | 11 | (5.4.1), stability, Propositions 1–2, the stability theorem (LS §5.4, pp. 135–137) |
| [Lagrangian](LSLinearQuadraticDP/Lagrangian.lean) | 23 | (5.5.1)–(5.5.13): `L`, `N`, `M`, symplecticity, `P = V₂₁V₁₁⁻¹` (LS §5.5, pp. 138–142) |
| [Kalman](LSLinearQuadraticDP/Kalman.lean) | 9 | (5.6.1)–(5.6.5) and duality (LS §5.6, pp. 142–143) |
| [MatrixFormulas](LSLinearQuadraticDP/MatrixFormulas.lean) | 10 | Appendix A: derivatives, Sylvester and Lyapunov equations (LS p. 144) |
| [Exercises](LSLinearQuadraticDP/Exercises.lean) | 36 | Exercises 5.1–5.14 (LS pp. 145–155) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
