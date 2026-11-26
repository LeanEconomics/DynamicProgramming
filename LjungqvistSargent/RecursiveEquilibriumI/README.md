# Ljungqvist and Sargent Chapter 7: Recursive Competitive Equilibrium I, in Lean

This is the `LjungqvistSargent/RecursiveEquilibriumI` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 7 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), printed pp. 225–248. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 7 introduces recursive competitive (rational expectations) equilibrium and Markov perfect
equilibrium in linear quadratic settings. The library solves the adjustment-cost firm's problem in
closed form and proves, for its unbounded quadratic returns, that the Euler equation with the
transversality condition is sufficient and necessary, that the policy's value satisfies the
Bellman equation and the Benveniste–Scheinkman formula, that the equilibrium law of motion exists,
is unique among stable laws and coincides with the planner's optimal law, and that the operator
`M` is not a contraction (with a two-cycle example). It formalises Prescott and Mehra's general
equilibrium definition, the time-to-build and occupational-choice models, Markov perfect
equilibrium of a duopoly, and linear quadratic dynamic games as coupled Riccati recursions solved
with Miao's finite-horizon regulator (`EconomicDynamics/LinearQuadratic`). The analytic parts of
Exercises 7.1–7.7 are included, among them a closed-form quasi-hyperbolic equilibrium and an
equilibrium-search RCE. Printed errors in (7.4.5), (7.5.11), the skilled/unskilled labels and
Exercise 7.6(b) are corrected with Lean counterexamples; all departures are in
[corrections](docs/corrections.md), and every book item is in the [source map](docs/source-map.md).
The library contains **155 theorems**.

* **Euler equations with unbounded returns** (§7.2): finite-horizon bound, transversality,
  sufficiency and necessity (`qa_bound`, `qa_tvc`, `qa_sufficient`, `qa_euler_necessary`),
  polynomial growth bounds, and the Bellman equation of a Markov policy (`qa_bellman`).
* **The competitive firm** (§7.2): the policy `h(y, Y) = y + κ₀ − κ₂Y` (`firmH`), (7.2.5)–(7.2.8)
  (`eq_7_2_5`, `eq_7_2_6`, `eq_7_2_7`, `eq_7_2_8`, `firm_envelope`, `firm_optimal`).
* **Rational expectations equilibrium** (§7.2): (7.2.10) and `M` (`eq_7_2_10`, `mapM`), the
  definition and its characterisation (`IsRCE`, `rce_of_fixed`, `rce_fixed_point`, `ree_iff`,
  `ree_exists_unique`, `rce_exists`, `ree_steady_state`), non-contraction and divergence
  (`ree_not_contraction`, `ree_iteration_diverges`), footnote 5 (`footnote_7_5`).
* **The planning problem** (§7.2.1): (7.2.11)–(7.2.16) (`eq_7_2_11`, `eq_7_2_13`, `eq_7_2_14`,
  `eq_7_2_15`, `eq_7_2_16`, `planner_value`), equal Euler equations (`planner_firm_euler`) and
  planner law = equilibrium law (`planner_iff_ree`).
* **General RCE** (§7.3): (7.3.1)–(7.3.6) and the definition (`RCEModel`, `RCEModel.IsRCE`), with
  the §7.2 industry as an instance (`firmModel_isRCE`, `firmModel_rce_exists`, `rce_G_outcome`).
* **Time to build** (§7.4): stocks with lags (`stock`, `ttbStock`, `eq_7_4_1`, `eq_7_4_1_theta`),
  the corrected (7.4.5) (`eq_7_4_5`, `eq_7_4_5_printed_false`, `eq_7_4_5_coeff`), marginal values
  (`ttb_pv_perturb`, `eq_7_4_5_deriv`) and the first-order conditions (`eq_7_4_3`, `eq_7_4_6`).
* **Occupational choice** (§7.5): present values by the Neumann series (`eq_7_5_pv_unskilled`,
  `eq_7_5_pv_skilled`), the firm's static problem (`eq_7_5_8`), the family's first-order condition
  and the corrected (7.5.11) (`eq_7_5_foc`, `eq_7_5_11`, `eq_7_5_11_printed_false`).
* **Markov perfect equilibrium** (§7.6): (7.6.3)–(7.6.7) (`eq_7_6_3`, `IsMPE`, `mpe_euler`,
  `mpe_iff_fixed`, `mpe_instance`).
* **Linear quadratic games** (§7.7): best responses are regulators (`LQGame.lq_best1`,
  `LQGame.lq_best2`), (7.7.4)–(7.7.7) (`LQGame.eq_7_7_4`–`LQGame.eq_7_7_7`), coupled recursions
  give an MPE (`LQGame.lq_mpe`, `LQGame.lq_mpe_exists_B2_zero`), the linear system
  (`eq_7_7_linear`).
* **Exercises 7.1–7.7**: `exercise_7_1_a`–`exercise_7_1_e`, `exercise_7_2_def`,
  `exercise_7_2_a`, `exercise_7_2_b`, `exercise_7_3_a`–`exercise_7_3_c`, `exercise_7_4_a`,
  `exercise_7_4_c`, `exercise_7_5_a`, `exercise_7_5_b`, `exercise_7_6_b`, `exercise_7_6_b_sum`,
  `exercise_7_6_b_printed_false`, `exercise_7_6_delta_one`, `exercise_7_6_log`,
  `exercise_7_6_c`, `exercise_7_6_c_attain`, `exercise_7_7_a`–`exercise_7_7_d`,
  `exercise_7_7_law`.

All names are in the namespace `LS.RecursiveEquilibriumI`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [QuadraticAdjustment](LSRecursiveEquilibriumI/QuadraticAdjustment.lean) | 23 | Euler equation and transversality with unbounded quadratic returns; Bellman equation of a policy (LS §7.2, pp. 226–230) |
| [FirmProblem](LSRecursiveEquilibriumI/FirmProblem.lean) | 19 | (7.2.1)–(7.2.9): the firm's closed-form policy, Bellman, envelope, Euler, transversality (LS §7.2, pp. 226–228) |
| [REE](LSRecursiveEquilibriumI/REE.lean) | 17 | (7.2.10), `M`, recursive competitive equilibrium, uniqueness, divergence of iterations (LS §7.2, p. 228) |
| [Planner](LSRecursiveEquilibriumI/Planner.lean) | 16 | (7.2.11)–(7.2.16): the planning problem and its equilibrium law (LS §7.2.1, pp. 229–230) |
| [GeneralRCE](LSRecursiveEquilibriumI/GeneralRCE.lean) | 3 | (7.3.1)–(7.3.6): the general definition and the §7.2 instance (LS §7.3, pp. 231–232) |
| [TimeToBuild](LSRecursiveEquilibriumI/TimeToBuild.lean) | 15 | (7.4.1)–(7.4.6): schooling with time to build (LS §7.4, pp. 232–234) |
| [OccupationalChoice](LSRecursiveEquilibriumI/OccupationalChoice.lean) | 8 | (7.5.1)–(7.5.11): present values and occupational choice (LS §7.5, pp. 234–238) |
| [MarkovPerfect](LSRecursiveEquilibriumI/MarkovPerfect.lean) | 4 | (7.6.1)–(7.6.7): Markov perfect equilibrium of a duopoly (LS §7.6, pp. 238–239) |
| [LQGame](LSRecursiveEquilibriumI/LQGame.lean) | 15 | (7.7.1)–(7.7.7): linear quadratic games and stacked Riccati equations (LS §7.7, pp. 240–242) |
| [Exercises](LSRecursiveEquilibriumI/Exercises.lean) | 35 | Exercises 7.1–7.7 (LS pp. 244–248) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
