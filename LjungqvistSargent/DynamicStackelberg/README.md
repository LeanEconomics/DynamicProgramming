# Ljungqvist and Sargent Chapter 19: Dynamic Stackelberg Problems, in Lean

This is the `LjungqvistSargent/DynamicStackelberg` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 19 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), printed pp. 839–855. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 19 solves the linear quadratic Stackelberg problem, in which a leader faces followers
whose forward-looking Euler equations are constraints, by "dynamic programming squared": a
Riccati equation for the state augmented with the followers' jump variables, then the choice of
the initial jump variable. The library proves the model's block structure, the forward solution
(19.2.7) under Condition A, the two Bellman subproblems (19.4.1)–(19.4.11), that the recursive
plan solves the Stackelberg problem, the precise form of time inconsistency
(`μ_{xt} = 0` iff the continuation is a Stackelberg plan), the link between the stable closed loop
and the forward solution, the large-firm/competitive-fringe example (19.5.1)–(19.5.9) with an
explicit forward solution for the fringe, and the analytic parts of Exercises 19.1–19.3, including
a proof that the Cagan plan of Exercise 19.1 is time inconsistent and the existence of a Markov
perfect equilibrium in Exercise 19.2. It imports Miao's Chapter 9 (`EconomicDynamics/LinearQuadratic`)
and Ljungqvist and Sargent's Chapter 5 (`LjungqvistSargent/LinearQuadraticDP`). Footnote 6 is
false as printed and is corrected with a Lean counterexample; all departures are in
[corrections](docs/corrections.md), and every book item is in the
[source map](docs/source-map.md). The library contains **87 theorems**.

* **The model** (§19.2): the block form of (19.2.3) (`eq_19_2_3`, `model_lhs_det`,
  `model_lhs_isUnit`), (19.2.4) (`eq_19_2_4`) and the followers' block (19.2.6) (`eq_19_2_6`).
* **Solving forward** (§19.2): the forward solution for a decaying operator (`fwd_partial`,
  `fwd_hasSum`, `fwd_unique`, `fwd_sol_eq`), Condition A (`fwd_matrix_decay`), (19.2.7)
  (`eq_19_2_7`, `eq_19_2_7_unique`, `eq_19_2_7_exists`), footnote 6 false and corrected
  (`footnote_19_6_exists`, `footnote_19_6_false`, `footnote_19_6_corrected`).
* **Subproblem 1** (§19.4.2): completing the square (`eq_19_4_3`), the Riccati equation
  (`eq_19_4_5`) and the gain (`eq_19_4_7`), with no sign condition on `R`; the value of the
  regulator (`stack_value`, `stack_closed_loop_stable`).
* **Subproblem 2** (§19.4.3): (19.4.8)–(19.4.11) (`eq_19_4_8`, `eq_19_4_9_variation`,
  `eq_19_4_9`, `eq_19_4_2_value`, `eq_19_4_10`, `eq_19_4_11`), `P ≻ 0` and `P₂₂ ≻ 0`
  (`stack_P_posDef`, `stack_P22_posDef`).
* **The Stackelberg plan and time inconsistency** (§19.3, §19.4.4–19.4.5): optimality of the
  recursive plan (`stackelberg_plan`), time inconsistency (`time_inconsistency`), shadow prices
  (`stack_costate`, `stack_costate_path`, `footnote_19_9_zero`), and the closed loop's
  followers' variables as the forward sum (`stack_forward`).
* **The competitive fringe** (§19.5): the fringe's first-order condition (`fringe_deriv`,
  `eq_19_5_4`, `eq_19_5_4_max`), (19.5.5) (`eq_19_5_5`), the transition law (`eq_19_5_6`,
  `eq_19_5_6_row`, `eq_19_5_7`), the return (`eq_19_5_9`, `fringe_R_not_posSemidef`), and the
  fringe's forward solution (`fringe_lambda_exists`, `fringe_lambda_unique`,
  `fringe_root_reciprocal`, `fringe_forward`).
* **Exercises**: Cagan money demand (`exercise_19_1_a`, `exercise_19_1_a_forward`,
  `exercise_19_1_b`, `exercise_19_1_c`, `exercise_19_1_c_loss`, `exercise_19_1_stabilizable`,
  `exercise_19_1_e`, `exercise_19_1_f`, `exercise_19_1_forward`), Markov perfect policy makers
  (`exercise_19_2_a`, `exercise_19_2_b`, `exercise_19_2_c_price`, `exercise_19_2_c`,
  `exercise_19_2_d`, `exercise_19_2_f`), duopoly (`exercise_19_3_a`, `exercise_19_3_a_max`,
  `exercise_19_3_b`, `exercise_19_3_c`).

All names are in the namespace `LS.DynamicStackelberg`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Model](LSDynamicStackelberg/Model.lean) | 5 | (19.2.3)–(19.2.6): the block model and the followers' equations (LS §19.2, pp. 840–842) |
| [Forward](LSDynamicStackelberg/Forward.lean) | 21 | Condition A, the forward solution (19.2.7), footnote 6 (LS §19.2, p. 842) |
| [Recursive](LSDynamicStackelberg/Recursive.lean) | 24 | (19.4.1)–(19.4.11), the Stackelberg plan, time inconsistency, shadow prices (LS §19.3–19.4, pp. 843–846) |
| [Fringe](LSDynamicStackelberg/Fringe.lean) | 16 | (19.5.1)–(19.5.9), the fringe's forward solution (LS §19.5, pp. 847–851) |
| [Exercises](LSDynamicStackelberg/Exercises.lean) | 21 | Exercises 19.1–19.3 (LS pp. 852–855) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
