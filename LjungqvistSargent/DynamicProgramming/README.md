# Ljungqvist and Sargent Chapter 3: Dynamic Programming, in Lean

This is the `LjungqvistSargent/DynamicProgramming` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 3 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 3 introduces the Bellman equation, three ways of solving it, the Benveniste–Scheinkman
formula and Euler equations, works the Brock–Mirman log/Cobb–Douglas example by hand, and extends
the ideas to i.i.d. shocks. It has no numbered theorems and cites Stokey, Lucas and Prescott for
its four "findings". Here the findings are proved by importing SLP. The first-order and envelope
conditions are proved on normed spaces, with stochastic versions that pass the derivative under
the expectation. Every printed formula of the Brock–Mirman example is proved as printed. A
verification theorem then shows the guessed function is the value of the sequence problem, since
uniqueness of the Bellman solution is not available for log returns. Exercise 3.1 is solved in
full. Policy iteration reaches `h₁ = αβ` in one step from any `h₀`, and `αβ` is optimal against
all feasible random plans. No printed formula is wrong. Four imprecise claims are corrected, with
Lean counterexamples to two of them: a compact constraint set cannot cover all of `ℝ`, and
concave returns do not give a strictly concave value function. See
[corrections](docs/corrections.md). The project depends on LS `FunctionalAnalysis`, SLP
`DeterministicDP` and `StochasticDP`, `Extensions/PolicyIterationNewton` and HM `BasicModels`.
The library contains **61 theorems**.

* **The four findings** (§3.1): unique bounded continuous solution, strictly concave, equal to
  the sequence value, reached by value iteration at rate `βⁿ`, with a unique continuous policy
  (`findings_1_2_3`, `eq_3_1_2_optimal`). Differentiability of `V` (`finding_4`), and the
  counterexamples `finding_1_counterexample` and `graph_not_compact`.
* **First-order and envelope conditions** (pp. 107–108): (3.1.7)–(3.1.9) (`eq_3_1_7`,
  `eq_3_1_8`, `eq_3_1_9`), and Benveniste–Scheinkman without a differentiable policy
  (`eq_3_1_9_fermat`, `eq_3_1_9_concave`).
* **Howard's algorithm and footnote 6** (§3.1.1): the policy value as a discounted sum,
  monotone improvement and convergence (`howard_algorithm`); Newton's method (`fn_6_newton`) and
  the corrected rates (`fn_6_rates`).
* **Brock–Mirman** (§3.1.2): the key maximisation (`bm_log_max`), value iteration with `v₁`, `v₂`
  and the limits (`bm_vfi_step`, `bm_v1`, `bm_v2`, `bm_policy_limit`, `bm_value_limit`), guess and
  verify (`eq_3_1_12`, `eq_3_1_13`, `eq_3_1_14`, `eq_3_1_12_bellman`, `bmF_hasSum`), capital
  convergence (`bm_capital`), and optimality against all feasible plans (`bm_pathwise_bound`,
  `bm_optimal`).
* **Euler equations** (§3.1.3–3.1.4): `euler_3_1_3`, (3.1.16) (`eq_3_1_16`), the first-order
  condition (`eq_3_1_15_foc`), (3.1.17) (`eq_3_1_17`, `eq_3_1_17_ratio`), and the Brock–Mirman
  instance (`eq_3_1_17_brock_mirman`).
* **Stochastic problems** (§3.2): (3.2.3)–(3.2.4) (`eq_3_2_4`), the first-order and envelope
  conditions under `E` (`sto_foc`, `sto_envelope`), Benveniste–Scheinkman (`sto_bs`), the
  stochastic Euler equation (`sto_euler`) and its log instance (`sto_euler_log`).
* **Exercise 3.1**: the value of a proportional policy (`exercise_3_1_a`, `exercise_3_1_a_kθ`),
  `E J₀` (`exercise_3_1_b`), the one-step improvement to `αβ` (`exercise_3_1_c`), convergence
  (`exercise_3_1_d`), and optimality (`exercise_3_1_e`, `exercise_3_1_f`).

All names are in the namespace `LS.DynamicProgramming`. See the [source map](docs/source-map.md)
and the [corrections](docs/corrections.md).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Bellman](LSDynamicProgramming/Bellman.lean) | 18 | Findings 1–4, (3.1.7)–(3.1.9), Howard's algorithm, fn. 6, Euler equations (3.1.15)–(3.1.17) (LS §3.1, pp. 105–112) |
| [BrockMirman](LSDynamicProgramming/BrockMirman.lean) | 28 | Value iteration, guess and verify (3.1.12)–(3.1.14), capital dynamics, optimality (LS §3.1.2, pp. 109–110) |
| [Stochastic](LSDynamicProgramming/Stochastic.lean) | 6 | (3.2.3)–(3.2.4), stochastic first-order, envelope and Euler conditions (LS §3.2, pp. 112–113) |
| [Exercises](LSDynamicProgramming/Exercises.lean) | 9 | Exercise 3.1: Howard's algorithm in the stochastic Brock–Mirman model (LS p. 114) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
