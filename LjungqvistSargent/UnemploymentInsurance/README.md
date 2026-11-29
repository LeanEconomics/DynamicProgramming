# Ljungqvist and Sargent Chapter 23: Optimal Unemployment Insurance, in Lean

This is the `LjungqvistSargent/UnemploymentInsurance` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 23 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 23 designs unemployment insurance when the agency cannot see search effort. For the
one-spell model of Shavell–Weiss and Hopenhayn–Nicolini the library proves the following.

* **Autarky:** the Bellman equation (23.2.3) has a unique solution, the operator is a
  `β`-contraction, and the book's iterative algorithm converges. Condition (23.2.4) is necessary
  and sufficient for optimal search.
* **Full information:** the first-order conditions (23.2.7) are derived from the Lagrangian, and
  the envelope condition is proved by reusing Miao's `ha_envelope`. Promised value, consumption
  and effort are constant over the spell.
* **The incentive problem** of §23.2.3.
* **Hidden effort:** the conditions (23.2.8) and `η > 0`. Consumption and the promised value fall
  strictly and effort rises strictly with duration.
* **Computation:** the bounds and the reduction (23.2.9)–(23.2.11), with the closed-form effort
  rule (23.2.10).

For Zhao's multiple-spell model it proves the factored transition (23.3.2)–(23.3.3), the recursive
contract (23.3.4)–(23.3.6), the first-order and envelope conditions (23.3.7)–(23.3.8), and Zhao's
three propositions:
* benefits fall over an unemployment spell;
* wages and continuation values rise with output under the monotone likelihood ratio property;
* the replacement rate is 100% with output-dependent separation and below 100% with
  effort-dependent separation.

The analytic parts of Exercises 23.2–23.6 are formalised. In Exercise 23.5(b) benefits fall at
most once, not progressively over the spell. With a tax after reemployment (23.5(e)) the tax
rises strictly with duration. In Exercise 23.6(b) the first-order approach breaks down once
effort can be observed.

The book assumes that the cost function is strictly convex and differentiable and that the
first-order approach is valid. Here these are explicit hypotheses, and closed-form instances show
that the main dynamic results' hypotheses are jointly satisfiable. Three printed errors are
corrected: `1/c_u(t+1)` for `1/u′(c_u(t+1))` (p. 1004), the duplicated label (23.3.13b), and the
swapped arguments in (23.3.7b). See [corrections](docs/corrections.md) and the
[source map](docs/source-map.md).

The project depends on Miao's `RecursiveContracts` (the envelope theorem), and Sargent–Stachurski's
`JobSearch` (Banach's theorem and the McCall reservation-wage rule).
The library contains **119 theorems**.

* **Basics** (§23.2, pp. 988–989, 994): `eq_23_2_2`, the hazard `ui_hnP` (`ui_hnP_zero`,
  `ui_hnP_mem`, `ui_hnP_strictMono`, `ui_hnP_strictConcave`, `ui_hnP_hasDerivAt`), convexity tools
  (`ui_concave_tangent`, `ui_lt_of_deriv_lt`, `ui_eq_of_deriv_eq`, `ui_lt_of_inv_deriv_lt`).
* **Autarky** (§23.2.1, p. 989): `ui_autT_contraction`, **`eq_23_2_3`**, `ui_Vaut_bounds`,
  **`eq_23_2_4`**, `ui_autarky_algorithm`.
* **Full information** (§23.2.2–§23.2.3, pp. 990–991): `eq_23_2_7a`, `eq_23_2_7b`, `eq_23_2_7c`,
  `eq_23_2_7`, `ui_envelope_min`, `ui_fi_envelope`, `ui_fi_Vu_eq_V`, **`ui_fi_constant_spell`**,
  `ui_fi_smoothing`, `ui_incentive_problem`.
* **Asymmetric information** (§23.2.4, pp. 992–993): `eq_23_2_8a`, `eq_23_2_8b`, `eq_23_2_8b_ic`,
  `eq_23_2_8c`, `eq_23_2_8`, `ui_he_envelope`, `ui_he_eta_pos`, `ui_he_Vu_lt_V`,
  **`ui_he_duration`** (instance `ui_he_instance`), `ui_he_flat_benchmark`.
* **Computation** (§23.2.6, p. 995): `ui_Vu_upper_bound`, `eq_23_2_9`, **`eq_23_2_10`**,
  `eq_23_2_11`, `eq_23_2_11_value`.
* **Zhao's model** (§23.3.1–§23.3.2, pp. 998–1001): `eq_23_3_2`, `eq_23_3_3`, `zh_Feasible`,
  `eq_23_3_6a`, `eq_23_3_6b`, `zh_IC_unemployed`, `zh_Lagr_eq_book`, `eq_23_3_7a`, `eq_23_3_7b`,
  `eq_23_3_8a`, `eq_23_3_8b`.
* **Zhao's propositions** (§23.3.3–§23.3.4, pp. 1002–1004): `eq_23_3_9`, `eq_23_3_10`,
  **`eq_23_3_11`**, `eq_23_3_12`, `zh_unemployed_slack`, `zh_unemployed_instance`, `zh_d_pos`,
  `eq_23_3_14a`, `eq_23_3_14b`, `eq_23_3_14c`, **`zh_proposition_employed`**, `eq_23_3_15`,
  **`zh_replacement_full`**, `eq_23_3_16`, **`zh_replacement_partial`**.
* **Uniform wage offers** (Exercise 23.3 tools): `wo_E_hasDerivAt`, `wo_G_continuousOn`,
  `wo_G_strictMonoOn`, `wo_integral_max_split`.
* **Exercises 23.2–23.6** (pp. 1005–1009): `exercise_23_2_a`, `exercise_23_2_b`,
  `exercise_23_3_a`, `exercise_23_3_a_unique`, `exercise_23_3_a_exists`,
  `exercise_23_3_a_discrete`, `exercise_23_3_b_foc`, `exercise_23_3_b`,
  `exercise_23_3_b_constant`, `exercise_23_3_c_foc`, `exercise_23_3_c_eta_pos`,
  `exercise_23_3_c_duration`, `exercise_23_4_a`, `exercise_23_4_smoothing`, `exercise_23_5_a`,
  `exercise_23_5_b`, **`exercise_23_5_b_once`**, `exercise_23_5_c`, `exercise_23_5_d`,
  `exercise_23_5_e_nu_pos`, **`exercise_23_5_e`**, `exercise_23_6_a`, `exercise_23_6_a_mono`,
  **`exercise_23_6_b_local`**, `exercise_23_6_b_punish`.

All names are in the namespace `LS.UnemploymentInsurance`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basics](LSUnemploymentInsurance/Basics.lean) | 14 | (23.2.2), the HN hazard, convexity tools (LS §23.2, pp. 988–989, 994) |
| [Autarky](LSUnemploymentInsurance/Autarky.lean) | 11 | (23.2.3)–(23.2.4), the iterative algorithm (LS §23.2.1, p. 989) |
| [FullInformation](LSUnemploymentInsurance/FullInformation.lean) | 10 | (23.2.5)–(23.2.7), envelope, constant spell, the incentive problem (LS §23.2.2–§23.2.3, pp. 990–991) |
| [HiddenEffort](LSUnemploymentInsurance/HiddenEffort.lean) | 12 | (23.2.8), `η > 0`, duration dependence (LS §23.2.4, pp. 992–993) |
| [Computation](LSUnemploymentInsurance/Computation.lean) | 5 | Bounds, (23.2.9)–(23.2.11) (LS §23.2.6, p. 995) |
| [ZhaoSetup](LSUnemploymentInsurance/ZhaoSetup.lean) | 15 | (23.3.2)–(23.3.8), the Lagrangian (LS §23.3.1–§23.3.2, pp. 998–1001) |
| [ZhaoPropositions](LSUnemploymentInsurance/ZhaoPropositions.lean) | 16 | (23.3.9)–(23.3.16), Zhao's three propositions (LS §23.3.3–§23.3.4, pp. 1002–1004) |
| [WageOffers](LSUnemploymentInsurance/WageOffers.lean) | 6 | Uniform offers: the reservation-wage function (LS Exercise 23.3, p. 1006) |
| [Exercises](LSUnemploymentInsurance/Exercises.lean) | 30 | Exercises 23.2–23.6 (LS pp. 1005–1009) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
