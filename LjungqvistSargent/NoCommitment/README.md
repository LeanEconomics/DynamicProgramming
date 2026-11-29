# Ljungqvist and Sargent Chapter 22: Equilibrium without Commitment, in Lean

This is the `LjungqvistSargent/NoCommitment` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 22 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 22 studies two-sided lack of commitment in a closed two-household economy (Thomas–Worrall
1988, Kocherlakota 1996). The library proves the **shift identity (22.4.5)** for every solution of
the Thomas–Worrall Bellman equation, the first-order characterisation and the **interval rule
(22.4.3)** for consumption, the ordering of the consumption intervals (22.4.4) and (22.4.9), both
halves including those left to the reader, and the degenerate-interval argument of §22.4.4. The
values along efficient contracts are defined as convergent series and shown to satisfy (22.8.3)–
(22.8.5), to be monotone and **continuous in the implicit consumption level**, differentiable with
slope (22.8.8), and flat with a kink across a gap between intervals. The consumption distribution
of §22.6 (first-best criterion, monotone absorption with the bound `(1 − Π_S)^t`, the invariant
ergodic set and the uniqueness of its distribution), the **theorem of §22.9.1** (nondegenerate
continuation values iff `S > 2`), the two- and three-state closed forms, Kehoe–Levine convexity
and the Alvarez–Jermann kernel with interest rates below `β⁻¹` are proved, as are the analytic
parts of all five exercises. Printed errors corrected: the risk-free rate of footnote 14 and the
claim "at each `t > 0`" of Exercise 22.4(d); see [corrections](docs/corrections.md) and the
[source map](docs/source-map.md). The regularity of the conditional frontiers is taken from
Thomas and Worrall as explicit hypotheses; the Kehoe–Levine and Alvarez–Jermann equilibria are
deferred. The project depends on `LSIncentivesInsurance` (Chapter 21, and through it Miao's
`RecursiveContracts`). The library contains **136 theorems**.

* **Environment** (§22.2): `vaut`, `env_vaut_tsum`, `env_vaut_recursion`, `env_mean_half`,
  `env_vaut_symm`.
* **Bellman equation** (§22.3, §22.4.2, §22.7): `twT`, `eq_22_3_1f`, `bm_shift_set`,
  `bm_shift_operator`, **`eq_22_4_5`**, `bm_antitone`, `bm_mono_Q`, `eq_22_7_w`, `eq_22_7_vmax`,
  `bm_linear_fixed_point`.
* **First-order conditions** (§22.3–§22.4.1): `eq_22_3_5a`, `eq_22_3_5b`, `eq_22_4_2`,
  `foc_ginv_strictAnti`, `foc_ginv_neg`, `foc_region_1`–`foc_region_3`, **`eq_22_4_3_foc`**,
  `foc_sufficiency`.
* **Intervals** (§22.4.2–§22.4.4): `eq_22_4_6`, `eq_22_4_7`, `iv_xbar_gt`, `eq_22_4_8`,
  **`eq_22_4_4_upper`**, **`eq_22_4_4_lower`**, `eq_22_4_9_le`, `eq_22_4_9_ge`, `eq_22_4_9_top`,
  `eq_22_4_9_bottom`, `iv_degenerate`.
* **Values along efficient contracts** (§22.5, §22.8): `eq_22_4_3`, `eq_22_8_1a`, `eq_22_8_2`,
  `eq_22_8_3`, `eq_22_8_4`, `pv_monotone`, **`pv_continuous`**, `pv_hasDerivAt`, `eq_22_8_8`,
  `eq_22_8_9`, `pv_kink`, `eq_22_5_low`, `eq_22_5_high`, `eq_22_9_1d`.
* **Consumption distribution** (§22.6): `eq_22_6_1`, `cd_first_best_iff`, `eq_22_6_2a`,
  `eq_22_6_2b`, `eq_22_6_3a`, `eq_22_6_3b`, `cd_absorb`, `cd_absorb_prob`, `eq_22_6_4`, `cd_enter`,
  **`cd_invariant_unique`**, `cd_autarky`.
* **Continuation values** (§22.9): `eq_22_9_1c`, `eq_22_9_2`, `eq_22_9_3`, `eq_22_9_4`,
  `eq_22_9_5`, **`sy_nondegenerate`**, **`sy_degenerate_two`**, `sy_flat`.
* **Two-state example** (§22.10): `eq_22_10_1`, `ts_welfare_strictAnti`, `eq_22_10_2`,
  `eq_22_10_6`, `eq_22_10_7`, `ts_dP_dv`, `ts_kink`, `ts_footnote_11`.
* **Three-state example** (§22.11): `eq_22_11_4`, `eq_22_11_5a`, `eq_22_11_5b`, `th_frontier_low`,
  `th_frontier_high`.
* **Decentralization** (§22.14–§22.15): `dc_KL_budget_convex`, `eq_22_15_3`, `dc_max_ratio`,
  `dc_rate_le`, `dc_rate_lt`, `dc_two_state_kernel`, **`dc_footnote_14`**.
* **Exercises 22.1–22.5**: `exercise_22_1_a`–`exercise_22_1_c`, `exercise_22_2_autarky_unique`,
  `exercise_22_2_mono`, `exercise_22_3_pc`, `exercise_22_3_a`–`exercise_22_3_c_autarky`,
  `exercise_22_4_periodic`, `exercise_22_4_a`–`exercise_22_4_h`, `exercise_22_4_d_even_false`,
  `exercise_22_5_a`–`exercise_22_5_i`.

All names are in the namespace `LS.NoCommitment`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Environment](LSNoCommitment/Environment.lean) | 4 | Autarky values, symmetry (22.9.1a,b) (LS §22.2, pp. 934–936, p. 955) |
| [PathValue](LSNoCommitment/PathValue.lean) | 25 | (22.4.3), (22.8.1)–(22.8.9), §22.5, (22.9.1d): values along the interval rule (LS §22.4.1, §22.5, §22.8, pp. 938–954) |
| [Distribution](LSNoCommitment/Distribution.lean) | 16 | (22.6.1)–(22.6.4), absorption, uniqueness of the invariant law (LS §22.6, pp. 945–948) |
| [Bellman](LSNoCommitment/Bellman.lean) | 10 | (22.3.1), (22.3.1f), shift identity (22.4.5), §22.7 (LS §22.3, §22.4.2, §22.7, pp. 936–949) |
| [FOC](LSNoCommitment/FOC.lean) | 10 | (22.3.3)–(22.3.5), (22.4.1)–(22.4.3), sufficiency (LS §22.3–§22.4.1, pp. 937–940) |
| [Intervals](LSNoCommitment/Intervals.lean) | 12 | (22.4.4)–(22.4.10), §22.4.4 (LS §22.4.2–§22.4.4, pp. 940–944) |
| [Symmetry](LSNoCommitment/Symmetry.lean) | 11 | (22.9.1c)–(22.9.5), `S > 2` vs `S = 2`, §22.9.2 (LS §22.9, pp. 955–959) |
| [TwoState](LSNoCommitment/TwoState.lean) | 9 | (22.10.1)–(22.10.7), the kink, footnote 11 (LS §22.10, pp. 959–965) |
| [ThreeState](LSNoCommitment/ThreeState.lean) | 5 | (22.11.4)–(22.11.5), §22.11.2 (LS §22.11, pp. 965–973) |
| [Decentralization](LSNoCommitment/Decentralization.lean) | 7 | Kehoe–Levine convexity, (22.15.3), interest rates, footnote 14 (LS §22.14–§22.15, pp. 975–979) |
| [Exercises](LSNoCommitment/Exercises.lean) | 27 | Exercises 22.1–22.5 (LS pp. 980–985) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
