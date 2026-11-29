# Ljungqvist and Sargent Chapter 24: Credible Government Policies I, in Lean

This is the `LjungqvistSargent/CredibleGovernmentI` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 24 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 24 studies sustainable (credible) government policies in a repeated economy in which a
government and a continuum of competitive households move every period, following Stokey,
Chari–Kehoe and Abreu–Pearce–Stacchetti (APS). The library formalises the one-period economy and
its taxation and black-box examples, the repeated economy and subgame perfection (Definition 6 in
LS's one-shot form, shown equivalent to subgame perfection against all government strategies),
Proposition 1 and the Lemma, trigger strategies, the APS operator `B` with LS's two continuation
values and Theorem 1, `V = B(V)` and the algorithm, self-enforcing equilibria, recursive strategies,
best and worst SPE values and the three methods of attaining the worst, the repeated taxation
example of §24.14.4, finite repetition, and the analytic parts of Exercises 24.1–24.3. The general
APS theory reuses Miao's formalisation of the same model (`DynamicGames`, §21.4). Seven printed
errors are corrected, with Lean counterexamples to Definition 12, the stick-and-carrot
equilibrium, Proposition 2 and the claim that the value set is an interval; the Nash-reversion
cutoff `0.2194` of §24.14.4 is recomputed as `0.2647`. Figures, the Matlab-style numerics of
§24.14.4 and the exact lowest discount factor of Exercise 24.2 (l) are listed as not formalised in
the [source map](docs/source-map.md); departures are in [corrections](docs/corrections.md). The
library contains **145 theorems**.

* **One-period economy** (§24.2, §24.3.2): Definitions 1–5 (`definition_24_1`,
  `definition_24_2`, `definition_24_3`, `definition_24_5`), `v^N ≤ v^R` (`op_vN_le_vR`), and
  Table 24.3.1 (`table_24_3_1_CE`, `table_24_3_1`).
* **Taxation example** (§24.3.1): the leisure rule (`tax_household`, `tax_CE_iff`), the best
  response `τ = 1/2` (`tax_best_response`), the Nash set `{1/2} ∪ [1 − α, 1]` (`tax_nash_iff`,
  `tax_nash_production`), the dictatorial outcome (`tax_dictatorial`), and Ramsey `τ ∈ (0, 1/2)`
  (`tax_ramsey_exists`, `tax_ramsey_lt_half`, `tax_time_inconsistency`).
* **Repeated economy and SPE** (§§24.5–24.7): (24.5.1)–(24.5.3), Definition 6
  (`definition_24_6`), Proposition 1 (`proposition_24_1`), (24.6.1)–(24.6.2), the Lemma
  (`lemma_24_6`), Nash repetition (`rep_nash_repetition`), the trigger strategy (`eq_24_7_1`,
  `eq_24_7_2`, `eq_24_7_3`) and the Nash-reversion cutoff (`rep_trigger_cutoff`).
* **APS machinery** (§§24.8–24.10): (24.8.1) (`eq_24_8_1`), Definitions 7–9, monotonicity and
  compactness of `B`, Theorem 1 (`theorem_24_1`), `V = B(V)` (`aps_V_eq_B`), compactness of `V`,
  the algorithm (`aps_algorithm`), (24.10.2) (`eq_24_10_2`) and Proposition 2 corrected
  (`proposition_24_2`, `proposition_24_2_counterexample`).
* **Recursive strategies, best and worst values** (§§24.11–24.14.3): Definitions 11–12
  (`definition_24_12_if`, `definition_24_12_only_if`, `definition_24_12_counterexample`), the
  recursive examples (`rs_nash_recursive`, `eq_24_12_1`, `eq_24_12_4`,
  `eq_24_12_4_counterexample`), (24.13.3)–(24.13.8) (`eq_24_13_3`, `rs_vmax`, `eq_24_13_4`,
  `eq_24_13_5`), and methods 1–3 (`rs_m1_closed`, `rs_method1`, `rs_method2`, `rs_method3`).
* **The numerical example** (§24.14.4): unique Nash (`taxr_nash_iff`), the worst value
  `3/4 + 2 log(17/40)` by self-generation of `[v̲, v^N]` (`taxr_worst_value`, `taxr_book_worst`),
  Abreu's value above `v^N` (`taxr_book_abreu`), and the cutoff formula
  (`taxr_nash_reversion_cutoff`).
* **Finite repetition** (§24.4): with a unique Nash equilibrium every SPE plays Nash in every
  period (`fin_unique_nash`).
* **Exercises**: 24.1 (`exercise_24_1_a`–`exercise_24_1_f`, `ex_V_not_interval`), 24.2
  (`exercise_24_2_a`–`exercise_24_2_l`, `ex242_V`), 24.3 (`exercise_24_3_a`–`exercise_24_3_m`).

All names are in the namespace `LS.CredibleGovernmentI`. The project depends on Miao's
`DynamicGames`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [OnePeriod](LSCredibleGovernmentI/OnePeriod.lean) | 8 | Definitions 1–5, `v^N ≤ v^R`, Table 24.3.1 (LS §24.2, §24.3.2, pp. 1013–1020) |
| [Taxation](LSCredibleGovernmentI/Taxation.lean) | 25 | The taxation example: leisure rule, Nash, dictatorial and Ramsey outcomes (LS §24.3.1, pp. 1016–1018) |
| [Repeated](LSCredibleGovernmentI/Repeated.lean) | 16 | (24.5.1)–(24.7.3): values, Definition 6, Proposition 1, the Lemma, trigger strategies (LS §§24.5–24.7, pp. 1026–1033) |
| [APS](LSCredibleGovernmentI/APS.lean) | 18 | Definitions 7–10, Theorem 1, `V = B(V)`, the algorithm, Proposition 2 (LS §§24.8–24.10, pp. 1034–1040) |
| [Recursive](LSCredibleGovernmentI/Recursive.lean) | 26 | Definitions 11–12, recursive examples, best and worst values, methods 1–3 (LS §§24.11–24.14.3, pp. 1040–1050) |
| [TaxationRepeated](LSCredibleGovernmentI/TaxationRepeated.lean) | 8 | The repeated taxation example (LS §24.14.4, pp. 1051–1052) |
| [FiniteRepetition](LSCredibleGovernmentI/FiniteRepetition.lean) | 3 | Finite repetition with a unique Nash equilibrium (LS §24.4, p. 1020) |
| [Exercises](LSCredibleGovernmentI/Exercises.lean) | 41 | Exercises 24.1–24.3 (LS pp. 1054–1058) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
