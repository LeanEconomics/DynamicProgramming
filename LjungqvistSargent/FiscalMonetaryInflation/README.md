# Ljungqvist and Sargent Chapter 27: Fiscal-Monetary Theories of Inflation, in Lean

This is the `LjungqvistSargent/FiscalMonetaryInflation` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 27 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 27 gives fiat money value through a shopping-time technology and uses the stationary
seigniorage equation and the initial price-level equation to state ten monetary doctrines; it then
proves the optimality of the Friedman rule under distorting taxes (Correia and Teles) and studies
its credibility in Ireland's cash-in-advance model with monopolistic wage setting. The library
derives the household's and government's conditions and the recursive determination of
`(R_m, p_0)`; proves the doctrines, including the Laffer-curve comparative statics of the highest
root by the intermediate value theorem, unpleasant monetarist arithmetic with two economies showing
that `p_0` can move either way, the one big open market operation, the fiscal theory of the price
level and Kareken–Wallace indeterminacy and its resolution; the sunspot example with perfect
pooling; the Correia–Teles theorem at a critical point of the Ramsey Lagrangian; Ireland's
marginal product, markup, forward solution, bounds and Ramsey plan; and, in LS Chapter 24's
repeated-game framework, that maximal money growth is the worst subgame perfect equilibrium and
the exact credibility condition for the Friedman rule. All eight exercises have their analytic
parts solved. Five printed errors or imprecisions are corrected, with counterexamples to the sign
of (27.5.14b), the uniqueness of the bounded solution (27.6.11) and the "only if" of (27.6.16), as
recorded in [corrections](docs/corrections.md); the [source map](docs/source-map.md) lists every
item. The project depends on `LSCredibleGovernmentI` (with Miao's
`DynamicGames`). The library contains **186 theorems**.

* **Shopping-time economy** (§27.2): the consolidated budget and arbitrage condition (`eq_27_2_7`,
  `eq_27_2_8`, `st_budget_bounded_iff`); the Lagrangian's first-order conditions and their
  consequences (`st_lagrangian_deriv_c`, `st_lagrangian_deriv_l`, `st_lagrangian_deriv_b`,
  `st_lagrangian_deriv_m`, `eq_27_2_13`–`eq_27_2_16`); money demand increasing
  (`eq_27_2_17_signs`, `eq_27_2_17_mono`); the stationary equilibrium (`eq_27_2_21`,
  `eq_27_2_22`, `eq_27_2_23`, `st_footnote_5`, `st_equilibrium_iff`); footnote 1
  (`st_footnote_1`).
* **Ten doctrines** (§27.3): quantity theory (`doc_quantity_theory`); highest root and the Laffer
  curve (`doc_high_root_exists`, `doc_high_root_anti`, `doc_lower_root_perverse`); zero inflation
  (`doc_zero_inflation`); unpleasant arithmetic (`doc_uma_Rm`, `doc_uma_p0_ambiguous`); neutral
  operations (`eq_27_3_1`, `doc_neutral_omo`); the optimum quantity of money
  (`doc_friedman_satiation`, `doc_friedman_surplus`); legal restrictions
  (`doc_legal_restrictions`); one big open market operation (`eq_27_3_2`, `doc_obomo_example`,
  `doc_obomo_limit`); the fiscal theory (`eq_27_3_3`, `eq_27_3_4`, `eq_27_3_5`, `doc_ftpl_unique`,
  `doc_peg`); exchange rates (`doc_kw_e_constant`, `eq_27_3_8`, `eq_27_3_10`, `eq_27_3_12`,
  `doc_kw_zero_seigniorage`).
* **Sunspot example** (§27.4): perfect pooling (`sun_pooling_optimal`, `sun_pooling_dominates`) and
  the fiscal theory's `e = 1` (`sun_ftpl_e_one`, `sun_ftpl_worthless`).
* **Friedman rule** (§27.5): Euler's identity and satiation (`eq_27_5_4`, `eq_27_5_5`); the
  present-value budget (`eq_27_5_6`); household conditions (`eq_27_5_9`–`eq_27_5_11`);
  implementability (`eq_27_5_12`); the Ramsey conditions with the corrected sign (`fr_J_deriv_c`,
  `fr_J_deriv_l`, `fr_J_deriv_m`, `eq_27_5_14b`, `fr_eq_27_5_14b_printed_false`); the
  Correia–Teles theorem (`theorem_27_5_friedman`); implementation (`eq_27_5_17`).
* **Ireland's model** (§27.6.1–§27.6.3): marginal product and markup (`eq_27_6_3`, `eq_27_6_8`);
  the forward solution and its uniqueness (`eq_27_6_11`, `ir_eq_27_6_11_bounded_not_unique`);
  bounds (`eq_27_6_12`); the Ramsey plan (`ir_ramsey`, `eq_27_6_14`, `ir_preset_wage`).
* **Credibility** (§27.6.4): the worst SPE (`cr_hat_isSPE`, `cr_hat_worst`); the credibility
  condition (`cr_credible_iff`, `eq_27_6_16`, `cr_eq_27_6_16_not_necessary`); comparative statics
  (`cr_more_credible_xbar`, `cr_limit_display`, `cr_limit_large_beta`, `cr_limit_small_alpha`).
* **Exercises**: 27.1 (`exercise_27_1_identity`, `exercise_27_1_b`), 27.2 (`exercise_27_2_b_exists`,
  `exercise_27_2_b_unique`, `exercise_27_2_c`, `exercise_27_2_d_continuum`), 27.3
  (`exercise_27_3_euler`, `exercise_27_3_invariance`), 27.4 (`exercise_27_4_a`,
  `exercise_27_4_c_sup`, `exercise_27_4_e`), 27.5 (`exercise_27_5`), 27.6 (`exercise_27_6_a`,
  `exercise_27_6_b`), 27.7 (`exercise_27_7_budget`, `exercise_27_7_c`), 27.8 (`exercise_27_8_a`,
  `exercise_27_8_b`, `exercise_27_8_c`).

All names are in the namespace `LS.FiscalMonetaryInflation`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [ShoppingTime](LSFiscalMonetaryInflation/ShoppingTime.lean) | 24 | Household and government, money demand, stationary equilibrium (LS §27.2, pp. 1124–1132) |
| [Doctrines](LSFiscalMonetaryInflation/Doctrines.lean) | 34 | The ten monetary doctrines (LS §27.3, pp. 1132–1143) |
| [Sunspot](LSFiscalMonetaryInflation/Sunspot.lean) | 8 | Exchange-rate (in)determinacy with a sunspot (LS §27.4, pp. 1143–1147) |
| [FriedmanRule](LSFiscalMonetaryInflation/FriedmanRule.lean) | 30 | Correia–Teles: the Friedman rule with distorting taxes (LS §27.5, pp. 1148–1152) |
| [Ireland](LSFiscalMonetaryInflation/Ireland.lean) | 29 | Ireland's model, perfect-foresight equilibrium, Ramsey plan (LS §27.6.1–§27.6.3, pp. 1153–1160) |
| [Credibility](LSFiscalMonetaryInflation/Credibility.lean) | 23 | The worst SPE and credibility of the Friedman rule (LS §27.6.4, pp. 1160–1163) |
| [Exercises](LSFiscalMonetaryInflation/Exercises.lean) | 38 | Exercises 27.1–27.8 (LS pp. 1164–1170) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
