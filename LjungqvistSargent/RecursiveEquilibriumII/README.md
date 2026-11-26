# Ljungqvist and Sargent Chapter 12: Recursive Competitive Equilibrium II, in Lean

This is the `LjungqvistSargent/RecursiveEquilibriumII` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 12 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), printed pp. 471–501, including Appendix 12.A. Run the commands below from this
directory. [Return to the library index](../../README.md).

Chapter 12 uses the stochastic growth model to move from an Arrow–Debreu equilibrium with time-0
trading to a sequential equilibrium in Arrow securities, and then to a recursive competitive
equilibrium in which capital is an endogenous aggregate state. On Chapter 8's event tree
(`LSCompleteMarkets`) the library derives the planner's first-order conditions from the
Lagrangian, matches them with the Arrow–Debreu equilibrium conditions in both directions, proves
the wealth identity (12.4.16) under an explicit transversality condition (with a concrete
economy satisfying it), and shows that the price guesses (12.5.9) and the market portfolio
satisfy every condition of the sequential equilibrium. In the recursive setting it proves the
envelope condition, the market-clearing law of motion (12.9.3)–(12.9.5), and the verification
theorem the book leaves as an exercise: the planner's policy and the prices read off it form a
recursive competitive equilibrium, with a closed-form Brock–Mirman instance. Appendix 12.A
reinterprets the permanent income model as a competitive equilibrium. Printed errors in
(12.9.6a–c), item b of the definition, (12.A.4)–(12.A.5), `b_t ≡ Rk_t`, (12.A.16) and the
"Harrod-neutral" label are corrected with Lean counterexamples; all departures are in
[corrections](docs/corrections.md), and every book item is in the [source map](docs/source-map.md).
The chapter has no exercises. The library contains **91 theorems**.

* **Technology** (§12.2, §12.4.2): intensive form and partial derivatives (`eq_12_2_4`,
  `eq_12_2_5a`, `eq_12_2_5b`), Euler's theorem (`footnote_12_3`), the linear-profit lemma
  (`tech_linear_profit_iff`), the type I firm (`eq_12_4_6`, `eq_12_4_7`, `eq_12_4_8`,
  `eq_12_4_9`, `tech_typeI_profit_le`), Hicks versus Harrod (`tech_hicks_not_harrod`,
  `tech_cobb_douglas_harrod`).
* **Planner and Arrow–Debreu equilibrium** (§12.3–§12.4.4): the Lagrangian conditions
  (`eq_12_3_1a`, `eq_12_3_1b`, `eq_12_3_1c`), the household (`eq_12_4_3`), the type II firm
  (`eq_12_4_13a`, `eq_12_4_13b`), (12.4.14) and the matching in both directions
  (`eq_12_4_14a`, `eq_12_4_14b`, `ad_implies_planner`, `ad_of_planner`, `ad_normalise`).
* **Wealth** (§12.4.3, §12.4.5): the type II firm's objective (`eq_12_4_12`,
  `wealth_typeII_zero_profit`), re-normalised prices (`eq_12_4_15a`), the wealth identity
  (`eq_12_4_16`, `wealth_budget_root`, `wealth_eq_tail`) and a concrete instance
  (`wealth_instance`).
* **Sequential trading** (§12.5): (`eq_12_5_3a`, `eq_12_5_3b`, `eq_12_5_8`,
  `seq_typeII_financing`, `eq_12_5_1`, `eq_12_5_9_household`, `eq_12_5_9_firmI`,
  `eq_12_5_9_firmII`, `seq_initial_wealth`, `seq_portfolio_eq_wealth`, `seq_debt_limit_slack`).
* **Recursive competitive equilibrium** (§12.6–§12.9): Markov technology (`eq_12_6_A`), the
  planner (`eq_12_7_5a`, `eq_12_7_5b`, `footnote_12_4`), firms (`eq_12_8_11`), the definition
  (`RecEconomy.IsRCE`), market clearing (`eq_12_9_3`), the verification theorem
  (`theorem_12_9_2`) and the printed errors (`rce_printed_12_9_6ab_false`,
  `rce_printed_12_9_6c_false`).
* **A closed-form equilibrium** (Brock–Mirman with labour): `bm_planner`, `bm_isRCE`.
* **Appendix 12.A**: `eq_12_A_2`, `eq_12_A_4`, `eq_12_A_5`, `pi_law_of_motion`, `eq_12_A_6`–
  `eq_12_A_9`, `pi_consumption_increment`, `pi_consumption_martingale`, `pi_price_martingale`,
  `eq_12_A_16`, `eq_12_A_17`, `pi_capital_foc` and the printed errors
  (`pi_printed_12_A_45_false`, `pi_printed_b_sign_false`, `eq_12_A_16_printed_false`).

All names are in the namespace `LS.RecursiveEquilibriumII`; the event-tree results of
`ArrowDebreu`, `Wealth` and `Sequential` are in its sub-namespace `TreeEconomy`, and the recursive
results of `Recursive` in `RecEconomy` (the [source map](docs/source-map.md) gives full names).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Technology](LSRecursiveEquilibriumII/Technology.lean) | 18 | (12.2.4)–(12.2.5), footnote 3, linear profits, the type I firm (12.4.6)–(12.4.9), Hicks versus Harrod (LS §12.2, §12.4.2, pp. 472–477) |
| [ArrowDebreu](LSRecursiveEquilibriumII/ArrowDebreu.lean) | 13 | The event-tree economy, (12.3.1), (12.4.3), (12.4.13), (12.4.14), planner ⇔ Arrow–Debreu conditions (LS §12.3–§12.4.4, pp. 474–479) |
| [Wealth](LSRecursiveEquilibriumII/Wealth.lean) | 14 | (12.4.10)–(12.4.12), (12.4.15)–(12.4.16) with transversality, and an instance (LS §12.4.3, §12.4.5, pp. 477–481) |
| [Sequential](LSRecursiveEquilibriumII/Sequential.lean) | 11 | (12.5.1)–(12.5.9), financing the type II firm, initial wealth, slack debt limit (LS §12.5, pp. 481–486) |
| [Recursive](LSRecursiveEquilibriumII/Recursive.lean) | 9 | Markov technology, (12.7.5), footnote 4, (12.8.11), the definition, (12.9.1)–(12.9.7) (LS §12.6–§12.9, pp. 486–496) |
| [ClosedForm](LSRecursiveEquilibriumII/ClosedForm.lean) | 8 | A closed-form Brock–Mirman recursive competitive equilibrium (LS §12.7–§12.9) |
| [PermanentIncome](LSRecursiveEquilibriumII/PermanentIncome.lean) | 18 | (12.A.1)–(12.A.17), consumption martingale (LS Appendix 12.A, pp. 497–501) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
