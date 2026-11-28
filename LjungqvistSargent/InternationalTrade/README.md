# Ljungqvist and Sargent Chapter 26: Two Topics in International Trade, in Lean

This is the `LjungqvistSargent/InternationalTrade` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 26 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 26 studies two recursive contracts in international economics. In Atkeson's (1991) model
a borrower with a hidden stochastic investment technology borrows from risk-neutral lenders and can
repudiate; the optimal contract makes the borrower repay in low-output states. In Bond and Park's
(2002) model a large and a small country move gradually to free trade, with transfers from the
small country. For Atkeson's model the library constructs the autarky value (a contraction on the
values at the output levels), proves the full-insurance solution and `U ≤ W`, builds the contract
operator (26.2.15), obtains the optimal contract value as its largest fixed point by
Knaster–Tarski (no contraction), proves the first-order approach for the hidden investment
outright, and proves capital outflows under distress. For Bond and Park it derives the trade
equilibrium and the welfare derivatives (26.3.4)–(26.3.12), Propositions 1 and 2 (the grim trigger
in Miao's repeated-game framework), and characterises the constrained Pareto frontier `P(v_L)`
exactly from a sequence problem: its closed form on all three regions, its functional equation,
concavity, and the multiplicity of continuation values. Both exercises are solved. Twelve printed
errors or imprecisions are corrected, with counterexamples to the investment rule (26.A.2), the
sign of the Appendix A first-order condition, (26.2.20) without its `1 − δ` weight, the uniqueness
of the optimal investment, and the convexity argument for `P`, as recorded in
[corrections](docs/corrections.md); the [source map](docs/source-map.md) lists every item. The
project depends on Miao's `DynamicGames`. The library contains **198 theorems**.

* **Trade model** (§26.3.1–§26.3.4): `χ̃`, `L`, `χ` (`eq_26_3_4`, `eq_26_3_5`, `eq_26_3_6`) and the
  optimality of the closed-economy allocation (`tm_closed_optimal`); free trade
  (`tm_freeTrade_n1L`, `tm_freeTrade_L_same`, `tm_freeTrade_S_gains`); the tariff allocations and
  market clearing (`eq_26_3_7`, `eq_26_3_8_good1`, `eq_26_3_8_good2`, `eq_26_3_8_cons`); welfare
  (`eq_26_3_9`), derivatives (`eq_26_3_10a`, `eq_26_3_10b`, `eq_26_3_10c`, `eq_26_3_12a`,
  `eq_26_3_12b`), the Nash tariff (`eq_26_3_11`), the Remark (`tm_remark_gain`,
  `tm_remark_no_gain`) and Proposition 1 (`proposition_26_1`).
* **Tariff game** (§26.3.5–§26.3.7): the primitives `TGEnv` with the Bond–Park instance
  `tg_bpEnv`; static Nash (`tg_stageNash`, `tg_stageNash_char`) and its repetition as an SPE
  (`tg_nash_isSPE`); (26.3.17)–(26.3.25) (`eq_26_3_17`, `eq_26_3_19`, `eq_26_3_21`, `eq_26_3_22`,
  `eq_26_3_23`, `tg_betac_mem`, `eq_26_3_24`, `eq_26_3_25`); Proposition 2
  (`proposition_26_2_trigger`, `proposition_26_2`).
* **Gradualism** (§26.3.8–§26.3.9): sustainable policies and the frontier `P` (`gr_Sust`, `gr_P`);
  the closed form and attainment (`gr_P_isGreatest`, `gr_P_eq`), regions I and III
  (`gr_P_frontier`), region II (`gr_P_regionII`, `gr_vL_le_vmax`), (26.3.31) (`eq_26_3_31`),
  concavity and monotonicity (`gr_P_concave`, `gr_P_strictAnti`), the functional equation
  (`eq_26_3_26`), and the failure of the book's concavity argument (`gr_uS_not_concave`).
* **Regions and multiplicity** (§26.3.9–§26.3.10): the first-order-condition consequences
  (`rgn_regionI_kkt`, `eq_26_3_29`, `eq_26_3_30`, `eq_26_3_32`, `eq_26_3_33`,
  `rgn_regionII_slope`, `eq_26_3_35`, `rgn_regionII_transfers`, `rgn_bp_35a`, `eq_26_3_36_rank`,
  `eq_26_3_36`) and multiplicity (`rgn_delta`, `eq_26_3_38`, `eq_26_3_39`,
  `rgn_regionI_multiplicity`, `eq_26_3_40`, `rgn_regionII_lower_in_III`,
  `rgn_regionIII_degenerate`, `rgn_regionIII_multiple`).
* **Exercises**: 26.1 (`ex_env`, `exercise_26_1_tN`, `exercise_26_1_a`, `exercise_26_1_b`,
  `exercise_26_1_b_theta`, `exercise_26_1_c`) and 26.2 (`exercise_26_2`).
* **Atkeson's model** (§26.2–§26.2.2): `AtkEnv` with the instance `am_toyEnv`; (26.2.3)–(26.2.4)
  (`eq_26_2_3`, `eq_26_2_4`); the score `g_I/g` (`am_score_mono`, `am_score_signs`); autarky
  (`eq_26_2_5`, `eq_26_2_6`, `am_U_strictMono`); full insurance (`eq_26_2_7`, `eq_26_2_9`,
  `am_PV_foc_sufficient`, `am_PV_unique`, `am_PV_not_unique`, `am_W_bellman`, `eq_26_2_13`,
  `am_W_deriv`, `am_U_le_W`).
* **Atkeson's contract** (§26.2.3–§26.2.4, Appendix A): largest fixed points (`ac_gfp`,
  `ac_iterate`); the contract operator and `V*` (`ac_T`, `ac_contract`); the first-order approach
  (`ac_first_order_approach`, `ac_X_neg`, `eq_26_2_16`); the Lagrangian (`eq_26_2_18`,
  `ac_mu3_pos`); (26.2.20) and capital outflows (`eq_26_2_20`, `ac_eq_26_2_20_printed_false`,
  `ac_capital_outflow`); Appendix A (`eq_26_A_2`, `ac_eq_26_A_2_printed_false`,
  `ac_A_2_printed_lambda`, `ac_A_foc_printed_false`, `ac_A_alpha_equal`, `ac_A_alpha_mlrp`).

All names are in the namespace `LS.InternationalTrade`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [TradeModel](LSInternationalTrade/TradeModel.lean) | 46 | Closed economy, free trade, tariffs, welfare, Nash tariff, Proposition 1 (LS §26.3.1–§26.3.4, pp. 1095–1100) |
| [TariffGame](LSInternationalTrade/TariffGame.lean) | 20 | Payoffs, static Nash, the repeated game, time-invariant transfers, Proposition 2 (LS §26.3.5–§26.3.7, pp. 1100–1104) |
| [Gradualism](LSInternationalTrade/Gradualism.lean) | 41 | Sustainable policies and the constrained Pareto frontier `P(v_L)` (LS §26.3.8–§26.3.9, pp. 1104–1110) |
| [Regions](LSInternationalTrade/Regions.lean) | 22 | First-order conditions in the three regions; multiplicity (LS §26.3.9–§26.3.10, pp. 1105–1114) |
| [Exercises](LSInternationalTrade/Exercises.lean) | 7 | Exercises 26.1 and 26.2 (LS p. 1119) |
| [AtkesonModel](LSInternationalTrade/AtkesonModel.lean) | 37 | Technology, autarky, full insurance (LS §26.2–§26.2.2, pp. 1084–1088) |
| [AtkesonContract](LSInternationalTrade/AtkesonContract.lean) | 25 | The optimal contract, the first-order approach, capital outflows, Appendix A (LS §26.2.3–§26.2.4, pp. 1089–1094, 1117–1118) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
