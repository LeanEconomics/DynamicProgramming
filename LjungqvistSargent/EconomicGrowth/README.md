# Ljungqvist and Sargent Chapter 15: Economic Growth, in Lean

This is the `LjungqvistSargent/EconomicGrowth` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 15 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 15 studies deterministic balanced growth with one constant-returns technology
`F(K, X) = Xf(K/X)` and CRRA utility. The meaning of `X` changes from model to model: fixed
labour, exogenous labour-augmenting progress, Romer–Frankel spillovers, reproducible human capital
(one- and two-sector), Romer's (1987) expanding variety of inputs, Rebelo's core capital and
Romer's (1990) research labour. Every printed equation is proved as printed, including all the
balanced-growth conditions, steady states, comparative statics, markups, profit functions,
free-entry rates and scale effects.

The text asserts but does not prove that these balanced paths are Pareto optimal or equilibria.
Here each balanced path is proved catching-up optimal from the Euler equation and the
transversality condition, using `Extensions/EulerTransversality`, with a time-varying version for
exogenous growth and for the spillover agent. This covers the AK paths, the one-sector and
Uzawa–Lucas two-sector models, the symmetric Romer (1987) planner, Rebelo's model and the Romer
(1990) planner.

One printed claim is false: in Romer (1990) the laissez-faire economy need not use less of each
input than the planner. A Lean counterexample has `Z_m = 319/12800 > Z_s = 1/80`. Four statements
that `≥ 1` ensures *positive* growth are corrected to `> 1`, and smaller imprecisions are noted in
[corrections](docs/corrections.md). All six exercises are formalised in their analytic parts. In
Exercise 15.3 there are no period-two cycles with strictly concave utility, but optimal cycles do
exist with linear utility.

The project depends on `Extensions/EulerTransversality` and HM `BasicModels`. The
library contains **133 theorems**.

* **The economy** (§15.2):
  - CRRA utility, its tangent inequality and the Euler equation (15.2.9) (`basics_lsU_le`,
    `eq_15_2_9`);
  - footnote 2's finite-utility condition (`fn_2`, `fn_2_log`) and the necessity of CRRA for
    balanced growth (`basics_bgp_needs_crra`);
  - Euler's theorem and (15.2.4)–(15.2.5) (`eq_15_2_3`, `eq_15_2_4`, `eq_15_2_5a`, `eq_15_2_5b`);
  - footnote 5's `f(0) = 0` (`fn_5`);
  - the technology hypotheses `Tech` with the Cobb–Douglas instance `cdTech`.
* **Fixed labour and exogenous growth** (§§15.2.1, 15.3):
  - no growth from capital alone, and the steady states (15.2.10), (15.3.1) (`exog_no_growth`,
    `eq_15_2_10`, `eq_15_3_1`);
  - comparative statics in `β`, `σ`, `δ` (`exog_cs_beta`, `exog_cs_sigma`, `exog_cs_delta`);
  - factor payments (`eq_15_3_2`, `exog_factor_exhaustion`, `exog_A_factor_overpay`);
  - Pareto optimality of the balanced path (`exog_bgp_optimal`).
* **Spillovers** (§15.4):
  - equilibrium growth with no transition dynamics (`eq_15_4_1`);
  - the agent's optimality in equilibrium (`spill_equilibrium`);
  - the social return (15.4.2) and planner growth (15.4.3) with an optimal AK path (`eq_15_4_2`,
    `eq_15_4_3`, `basics_ak_optimal`);
  - the planner grows faster (`spill_planner_gt_equilibrium`);
  - positive growth needs `> 1` (`spill_growth_pos_iff`, `spill_printed_growth_false`).
* **All factors reproducible** (§15.5):
  - the unique root of (15.5.3) and growth (15.5.4) (`eq_15_5_3`, `eq_15_5_4`);
  - footnotes 5 and 6 (`fn_5_g`, `fn_6`);
  - one-sector optimality (`repro_bgp_optimal`);
  - Uzawa–Lucas (15.5.6)–(15.5.9) (`eq_15_5_6`, `eq_15_5_7`, `ul_human_capital_growth`,
    `eq_15_5_8`, `ul_price_constant`, `eq_15_5_9`);
  - feasibility ⇔ finite utility (`ul_feasible_iff_finite`);
  - two-sector optimality (`ul_bgp_optimal`).
* **Romer (1987)** (§15.6):
  - markup, quantity and profit (15.6.6)–(15.6.8) (`eq_15_6_6`, `eq_15_6_7`, `eq_15_6_8`);
  - free entry (`eq_15_6_9`, `eq_15_6_10`, `fn_7`);
  - `Ω_m` positive, decreasing and convex, with a unique `R_m` (`rm_omega_props`,
    `rm_unique_rate`);
  - scale effects (`rm_scale_effect`);
  - the planner (15.6.12)–(15.6.14) and its optimal path (`eq_15_6_12`, `eq_15_6_13_14`,
    `rm_planner_optimal`);
  - (15.6.15), `R_s > R_m` and (15.6.16) (`eq_15_6_15`, `rm_rs_gt_rm`, `eq_15_6_16`).
* **Rebelo** (§15.7.1):
  - (15.7.2)–(15.7.8) (`eq_15_7_2`, `eq_15_7_3`, `eq_15_7_4`, `eq_15_7_7`, `eq_15_7_8a`,
    `eq_15_7_8b`);
  - the unique `φ` (`rebelo_unique_phi`);
  - efficiency (`rebelo_bgp_optimal`).
* **Romer (1990)** (§15.7.2):
  - (15.7.9)–(15.7.13) (`eq_15_7_9`, `eq_15_7_10`, `eq_15_7_11`, `eq_15_7_12`, `eq_15_7_13`);
  - no growth without the externality (`rm90_no_growth_without_externality`);
  - scale effect (`rm90_scale_effect`);
  - the planner and lower laissez-faire growth (`rm90_planner_optimal`,
    `rm90_growth_below_optimum`);
  - the counterexample on input quantities (`rm90_inputs_printed_false`,
    `rm90_inputs_printed_false_optimal`).
* **Exercises 15.1–15.6**: government spending, leisure, vintage capital and cycles, excess
  capacity, heterogeneity and taxes (`exercise_15_1_a_euler` … `exercise_15_6_c`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basics](LSEconomicGrowth/Basics.lean) | 24 | CRRA utility, (15.2.3)–(15.2.9), footnotes 2 and 5, `Tech`, supergradients, Euler–transversality tools, the AK path (LS §15.2, pp. 633–635) |
| [Exogenous](LSEconomicGrowth/Exogenous.lean) | 11 | (15.2.10), (15.3.1)–(15.3.2), comparative statics, factor payments, optimality (LS §15.3, pp. 635–636) |
| [Spillover](LSEconomicGrowth/Spillover.lean) | 8 | (15.4.1)–(15.4.3), equilibrium and planner (LS §15.4, pp. 637–638) |
| [Reproducible](LSEconomicGrowth/Reproducible.lean) | 7 | (15.5.3)–(15.5.4), footnotes 5–6, one-sector optimality (LS §15.5.1, pp. 639–640) |
| [UzawaLucas](LSEconomicGrowth/UzawaLucas.lean) | 12 | (15.5.5)–(15.5.9), two-sector optimality (LS §15.5.2, pp. 641–643) |
| [Romer1987](LSEconomicGrowth/Romer1987.lean) | 26 | (15.6.1)–(15.6.16), footnote 7, the planner (LS §15.6, pp. 643–648) |
| [Rebelo](LSEconomicGrowth/Rebelo.lean) | 8 | (15.7.1)–(15.7.8), unique `φ`, efficiency (LS §15.7.1, pp. 648–650) |
| [Romer1990](LSEconomicGrowth/Romer1990.lean) | 11 | (15.7.9)–(15.7.13), the planner, the input counterexample (LS §15.7.2, pp. 650–652) |
| [Exercises](LSEconomicGrowth/Exercises.lean) | 26 | Exercises 15.1–15.6 (LS pp. 654–659) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
