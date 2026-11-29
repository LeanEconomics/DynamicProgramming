# Ljungqvist and Sargent Chapter 9: Overlapping Generations, in Lean

This is the `LjungqvistSargent/OverlappingGenerations` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 9 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 9 studies Samuelson's pure-exchange overlapping-generations model: time-0 trading with a
clearinghouse that may throw away date-1 goods, offer curves and Gale's machine, the log-utility
examples (an endowment at infinity, a Lucas tree, government purchases), fiat money and the
equivalence of time-0 and sequential equilibria, deficit finance and the inflation-tax Laffer
curve, equivalent setups with bonds and time-0 debt, Wallace's propositions on the existence and
optimality of monetary equilibria, the Balasko–Shell criterion, within-generation heterogeneity
and the real bills doctrine, and a gift-giving equilibrium. All of the chapter's propositions are
proved; general-utility results assume concavity (and, for Wallace's propositions, monotone
marginal rates of substitution and convex indifference curves), with log utility as a proved
instance. Every log-utility difference equation of the chapter is one Möbius map, whose dynamics
are proved once. Nine printed errors are corrected, with Lean counterexamples to the price formula
`qᵢ⁰ = u′(cᵢⁱ)`, Example 2 as printed (`δ = 1 − ε` admits no equilibrium), the "unbounded negative
tail" of Example 5 and the claim that a Laffer-curve equation with one solution has two; Example
5's range of equilibria needs `α₁ ≤ (1 − ε)/ε`, and Example 4's two stationary equilibria exist
only below the Laffer peak, as recorded in [corrections](docs/corrections.md). Figures and
narrative are listed as not formalised in the [source map](docs/source-map.md). The analytic parts
of all thirteen end-of-chapter exercises are proved as well (CRRA saving and the continuum of
monetary equilibria, two-type and growing economies, the impossibility of valued fiat money beside
a tree, exchange-rate (in)determinacy, credit controls, inside money, social security,
seigniorage, unpleasant monetarist arithmetic, Grandmont–Hall and Bryant–Keynes–Wallace), with
three further corrections: Exercise 9.6(d) needs nonzero debt, Exercise 9.6(e) is not determinate
as printed, and Exercise 9.13(c) fails at the Laffer peak. The project depends on AKMM's `Welfare`
(the Balasko–Shell theorem) and `Money` (the Kareken–Wallace constant exchange rate). The library
contains **236 theorems**.

* **Möbius dynamics and the log household** (`Mobius`, `LogSaving`): `a ↦ r + s − rs/a` with
  `0 < r < s`: convergence to `s` from above `r` (`ls_mob_tendsto`), exit below `r`
  (`ls_mob_hits_nonpos`), stability (`ls_mob_stable_s`, `ls_mob_unstable_r`); the log optimum by
  AM–GM (`ls_log_argmax_iff`, `ls_log_saving`).
* **Time-0 trading** (§§9.1–9.2.3): the first-order conditions (9.2.2) (`eq_9_2_2`,
  `ls_opt_of_foc`), the offer curve (9.2.5) (`eq_9_2_5`), equilibria H and L (`ls_equilibriumH`,
  `ls_equilibriumL`, `ls_alphaL_gt_one`), H dominates L (`ls_H_dominates_L`), infinite value at
  L (`ls_L_infinite_value`), Gale's equations (9.2.6) (`eq_9_2_6`) and the corrected price
  recursion (`ls_gale_price`, `ls_gale_price_counterexample`).
* **Examples 2 and 5** (§9.2.4): the characterisation of log equilibria (`ls_log_equilibrium_iff`,
  `eq_9_2_8_iff`), equilibria exactly for `α₁ ∈ [1, (1 − ε)/ε]` (`ls_example5_equilibrium`,
  `ls_example5_alpha1_le`, `ls_log_alpha_ge_one`), convergence to autarky (`ls_example5_tendsto`),
  the corrected tail claim (`ls_example5_below_one`, `ls_example5_tail_counterexample`) and
  Example 2 corrected (`ls_example2_unique`, `ls_example2_exists`, `ls_example2_printed`).
* **Examples 3 and 4** (§9.2.4): (9.2.7) (`eq_9_2_7`), the tree's unique stationary equilibrium
  (`ls_tree_roots`, `ls_tree_unique`, `ls_tree_exists`) and its price (`ls_tree_price`); government
  purchases: stationary `α > 1` (`ls_govt_stationary_gt_one`), two, one or none by the threshold
  (`ls_govt_two`, `ls_govt_peak_unique`, `ls_govt_none`), the continuum and its limit
  (`ls_govt_continuum`, `ls_govt_converge`).
* **Money** (§§9.3–9.4): budgets (9.4.4) (`eq_9_4_4`, `ls_money_budget_iff`), the convention
  `ν = 1/p` with the nonmonetary equilibrium `ν = 0` (`ls_nonmonetary_equilibrium`), log monetary
  equilibria (9.4.7)–(9.4.8) (`ls_log_monetary_iff`, `eq_9_4_8`, `ls_9_4_8_higher`), and both
  equivalence propositions (`ls_prop_T0_to_money`, `ls_prop_money_to_T0`).
* **Deficit finance** (§9.5): (9.5.4)–(9.5.5) (`eq_9_5_4`, `ls_deficit_of_9_5_4`, `eq_9_5_5`), the
  log Laffer curve and its peak (`ls_laffer_max`), the number of stationary equilibria
  (`ls_laffer_two`, `ls_laffer_peak_unique`, `ls_laffer_none`, `ls_laffer_counterexample`), and
  stability of the bad Laffer equilibrium (`ls_deficit_dynamics`, `ls_deficit_continuum`).
* **Equivalent setups** (§9.6): money to bonds (`ls_money_to_bonds`), time-0 debt (`eq_9_6_4`,
  `eq_9_6_3`, `ls_9_6_3_neg`), growth (`eq_9_6_5`, `ls_growth_steady_state`, `ls_bond_growth`).
* **Wallace** (§9.7): Proposition 1 (`ls_wallace_existence`), the stationary optimality criterion
  (`ls_wallace_stationary_optimal_iff`), Propositions 2 and 3 (`ls_wallace_autarky_optimal_iff`,
  `ls_wallace_mhat_optimal_iff`), (9.7.4)–(9.7.17) (`eq_9_7_4_ineq`, `eq_9_7_5`, `eq_9_7_6`,
  `eq_9_7_9`, `eq_9_7_12`, `eq_9_7_15`, `eq_9_7_17`), log instances and Wallace's remarks
  (`ls_wallace_log_optimal_iff`, `ls_wallace_example_inflation`,
  `ls_wallace_example_constant_prices`, `ls_wallace_log_z_one`).
* **Balasko–Shell** (§9.7.1): (9.7.18) from AKMM's theorem (`eq_9_7_18`, `eq_9_7_18_log`).
* **Heterogeneity and real bills** (§9.8): log saving with borrowing (`ls_het_saving_log`),
  (9.8.1) (`eq_9_8_1`), the continuum of equilibria (`ls_het_continuum`), and the irrelevance of
  open market operations (`eq_9_8_5`, `ls_real_bills_irrelevance`).
* **Gift giving** (§9.9): both systems of expectations are subgame perfect
  (`ls_gift_subgame_perfect`, `ls_gift_strict`, `ls_gift_values`).
* **Exercise 9.1** (`Exercises1`): CRRA utility (`ls_crra_hyps`), the money first-order
  condition (`ls_ex_money_foc`), the saving function (`exercise_9_1_a`), the unique stationary
  equilibrium (`exercise_9_1_d`), the continuum (`exercise_9_1_e`, `exercise_9_1_e_log`) and the
  limiting return `(w₂/w₁)^γ` (`exercise_9_1_f`, `exercise_9_1_f_limit`).
* **Exercises 9.2–9.3** (`Exercises2`): all monetary equilibria of the two-type economy
  (`exercise_9_2_d`), not Pareto ranked (`exercise_9_2_f`); no valued fiat money beside a tree
  (`exercise_9_3_a`), the tree economy's unique equilibrium (`exercise_9_3_b`).
* **Exercises 9.4–9.5** (`Exercises3`): growth `n`: the stationary equilibrium with return `n`
  (`exercise_9_4_b`), all equilibria or none (`exercise_9_5_c`, `exercise_9_5_c_none`), limiting
  returns (`exercise_9_5_d`) and the Pareto ranking (`exercise_9_5_e`).
* **Exercise 9.6** (`Exercises4`): equal returns and a constant exchange rate (`exercise_9_6_b`),
  indeterminacy (`exercise_9_6_c`), determinacy with debt (`exercise_9_6_d`) and the corrections
  (`exercise_9_6_d_zero_debt`, `exercise_9_6_e_counterexample`).
* **Exercises 9.7–9.8** (`Exercises5`): no valued currency without credit controls
  (`exercise_9_7_d`), the binding borrowing limit (`ls_ex97_borrow`), the quantity-theory
  equilibrium `q = 8/y` (`exercise_9_7_f`) and welfare (`exercise_9_7_g`); inside money
  (`exercise_9_8_b`, `exercise_9_8_c`, `exercise_9_8_c_pareto`, `exercise_9_8_d`).
* **Exercises 9.9–9.10** (`Exercises6`): social security: existence iff `τ < y/2`
  (`exercise_9_9_b`), the price level rising in `τ` (`exercise_9_9_d`); seigniorage: a Pareto
  improvement on autarky (`exercise_9_10_b`), the continuum, quantity theory and nonexistence
  (`exercise_9_10_c`, `exercise_9_10_d`, `exercise_9_10_e`), the revenue-maximising `z`
  (`exercise_9_10_f`).
* **Exercises 9.11–9.13** (`Exercises7`): two stationary equilibria on a hump-shaped Laffer curve
  (`exercise_9_11_a`, `exercise_9_11_b`) and unpleasant arithmetic (`exercise_9_11_c`);
  Grandmont–Hall's unique equilibrium (`exercise_9_12`); Bryant–Keynes–Wallace stationary
  equilibria (`exercise_9_13_b`, `exercise_9_13_c`, `exercise_9_13_c_counterexample`) and the
  optimal forced-saving scheme (`exercise_9_13_e`, `exercise_9_13_f`, `exercise_9_13_g`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Mobius](LSOverlappingGenerations/Mobius.lean) | 14 | Dynamics of `a ↦ r + s − rs/a` (LS §9.2.4, §9.5.1, pp. 337–347) |
| [LogSaving](LSOverlappingGenerations/LogSaving.lean) | 4 | The two-period log household by AM–GM (LS pp. 340, 344, 347, 359) |
| [TimeZero](LSOverlappingGenerations/TimeZero.lean) | 22 | (9.1.1)–(9.2.6), equilibria H and L, offer curves (LS §§9.1–9.2.3, pp. 332–336) |
| [Examples](LSOverlappingGenerations/Examples.lean) | 20 | Log equilibria, Examples 2 and 5, (9.2.8)–(9.2.9) (LS §9.2.4, pp. 337–341) |
| [ExamplesTreeGovt](LSOverlappingGenerations/ExamplesTreeGovt.lean) | 18 | Examples 3 and 4, (9.2.7), quadratic roots (LS §9.2.4, pp. 338–340) |
| [Money](LSOverlappingGenerations/Money.lean) | 14 | (9.4.1)–(9.4.8), equivalence of equilibria (LS §§9.3–9.4, pp. 342–345) |
| [DeficitFinance](LSOverlappingGenerations/DeficitFinance.lean) | 15 | (9.5.1)–(9.5.5), the Laffer curve and its dynamics (LS §9.5, pp. 345–348) |
| [EquivalentSetups](LSOverlappingGenerations/EquivalentSetups.lean) | 8 | (9.6.1)–(9.6.5), money, bonds and time-0 debt (LS §9.6, pp. 348–351) |
| [Wallace](LSOverlappingGenerations/Wallace.lean) | 25 | (9.7.1)–(9.7.17), Propositions 1–3 (LS §9.7, pp. 351–358) |
| [BalaskoShellLS](LSOverlappingGenerations/BalaskoShellLS.lean) | 3 | (9.7.18), the Balasko–Shell criterion (LS §9.7.1, pp. 358–359) |
| [Heterogeneity](LSOverlappingGenerations/Heterogeneity.lean) | 10 | (9.8.1)–(9.8.6), real bills (LS §9.8, pp. 359–364) |
| [GiftGiving](LSOverlappingGenerations/GiftGiving.lean) | 4 | (9.9.1)–(9.9.2), the gift-giving equilibrium (LS §9.9, pp. 364–365) |
| [Exercises1](LSOverlappingGenerations/Exercises1.lean) | 14 | Exercise 9.1: CRRA economy with fiat money (LS pp. 366–367) |
| [Exercises2](LSOverlappingGenerations/Exercises2.lean) | 8 | Exercises 9.2–9.3: two types; fiat money and a tree (LS pp. 367–368) |
| [Exercises3](LSOverlappingGenerations/Exercises3.lean) | 9 | Exercises 9.4–9.5: population growth (LS p. 368) |
| [Exercises4](LSOverlappingGenerations/Exercises4.lean) | 8 | Exercise 9.6: exchange-rate (in)determinacy (LS pp. 369–370) |
| [Exercises5](LSOverlappingGenerations/Exercises5.lean) | 12 | Exercises 9.7–9.8: credit controls; inside money (LS pp. 370–373) |
| [Exercises6](LSOverlappingGenerations/Exercises6.lean) | 11 | Exercises 9.9–9.10: social security; seigniorage (LS pp. 373–375) |
| [Exercises7](LSOverlappingGenerations/Exercises7.lean) | 17 | Exercises 9.11–9.13: unpleasant arithmetic, Grandmont–Hall, BKW (LS pp. 375–378) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
