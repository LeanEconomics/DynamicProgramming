# Ljungqvist and Sargent Chapter 8: Equilibrium with Complete Markets, in Lean

This is the `LjungqvistSargent/CompleteMarkets` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 8 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 8 studies a pure-exchange economy on an event tree with complete markets, traded either
once at time 0 in Arrow–Debreu claims or sequentially in one-period Arrow securities. The project
formalises §§8.1–8.13 and Appendices A–C: the Pareto problem and Propositions 1–2 (risk sharing
depends only on the aggregate endowment), the Arrow–Debreu equilibrium, the welfare theorems and
the Negishi algorithm, CRRA risk sharing and Examples 1–4, the asset-pricing formulas, financial
wealth and natural debt limits, Proposition 3 (reopening markets), the equivalence of the
Arrow–Debreu and sequential-trading equilibria (with a proof that the natural debt limits leave no
room to increase consumption), the Markov case with Proposition 4 and the debt-limit recursion,
`j`-step kernels and the term structure, the recursive Pareto problem (with the frontier computed
and its strict concavity proved), efficient immiserization under heterogeneous discounting, the
Blume–Easley survival result under heterogeneous beliefs (relative entropy and the strong law of
large numbers on the i.i.d. path space, with consumption of the less accurate consumer vanishing
almost surely), and the Beker–Chattopadhyay incomplete-markets example (consumer 2's consumption
vanishes almost surely; with logarithmic utility the incomplete-markets allocation equals the
complete-markets one). Seven printed errors are corrected and Propositions 1–2 are refuted at
histories of probability zero, as recorded in [corrections](docs/corrections.md). The analytic
parts of all 28 exercises are formalised (see the [source map](docs/source-map.md)), with the
exercises' printed slips and false claims corrected: among them, Exercise 8.25(d) (`P` is
identified, only `β` is not), Exercise 8.26(c) (bond prices do not identify `P`), and the
recovery of `β` as the Perron root of the Arrow-price matrix (Exercise 8.24). The project builds
on Miao's `CompleteMarkets` (the event tree, Arrow–Debreu equilibrium and welfare theorems), on
Sargent–Stachurski's `OperatorsFixedPoints` (spectral radius, Neumann series) and on Mathlib's
product measures and strong law. The library contains **354 theorems**.

* **Event tree** (§8.2, §8.9.1): subtree sums and their recursion (`ls_tail_rec`), date sums
  (`ls_tsum_dates`), Markov histories (`ls_markovProb`, `eq_8_9_1`, `eq_8_9_2`,
  `ls_markov_property`).
* **Pareto problem** (§§8.2–8.4): LS's assumptions (`ls_Assumption`), (8.2.1) (`eq_8_2_1`),
  feasibility (`ls_feasible_le_dominated`), efficiency (`ls_efficient_iff`), (8.4.2)–(8.4.5)
  (`eq_8_4_2` … `eq_8_4_5`), **Proposition 1** (`proposition_1`, `proposition_1_fn`).
* **Arrow–Debreu equilibrium** (§8.5): (8.5.3)–(8.5.7) (`eq_8_5_3` … `eq_8_5_7`),
  **Proposition 2** (`proposition_2`), Pareto weights and shadow prices
  (`ls_equilibrium_solves_planner`, `ls_shadow_price_eq`, `ls_pareto_weights_unique`), welfare
  theorems (`ls_first_welfare`, `ls_second_welfare`), Negishi (`ls_negishi_fixed_point`).
* **Examples 1–3** (§8.6): CRRA shares and prices (`eq_8_6_1`, `ls_crra_shares`, `eq_8_6_2`,
  `ls_alpha_wealth_share`), no aggregate uncertainty (`eq_8_6_3`, `eq_8_6_4`), periodic endowments
  (`ls_ex3_consumption`, `eq_8_6_5a`, `eq_8_6_5b`), the zero-probability counterexample
  (`proposition_2_zero_probability_counterexample`).
* **Asset pricing** (§8.7): (8.7.1)–(8.7.9) (`eq_8_7_1` … `eq_8_7_9`).
* **Sequential trading** (§8.8): wealth `Υ` (`ls_Upsilon_root`, `ls_Upsilon_sum`),
  **Proposition 3** (`proposition_3`), natural debt limits (`ls_debt_limit_slack`,
  `ls_binding_limit_zero`), (8.8.6)–(8.8.10) (`eq_8_8_6` … `eq_8_8_10`).
* **Equivalence** (§8.8.6): sequential budgets imply the time-0 budget
  (`ls_sequential_to_AD_budget`), optimality and the sequential equilibrium (`ls_sequential_optimal`,
  `ls_SequentialEquilibrium`, `ls_equivalence`).
* **Recursive competitive equilibrium** (§8.9): (8.9.3)–(8.9.6) (`eq_8_9_3` … `eq_8_9_6`),
  **Proposition 4** (`proposition_4`), (8.9.13) and `Ā = (I − Q)⁻¹ ȳ` (`eq_8_9_13`,
  `ls_eq_8_9_13_inverse`), the Bellman recursion along the equilibrium (`eq_8_9_8_value`).
* **Example 4** (§8.6.5, §8.9.4): the equilibrium, Arrow prices, wealth and portfolios
  (`ls_ex4_equilibrium`, `ls_ex4_arrow_prices`, `ls_ex4_wealth`, `ls_ex4_portfolios`,
  `ls_ex4_sequential`).
* **Term structure** (§8.10–8.11): `Q_j = Q^j` (`eq_8_10_3`, `eq_8_10_2`), arbitrage-free pricing
  (`eq_8_10_5`, `eq_8_10_6`), yields (`eq_8_11_1`), footnote 15 (`ls_fn15_gross`), bond unbundling
  (`eq_8_11_2`, `eq_8_11_3`, `eq_8_11_3_min_norm`).
* **Recursive Pareto problem** (§8.12): the frontier (`ls_rp_frontier`, `ls_rp_P_eq`), its strict
  concavity (`ls_rp_P_strictConcave`), `w_s = v` (`ls_rp_ws_eq_v`) and (8.12.4) (`eq_8_12_4`).
* **Heterogeneous discounting** (Appendix A): (8.A.1) (`eq_8_A_1`), `λᵢᵗ → 0`
  (`ls_weight_tendsto_zero`), efficient immiserization (`ls_impatient_consumption_tendsto_zero`,
  `ls_most_patient_consumes_all`).
* **Path-space law of large numbers** (Appendices B–C): the strong law for i.i.d. events on
  `S^ℕ` (`ls_path_lln`), divergence of sums (`ls_path_sum_atTop`).
* **Relative entropy** (footnote 17): `ls_ent`, `ls_ent_nonneg`, `ls_ent_pos`,
  `ls_ent_eq_zero_iff`, Jensen for the logarithm (`ls_jensen_log`, `ls_jensen_log_strict`).
* **Heterogeneous beliefs** (Appendix B): (8.B.2)–(8.B.4) (`eq_8_B_2`, `eq_8_B_3`, `eq_8_B_4`),
  continuation weights (`ls_belief_continuation_foc`), the Blume–Easley example
  (`ls_blume_easley`, `ls_best_beliefs_consumes_all`), the logarithmic instance
  (`ls_logAlloc_wrong_beliefs_vanish`).
* **Incomplete markets** (Appendix C.1–C.2): footnote 21 (`ls_footnote21_argmax`,
  `ls_footnote21_value`), (8.C.5)–(8.C.13) (`eq_8_C_5a`, `eq_8_C_6`, `eq_8_C_8`, `eq_8_C_9`,
  `eq_8_C_11`, `eq_8_C_13_step`, `eq_8_C_13`).
* **Vanishing consumption** (Appendix C.2): (8.C.14) (`eq_8_C_14`), Jensen and continuity
  (`ls_xiLimit_true_neg`, `ls_xiLimit_near_neg`), the Beker–Chattopadhyay example
  (`ls_beker_chattopadhyay`, `ls_bc_true_beliefs`, `ls_bc_near`, `ls_bc_ratio_diverges`).
* **"Beneficial" incompleteness** (Appendix C.3): (8.C.15)–(8.C.17) (`eq_8_C_15`, `eq_8_C_16`,
  `eq_8_C_17`), the equilibrium verification (`ls_beneficial_node`, `ls_beneficial_date0`).
* **Exercises 8.1–8.3**: family economics with the interior and corner solutions
  (`ls_family_interior`, `ls_family_corner`, `exercise_8_1_c`, `ls_family_decentralise`), the
  representative consumer (`exercise_8_3_concave`, `exercise_8_3_deriv`).
* **Exercises 8.5, 8.9–8.10**: consumer optimality with log and linear utility
  (`ls_log_optimal`, `ls_linear_optimal`), cyclical endowments (`exercise_8_5_b`), corners and
  alternating interest rates (`exercise_8_10_d`, `exercise_8_10_e`).
* **Exercises 8.4, 8.6, 8.20, 8.25**: Markov growth economies (`ls_growthQ`, `exercise_8_6_b`,
  `exercise_8_6_d`, `exercise_8_20_e`), non-identification of `β` (`exercise_8_25_d`) and
  identification of `P` (`exercise_8_25_P_identified`).
* **Exercises 8.7, 8.13, 8.17**: node-wise log Pareto problem (`ls_log_pareto_node`), Arrow
  prices and risk-free claims (`exercise_8_7_h` … `exercise_8_7_k`), the absorbing chain
  (`exercise_8_13_b`), diverse beliefs on it (`exercise_8_17_h`, `exercise_8_17_i`).
* **Exercises 8.8, 8.11, 8.12, 8.21**: tax smoothing (`exercise_8_8_b`, `exercise_8_8_d`), the
  equivalent martingale measure (`exercise_8_11_prob`, `exercise_8_11_rep`), Harrison–Kreps
  (`exercise_8_12`), relative entropy for densities (`exercise_8_21`).
* **Exercise 8.14**: CRRA sharing, spanning with two bonds (`exercise_8_14_c`), the alternating
  economy (`exercise_8_14_d_share`, `exercise_8_14_d_counterexample`), default
  (`exercise_8_14_e_never`, `exercise_8_14_e_default`).
* **Exercises 8.15–8.19, 8.22–8.23**: diverse beliefs (`exercise_8_16_a` … `exercise_8_16_f`,
  `exercise_8_15_b`, `exercise_8_18_c`, `exercise_8_19_c`), tail prices under heterogeneous
  beliefs almost surely (`exercise_8_22_c`), the recursive Pareto problem with diverse beliefs
  (`exercise_8_23_e`).
* **Exercises 8.24, 8.26–8.28**: `β` as the Perron root (`exercise_8_24_d_perron`,
  `exercise_8_24_d`), bond prices (`exercise_8_26_c_counterexample`), corners with Markov
  endowments (`exercise_8_27_a_corner`), the inverse problem (`exercise_8_28_d`).

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [EventTree](LSCompleteMarkets/EventTree.lean) | 15 | Subtree and date sums, Markov histories (LS §8.2, §8.9.1, pp. 249–250, 275) |
| [Pareto](LSCompleteMarkets/Pareto.lean) | 18 | Preferences, feasibility, the Pareto problem, Proposition 1 (LS §§8.2–8.4, pp. 249–254) |
| [ArrowDebreu](LSCompleteMarkets/ArrowDebreu.lean) | 16 | Time-0 trading, Proposition 2, welfare theorems, Negishi (LS §8.5, pp. 255–258) |
| [Examples](LSCompleteMarkets/Examples.lean) | 22 | Examples 1–3, the zero-probability counterexample (LS §8.6.1–§8.6.4, pp. 259–262) |
| [AssetPricing](LSCompleteMarkets/AssetPricing.lean) | 9 | Redundant assets, tail assets, returns (LS §8.7, pp. 263–266) |
| [Sequential](LSCompleteMarkets/Sequential.lean) | 23 | Financial wealth, Proposition 3, natural debt limits, Arrow securities (LS §8.8, pp. 266–274) |
| [Equivalence](LSCompleteMarkets/Equivalence.lean) | 5 | Equivalence of allocations (LS §8.8.5–§8.8.6, pp. 270–274) |
| [Recursive](LSCompleteMarkets/Recursive.lean) | 17 | Markov economies, Proposition 4, (8.9.13) (LS §8.9, pp. 274–279) |
| [Example4](LSCompleteMarkets/Example4.lean) | 16 | Example 4 and its sequential equilibrium (LS §8.6.5, §8.9.4, pp. 262, 279) |
| [TermStructure](LSCompleteMarkets/TermStructure.lean) | 12 | `j`-step kernels, arbitrage, yields, bond unbundling (LS §§8.10–8.11, pp. 280–284) |
| [RecursivePareto](LSCompleteMarkets/RecursivePareto.lean) | 11 | The recursive Pareto problem (LS §8.12, pp. 285–287) |
| [HeterogeneousDiscounting](LSCompleteMarkets/HeterogeneousDiscounting.lean) | 5 | Heterogeneous discounting (LS Appendix A, pp. 289–290) |
| [PathLLN](LSCompleteMarkets/PathLLN.lean) | 4 | The strong law on the i.i.d. path space (LS Appendices B.1, C.2, pp. 293, 300) |
| [RelativeEntropy](LSCompleteMarkets/RelativeEntropy.lean) | 7 | Relative entropy, footnote 17, Jensen for the logarithm (LS pp. 292–293, 300) |
| [HeterogeneousBeliefs](LSCompleteMarkets/HeterogeneousBeliefs.lean) | 17 | Heterogeneous beliefs, Blume–Easley survival (LS Appendix B, pp. 290–295) |
| [IncompleteMarkets](LSCompleteMarkets/IncompleteMarkets.lean) | 16 | The Beker–Chattopadhyay economy node by node, footnote 21 (LS Appendix C.1–C.2, pp. 295–300) |
| [IncompleteMarketsLimit](LSCompleteMarkets/IncompleteMarketsLimit.lean) | 11 | (8.C.14) and vanishing consumption (LS Appendix C.2, pp. 299–301) |
| [BeneficialIncompleteness](LSCompleteMarkets/BeneficialIncompleteness.lean) | 7 | "Beneficial" market incompleteness (LS Appendix C.3, pp. 301–304) |
| [Exercises1](LSCompleteMarkets/Exercises1.lean) | 14 | Exercises 8.1–8.2: family economics (LS pp. 304–305) |
| [Exercises2](LSCompleteMarkets/Exercises2.lean) | 4 | Exercise 8.3: the representative consumer (LS pp. 305–306) |
| [Exercises3](LSCompleteMarkets/Exercises3.lean) | 16 | Log and linear optimality; Exercises 8.5, 8.9, 8.10 (LS pp. 307, 312–314) |
| [Exercises4](LSCompleteMarkets/Exercises4.lean) | 15 | Markov growth economies: Exercises 8.4, 8.6, 8.20, 8.25 (LS pp. 306–309, 322–327) |
| [Exercises5](LSCompleteMarkets/Exercises5.lean) | 16 | Markov log economies: Exercises 8.7, 8.13, 8.17 (LS pp. 309–311, 315–320) |
| [Exercises6](LSCompleteMarkets/Exercises6.lean) | 6 | Exercise 8.8: tax smoothing (LS pp. 311–312) |
| [Exercises7](LSCompleteMarkets/Exercises7.lean) | 8 | Exercises 8.11, 8.12, 8.21: twisted measures, relative entropy (LS pp. 314–315, 323) |
| [Exercises8](LSCompleteMarkets/Exercises8.lean) | 11 | Exercise 8.14: CRRA sharing, spanning, default (LS pp. 316–317) |
| [Exercises9](LSCompleteMarkets/Exercises9.lean) | 12 | Diverse beliefs: Exercises 8.15, 8.16, 8.18, 8.19 (LS pp. 317–322) |
| [Exercises10](LSCompleteMarkets/Exercises10.lean) | 7 | Exercises 8.22–8.23: tail prices, recursive Pareto with beliefs (LS pp. 323–325) |
| [Exercises11](LSCompleteMarkets/Exercises11.lean) | 8 | Recovery from prices: Exercises 8.24, 8.26, 8.28 (LS pp. 325–330) |
| [Exercises12](LSCompleteMarkets/Exercises12.lean) | 6 | Exercise 8.27: corners with Markov endowments (LS pp. 328–329) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
