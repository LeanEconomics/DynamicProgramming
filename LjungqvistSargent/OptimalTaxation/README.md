# Ljungqvist and Sargent Chapter 16: Optimal Taxation with Commitment, in Lean

This is the `LjungqvistSargent/OptimalTaxation` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 16 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 16 studies Ramsey taxation with commitment. The library formalises §16.1–§16.20 and the analytic parts of the exercises. The first
part covers the nonstochastic growth model with flat taxes on capital and labour and one-period
debt, Chamley's zero limiting capital tax (Proposition 1), the primal approach, the capital levy,
Correia's untaxed factor, the stochastic economy on an event tree, Zhu's indeterminacy of
state-contingent debt and capital taxes, and Zhu's Proposition 2 on the ex ante capital tax. The
second part covers the Lucas–Stokey economy without capital, the tax-smoothing examples and debt
policy, taxation with risk-free debt only (Aiyagari, Marcet, Sargent and Seppälä), nominal debt and
the fiscal theory of the price level (Chari, Christiano and Kehoe), and the Jones–Manuelli–Rossi
zero tax on human capital. The main result is the primal approach on the infinite horizon. An
allocation is a competitive-equilibrium allocation, for given `τ₀^k` and `b₀`, iff it is feasible,
satisfies the implementability condition and a capital transversality condition `βᵗu_c(t)k_{t+1} →
0`. The book's Step 3 leaves that condition implicit. Prices, taxes and debt are recovered
explicitly, so the Ramsey problem is the primal problem. The present-value budgets are derived with
their transversality conditions, on the line and on the event tree. Proposition 2 is proved for a
stationary equilibrium with finite support and an irreducible chain. In the second part, the
Lucas–Stokey multiplier condition (16.12.8) is proved on the event tree, along with `Φ > 0` and the
resolvent solution (16.12.14). Debt depends only on the current Markov state. The AMSS Lagrangian
follows from Abel summation on the tree, and the multiplier is a martingale that converges by Doob's
theorem. The sunspot and initial price-level indeterminacies are proved, as are the zero taxes on
labour and human capital and the consumption-tax condition (16.19.4). Several printed statements are
corrected. In the first part: the pathwise transversality conditions (16.8.10) do not deliver
(16.8.7); (16.11.5) needs `H = V_c/u_c > 0`; the indeterminacy needs two states. In the second part:
the debt formula (16.16.10) is misprinted; the steady-state debt is `g/(β − 1)`, not `βg/(β − 1)`;
and history independence needs (16.12.4) to have a unique root. Counterexamples are given where a
statement is false. All are recorded in [corrections](docs/corrections.md); every book item is
located in the [source map](docs/source-map.md). The exercises add a zero source-based capital tax
in a small open economy, the replication of any capital-tax path by consumption and labour taxes,
the closed-form tax-smoothing rates of Exercise 16.5, and the Markov chains of Exercises 16.11–16.12;
the printed conditions on `H` in 16.11 and the five-state hint of 16.12 are refuted. The
project builds on Chapter 11 (`LSFiscalPoliciesGrowth`: Euler's theorem and the firm) and Chapter 8
(`LSCompleteMarkets`, Miao's event tree). The library contains **278 theorems**.

* **Households and firms** (§16.2): Euler's theorem (`eq_16_2_4`), the first-order conditions and
  no-arbitrage (`eq_16_2_11`, `eq_16_2_12`), consolidation and bounded budget sets
  (`eq_16_2_13`, `eq_16_2_12_of_bounded`), the present-value budget under transversality
  (`hh_pv_finite`, `eq_16_2_14_partial`, `eq_16_2_14`), the firm (`eq_16_2_18`,
  `hh_firm_zero_profit`).
* **The Ramsey problem and Chamley** (§16.3–§16.4): competitive equilibrium and the Ramsey problem
  (`rmIsCE`, `rmIsRamsey`), the revenue identity (`rm_chamley_revenue`), the redundant household
  budget (`rm_household_budget`), (16.4.2)–(16.4.5) and Proposition 1 (`eq_16_4_2`,
  `eq_16_4_5`, `proposition_1`, `proposition_1_seq`).
* **The primal approach** (§16.5): (16.5.3)–(16.5.5) (`eq_16_5_3a`, `eq_16_5_4`, `eq_16_5_5`), the
  equivalence and its construction (`pr_primal_approach`, `pr_implementable_ce`), the Ramsey
  problem as the primal problem (`pr_ramsey_iff_primal`), a concrete equilibrium
  (`pr_ce_instance`), the Lagrangian conditions (16.5.9) (`eq_16_5_9`) and the zero limiting
  capital tax (`pr_zero_capital_tax`).
* **Capital levy** (§16.6): (16.6.1) (`eq_16_6_1`) and the first best by a levy
  (`lv_capital_levy`).
* **Correia** (§16.7): (16.7.1)–(16.7.4) (`eq_16_7_1`, `eq_16_7_2`, `eq_16_7_3`, `eq_16_7_4`) and
  `τ^k = Φu_cZF_{zk}/(θF_k)` with the sign of `F_{zk}` (`cr_capital_tax`,
  `cr_capital_tax_sign`).
* **Stochastic economy** (§16.8, (16.10.1)): FOCs (16.8.5)–(16.8.9) (`eq_16_8_5`, `eq_16_8_6`,
  `eq_16_8_8`, `eq_16_8_9`), the present-value budget (`eq_16_8_7`), pathwise transversality
  refuted as a substitute (`st_pathwise_tvc_insufficient`), implementability (`eq_16_10_1`).
* **Indeterminacy** (§16.9): Zhu's alternative policy (`zh_alternative_policy`), infinitely many
  `ε` (`zh_infinitely_many`), (16.9.3)–(16.9.5) (`eq_16_9_3`, `eq_16_9_4`, `eq_16_9_5`).
* **Ramsey plan under uncertainty and Proposition 2** (§16.10–§16.11): (16.10.4) (`eq_16_10_4`),
  (16.11.1)–(16.11.6) (`eq_16_11_1`, `eq_16_11_2`, `eq_16_11_4`, `eq_16_11_5`, `eq_16_11_6`),
  the CRRA example (`ea_crra_H`), footnote 6 (`ea_capital_bound`), and Proposition 2
  (`proposition_2`, `proposition_2_econ`, `proposition_2_const`).
* **Lucas–Stokey** (§16.12): (16.12.4)–(16.12.7) (`eq_16_12_4`, `eq_16_12_5`, `eq_16_12_7a`),
  history independence (`lu_history_independent`), footnote 8 (`lu_fn8`), (16.12.8) on the event
  tree (`eq_16_12_8`), `Φ = 0` and `Φ > 0` (`eq_16_12_9`, `lu_phi_zero_pv`, `lu_phi_pos`), the
  budget (16.12.11) and the resolvent (`eq_16_12_11`, `lu_isUnit`, `eq_16_12_14`).
* **Tax smoothing and debt policy** (§16.13–§16.14): examples 1–2 (`sm_ex1_balanced`,
  `sm_ex2_revenue`, `sm_ex2_debt`, `sm_ex2_rollover`), (16.13.1) and its consequences
  (`eq_16_13_1a`, `eq_16_13_1b`, `sm_c0_vs_c`, `sm_price_order`), time inconsistency
  (`sm_time_inconsistent`), (16.14.1)–(16.14.3) and the Markov debt (`eq_16_14_1`,
  `eq_16_14_1_markov`, `eq_16_14_2`, `eq_16_14_3`).
* **AMSS** (§16.15): the forward solution and measurability (`eq_16_15_6`, `eq_16_15_8`), Abel
  summation (`am_abel`, `eq_16_15_10a`), (16.15.11)–(16.15.12) (`eq_16_15_11a`, `eq_16_15_11b`,
  `eq_16_15_12`), the martingale and Doob (`am_martingale_tree`, `am_doob`), the tail
  (`am_tail_is_ls`, `am_tail_first_best`), example 3 (`eq_16_15_13`, `am_ctilde_lt_c0`).
* **Nominal debt and the fiscal theory** (§16.16–§16.17): (16.16.6)–(16.16.7) (`eq_16_16_6`,
  `ck_R_ge_one`, `eq_16_16_7`), (16.16.10) corrected (`eq_16_16_10`,
  `ck_eq_16_16_10_printed_false`), footnote 22 and `τ^{c1} = 0` (`ck_homothetic`,
  `ck_tau_c1_zero`), the Friedman rule and Assumption 2 (`ck_R_one`, `ck_sign_problem`),
  (16.17.1)–(16.17.5) (`eq_16_17_1`, `fp_scale_R`, `fp_sunspot`, `fp_cia_binds`, `eq_16_17_5`).
* **Human capital and the consumption tax** (§16.18–§16.19): (16.18.6)–(16.18.10) (`eq_16_18_6`,
  `eq_16_18_7`, `jm_pv_human_capital`, `eq_16_18_8`, `eq_16_18_9`, `eq_16_18_10`), the steady
  state (`eq_16_18_14`, `eq_16_18_15`, `jm_tau_zero`), (16.19.1)–(16.19.4) (`eq_16_19_3`,
  `eq_16_19_4`, `jm_crra_class`, `jm_log_class`), the steady-state debt (`jm_steady_debt`,
  `jm_steady_debt_printed_false`).

* **Exercises 16.1–16.4**: zero source-based capital tax (`exercise_16_1_a`), consumption taxes and
  the levy limit (`exercise_16_2_a_impl`, `exercise_16_2_b`, `exercise_16_2_c_levy`), Chamley's
  `τ_t^k = 0` for `t ≥ 2` (`exercise_16_3_a`, `exercise_16_3_b`), two labour inputs
  (`exercise_16_4_a`, `exercise_16_4_b`, `exercise_16_4_c`).
* **Exercises 16.5–16.6**: optimality of a constant tax (`exercise_16_6_b`,
  `exercise_16_5_c_optimal`), the closed form and the values for `β = .95` (`exercise_16_5_closed`,
  `exercise_16_5_c`, `exercise_16_5_d`), equal present values of sequences A and B
  (`exercise_16_6_c`).
* **Exercises 16.7–16.9**: zero limiting wealth tax and the tax mapping (`exercise_16_7_b`,
  `exercise_16_7_d`, `exercise_16_7_e`), replication by any capital-tax path (`exercise_16_8_a`,
  `exercise_16_8_c`, `exercise_16_9_c`).
* **Exercises 16.10–16.13**: quasi-linear Lucas–Stokey debt (`exercise_16_10_b`,
  `exercise_16_10_c_assets`), the five- and seven-state chains (`exercise_16_11_b`,
  `exercise_16_12_a_hint`, `exercise_16_12_b`), conditions on `H` (`exercise_16_11_H_printed`),
  constant-tax budgets and payouts (`exercise_16_11_g`, `exercise_16_12_h`), time inconsistency
  (`exercise_16_11_k`, `exercise_16_12_k`), positive initial debt (`exercise_16_13_phi`,
  `exercise_16_13_log`).

All names are in the namespace `LS.OptimalTaxation`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Household](LSOptimalTaxation/Household.lean) | 14 | Households, firms, present-value budget (LS §16.2, pp. 664–667) |
| [Ramsey](LSOptimalTaxation/Ramsey.lean) | 8 | Competitive equilibrium, Ramsey problem, Chamley, Proposition 1 (LS §16.3–§16.4, pp. 668–670) |
| [Primal](LSOptimalTaxation/Primal.lean) | 19 | The primal approach, (16.5.3)–(16.5.12) (LS §16.5, pp. 671–675) |
| [Levy](LSOptimalTaxation/Levy.lean) | 3 | Taxation of initial capital, (16.6.1) (LS §16.6, pp. 675–676) |
| [Correia](LSOptimalTaxation/Correia.lean) | 6 | Untaxed factor, (16.7.1)–(16.7.4) (LS §16.7, pp. 676–677) |
| [Stochastic](LSOptimalTaxation/Stochastic.lean) | 18 | Event tree, (16.8.5)–(16.8.10), (16.10.1) (LS §16.8, pp. 678–681, 683) |
| [Indeterminacy](LSOptimalTaxation/Indeterminacy.lean) | 11 | Zhu's indeterminacy, (16.9.1)–(16.9.5) (LS §16.9, pp. 681–683) |
| [ExAnte](LSOptimalTaxation/ExAnte.lean) | 11 | (16.10.3)–(16.11.6), CRRA example, footnote 6 (LS §16.10–§16.11, pp. 683–687) |
| [Proposition2](LSOptimalTaxation/Proposition2.lean) | 10 | Proposition 2 and its proof (LS §16.11, pp. 685–688) |
| [LucasStokey](LSOptimalTaxation/LucasStokey.lean) | 23 | Stochastic economy without capital, (16.12.1)–(16.12.16) (LS §16.12, pp. 689–696) |
| [TaxSmoothing](LSOptimalTaxation/TaxSmoothing.lean) | 20 | Tax-smoothing examples, time inconsistency, (16.14.1)–(16.14.3) (LS §16.13–§16.14, pp. 697–704) |
| [AMSS](LSOptimalTaxation/AMSS.lean) | 18 | Taxation without state-contingent debt, (16.15.1)–(16.15.15) (LS §16.15, pp. 705–716) |
| [NominalDebt](LSOptimalTaxation/NominalDebt.lean) | 24 | Nominal debt, Friedman rule, fiscal theory of the price level (LS §16.16–§16.17, pp. 717–732) |
| [HumanCapital](LSOptimalTaxation/HumanCapital.lean) | 25 | Zero tax on human capital, consumption tax, steady-state debt (LS §16.18–§16.19, pp. 733–739) |
| [Exercises1](LSOptimalTaxation/Exercises1.lean) | 8 | Exercises 16.1–16.2: small open economy, consumption taxes (LS pp. 741–742) |
| [Exercises2](LSOptimalTaxation/Exercises2.lean) | 8 | Exercises 16.3–16.4: Chamley's utility, two labour inputs (LS pp. 742–743) |
| [Exercises3](LSOptimalTaxation/Exercises3.lean) | 15 | Exercises 16.5–16.6: tax smoothing with quasi-linear utility (LS pp. 743–746) |
| [Exercises4](LSOptimalTaxation/Exercises4.lean) | 8 | Exercises 16.7–16.9: comparing and replicating tax systems (LS pp. 746–749) |
| [Exercises5](LSOptimalTaxation/Exercises5.lean) | 8 | Exercises 16.10, 16.13: quasi-linear Lucas–Stokey, positive initial debt (LS pp. 749–755) |
| [Exercises6](LSOptimalTaxation/Exercises6.lean) | 12 | Exercise 16.11: consumption-tax Lucas–Stokey, five-state chain (LS pp. 750–752) |
| [Exercises7](LSOptimalTaxation/Exercises7.lean) | 9 | Exercise 16.12: labour-tax Lucas–Stokey, seven-state chain (LS pp. 752–755) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
