# Ljungqvist and Sargent Chapter 28: Credit and Currency, in Lean

This is the `LjungqvistSargent/CreditCurrency` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 28 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 28 studies Townsend's turnpike: two types of long-lived agents with alternating
endowments, first with complete markets (Pareto optima, the Arrow–Debreu equilibrium, the
Ricardian proposition, one-period loans) and then with loan markets shut, so that fiat currency
smooths consumption. It treats the Friedman rule, inflationary finance and the Laffer curve, legal
restrictions, two currencies and exchange-rate indeterminacy, and commodity money. Every numbered
definition, equation and proposition, the derivations and the analytic content of all eleven
exercises are proved; the household problems are verified by first-order conditions shown to be
both sufficient (with transversality) and necessary. The commodity-money run-down equilibrium is
proved to exist. Seven printed errors are corrected, with Lean counterexamples where a claim is
false: the money-demand slopes on p. 1188 are reversed, Figure 28.7.3 is drawn for `δ = 1/2`, the
line `c₁ = (1 − R)c₀` on p. 1192, the duplicated caption of Figure 28.8.2, Exercise 28.6 at
`α = 1`, the reversed initial debts of Exercise 28.9, and its endpoint `β/(1 + β)`; see
[corrections](docs/corrections.md) and the [source map](docs/source-map.md). The library contains
**211 theorems**.

* **Tools** (`Basics`, `Household`): preferences with the Inada condition and log and power
  instances; the turnpike root `u'(c₀) = βu'(1 − c₀)`, unique with `c₀ ∈ (.5, 1)`
  (`Utility.exists_root`, `Utility.root_unique`, `Utility.root_gt_half`); sufficiency and necessity
  of (28.4.2) (`hh_optimal_of_euler`, `hh_euler_le_of_optimal`, `hh_euler_eq_of_optimal`); nominal
  versus real budgets (`nominalOptimal_iff`); aggregation of equal-return assets
  (`optimal2_of_optimal`, `optimal_of_optimal2`).
* **Complete markets** (§28.3): Pareto optima are constant (`eq_28_3_3`, `pareto_weighted_max`,
  `pareto_optimal_const`); **Definition 1** and (28.3.4)–(28.3.5) (`definition_1_equilibrium`,
  `eq_28_3_4`, `eq_28_3_5`, `ad_unique`, `ad_pareto_optimal`); **Definition 2** and the
  **Ricardian Proposition** (`ricardian_allocation`, `ricardian_proposition`); one-period loans
  (`gov_pv_iff`, `gov_debt_eq_pv`, `loan_to_ad`, `ad_to_loan`, `ad_implementable`).
* **Monetary economy** (§28.4–28.5): **Definition 3**, (28.4.3)–(28.4.5)
  (`definition_3_equilibrium`, `definition_3_necessary`, `eq_28_4_4`, `eq_28_4_5`), the allocation
  is not Pareto optimal (`monetary_not_pareto`), Figure 28.4.1 (`fig_28_4_1_slopes`), the turnpike
  (`turnpike_endowment_east`, `turnpike_never_meet_again`).
* **Friedman rule** (§28.6): (28.6.1)–(28.6.3) (`eq_28_6_1`, `eq_28_6_2_exists`,
  `eq_28_6_3_iff`), equilibrium iff `1 + τ ≥ β` (`friedman_equilibrium`, `friedman_necessary`),
  welfare (`welfare_strictConcave_odd`, `welfare_odd_max`, `welfare_even_decreasing`,
  `prefer_zero_inflation`, `welfare_veil_max`, `friedman_rule`), Figure 28.6.1
  (`fig_28_6_1_inside`).
* **Inflationary finance and legal restrictions** (§28.7–28.8): **Definition 4**
  (`definition_4_equilibrium`, `power_definition_4`), (28.7.2)–(28.7.8) (`eq_28_7_2`, `eq_28_7_7`,
  `eq_28_7_8_of_root`), money demand corrected (`money_demand_strictMono`,
  `money_demand_strictAnti`, `money_demand_slope_misprint`, `fig_28_7_3_check`), uniqueness for
  `δ ≥ 1` and the Laffer curve for `δ < 1` (`revenue_unique`, `revenue_exists_gt_one`,
  `laffer_two_roots`), marginal rates of substitution and the Pareto-improving forced-saving
  scheme (`legal_mrs_even`, `legal_pareto_improvement`).
* **Two monies** (§28.9): (28.9.2)–(28.9.3), **Definition 5** and the **Exchange Rate
  Indeterminacy Proposition** (`eq_28_9_2`, `eq_28_9_3`, `definition_5_equilibrium`,
  `exchange_rate_indeterminacy`).
* **Commodity money** (§28.10): **Definition 6**, (28.10.1)–(28.10.3), both cases and existence of
  the run-down equilibrium (`commodity_case1`, `commodity_case2`, `definition_6_exists`), footnote 8
  (`fn_8_zero_holdings_even`), the virtue of fiat money (`fiat_virtue`).
* **Exercises 28.1–28.11** (`exercise_28_1` … `exercise_28_11_quantity_theory_fails`).

All names are in the namespace `LS.CreditCurrency`. The project depends on
`Extensions/EulerTransversality` (the tangent inequality) only.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basics](LSCreditCurrency/Basics.lean) | 23 | Preferences, endowments, the turnpike root, periodic sums (LS §28.2, p. 1172) |
| [Household](LSCreditCurrency/Household.lean) | 19 | The saving problem: sufficiency and necessity of (28.4.2), nominal budgets, two assets (LS §28.4, pp. 1177–1178) |
| [CompleteMarkets](LSCreditCurrency/CompleteMarkets.lean) | 18 | Pareto problem, Definition 1, (28.3.3)–(28.3.5), Definition 2, Ricardian proposition (LS §28.3, pp. 1172–1176) |
| [LoanMarkets](LSCreditCurrency/LoanMarkets.lean) | 9 | Government debt and one-period loans implement the AD allocation (LS §28.3.4, p. 1176) |
| [MonetaryEconomy](LSCreditCurrency/MonetaryEconomy.lean) | 13 | Definition 3, (28.4.3)–(28.4.5), Figure 28.4.1, the turnpike (LS §28.4–28.5, pp. 1177–1181) |
| [FriedmanRule](LSCreditCurrency/FriedmanRule.lean) | 21 | (28.6.1)–(28.6.4), welfare, Friedman's rule, Figure 28.6.1 (LS §28.6, pp. 1182–1185) |
| [InflationaryFinance](LSCreditCurrency/InflationaryFinance.lean) | 31 | Definition 4, (28.7.1)–(28.7.8), Laffer curve, legal restrictions (LS §28.7–28.8, pp. 1185–1192) |
| [TwoMoney](LSCreditCurrency/TwoMoney.lean) | 9 | (28.9.1)–(28.9.3), Definition 5, exchange-rate indeterminacy (LS §28.9, pp. 1193–1195) |
| [CommodityMoney](LSCreditCurrency/CommodityMoney.lean) | 30 | Definition 6, (28.10.1)–(28.10.3), the run-down equilibrium, fiat money (LS §28.10, pp. 1196–1199) |
| [Exercises](LSCreditCurrency/Exercises.lean) | 38 | Exercises 28.1–28.11 (LS pp. 1200–1206) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
