# Ljungqvist and Sargent Chapter 1: Overview, in Lean

This is the `LjungqvistSargent/Overview` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 1 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 1 is a tour of the book organised around the consumption Euler inequality (1.3.3) and the
recursive representation of history-dependent plans. It has no numbered theorems and no exercises;
the precise claims and derivations it makes are formalised: the Hall martingale and the annuity
rule (1.3.5) with Ricardian and certainty equivalence, marginal utility as a convergent nonnegative
supermartingale, complete-markets insurance with `Q = βπ`, the growth steady states (1.3.9) and
(1.3.11) and the Chamley–Judd limit, stochastic-discount-factor pricing and the bound (1.3.19),
and the value decomposition (1.4.6) of a history-dependent allocation rule with the
promise-keeping, participation and truth-telling constraints. Two claims are false as printed and
are corrected with Lean counterexamples (the divergence step of footnote 3 and (1.3.9) with
varying leisure); the corrections are recorded in [corrections](docs/corrections.md), and every
book item is located in the [source map](docs/source-map.md). The project depends on Miao's
`CompleteMarkets` and `RationalExpectations`. The library contains **56 theorems**.

* **The savings problem and precautionary saving** (§1.3–1.3.2): the ratio and multiplied forms
  of (1.3.3) (`eq_1_3_3_le_iff`, `eq_1_3_3_eq_iff`); consumption a martingale under quadratic
  utility (`eq_1_3_4`, `eq_1_3_4_martingale`); marginal utility a nonnegative supermartingale
  that converges almost surely (`overview_supermartingale`, `overview_fn3_supermartingale`,
  `overview_marginal_utility_converges`); no divergence without income risk
  (`overview_fn3_counterexample`).
* **Permanent income** (§1.3.1): `c_t = (r/(1+r))(∑_j (1+r)^{-j} E_t y_{t+j} + A_t)` from the
  martingale property, the budget constraints and the boundary condition (`eq_1_3_5`,
  `eq_1_3_5_book`, `overview_human_wealth_tendsto`), Ricardian and certainty equivalence
  (`overview_ricardian`, `overview_certainty_equivalence`).
* **Complete markets** (§1.3.3): the Arrow-security first-order condition (`eq_1_3_6`), the
  risk-free rate (`eq_1_3_6_sum`, `overview_fn6`), and with no aggregate risk `Q = βπ` and
  constant individual consumption (`eq_1_3_7`, `eq_1_3_7_constant`).
* **Growth and optimal taxation** (§1.3.6–1.3.7): `F_K = f'(k)` (`overview_crs_marginal_product`),
  (1.3.9) and (1.3.11) (`eq_1_3_9`, `eq_1_3_11`, `eq_1_3_9_counterexample`), taxes lower capital
  (`overview_tax_lowers_capital`), and Chamley–Judd `τ_k = 0` in the limit
  (`overview_chamley_judd`).
* **Asset pricing** (§1.3.8–1.3.9): Lucas's functional equation (`eq_1_3_14`), the SDF
  (`eq_1_3_17`, `eq_1_3_18`, `overview_riskfree_price`) and the bound (1.3.19) with an instance
  attaining it (`eq_1_3_19`, `eq_1_3_19_tight`).
* **Recursive methods** (§1.4): assets encode history (`overview_assets_encode_history`); the
  recursive decomposition of the value of an allocation rule (`eq_1_4_6`, `eq_1_4_6_hasSum`,
  `eq_1_4_7`); the value of autarky and the autarky contract (`overview_autarky_value`,
  `overview_autarky_contract`); truth-telling with report-independent continuation values gives
  no insurance (`overview_truthTelling_constant_w`).

All names are in the namespace `LS.Overview`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [SavingsProblem](LSOverview/SavingsProblem.lean) | 9 | (1.3.3), (1.3.4), the precautionary supermartingale, footnote 3 (LS §1.3–1.3.2, pp. 4–7) |
| [PermanentIncome](LSOverview/PermanentIncome.lean) | 9 | (1.3.5), Ricardian and certainty equivalence (LS §1.3.1, p. 5) |
| [CompleteMarketsPreview](LSOverview/CompleteMarketsPreview.lean) | 6 | (1.3.6)–(1.3.7), footnotes 5–6 (LS §1.3.3, pp. 7–8) |
| [Growth](LSOverview/Growth.lean) | 9 | (1.3.8)–(1.3.13), Chamley–Judd (LS §1.3.6–1.3.7, pp. 11–13) |
| [AssetPricing](LSOverview/AssetPricing.lean) | 6 | (1.3.14)–(1.3.19) (LS §1.3.8–1.3.9, pp. 13–15) |
| [HistoryDependence](LSOverview/HistoryDependence.lean) | 17 | (1.4.1), (1.4.5)–(1.4.7), (1.4.10)–(1.4.12) (LS §1.4, pp. 16–25) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
