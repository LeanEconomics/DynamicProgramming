# Ljungqvist and Sargent Chapter 11: Fiscal Policies in a Growth Model, in Lean

This is the `LjungqvistSargent/FiscalPoliciesGrowth` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 11 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 11 adds a government with exogenous purchases and flat-rate taxes on consumption, capital
income, labour income and lump-sum taxes to a nonstochastic growth model with time-0 trading. The
project formalises the chapter text: the term structure embedded in prices, the sequential
government budget and the irrelevance of the maturity structure of debt, the household's
no-arbitrage, user-cost and first-order conditions and the firm's zero-profit conditions, the
equilibrium Euler equation, steady states and the four tax doctrines (with sufficiency of Euler
and transversality for the planner). It also formalises the lag-operator linear approximation.
The solution (11.10.8) is proved to be the unique solution in weighted `ℓ²(β)` by inverting
`(1 − λ₁L)` forward, and the root classification of §11.10.2 is proved, with the "no
equilibrium" case corrected. The project further covers Hall's jump formulas and the state-space
form, the feedback coefficient `λ₂(γ)`, labour-augmenting growth, elastic labour supply with
Hansen–Rogerson preferences, the two-country model and log-linearisation. Four printed errors are
corrected with counterexamples: the closed form (11.10.16), the consumption-tax factor in
(11.13.10)–(11.13.11), the off-by-one shift matrices (11.10.14)–(11.10.15), and the §11.10.2
non-existence claim. They are recorded in [corrections](docs/corrections.md); every book item is
located in the [source map](docs/source-map.md). The analytic parts of Exercises 11.1–11.18 are
formalised as well; Exercises 11.11, 11.12, 11.15, 11.19 and 11.20 are figure-reading or
narrative. A false Inada condition in Exercise 11.18 is corrected with a counterexample. The
library contains **283 theorems**.

* **Term structure and government debt** (§11.3–§11.4): `q_t = q₀ exp(−t r_{0,t})` exactly for
  continuously compounded rates (`eq_11_3_2`, `eq_11_3_3`, `eq_11_3_1_approx`), equal holding
  returns across maturities (`ts_holding_return`), flat yield curves (`ts_flat_yield_curve`);
  (11.4.1)–(11.4.4) (`eq_11_4_1_deficit`, `eq_11_4_2`, `eq_11_4_4`, `footnote_5`), no-Ponzi
  (`gd_no_ponzi`), one-period debt, consols and maturity irrelevance (`gd_one_period_value`,
  `gd_consol_value`, `gd_net_return_independent`).
* **Household and firm** (§11.5): (11.5.1) (`eq_11_5_1`), no-arbitrage from bounded wealth
  (`eq_11_5_2`), user cost (`eq_11_5_4`), terminal condition (`eq_11_5_3`), (11.5.5a) necessary and
  sufficient (`eq_11_5_5a`, `hh_foc_sufficient`), (11.5.5b) (`eq_11_5_5b`); Euler's theorem and
  (11.5.7) (`firm_euler`, `eq_11_5_7`), the intensive form (`firm_partial_k`, `firm_partial_n`).
* **Equilibrium** (§11.6, §11.8): (11.6.2)–(11.6.3) (`eq_11_6_2`, `eq_11_6_3`), (11.6.8)
  (`eq_11_6_8e` … `eq_11_6_8h`), (11.6.9) (`eq_11_6_9`), steady states (`eq_11_6_7`,
  `eq_11_6_10`, `eq_cd_steady_state`, using AKMM's `lrRatio`); the four tax doctrines
  (`doctrine_1_planner_optimal`, `doctrine_1_timing`, `doctrine_2_const_tauc`,
  `doctrine_3_as_capital_tax`, `doctrine_4_steady_lower`).
* **Linear approximation** (§11.10): factorisation (`eq_11_10_4`, `eq_11_10_5`), the forward
  solution (`eq_11_10_8`), its `ℓ²(β)` existence and uniqueness (`la_solution_wl2`, `la_unique`,
  `la_split_exists_unique`, `la_p421_claim`), the root cases (`la_both_small`,
  `la_both_large_unique`, `la_both_large_printed_false`); the linearised coefficients and
  `λ₁λ₂ = 1/β` exactly without distortions (`lin_lambda_prod_planner`,
  `lin_lambda_prod_distorted`).
* **Hall, state space and `λ₂(γ)`** (§11.10.3–§11.10.6): (11.10.10)–(11.10.11) and Hall's
  formulas (`eq_11_10_10`, `hall_k_before`, `hall_k_after`), (11.10.13) (`eq_11_10_13a`,
  `eq_11_10_13c`), the shift matrices (`eq_11_10_14_printed_off_by_one`, `eq_11_10_14_corrected`,
  `eq_11_10_15`); the corrected (11.10.16) with monotonicity and limits (`eq_11_10_16`,
  `lam2_strictMonoOn`, `lam2_tendsto_zero`, `lam2_tendsto_one`, `eq_11_10_16_printed_false`).
* **Growth, elastic labour, two countries, log-linear** (§11.11–§11.13, 11.A): (11.11.4)–(11.11.9)
  and comparative statics in `µ` (`eq_11_11_8`, `growth_k_strictAnti`); (11.12.1)–(11.12.15),
  "g grows the economy" and "`τ_n` shrinks it" (`hr_g_grows`, `hr_tau_n_shrinks`);
  (11.13.1)–(11.13.19) (`eq_11_13_4`, `eq_11_13_10`, `eq_11_13_10_printed_false`, `tc_cons_gap`);
  (11.A.1)–(11.A.3) (`eq_11_A_1`, `eq_11_A_3`).

* **Exercises** (pp. 449–470): tax reforms with consumption, capital and lump-sum taxes
  (`exercise_11_1_e_transition`, `exercise_11_1_f`, `exercise_11_2_c_cons`,
  `exercise_11_2_d_infeasible`); investment-specific change (`exercise_11_3_a_foc`,
  `exercise_11_3_a_cons`, `exercise_11_3_b`); capital levies (`exercise_11_4_c_levy`,
  `exercise_11_4_d_distorts`); golden rule (`exercise_11_5_b_cons`); small open economies
  (`exercise_11_6_welfare`, `exercise_11_8_e_optimal`, `exercise_11_8_g_beats_shutdown`); a rise
  in `τ_k` and the role of `γ` (`exercise_11_7_b_cons`, `exercise_11_7_c`,
  `exercise_11_7_d_anticipation`); linear utility (`exercise_11_9_a_unique`,
  `exercise_11_9_b_unique`, `exercise_11_9_c`, `exercise_11_13_optimal`); the term structure
  (`exercise_11_10_a`, `exercise_11_10_d_rate`); lump-sum `g` and anticipated jumps
  (`exercise_11_14_d_paths_differ`, `exercise_11_17_anticipated`); habits
  (`exercise_11_18_c`, `exercise_11_18_printed_false`).

All names are in the namespace `LS.FiscalPoliciesGrowth`. The project imports AKMM's long-run
fiscal results (`AKMMFiscalPolicy`) and `concave_tangent` from `Extensions/EulerTransversality`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [TermStructure](LSFiscalPoliciesGrowth/TermStructure.lean) | 12 | Discount factors, (11.3.1)–(11.3.3), holding returns, flat yield curves (LS §11.3, pp. 394–395, 416) |
| [GovernmentDebt](LSFiscalPoliciesGrowth/GovernmentDebt.lean) | 13 | (11.4.1)–(11.4.6), footnote 5, no-Ponzi, maturity irrelevance (LS §11.4, pp. 395–399) |
| [Household](LSFiscalPoliciesGrowth/Household.lean) | 15 | (11.2.3), (11.5.1)–(11.5.6): no-arbitrage, user cost, first-order conditions (LS §11.5, pp. 399–402) |
| [Firm](LSFiscalPoliciesGrowth/Firm.lean) | 8 | Euler's theorem, (11.5.7), intensive form (LS pp. 403–404, 431) |
| [Equilibrium](LSFiscalPoliciesGrowth/Equilibrium.lean) | 18 | (11.6.1)–(11.6.10), steady states (LS §11.6, pp. 403–408) |
| [TaxDoctrines](LSFiscalPoliciesGrowth/TaxDoctrines.lean) | 10 | The four doctrines, planner sufficiency (LS §11.8, p. 410) |
| [LagOperator](LSFiscalPoliciesGrowth/LagOperator.lean) | 37 | (11.10.2)–(11.10.8), weighted-`ℓ²` existence and uniqueness, §11.10.1–§11.10.2 (LS pp. 418–422) |
| [Linearisation](LSFiscalPoliciesGrowth/Linearisation.lean) | 8 | Coefficients of (11.10.1), `λ₁λ₂` with and without distortions (LS pp. 419–422) |
| [Lambda2](LSFiscalPoliciesGrowth/Lambda2.lean) | 12 | Corrected (11.10.16), monotonicity, limits (LS §11.10.6, pp. 424–425) |
| [HallJumps](LSFiscalPoliciesGrowth/HallJumps.lean) | 20 | (11.10.9)–(11.10.15), Hall's formulas, state-space form (LS pp. 422–424) |
| [Growth](LSFiscalPoliciesGrowth/Growth.lean) | 8 | (11.11.1)–(11.11.9), comparative statics in `µ` (LS §11.11, pp. 426–428) |
| [ElasticLabor](LSFiscalPoliciesGrowth/ElasticLabor.lean) | 15 | (11.12.1)–(11.12.15), Hansen–Rogerson steady states (LS §11.12, pp. 430–436) |
| [TwoCountry](LSFiscalPoliciesGrowth/TwoCountry.lean) | 17 | (11.13.1)–(11.13.19) (LS §11.13, pp. 436–440) |
| [LogLinear](LSFiscalPoliciesGrowth/LogLinear.lean) | 4 | (11.A.1)–(11.A.3) (LS Appendix 11.A, pp. 448–449) |
| [Exercises1](LSFiscalPoliciesGrowth/Exercises1.lean) | 17 | Cobb–Douglas steady state; Exercises 11.1–11.2, tax reforms (LS pp. 449–452) |
| [Exercises2](LSFiscalPoliciesGrowth/Exercises2.lean) | 12 | Exercises 11.3–11.4, investment-specific change and capital levy (LS pp. 453–455) |
| [Exercises3](LSFiscalPoliciesGrowth/Exercises3.lean) | 13 | Exercises 11.5–11.6, golden rule, jump in `g`, open economy (LS pp. 456–458) |
| [Exercises4](LSFiscalPoliciesGrowth/Exercises4.lean) | 14 | Exercises 11.7–11.8, rise in `τ_k`, trade and growth II (LS pp. 458–461) |
| [Exercises5](LSFiscalPoliciesGrowth/Exercises5.lean) | 12 | Exercises 11.9–11.10, linear utility, term structure (LS pp. 461–463) |
| [Exercises6](LSFiscalPoliciesGrowth/Exercises6.lean) | 9 | Exercise 11.13, most-rapid approach with linear utility (LS pp. 464–465) |
| [Exercises7](LSFiscalPoliciesGrowth/Exercises7.lean) | 9 | Exercises 11.14, 11.16–11.18, saving rate, anticipated `g`, habits (LS pp. 465–469) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
