# Ljungqvist and Sargent Chapter 18: Incomplete Markets Models, in Lean

This is the `LjungqvistSargent/IncompleteMarkets` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 18 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 18 studies Bewley economies: a continuum of households self-insure with a single asset,
the savings policy and the income chain induce a stationary wealth distribution, and an interest
rate adjusts so that mean assets `Ea(r)` equal the net supply of capital, private IOUs, fiat money
or seigniorage-financed currency. The grid savings problem and its stacked Markov chain, Huggett's
and Aiyagari's definitions (with instances), natural and ad hoc borrowing limits, cash on hand,
the supermartingale `β^t(1 + r)^t u′(c_t)` and its three cases (case 3 almost surely, for i.i.d.
income), Aiyagari's `z_max` argument, Propositions 1–4, capital overaccumulation, fiat money,
seigniorage, interest on currency explicit and implicit, the two-period precautionary-saving
argument and HARA constants, the Krusell–Smith set-up, and the analytic parts of all seven
exercises are formalised. "The natural limit gives the highest rate" (Propositions 2 and 4) is
proved conditionally on the monotonicity of `Ea(r; φ)` in `φ`, which is beyond the text and
deferred. Five printed errors are corrected: the exchange-rate indeterminacy argument of §18.12
(the stationary budgets pin the exchange rate; Lean counterexample, and a corrected
non-stationary-composition indeterminacy), the income `y` missing from Exercise 18.4's Bellman
equation, the decision rule's arguments in the proof of Proposition 1, the `(1 + r₀)` factor in
Exercise 18.6(f) (Lean counterexample), and a figure cross-reference in §18.7; they are recorded
in [corrections](docs/corrections.md), and every book item is located in the
[source map](docs/source-map.md). The project depends on Miao's `IncompleteMarkets` and on LS
`SelfInsurance` (and, transitively, LS `Overview`). The library contains **156 theorems**.

* **Finite Bellman operators** (tools): the contraction, existence, uniqueness and value
  iteration (`fb_exists_unique`, `fb_value_iteration`, `fb_attained`).
* **The savings problem on a grid** (§18.2): (18.2.3) (`eq_18_2_3`, `sg_policy_exists`), (18.2.4)
  and the stacked chain (`eq_18_2_4`, `sg_chain_rowsum`, `sg_stationary_iff`, `sg_index`,
  `sg_stacked_stationary_iff`), Huggett's and Aiyagari's definitions (`SGHuggettEqm`,
  `sg_huggett_example`, `eq_18_2_5`, `SGAiyagariEqm`, `sg_aiyagari_example`), relaxation
  (`sg_relax_fixed_iff`, `sg_relax_lipschitz`).
* **The nonstochastic problem** (§18.4): (18.4.3)–(18.4.6) (`eq_18_4_3`, `eq_18_4_4`, `eq_18_4_5`,
  `eq_18_4_6`), the steady state (`ds_steady_state_lt`) and rolling over at `β(1 + r) = 1`
  (`ds_rollover`).
* **Borrowing limits** (§18.5): (18.5.1)–(18.5.6) (`eq_18_5_1`, `eq_18_5_2`, `bl_natural_iff`,
  `eq_18_5_4`, `eq_18_5_5`, `eq_18_5_6`, `bl_iid_value`).
* **Supermartingale convergence** (§18.5.2): (18.5.9) (`eq_18_5_9`, `sm_converges`), the three
  cases (`sm_case1`, `sm_case2_example`, `sm_case3_divergence`), `z_max`
  (`sm_zmax_contradiction`).
* **The `Ea(r)` curve and the Bewley models** (§18.6–§18.11): Propositions 1 and 2
  (`proposition_1`, `proposition_1_policy`, `proposition_2_lt`, `proposition_2_rho`,
  `proposition_2_highest`), (18.8.1), (18.9.1) (`eq_18_8_1`, `eq_18_9_1`), Huggett (`eq_18_10_1`),
  fiat money (`eq_18_10_2`, `ea_fiat_family`, `ea_fiat_none`), seigniorage (`eq_18_11_1`,
  `eq_18_11_2`, `ea_seign_selection`).
* **Exchange rates** (§18.12): (18.12.1)–(18.12.3) (`eq_18_12_1`, `xr_summed`), the correction
  (`xr_determinate`, `xr_book_claim_false`, `xr_indeterminate`).
* **Interest on currency** (§18.13): Propositions 3 and 4 (`proposition_3`, `proposition_4`),
  back-solving (`ic_backsolving`), the bound `M/p ≤ ws₁/r` (`ic_real_balances_le`), Friedman's
  rule (`ic_friedman`), implicit interest (`eq_18_13_1`, `ic_implicit_tax`).
* **Precautionary savings** (§18.14): `a₁ˢ > a₁ⁿ` (`ps_two_period`), quadratic utility
  (`ps_quadratic_no_precaution`), footnote 17 (`ps_footnote_17`), HARA constants
  (`ps_hara_quadratic`, `ps_hara_cara`, `ps_hara_crra`).
* **Krusell–Smith** (§18.15): (18.15.2)–(18.15.7) (`eq_18_15_2`, `eq_18_15_3`, `eq_18_15_7`),
  footnote 21 (`ks_labour_constant`), the recursive equilibrium (`ks_rce_example`), the
  least-squares fixed point (`ks_consistent_of_exact`).
* **Exercises 18.1–18.7**: coupled Bellman equations (`exercise_18_1_a`, `exercise_18_1_b`),
  mobility costs (`exercise_18_2_a`, `exercise_18_2_a_good`), the reservation wage and stationary
  unemployment (`exercise_18_3_a`, `exercise_18_3_b`, `exercise_18_3_c`), asset insurance
  (`exercise_18_4_bellman`, `exercise_18_4_budget`, `exercise_18_4_example`), Acemoglu–Shimer
  (`exercise_18_5_a`, `exercise_18_5_b`, `exercise_18_5_c`), the inverse probability integral
  transform (`exercise_18_6_galois`, `exercise_18_6_f_quantile`, `exercise_18_6_f`), real bills
  (`exercise_18_7_a`, `exercise_18_7_b`, `exercise_18_7_c`).

All names are in the namespace `LS.IncompleteMarkets`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basics](LSIncompleteMarkets/Basics.lean) | 10 | Finite discounted Bellman operators: contraction, existence, value iteration |
| [SavingsGrid](LSIncompleteMarkets/SavingsGrid.lean) | 20 | (18.2.3)–(18.2.5), the stacked chain, Huggett and Aiyagari definitions, relaxation (LS §18.2, pp. 787–794) |
| [Deterministic](LSIncompleteMarkets/Deterministic.lean) | 11 | (18.4.3)–(18.4.6), steady states, roll-over (LS §18.3–§18.4, pp. 794–796) |
| [BorrowingLimits](LSIncompleteMarkets/BorrowingLimits.lean) | 11 | (18.5.1)–(18.5.7), natural and ad hoc limits, cash on hand (LS §18.5, pp. 797–798) |
| [Supermartingale](LSIncompleteMarkets/Supermartingale.lean) | 9 | (18.5.8)–(18.5.9), the three cases, `z_max` (LS §18.5.2, pp. 799–800) |
| [EaCurve](LSIncompleteMarkets/EaCurve.lean) | 20 | Propositions 1–2, (18.8.1)–(18.11.2) (LS §18.6–§18.11, pp. 800–813) |
| [ExchangeRates](LSIncompleteMarkets/ExchangeRates.lean) | 9 | (18.12.1)–(18.12.3), indeterminacy corrected (LS §18.12, pp. 813–814) |
| [InterestOnCurrency](LSIncompleteMarkets/InterestOnCurrency.lean) | 16 | Propositions 3–4, back-solving, (18.13.1) (LS §18.13, pp. 815–819) |
| [Precautionary](LSIncompleteMarkets/Precautionary.lean) | 9 | Two-period precautionary saving, footnotes 17–18, HARA (LS §18.14, pp. 820–822) |
| [KrusellSmith](LSIncompleteMarkets/KrusellSmith.lean) | 8 | (18.15.2)–(18.15.9), the recursive equilibrium, the algorithm (LS §18.15, pp. 822–826) |
| [Exercises](LSIncompleteMarkets/Exercises.lean) | 33 | Exercises 18.1–18.7 (LS pp. 827–835) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
