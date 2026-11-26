# Ljungqvist and Sargent Chapter 13: Asset Pricing Theory, in Lean

This is the `LjungqvistSargent/AssetPricingTheory` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 13 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by the printed pages (pp. 503–548). Run the commands below from this
directory. [Return to the library index](../../README.md).

Chapter 13 prices assets from consumers' Euler equations: Hall's martingale and the
efficient-markets martingale with its class of bubble solutions, the equivalent martingale
measure and risk-neutral option pricing, Lucas's tree economy without bubbles and three closed
forms, the term structure of interest rates, state-contingent prices for insurance, lotteries and
the Modigliani–Miller theorem, the Ricardian proposition on an event tree and Bohn's example of
fiscal sustainability, the Harrison–Kreps model of heterogeneous beliefs, and the Gaussian
linear-quadratic model, with Exercises 13.1–13.5. The finite-state statements are proved for
finite Markov chains and finite-branching event trees, the bubble class (13.3.4) on a filtered
probability space. Four printed errors are corrected: the discount factor of the option price
(13.4.10) (with a Lean counterexample), an index in (13.4.6c), the summation index of fn. 9, and
the justification of (13.10.16) in fn. 20, which needs `u(0) ≥ 0` and fails for the CRRA utility
used next (counterexample, and a correct route); see [corrections](docs/corrections.md). Table
13.A.1 is verified exactly. Narrative, figures and Matlab are listed as not formalised in the
[source map](docs/source-map.md). The project depends on AKMM's `AssetPrices`,
Sargent–Stachurski's `StochasticDiscounting`, SLP's `MathematicalPreliminaries` (Blackwell's
theorem) and Ljungqvist–Sargent's `CompleteMarkets`. The library contains **183 theorems**.

* **Tools**: `E xz = ExEz + cov` (`apb_E_mul_eq_add_cov`), the comparison principle for
  stochastic matrices (`apb_nonneg_of_le_mulVec`), vanishing remainders
  (`apb_tendsto_pow_mulVec`), sup-norm contractions (`apb_exists_unique_fixed`) and Jensen's
  inequality for `1/y` (`apb_jensen_inv`).
* **Euler equations and martingales** (§§13.2–13.3): (13.2.4)–(13.2.5) as first-order conditions
  (`eq_13_2_4`, `eq_13_2_5`), Hall (`eq_13_3_1`, `eq_13_3_1_crra`), (13.3.2)–(13.3.3)
  (`eq_13_3_2`, `eq_13_3_3`), the bubble class (13.3.4) as a martingale characterisation
  (`eq_13_3_4`), and a bubble that solves (13.3.3) but violates the TVC (`eu_bubble_solves`,
  `eu_bubble_violates_tvc`).
* **Equivalent martingale measure** (§13.4): the twisted kernel is a transition density equivalent
  to `π` (`eq_13_4_5a`, `emm_twist_pos_iff`, `eq_13_4_5b`), risk-neutral pricing (`eq_13_4_2`,
  `eq_13_4_3`, `eq_13_4_9`), deflated prices are martingales (`eq_13_4_6`, `eq_13_4_8`), the
  option price corrected (`eq_13_4_10`, `eq_13_4_10_printed_counterexample`), fn. 9
  (`fn9_one_step`, `fn9_martingale`).
* **Lucas's tree** (§§13.5–13.7): (13.5.1)–(13.5.2), the iterated Euler equation and no bubbles
  (`eq_13_6_1`, `eq_13_6_2`), `ρ(βP) = β` and the Neumann series (`fn13_specRad`, `fn13_neumann`),
  `v = (I − βP)⁻¹α` (`eq_13_7_3`, `lt_price_exists`), log utility (`eq_13_7_1`), growth
  (`eq_13_7_4`, `lt_growth_unique`, `lt_growth_iff`, `lt_growth_rowsum`).
* **Term structure** (§13.8): (13.8.5)–(13.8.8) (`eq_13_8_5`, `eq_13_8_6`, `eq_13_8_7_rec`,
  `eq_13_8_8`), i.i.d. yields and the upward-sloping case (`ts_iid_yield_rel`, `ts_iid_upward`),
  the covariance premium (`eq_13_8_9`) and the pure expectations theory
  (`ts_expectations_linear`, `ts_expectations_certain`).
* **State-contingent prices** (§13.9): `Qⱼ` (`sc_Q_succ`), insurance (`eq_13_9_4`,
  `sc_insurance_premium`, `eq_13_9_5`), lotteries (`eq_13_9_7`), Modigliani–Miller
  (`eq_13_9_10`, `sc_modigliani_miller`) and the log/i.i.d. leverage results (`eq_13_9_12` …
  `eq_13_9_16`, `sc_equity_return_mono`).
* **Ricardian proposition** (§13.10.1): present-value consolidation on the event tree
  (`ric_iterate`, `eq_13_10_9`, `ric_PV_markov`, `ric_surplus_somewhere`, `eq_13_10_13`),
  (13.10.14) and the proposition (`eq_13_10_14`, `ric_equilibrium_budget`), (13.10.15)
  (`eq_13_10_15`), fn. 19 (`fn19_history_independent`).
* **Bohn's example** (§13.10.2): the TVC (`eq_13_10_17_identity`, `eq_13_10_17`), fn. 20
  corrected (`fn20_concave`, `fn20_counterexample`, `fn20_crra`, `fn20_log`), `R_j = R₁^j`
  (`bohn_Rinv_pow`), (13.10.19)–(13.10.20) (`eq_13_10_19`, `eq_13_10_20`, `eq_13_10_20_sign`),
  the covariance terms (`bohn_cov_sum_pos`), Fig. 13.10.1's claims (`fig_13_10_1_neutral`,
  `fig_13_10_1_certain`, `fig_13_10_1_below`).
* **Harrison–Kreps** (Appendix A): (13.A.1) (`eq_13_A_1`), the optimistic and pessimistic
  operators satisfy Blackwell's conditions and have unique fixed points (`hk_Tmax_contraction`,
  `hk_Tmax_fixed`, `hk_Tmin_fixed`), the bubble ordering (`hk_le_max_price`, `hk_min_price_le`)
  and Table 13.A.1 exactly (`hk_table_p`, `hk_table_pcheck`, `hk_table_rounding`).
* **Gaussian model** (Appendix B): (13.B.5), (13.B.9) and the Lyapunov equations (13.B.11) as the
  Bellman identity of the quadratic value (`eq_13_B_5`, `eq_13_B_9`, `eq_13_B_11`,
  `eq_13_B_11_sigma`).
* **Exercises 13.1–13.5**: Arrow prices and the resolvent formula, the weighted contraction for
  the call option (13.1); the two Harrison–Kreps tables and Blackwell's conditions (13.2); the
  consol, its call and put (13.3); the deterministic and stochastic baby Lucas models (13.4,
  13.5).

All names are in the namespace `LS.AssetPricingTheory`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basics](LSAssetPricingTheory/Basics.lean) | 11 | Expectations and covariances, comparison, contractions, Jensen (LS pp. 506, 523) |
| [Euler](LSAssetPricingTheory/Euler.lean) | 9 | (13.2.4)–(13.2.5), Hall, (13.3.2)–(13.3.4), bubbles (LS §§13.2–13.3, pp. 504–507) |
| [EquivalentMartingale](LSAssetPricingTheory/EquivalentMartingale.lean) | 13 | (13.4.1)–(13.4.10), fn. 9 (LS §13.4, pp. 508–510) |
| [LucasTree](LSAssetPricingTheory/LucasTree.lean) | 18 | (13.5.1)–(13.7.4), fn. 13 (LS §§13.5–13.7, pp. 511–516) |
| [TermStructure](LSAssetPricingTheory/TermStructure.lean) | 10 | (13.8.5)–(13.8.9) (LS §13.8, pp. 516–518) |
| [StateContingent](LSAssetPricingTheory/StateContingent.lean) | 21 | (13.9.1)–(13.9.16): insurance, lotteries, Modigliani–Miller (LS §13.9, pp. 519–524) |
| [Ricardian](LSAssetPricingTheory/Ricardian.lean) | 20 | (13.10.1)–(13.10.15), the Ricardian Proposition, fns. 17, 19 (LS §13.10.1, pp. 524–530) |
| [Bohn](LSAssetPricingTheory/Bohn.lean) | 23 | (13.10.16)–(13.10.20), fn. 20, Fig. 13.10.1 (LS §13.10.2, pp. 531–535) |
| [HarrisonKreps](LSAssetPricingTheory/HarrisonKreps.lean) | 22 | (13.A.1)–(13.A.4), Table 13.A.1 (LS Appendix A, pp. 535–541) |
| [Gaussian](LSAssetPricingTheory/Gaussian.lean) | 10 | (13.B.4)–(13.B.11) (LS Appendix B, pp. 541–543) |
| [Exercises](LSAssetPricingTheory/Exercises.lean) | 26 | Exercises 13.1–13.5 (LS pp. 544–548) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
