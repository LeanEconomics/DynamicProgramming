# Ljungqvist and Sargent Chapter 17: Self-Insurance, in Lean

This is the `LjungqvistSargent/SelfInsurance` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 17 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 17 studies the savings problem of a consumer who can hold only a risk-free asset, with
`β(1 + r) = 1`: under certainty and the natural borrowing limit consumption is constant; under
the no-borrowing constraint it is a nondecreasing step function converging to the highest annuity
value of future income (Proposition 1); with quadratic utility it is a martingale; with i.i.d.
income and marginal utility positive, the supermartingale convergence theorem forces assets and
consumption to diverge to infinity. Proposition 1 and its proof, the derivations of §17.3–§17.5,
the ratchet inequality (17.7.1), the two-step analysis of endogenous labour supply in §17.8, the
appendix theorem and the analytic parts of all five exercises are formalised. The almost sure
divergence at `βR = 1`, which the book argues informally and Miao leaves unformalised, is proved
on the path space of i.i.d. income (supermartingale convergence, independence and the second
Borel–Cantelli lemma). Four printed errors are corrected: the jump dates of consumption are
record dates of `x_t` but not conversely (a Lean counterexample), the range of `β` in (17.8.1),
the argument of `J₁` in (17.8.11), and the policy arguments in Zhu's proposition; they are
recorded in [corrections](docs/corrections.md), and every book item is located in the
[source map](docs/source-map.md). Chamberlain and Wilson's Proposition 2 for general endowment
processes is beyond the text and deferred. The project depends on Miao's `IncompleteMarkets` and
on LS `Overview`. The library contains **161 theorems**.

* **Natural borrowing limit** (§17.3): the natural debt limit and its maximality (`eq_17_3_3`,
  `nl_debt_le_limit`), the present-value budget (`eq_17_3_4`), constant consumption and its debt
  (`eq_17_3_5`–`eq_17_3_7`, `nl_constant_debt_eq`), and its optimality (`nl_constant_optimal`).
* **No borrowing and Proposition 1** (§17.3.1): (17.2.2) (`eq_17_2_2`), (17.3.8) and conditions
  (a)/(b) by two-date perturbations (`eq_17_3_8`, `nb_conditions_ab`), the `c^ε` construction
  (`nb_sav_small`), (17.3.9)–(17.3.11) (`eq_17_3_9`, `eq_17_3_10`, `eq_17_3_11`),
  **Proposition 1** (`proposition_1`), jump dates are record dates (`nb_jump_is_record`) but not
  conversely (`nb_record_not_jump`), and sufficiency (`nb_no_improve`, `nb_sufficiency`).
* **Periodic endowment** (§17.3.2): (17.3.13) (`eq_17_3_13`), the optimal plan and assets
  (`nb_periodic_optimal`, `nb_periodic_assets`, `nb_periodic_limit`).
* **Quadratic preferences** (§17.4): (17.4.1)–(17.4.6) (`qd_tv_of_sq`, `eq_17_4_2`–`eq_17_4_6`),
  cointegration (`qd_cointegration`).
* **The i.i.d. case** (§17.2, §17.5): the Bellman equation and Euler inequalities in Miao's
  model (`eq_17_2_3`, `eq_17_5_1`, `eq_17_5_2`, `eq_17_5_4`), non-monotone assets (`eq_17_5_3`),
  `c(a) ≥ (1 − β)a + βa_min` (`iid_cons_lower`), the supermartingale on the path space
  (`iid_supermartingale`), and **almost sure divergence** of assets and consumption with
  `u'(c_t) → 0` (`iid_divergence`); a closed-form solution showing the regularity hypothesis is
  consistent and that income risk is needed (`iidSqrtSolution`, `iid_instance_no_divergence`).
* **Intuition** (§17.7): Jensen with convex marginal utility and (17.7.1) (`int_jensen`,
  `eq_17_7_1`).
* **Endogenous labour supply** (§17.8): (17.8.1) corrected (`eq_17_8_1`,
  `lab_eq_17_8_1_divergent`), the static first-order condition (`eq_17_8_5`), the envelope
  formulas (17.8.6) and (17.8.10) (`eq_17_8_6`, `eq_17_8_10`), (17.8.11) corrected
  (`eq_17_8_11`, `lab_eq_17_8_11_counterexample`), (17.8.12) (`eq_17_8_12`), the two cases
  (`lab_case_1`, `lab_case_2`), Assumption A4 (`lab_mrs_increasing_c`, `lab_mrs_decreasing_h`,
  `lab_A4'_implies_A4`) and GHH preferences (`lab_ghh_mrs`).
* **Appendix A**: the supermartingale convergence theorem (`theorem_17_A`).
* **Exercises 17.1–17.5**: `exercise_17_1_a`–`exercise_17_1_de_optimal`,
  `exercise_17_2_b`–`exercise_17_2_e`, `exercise_17_3_a`–`exercise_17_3_c`,
  `exercise_17_4_b`–`exercise_17_4_d`, `exercise_17_5_a`, `exercise_17_5_a_euler`.

All names are in the namespace `LS.SelfInsurance`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [NaturalLimit](LSSelfInsurance/NaturalLimit.lean) | 15 | (17.3.1)–(17.3.7): natural debt limit, perfect smoothing (LS §17.3, pp. 761–763) |
| [NoBorrowing](LSSelfInsurance/NoBorrowing.lean) | 16 | (17.2.2), (17.3.8), (17.3.11), conditions (a)/(b), perturbations (LS §17.3.1, pp. 763–766) |
| [Proposition1](LSSelfInsurance/Proposition1.lean) | 13 | (17.3.9)–(17.3.10), Proposition 1, record dates, sufficiency (LS §17.3.1, pp. 764–766) |
| [PeriodicEndowment](LSSelfInsurance/PeriodicEndowment.lean) | 11 | Sufficiency, the record-date counterexample, (17.3.13) (LS §17.3.1–§17.3.2, pp. 766–767) |
| [Quadratic](LSSelfInsurance/Quadratic.lean) | 9 | (17.4.1)–(17.4.6), the permanent income benchmark (LS §17.4, pp. 767–769) |
| [Intuition](LSSelfInsurance/Intuition.lean) | 4 | Jensen and (17.7.1) (LS §17.7, pp. 772–773) |
| [LaborSupply](LSSelfInsurance/LaborSupply.lean) | 22 | (17.8.1)–(17.8.12), A4, footnote 11 (LS §17.8, pp. 774–777) |
| [Appendix](LSSelfInsurance/Appendix.lean) | 3 | Supermartingale convergence theorem (LS App. A, p. 779) |
| [IIDEuler](LSSelfInsurance/IIDEuler.lean) | 12 | (17.2.3), (17.5.1)–(17.5.4), consumption bound (LS §17.2, §17.5, pp. 760, 769–770) |
| [IIDInstance](LSSelfInsurance/IIDInstance.lean) | 6 | A closed-form solution with degenerate income (LS §17.2, p. 760) |
| [IIDPath](LSSelfInsurance/IIDPath.lean) | 13 | Optimal asset paths and their pathwise divergence (LS §17.5, p. 770) |
| [IIDDivergence](LSSelfInsurance/IIDDivergence.lean) | 14 | Supermartingale, Borel–Cantelli, almost sure divergence (LS §17.5, pp. 769–771) |
| [Exercises](LSSelfInsurance/Exercises.lean) | 23 | Exercises 17.1–17.5 (LS pp. 779–783) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
