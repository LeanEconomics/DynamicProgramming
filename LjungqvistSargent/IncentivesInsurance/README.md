# Ljungqvist and Sargent Chapter 21: Incentives and Insurance, in Lean

This is the `LjungqvistSargent/IncentivesInsurance` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 21 of Lars Ljungqvist and Thomas J. Sargent, *Recursive Macroeconomic Theory*, 4th edition
(MIT Press, 2018), cited by the printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 21 studies a moneylender who insures villagers with i.i.d. endowments under three
frictions: one-sided lack of commitment (Thomas–Worrall 1988, Kocherlakota), private information
(Thomas–Worrall 1990) and unobservable storage (Allen, Cole–Kocherlakota). For one-sided
commitment the library proves the backward recursion and closed forms (21.3.21)–(21.3.27), the
profit recursion and **`P(v_aut) > 0`** through an explicit decomposition of the contract into
"limited obligations", global strict concavity and `C¹` of `P` assembled from its pieces
(21.3.32)–(21.3.36), optimality of the closed-form contract in (21.3.4), the
cross-section distribution and the bank-balance dynamics (21.3.37)–(21.3.42), the first-order
characterisation (21.3.10)–(21.3.20) with a sufficiency theorem, and Marcet and Marimon's
Lagrangian (21.4.3)–(21.4.6). The Thomas–Worrall (1990) block reuses Miao's Chapter 22 and adds
the martingale step (21.5.14), the limits of `P'` at the ends of the domain, and footnote 8. For
hidden storage it proves Proposition 1, the incentive compatibility of the borrowing-and-lending
allocation for every horizon, the two-period first-order characterisation of (P2), the step
`δ > Rε` and the savings Lemma, and the decentralisation (21.6.14)–(21.6.16); the Phelan–Townsend
step is shown to be a linear program. Printed errors corrected: the exponent of `K*_t` (p. 918),
the factor `½` in footnote 8, `b_min` and `y_S − a` in Exercise 21.4, `ω` in Exercise 21.3 and
`Π(c, w', q|a)` before (21.A.6); see [corrections](docs/corrections.md) and the
[source map](docs/source-map.md). The general-horizon Cole–Kocherlakota theorem is only cited in the
book and is deferred. The project depends on Miao's `RecursiveContracts`. The library contains **142 theorems**.

* **Environment and closed forms** (§21.2, §21.3.3): `eq_21_2_2`, `eq_21_3_2`, the recursion and its
  solution (`eq_21_3_22a`, `eq_21_3_22b`, `eq_21_3_21b`, `eq_21_3_24`, `eq_21_3_25`), `v₀ = v_aut`
  (`eq_21_3_23`), monotonicity (`os_strictMono`, `os_uc_lt`), contracts above `v_aut`
  (`eq_21_3_26`, `eq_21_3_36`, `os_low_states_PC`, `os_constant_contract`) and the record summary
  (`eq_21_3_27a`, `eq_21_3_27b`).
* **Recursive formulation** (§21.3.2): `rc_feasible`, `rc_lagr`, `eq_21_3_10`–`eq_21_3_13`,
  `rc_binding`, amnesia `eq_21_3_16`, `eq_21_3_17`, the policy `eq_21_3_18_19`, the cutoff
  `eq_21_3_20`, and `rc_sufficiency`.
* **Global value function and optimality** (§21.3.3–§21.3.5): `gc_tangent`, `gc_P_tangent`,
  **`gc_P_strictConcave`**, **`gc_contract_optimal`**.
* **Profits** (§21.3.4): `eq_21_3_28a`, `eq_21_3_28b`, `eq_21_3_29`–`eq_21_3_31`, `pr_Pvaut_eq`,
  **`pr_Pvaut_pos`** (instance `pr_Pvaut_pos_log`), `pr_zero_profit`, `pr_P_S_pos_iff`,
  `pr_exists_c`.
* **Concavity** (§21.3.5): `eq_21_3_33`, `eq_21_3_34a`, `eq_21_3_34b`, `eq_21_3_35a`,
  `eq_21_3_35b`, `cv_P_spec`, `eq_21_3_36_value`, `eq_21_3_36_deriv`.
* **Many households** (§21.3.6): `eq_21_3_38`–`eq_21_3_42`, `bb_R_tendsto`,
  `bb_B_tendsto_of_zero`, `bb_B_tendsto_atTop`, `bb_prob_cS_tendsto`.
* **Lagrangian method** (§21.4): `eq_21_4_3`, `eq_21_4_3_finite`, `eq_21_4_4`, `eq_21_4_5`,
  `eq_21_4_6a`, `lg_consumption_path`.
* **Asymmetric information** (§21.5): `eq_21_5_1`, `eq_21_5_6`, `ai_monotone`, `ai_local_enough`,
  `ai_proposition_concave`, `ai_coinsurance`, `eq_21_5_14`, `ai_no_ic_binding`,
  `ai_deriv_tendsto_atBot`, `ai_deriv_tendsto_vmax`, `ai_footnote_8`.
* **Unobservable storage** (§21.6): `proposition_21_6_1`, `hs_Kstar_spec`, `hs_cstar_IC`,
  `eq_21_6_8_9`, `hs_P2_unique`, `hs_P2_optimal`, `eq_21_6_12`, `hs_lemma`, `eq_21_6_16`.
* **Appendix 21.A**: `eq_21_A_6`, `pt_linear`, `pt_feasible_convex`.
* **Exercises 21.1–21.5**: `exercise_21_1_ab`, `exercise_21_1_c`, `exercise_21_4_a`,
  `exercise_21_4_b_bmin`, `exercise_21_4_extract`, `exercise_21_5_a`, `exercise_21_5_c`,
  `exercise_21_5_d`.

All names are in the namespace `LS.IncentivesInsurance`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [ClosedForm](LSIncentivesInsurance/ClosedForm.lean) | 28 | (21.2.2), (21.3.2), (21.3.21)–(21.3.27), (21.3.32), (21.3.36) (LS §21.2, §21.3.3, pp. 872–886) |
| [Profits](LSIncentivesInsurance/Profits.lean) | 21 | (21.3.28)–(21.3.31), `P(v_aut) > 0`, zero profit, `v_pool` (LS §21.3.4, pp. 886–888) |
| [RecursiveLC](LSIncentivesInsurance/RecursiveLC.lean) | 12 | (21.3.4)–(21.3.20) and sufficiency (LS §21.3.2, pp. 877–883) |
| [Concavity](LSIncentivesInsurance/Concavity.lean) | 10 | (21.3.33)–(21.3.36): piecewise strict concavity and `C¹` (LS §21.3.5, pp. 889–890) |
| [GlobalContract](LSIncentivesInsurance/GlobalContract.lean) | 13 | Gluing, global strict concavity of `P`, optimality of the closed-form contract in (21.3.4) (LS §21.3.3–§21.3.5, pp. 883–890) |
| [BankBalance](LSIncentivesInsurance/BankBalance.lean) | 13 | (21.3.37)–(21.3.42): distributions and the bank balance (LS §21.3.6, pp. 890–893) |
| [Lagrangian](LSIncentivesInsurance/Lagrangian.lean) | 7 | (21.4.3)–(21.4.6) (LS §21.4, pp. 893–897) |
| [PrivateInfo](LSIncentivesInsurance/PrivateInfo.lean) | 15 | (21.5.1)–(21.5.14), limits of `P'`, footnote 8 (LS §21.5, pp. 897–908) |
| [HiddenStorage](LSIncentivesInsurance/HiddenStorage.lean) | 6 | (21.6.1)–(21.6.7), Proposition 1, `K*`, IC of `c*`, (21.6.14)–(21.6.16) (LS §21.6, pp. 909–921) |
| [StorageTwoPeriod](LSIncentivesInsurance/StorageTwoPeriod.lean) | 5 | (21.6.8)–(21.6.12), (P2) for `T = 2`, the Lemma (LS §21.6.3–§21.6.4, pp. 912–919) |
| [PhelanTownsend](LSIncentivesInsurance/PhelanTownsend.lean) | 3 | (21.A.1)–(21.A.7) (LS Appendix 21.A, pp. 922–925) |
| [Exercises](LSIncentivesInsurance/Exercises.lean) | 9 | Exercises 21.1, 21.4, 21.5 (LS pp. 926–932) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
