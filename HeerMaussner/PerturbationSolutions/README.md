# Heer and Maußner Chapter 3: Perturbation Methods, Solutions, in Lean

This is the `HeerMaussner/PerturbationSolutions` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 3 of Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling:
Computational Methods and Applications*, 3rd edition (Springer, 2024), printed pp. 119–154, with
Appendices A.5–A.6, cited by printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

Chapter 3 computes the first-, second- and third-order perturbation solutions of the canonical
DSGE model of Chapter 2. Formalised: the BA model and Klein's QZ solution, with existence when
`V_ww` is invertible, stability, and (beyond the text) uniqueness of the stable solution and its
independence of the QZ factorisation, starting from the sorted QZ form of Chapter 12; the
reduction of the static equations and the QR-pivoted reordering; the separate computation of the
deterministic and stochastic components by the Schur and the QZ routes, with the Sylvester
equation (3.22) and the row recursion (3.29); the second-order system (3.42) derived from the chain
rule (2.34), its vec and generalised Sylvester forms; the `σσ` system (3.53) with the trace and
`trm` expectations; the third-order system (3.55a) derived from Binning's rule (2.35), the
state-dependent uncertainty system (3.60) and the role of the third moments in (3.61); and the
unique solvability of the Sylvester equation and of the second- and third-order systems through
Kronecker spectra. The chapter has no numbered theorems and no Problems. Five printed errors are
corrected (and the notation slips of §3.4 noted), with Lean counterexamples to the signs in (3.9b)–(3.9c), the printed form of (3.22),
the sign in (3.25) and the solvability condition stated for (3.29), as recorded in
[corrections](docs/corrections.md). The project depends on `HMPerturbationTools` and
`HMLinearAlgebra`. The library
contains **105 theorems**.

* **Sylvester equations** (§3.2.4, pp. 128–130): stability (`IsStableMat`), the row recursion
  (3.29) (`gsyl_row`, `gsyl_homog`, `gsyl_existsUnique`, `eq_3_29`, `gsyl_unit_of_stable`,
  `eq_3_29_printed_condition_false`), (3.22) (`eq_3_22`, `eq_3_22_printed_false`, `eq_3_22_vec`),
  (3.28) (`eq_3_28_vec`, `eq_3_28_sylvester`) and Sylvester's theorem
  (`sylvester_bijective_iff`, `sylvester_kron_isUnit_iff`).
* **Klein's method** (§3.2.1–§3.2.2, pp. 120–122): (3.2) (`ba_policy_iff`, `eq_3_2`,
  `ba_z_rows`), (3.6) (`eq_3_6`), footnotes 2–3 (`fn_2`, `fn_3`), stability (`klein_stable`),
  uniqueness (`klein_unique`, `klein_no_solution`, `klein_qz_independent`), the sorted QZ form
  (`qz_blocks`, `klein_qz`) and the Schur route (`eq_3_13`).
* **System reduction** (§3.2.3, pp. 123–126): (3.7)–(3.9) (`eq_3_7`, `eq_3_8a`, `eq_3_9`,
  `eq_3_9_printed_false`), (3.14) (`eq_3_14`), (3.16) (`eq_3_16`, `eq_3_16d`,
  `eq_3_16a_exists`).
* **Deterministic and stochastic components** (§3.2.4, pp. 126–130): (3.18) (`eq_3_18`), the
  Schur route (`eq_3_23`, `sep_tvv_unit`, `eq_3_24`), (3.25) (`eq_3_25`,
  `eq_3_25_printed_false`), (3.26) (`eq_3_26`) and the QZ route (`eq_3_30`).
* **Second order** (§3.3, pp. 131–138): `f`, `u` (`soF`, `soU`), (3.35)–(3.39) (`eq_3_35`,
  `eq_3_36`, `eq_3_36_chain`, `eq_3_37`, `eq_3_38_x`, `eq_3_38_z`, `eq_3_39_*`), (3.42)
  (`eq_3_42`), (3.43)–(3.45) (`eq_3_43`, `eq_3_45`, `eq_3_43_sizes`), the trace operator and
  (3.53) (`trm`, `so_trace_expect`, `so_quad_expect`, `trm_expect`, `eq_3_48`, `eq_3_53`).
* **Third order** (§3.4, App. A.5–A.6, pp. 139–154): (3.55a)–(3.57) (`ts_chain`, `eq_3_56`,
  `eq_3_57`, `eq_3_55a`), (3.58)–(3.59) (`eq_3_58`, `eq_3_59`), (3.60) (`eq_A_5_split`,
  `eq_A_5_12`, `eq_3_60`), A.6 (`eq_A_6_2_expect`, `eq_A_6_6_zero`) and (3.61)
  (`eq_3_61_S_zero`).
* **Unique solvability** (beyond the text): `kron_sylvester_injective`,
  `kron_sylvester_bijective`, `eq_3_42_stacked`, `eq_3_42_unique`, `eq_3_55_unique`.

All names are in the namespace `HM.PerturbationSolutions`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Sylvester](HMPerturbationSolutions/Sylvester.lean) | 18 | (3.22), (3.28)–(3.29), Sylvester's theorem (HM §3.2.4, pp. 128–130) |
| [Klein](HMPerturbationSolutions/Klein.lean) | 12 | (3.1)–(3.6), (3.10)–(3.13), uniqueness (HM §3.2.1–§3.2.3, pp. 120–125) |
| [KleinQZ](HMPerturbationSolutions/KleinQZ.lean) | 2 | Klein's method from the sorted QZ form (HM §3.2.2, pp. 121–122) |
| [Reduction](HMPerturbationSolutions/Reduction.lean) | 8 | (3.7)–(3.9), (3.14)–(3.16) (HM §3.2.3, pp. 123–126) |
| [Separate](HMPerturbationSolutions/Separate.lean) | 9 | (3.17)–(3.30) (HM §3.2.4, pp. 126–130) |
| [SecondOrder](HMPerturbationSolutions/SecondOrder.lean) | 21 | (3.32)–(3.45) (HM §3.3.1–§3.3.2, pp. 131–135) |
| [SigmaOrder](HMPerturbationSolutions/SigmaOrder.lean) | 10 | (3.46)–(3.53) (HM §3.3.3, pp. 135–138) |
| [ThirdOrder](HMPerturbationSolutions/ThirdOrder.lean) | 6 | (3.58)–(3.61), App. A.6 (HM §3.4, pp. 141–143, 152–154) |
| [Solvability](HMPerturbationSolutions/Solvability.lean) | 9 | unique solvability of (3.42) and (3.55a) (beyond the text) |
| [ThirdOrderStates](HMPerturbationSolutions/ThirdOrderStates.lean) | 7 | (3.55)–(3.57) (HM §3.4.2, pp. 139–141) |
| [Uncertainty](HMPerturbationSolutions/Uncertainty.lean) | 3 | (3.60), App. A.5 (HM §3.4.3, pp. 142–143, 146–151) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
