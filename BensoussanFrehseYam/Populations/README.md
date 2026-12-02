# Bensoussan, Frehse and Yam, Chapter 8: Different Populations, in Lean

This is the `BensoussanFrehseYam/Populations` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 8 of Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type
Control Theory* (SpringerBriefs in Mathematics, Springer, 2013), cited by printed pages. Run the
commands below from this directory. [Return to the library index](../../README.md).

Chapter 8 treats several populations: multiclass agents, whose classes interact through the
mixture of their laws, and a major player whose state moves the mean field of a population of
minor agents. The project proves, at level (a): the multiclass mean field game in the
finite-state setting of the tool project `FiniteStateMFG` (equilibrium, the HJB–FP system, the
corrected class value (8.11), Lasry–Lions uniqueness of the mixture and existence beyond the
text); the class-frequency assumption (8.1) and the law of large numbers step of p. 71, with the
corrected independence argument, the `O(1/√N)` rate under a rate assumption on (8.1) that the book
does not state, and a counterexample without it; the multiclass `ε`-Nash theorem for classes
drawn from `π`, by reduction to Chapter 5's discrete-time theorem; the finite-state skeleton of
the major player's representative-agent problem (8.26)–(8.29); and, in the linear quadratic case,
the Hamiltonians (8.64)–(8.69), the derivatives of pp. 84–85, the Riccati reduction (8.70)–(8.73),
the mean (8.74), the adjoint system (8.75)–(8.81), the Nourian–Caines and Huang reductions
(8.82)–(8.90) and the relation (8.59). At level (b) it proves the representative agent's scalar
closed loop well posed with the SDE theory of `Monetarism`. Backward stochastic PDEs (the
stochastic HJB equations (8.31), (8.39), (8.57)) and the random Fokker–Planck equation are level
(c). Four printed errors are corrected with Lean counterexamples where the printed form is a
statement ((8.11) against the mixture, "identically distributed" on p. 71, the unproved rate in
(8.14)/(8.18), `G·Dũ` for `G_q Dũ` in (8.45)), and two slips recorded, as listed in
[corrections](docs/corrections.md); the [source map](docs/source-map.md) locates every item. The
project depends on `FiniteStateMFG`, `RiccatiODE`, `LinearQuadratic`, `NashApproximation` and
`Monetarism` (LeanEconomics/MonetaryEconomics). The library contains **75 theorems**.

* **Multiclass mean field games** (§8.2, (8.2)–(8.5), (8.11)): the mixture (`pop_mixture`,
  `pop_mixture_mem_simplex`), the equilibrium (`pop_IsMulticlassMFG`,
  `pop_isMulticlassMFG_iff_mem_mfgMap`, `pop_isMulticlassMFG_unit_iff`), the HJB–FP system
  (`eq_8_5`), the corrected (8.11) and its counterexample (`eq_8_11`, `pop_eq_8_11_printed`),
  Lasry–Lions (`pop_lasryLions`), existence (`pop_exists_uncontrolled`) and a two-class instance
  (`pop_twoClass_exists`, `pop_twoClass_unique`).
* **Class frequencies and the law of large numbers** (§8.2, (8.1), p. 71): counts and frequencies
  (`pop_count`, `pop_freq`, `pop_Freq81`, `pop_freq81_ae`), the deterministic term
  (`pop_sum_class`, `pop_others_eq`, `pop_others_tendsto`), the rate and its necessity
  (`pop_others_rate`, `pop_ceAlpha_freq81`, `pop_ceAlpha_not_rate`), the fluctuation
  (`pop_not_identDistrib`, `pop_fluct_le`) and the driving term of (8.14) (`pop_driving_le`,
  `pop_driving_rate`).
* **The multiclass `ε`-Nash equilibrium** (§8.2, (8.6)–(8.18)): the multiclass model
  (`pop_mcModel`, `pop_mc_traj`, `pop_mc_Jsingle`, `pop_mcHyp`, `pop_exHyp_mc`), decomposition by
  class (`pop_integral_class`) and the theorem (`pop_epsNash_randomClass`,
  `pop_epsNash_classwise`).
* **The major player, general theory** (§8.3.1, (8.22)–(8.29)): the finite-state skeleton
  (`pop_RepModel`, `pop_repGen`, `pop_repCost`, `eq_8_29`, `pop_chi_exists`).
* **The major player, LQ case** (§8.3.2, (8.60)–(8.74), (8.80)): data and Hamiltonians
  (`pop_LQData`, `eq_8_65`, `eq_8_68`), derivatives (`eq_8_84_H0x0`, `eq_8_84_H0m`,
  `eq_8_85_Gx0`, `eq_8_85_Gm`, `eq_8_85_Gq`, `eq_8_85_Hx0`, `eq_8_85_Hm`, `pop_dm_points`), the
  corrected (8.45) (`pop_eq_8_45_printed`), the ansatz (`eq_8_70_residual`, `eq_8_70_iff`,
  `eq_8_71`, `eq_8_72_exists`, `eq_8_73_exists`), the mean (`eq_8_74`) and the controls
  (`eq_8_80`).
* **The adjoint system and reductions** (§8.3.2, (8.75)–(8.90), (8.59)): (8.77)–(8.81)
  (`eq_8_77`, `eq_8_78`, `eq_8_79_81`, `eq_8_79_iff`, `pop_zeta_mass`), the systems
  (`pop_IsFullSys`, `pop_IsNCSys`, `pop_IsHuangSys`, `eq_8_83`, `eq_8_87_88`, `pop_full_to_nc`,
  `pop_full_to_huang`, `pop_sys_zero`) and (8.59) (`eq_8_59`).
* **The closed loop** ((8.22), (8.80), level (b)): `pop_cl_drift_eq`, `eq_8_22_closedLoop`,
  `pop_cl_bmPath`.

All names are in the namespace `BFY.Populations`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Multiclass](BFYPopulations/Multiclass.lean) | 11 | (8.2)–(8.5), (8.11): the multiclass MFG in finite state, Lasry–Lions, existence (BFY §8.2, pp. 67–69) |
| [MulticlassLLN](BFYPopulations/MulticlassLLN.lean) | 14 | (8.1), p. 71: class frequencies, the law of large numbers, the rate and its necessity (BFY §8.2, pp. 67–72) |
| [MulticlassNash](BFYPopulations/MulticlassNash.lean) | 8 | (8.6)–(8.18): the multiclass `ε`-Nash equilibrium in discrete time (BFY §8.2, pp. 68–72) |
| [MajorGeneral](BFYPopulations/MajorGeneral.lean) | 3 | (8.22)–(8.29): the finite-state skeleton of the representative agent's problem (BFY §8.3.1, pp. 72–75) |
| [MajorLQ](BFYPopulations/MajorLQ.lean) | 23 | (8.60)–(8.74), (8.80), pp. 84–85, (8.45): Hamiltonians, derivatives, the Riccati reduction (BFY §8.3.2, pp. 82–86) |
| [MajorAdjoint](BFYPopulations/MajorAdjoint.lean) | 13 | (8.75)–(8.90), (8.59): the adjoint system, the Nourian–Caines and Huang reductions (BFY §8.3, pp. 81–87) |
| [MajorClosedLoop](BFYPopulations/MajorClosedLoop.lean) | 3 | (8.22), (8.80): the scalar closed loop (BFY §8.3, pp. 73–86) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
