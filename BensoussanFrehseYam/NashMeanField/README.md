# Bensoussan, Frehse and Yam, Chapter 9: Nash Differential Games with Mean Field Effect, in Lean

This is the `BensoussanFrehseYam/NashMeanField` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 9 of Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type
Control Theory* (SpringerBriefs in Mathematics, Springer, 2013), cited by printed pages. Run the
commands below from this directory. [Return to the library index](../../README.md).

Chapter 9 couples `N` pairs of HJB and Fokker–Planck equations through a Nash point of the
players' Lagrangians, interprets the system twice (a game in which each player controls the law
of his or her representative state, and a Nash game for fixed flows with consistent laws), and
shows that copies of the equilibrium feedbacks form an approximate Nash equilibrium of a game
among `N` large communities. The project proves, at level (a): Nash points of the Lagrangians
(the first-order system (9.2) at interior points, the converse under convexity, existence by
Kakutani, an explicit linear–quadratic Nash point) and the corrected envelope identity
`D_{qⁱ}Hⁱ = Gⁱ + Σ_{j≠i} ∂Lⁱ/∂vʲ ∂v̂ʲ/∂qⁱ`; the finite-state system (9.5)–(9.6) in the general form
(9.23)–(9.24), the verification theorem (9.19)–(9.22) and the mean field Nash property, the
well-posedness of the forward equations and existence with uncontrolled dynamics; the dual game
(9.9)–(9.14) with the Gâteaux derivative through the adjoint, the first-order condition, and a
sufficient condition (convex potentials and genuine Nash points) for the Nash property the book
claims from first-order conditions; and, in discrete time with aggregate interactions, the
ε-Nash theorem for large communities with the rate `O(1/√M)` derived. At level (b) it proves the
scalar equilibrium closed loop (9.20) well posed. Four printed errors and gaps are corrected,
three with Lean counterexamples ((9.12), the Nash claim, the rate), as listed in
[corrections](docs/corrections.md); the [source map](docs/source-map.md) locates every item. The
project depends on `FiniteStateMFG`, `NashApproximation`, `Populations` and
`SetValuedFixedPoints`. The library contains **47 theorems**.

* **Nash points of the Lagrangians** (§9.2, (9.1)–(9.4)): `nmf_IsNashPt`, `nmf_lagr`, `nmf_ham`,
  `nmf_drift`; the first-order system and its limits (`eq_9_2`, `nmf_convex_line`,
  `nmf_isNashPt_of_convex`, `nmf_foc_not_nashPt`); existence (`nmf_nashPt_exists`); the envelope
  identity (`nmf_envelope`, `nmf_envelope_of_others_fixed`, `nmf_envelope_fails`); the
  linear–quadratic instance (`nmf_lqLag`, `nmf_lqHat`, `nmf_lqLag_eq`, `nmf_lqLag_update`,
  `nmf_lq_isNashPt_iff`, `nmf_lq_nashPt_exists_box`).
* **The finite-state system** (§9.2, §9.4, §9.5, (9.5)–(9.6), (9.17)–(9.24)): the model and the
  system (`nmf_Model`, `nmf_lag`, `nmf_gen`, `nmf_IsLaw`, `nmf_cost`, `nmf_IsNash`,
  `nmf_IsMFNash`, `nmf_IsHJB`, `nmf_IsSystem`, `nmf_basic`, `nmf_basic_lag`); verification
  (`eq_9_19`, `eq_9_22`, `eq_9_5`, through `nmf_devModel`); the forward equation
  (`nmf_law_exists`); the counterexample (`nmf_ceModel`, `nmf_foc_not_nash`); existence
  (`nmf_system_exists_uncontrolled`, `nmf_exModel_system_exists`, `nmf_exModel_mfNash_exists`).
* **The dual game** (§9.3, (9.7)–(9.14)): `nmf_IsDualLaw`, `nmf_dualCost`, `nmf_IsLinFP`,
  `nmf_gateaux`, `eq_9_14`, `nmf_linFP_exists`, `nmf_eq_9_12_printed`, `nmf_dual_foc`,
  `nmf_IsSubgrad`, `nmf_isSubgrad_of_convex`, `nmf_quadPot_subgrad`, `nmf_IsDualNash`,
  `nmf_dual_nash`, `nmf_foc_not_dualNash`, `nmf_exModel_dualNash`.
* **Large communities** (§9.6, (9.25)–(9.28)): `nmf_commTraj`, `nmf_commJ`, `nmf_commTraj_eq`,
  `nmf_commJ_eq`, `nmf_IsCommEpsNash`, `nmf_dev_profile`, `eq_9_28`, `nmf_comm_value_rate`,
  `nmf_commPull`, `nmf_dtHyp_pull`, `nmf_traj_pull`, `nmf_eq_9_28_example`.
* **The closed loop** ((9.20), (9.25), level (b)): `nmf_cl_drift_eq`, `eq_9_20_closedLoop`,
  `eq_9_20_bmPath`.

All names are in the namespace `BFY.NashMeanField`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [NashPoint](BFYNashMeanField/NashPoint.lean) | 12 | (9.1)–(9.4): Nash points of the Lagrangians, Kakutani existence, the corrected envelope identity, the LQ instance (BFY §9.2, p. 90) |
| [FiniteState](BFYNashMeanField/FiniteState.lean) | 15 | (9.5)–(9.6), (9.17)–(9.24): the finite-state system, verification, mean field Nash, existence (BFY §9.2–9.5, pp. 90–94) |
| [DualGame](BFYNashMeanField/DualGame.lean) | 9 | (9.7)–(9.14): the dual game, the Gâteaux derivative, (9.12) corrected, a sufficient condition for Nash (BFY §9.3, pp. 91–93) |
| [Communities](BFYNashMeanField/Communities.lean) | 8 | (9.25)–(9.28): the ε-Nash equilibrium for large communities with rate `O(1/√M)` (BFY §9.6, pp. 95–97) |
| [ClosedLoop](BFYNashMeanField/ClosedLoop.lean) | 3 | (9.20), (9.25): the scalar equilibrium closed loop (BFY §9.4, §9.6, pp. 94–96) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
