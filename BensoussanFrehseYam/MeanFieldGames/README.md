# Bensoussan, Frehse and Yam, Chapter 3: The Mean Field Games, in Lean

This is the `BensoussanFrehseYam/MeanFieldGames` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 3 of Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type
Control Theory* (SpringerBriefs in Mathematics, Springer, 2013), cited by printed pages. Run the
commands below from this directory. [Return to the library index](../../README.md).

Chapter 3 solves the mean field game by the coupled HJB–Fokker–Planck system (3.1)–(3.11) and
derives from it the stochastic maximum principle, a McKean–Vlasov forward–backward SDE
(3.12)–(3.18). The finite-state forms of (3.5)–(3.11) are imported from the tool project
`FiniteStateMFG`. This project proves, for a scalar state and control (`n = d = 1`, level (b)),
the duality of `A` and `A*` and of the generator and the Fokker–Planck operator by integration
by parts (and the transpose form for finite states, level (a)); Danskin's formula `D_qH = G` and
the envelope properties of the Hamiltonian; the verification theorem (3.10) by Itô's formula from
`Monetarism`, and that a solution of the HJB equation whose flow is the law of the optimal state
is a mean field game equilibrium (3.11); the HJB equation differentiated in `x` and the adjoint
equation `−dY = (∂H/∂x + σ_x Z)dt − Z dw` of the maximum principle (3.12)–(3.15); and, for
Example 2, the first variation of moment functionals (level (a)) and (3.17)–(3.18). Every
hypothesis structure is instantiated in a solved example (`u = sin x`, `v̂ = −cos x`, optimal
state `x₀ + w`) on a constructed Brownian motion. No printed claim is false; three
cross-references and one parenthesis are corrected, and the departures are recorded in
[corrections](docs/corrections.md); the [source map](docs/source-map.md) locates every item. The
project depends on `Framework`, `FiniteStateMFG` and `Monetarism` (LeanEconomics/MonetaryEconomics).
The library contains **42 theorems**.

* **Duality** (§3.1, (3.1)–(3.4)): `a`, `A`, `A*`, the generator and its adjoint (`mfg_a`, `mfg_A`,
  `mfg_Astar`, `mfg_gen`, `mfg_genStar`), integration by parts (`mfg_ibp`), `∫(Aφ)m = ∫φ(A*m)`
  (`eq_3_3`), the drift term (`mfg_drift_duality`), the generator duality (`eq_3_4`), a bump against
  the Gaussian (`mfg_duality_bump_gauss`), the finite-state transpose (`mfg_fsm_duality`,
  `mfg_fsm_gen_duality`).
* **Hamiltonian** (§3.1–3.2, (3.5)–(3.8), (3.13)): `mfg_lag`, `mfg_ham`, `eq_3_7`, `eq_3_13`,
  `mfg_G`, Danskin's formula (`eq_3_8`) and the envelope properties in `q` and `x`
  (`mfg_envelope_q`, `mfg_envelope_x`).
* **Verification** (§3.1, (3.9)–(3.11)): the state and cost (`mfg_IsState`, `mfg_cost`), the HJB
  solution (`mfg_HJBSol`), the drift identity (`mfg_hjb_drift`), (3.10) (`mfg_verification_eq`,
  `mfg_verification_le`, `eq_3_10`) and the equilibrium (`mfg_IsEquilibrium`, `eq_3_11`).
* **Maximum principle** (§3.2, (3.12)–(3.15)): regularity (`mfg_SMPReg`), the differentiated HJB
  equation (`mfg_hjb_dx`), the adjoint equation (`mfg_smp`) and the McKean–Vlasov system
  (`eq_3_12`, `eq_3_14`, `eq_3_15`).
* **Examples** (Example 2, (3.16)–(3.18), and instances): `mfg_ex2Model`, `eq_3_16`, `eq_3_17`,
  `eq_3_18`; the solved example (`mfg_cosModel`, `mfg_cos_hjbSol`, `mfg_cos_smpReg`,
  `mfg_cos_state`, `mfg_cos_verification_bmPath`, `mfg_cos_equilibrium_bmPath`,
  `mfg_cos_smp_bmPath`, `mfg_cos_ex2_bmPath`).

All names are in the namespace `BFY.MeanFieldGames`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Duality](BFYMeanFieldGames/Duality.lean) | 8 | (3.1)–(3.4): `A`, `A*`, generator duality by integration by parts; finite-state transpose (BFY §3.1, p. 11) |
| [Hamiltonian](BFYMeanFieldGames/Hamiltonian.lean) | 7 | (3.5)–(3.8), (3.13): Lagrangian, Hamiltonian, Danskin and envelope properties (BFY §3.1–3.2, pp. 11–13) |
| [Verification](BFYMeanFieldGames/Verification.lean) | 7 | (3.9)–(3.11): HJB solutions, verification by Itô's formula, the equilibrium (BFY §3.1, p. 12) |
| [MaximumPrinciple](BFYMeanFieldGames/MaximumPrinciple.lean) | 5 | (3.12)–(3.15): the differentiated HJB equation and the adjoint FBSDE (BFY §3.2, pp. 12–14) |
| [Examples](BFYMeanFieldGames/Examples.lean) | 15 | Example 2 (3.16)–(3.18); a solved example on a constructed Brownian motion (BFY §3.2, p. 14) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
