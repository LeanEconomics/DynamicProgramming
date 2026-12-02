# Bensoussan, Frehse and Yam, Chapter 6: Linear Quadratic Models, in Lean

This is the `BensoussanFrehseYam/LinearQuadratic` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It covers
Chapter 6 of Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games and Mean Field Type
Control Theory* (SpringerBriefs in Mathematics, Springer, 2013), cited by printed pages. Run the
commands below from this directory. [Return to the library index](../../README.md).

Chapter 6 specialises the mean field game and mean field type control problems to linear
dynamics, quadratic costs with a mean-tracking term and constant volatility. The quadratic ansatz
reduces each HJB equation to a Riccati equation and linear equations; the maximum principle gives
mean systems; the mean–variance portfolio problem is solved in precommitment and time-consistent
form; and Section 6.5 sets up the `N`-player game. This project proves, at level (a), that the HJB
residual of the ansatz is a quadratic polynomial whose coefficients are exactly (6.9), (6.12),
(6.14) for the mean field game and (6.29), (6.31) and the `τ` equation for mean field type
control, with the terminal conditions; that for a given mean path the ansatz solves (6.4); the
gradients behind the maximum principles and the expectation step to (6.17) and (6.34); the
equivalences (6.17) ⇔ (6.10) + (6.12) and (6.34) ⇔ (6.30) + (6.31); the reduction (6.22); an
instance where (6.17) has no solution; solvability of the mean field type system; and the
mean–variance closed forms (6.45)–(6.58). At level (b) it proves the mean equation (6.7) from the
first moment of the Fokker–Planck equation, well-posedness of the scalar closed loop (6.63), and the
exact spike expansion of p. 56 for one Brownian motion. The Riccati theory ((6.9), (6.21), (6.32),
(6.34)–(6.36)) is imported from the tool project `RiccatiODE` and not re-proved. Eight printed
errors are corrected (the missing `x` in (6.28), the sign in (6.32), the stray `L` on p. 54, the missing
factor in (6.53), `∂²Ψ/∂x²` for `(∂Ψ/∂x)²` on p. 56 with the printed (6.56) having no finite
maximum, the missing inverse in (6.57)–(6.58), and `−R⁻¹B*r` in (6.63)) and two claims made
precise (solvability of the MFTC system needs (6.9); the time-consistent solution fails at
`x = 0`), with
Lean counterexamples where the printed form is a statement, as recorded in
[corrections](docs/corrections.md); the [source map](docs/source-map.md) locates every item. The
approximate Nash property of Section 6.5 and the Fokker–Planck equations with control in the
volatility are level (c). The project depends on `RiccatiODE` and `Monetarism`
(LeanEconomics/MonetaryEconomics). The library contains **72 theorems**.

* **Setting** (§6.1, §6.3): the data (6.1)–(6.3) (`lq_f`, `lq_g`, `lq_h`), the Hamiltonian and its
  minimiser `−R⁻¹Bᵀq` (`lq_H`, `lq_ham`), `∂H/∂m` (6.23)–(6.24) (`eq_6_23`, `eq_6_24`).
* **The mean field game** (§6.2): the ansatz and its derivatives (`eq_6_6_grad`, `eq_6_6_hess`,
  `eq_6_6_time`), the HJB residual (`eq_6_9_residual`, `eq_6_9_iff`, `eq_6_13_iff`, `eq_6_14`),
  the HJB solution for a given mean (`lq_mfg_hjb_exists`), the mean (6.7) (`eq_6_7`,
  `lq_eq_6_7_dirac`), the maximum principle (`eq_6_15_grad`, `eq_6_17_mean`), (6.18)–(6.19)
  (`eq_6_18_19`), (6.22) (`eq_6_22`) and unsolvability of (6.17) (`lq_eq_6_17_no_solution`).
* **Mean field type control** (§6.3): the HJB residual (`eq_6_29_residual`, `eq_6_29_iff`,
  `eq_6_26_iff`), the corrected (6.32) (`eq_6_32_grad`, `eq_6_34_mean`), (6.34) ⇔ (6.30)–(6.31)
  (`eq_6_34_iff`), solvability (`lq_mftc_solvable`) and the need for (6.9) (`lq_mftc_needs_6_9`).
* **The closed loop** (§6.5): the corrected drift (`eq_6_63_drift`) and the scalar SDE
  (`lq_cl_sdeCoeff`, `eq_6_63`, `lq_cl_bmPath`).
* **Mean–variance, precommitment** (§6.4): (6.39), (6.41) (`eq_6_39`, `eq_6_41`), the maximiser
  (6.45) (`lq_mv_max`, `eq_6_45`, `eq_6_46`), the closed forms (6.48)–(6.50) (`eq_6_48_residual`,
  `eq_6_50`, `eq_6_48`), the closed loop and the mean (`eq_6_51`, `lq_mv_sP`, `lq_mv_q_ode`),
  (6.52) and the stray `L` (`eq_6_52`, `lq_mv_stray_L`), (6.53) corrected (`eq_6_53`,
  `lq_mv_eq_6_53_printed`), dependence on `x₀` (`lq_mv_depends_x0`).
* **Mean–variance, time consistent** (§6.4): the spike gap (`lq_tc_spike_state`,
  `eq_6_56_spike`, `lq_tc_spike_corrected`, `lq_tc_spike_printed`), (6.56)–(6.58) corrected
  (`eq_6_56`, `eq_6_57_psi`, `lq_tc_hjb_printed`, `lq_tc_hjb_zero`, `lq_tc_residual_rate`,
  `lq_tc_eq_6_57_printed`).
* **The `N`-player game** (§6.5): (6.59)–(6.61) as the mean field data at the empirical measure of
  the others (`eq_6_61`) and the average drift (`lq_np_others_avg`, `eq_6_59_mean`).

All names are in the namespace `BFY.LinearQuadratic`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Setting](BFYLinearQuadratic/Setting.lean) | 5 | (6.1)–(6.4) data and Hamiltonian, (6.23)–(6.24) (BFY §6.1, §6.3, pp. 45, 48) |
| [MFG](BFYLinearQuadratic/MFG.lean) | 20 | (6.4)–(6.22): ansatz, HJB residual, mean, maximum principle, equivalences (BFY §6.2, pp. 45–48) |
| [MFTC](BFYLinearQuadratic/MFTC.lean) | 8 | (6.25)–(6.36): ansatz, corrected (6.32), mean system, solvability (BFY §6.3, pp. 48–51) |
| [ClosedLoop](BFYLinearQuadratic/ClosedLoop.lean) | 5 | (6.62)–(6.64): corrected drift and the scalar SDE (BFY §6.5, p. 57) |
| [MeanVariance](BFYLinearQuadratic/MeanVariance.lean) | 19 | (6.37)–(6.53): the precommitment solution (BFY §6.4, pp. 51–55) |
| [TimeConsistent](BFYLinearQuadratic/TimeConsistent.lean) | 12 | (6.54)–(6.58): spike expansion and the time-consistent solution (BFY §6.4, pp. 55–56) |
| [NPlayer](BFYLinearQuadratic/NPlayer.lean) | 3 | (6.59)–(6.61): the `N`-player game (BFY §6.5, p. 57) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
