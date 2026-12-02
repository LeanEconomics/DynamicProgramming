# Bensoussan, Frehse and Yam: Riccati Equations (tool project), in Lean

This is the `BensoussanFrehseYam/RiccatiODE` proof project in
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming). It is a
tool project beyond the text of Alain Bensoussan, Jens Frehse and Phillip Yam, *Mean Field Games
and Mean Field Type Control Theory* (SpringerBriefs in Mathematics, Springer, 2013), cited by the
printed pages. Run the commands below from this directory.
[Return to the library index](../../README.md).

The linear–quadratic chapters of the book (Ch. 6, (6.9)–(6.36); Ch. 8, (8.70)–(8.74); Ch. 9)
reduce mean field games and mean field type control to matrix Riccati differential equations and
state, without proof, that "this Riccati equation has a unique positive symmetric solution". This
project proves the continuous-time Riccati theory on `Matrix ι ι ℝ`: local existence for any data
and uniqueness (the field is only locally Lipschitz), symmetry, positive semidefiniteness and
**global existence on `[0, T]` for `Q, Q_T ⪰ 0`, `R ≻ 0`** through an explicit a priori bound; the
deterministic LQ verification theorem with affine companion equations `r`, `s`; the Riccati
reduction of linear forward–backward systems and its mean-field use (the cost of means); and
scalar closed forms (`tanh`, `coth`, rational) with blow-up. Three claims are corrected, with Lean
counterexamples: "positive" means semidefinite and needs sign conditions (blow-up with
`Q_T = -1`), (6.17) is not equivalent to (6.21), and the sign in (6.32), as recorded in
[corrections](docs/corrections.md). The project depends on the `FiniteStateMFG` tool project
(its ODE existence theorems and clamp). The library contains **97 theorems**.

* **The Riccati equation** (`Basic`): the field `-(P A₁ + A₂ᵀ P - P N P + Q)` and solutions
  (`ric_field`, `ric_IsSol`), Lipschitz on balls (`ric_field_lipschitz`), uniqueness
  (`ric_unique`), symmetry (`ric_symm`), local existence (`ric_local_exists`), linear ODEs
  (`ric_linear_exists`).
* **Verification** (`Verification`): completing the square (`ric_square`), the cost identity
  (`ric_verification`), value `≤` cost (`ric_value_le_cost`), the optimal feedback and closed loop
  (`ric_cost_feedback`, `ric_closedLoop_exists`, `ric_value_attained`), `P ⪰ 0`
  (`ric_posSemidef`).
* **Global existence** (`Global`): the a priori bound (`ric_apriori`), global existence
  (`ric_global_exists`), existence and uniqueness with symmetry and positivity
  (`ric_exists_unique`), (6.9)/(6.29) (`ric_eq_6_9`), (6.36) (`ric_eq_6_36`), (8.71)
  (`ric_eq_8_71`), semidefinite only (`ric_zero_solution`).
* **Companions, reduction, means** (`Companion`): `r` and `s` (`ric_companion_r_exists`,
  `ric_companion_s_exists`, `ric_lq_solution`), `Ȳ = ΣX̄` (`ric_reduction`,
  `ric_reduction_exists`, `ric_mftc_mean_system_exists`), (6.32) corrected (`ric_eq_6_32_coeff`),
  the cost of means (`ric_mean_cost_split`, `ric_mean_dynamics`, `ric_mean_problem`).
* **Scalar instances** (`Scalar`): closed forms (`ric_scalar_tanh`, `ric_scalar_tanh_unique`,
  `ric_scalar_coth`, `ric_scalar_rational`), blow-up (`ric_scalar_blowup_local`,
  `ric_scalar_no_solution`, `ric_indefinite_blowup`), the nonsymmetric (6.21) (`ric_eq_6_21_iff`),
  (6.36) (`ric_eq_6_36_instance`), (6.17) vs (6.21) (`ric_eq_6_17_solvable`), (6.32)
  (`ric_eq_6_32_printed`).

All names are in the namespace `BFY.RiccatiODE`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](BFYRiccatiODE/Basic.lean) | 27 | The Riccati field, uniqueness, symmetry, local existence, linear ODEs (tool; (6.9), (6.21), p. 46–48) |
| [Verification](BFYRiccatiODE/Verification.lean) | 16 | Completion of squares, the LQ verification theorem, `P ⪰ 0` ((6.6)–(6.14), pp. 46–47; (8.70)–(8.73), pp. 83–84) |
| [Global](BFYRiccatiODE/Global.lean) | 14 | A priori bound, global existence, (6.9), (6.36), (8.71) (pp. 46, 51, 84) |
| [Companion](BFYRiccatiODE/Companion.lean) | 12 | Companion equations `r`, `s`, Riccati reduction, the cost of means, (6.32) ((6.12)–(6.36), pp. 47–51) |
| [Scalar](BFYRiccatiODE/Scalar.lean) | 28 | Closed forms, blow-up, (6.21) vs (6.36) and (6.17) (pp. 48–51) |

## Build and verify

```sh
lake exe cache get
python scripts/verify.py
```

The verifier builds the library, freshly recompiles every contributed proof,
and audits each named declaration's axioms (only `propext`, `Classical.choice`
and `Quot.sound` are allowed). Warnings fail the check.
