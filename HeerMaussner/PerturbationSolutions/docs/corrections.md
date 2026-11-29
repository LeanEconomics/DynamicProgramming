# Corrections and departures: Heer and Maußner Chapter 3

Burkhard Heer and Alfred Maußner, *Dynamic General Equilibrium Modeling*, 3rd edition (Springer,
2024), Chapter 3, Perturbation Methods: Solutions, printed pp. 119–154. Lean names are relative
to `HM.PerturbationSolutions`. Every book item is located in the [source map](source-map.md).

## Printed errors

1. **(3.9b)–(3.9c), p. 124: the signs of the correction terms.** Printed:
   `B̃ = [[D_x, D_z, D_v], [0, I, 0]] + [D_u; 0]C_u⁻¹[C_x C_z C_v]` and
   `Ã = −[[F_x, F_z, F_v], [0, −R, 0]] − [F_u; 0]C_u⁻¹[C_x C_z C_v]`. Substituting (3.8a),
   `ū = −C_u⁻¹C_ss`, into the right-hand side `−[D_u; 0]E_tū_{t+1} − [F_u; 0]ū_t` of (3.8b) gives
   `B̃ = D_s − [D_u; 0]C_u⁻¹C_s` and `Ã = −F_s + [F_u; 0]C_u⁻¹C_s`, the signs of (3.18b)–(3.18c)
   (`eq_3_9`). The printed reduced system is not equivalent to (3.8): with `1 × 1` data
   `D_s = D_u = C_u = C_s = 1`, `F_s = F_u = 0`, the vectors `s = 0`, `s' = 1`, `ū = 0`,
   `ū' = −1` satisfy (3.8) but `B̃s' = 2 ≠ 0 = Ãs` (`eq_3_9_printed_false`). Checked on the page
   image; not in the survey.

2. **(3.22), p. 128: `RΦ` for `ΦR`.** The line above derives `ΦRz_t = S̄_vvΦz_t + Q̄_vz_t`, i.e.
   `ΦR = S̄_vvΦ + Q̄_v` (`eq_3_22`), whose vec form is the printed
   `(Rᵀ ⊗ I − I ⊗ S̄_vv)vec Φ = vec Q̄_v` (`eq_3_22_vec`). The printed `RΦ = S̄_vvΦ + Q̄_v` is a
   different equation (dimensionally possible only when `n(v) = n(z)`): `Φ = [[0, 1/2], [0, 0]]`
   solves `ΦR = S̄_vvΦ + Q̄_v` for `R = diag(1, 2)`, `S̄_vv = 0`, `Q̄_v = [[0, 1], [0, 0]]`, but not
   the printed equation (`eq_3_22_printed_false`). The MATLAB call `Phi=sylvester(R,Svv,Qv)`
   solves `RX + XS̄_vv = Q̄_v`; (3.22) is `sylvester(-Svv,R,Qv)` (software, not formalised).

3. **(3.25), p. 129: the sign of `C_u⁻¹C_z`.** Printed: `h^u_z = C_u⁻¹C_z − C_u⁻¹[C_x C_v][0; h^v_z]`.
   From (3.17a), `C_uū = −C_xx̄ − C_vv̄ − C_zz`, so `h^u_z = −C_u⁻¹C_z − C_u⁻¹C_vh^v_z`
   (`eq_3_25`). Counterexample: `C_u = C_z = 1`, `C_x = C_v = 0`, `z = 1` give `ū = −1`; the printed
   formula gives `1` (`eq_3_25_printed_false`). The text also says "equation (3.18a)" for (3.17a).

4. **p. 129: the Sylvester form of (3.28).** Printed: `ΦR − S_vv⁻¹T̄_yy = S_vv⁻¹Q̄_v`. Multiplying
   (3.28) by `S̄_vv⁻¹` gives `ΦR − S̄_vv⁻¹T̄_vvΦ = S̄_vv⁻¹Q̄_v` (missing `Φ`, `yy` for `vv`)
   (`eq_3_28_sylvester`).

5. **(3.29), p. 130: the solvability condition of the row recursion.** The text solves row `i`
   "assuming that not both `sₙₙ` and `tₙₙ` are equal to zero". What is needed is that every
   `sᵢᵢR − tᵢᵢI` is invertible; then (3.28) has exactly one solution, given by (3.29)
   (`gsyl_existsUnique`, `eq_3_29`, `gsyl_homog`). The printed condition does not suffice: with
   `s = 1`, `t = 1/2`, `R = 1/2` (`1 × 1`) the equation `SΦR − TΦ = 1` has no solution
   (`eq_3_29_printed_condition_false`). Under the maintained assumptions of the section,
   `|tᵢᵢ| > |sᵢᵢ|` on the unstable block and `R` stable, the condition holds
   (`gsyl_unit_of_stable`).

6. **Notation slips in §3.4 and A.5.** (3.56) writes `g_y ⊗ I_{n(w)w}` for `g_y ⊗ I_{n(w)²}` and
   `Q₂Δ` for `Q₂P₆`; (3.57) reuses the labels `S₁`, `S₂` for the first two terms of `P₆`, which are
   different objects from `S₁`, `S₂` of (3.55e)–(3.55f); (3.58)–(3.59) write `R₁`, `R₂`, `R₃` for
   the `S₁`, `S₂`, `S₃` of (3.55e)–(3.55g); A.5 writes `Π` for the VAR matrix `R` in `u_w`; §3.4.4
   refers to "(3.32b) and (3.32b)" for (3.32b) and (3.32c). The Lean statements use the
   definitions of (3.55e)–(3.55g) (`eq_3_55a`, `eq_3_56`, `eq_3_57`, `eq_3_58`, `eq_3_59`).

## Precision and departures

7. **"Otherwise no solution exists" (p. 122).** The statement is about stable solutions: if
   `V_ww` is singular there is no solution with a stable `h^w_w` (`klein_no_solution`, `klein_qz`);
   unstable solutions of the matrix equation may still exist. Footnote 2's "`S_ww` is invertible"
   uses `|sᵢᵢ| > |tᵢᵢ|` on the `w`-block (`fn_2`). The uniqueness of the solution, cited from
   Heiberger et al. (2015), is proved: every stable solution equals the formulas of (3.6), so two
   QZ factorisations give the same solution (`klein_unique`, `klein_qz_independent`, `klein_qz`).
   The Schur route (3.10)–(3.13) is the case `B = I` (`eq_3_13`).

8. **Generalised setting of §3.2.** The BA-model results are stated for any `P` with a left inverse
   and any invertible `V` making `PBV`, `PAV` block upper triangular, not only for unitary `U`, `V`
   (`eq_3_6`, `klein_unique`); `klein_qz` is the book's unitary, sorted form. The reduction
   results (`eq_3_9`, `eq_3_18`) are stated for generic block matrices `D_s`, `F_s`, `D_u`, `F_u`,
   which in the book carry the process rows `[0, I, 0]`, `[0, −R, 0]`.

9. **Second- and third-order derivations at `σ = 0`.** §3.3.2 and §3.4.2 "interpret `σ` as a
   parameter"; the Lean statements (`eq_3_42`, `eq_3_55a`) differentiate the deterministic
   equilibrium identity `g(f(w)) = 0` (for `C²`, `C³` policies) at a stationary point
   `u(w̄) = w̄`, where all derivatives of `h^y` are evaluated at `w̄`, as the book does.

10. **Expectations.** The derivations of (3.46), (A.5.1) and (A.6.1) by differentiating under
    `E_t` are not re-derived; their expected forms are hypotheses (`eq_3_53`, `eq_3_60`), and the
    expectation steps the book carries out after them are proved for finitely supported shocks
    with `E ε = 0`, `E εεᵀ = I` (`HM.PerturbationTools.IsCanonShock`): `so_trace_expect`,
    `so_quad_expect`, `trm_expect`, `eq_3_51_expect`, `eq_A_6_2_expect`, `eq_A_6_6_zero`.

11. **Unique solvability of (3.22), (3.42), (3.55a) and (3.61).** The book solves these linear
    systems without stating when their solutions are unique. Proved (beyond the text):
    (3.22) has a unique solution for every right-hand side iff `S̄_vv` and `R` have no common
    eigenvalue (`sylvester_bijective_iff`, `sylvester_kron_isUnit_iff`); (3.42) has a unique
    solution if `sᵢᵢλμ + tᵢᵢ ≠ 0` for every diagonal pair of a QZ form of the stacked pencil
    `(G₂, G₁)` and all eigenvalues `λ`, `μ` of `h^w_w` (`eq_3_42_stacked`, `eq_3_42_unique`), and
    (3.55a) if `sᵢᵢλμν + tᵢᵢ ≠ 0` (`eq_3_55_unique`). For (3.61) the book's "solution (provided
    that it exists) `h_σσσ = 0`" when `S = 0` is stated with a nonsingular coefficient matrix
    (`eq_3_61_S_zero`); the zero vector always solves the homogeneous system.

12. **Not formalised.** The expansions (3.31) and (3.54) are definitions (the layouts (2.33) are
    in the dependency). The intermediate expressions (A.5.3)–(A.5.6), (A.5.13)–(A.5.15) and
    (A.6.3)–(A.6.5) enter `eq_3_60` and the `trm` lemmas as data rather than as separate
    theorems. Computing-time, precision and memory remarks other than the exact sizes on p. 135,
    the MATLAB/GAUSS/LAPACK descriptions and §3.5 are software.

No numerical slips were found: the sizes `32 × 32`, `16 × 16`, `7425 × 7425`, `495 × 495` and the
factor `225` on p. 135 are exact (`eq_3_43_sizes`).
