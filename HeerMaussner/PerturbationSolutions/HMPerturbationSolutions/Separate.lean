/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic

/-!
# Deterministic and stochastic components solved separately

HM, §3.2.4, (3.17)–(3.30), pp. 126–130. The model is reduced to
`B̄E_t[x̄_{t+1}; v̄_{t+1}] = Ā[x̄_t; v̄_t] + C̄z_t` (3.18), and the policy
`v̄_t = h^v_x x̄_t + h^v_z z_t`, `x̄_{t+1} = h^x_x x̄_t + h^x_z z_t` is computed with the stochastic
part `Φ` from a Sylvester equation, either through the Schur factorisation of `W̄ = B̄⁻¹Ā`
(3.19)–(3.24) or through the QZ factorisation of `(Ā, B̄)` (3.27)–(3.30).

Over a field `K`, with states `X`, jumps `V` and shocks `Z`. A policy is the pair of block
matrices (columns `(x̄_t, z_t)`): `[x̄_t; v̄_t] = [[I, 0], [h^v_x, h^v_z]]` and
`E_t[x̄_{t+1}; v̄_{t+1}] = [[h^x_x, h^x_z], [h^v_xh^x_x, h^v_xh^x_z + h^v_zR]]`.

* (3.17)–(3.18): elimination of `ū` gives `B̄`, `Ā`, `C̄` (`eq_3_18`).
* (3.23): `T̄^{vx}x̄_t + T̄^{vv}v̄_t = Φz_t` iff `v̄_t = h^v_x x̄_t + h^v_z z_t` (`eq_3_23`);
  `T̄^{vv}` is invertible when `T̄_xx` is (`sep_tvv_unit`).
* (3.24): with `T̄ᴴW̄T̄` block upper triangular and `ΦR = S̄_vvΦ + Q̄_v` (the corrected (3.22)),
  `h^x_x = T̄_xxS̄_xxT̄_xx⁻¹` and the policy solves (3.19) (`eq_3_24`).
* (3.25): `ū_t = h^u_x x̄_t + h^u_z z_t` (`eq_3_25`), with the corrected sign
  (`eq_3_25_printed_false`).
* (3.26): the unreduced system `B̂E_t[x̄'; ȳ'] = Â[x̄; ȳ] + Ĉz` (`eq_3_26`).
* (3.27)–(3.30): with the QZ factorisation and `S̄_vvΦR − T̄_vvΦ = Q̄_v` (3.28), the policy
  (3.30a)–(3.30b) solves (3.18) (`eq_3_30`).

**Corrections.** (3.25) prints `C_u⁻¹C_z` for `−C_u⁻¹C_z` in `h^u_z`, and refers to (3.18a) for
(3.17a). The Sylvester form after (3.28) misprints `S̄_vv⁻¹T̄_yy` for `S̄_vv⁻¹T̄_vvΦ`.
-/

namespace HM.PerturbationSolutions

open Matrix

variable {K : Type*} [Field K] {X V Z : Type*} [Fintype X] [DecidableEq X] [Fintype V]
  [DecidableEq V] [Fintype Z] [DecidableEq Z]

omit [DecidableEq X] [DecidableEq V] [DecidableEq Z] in
/-- **HM, (3.17)–(3.18)**, p. 127: if the static block `C_uū = −C_ss − C_zz` holds at `t` and (in
expectation, with `E_tz_{t+1} = Rz_t`) at `t + 1`, the dynamic block
`D_sE_ts_{t+1} + D_zRz_t + F_ss_t + F_zz_t = −D_uE_tū_{t+1} − F_uū_t` holds iff
`B̄E_ts_{t+1} = Ās_t + C̄z_t` with `B̄ = D_s − D_uC_u⁻¹C_s`, `Ā = −(F_s − F_uC_u⁻¹C_s)`,
`C̄ = −(D_z − D_uC_u⁻¹C_z)R − (F_z − F_uC_u⁻¹C_z)`. -/
theorem eq_3_18 {U Sv Rd : Type*} [Fintype U] [DecidableEq U] [Fintype Sv] {Cu : Matrix U U K}
    (hCu : IsUnit Cu.det) (Cs : Matrix U Sv K) (Cz : Matrix U Z K) (Ds Fs : Matrix Rd Sv K)
    (Dz Fz : Matrix Rd Z K) (Du Fu : Matrix Rd U K) (R : Matrix Z Z K) {u' u : U → K}
    {s' s : Sv → K} {z : Z → K} (hu' : Cu *ᵥ u' = -(Cs *ᵥ s') - Cz *ᵥ (R *ᵥ z))
    (hu : Cu *ᵥ u = -(Cs *ᵥ s) - Cz *ᵥ z) :
    Ds *ᵥ s' + Dz *ᵥ (R *ᵥ z) + Fs *ᵥ s + Fz *ᵥ z = -(Du *ᵥ u') - Fu *ᵥ u ↔
      (Ds - Du * Cu⁻¹ * Cs) *ᵥ s' = (-(Fs - Fu * Cu⁻¹ * Cs)) *ᵥ s +
        (-((Dz - Du * Cu⁻¹ * Cz) * R) - (Fz - Fu * Cu⁻¹ * Cz)) *ᵥ z := by
  have hinv : ∀ (a : U → K) (b : U → K), Cu *ᵥ a = b → a = Cu⁻¹ *ᵥ b := fun a b h => by
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hCu, one_mulVec]
  rw [hinv _ _ hu', hinv _ _ hu]
  simp only [sub_mulVec, neg_mulVec, mulVec_sub, mulVec_neg, ← mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · intro h
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  · intro h
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel

omit [DecidableEq X] [DecidableEq Z] in
/-- **HM, (3.23)**, p. 128: with `T̄^{vv}` invertible, `T̄^{vx}x̄_t + T̄^{vv}v̄_t = Φz_t`
(the second line of (3.20) with `ṽ_t = Φz_t`) iff `v̄_t = h^v_x x̄_t + h^v_z z_t`,
`h^v_x = −(T̄^{vv})⁻¹T̄^{vx}`, `h^v_z = (T̄^{vv})⁻¹Φ`. -/
theorem eq_3_23 {Ivx : Matrix V X K} {Ivv : Matrix V V K} (hI : IsUnit Ivv.det)
    (Φ : Matrix V Z K)
    (x : X → K) (v : V → K) (z : Z → K) :
    Ivx *ᵥ x + Ivv *ᵥ v = Φ *ᵥ z ↔ v = (-(Ivv⁻¹ * Ivx)) *ᵥ x + (Ivv⁻¹ * Φ) *ᵥ z := by
  constructor
  · intro h
    have h1 : v = Ivv⁻¹ *ᵥ (Ivv *ᵥ v) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hI, one_mulVec]
    rw [h1, show Ivv *ᵥ v = Φ *ᵥ z - Ivx *ᵥ x by rw [← h]; abel, mulVec_sub, neg_mulVec,
      mulVec_mulVec, mulVec_mulVec]
    abel
  · intro h
    rw [h, mulVec_add, mulVec_mulVec, mulVec_mulVec]
    simp only [Matrix.mul_neg, mul_nonsing_inv_cancel_left _ _ hI, neg_mulVec]
    abel

omit [Fintype Z] [DecidableEq Z] in
/-- HM, p. 128: if `T̄ᴴ` is the inverse of `T̄` and `T̄_xx` is invertible, then so is
`T̄^{vv}`, the `vv`-block of `T̄ᴴ`. -/
theorem sep_tvv_unit {T11 I11 : Matrix X X K} {T12 I12 : Matrix X V K} {T21 I21 : Matrix V X K}
    {T22 I22 : Matrix V V K}
    (hIT : fromBlocks I11 I12 I21 I22 * fromBlocks T11 T12 T21 T22 = 1)
    (hT11 : IsUnit T11.det) : IsUnit I22.det := by
  rw [fromBlocks_multiply, ← fromBlocks_one] at hIT
  obtain ⟨-, -, h21, h22⟩ := fromBlocks_inj.1 hIT
  have h1 : I21 * T11 = -(I22 * T21) := eq_neg_of_add_eq_zero_left h21
  have hI21 : I21 = -(I22 * T21 * T11⁻¹) := by
    calc I21 = I21 * T11 * T11⁻¹ := by
          rw [Matrix.mul_assoc, mul_nonsing_inv _ hT11, Matrix.mul_one]
      _ = -(I22 * T21 * T11⁻¹) := by rw [h1, Matrix.neg_mul]
  refine isUnit_det_of_right_inverse (B := T22 - T21 * T11⁻¹ * T12) ?_
  rw [Matrix.mul_sub, ← h22, hI21]
  simp only [Matrix.neg_mul, Matrix.mul_assoc]
  abel

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] in
/-- Left cancellation by a square matrix with nonzero determinant. -/
theorem sep_cancel {A : Matrix V V K} (hA : IsUnit A.det) {M N : Matrix V Z K}
    (h : A * M = A * N) : M = N := by
  rw [← nonsing_inv_mul_cancel_left A M hA, h, nonsing_inv_mul_cancel_left A N hA]

/-- **HM, (3.19)–(3.24)**, pp. 127–129 (Schur route). Let `T̄ = [[T_xx, T_xv], [T_vx, T_vv]]`
have the inverse `T̄ᴴ = [[T^{xx}, T^{xv}], [T^{vx}, T^{vv}]]`, let
`T̄ᴴW̄T̄ = [[S̄_xx, S̄_xv], [0, S̄_vv]]` and `T̄ᴴV̄ = [Q̄_x; Q̄_v]`, and let `Φ` solve
`ΦR = S̄_vvΦ + Q̄_v`. With `T_xx`, `T^{vv}` invertible, the policy `h^v_x = −(T^{vv})⁻¹T^{vx}`,
`h^v_z = (T^{vv})⁻¹Φ` (3.23), `h^x_x = T_xxS̄_xxT_xx⁻¹`, `h^x_z = V̄_x + W̄_xvh^v_z` (3.24) solves
`E_t[x̄_{t+1}; v̄_{t+1}] = W̄[x̄_t; v̄_t] + V̄z_t` (3.19). -/
theorem eq_3_24 {W11 T11 I11 Sxx : Matrix X X K} {W12 T12 I12 Sxv : Matrix X V K}
    {W21 T21 I21 : Matrix V X K} {W22 T22 I22 Svv : Matrix V V K} {V1 Qx : Matrix X Z K}
    {V2 Qv Φ : Matrix V Z K} {R : Matrix Z Z K}
    (hTI : fromBlocks T11 T12 T21 T22 * fromBlocks I11 I12 I21 I22 = 1)
    (hIT : fromBlocks I11 I12 I21 I22 * fromBlocks T11 T12 T21 T22 = 1)
    (hS : fromBlocks I11 I12 I21 I22 * fromBlocks W11 W12 W21 W22 * fromBlocks T11 T12 T21 T22 =
      fromBlocks Sxx Sxv 0 Svv)
    (hQ : fromBlocks I11 I12 I21 I22 * fromRows V1 V2 = fromRows Qx Qv)
    (hΦ : Φ * R = Svv * Φ + Qv) (hT11 : IsUnit T11.det) (hI22 : IsUnit I22.det) :
    fromBlocks (T11 * Sxx * T11⁻¹) (V1 + W12 * (I22⁻¹ * Φ))
        (-(I22⁻¹ * I21) * (T11 * Sxx * T11⁻¹))
        (-(I22⁻¹ * I21) * (V1 + W12 * (I22⁻¹ * Φ)) + I22⁻¹ * Φ * R) =
      fromBlocks W11 W12 W21 W22 * fromBlocks 1 0 (-(I22⁻¹ * I21)) (I22⁻¹ * Φ) +
        fromRows V1 V2 * fromCols (0 : Matrix Z X K) (1 : Matrix Z Z K) := by
  -- block equations
  have hWT : fromBlocks W11 W12 W21 W22 * fromBlocks T11 T12 T21 T22 =
      fromBlocks T11 T12 T21 T22 * fromBlocks Sxx Sxv 0 Svv := by
    rw [← hS]
    simp only [← Matrix.mul_assoc]
    rw [hTI, Matrix.one_mul]
  have hIW : fromBlocks I11 I12 I21 I22 * fromBlocks W11 W12 W21 W22 =
      fromBlocks Sxx Sxv 0 Svv * fromBlocks I11 I12 I21 I22 := by
    rw [← hS, Matrix.mul_assoc _ (fromBlocks T11 T12 T21 T22), hTI, Matrix.mul_one]
  rw [fromBlocks_multiply, fromBlocks_multiply] at hWT hIW
  rw [fromBlocks_multiply, ← fromBlocks_one] at hIT
  rw [fromBlocks_mul_fromRows] at hQ
  obtain ⟨e11, -, e21, -⟩ := fromBlocks_inj.1 hWT
  obtain ⟨-, -, f21, -⟩ := fromBlocks_inj.1 hIT
  obtain ⟨-, -, -, g22⟩ := fromBlocks_inj.1 hIW
  obtain ⟨-, q2⟩ := fromRows_inj hQ
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add] at e11 e21 g22
  have hvx : -(I22⁻¹ * I21) = T21 * T11⁻¹ := by
    have h1 : I22 * T21 = -(I21 * T11) := eq_neg_of_add_eq_zero_right f21
    calc -(I22⁻¹ * I21) = -(I22⁻¹ * (I21 * T11) * T11⁻¹) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hT11, Matrix.mul_one]
      _ = I22⁻¹ * (I22 * T21) * T11⁻¹ := by rw [h1, Matrix.mul_neg, Matrix.neg_mul]
      _ = T21 * T11⁻¹ := by rw [nonsing_inv_mul_cancel_left _ _ hI22]
  rw [fromBlocks_multiply, fromRows_mul_fromCols, fromBlocks_add, hvx]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add]
  refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
  · rw [← e11, Matrix.add_mul, Matrix.mul_assoc W11, mul_nonsing_inv _ hT11, Matrix.mul_one,
      Matrix.mul_assoc]
  · abel
  · rw [show T21 * T11⁻¹ * (T11 * Sxx * T11⁻¹) = T21 * Sxx * T11⁻¹ by
      simp only [Matrix.mul_assoc]; rw [nonsing_inv_mul_cancel_left _ _ hT11], ← e21,
      Matrix.add_mul, Matrix.mul_assoc W21, mul_nonsing_inv _ hT11, Matrix.mul_one,
      Matrix.mul_assoc]
  · rw [← hvx]
    refine sep_cancel hI22 ?_
    have g22' : I22 * W22 = Svv * I22 - I21 * W12 := by rw [← g22]; abel
    simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul,
      ← Matrix.mul_assoc, mul_nonsing_inv _ hI22, Matrix.one_mul]
    rw [hΦ, g22', ← q2]
    simp only [Matrix.sub_mul, mul_nonsing_inv_cancel_right _ _ hI22]
    abel

omit [DecidableEq X] [DecidableEq V] [DecidableEq Z] in
/-- **HM, (3.25)**, p. 129 (corrected): if `C_uū_t = −C_xx̄_t − C_vv̄_t − C_zz_t` ((3.17a)) and
`v̄_t = h^v_x x̄_t + h^v_z z_t`, then `ū_t = h^u_x x̄_t + h^u_z z_t` with
`h^u_x = −C_u⁻¹(C_x + C_vh^v_x)` and `h^u_z = −C_u⁻¹C_z − C_u⁻¹C_vh^v_z`. -/
theorem eq_3_25 {U : Type*} [Fintype U] [DecidableEq U] {Cu : Matrix U U K}
    (hCu : IsUnit Cu.det) (Cx : Matrix U X K) (Cv : Matrix U V K) (Cz : Matrix U Z K)
    (hvx : Matrix V X K) (hvz : Matrix V Z K) (x : X → K) (z : Z → K) (u : U → K)
    (hstat : Cu *ᵥ u = -(Cx *ᵥ x) - Cv *ᵥ (hvx *ᵥ x + hvz *ᵥ z) - Cz *ᵥ z) :
    u = (-(Cu⁻¹ * (Cx + Cv * hvx))) *ᵥ x + (-(Cu⁻¹ * Cz) - Cu⁻¹ * Cv * hvz) *ᵥ z := by
  have h1 : u = Cu⁻¹ *ᵥ (Cu *ᵥ u) := by rw [mulVec_mulVec, nonsing_inv_mul _ hCu, one_mulVec]
  rw [h1, hstat]
  simp only [mulVec_sub, mulVec_neg, mulVec_add, sub_mulVec, neg_mulVec, add_mulVec,
    mulVec_mulVec, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- HM, (3.25), p. 129, as printed: `h^u_z = C_u⁻¹C_z − C_u⁻¹[C_x C_v][0; h^v_z]` is wrong in
the sign of its first term: with `C_u = C_z = 1`, `C_x = C_v = 0` (`1 × 1`), `x̄ = 0`, `z = 1`,
(3.17a) gives `ū = −1`, while the printed formula gives `1`. -/
theorem eq_3_25_printed_false :
    let Cu : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Cz : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Cv : Matrix (Fin 1) (Fin 1) ℝ := 0
    let hvz : Matrix (Fin 1) (Fin 1) ℝ := 0
    let z : Fin 1 → ℝ := fun _ => 1
    let u : Fin 1 → ℝ := fun _ => -1
    Cu *ᵥ u = -(Cz *ᵥ z) ∧ u ≠ (Cu⁻¹ * Cz - Cu⁻¹ * Cv * hvz) *ᵥ z := by
  intro Cu Cz Cv hvz z u
  refine ⟨funext fun i => by simp [Cu, Cz, u, z], fun h => ?_⟩
  have := congrFun h 0
  simp [Cu, Cz, Cv, hvz, u, z] at this
  norm_num at this

omit [Fintype X] [DecidableEq X] [DecidableEq V] [DecidableEq Z] in
/-- **HM, (3.26)**, p. 129: with `E_tz_{t+1} = Rz_t`, the linearised equations
`g_x'x̄' + g_y'ȳ' + g_z'Rz + g_xx̄ + g_yȳ + g_zz = 0` are `B̂[x̄'; ȳ'] = Â[x̄; ȳ] + Ĉz` with
`Â = −[g_x g_y]`, `B̂ = [g_x' g_y']`, `Ĉ = −g_z'R − g_z`. -/
theorem eq_3_26 {E : Type*} [Fintype X] (gx' gx : Matrix E X K) (gy' gy : Matrix E V K)
    (gz' gz : Matrix E Z K) (R : Matrix Z Z K) (x' x : X → K) (y' y : V → K) (z : Z → K) :
    gx' *ᵥ x' + gy' *ᵥ y' + gz' *ᵥ (R *ᵥ z) + gx *ᵥ x + gy *ᵥ y + gz *ᵥ z = 0 ↔
      fromCols gx' gy' *ᵥ Sum.elim x' y' =
        fromCols (-gx) (-gy) *ᵥ Sum.elim x y + (-(gz' * R) - gz) *ᵥ z := by
  rw [fromCols_mulVec_sumElim, fromCols_mulVec_sumElim]
  simp only [neg_mulVec, sub_mulVec, ← mulVec_mulVec]
  constructor
  · intro h
    rw [← sub_eq_zero, ← h]
    abel
  · intro h
    rw [← sub_eq_zero.2 h]
    abel

omit [DecidableEq V] in
/-- **HM, (3.27)–(3.30)**, pp. 129–130 (QZ route). Let `P` have a left inverse (`P = Uᴴ`),
`PB̄V̄ = [[S̄_xx, S̄_xv], [0, S̄_vv]]`, `PĀV̄ = [[T̄_xx, T̄_xv], [0, T̄_vv]]`, `PC̄ = [Q̄_x; Q̄_v]`,
and let `Φ` solve `S̄_vvΦR − T̄_vvΦ = Q̄_v` (3.28). With `V̄_xx` and `S̄_xx` invertible, the policy
(3.30a)–(3.30b), `h^v_x = V̄_vxV̄_xx⁻¹`, `h^v_z = (V̄_vv − V̄_vxV̄_xx⁻¹V̄_xv)Φ`,
`h^x_x = V̄_xxS̄_xx⁻¹T̄_xxV̄_xx⁻¹`, `h^x_z = V̄_xxS̄_xx⁻¹(T̄_xvΦ − S̄_xvΦR + Q̄_x) + V̄_xvΦR −
V̄_xxS̄_xx⁻¹T̄_xxV̄_xx⁻¹V̄_xvΦ`, solves `B̄E_t[x̄_{t+1}; v̄_{t+1}] = Ā[x̄_t; v̄_t] + C̄z_t`. -/
theorem eq_3_30 {Rw : Type*} [Fintype Rw] [DecidableEq Rw] {Ab Bb : Matrix Rw (X ⊕ V) K}
    {Cb : Matrix Rw Z K} {P : Matrix (X ⊕ V) Rw K} {Pl : Matrix Rw (X ⊕ V) K}
    {V11 Sxx Txx : Matrix X X K} {V12 Sxv Txv : Matrix X V K} {V21 : Matrix V X K}
    {V22 Svv Tvv : Matrix V V K} {Qx : Matrix X Z K} {Qv Φ : Matrix V Z K} {R : Matrix Z Z K}
    (hPl : Pl * P = 1) (hS : P * Bb * fromBlocks V11 V12 V21 V22 = fromBlocks Sxx Sxv 0 Svv)
    (hT : P * Ab * fromBlocks V11 V12 V21 V22 = fromBlocks Txx Txv 0 Tvv)
    (hQ : P * Cb = fromRows Qx Qv) (hΦ : Svv * Φ * R - Tvv * Φ = Qv) (hV11 : IsUnit V11.det)
    (hS11 : IsUnit Sxx.det) :
    Bb * fromBlocks (V11 * Sxx⁻¹ * Txx * V11⁻¹)
        (V11 * Sxx⁻¹ * (Txv * Φ - Sxv * Φ * R + Qx) + V12 * Φ * R -
          V11 * Sxx⁻¹ * Txx * V11⁻¹ * V12 * Φ)
        (V21 * V11⁻¹ * (V11 * Sxx⁻¹ * Txx * V11⁻¹))
        (V21 * V11⁻¹ * (V11 * Sxx⁻¹ * (Txv * Φ - Sxv * Φ * R + Qx) + V12 * Φ * R -
          V11 * Sxx⁻¹ * Txx * V11⁻¹ * V12 * Φ) + (V22 - V21 * V11⁻¹ * V12) * Φ * R) =
      Ab * fromBlocks 1 0 (V21 * V11⁻¹) ((V22 - V21 * V11⁻¹ * V12) * Φ) +
        Cb * fromCols (0 : Matrix Z X K) (1 : Matrix Z Z K) := by
  set J := Sxx⁻¹ * (Txv * Φ - Sxv * Φ * R + Qx) - Sxx⁻¹ * Txx * V11⁻¹ * V12 * Φ with hJ
  -- the policy in the transformed variables
  have hPc : fromBlocks 1 0 (V21 * V11⁻¹) ((V22 - V21 * V11⁻¹ * V12) * Φ) =
      fromBlocks V11 V12 V21 V22 * fromBlocks V11⁻¹ (-(V11⁻¹ * V12 * Φ)) 0 Φ := by
    rw [fromBlocks_multiply]
    refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_zero, add_zero, mul_nonsing_inv _ hV11]
    · simp only [Matrix.mul_neg, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hV11]
      abel
    · rw [Matrix.mul_zero, add_zero]
    · simp only [Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]
      abel
  have hPn : fromBlocks (V11 * Sxx⁻¹ * Txx * V11⁻¹)
        (V11 * Sxx⁻¹ * (Txv * Φ - Sxv * Φ * R + Qx) + V12 * Φ * R -
          V11 * Sxx⁻¹ * Txx * V11⁻¹ * V12 * Φ)
        (V21 * V11⁻¹ * (V11 * Sxx⁻¹ * Txx * V11⁻¹))
        (V21 * V11⁻¹ * (V11 * Sxx⁻¹ * (Txv * Φ - Sxv * Φ * R + Qx) + V12 * Φ * R -
          V11 * Sxx⁻¹ * Txx * V11⁻¹ * V12 * Φ) + (V22 - V21 * V11⁻¹ * V12) * Φ * R) =
      fromBlocks V11 V12 V21 V22 * fromBlocks (Sxx⁻¹ * Txx * V11⁻¹) J 0 (Φ * R) := by
    rw [fromBlocks_multiply]
    refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.mul_zero, add_zero, Matrix.mul_assoc]
    · rw [hJ]
      simp only [Matrix.mul_sub, Matrix.mul_assoc]
      abel
    · simp only [Matrix.mul_zero, add_zero, Matrix.mul_assoc,
        nonsing_inv_mul_cancel_left _ _ hV11]
    · rw [hJ]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc,
        nonsing_inv_mul_cancel_left _ _ hV11]
      abel
  have hcancel : ∀ M N : Matrix Rw (X ⊕ Z) K, P * M = P * N → M = N := fun M N h => by
    rw [← Matrix.one_mul M, ← Matrix.one_mul N, ← hPl, Matrix.mul_assoc, Matrix.mul_assoc, h]
  refine hcancel _ _ ?_
  rw [hPn, hPc, Matrix.mul_add]
  simp only [← Matrix.mul_assoc]
  rw [hS, hT, hQ, fromBlocks_multiply, fromBlocks_multiply, fromRows_mul_fromCols, fromBlocks_add]
  refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_zero, add_zero, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hS11]
  · rw [hJ]
    simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ hS11]
    abel
  · simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  · rw [← hΦ]
    simp only [Matrix.zero_mul, zero_add, Matrix.mul_one, Matrix.mul_assoc]
    abel

end HM.PerturbationSolutions
