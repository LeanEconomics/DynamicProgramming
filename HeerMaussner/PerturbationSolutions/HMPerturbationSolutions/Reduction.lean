/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import HMLinearAlgebra.QR

/-!
# System reduction: static and dynamic equations

HM, §3.2.3, (3.7)–(3.9) and (3.14)–(3.16), pp. 123–126. The first `n(u)` equations of the
linearised model are static (only period-`t` variables); solving them for `ū_t` reduces the model
to a smaller pencil `(Ã, B̃)` in `(w̄, v̄)`.

Generic layout over a field `K`: `s` is the vector of remaining variables (`s = (x̄, z, v̄)` in
(3.9)), `u` the variables solved from the static block `C_uū_t = −C_ss_t` (`C_s = [C_x C_z C_v]`),
and the dynamic block, with the process (2.21b) appended, is
`D_sE_ts_{t+1} + F_ss_t = −D_uE_tū_{t+1} − F_uū_t` (3.8b), where in the book
`D_s = [[D_x, D_z, D_v], [0, I, 0]]`, `F_s = [[F_x, F_z, F_v], [0, −R, 0]]`, `D_u = [D_u; 0]`,
`F_u = [F_u; 0]`.

* (3.7): the partition of the linearised equations into the static and the dynamic block
  (`eq_3_7`).
* (3.8a): `ū_t = −C_u⁻¹C_ss_t` (`eq_3_8a`).
* (3.9): substituting (3.8a) at `t` and `t + 1` turns (3.8b) into `B̃E_ts_{t+1} = Ãs_t` with
  `B̃ = D_s − D_uC_u⁻¹C_s`, `Ã = −F_s + F_uC_u⁻¹C_s` (`eq_3_9`).
* (3.14)–(3.15): `h^u_w = −C_u⁻¹(C_w + C_vh^v_w)` (`eq_3_14`).
* (3.16): reordering by an orthogonal `Q` and a permutation `P` gives an equivalent system
  (`eq_3_16`), the solution maps back as `h^y_w = Ph̃^y_w` (`eq_3_16d`), and a full-row-rank
  `C_y` admits `P`, `Q` with `C̃_u` invertible (`eq_3_16a_exists`, from (12.38)).

**Correction.** (3.9b) and (3.9c) are printed with the wrong signs on the correction terms,
`B̃ = D_s + D_uC_u⁻¹C_s` and `Ã = −F_s − F_uC_u⁻¹C_s`; substituting (3.8a) gives
`B̃ = D_s − D_uC_u⁻¹C_s`, `Ã = −F_s + F_uC_u⁻¹C_s` (as in (3.18b)–(3.18c)). The printed reduced
system is not equivalent to (3.8) (`eq_3_9_printed_false`).
-/

namespace HM.PerturbationSolutions

open Matrix

variable {K : Type*} [Field K] {U Sv Rd : Type*} [Fintype U] [DecidableEq U] [Fintype Sv]

omit [Fintype U] [DecidableEq U] in
/-- **HM, (3.7)**, p. 123: with the static equations first, the Jacobian rows are
`[0 0 0 C_x C_z C_y]` and `[D_x D_z D_y F_x F_z F_y]`, and the linearised system is
`C_yȳ_t = −C_xx̄_t − C_zz_t` (3.7a) together with
`D_xx̄_{t+1} + D_zz_{t+1} + F_xx̄_t + F_zz_t = −D_yȳ_{t+1} − F_yȳ_t` (3.7b). -/
theorem eq_3_7 {X Z Yv Ed : Type*} [Fintype X] [Fintype Z] [Fintype Yv]
    (Cx : Matrix U X K) (Cz : Matrix U Z K) (Cy : Matrix U Yv K) (Dx Fx : Matrix Ed X K)
    (Dz Fz : Matrix Ed Z K) (Dy Fy : Matrix Ed Yv K) (x' x : X → K) (z' z : Z → K)
    (y' y : Yv → K) :
    fromRows 0 Dx *ᵥ x' + fromRows 0 Dz *ᵥ z' + fromRows 0 Dy *ᵥ y' + fromRows Cx Fx *ᵥ x +
        fromRows Cz Fz *ᵥ z + fromRows Cy Fy *ᵥ y = 0 ↔
      Cy *ᵥ y = -(Cx *ᵥ x) - Cz *ᵥ z ∧
        Dx *ᵥ x' + Dz *ᵥ z' + Fx *ᵥ x + Fz *ᵥ z = -(Dy *ᵥ y') - Fy *ᵥ y := by
  simp only [fromRows_mulVec, zero_mulVec]
  constructor
  · intro h
    have h1 : ∀ i, (Cx *ᵥ x) i + (Cz *ᵥ z) i + (Cy *ᵥ y) i = 0 := fun i => by
      have := congrFun h (Sum.inl i)
      simpa [add_assoc] using this
    have h2 : ∀ i, (Dx *ᵥ x') i + (Dz *ᵥ z') i + (Dy *ᵥ y') i + (Fx *ᵥ x) i + (Fz *ᵥ z) i +
        (Fy *ᵥ y) i = 0 := fun i => by
      have := congrFun h (Sum.inr i)
      simpa using this
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · simp only [Pi.sub_apply, Pi.neg_apply]
      linear_combination h1 i
    · simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]
      linear_combination h2 i
  · rintro ⟨h1, h2⟩
    funext i
    rcases i with i | i
    · have := congrFun h1 i
      simp only [Pi.sub_apply, Pi.neg_apply] at this
      simp only [Pi.add_apply, Sum.elim_inl, Pi.zero_apply]
      linear_combination this
    · have := congrFun h2 i
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at this
      simp only [Pi.add_apply, Sum.elim_inr, Pi.zero_apply]
      linear_combination this

/-- **HM, (3.8a)**, p. 124: with `C_u` invertible, the static block `C_uū_t = −C_ss_t` is
`ū_t = −C_u⁻¹C_ss_t`. -/
theorem eq_3_8a {Cu : Matrix U U K} (hCu : IsUnit Cu.det) (Cs : Matrix U Sv K) (u : U → K)
    (s : Sv → K) : Cu *ᵥ u = -(Cs *ᵥ s) ↔ u = -((Cu⁻¹ * Cs) *ᵥ s) := by
  constructor
  · intro h
    calc u = Cu⁻¹ *ᵥ (Cu *ᵥ u) := by rw [mulVec_mulVec, nonsing_inv_mul _ hCu, one_mulVec]
      _ = -((Cu⁻¹ * Cs) *ᵥ s) := by rw [h, mulVec_neg, mulVec_mulVec]
  · intro h
    rw [h, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hCu,
      Matrix.one_mul]

/-- **HM, (3.9)**, p. 124 (corrected): if the static block holds at `t` and `t + 1`, the
dynamic block (3.8b) `D_ss' + F_ss = −D_uū' − F_uū` holds iff `B̃s' = Ãs` with
`B̃ = D_s − D_uC_u⁻¹C_s` and `Ã = −F_s + F_uC_u⁻¹C_s`. -/
theorem eq_3_9 {Cu : Matrix U U K} (hCu : IsUnit Cu.det) (Cs : Matrix U Sv K)
    (Ds Fs : Matrix Rd Sv K) (Du Fu : Matrix Rd U K) {u' u : U → K} {s' s : Sv → K}
    (hu' : Cu *ᵥ u' = -(Cs *ᵥ s')) (hu : Cu *ᵥ u = -(Cs *ᵥ s)) :
    Ds *ᵥ s' + Fs *ᵥ s = -(Du *ᵥ u') - Fu *ᵥ u ↔
      (Ds - Du * Cu⁻¹ * Cs) *ᵥ s' = (-Fs + Fu * Cu⁻¹ * Cs) *ᵥ s := by
  rw [eq_3_8a hCu] at hu' hu
  rw [hu', hu]
  simp only [sub_mulVec, add_mulVec, neg_mulVec, mulVec_neg, mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · intro h
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  · intro h
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel

/-- HM, (3.9b)–(3.9c), p. 124, as printed: with `B̃ = D_s + D_uC_u⁻¹C_s` and
`Ã = −F_s − F_uC_u⁻¹C_s` the reduced system is not equivalent to (3.8): for `1 × 1` data
`D_s = D_u = C_u = C_s = 1`, `F_s = F_u = 0`, the vectors `s = 0`, `s' = 1`, `ū = 0`, `ū' = −1`
satisfy (3.8) but `B̃s' ≠ Ãs`. -/
theorem eq_3_9_printed_false :
    let Cu : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Cs : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ds : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Du : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Fs : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Fu : Matrix (Fin 1) (Fin 1) ℝ := 0
    let s' : Fin 1 → ℝ := fun _ => 1
    let s : Fin 1 → ℝ := 0
    let u' : Fin 1 → ℝ := fun _ => -1
    let u : Fin 1 → ℝ := 0
    Cu *ᵥ u' = -(Cs *ᵥ s') ∧ Cu *ᵥ u = -(Cs *ᵥ s) ∧
      Ds *ᵥ s' + Fs *ᵥ s = -(Du *ᵥ u') - Fu *ᵥ u ∧
      (Ds + Du * Cu⁻¹ * Cs) *ᵥ s' ≠ (-Fs - Fu * Cu⁻¹ * Cs) *ᵥ s := by
  intro Cu Cs Ds Du Fs Fu s' s u' u
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    simp [Cu, Cs, u', s']
  · funext i
    simp [Cu, Cs, u, s]
  · funext i
    simp [Ds, Fs, Du, Fu, u', u, s', s]
  · intro h
    have := congrFun h 0
    simp [Ds, Du, Cu, Cs, Fs, Fu, s', s] at this
    norm_num at this

/-- **HM, (3.14)–(3.15)**, p. 125: if `v̄_t = h^v_ww̄_t` and the static block
`C_uū_t = −C_ww̄_t − C_vv̄_t` holds, then `ū_t = h^u_ww̄_t` with
`h^u_w = −C_u⁻¹(C_w + C_vh^v_w)` (`= C_u⁻¹[−C_x −C_z −C_v][I; h^v_w]`), so
`h^y_w = [h^u_w; h^v_w]`. -/
theorem eq_3_14 {Wv V : Type*} [Fintype Wv] [Fintype V] {Cu : Matrix U U K}
    (hCu : IsUnit Cu.det) (Cw : Matrix U Wv K) (Cv : Matrix U V K) (hv : Matrix V Wv K)
    (w : Wv → K) (u : U → K) (hstat : Cu *ᵥ u = -(Cw *ᵥ w) - Cv *ᵥ (hv *ᵥ w)) :
    u = (-(Cu⁻¹ * (Cw + Cv * hv))) *ᵥ w ∧
      Sum.elim u (hv *ᵥ w) = fromRows (-(Cu⁻¹ * (Cw + Cv * hv))) hv *ᵥ w := by
  have hu : u = -((Cu⁻¹ * (Cw + Cv * hv)) *ᵥ w) := by
    refine (eq_3_8a hCu (Cw + Cv * hv) u w).1 ?_
    rw [hstat, add_mulVec, ← mulVec_mulVec, neg_add]
    abel
  rw [neg_mulVec, ← hu]
  exact ⟨rfl, by rw [fromRows_mulVec, neg_mulVec, ← hu]⟩

/-- **HM, (3.16a)–(3.16c)**, p. 126: for an invertible `Q` and `P` with `PPᵀ = I`, the static and
dynamic blocks hold for `ȳ_t` iff they hold, with `QᵀC_yP`, `QᵀC_x`, `QᵀC_z`, `D_yP`, `F_yP`,
for the reordered variables `Pᵀȳ_t`. -/
theorem eq_3_16 {X Z Yv Ed : Type*} [Fintype X] [Fintype Z] [Fintype Yv] [DecidableEq Yv]
    {Q : Matrix U U K} (hQ : IsUnit Q.det) {P : Matrix Yv Yv K} (hP : P * Pᵀ = 1)
    (Cx : Matrix U X K) (Cz : Matrix U Z K) (Cy : Matrix U Yv K) (Dx Fx : Matrix Ed X K)
    (Dz Fz : Matrix Ed Z K) (Dy Fy : Matrix Ed Yv K) (x' x : X → K) (z' z : Z → K)
    (y' y : Yv → K) :
    (Cy *ᵥ y = -(Cx *ᵥ x) - Cz *ᵥ z ∧
        Dx *ᵥ x' + Dz *ᵥ z' + Fx *ᵥ x + Fz *ᵥ z = -(Dy *ᵥ y') - Fy *ᵥ y) ↔
      ((Qᵀ * Cy * P) *ᵥ (Pᵀ *ᵥ y) = -((Qᵀ * Cx) *ᵥ x) - (Qᵀ * Cz) *ᵥ z ∧
        Dx *ᵥ x' + Dz *ᵥ z' + Fx *ᵥ x + Fz *ᵥ z =
          -((Dy * P) *ᵥ (Pᵀ *ᵥ y')) - (Fy * P) *ᵥ (Pᵀ *ᵥ y)) := by
  have hPy : ∀ v : Yv → K, P *ᵥ (Pᵀ *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, hP, one_mulVec]
  have hQt : IsUnit Qᵀ.det := by rwa [det_transpose]
  simp only [← mulVec_mulVec, hPy]
  refine and_congr ⟨fun h => by rw [h, mulVec_sub, mulVec_neg], fun h => ?_⟩ Iff.rfl
  have h2 := congrArg (fun v => Qᵀ⁻¹ *ᵥ v) h
  simp only [mulVec_sub, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ hQt,
    Matrix.one_mul] at h2
  exact h2

/-- **HM, (3.16d)**, p. 126: if the reordered jump variables follow `Pᵀȳ_t = h̃^y_ww̄_t`, then
`ȳ_t = h^y_ww̄_t` with `h^y_w = Ph̃^y_w`. -/
theorem eq_3_16d {Yv Wv : Type*} [Fintype Yv] [DecidableEq Yv] [Fintype Wv] {P : Matrix Yv Yv K}
    (hP : P * Pᵀ = 1) (ht : Matrix Yv Wv K) (y : Yv → K) (w : Wv → K)
    (hy : Pᵀ *ᵥ y = ht *ᵥ w) : y = (P * ht) *ᵥ w := by
  rw [← mulVec_mulVec, ← hy, mulVec_mulVec, hP, one_mulVec]

/-- **HM, (3.16a)**, p. 126, with footnote 6 ((12.38)): if `C_y` (`n(u) × n(y)`) has full row
rank `n(u)`, there are a column permutation `P` and an orthogonal `Q` such that the first `n(u)`
columns `C̃_u` of `QᵀC_yP` form an invertible matrix. -/
theorem eq_3_16a_exists {nu ny : ℕ} (hle : nu ≤ ny) (Cy : Matrix (Fin nu) (Fin ny) ℝ)
    (hrank : Cy.rank = nu) :
    ∃ (σ : Equiv.Perm (Fin ny)) (Q : Matrix (Fin nu) (Fin nu) ℝ), Qᵀ * Q = 1 ∧
      ((Qᵀ * Cy.submatrix id σ).submatrix id (Fin.castLE hle)).det ≠ 0 := by
  obtain ⟨σ, Q, R, hQ, hQR, -, hdet⟩ := HM.LinearAlgebra.eq_12_38 hle Cy hrank
  exact ⟨σ, Q, hQ, by rw [hQR]; exact hdet⟩

end HM.PerturbationSolutions
