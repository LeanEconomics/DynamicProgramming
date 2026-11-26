/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFiscalPoliciesGrowth.LagOperator
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Once-and-for-all jumps, pulses and the state-space form (LS §11.10.3–§11.10.5, pp. 422–424)

* (11.10.9)–(11.10.11): for a component of `z_t` that jumps from 0 to `z̄` at `T`, the forward
  sums `v_t = ∑ λ₁^{−i}z_{t+i}` and `h_t = ∑ λ₁^{−i}z_{t+i+1}` in closed form (`eq_11_10_10`,
  `eq_11_10_11`), and Hall's formulas for `k_{t+1}` (`hall_k_before`, `hall_k_after`).
* (11.10.12)–(11.10.13): if `x̄_{t+1} = A_x x̄_t` and `z_t = G_z x̄_t`, the forward sum
  `w_t = ∑ λ₁^{−j}x̄_{t+j}` solves `(I − λ₁⁻¹A_x)w_t = x̄_t`, so
  `∑ λ₁^{−j}z_{t+j} = G_z(I − λ₁⁻¹A_x)⁻¹x̄_t` and `∑ λ₁^{−j}z_{t+j+1} = G_z(I − λ₁⁻¹A_x)⁻¹A_x x̄_t`
  (`eq_11_10_13_fixed`, `eq_11_10_13a`, `eq_11_10_13b`).
* (11.10.14)–(11.10.15): the shift matrices. On `ℝ^{n+1}` started at the last unit vector, the
  first coordinate of `x̄_t` is `1` exactly for `t ≥ n` (jump) and exactly at `t = n` (pulse)
  (`eq_11_10_14`, `eq_11_10_15`).

**Correction.** The book's `T × T` matrix (11.10.14) with `x̄₀ = e_T` switches `z_t` on at
`t = T − 1`, not at `T` (`eq_11_10_14_printed_off_by_one`); a `(T + 1) × (T + 1)` matrix gives the
jump at `T` (`eq_11_10_14_corrected`). "At `T = 0`" in the text is a typo for "at `t = T`".
-/

namespace LS.FiscalPoliciesGrowth

open Finset Filter Topology Matrix

/-- The path (11.10.9) (LS, p. 422): `z_t = 0` for `t ≤ T − 1` and `z̄` for `t ≥ T`. -/
def hallStep (T : ℕ) (zbar : ℝ) (t : ℕ) : ℝ := if T ≤ t then zbar else 0

/-- The forward sum of the step path converges for `|θ| < 1`. -/
theorem hall_summable {θ zbar : ℝ} (hθ : |θ| < 1) (T t : ℕ) :
    Summable fun i => θ ^ i * hallStep T zbar (t + i) := by
  refine la_fwd_summable (M := |zbar|) hθ (fun s => ?_) t
  unfold hallStep
  split_ifs <;> simp

/-- **(11.10.10)** (LS, p. 422), with `θ = λ₁⁻¹`, `|θ| < 1`: for `t ≤ T`,
`v_t = θ^{T−t}z̄/(1 − θ)`; for `t ≥ T`, `v_t = z̄/(1 − θ)`. -/
theorem eq_11_10_10 {θ zbar : ℝ} (hθ : |θ| < 1) (T t : ℕ) :
    laFwd θ (hallStep T zbar) t =
      if t ≤ T then θ ^ (T - t) * zbar / (1 - θ) else zbar / (1 - θ) := by
  have hθ1 : θ < 1 := lt_of_le_of_lt (le_abs_self θ) hθ
  have hgeo : ∑' i : ℕ, θ ^ i = (1 - θ)⁻¹ := tsum_geometric_of_abs_lt_one hθ
  unfold laFwd
  have hs := hall_summable (zbar := zbar) hθ T t
  rw [← hs.sum_add_tsum_nat_add (T - t)]
  have hfin : ∑ i ∈ range (T - t), θ ^ i * hallStep T zbar (t + i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have : ¬ T ≤ t + i := by have := mem_range.mp hi; omega
    simp [hallStep, this]
  have htail : ∀ i, θ ^ (i + (T - t)) * hallStep T zbar (t + (i + (T - t))) =
      θ ^ (T - t) * (θ ^ i * zbar) := by
    intro i
    have : T ≤ t + (i + (T - t)) := by omega
    simp only [hallStep, this, ↓reduceIte, pow_add]
    ring
  rw [hfin, zero_add]
  simp only [htail]
  rw [tsum_mul_left, tsum_mul_right, hgeo]
  split_ifs with h
  · field_simp
  · have : T - t = 0 := by omega
    rw [this, pow_zero, one_mul]
    field_simp

/-- **(11.10.11)** (LS, p. 422): `h_t = ∑ θⁱz_{t+i+1} = v_{t+1}`; for `t ≤ T − 1` it is
`θ^{T−(t+1)}z̄/(1 − θ)`, for `t ≥ T − 1` it is `z̄/(1 − θ)`. -/
theorem eq_11_10_11 {θ zbar : ℝ} (hθ : |θ| < 1) (T t : ℕ) :
    ∑' i, θ ^ i * hallStep T zbar (t + i + 1) =
      if t + 1 ≤ T then θ ^ (T - (t + 1)) * zbar / (1 - θ) else zbar / (1 - θ) := by
  rw [← eq_11_10_10 hθ T (t + 1)]
  unfold laFwd
  refine tsum_congr fun i => ?_
  rw [show t + i + 1 = t + 1 + i by ring]

/-- The forcing of (11.10.2) along a Hall jump: `b_t = A₀ + A₁z_t + A₂z_{t+1}`. -/
def hallForcing (A0 A1 A2 : ℝ) (T : ℕ) (zbar : ℝ) (t : ℕ) : ℝ :=
  A0 + A1 * hallStep T zbar t + A2 * hallStep T zbar (t + 1)

/-- The forward sum of the Hall forcing: `A₀/(1 − θ) + A₁v_t + A₂h_t`. -/
theorem hall_fwd_forcing {θ A0 A1 A2 zbar : ℝ} (hθ : |θ| < 1) (T t : ℕ) :
    laFwd θ (hallForcing A0 A1 A2 T zbar) t = A0 / (1 - θ) + A1 * laFwd θ (hallStep T zbar) t
      + A2 * ∑' i, θ ^ i * hallStep T zbar (t + i + 1) := by
  have hgeo : HasSum (fun i : ℕ => θ ^ i) (1 - θ)⁻¹ := hasSum_geometric_of_abs_lt_one hθ
  have h1 := hall_summable (zbar := zbar) hθ T t
  have h2 := hall_summable (zbar := zbar) hθ T (t + 1)
  have h2' : Summable fun i => θ ^ i * hallStep T zbar (t + i + 1) := by
    refine h2.congr fun i => ?_
    rw [show t + 1 + i = t + i + 1 by ring]
  unfold laFwd hallForcing
  have : (fun i => θ ^ i * (A0 + A1 * hallStep T zbar (t + i) + A2 *
      hallStep T zbar (t + i + 1))) = fun i => (A0 * θ ^ i + A1 * (θ ^ i * hallStep T zbar (t + i)))
        + A2 * (θ ^ i * hallStep T zbar (t + i + 1)) := by
    funext i
    ring
  rw [this, ((hgeo.summable.mul_left A0).add (h1.mul_left A1)).tsum_add (h2'.mul_left A2),
    (hgeo.summable.mul_left A0).tsum_add (h1.mul_left A1), tsum_mul_left, tsum_mul_left,
    tsum_mul_left, hgeo.tsum_eq, div_eq_mul_inv]

/-- **Hall's formula before the jump** (LS, p. 423): for `t ≤ T − 1`,
`k_{t+1} = λ₂k_t − (φ₀λ₁)⁻¹A₀/(1 − λ₁⁻¹) − (φ₀λ₁)⁻¹λ₁^{−(T−t)}/(1 − λ₁⁻¹)(A₁ + A₂λ₁)z̄`. -/
theorem hall_k_before {φ0 l1 l2 k0 A0 A1 A2 zbar : ℝ} (hl1 : 1 < |l1|) {T t : ℕ} (ht : t < T) :
    laSolution φ0 l1 l2 k0 (hallForcing A0 A1 A2 T zbar) (t + 1) =
      l2 * laSolution φ0 l1 l2 k0 (hallForcing A0 A1 A2 T zbar) t
        - (φ0 * l1)⁻¹ * A0 / (1 - l1⁻¹)
        - (φ0 * l1)⁻¹ * (l1⁻¹ ^ (T - t) / (1 - l1⁻¹)) * (A1 + A2 * l1) * zbar := by
  have hθ : |l1⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hl1
  have hl0 : l1 ≠ 0 := by rintro rfl; norm_num at hl1
  have hθ1 : 1 - l1⁻¹ ≠ 0 := by
    intro h
    have : l1⁻¹ = 1 := by linarith
    rw [this, abs_one] at hθ
    exact lt_irrefl _ hθ
  unfold laSolution
  rw [laPath_succ, hall_fwd_forcing hθ, eq_11_10_10 hθ, eq_11_10_11 hθ]
  have h1 : t ≤ T := ht.le
  have h2 : t + 1 ≤ T := ht
  simp only [h1, h2, ↓reduceIte]
  have hp : l1⁻¹ ^ (T - t) = l1⁻¹ * l1⁻¹ ^ (T - (t + 1)) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hp]
  field_simp
  ring

/-- **Hall's formula after the jump** (LS, p. 423): for `t ≥ T`,
`k_{t+1} = λ₂k_t − (φ₀λ₁)⁻¹[A₀ + (A₁ + A₂)z̄]/(1 − λ₁⁻¹)`. -/
theorem hall_k_after {φ0 l1 l2 k0 A0 A1 A2 zbar : ℝ} (hl1 : 1 < |l1|) {T t : ℕ} (ht : T ≤ t) :
    laSolution φ0 l1 l2 k0 (hallForcing A0 A1 A2 T zbar) (t + 1) =
      l2 * laSolution φ0 l1 l2 k0 (hallForcing A0 A1 A2 T zbar) t
        - (φ0 * l1)⁻¹ * (A0 + (A1 + A2) * zbar) / (1 - l1⁻¹) := by
  have hθ : |l1⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hl1
  unfold laSolution
  rw [laPath_succ, hall_fwd_forcing hθ, eq_11_10_10 hθ, eq_11_10_11 hθ]
  by_cases h1 : t ≤ T
  · have hTt : t = T := le_antisymm h1 ht
    subst hTt
    have h2 : ¬ t + 1 ≤ t := by omega
    simp only [h1, h2, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]
    ring
  · have h2 : ¬ t + 1 ≤ T := by omega
    simp only [h1, h2, ↓reduceIte]
    ring

/-- A dot product of a convergent vector series converges. -/
theorem hall_dot_summable {n : ℕ} (a : Fin n → ℝ) {v : ℕ → Fin n → ℝ} (hv : Summable v) :
    Summable fun j => a ⬝ᵥ v j := by
  have hc : ∀ i, Summable fun j => v j i := fun i => Pi.summable.mp hv i
  simp only [dotProduct]
  exact summable_sum fun i _ => (hc i).mul_left (a i)

/-- A dot product commutes with a convergent vector series. -/
theorem hall_dot_tsum {n : ℕ} (a : Fin n → ℝ) {v : ℕ → Fin n → ℝ} (hv : Summable v) :
    a ⬝ᵥ (∑' j, v j) = ∑' j, a ⬝ᵥ v j := by
  have hc : ∀ i, Summable fun j => v j i := fun i => Pi.summable.mp hv i
  simp only [dotProduct]
  rw [Summable.tsum_finsetSum fun i _ => (hc i).mul_left (a i)]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.tsum_apply hv, tsum_mul_left]

/-- The image of a convergent vector series under a matrix converges. -/
theorem hall_mulVec_summable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {v : ℕ → Fin n → ℝ}
    (hv : Summable v) : Summable fun j => A *ᵥ v j :=
  Pi.summable.mpr fun i => hall_dot_summable (A i) hv

/-- A matrix commutes with a convergent vector series. -/
theorem hall_mulVec_tsum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {v : ℕ → Fin n → ℝ}
    (hv : Summable v) : A *ᵥ (∑' j, v j) = ∑' j, A *ᵥ v j := by
  funext i
  rw [Pi.tsum_apply (hall_mulVec_summable A hv)]
  exact hall_dot_tsum (A i) hv

/-- **(11.10.13)**, the fixed-point form (LS, p. 423): if `x̄_{t+1} = A_x x̄_t` and the vector
series `w_t = ∑ θʲx̄_{t+j}` converge, then `(I − θA_x)w_t = x̄_t`. -/
theorem eq_11_10_13_fixed {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} {x : ℕ → Fin n → ℝ}
    (hx : ∀ t, x (t + 1) = A *ᵥ x t) (hs : ∀ t, Summable fun j => θ ^ j • x (t + j)) (t : ℕ) :
    (1 - θ • A) *ᵥ (∑' j, θ ^ j • x (t + j)) = x t := by
  have hstep : ∑' j, θ ^ j • x (t + j) = x t + θ • ∑' j, θ ^ j • x (t + 1 + j) := by
    rw [(hs t).tsum_eq_zero_add, ← Summable.tsum_const_smul θ (hs (t + 1))]
    simp only [pow_zero, one_smul, add_zero]
    congr 1
    refine tsum_congr fun j => ?_
    rw [pow_succ, mul_comm, mul_smul, show t + (j + 1) = t + 1 + j by ring]
  have hshift : ∑' j, θ ^ j • x (t + 1 + j) = A *ᵥ ∑' j, θ ^ j • x (t + j) := by
    rw [hall_mulVec_tsum A (hs t)]
    refine tsum_congr fun j => ?_
    rw [Matrix.mulVec_smul, show t + 1 + j = t + j + 1 by ring, hx]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← hshift]
  nth_rewrite 1 [hstep]
  abel

/-- **(11.10.13a)** (LS, p. 423): if moreover `I − θA_x` is invertible (`θ = λ₁⁻¹`), then
`∑_j θʲz_{t+j} = G_z(I − θA_x)⁻¹x̄_t` for `z_t = G_z x̄_t`. -/
theorem eq_11_10_13a {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
    {θ : ℝ} {x : ℕ → Fin n → ℝ} (hx : ∀ t, x (t + 1) = A *ᵥ x t)
    (hs : ∀ t, Summable fun j => θ ^ j • x (t + j)) (hdet : IsUnit (1 - θ • A).det) (t : ℕ) :
    ∑' j, θ ^ j • (G *ᵥ x (t + j)) = G *ᵥ ((1 - θ • A)⁻¹ *ᵥ x t) := by
  have hw := eq_11_10_13_fixed hx hs t
  have hinv : ∑' j, θ ^ j • x (t + j) = (1 - θ • A)⁻¹ *ᵥ x t := by
    rw [← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [← hinv, hall_mulVec_tsum G (hs t)]
  refine tsum_congr fun j => ?_
  rw [Matrix.mulVec_smul]

/-- **(11.10.13b)** (LS, p. 423): `∑_j θʲz_{t+j+1} = G_z(I − θA_x)⁻¹A_x x̄_t`. -/
theorem eq_11_10_13b {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
    {θ : ℝ} {x : ℕ → Fin n → ℝ} (hx : ∀ t, x (t + 1) = A *ᵥ x t)
    (hs : ∀ t, Summable fun j => θ ^ j • x (t + j)) (hdet : IsUnit (1 - θ • A).det) (t : ℕ) :
    ∑' j, θ ^ j • (G *ᵥ x (t + j + 1)) = G *ᵥ ((1 - θ • A)⁻¹ *ᵥ (A *ᵥ x t)) := by
  rw [← hx t, ← eq_11_10_13a hx hs hdet (t + 1)]
  refine tsum_congr fun j => ?_
  rw [show t + j + 1 = t + 1 + j by ring]

/-- **(11.10.13c)** (LS, p. 423): with `b_t = A₀ + A₁·z_t + A₂·z_{t+1}`, `z_t = G_z x̄_t` and
`|θ| < 1`, the forward sum in (11.10.8) is
`A₀/(1 − θ) + A₁·G_z(I − θA_x)⁻¹x̄_t + A₂·G_z(I − θA_x)⁻¹A_x x̄_t`. -/
theorem eq_11_10_13c {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
    {θ A0 : ℝ} {A1 A2 : Fin m → ℝ} {x : ℕ → Fin n → ℝ} (hθ : |θ| < 1)
    (hx : ∀ t, x (t + 1) = A *ᵥ x t) (hs : ∀ t, Summable fun j => θ ^ j • x (t + j))
    (hdet : IsUnit (1 - θ • A).det) (t : ℕ) :
    laFwd θ (fun s => A0 + A1 ⬝ᵥ (G *ᵥ x s) + A2 ⬝ᵥ (G *ᵥ x (s + 1))) t =
      A0 / (1 - θ) + A1 ⬝ᵥ (G *ᵥ ((1 - θ • A)⁻¹ *ᵥ x t))
        + A2 ⬝ᵥ (G *ᵥ ((1 - θ • A)⁻¹ *ᵥ (A *ᵥ x t))) := by
  have hgeo : HasSum (fun i : ℕ => θ ^ i) (1 - θ)⁻¹ := hasSum_geometric_of_abs_lt_one hθ
  have hGs : ∀ t, Summable fun j => θ ^ j • (G *ᵥ x (t + j)) := by
    intro t
    refine (hall_mulVec_summable G (hs t)).congr fun j => ?_
    rw [Matrix.mulVec_smul]
  have hGs1 : Summable fun j => θ ^ j • (G *ᵥ x (t + j + 1)) := by
    refine (hGs (t + 1)).congr fun j => ?_
    rw [show t + 1 + j = t + j + 1 by ring]
  have e1 := hall_dot_tsum A1 (hGs t)
  have e2 := hall_dot_tsum A2 hGs1
  have s1 := hall_dot_summable A1 (hGs t)
  have s2 := hall_dot_summable A2 hGs1
  rw [eq_11_10_13a hx hs hdet t] at e1
  rw [eq_11_10_13b hx hs hdet t] at e2
  simp only [dotProduct_smul, smul_eq_mul] at e1 e2 s1 s2
  unfold laFwd
  have : (fun j => θ ^ j * (A0 + A1 ⬝ᵥ (G *ᵥ x (t + j)) + A2 ⬝ᵥ (G *ᵥ x (t + j + 1)))) =
      fun j => (A0 * θ ^ j + θ ^ j * A1 ⬝ᵥ (G *ᵥ x (t + j))) +
        θ ^ j * A2 ⬝ᵥ (G *ᵥ x (t + j + 1)) := by
    funext j
    ring
  rw [this, ((hgeo.summable.mul_left A0).add s1).tsum_add s2,
    (hgeo.summable.mul_left A0).tsum_add s1, tsum_mul_left, hgeo.tsum_eq, ← e1, ← e2,
    div_eq_mul_inv]

/-- The jump matrix (11.10.14) on `ℝ^{n+1}` (LS, p. 424): `[0 I; 0 1]`, i.e. ones on the
superdiagonal and in the bottom-right corner. -/
def hallJumpMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j =>
  if (j : ℕ) = (i : ℕ) + 1 ∨ ((i : ℕ) = n ∧ (j : ℕ) = n) then 1 else 0

/-- The pulse matrix (11.10.15) on `ℝ^{n+1}` (LS, p. 424): `[0 I; 0 0]`. -/
def hallPulseMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j =>
  if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

/-- LS, (11.10.14), p. 424: started at the last unit vector, the jump system has
`x̄_{t,i} = 1` iff `i + t ≥ n`. -/
theorem hall_jump_path (n : ℕ) {x : ℕ → Fin (n + 1) → ℝ}
    (hx0 : x 0 = Pi.single (Fin.last n) 1) (hx : ∀ t, x (t + 1) = hallJumpMat n *ᵥ x t) :
    ∀ t (i : Fin (n + 1)), x t i = if n ≤ (i : ℕ) + t then 1 else 0 := by
  intro t
  induction t with
  | zero =>
    intro i
    rw [hx0]
    have hi := i.isLt
    by_cases h : i = Fin.last n
    · subst h
      simp
    · have : ¬ n ≤ (i : ℕ) + 0 := by
        intro h'
        apply h
        ext
        simp only [Fin.val_last]
        omega
      simp [h]
      omega
  | succ t ih =>
    intro i
    rw [hx t]
    simp only [mulVec, dotProduct, ih]
    have hi := i.isLt
    by_cases hin : (i : ℕ) < n
    · rw [sum_eq_single (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 1))]
      · simp only [hallJumpMat, true_or, ↓reduceIte, one_mul]
        simp only [show (i : ℕ) + 1 + t = i + (t + 1) by ring]
      · intro j _ hj
        have h1 : (j : ℕ) ≠ (i : ℕ) + 1 := fun h => hj (Fin.ext h)
        have h2 : ¬ ((i : ℕ) = n ∧ (j : ℕ) = n) := fun h => by omega
        simp [hallJumpMat, h1, h2]
      · intro h
        exact absurd (mem_univ _) h
    · have hin' : (i : ℕ) = n := by omega
      rw [sum_eq_single (Fin.last n)]
      · simp only [hallJumpMat, Fin.val_last, hin', and_self, or_true, ↓reduceIte, one_mul]
        have : n ≤ n + (t + 1) := by omega
        have : n ≤ n + t := by omega
        simp [*]
      · intro j _ hj
        have hjl : (j : ℕ) ≠ n := fun h => hj (Fin.ext (by simp [h]))
        have hj1 : (j : ℕ) ≠ (i : ℕ) + 1 := by have := j.isLt; omega
        simp [hallJumpMat, hj1, hjl]
      · intro h
        exact absurd (mem_univ _) h

/-- **(11.10.14)** (LS, p. 424): with `x̄₀` the last unit vector of `ℝ^{n+1}` and
`G_z = [z̄ 0 ⋯ 0]`, `z_t = G_z x̄_t` is `0` for `t < n` and `z̄` for `t ≥ n`. -/
theorem eq_11_10_14 (n : ℕ) (zbar : ℝ) {x : ℕ → Fin (n + 1) → ℝ}
    (hx0 : x 0 = Pi.single (Fin.last n) 1) (hx : ∀ t, x (t + 1) = hallJumpMat n *ᵥ x t)
    (t : ℕ) : zbar * x t 0 = hallStep n zbar t := by
  rw [hall_jump_path n hx0 hx t 0, hallStep]
  simp only [Fin.val_zero, zero_add]
  split_ifs <;> ring

/-- LS, p. 424 (printed error): with the book's `T × T` matrix (`n + 1 = T`) and `x̄₀ = e_T`,
the jump happens at `t = T − 1`, one period early: `z_{T−1} = z̄`. -/
theorem eq_11_10_14_printed_off_by_one (T : ℕ) (zbar : ℝ)
    {x : ℕ → Fin (T - 1 + 1) → ℝ} (hx0 : x 0 = Pi.single (Fin.last (T - 1)) 1)
    (hx : ∀ t, x (t + 1) = hallJumpMat (T - 1) *ᵥ x t) :
    zbar * x (T - 1) 0 = zbar ∧ ∀ t, t < T - 1 → zbar * x t 0 = 0 := by
  have h := eq_11_10_14 (T - 1) zbar hx0 hx
  refine ⟨by rw [h, hallStep]; simp, fun t ht => ?_⟩
  rw [h, hallStep]
  have : ¬ T - 1 ≤ t := by omega
  simp [this]

/-- LS, p. 424 (corrected): a `(T + 1) × (T + 1)` jump matrix started at `e_{T+1}` switches `z_t`
on exactly at `t = T`, as (11.10.9) requires. -/
theorem eq_11_10_14_corrected (T : ℕ) (zbar : ℝ) {x : ℕ → Fin (T + 1) → ℝ}
    (hx0 : x 0 = Pi.single (Fin.last T) 1) (hx : ∀ t, x (t + 1) = hallJumpMat T *ᵥ x t)
    (t : ℕ) : zbar * x t 0 = hallStep T zbar t :=
  eq_11_10_14 T zbar hx0 hx t

/-- LS, (11.10.15), p. 424: the pulse system started at the last unit vector has
`x̄_{t,i} = 1` iff `i + t = n`. -/
theorem hall_pulse_path (n : ℕ) {x : ℕ → Fin (n + 1) → ℝ}
    (hx0 : x 0 = Pi.single (Fin.last n) 1) (hx : ∀ t, x (t + 1) = hallPulseMat n *ᵥ x t) :
    ∀ t (i : Fin (n + 1)), x t i = if (i : ℕ) + t = n then 1 else 0 := by
  intro t
  induction t with
  | zero =>
    intro i
    rw [hx0]
    by_cases h : i = Fin.last n
    · subst h
      simp
    · have : (i : ℕ) + 0 ≠ n := by
        intro h'
        apply h
        ext
        simp only [Fin.val_last]
        omega
      simp [h]
      omega
  | succ t ih =>
    intro i
    rw [hx t]
    simp only [mulVec, dotProduct, ih]
    have hi := i.isLt
    by_cases hin : (i : ℕ) < n
    · rw [sum_eq_single (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 1))]
      · simp only [hallPulseMat, ↓reduceIte, one_mul]
        simp only [show (i : ℕ) + 1 + t = i + (t + 1) by ring]
      · intro j _ hj
        have h1 : (j : ℕ) ≠ (i : ℕ) + 1 := fun h => hj (Fin.ext h)
        simp [hallPulseMat, h1]
      · intro h
        exact absurd (mem_univ _) h
    · have h0 : ∀ j : Fin (n + 1), hallPulseMat n i j = 0 := by
        intro j
        have : (j : ℕ) ≠ (i : ℕ) + 1 := by have := j.isLt; omega
        simp [hallPulseMat, this]
      have : (i : ℕ) + (t + 1) ≠ n := by omega
      simp [h0, this]

/-- **(11.10.15)** (LS, p. 424): with the pulse matrix on `ℝ^{n+1}`, `z_t = z̄` at `t = n` and
`0` otherwise: a one-time pulse at `t = n` (the book's `T × T` version pulses at `T − 1`). -/
theorem eq_11_10_15 (n : ℕ) (zbar : ℝ) {x : ℕ → Fin (n + 1) → ℝ}
    (hx0 : x 0 = Pi.single (Fin.last n) 1) (hx : ∀ t, x (t + 1) = hallPulseMat n *ᵥ x t)
    (t : ℕ) : zbar * x t 0 = if t = n then zbar else 0 := by
  rw [hall_pulse_path n hx0 hx t 0]
  simp only [Fin.val_zero, zero_add]
  split_ifs <;> ring

end LS.FiscalPoliciesGrowth
