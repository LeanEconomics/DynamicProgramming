/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import BFYRiccatiODE.Companion

/-!
# Scalar Riccati equations: closed forms, blow-up, and the nonsymmetric equation (6.21)

Tool project beyond the text of Bensoussan, Frehse and Yam, *Mean Field Games and Mean Field
Type Control Theory* (2013). One-dimensional instances (`1 × 1` matrices over `Unit`,
`ric_sc a`) of the matrix theory, with closed forms.

* The scalar equation: `ric_IsSol` for `1 × 1` data is the scalar ODE
  `dp/dt = -(p a₁ + a₂ p - p n p + q)` (`ric_sc_isSol_iff`, `ric_sc_entry_deriv`).
* Closed forms on `[0, T]`: `p(t) = λ tanh(λ(T - t))` solves `dp/dt = p² - λ²`, `p(T) = 0`
  (`ric_scalar_tanh`); `p(t) = coth(T - t + c)`, `c > 0`, solves `dp/dt = p² - 1`,
  `p(T) = coth c` (`ric_scalar_coth`); `p(t) = 1/(d + T - t)`, `d > 0`, solves `dp/dt = p²`,
  `p(T) = 1/d` (`ric_scalar_rational`). The first is the global solution of
  `ric_exists_unique` for `A = 0`, `B = R = 1`, `Q = λ²`, `Q_T = 0` (`ric_scalar_tanh_unique`).
* Blow-up: `dp/dt = p²`, `p(T) = -1` has the solution `1/(T - 1 - t)` on every `[s, T]` with
  `s > T - 1` (`ric_scalar_blowup_local`), unbounded as `t ↓ T - 1`, and no solution on `[0, T]`
  when `T ≥ 1` (`ric_scalar_no_solution`): the sign conditions of the global theorem cannot be
  dropped (`ric_indefinite_blowup`: `Q = 0`, `Q_T = -1`).
* The nonsymmetric Riccati equation (6.21) of the mean field game: for the scalar data
  `A = Ā = 0`, `B = R = 1`, `Q = Q̄ = 0`, `S = 0`, `Q_T = 0`, `Q̄_T = 1`, `S_T = 2` (all costs
  convex, (6.35) holds), (6.21) has a solution on `[0, T]` iff `T < 1` (`ric_eq_6_21_iff`),
  while the symmetric (6.36) has the solution `1/(1 + T - t)` for every `T`
  (`ric_eq_6_36_instance`): "the mean field type control problem has solutions more generally
  than the mean field game problem" (p. 51).
* Correction to p. 48, "the existence of a solution of (6.17) is equivalent to finding a
  solution of (6.21)": for the same data and `T = 2`, (6.17) has a solution for every initial
  mean `x̄₀` (`ric_eq_6_17_solvable`), while (6.21) has none on `[0, 2]`.
-/

namespace BFY.RiccatiODE

open Set Matrix

/-- The `1 × 1` matrix with entry `a`. -/
def ric_sc (a : ℝ) : Matrix Unit Unit ℝ := Matrix.of fun _ _ => a

/-- Sum of `1 × 1` matrices. -/
theorem ric_sc_add (a b : ℝ) : ric_sc a + ric_sc b = ric_sc (a + b) := by
  ext
  simp [ric_sc]

/-- Difference of `1 × 1` matrices. -/
theorem ric_sc_sub (a b : ℝ) : ric_sc a - ric_sc b = ric_sc (a - b) := by
  ext
  simp [ric_sc]

/-- Product of `1 × 1` matrices. -/
theorem ric_sc_mul (a b : ℝ) : ric_sc a * ric_sc b = ric_sc (a * b) := by
  ext
  simp [ric_sc, Matrix.mul_apply]

/-- Transpose of a `1 × 1` matrix. -/
theorem ric_sc_transpose (a : ℝ) : (ric_sc a)ᵀ = ric_sc a := by
  ext
  simp [ric_sc]

/-- The identity is `ric_sc 1`. -/
theorem ric_sc_one : (1 : Matrix Unit Unit ℝ) = ric_sc 1 := by
  ext
  simp [ric_sc]

/-- The inverse of `ric_sc 1` is itself. -/
theorem ric_sc_one_inv : (ric_sc 1)⁻¹ = ric_sc 1 := by
  rw [← ric_sc_one, inv_one]

/-- `ric_sc a ⪰ 0` for `a ≥ 0`. -/
theorem ric_sc_posSemidef {a : ℝ} (ha : 0 ≤ a) : (ric_sc a).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext
    simp [ric_sc]
  · simp only [star_trivial, ric_sc, dotProduct, mulVec, Finset.univ_unique,
      Finset.sum_singleton, of_apply]
    nlinarith [sq_nonneg (x ())]

/-- `ric_sc a ≻ 0` for `a > 0`. -/
theorem ric_sc_posDef {a : ℝ} (ha : 0 < a) : (ric_sc a).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
  · ext
    simp [ric_sc]
  · have hx0 : x () ≠ 0 := fun h => hx (funext fun u => by cases u; exact h)
    simp only [star_trivial, ric_sc, dotProduct, mulVec, Finset.univ_unique,
      Finset.sum_singleton, of_apply]
    have := mul_pos ha (mul_self_pos.2 hx0)
    nlinarith

/-- The Riccati field for `1 × 1` data. -/
theorem ric_field_sc (a₁ a₂ n q p : ℝ) :
    ric_field (ric_sc a₁) (ric_sc a₂) (ric_sc n) (ric_sc q) (ric_sc p) =
      ric_sc (-(p * a₁ + a₂ * p - p * n * p + q)) := by
  ext
  simp [ric_field, ric_sc, Matrix.mul_apply]

/-- The entry of the Riccati field for `1 × 1` coefficients at any `1 × 1` matrix. -/
theorem ric_field_sc_apply (a₁ a₂ n q : ℝ) (P : Matrix Unit Unit ℝ) :
    ric_field (ric_sc a₁) (ric_sc a₂) (ric_sc n) (ric_sc q) P () () =
      -(P () () * a₁ + a₂ * P () () - P () () * n * P () () + q) := by
  simp [ric_field, ric_sc, Matrix.mul_apply]

/-- **Scalar form of the Riccati equation.** For `1 × 1` data and `P = ric_sc ∘ p`,
`ric_IsSol` is the scalar ODE `dp/dt = -(p a₁ + a₂ p - p n p + q)`. -/
theorem ric_sc_isSol_iff (a₁ a₂ n q : ℝ) {s T : ℝ} (p : ℝ → ℝ) :
    ric_IsSol (ric_sc a₁) (ric_sc a₂) (ric_sc n) (ric_sc q) s T (fun t => ric_sc (p t)) ↔
      ∀ t ∈ Icc s T,
        HasDerivWithinAt p (-(p t * a₁ + a₂ * p t - p t * n * p t + q)) (Icc s T) t := by
  constructor
  · intro h t ht
    have := ric_hasDerivWithinAt_entry (h t ht) () ()
    rwa [ric_field_sc] at this
  · intro h t ht
    rw [ric_field_sc]
    exact hasDerivWithinAt_pi.2 fun _ => h t ht

/-- The `(1,1)` entry of any `1 × 1` solution solves the scalar equation. -/
theorem ric_sc_entry_deriv {a₁ a₂ n q s T : ℝ} {P : ℝ → Matrix Unit Unit ℝ}
    (hP : ric_IsSol (ric_sc a₁) (ric_sc a₂) (ric_sc n) (ric_sc q) s T P) :
    ∀ t ∈ Icc s T, HasDerivWithinAt (fun τ => P τ () ())
      (-(P t () () * a₁ + a₂ * P t () () - P t () () * n * P t () () + q)) (Icc s T) t :=
  fun t ht => by
    have := ric_hasDerivWithinAt_entry (hP t ht) () ()
    rwa [ric_field_sc_apply] at this

/-- A `1 × 1` matrix acts on vectors by scalar multiplication. -/
theorem ric_sc_mulVec (a : ℝ) (v : Unit → ℝ) : ric_sc a *ᵥ v = a • v := by
  ext
  simp [ric_sc, mulVec, dotProduct]

/-- The derivative of `λ tanh(λ(T - t))` is `(λ tanh(λ(T - t)))² - λ²`. -/
theorem ric_scalar_tanh_deriv (lam T t : ℝ) :
    HasDerivAt (fun τ => lam * Real.tanh (lam * (T - τ)))
      ((lam * Real.tanh (lam * (T - t))) ^ 2 - lam ^ 2) t := by
  have hf : (fun τ => lam * Real.tanh (lam * (T - τ))) =
      fun τ => lam * (Real.sinh (lam * (T - τ)) / Real.cosh (lam * (T - τ))) := by
    funext τ
    rw [Real.tanh_eq_sinh_div_cosh]
  rw [hf, Real.tanh_eq_sinh_div_cosh]
  have hu : HasDerivAt (fun τ => lam * (T - τ)) (-lam) t := by
    simpa using ((hasDerivAt_id t).const_sub T).const_mul lam
  have hs := (Real.hasDerivAt_sinh _).comp t hu
  have hc := (Real.hasDerivAt_cosh _).comp t hu
  have hq := (hs.div hc (Real.cosh_pos _).ne').const_mul lam
  refine hq.congr_deriv ?_
  have hcp := (Real.cosh_pos (lam * (T - t))).ne'
  simp only [Function.comp_apply]
  field_simp
  ring

/-- **The `tanh` closed form.** `p(t) = λ tanh(λ(T - t))` solves `dp/dt = p² - λ²`, `p(T) = 0`,
on `[0, T]`: the Riccati equation with `A = 0`, `N = 1`, `Q = λ²`, `Q_T = 0`. -/
theorem ric_scalar_tanh (lam T : ℝ) :
    ric_IsSol (ric_sc 0) (ric_sc 0) (ric_sc 1) (ric_sc (lam ^ 2)) 0 T
      (fun t => ric_sc (lam * Real.tanh (lam * (T - t)))) ∧
    ric_sc (lam * Real.tanh (lam * (T - T))) = ric_sc 0 := by
  refine ⟨(ric_sc_isSol_iff 0 0 1 (lam ^ 2) _).2 fun t _ =>
    (ric_scalar_tanh_deriv lam T t).hasDerivWithinAt.congr_deriv (by ring), by simp⟩

/-- The `tanh` closed form is the global solution of `ric_exists_unique` for `A = 0`,
`B = R = 1`, `Q = λ² ⪰ 0`, `Q_T = 0`: every solution on `[0, T]` is `λ tanh(λ(T - t))`. -/
theorem ric_scalar_tanh_unique (lam : ℝ) {T : ℝ} {P : ℝ → Matrix Unit Unit ℝ}
    (hP : ric_IsSol (ric_sc 0) (ric_sc 0) (ric_sc 1 * (ric_sc 1)⁻¹ * (ric_sc 1)ᵀ)
      (ric_sc (lam ^ 2)) 0 T P) (hPT : P T = ric_sc 0) :
    ∀ t ∈ Icc 0 T, P t = ric_sc (lam * Real.tanh (lam * (T - t))) := by
  simp only [ric_sc_one_inv, ric_sc_transpose, ric_sc_mul, mul_one] at hP
  obtain ⟨h, hT⟩ := ric_scalar_tanh lam T
  exact ric_unique hP h (by rw [hPT, hT])

/-- **The `coth` closed form.** For `c > 0`, `p(t) = coth(T - t + c)` solves
`dp/dt = p² - 1` (`A = 0`, `N = 1`, `Q = 1`) on `[0, T]`, with `p(T) = coth c > 1`. -/
theorem ric_scalar_coth {c : ℝ} (hc : 0 < c) (T : ℝ) :
    ric_IsSol (ric_sc 0) (ric_sc 0) (ric_sc 1) (ric_sc 1) 0 T
      (fun t => ric_sc (Real.cosh (T - t + c) / Real.sinh (T - t + c))) := by
  refine (ric_sc_isSol_iff 0 0 1 1 _).2 fun t ht => ?_
  have hpos : 0 < T - t + c := by linarith [ht.2]
  have hsp := (Real.sinh_pos_iff.2 hpos).ne'
  have hu : HasDerivAt (fun τ => T - τ + c) (-1) t := by
    simpa using ((hasDerivAt_id t).const_sub T).add_const c
  have hs := (Real.hasDerivAt_sinh _).comp t hu
  have hco := (Real.hasDerivAt_cosh _).comp t hu
  refine (hco.div hs hsp).hasDerivWithinAt.congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

/-- **The rational closed form.** For `d > 0`, `p(t) = 1/(d + T - t)` solves `dp/dt = p²`
(`A = 0`, `N = 1`, `Q = 0`) on `[0, T]`, with `p(T) = 1/d`. -/
theorem ric_scalar_rational {d : ℝ} (hd : 0 < d) (T : ℝ) :
    ric_IsSol (ric_sc 0) (ric_sc 0) (ric_sc 1) (ric_sc 0) 0 T
      (fun t => ric_sc (1 / (d + T - t))) := by
  refine (ric_sc_isSol_iff 0 0 1 0 _).2 fun t ht => ?_
  have hpos : 0 < d + T - t := by linarith [ht.2]
  have hu : HasDerivAt (fun τ => d + T - τ) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (d + T)
  refine ((hu.inv hpos.ne').const_mul 1).hasDerivWithinAt.congr_deriv ?_
  field_simp
  ring

/-- **Local solution that blows up.** For `T - 1 < s ≤ T`, `p(t) = 1/(T - 1 - t)` solves
`dp/dt = p²`, `p(T) = -1`, on `[s, T]`. -/
theorem ric_scalar_blowup_local {s T : ℝ} (hs : T - 1 < s) :
    ric_IsSol (ric_sc 0) (ric_sc 0) (ric_sc 1) (ric_sc 0) s T
      (fun t => ric_sc (1 / (T - 1 - t))) ∧ ric_sc (1 / (T - 1 - T)) = ric_sc (-1) := by
  refine ⟨(ric_sc_isSol_iff 0 0 1 0 _).2 fun t ht => ?_, by norm_num⟩
  have hneg : T - 1 - t < 0 := by linarith [ht.1]
  have hu : HasDerivAt (fun τ => T - 1 - τ) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (T - 1)
  refine ((hu.inv hneg.ne).const_mul 1).hasDerivWithinAt.congr_deriv ?_
  field_simp
  ring

/-- The local solution `1/(T - 1 - t)` is unbounded as `t ↓ T - 1`. -/
theorem ric_scalar_blowup_unbounded (T : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ t ∈ Ioc (T - 1) T, M < |1 / (T - 1 - t)| := by
  have hM1 : (0 : ℝ) < 1 / (M + 1) := by positivity
  refine ⟨T - 1 + 1 / (M + 1), ⟨by linarith, ?_⟩, ?_⟩
  · have : 1 / (M + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  · have h : T - 1 - (T - 1 + 1 / (M + 1)) = -(1 / (M + 1)) := by ring
    rw [h, one_div_neg_eq_neg_one_div, one_div_one_div, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < M + 1)]
    linarith

/-- **No solution on `[0, T]` for `T ≥ 1`.** `dp/dt = p²`, `p(T) = -1` has no solution on
`[0, T]` when `T ≥ 1`. Proof: `h(t) = p(t)(T - 1 - t) - 1` satisfies `dh/dt = p h`, `h(T) = 0`,
so `h ≡ 0` by uniqueness, but `h(T - 1) = -1`. -/
theorem ric_scalar_no_solution {T : ℝ} (hT : 1 ≤ T) {p : ℝ → ℝ}
    (hp : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (p t ^ 2) (Icc 0 T) t) (hpT : p T = -1) : False := by
  set h : ℝ → ℝ := fun t => p t * (T - 1 - t) - 1 with hhdef
  have hh : ∀ t ∈ Icc 0 T, HasDerivWithinAt h (p t * h t) (Icc 0 T) t := fun t ht => by
    have hl : HasDerivWithinAt (fun τ : ℝ => T - 1 - τ) (-1) (Icc 0 T) t := by
      simpa using (hasDerivWithinAt_id t (Icc 0 T)).const_sub (T - 1)
    refine (((hp t ht).mul hl).sub_const 1).congr_deriv ?_
    rw [hhdef]
    ring
  have hpc : ContinuousOn p (Icc 0 T) := fun t ht => (hp t ht).continuousWithinAt
  have hhc : ContinuousOn h (Icc 0 T) := fun t ht => (hh t ht).continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hpc
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, by linarith⟩)
  have hlip : ∀ t ∈ Ioc 0 T, LipschitzOnWith ⟨K, hK0⟩ (fun x => p t * x) univ :=
    fun t ht => LipschitzOnWith.of_dist_le_mul fun x _ y _ => by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      have := hK t (Ioc_subset_Icc_self ht)
      rw [Real.norm_eq_abs] at this
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have heq := ODE_solution_unique_of_mem_Icc_left (v := fun t x => p t * x)
    (s := fun _ => univ) hlip hhc
    (fun t ht => (hh t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2⟩)) (fun _ _ => trivial)
    (continuousOn_const (c := (0 : ℝ)))
    (fun t _ => (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr_deriv (mul_zero _).symm)
    (fun _ _ => trivial) (by rw [hhdef]; simp only [hpT]; ring)
  have h1 := heq (show T - 1 ∈ Icc 0 T from ⟨by linarith, by linarith⟩)
  rw [hhdef] at h1
  simp at h1

/-- **The sign conditions cannot be dropped.** With `A = 0`, `B = R = 1`, `Q = 0` but the
indefinite terminal value `Q_T = -1`, the Riccati equation has no solution on `[0, T]` for
`T ≥ 1` (while `ric_local_exists` gives one near `T`, here `1/(T - 1 - t)`). -/
theorem ric_indefinite_blowup {T : ℝ} (hT : 1 ≤ T) :
    ¬ ∃ P : ℝ → Matrix Unit Unit ℝ, P T = ric_sc (-1) ∧
      ric_IsSol (ric_sc 0) (ric_sc 0) (ric_sc 1 * (ric_sc 1)⁻¹ * (ric_sc 1)ᵀ) (ric_sc 0) 0 T P := by
  rintro ⟨P, hPT, hP⟩
  simp only [ric_sc_one_inv, ric_sc_transpose, ric_sc_mul, mul_one] at hP
  refine ric_scalar_no_solution hT (p := fun t => P t () ()) (fun t ht => ?_) (by
    rw [hPT]
    rfl)
  refine (ric_sc_entry_deriv hP t ht).congr_deriv ?_
  ring

/-- The `N` matrix of the scalar example: `B R⁻¹ Bᵀ = 1` for `B = R = 1`. -/
theorem ric_sc_N_one : ric_sc 1 * (ric_sc 1)⁻¹ * (ric_sc 1)ᵀ = ric_sc 1 := by
  simp only [ric_sc_one_inv, ric_sc_transpose, ric_sc_mul, mul_one]

/-- The data of the scalar example in the form of (6.21): `A + Ā = 0`, `Q + Q̄(I - S) = 0`,
`Q_T + Q̄_T(I - S_T) = -1` for `A = Ā = 0`, `Q = Q̄ = 0`, `S = 0`, `Q_T = 0`, `Q̄_T = 1`,
`S_T = 2`. -/
theorem ric_sc_data_6_21 :
    ric_sc 0 + ric_sc 0 = ric_sc 0 ∧ ric_sc 0 + ric_sc 0 * (1 - ric_sc 0) = ric_sc 0 ∧
      ric_sc 0 + ric_sc 1 * (1 - ric_sc 2) = ric_sc (-1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [ric_sc_one, ric_sc_sub, ric_sc_mul, ric_sc_add]
    norm_num

/-- BFY, (6.21), p. 48 [level (a)]: **the nonsymmetric Riccati equation of the mean field game
can blow up.** For the scalar data `A = Ā = 0`, `B = R = 1`, `Q = Q̄ = 0`, `S = 0`, `Q_T = 0`,
`Q̄_T = 1`, `S_T = 2`, the equation `dΣ/dt + Σ(A + Ā) + AᵀΣ - Σ B R⁻¹ Bᵀ Σ + Q + Q̄(I - S) = 0`,
`Σ(T) = Q_T + Q̄_T(I - S_T)`, has a solution on `[0, T]` iff `T < 1` (it is `1/(T - 1 - t)`). -/
theorem ric_eq_6_21_iff {T : ℝ} :
    (∃ Sig : ℝ → Matrix Unit Unit ℝ, Sig T = ric_sc 0 + ric_sc 1 * (1 - ric_sc 2) ∧
      ric_IsSol (ric_sc 0 + ric_sc 0) (ric_sc 0) (ric_sc 1 * (ric_sc 1)⁻¹ * (ric_sc 1)ᵀ)
        (ric_sc 0 + ric_sc 0 * (1 - ric_sc 0)) 0 T Sig) ↔ T < 1 := by
  obtain ⟨h1, h2, h3⟩ := ric_sc_data_6_21
  rw [h1, h2, h3]
  constructor
  · rintro ⟨Sig, hT, hS⟩
    by_contra hT1
    rw [not_lt] at hT1
    exact ric_indefinite_blowup hT1 ⟨Sig, hT, hS⟩
  · intro hT1
    obtain ⟨hS, hST⟩ := ric_scalar_blowup_local (s := 0) (T := T) (by linarith)
    rw [ric_sc_N_one]
    exact ⟨fun t => ric_sc (1 / (T - 1 - t)), hST, hS⟩

/-- BFY, (6.35)–(6.36), p. 51 [level (a)]: for the same scalar data as `ric_eq_6_21_iff` (all
cost matrices `⪰ 0`, `R ≻ 0`), condition (6.35) holds and the symmetric Riccati equation (6.36)
has the solution `Σ(t) = 1/(1 + T - t)` on `[0, T]` for every `T ≥ 0`. -/
theorem ric_eq_6_36_instance (T : ℝ) :
    (ric_sc 0).PosSemidef ∧ (ric_sc 1).PosSemidef ∧ (ric_sc 1).PosDef ∧
    (ric_sc 0 + (1 - ric_sc 0)ᵀ * ric_sc 0 * (1 - ric_sc 0)).PosSemidef ∧
    (ric_sc 0 + (1 - ric_sc 2)ᵀ * ric_sc 1 * (1 - ric_sc 2)).PosSemidef ∧
    ric_IsSol (ric_sc 0 + ric_sc 0) (ric_sc 0 + ric_sc 0)
      (ric_sc 1 * (ric_sc 1)⁻¹ * (ric_sc 1)ᵀ)
      (ric_sc 0 + (1 - ric_sc 0)ᵀ * ric_sc 0 * (1 - ric_sc 0)) 0 T
      (fun t => ric_sc (1 / (1 + T - t))) ∧
    ric_sc (1 / (1 + T - T)) = ric_sc 0 + (1 - ric_sc 2)ᵀ * ric_sc 1 * (1 - ric_sc 2) := by
  have e1 : ric_sc 0 + (1 - ric_sc 0)ᵀ * ric_sc 0 * (1 - ric_sc 0) = ric_sc 0 := by
    rw [ric_sc_one]
    simp only [ric_sc_sub, ric_sc_transpose, ric_sc_mul, ric_sc_add]
    norm_num
  have e2 : ric_sc 0 + (1 - ric_sc 2)ᵀ * ric_sc 1 * (1 - ric_sc 2) = ric_sc 1 := by
    rw [ric_sc_one]
    simp only [ric_sc_sub, ric_sc_transpose, ric_sc_mul, ric_sc_add]
    norm_num
  rw [e1, e2, ric_sc_N_one, ric_sc_data_6_21.1]
  refine ⟨ric_sc_posSemidef le_rfl, ric_sc_posSemidef zero_le_one, ric_sc_posDef one_pos,
    ric_sc_posSemidef le_rfl, ric_sc_posSemidef zero_le_one, ric_scalar_rational one_pos T,
    by norm_num⟩

/-- BFY, p. 48, after (6.22) [level (a)]: **correction** ("the existence of a solution of (6.17) is
equivalent to finding a solution of (6.21)"). For the scalar data of `ric_eq_6_21_iff` and `T = 2`,
the mean system (6.17), `dX̄/dt = (A + Ā)X̄ - B R⁻¹ BᵀȲ`, `X̄(0) = x̄₀`, `-dȲ/dt = AᵀȲ + (Q + Q̄(I -
S))X̄`, `Ȳ(T) = (Q_T + Q̄_T(I - S_T))X̄(T)`, has a solution for every `x̄₀` (namely `X̄(t) = (1 -
t)x̄₀`, `Ȳ ≡ x̄₀`), although (6.21) has no solution on `[0, 2]`. -/
theorem ric_eq_6_17_solvable :
    (∀ x₀ : Unit → ℝ, ∃ X Y : ℝ → Unit → ℝ, X 0 = x₀ ∧
      Y 2 = (ric_sc 0 + ric_sc 1 * (1 - ric_sc 2)) *ᵥ X 2 ∧ ∀ τ ∈ Icc (0 : ℝ) 2,
        HasDerivWithinAt X ((ric_sc 0 + ric_sc 0) *ᵥ X τ
          - (ric_sc 1 * (ric_sc 1)⁻¹ * (ric_sc 1)ᵀ) *ᵥ Y τ) (Icc 0 2) τ ∧
        HasDerivWithinAt Y (-((ric_sc 0)ᵀ *ᵥ Y τ
          + (ric_sc 0 + ric_sc 0 * (1 - ric_sc 0)) *ᵥ X τ)) (Icc 0 2) τ) ∧
    ¬ ∃ Sig : ℝ → Matrix Unit Unit ℝ, Sig 2 = ric_sc 0 + ric_sc 1 * (1 - ric_sc 2) ∧
      ric_IsSol (ric_sc 0 + ric_sc 0) (ric_sc 0) (ric_sc 1 * (ric_sc 1)⁻¹ * (ric_sc 1)ᵀ)
        (ric_sc 0 + ric_sc 0 * (1 - ric_sc 0)) 0 2 Sig := by
  refine ⟨fun x₀ => ?_, fun h => by have := ric_eq_6_21_iff.1 h; norm_num at this⟩
  obtain ⟨h1, h2, h3⟩ := ric_sc_data_6_21
  rw [h1, h2, h3, ric_sc_N_one, ric_sc_transpose]
  refine ⟨fun t => (1 - t) • x₀, fun _ => x₀, by simp, ?_, fun τ _ => ⟨?_, ?_⟩⟩
  · rw [ric_sc_mulVec]
    ext
    simp
    ring
  · refine (((hasDerivAt_id τ).const_sub 1).smul_const x₀).hasDerivWithinAt.congr_deriv ?_
    rw [ric_sc_mulVec, ric_sc_mulVec]
    ext
    simp
  · refine (hasDerivWithinAt_const τ _ x₀).congr_deriv ?_
    rw [ric_sc_mulVec, ric_sc_mulVec]
    simp

/-- BFY, (6.32), p. 50 [level (a)]: **the printed sign is wrong.** For `Q = 0`, `Q̄ = 1`, `S = 2`
the printed coefficient `Q + Q̄ - (Q̄S - SᵀQ̄(I - S)) = -3` differs from the coefficient
`Q + (I - S)ᵀQ̄(I - S) = 1` of (6.34); the corrected sign gives it (`ric_eq_6_32_coeff`). -/
theorem ric_eq_6_32_printed :
    ric_sc 0 + ric_sc 1 - (ric_sc 1 * ric_sc 2 - (ric_sc 2)ᵀ * ric_sc 1 * (1 - ric_sc 2)) ≠
      ric_sc 0 + (1 - ric_sc 2)ᵀ * ric_sc 1 * (1 - ric_sc 2) := by
  simp only [ric_sc_one, ric_sc_sub, ric_sc_transpose, ric_sc_mul, ric_sc_add]
  intro h
  have := congrFun (congrFun h ()) ()
  simp only [ric_sc, of_apply] at this
  norm_num at this

end BFY.RiccatiODE
