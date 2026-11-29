/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Technology: constant returns, Euler's theorem and linear profits

Ljungqvist and Sargent (LS), §12.2, pp. 472–473, footnote 3 (p. 481), and the firms' problems of
§12.4.2–§12.4.3 (pp. 476–478), §12.5.2–§12.5.3 (pp. 483–484), §12.8.4–§12.8.5 (p. 492).

* The intensive form `F(k, n) = n f(k/n)` of a constant-returns function (12.2.4) and its
  partial derivatives `F_k = f′(k̂)`, `F_n = f(k̂) − f′(k̂)k̂` (12.2.5), proved as `HasDerivAt`
  statements; Euler's theorem `F = F_k k + F_n n` (footnote 3) for every differentiable
  constant-returns function.
* The "zero or infinity" argument for firms whose profit is linear in the scale of operation:
  a finite positive optimum exists iff the per-unit profit is zero (`tech_linear_profit_iff`),
  with the trichotomy of (12.4.8) (`eq_12_4_8`).
* The type I firm: the first-order condition (12.4.7) for the capital-labour ratio, the factor
  prices (12.4.9) at an interior optimum, and the converse: with a concave intensive form,
  paying each factor its marginal product makes the maximal profit zero (`tech_typeI_profit_le`).
* Departure: p. 473 calls `A_t` multiplying `F(k, n)` a "Harrod-neutral" shock. Scaling the
  whole production function is Hicks-neutral; it is labour-augmenting (Harrod) only in special
  cases such as Cobb–Douglas (`tech_cobb_douglas_harrod`), and not for `F(k, n) = k + n`
  (`tech_hicks_not_harrod`).
-/

namespace LS.RecursiveEquilibriumII

/-- LS, (12.2.4), p. 473: the intensive form `F(k, n) = n f(k/n)` of a constant-returns
production function. -/
noncomputable def tech_F (f : ℝ → ℝ) (k n : ℝ) : ℝ := n * f (k / n)

/-- LS, (12.2.4), p. 473: a function with constant returns to scale equals its intensive form,
with `f = F(·, 1)`. -/
theorem eq_12_2_4 {F : ℝ → ℝ → ℝ}
    (hF : ∀ lam k n : ℝ, 0 < lam → F (lam * k) (lam * n) = lam * F k n) (k : ℝ) {n : ℝ}
    (hn : 0 < n) : F k n = tech_F (fun x => F x 1) k n := by
  unfold tech_F
  have h := hF n (k / n) 1 hn
  rw [mul_div_cancel₀ _ hn.ne', mul_one] at h
  exact h

/-- LS, (12.2.5a), p. 473: `∂[n f(k/n)]/∂k = f′(k̂)`. -/
theorem eq_12_2_5a {f : ℝ → ℝ} {f' k n : ℝ} (hn : n ≠ 0) (hf : HasDerivAt f f' (k / n)) :
    HasDerivAt (fun x => tech_F f x n) f' k := by
  have h1 : HasDerivAt (fun x => x / n) (1 / n) k := (hasDerivAt_id k).div_const n
  have h2 := (hf.comp k h1).const_mul n
  unfold tech_F
  convert h2 using 1
  · rfl
  · field_simp

/-- LS, (12.2.5b), p. 473: `∂[n f(k/n)]/∂n = f(k̂) − f′(k̂)k̂`. -/
theorem eq_12_2_5b {f : ℝ → ℝ} {f' k n : ℝ} (hn : n ≠ 0) (hf : HasDerivAt f f' (k / n)) :
    HasDerivAt (fun y => tech_F f k y) (f (k / n) - f' * (k / n)) n := by
  have h1 : HasDerivAt (fun y => k * y⁻¹) (k * -(n ^ 2)⁻¹) n := (hasDerivAt_inv hn).const_mul k
  have h1' : HasDerivAt (fun y => k / y) (k * -(n ^ 2)⁻¹) n := by
    convert h1 using 1
    funext y
    rw [div_eq_mul_inv]
  have h2 := (hasDerivAt_id n).mul (hf.comp n h1')
  unfold tech_F
  convert h2 using 1
  · rfl
  · simp only [id, Function.comp_apply]
    field_simp
    ring

/-- LS, footnote 3, p. 481 (Euler's theorem), in intensive form:
`n f(k̂) = f′(k̂) k + (f(k̂) − f′(k̂)k̂) n`. -/
theorem tech_euler_intensive (f : ℝ → ℝ) (f' k : ℝ) {n : ℝ} (hn : n ≠ 0) :
    tech_F f k n = f' * k + (f (k / n) - f' * (k / n)) * n := by
  unfold tech_F
  field_simp
  ring

/-- LS, footnote 3, p. 481: Euler's theorem `F(k, n) = F_k(k, n) k + F_n(k, n) n` for a
constant-returns function whose partial derivatives exist (`n > 0`). -/
theorem footnote_12_3 {F : ℝ → ℝ → ℝ}
    (hF : ∀ lam k n : ℝ, 0 < lam → F (lam * k) (lam * n) = lam * F k n) {k n f' Fk Fn : ℝ}
    (hn : 0 < n) (hf : HasDerivAt (fun x => F x 1) f' (k / n))
    (hk : HasDerivAt (fun x => F x n) Fk k) (hnd : HasDerivAt (fun y => F k y) Fn n) :
    F k n = Fk * k + Fn * n := by
  have hk' : HasDerivAt (fun x => F x n) f' k := by
    have h := eq_12_2_5a hn.ne' hf
    have he : (fun x => F x n) = fun x => tech_F (fun x => F x 1) x n :=
      funext fun x => eq_12_2_4 hF x hn
    rw [he]
    exact h
  have hn' : HasDerivAt (fun y => F k y) (F (k / n) 1 - f' * (k / n)) n := by
    have h := eq_12_2_5b hn.ne' hf
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hn] with y hy
    exact eq_12_2_4 hF k hy
  rw [hk.unique hk', hnd.unique hn', eq_12_2_4 hF k hn]
  exact tech_euler_intensive _ _ _ hn.ne'

/-- The tangent-line inequality for a concave function: `f y ≤ f x + f′(x)(y − x)`. -/
theorem tech_concave_tangent {S : Set ℝ} {f : ℝ → ℝ} {f' x y : ℝ} (hfc : ConcaveOn ℝ S f)
    (hx : x ∈ S) (hy : y ∈ S) (hd : HasDerivAt f f' x) : f y ≤ f x + f' * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have h := hfc.slope_le_of_hasDerivAt hx hy hxy hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxy)] at h
    linarith
  · simp
  · have h := hfc.le_slope_of_hasDerivAt hy hx hxy hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at h
    linarith

/-! ## Linear profits: zero or infinity -/

/-- LS, pp. 476–478, 484, 492: a firm whose profit `λx` is linear in its scale `x ≥ 0` has an
optimal positive finite scale iff the per-unit profit `λ` is zero. -/
theorem tech_linear_profit_iff {lam : ℝ} :
    (∃ x > 0, ∀ y ≥ 0, lam * y ≤ lam * x) ↔ lam = 0 := by
  constructor
  · rintro ⟨x, hx, h⟩
    have h1 := h (2 * x) (by linarith)
    have h2 := h 0 le_rfl
    have hle : lam * x ≤ 0 := by nlinarith
    have hge : 0 ≤ lam * x := by simpa using h2
    have hlx : lam * x = 0 := le_antisymm hle hge
    rcases mul_eq_zero.mp hlx with h | h
    · exact h
    · exact absurd h hx.ne'
  · rintro rfl
    exact ⟨1, one_pos, fun y _ => by simp⟩

/-- LS, pp. 476–478: with a positive per-unit profit the profit `λx` is unbounded. -/
theorem tech_linear_profit_pos {lam : ℝ} (hlam : 0 < lam) (M : ℝ) :
    ∃ x ≥ 0, M < lam * x := by
  refine ⟨(|M| + 1) / lam, by positivity, ?_⟩
  rw [mul_div_cancel₀ _ hlam.ne']
  linarith [le_abs_self M]

/-- LS, pp. 476–478: with a negative per-unit profit the only optimal scale is zero. -/
theorem tech_linear_profit_neg {lam x : ℝ} (hlam : lam < 0) (hx : 0 ≤ x) :
    (∀ y ≥ 0, lam * y ≤ lam * x) ↔ x = 0 := by
  constructor
  · intro h
    have h0 := h 0 le_rfl
    simp only [mul_zero] at h0
    by_contra hne
    have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
    nlinarith
  · rintro rfl y hy
    simp only [mul_zero]
    nlinarith

/-- LS, (12.4.8), p. 477: the type I firm's employment decision. With the optimal capital-labour
ratio `k̂⋆`, profit is `n · π` with per-unit profit `π = q A [f(k̂⋆) − f′(k̂⋆)k̂⋆] − w`; if
`π < 0` the only optimal employment is zero, if `π = 0` every employment level is optimal, and
if `π > 0` profit is unbounded. -/
theorem eq_12_4_8 (q A w fk f'k khat : ℝ) :
    let p := q * A * (fk - f'k * khat) - w
    (p < 0 → ∀ n ≥ 0, ((∀ m ≥ 0, p * m ≤ p * n) ↔ n = 0)) ∧
    (p = 0 → ∀ n m : ℝ, p * m ≤ p * n) ∧
    (0 < p → ∀ M, ∃ n ≥ 0, M < p * n) := by
  intro p
  refine ⟨fun hp n hn => tech_linear_profit_neg hp hn, fun hp n m => by simp [hp],
    fun hp M => tech_linear_profit_pos hp M⟩

/-- LS, (12.4.4)–(12.4.6), p. 476: substituting the technology (12.4.5) with equality and the
intensive form (12.2.4), the type I firm's profit at a node is
`n {q A f(k̂) − r k̂ − w}`, linear in the scale `n` given the ratio `k̂ = k/n`. -/
theorem eq_12_4_6 (f : ℝ → ℝ) (q A r w k : ℝ) {n : ℝ} (hn : n ≠ 0) :
    q * (A * tech_F f k n) - r * k - w * n = n * (q * A * f (k / n) - r * (k / n) - w) := by
  unfold tech_F
  field_simp

/-- LS, (12.4.7), p. 476: at an interior profit-maximising capital-labour ratio `k̂⋆ > 0`,
`q A f′(k̂⋆) = r`. -/
theorem eq_12_4_7 {f : ℝ → ℝ} {f' q A r khat : ℝ} (hk : 0 < khat) (hf : HasDerivAt f f' khat)
    (hmax : ∀ x > 0, q * A * f x - r * x ≤ q * A * f khat - r * khat) :
    q * A * f' = r := by
  have hloc : IsLocalMax (fun x => q * A * f x - r * x) khat := by
    filter_upwards [lt_mem_nhds hk] with x hx using hmax x hx
  have hd : HasDerivAt (fun x => q * A * f x - r * x) (q * A * f' - r * 1) khat :=
    (hf.const_mul (q * A)).sub ((hasDerivAt_id khat).const_mul r)
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- LS, (12.4.9) and (12.5.6), pp. 477, 483: at an interior optimum `(k, n)` of the type I firm,
`q A F(k, n) − r k − w n`, each factor is paid its marginal product: `q A F_k = r`,
`q A F_n = w`. -/
theorem eq_12_4_9 {F : ℝ → ℝ → ℝ} {q A r w k n Fk Fn : ℝ} (hk : 0 < k) (hn : 0 < n)
    (hdk : HasDerivAt (fun x => F x n) Fk k) (hdn : HasDerivAt (fun y => F k y) Fn n)
    (hmax : ∀ k' > 0, ∀ n' > 0, q * A * F k' n' - r * k' - w * n' ≤ q * A * F k n - r * k - w * n) :
    q * A * Fk = r ∧ q * A * Fn = w := by
  constructor
  · have hloc : IsLocalMax (fun x => q * A * F x n - r * x - w * n) k := by
      filter_upwards [lt_mem_nhds hk] with x hx using hmax x hx n hn
    have hd : HasDerivAt (fun x => q * A * F x n - r * x - w * n) (q * A * Fk - r * 1) k :=
      ((hdk.const_mul (q * A)).sub ((hasDerivAt_id k).const_mul r)).sub_const (w * n)
    have := hloc.hasDerivAt_eq_zero hd
    linarith
  · have hloc : IsLocalMax (fun y => q * A * F k y - r * k - w * y) n := by
      filter_upwards [lt_mem_nhds hn] with y hy using hmax k hk y hy
    have hd : HasDerivAt (fun y => q * A * F k y - r * k - w * y) (q * A * Fn - w * 1) n :=
      ((hdn.const_mul (q * A)).sub_const (r * k)).sub ((hasDerivAt_id n).const_mul w)
    have := hloc.hasDerivAt_eq_zero hd
    linarith

/-- LS, pp. 477, 484: when factors are paid their marginal products the type I firm earns zero
profit at its chosen scale (Euler's theorem). -/
theorem tech_typeI_zero_profit {q A Fv Fk Fn k n : ℝ} (heul : Fv = Fk * k + Fn * n) :
    q * A * Fv - (q * A * Fk) * k - (q * A * Fn) * n = 0 := by
  rw [heul]
  ring

/-- LS, pp. 476–477, 484: conversely, if the intensive form `f` is concave and differentiable and
the prices are `r = qAf′(k̂⋆)`, `w = qA[f(k̂⋆) − f′(k̂⋆)k̂⋆]` with `qA ≥ 0`, then every
operation `(k, n)` with `n > 0` earns profit at most zero: the type I firm's problem has value
zero and the prices of (12.4.9) support any scale. -/
theorem tech_typeI_profit_le {f : ℝ → ℝ} {f' q A khat k n : ℝ}
    (hfc : ConcaveOn ℝ (Set.Ioi 0) f) (hkhat : 0 < khat) (hf : HasDerivAt f f' khat)
    (hqA : 0 ≤ q * A) (hk : 0 < k) (hn : 0 < n) :
    q * A * tech_F f k n - (q * A * f') * k - (q * A * (f khat - f' * khat)) * n ≤ 0 := by
  have ht := tech_concave_tangent hfc hkhat (show k / n ∈ Set.Ioi 0 from div_pos hk hn) hf
  have h1 : q * A * f (k / n) ≤ q * A * (f khat + f' * (k / n - khat)) :=
    mul_le_mul_of_nonneg_left ht hqA
  have h2 : q * A * tech_F f k n - (q * A * f') * k - (q * A * (f khat - f' * khat)) * n =
      n * (q * A * f (k / n) - q * A * (f khat + f' * (k / n - khat))) := by
    unfold tech_F
    field_simp
    ring
  rw [h2]
  exact mul_nonpos_of_nonneg_of_nonpos hn.le (by linarith)

/-! ## Hicks- versus Harrod-neutral technology -/

/-- LS, p. 473 (corrected): `A F(k, n)` is Hicks-neutral, not Harrod-neutral. For the
constant-returns technology `F(k, n) = k + n` and `A = 2` there is no labour-augmenting factor
`B` with `2F(k, n) = F(k, Bn)` for all `k, n`. -/
theorem tech_hicks_not_harrod : ¬ ∃ B : ℝ, ∀ k n : ℝ, 2 * (k + n) = k + B * n := by
  rintro ⟨B, hB⟩
  have h := hB 1 0
  norm_num at h

/-- LS, p. 473: Hicks-neutral shocks leave the marginal rate of technical substitution
`F_k / F_n` unchanged. -/
theorem tech_hicks_mrts (A Fk Fn : ℝ) (hA : A ≠ 0) : (A * Fk) / (A * Fn) = Fk / Fn := by
  rw [mul_div_mul_left _ _ hA]

/-- LS, p. 473: for Cobb–Douglas technology the Hicks-neutral shock `A` is also labour
augmenting: `A k^α n^{1−α} = k^α (A^{1/(1−α)} n)^{1−α}`. -/
theorem tech_cobb_douglas_harrod {A α k n : ℝ} (hA : 0 < A) (hα : α < 1) (hn : 0 ≤ n) :
    A * (k ^ α * n ^ (1 - α)) = k ^ α * (A ^ (1 / (1 - α)) * n) ^ (1 - α) := by
  have h1 : (1 - α) ≠ 0 := by linarith
  rw [Real.mul_rpow (Real.rpow_nonneg hA.le _) hn, ← Real.rpow_mul hA.le,
    one_div_mul_cancel h1, Real.rpow_one]
  ring

end LS.RecursiveEquilibriumII
