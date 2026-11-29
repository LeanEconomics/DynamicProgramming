import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import LSCompleteMarkets.Equivalence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The planner and the Arrow–Debreu equilibrium on the event tree

Ljungqvist and Sargent (LS), §12.2–§12.4.4, pp. 472–479.

Histories follow `LS.CompleteMarkets` (Chapter 8): a history `sᵗ = [s₀, …, s_t]` with `s₀` given
is the list `[s_t, …, s₁]` of later events, newest first; the root `s⁰` is `[]`, the date of a
node is its length, and the successors of `h` are `s :: h`. Capital `k_{t+1}(sᵗ)` chosen at
node `h` is `K h`; the capital in use at node `h` is `kin k₀ K h` (`k₀` at the root and the
parent's choice elsewhere), which records that capital is chosen one period ahead.

* The planner's first-order conditions (12.3.1) as stationarity of the Lagrangian with respect
  to `c_t(sᵗ)`, `n_t(sᵗ)` and `k_{t+1}(sᵗ)` (`eq_12_3_1a`, `eq_12_3_1b`, `eq_12_3_1c`).
* The Arrow–Debreu conditions: household (12.4.3), type I firm (12.4.9), type II firm (12.4.13)
  (the latter from the linear-profit lemma, `eq_12_4_13a`, `eq_12_4_13b`).
* (12.4.14) and the matching of Arrow–Debreu and planner conditions (`eq_12_4_14a`,
  `eq_12_4_14b`, `ad_implies_planner`), and conversely the prices read off a planner allocation
  satisfy every Arrow–Debreu condition (`ad_of_planner`), with the normalisations `η = 1` and
  `q₀⁰ = 1` (`ad_normalise`).

The book's argument is by first-order conditions, and so is ours: the conditions here are the
ones the text derives and matches.
-/

namespace LS.RecursiveEquilibriumII

/-- LS, §12.2, pp. 472–473: the primitives of the stochastic growth model on the event tree:
discount factor `β`, depreciation `δ`, history probabilities `π_t(sᵗ)`, technology `A_t(sᵗ)`,
marginal utilities `u_c(c, ℓ)`, `u_ℓ(c, ℓ)`, and production `F(k, n)` with partial derivatives
`F_k`, `F_n`. -/
structure TreeEconomy (S : Type*) where
  /-- The discount factor. -/
  β : ℝ
  /-- The depreciation rate. -/
  δ : ℝ
  /-- The probability `π_t(sᵗ)` of a history. -/
  pr : List S → ℝ
  /-- The technology level `A_t(sᵗ)`. -/
  A : List S → ℝ
  /-- Marginal utility of consumption `u_c(c, ℓ)`. -/
  uc : ℝ → ℝ → ℝ
  /-- Marginal utility of leisure `u_ℓ(c, ℓ)`. -/
  ul : ℝ → ℝ → ℝ
  /-- The production function `F(k, n)`. -/
  F : ℝ → ℝ → ℝ
  /-- Its partial derivative `F_k(k, n)`. -/
  Fk : ℝ → ℝ → ℝ
  /-- Its partial derivative `F_n(k, n)`. -/
  Fn : ℝ → ℝ → ℝ

variable {S : Type*}

/-- LS, (12.2.3), p. 473: the capital in use at node `h`: the initial stock `k₀` at the root and
the parent's choice `k_t(s^{t−1})` elsewhere. -/
def kin (k0 : ℝ) (K : List S → ℝ) : List S → ℝ
  | [] => k0
  | _ :: h => K h

@[simp] theorem kin_nil (k0 : ℝ) (K : List S → ℝ) : kin k0 K [] = k0 := rfl

@[simp] theorem kin_cons (k0 : ℝ) (K : List S → ℝ) (s : S) (h : List S) :
    kin k0 K (s :: h) = K h := rfl

namespace TreeEconomy

variable (E : TreeEconomy S)

/-- LS, (12.3.1): `u_c` along an allocation, `u_c(c_t(sᵗ), 1 − n_t(sᵗ))`. -/
def Uc (c n : List S → ℝ) (h : List S) : ℝ := E.uc (c h) (1 - n h)

/-- LS, (12.3.1): `u_ℓ` along an allocation. -/
def Ul (c n : List S → ℝ) (h : List S) : ℝ := E.ul (c h) (1 - n h)

/-- LS, (12.2.3), p. 473: the resource constraint with investment eliminated,
`c_t + k_{t+1} = A_t F(k_t, n_t) + (1 − δ) k_t`, at every node. -/
def Feasible (k0 : ℝ) (c n K : List S → ℝ) : Prop :=
  ∀ h, c h + K h = E.A h * E.F (kin k0 K h) (n h) + (1 - E.δ) * kin k0 K h

/-- LS, (12.3.1b), p. 474: `u_ℓ = u_c A_t F_n` at every node. -/
def PlannerLabour (k0 : ℝ) (c n K : List S → ℝ) : Prop :=
  ∀ h, E.Ul c n h = E.Uc c n h * E.A h * E.Fn (kin k0 K h) (n h)

/-- LS, (12.3.1c), p. 474: `u_c(sᵗ) π_t(sᵗ) = β Σ_{s_{t+1}} u_c(s^{t+1}) π_{t+1}(s^{t+1})
[A_{t+1} F_k(s^{t+1}) + 1 − δ]` at every node. -/
def PlannerEuler [Fintype S] (c n K : List S → ℝ) : Prop :=
  ∀ h, E.Uc c n h * E.pr h = E.β * ∑ s, E.Uc c n (s :: h) * E.pr (s :: h) *
    (E.A (s :: h) * E.Fk (K h) (n (s :: h)) + (1 - E.δ))

/-- LS, (12.3.1), p. 474: the planner's first-order conditions (12.3.1b, c); (12.3.1a)
identifies the multiplier `μ_t(sᵗ)` with `u_c`. -/
def PlannerFOC [Fintype S] (k0 : ℝ) (c n K : List S → ℝ) : Prop :=
  E.PlannerLabour k0 c n K ∧ E.PlannerEuler c n K

/-- LS, (12.4.3), (12.4.9), (12.4.13), pp. 475–478: the Arrow–Debreu equilibrium conditions for
prices `q⁰, w⁰, r⁰, p_{k0}` and the household's multiplier `η`. -/
def ADConditions [Fintype S] (k0 : ℝ) (c n K q w r : List S → ℝ) (pk0 η : ℝ) : Prop :=
  (∀ h, E.β ^ h.length * E.Uc c n h * E.pr h = η * q h) ∧
  (∀ h, E.β ^ h.length * E.Ul c n h * E.pr h = η * w h) ∧
  (∀ h, q h * E.A h * E.Fk (kin k0 K h) (n h) = r h) ∧
  (∀ h, q h * E.A h * E.Fn (kin k0 K h) (n h) = w h) ∧
  pk0 = r [] + q [] * (1 - E.δ) ∧
  (∀ h, q h = ∑ s, (r (s :: h) + q (s :: h) * (1 - E.δ)))

/-! ## The planner's Lagrangian (12.3.1) -/

/-- LS, (12.3.1a), p. 474: the derivative of the node-`sᵗ` term of the Lagrangian with respect
to `c_t(sᵗ)` is `βᵗπ_t(u_c − μ_t)`, which vanishes iff `u_c = μ_t`. -/
theorem eq_12_3_1a {u : ℝ → ℝ → ℝ} {β p μ c ℓ uc Y : ℝ} (t : ℕ) (hβ : β ≠ 0) (hp : p ≠ 0)
    (hu : HasDerivAt (fun x => u x ℓ) uc c) :
    HasDerivAt (fun x => β ^ t * p * (u x ℓ + μ * (Y - x))) (β ^ t * p * (uc - μ)) c ∧
      (β ^ t * p * (uc - μ) = 0 ↔ uc = μ) := by
  constructor
  · have h := (hu.add ((hasDerivAt_id c).const_sub Y |>.const_mul μ)).const_mul (β ^ t * p)
    exact h.congr_deriv (by ring)
  · have hne : β ^ t * p ≠ 0 := mul_ne_zero (pow_ne_zero _ hβ) hp
    rw [mul_eq_zero, sub_eq_zero]
    simp [hne]

/-- LS, (12.3.1b), p. 474: the derivative of the node-`sᵗ` term of the Lagrangian with respect
to `n_t(sᵗ)` is `βᵗπ_t(−u_ℓ + μ_t A_t F_n)`; it vanishes iff `u_ℓ = μ_t A_t F_n`, which with
(12.3.1a) is `u_ℓ = u_c A_t F_n`. -/
theorem eq_12_3_1b {u : ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ} {β p μ c n k A ul Fn R : ℝ} (t : ℕ)
    (hβ : β ≠ 0) (hp : p ≠ 0) (hu : HasDerivAt (fun ℓ => u c ℓ) ul (1 - n))
    (hF : HasDerivAt (fun y => F k y) Fn n) :
    HasDerivAt (fun y => β ^ t * p * (u c (1 - y) + μ * (A * F k y + R)))
        (β ^ t * p * (-ul + μ * A * Fn)) n ∧
      (β ^ t * p * (-ul + μ * A * Fn) = 0 ↔ ul = μ * A * Fn) := by
  constructor
  · have h1 : HasDerivAt (fun y => u c (1 - y)) (ul * (-1)) n :=
      hu.comp n ((hasDerivAt_id n).const_sub 1)
    have h := (h1.add (((hF.const_mul A).add_const R).const_mul μ)).const_mul (β ^ t * p)
    exact h.congr_deriv (by ring)
  · have hne : β ^ t * p ≠ 0 := mul_ne_zero (pow_ne_zero _ hβ) hp
    rw [mul_eq_zero]
    constructor
    · rintro (h | h)
      · exact absurd h hne
      · linarith
    · intro h
      right
      linarith

/-- LS, (12.3.1c), p. 474: `k_{t+1}(sᵗ)` enters the node-`sᵗ` constraint with coefficient
`−μ_t` and each successor's constraint through `A_{t+1}F(k, n_{t+1}) + (1 − δ)k`. The
derivative of the Lagrangian terms containing it is
`−βᵗπ_tμ_t + Σ βᵗ⁺¹π_{t+1}μ_{t+1}[A_{t+1}F_k + 1 − δ]`; it vanishes iff
`μ_tπ_t = β Σ μ_{t+1}π_{t+1}[A_{t+1}F_k + 1 − δ]`, which with `μ = u_c` is (12.3.1c). -/
theorem eq_12_3_1c [Fintype S] {F : ℝ → ℝ → ℝ} {β δ p μ K : ℝ} (t : ℕ) (hβ : β ≠ 0)
    (p' μ' A' n' Fk' R' : S → ℝ) (hF : ∀ s, HasDerivAt (fun x => F x (n' s)) (Fk' s) K) :
    HasDerivAt (fun x => β ^ t * p * (-(μ * x)) +
        ∑ s, β ^ (t + 1) * p' s * (μ' s * (A' s * F x (n' s) + (1 - δ) * x + R' s)))
        (-(β ^ t * p * μ) +
          ∑ s, β ^ (t + 1) * p' s * (μ' s * (A' s * Fk' s + (1 - δ)))) K ∧
      (-(β ^ t * p * μ) + ∑ s, β ^ (t + 1) * p' s * (μ' s * (A' s * Fk' s + (1 - δ))) = 0 ↔
        μ * p = β * ∑ s, μ' s * p' s * (A' s * Fk' s + (1 - δ))) := by
  constructor
  · have h0 : HasDerivAt (fun x => β ^ t * p * (-(μ * x))) (β ^ t * p * (-(μ * 1))) K :=
      ((hasDerivAt_id K).const_mul μ).neg.const_mul _
    have hs : ∀ s ∈ (Finset.univ : Finset S), HasDerivAt
        (fun x => β ^ (t + 1) * p' s * (μ' s * (A' s * F x (n' s) + (1 - δ) * x + R' s)))
        (β ^ (t + 1) * p' s * (μ' s * (A' s * Fk' s + (1 - δ) * 1))) K := by
      intro s _
      exact (((((hF s).const_mul (A' s)).add ((hasDerivAt_id K).const_mul (1 - δ))).add_const
        (R' s)).const_mul (μ' s)).const_mul _
    have h := h0.add (HasDerivAt.fun_sum hs)
    exact h.congr_deriv (by simp only [mul_one]; ring)
  · have hb : β ^ t ≠ 0 := pow_ne_zero _ hβ
    have hsum : ∑ s, β ^ (t + 1) * p' s * (μ' s * (A' s * Fk' s + (1 - δ))) =
        β ^ t * (β * ∑ s, μ' s * p' s * (A' s * Fk' s + (1 - δ))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [hsum]
    constructor
    · intro h
      have h' : β ^ t * (β * ∑ s, μ' s * p' s * (A' s * Fk' s + (1 - δ)) - μ * p) = 0 := by
        linarith
      rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' hb
      · linarith
    · intro h
      rw [← h]
      ring

/-! ## The household (12.4.3) -/

/-- LS, (12.4.3), p. 475: the derivatives of the household's Lagrangian term at `sᵗ`,
`βᵗu(c, 1 − n)π_t − η q_t⁰c + η w_t⁰n`, with respect to `c_t(sᵗ)` and `n_t(sᵗ)` are
`βᵗu_cπ_t − ηq_t⁰` and `−βᵗu_ℓπ_t + ηw_t⁰`; their vanishing is (12.4.3a, b). -/
theorem eq_12_4_3 {u : ℝ → ℝ → ℝ} {β p η q w c n uc ul : ℝ} (t : ℕ)
    (huc : HasDerivAt (fun x => u x (1 - n)) uc c)
    (hul : HasDerivAt (fun ℓ => u c ℓ) ul (1 - n)) :
    HasDerivAt (fun x => β ^ t * u x (1 - n) * p - η * q * x + η * w * n)
        (β ^ t * uc * p - η * q) c ∧
      HasDerivAt (fun y => β ^ t * u c (1 - y) * p - η * q * c + η * w * y)
        (-(β ^ t * ul * p) + η * w) n := by
  constructor
  · have h := (((huc.const_mul (β ^ t)).mul_const p).sub
      ((hasDerivAt_id c).const_mul (η * q))).add_const (η * w * n)
    exact h.congr_deriv (by ring)
  · have h1 : HasDerivAt (fun y => u c (1 - y)) (ul * (-1)) n :=
      hul.comp n ((hasDerivAt_id n).const_sub 1)
    have h := (((h1.const_mul (β ^ t)).mul_const p).sub_const (η * q * c)).add
      ((hasDerivAt_id n).const_mul (η * w))
    exact h.congr_deriv (by ring)

/-! ## The type II firm (12.4.12)–(12.4.13) -/

/-- LS, (12.4.13a), p. 478: if the type II firm's optimal purchase `k₀^{II}` of initial capital
is positive and finite, the coefficient `−p_{k0} + r₀⁰ + q₀⁰(1 − δ)` in (12.4.12) vanishes. -/
theorem eq_12_4_13a {pk0 r0 q0 δ : ℝ}
    (hopt : ∃ x > 0, ∀ y ≥ 0, (-pk0 + r0 + q0 * (1 - δ)) * y ≤ (-pk0 + r0 + q0 * (1 - δ)) * x) :
    pk0 = r0 + q0 * (1 - δ) := by
  have := tech_linear_profit_iff.mp hopt
  linarith

/-- LS, (12.4.13b), p. 478: if the type II firm's optimal `k_{t+1}^{II}(sᵗ)` is positive and
finite, its coefficient in (12.4.12) vanishes:
`q_t⁰(sᵗ) = Σ_{s_{t+1}} [r_{t+1}⁰(s^{t+1}) + q_{t+1}⁰(s^{t+1})(1 − δ)]`. -/
theorem eq_12_4_13b [Fintype S] {q r : List S → ℝ} {δ : ℝ} (h : List S)
    (hopt : ∃ x > 0, ∀ y ≥ 0,
      (-q h + ∑ s, (r (s :: h) + q (s :: h) * (1 - δ))) * y ≤
        (-q h + ∑ s, (r (s :: h) + q (s :: h) * (1 - δ))) * x) :
    q h = ∑ s, (r (s :: h) + q (s :: h) * (1 - δ)) := by
  have := tech_linear_profit_iff.mp hopt
  linarith

/-! ## Equilibrium prices and quantities (§12.4.4) -/

/-- LS, (12.4.14a), p. 478: `βᵗ u_ℓ π_t = η q_t⁰ A_t F_n`. -/
theorem eq_12_4_14a [Fintype S] {k0 : ℝ} {c n K q w r : List S → ℝ} {pk0 η : ℝ}
    (hAD : E.ADConditions k0 c n K q w r pk0 η) (h : List S) :
    E.β ^ h.length * E.Ul c n h * E.pr h = η * (q h * E.A h * E.Fn (kin k0 K h) (n h)) := by
  rw [hAD.2.1 h, hAD.2.2.2.1 h]

/-- LS, (12.4.14b), p. 479: `βᵗ u_c π_t = η Σ q_{t+1}⁰ [A_{t+1} F_k + 1 − δ]`. -/
theorem eq_12_4_14b [Fintype S] {k0 : ℝ} {c n K q w r : List S → ℝ} {pk0 η : ℝ}
    (hAD : E.ADConditions k0 c n K q w r pk0 η) (h : List S) :
    E.β ^ h.length * E.Uc c n h * E.pr h =
      η * ∑ s, q (s :: h) * (E.A (s :: h) * E.Fk (K h) (n (s :: h)) + (1 - E.δ)) := by
  rw [hAD.1 h, hAD.2.2.2.2.2 h]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hAD.2.2.1 (s :: h)]
  simp only [kin_cons]
  ring

/-- LS, §12.4.4, p. 479: the allocation of an Arrow–Debreu equilibrium satisfies the planner's
first-order conditions (12.3.1b, c), when `β, η ≠ 0` and every history has positive
probability. -/
theorem ad_implies_planner [Fintype S] {k0 : ℝ} {c n K q w r : List S → ℝ} {pk0 η : ℝ}
    (hβ : E.β ≠ 0) (hη : η ≠ 0) (hpr : ∀ h, E.pr h ≠ 0)
    (hAD : E.ADConditions k0 c n K q w r pk0 η) : E.PlannerFOC k0 c n K := by
  have hq : ∀ h, q h = E.β ^ h.length * E.Uc c n h * E.pr h / η := fun h => by
    rw [hAD.1 h]
    field_simp
  constructor
  · intro h
    have h1 := eq_12_4_14a E hAD h
    rw [hq h] at h1
    have hne : E.β ^ h.length * E.pr h ≠ 0 := mul_ne_zero (pow_ne_zero _ hβ) (hpr h)
    apply mul_left_cancel₀ hne
    calc E.β ^ h.length * E.pr h * E.Ul c n h = E.β ^ h.length * E.Ul c n h * E.pr h := by ring
      _ = _ := h1
      _ = _ := by field_simp
  · intro h
    have h1 := eq_12_4_14b E hAD h
    have hne : E.β ^ h.length ≠ 0 := pow_ne_zero _ hβ
    apply mul_left_cancel₀ hne
    calc E.β ^ h.length * (E.Uc c n h * E.pr h) = E.β ^ h.length * E.Uc c n h * E.pr h := by
          ring
      _ = _ := h1
      _ = η * ∑ s, E.β ^ (h.length + 1) * E.Uc c n (s :: h) * E.pr (s :: h) / η *
            (E.A (s :: h) * E.Fk (K h) (n (s :: h)) + (1 - E.δ)) := by
          congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hq (s :: h)]
          rfl
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          field_simp
          ring

/-- LS, §12.4.4, p. 479: conversely, prices read off a planner allocation satisfying (12.3.1)
— `q_t⁰ = βᵗu_cπ_t/η` from (12.4.3a), `w_t⁰ = βᵗu_ℓπ_t/η` from (12.4.3b), `r_t⁰ = q_t⁰A_tF_k`
from (12.4.9a), `p_{k0} = r₀⁰ + q₀⁰(1 − δ)` from (12.4.13a) — satisfy every Arrow–Debreu
condition. -/
theorem ad_of_planner [Fintype S] {k0 η : ℝ} {c n K : List S → ℝ} (hη : η ≠ 0)
    (hP : E.PlannerFOC k0 c n K) :
    let q := fun h : List S => E.β ^ h.length * E.Uc c n h * E.pr h / η
    let w := fun h : List S => E.β ^ h.length * E.Ul c n h * E.pr h / η
    let r := fun h : List S => q h * E.A h * E.Fk (kin k0 K h) (n h)
    E.ADConditions k0 c n K q w r (r [] + q [] * (1 - E.δ)) η := by
  intro q w r
  refine ⟨fun h => ?_, fun h => ?_, fun h => rfl, fun h => ?_, rfl, fun h => ?_⟩
  · simp only [q]
    field_simp
  · simp only [w]
    field_simp
  · simp only [q, w]
    rw [hP.1 h]
    field_simp
  · simp only [r, q, kin_cons, List.length_cons]
    have he := hP.2 h
    calc E.β ^ h.length * E.Uc c n h * E.pr h / η
        = E.β ^ h.length * (E.Uc c n h * E.pr h) / η := by ring
      _ = E.β ^ h.length * (E.β * ∑ s, E.Uc c n (s :: h) * E.pr (s :: h) *
            (E.A (s :: h) * E.Fk (K h) (n (s :: h)) + (1 - E.δ))) / η := by rw [he]
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [pow_succ]
          field_simp

/-- LS, p. 479: the normalisation `η = u_c(s⁰)` sets `q₀⁰(s⁰) = 1` when `π₀(s⁰) = 1`. -/
theorem ad_normalise {c n : List S → ℝ} (hpr : E.pr [] = 1) (hU : E.Uc c n [] ≠ 0) :
    E.β ^ ([] : List S).length * E.Uc c n [] * E.pr [] / E.Uc c n [] = 1 := by
  rw [hpr]
  simp only [List.length_nil, pow_zero, one_mul, mul_one]
  exact div_self hU

end TreeEconomy

end LS.RecursiveEquilibriumII

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Implied wealth dynamics and the type II firm's objective

Ljungqvist and Sargent (LS), §12.4.3, pp. 477–478, and §12.4.5, pp. 480–481.

Sums over the dates `τ ≥ t` and the histories `sτ | sᵗ` are taken date by date:
`wealth_depthSum G h j = Σ_{|l| = j} G(l ++ h)` is the sum over the date-`t + j` successors of
the node `h`, and the book's `Σ_{τ=t}^∞ Σ_{sτ|sᵗ}` is the series over `j` of these finite sums.
The date-sum recursion is Chapter 8's `LS.CompleteMarkets.ls_dates_succ`.

* (12.4.12): the type II firm's objective (12.4.10), truncated at a horizon, equals the
  rearranged form `k₀(−p_{k0} + r₀⁰ + q₀⁰(1 − δ)) + Σ k_{t+1}{…}` minus the value of the capital
  left at the horizon (`eq_12_4_12`); under (12.4.13) the type II firm earns zero profit
  (`wealth_typeII_zero_profit`).
* (12.4.15): the prices re-normalised to time-`t`, history-`sᵗ` goods (`eq_12_4_15a`).
* (12.4.16): the household's wealth `Υ_t(sᵗ) = [r_t^t(sᵗ) + 1 − δ] k_t(s^{t−1})`
  (`eq_12_4_16`), and at the root the household's budget (12.4.2) holds with equality,
  `Σ q⁰c − Σ w⁰n = p_{k0}k₀` (`wealth_budget_root`).

Departure: the fifth equality of (12.4.16) drops the value of the capital stock carried beyond
the horizon. That needs a transversality condition the book leaves implicit:
`Σ_{sᵀ | sᵗ} q_T⁰(sᵀ) k_{T+1}(sᵀ) → 0` as `T → ∞`. We state it explicitly, prove the identity
for the ordered series (and for the unconditional sum `ls_tail` of Chapter 8 when the terms are
summable, `wealth_eq_tail`), and prove that the hypotheses hold in a concrete economy
(`wealth_instance`).
-/

namespace LS.RecursiveEquilibriumII

open Filter Topology

variable {S : Type*} [Fintype S]

/-- The sum of `G` over the date-`t + j` successors `l ++ h` of a node `h` of date `t`. -/
noncomputable def wealth_depthSum (G : List S → ℝ) (h : List S) (j : ℕ) : ℝ :=
  ∑ f : Fin j → S, G (List.ofFn f ++ h)

theorem wealth_depthSum_zero (G : List S → ℝ) (h : List S) : wealth_depthSum G h 0 = G h := by
  simp [wealth_depthSum]

/-- The date sums split by the newest event (Chapter 8's `ls_dates_succ`). -/
theorem wealth_depthSum_succ (G : List S → ℝ) (h : List S) (j : ℕ) :
    wealth_depthSum G h (j + 1) = wealth_depthSum (fun g => ∑ s, G (s :: g)) h j := by
  unfold wealth_depthSum
  exact LS.CompleteMarkets.ls_dates_succ (fun g => G (g ++ h)) j

theorem wealth_depthSum_sub (G H : List S → ℝ) (h : List S) (j : ℕ) :
    wealth_depthSum (fun g => G g - H g) h j = wealth_depthSum G h j - wealth_depthSum H h j := by
  unfold wealth_depthSum
  rw [Finset.sum_sub_distrib]

theorem wealth_depthSum_congr {G H : List S → ℝ} (hGH : ∀ g, G g = H g) (h : List S) (j : ℕ) :
    wealth_depthSum G h j = wealth_depthSum H h j := by
  unfold wealth_depthSum
  simp only [hGH]

theorem wealth_depthSum_div (G : List S → ℝ) (h : List S) (j : ℕ) (a : ℝ) :
    wealth_depthSum (fun g => G g / a) h j = wealth_depthSum G h j / a := by
  unfold wealth_depthSum
  rw [Finset.sum_div]

/-- Telescoping over the subtree: if each node's term is `v(g) − Σ_s v(s, g)`, the sum of the
terms over the first `N` dates is `v(h)` minus the date-`N` sum of `v`. -/
theorem wealth_telescope {term v : List S → ℝ} (hterm : ∀ g, term g = v g - ∑ s, v (s :: g))
    (h : List S) (N : ℕ) :
    ∑ j ∈ Finset.range N, wealth_depthSum term h j = v h - wealth_depthSum v h N := by
  induction N with
  | zero => simp [wealth_depthSum_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, wealth_depthSum_succ, wealth_depthSum_congr hterm,
      wealth_depthSum_sub]
    ring

/-- The telescoped series converges to `v(h)` when the date-`N` sums of `v` vanish. -/
theorem wealth_telescope_tendsto {term v : List S → ℝ}
    (hterm : ∀ g, term g = v g - ∑ s, v (s :: g)) (h : List S)
    (htail : Tendsto (fun N => wealth_depthSum v h N) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, wealth_depthSum term h j) atTop (𝓝 (v h)) := by
  simp only [wealth_telescope hterm h]
  simpa using htail.const_sub (v h)

namespace TreeEconomy

variable (E : TreeEconomy S)

/-! ## The type II firm (12.4.10)–(12.4.12) -/

/-- LS, (12.4.12), p. 478: substituting `x_t = k_{t+1} − (1 − δ)k_t` into the type II firm's
objective (12.4.10) and summing over the first `N + 1` dates gives
`k_t[r_t⁰ + q_t⁰(1 − δ)] + Σ_{dates < N} k_{τ+1}{−q_τ⁰ + Σ_{s'}[r_{τ+1}⁰ + q_{τ+1}⁰(1 − δ)]}`
minus the value `Σ q_N⁰ k_{N+1}` of the capital left at the horizon (the purchase `−p_{k0}k₀`
is added at the root). -/
theorem eq_12_4_12 (k0 : ℝ) (K q r : List S → ℝ) (h : List S) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), wealth_depthSum (fun g => r g * kin k0 K g -
        q g * (K g - (1 - E.δ) * kin k0 K g)) h j =
      (r h + q h * (1 - E.δ)) * kin k0 K h +
      ∑ j ∈ Finset.range N, wealth_depthSum (fun g => K g *
        (-q g + ∑ s, (r (s :: g) + q (s :: g) * (1 - E.δ)))) h j -
      wealth_depthSum (fun g => q g * K g) h N := by
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, wealth_depthSum_zero,
      Finset.range_zero, Finset.sum_empty, add_zero]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h1 : wealth_depthSum (fun g => r g * kin k0 K g - q g * (K g - (1 - E.δ) *
        kin k0 K g)) h (N + 1) = wealth_depthSum (fun g => (r g + q g * (1 - E.δ)) *
        kin k0 K g) h (N + 1) - wealth_depthSum (fun g => q g * K g) h (N + 1) := by
      rw [← wealth_depthSum_sub]
      exact wealth_depthSum_congr (fun g => by ring) h _
    have h2 : wealth_depthSum (fun g => (r g + q g * (1 - E.δ)) * kin k0 K g) h (N + 1) =
        wealth_depthSum (fun g => K g * ∑ s, (r (s :: g) + q (s :: g) * (1 - E.δ))) h N := by
      rw [wealth_depthSum_succ]
      refine wealth_depthSum_congr (fun g => ?_) h N
      simp only [kin_cons]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    have h3 : wealth_depthSum (fun g => K g * (-q g + ∑ s, (r (s :: g) + q (s :: g) *
        (1 - E.δ)))) h N = wealth_depthSum (fun g => K g * ∑ s, (r (s :: g) + q (s :: g) *
        (1 - E.δ))) h N - wealth_depthSum (fun g => q g * K g) h N := by
      rw [← wealth_depthSum_sub]
      exact wealth_depthSum_congr (fun g => by ring) h _
    rw [h1, h2, h3]
    ring

/-- LS, §12.4.3–§12.4.4, p. 478: under the no-arbitrage conditions (12.4.13) and the
transversality condition, the type II firm's objective (12.4.10) is zero: the series of its
date-by-date net revenues converges to `p_{k0}k₀`, the price it paid for `k₀`. -/
theorem wealth_typeII_zero_profit {k0 pk0 : ℝ} {K q r : List S → ℝ}
    (h13a : pk0 = r [] + q [] * (1 - E.δ))
    (h13b : ∀ g, q g = ∑ s, (r (s :: g) + q (s :: g) * (1 - E.δ)))
    (htvc : Tendsto (fun N => wealth_depthSum (fun g => q g * K g) [] N) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, wealth_depthSum (fun g => r g * kin k0 K g -
        q g * (K g - (1 - E.δ) * kin k0 K g)) [] j) atTop (𝓝 (pk0 * k0)) := by
  have hterm : ∀ g, r g * kin k0 K g - q g * (K g - (1 - E.δ) * kin k0 K g) =
      (r g + q g * (1 - E.δ)) * kin k0 K g -
        ∑ s, (r (s :: g) + q (s :: g) * (1 - E.δ)) * kin k0 K (s :: g) := by
    intro g
    simp only [kin_cons]
    rw [← Finset.sum_mul, ← h13b g]
    ring
  have htail : Tendsto (fun N => wealth_depthSum
      (fun g => (r g + q g * (1 - E.δ)) * kin k0 K g) [] N) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine htvc.congr' (Eventually.of_forall fun N => ?_)
    change _ = wealth_depthSum _ _ (N + 1)
    rw [wealth_depthSum_succ]
    refine wealth_depthSum_congr (fun g => ?_) [] N
    simp only [kin_cons]
    rw [← Finset.sum_mul, ← h13b g]
  have hT := wealth_telescope_tendsto hterm [] htail
  simpa [h13a] using hT

/-! ## Re-normalised prices (12.4.15) and wealth (12.4.16) -/

/-- LS, (12.4.15a), p. 480: the price of history-`sτ` goods in units of history-`sᵗ` goods,
`q_τ^t = q_τ⁰/q_t⁰ = β^{τ−t} [u_c(sτ)/u_c(sᵗ)] π_τ(sτ|sᵗ)` with
`π_τ(sτ|sᵗ) = π_τ(sτ)/π_t(sᵗ)`, from (12.4.3a). -/
theorem eq_12_4_15a {k0 pk0 η : ℝ} {c n K q w r : List S → ℝ}
    (hAD : E.ADConditions k0 c n K q w r pk0 η) (hη : η ≠ 0) (hβ : E.β ≠ 0)
    (hU : ∀ g, E.Uc c n g ≠ 0) (hpr : ∀ g, E.pr g ≠ 0) (l h : List S) :
    q (l ++ h) / q h =
      E.β ^ l.length * (E.Uc c n (l ++ h) / E.Uc c n h) * (E.pr (l ++ h) / E.pr h) := by
  have hq : ∀ g, q g = E.β ^ g.length * E.Uc c n g * E.pr g / η := fun g => by
    rw [hAD.1 g]
    field_simp
  rw [hq, hq, List.length_append, pow_add]
  have := hU h
  have := hpr h
  have : E.β ^ h.length ≠ 0 := pow_ne_zero _ hβ
  field_simp

/-- LS, (12.4.16), p. 480: the household's wealth at `sᵗ`, the value of its net claims
`Σ_{τ ≥ t} Σ_{sτ|sᵗ} [q_τ^t c_τ − w_τ^t n_τ]` in time-`t`, history-`sᵗ` goods, as the ordered
series over dates. -/
noncomputable def wealth (c n q w : List S → ℝ) (h : List S) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, wealth_depthSum (fun g => q g / q h * c g - w g / q h * n g) h j

/-- LS, (12.4.16), pp. 480–481: in an Arrow–Debreu equilibrium with a constant-returns
technology (Euler's theorem along the allocation), feasibility, the factor prices (12.4.9) and
the no-arbitrage condition (12.4.13b), and under the transversality condition
`Σ_{sᵀ|sᵗ} q_T⁰ k_{T+1} → 0`, the household's wealth converges to
`Υ_t(sᵗ) = [r_t^t(sᵗ) + 1 − δ] k_t(s^{t−1})`. -/
theorem eq_12_4_16 {k0 : ℝ} {c n K q w r : List S → ℝ} (hfeas : E.Feasible k0 c n K)
    (heuler : ∀ g, E.F (kin k0 K g) (n g) =
      E.Fk (kin k0 K g) (n g) * kin k0 K g + E.Fn (kin k0 K g) (n g) * n g)
    (h9a : ∀ g, q g * E.A g * E.Fk (kin k0 K g) (n g) = r g)
    (h9b : ∀ g, q g * E.A g * E.Fn (kin k0 K g) (n g) = w g)
    (h13b : ∀ g, q g = ∑ s, (r (s :: g) + q (s :: g) * (1 - E.δ))) (h : List S)
    (hq : q h ≠ 0)
    (htvc : Tendsto (fun N => wealth_depthSum (fun g => q g * K g) h N) atTop (𝓝 0)) :
    Tendsto (wealth c n q w h) atTop (𝓝 ((r h / q h + (1 - E.δ)) * kin k0 K h)) := by
  set v : List S → ℝ := fun g => (r g + q g * (1 - E.δ)) * kin k0 K g with hv
  have hterm : ∀ g, q g * c g - w g * n g = v g - ∑ s, v (s :: g) := by
    intro g
    have hc : c g = E.A g * E.F (kin k0 K g) (n g) + (1 - E.δ) * kin k0 K g - K g := by
      linarith [hfeas g]
    have hs : ∑ s, v (s :: g) = q g * K g := by
      simp only [hv, kin_cons]
      rw [← Finset.sum_mul, ← h13b g]
    rw [hs, hc, heuler g]
    simp only [hv]
    linear_combination (kin k0 K g) * h9a g + n g * h9b g
  have htail : Tendsto (fun N => wealth_depthSum v h N) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine htvc.congr' (Eventually.of_forall fun N => ?_)
    change _ = wealth_depthSum _ _ (N + 1)
    rw [wealth_depthSum_succ]
    refine wealth_depthSum_congr (fun g => ?_) h N
    simp only [hv, kin_cons]
    rw [← Finset.sum_mul, ← h13b g]
  have h1 := (wealth_telescope_tendsto hterm h htail).div_const (q h)
  have h2 : (r h / q h + (1 - E.δ)) * kin k0 K h = v h / q h := by
    simp only [hv]
    field_simp
  rw [h2]
  refine h1.congr' (Eventually.of_forall fun N => ?_)
  simp only [wealth, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← wealth_depthSum_div]
  exact wealth_depthSum_congr (fun g => by field_simp) h j

/-- LS, (12.4.2) and §12.4.5: at the root, with `q₀⁰ = 1`, the household's net purchases
`Σ_t Σ_{sᵗ} [q_t⁰c_t − w_t⁰n_t]` converge to `p_{k0}k₀`: the budget constraint holds with
equality. -/
theorem wealth_budget_root {k0 pk0 : ℝ} {c n K q w r : List S → ℝ}
    (hfeas : E.Feasible k0 c n K)
    (heuler : ∀ g, E.F (kin k0 K g) (n g) =
      E.Fk (kin k0 K g) (n g) * kin k0 K g + E.Fn (kin k0 K g) (n g) * n g)
    (h9a : ∀ g, q g * E.A g * E.Fk (kin k0 K g) (n g) = r g)
    (h9b : ∀ g, q g * E.A g * E.Fn (kin k0 K g) (n g) = w g)
    (h13a : pk0 = r [] + q [] * (1 - E.δ))
    (h13b : ∀ g, q g = ∑ s, (r (s :: g) + q (s :: g) * (1 - E.δ))) (hq0 : q [] = 1)
    (htvc : Tendsto (fun N => wealth_depthSum (fun g => q g * K g) [] N) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ j ∈ Finset.range N,
      wealth_depthSum (fun g => q g * c g - w g * n g) [] j) atTop (𝓝 (pk0 * k0)) := by
  have h := E.eq_12_4_16 hfeas heuler h9a h9b h13b [] (by rw [hq0]; exact one_ne_zero) htvc
  rw [hq0, div_one, kin_nil] at h
  have hpk : pk0 * k0 = (r [] + (1 - E.δ)) * k0 := by rw [h13a, hq0, one_mul]
  rw [hpk]
  refine h.congr' (Eventually.of_forall fun N => ?_)
  simp only [wealth, hq0, div_one]

/-- LS, (12.4.16) and §8.2: when the net claims are summable over the tree, the ordered series
of (12.4.16) and Chapter 8's subtree sum `ls_tail` agree, so
`Σ_{sτ|sᵗ}[q_τ⁰c_τ − w_τ⁰n_τ] = q_t⁰[r_t^t + 1 − δ]k_t`. -/
theorem wealth_eq_tail {k0 : ℝ} {c n K q w r : List S → ℝ} (hfeas : E.Feasible k0 c n K)
    (heuler : ∀ g, E.F (kin k0 K g) (n g) =
      E.Fk (kin k0 K g) (n g) * kin k0 K g + E.Fn (kin k0 K g) (n g) * n g)
    (h9a : ∀ g, q g * E.A g * E.Fk (kin k0 K g) (n g) = r g)
    (h9b : ∀ g, q g * E.A g * E.Fn (kin k0 K g) (n g) = w g)
    (h13b : ∀ g, q g = ∑ s, (r (s :: g) + q (s :: g) * (1 - E.δ))) (h : List S)
    (hq : q h ≠ 0)
    (htvc : Tendsto (fun N => wealth_depthSum (fun g => q g * K g) h N) atTop (𝓝 0))
    (hsum : Summable fun g => q g * c g - w g * n g) :
    LS.CompleteMarkets.ls_tail (fun g => q g * c g - w g * n g) h =
      q h * ((r h / q h + (1 - E.δ)) * kin k0 K h) := by
  have hT := E.eq_12_4_16 hfeas heuler h9a h9b h13b h hq htvc
  have h1 := LS.CompleteMarkets.ls_summable_tail hsum h
  have hs : Summable fun x : (Σ j, Fin j → S) =>
      (fun l => q (l ++ h) * c (l ++ h) - w (l ++ h) * n (l ++ h))
        ((List.equivSigmaTuple (α := S)).symm x) :=
    h1.comp_injective (List.equivSigmaTuple (α := S)).symm.injective
  have hsd : Summable fun j => wealth_depthSum (fun g => q g * c g - w g * n g) h j := by
    refine hs.sigma.congr fun j => ?_
    rw [tsum_fintype]
    rfl
  have hlim := hsd.hasSum.tendsto_sum_nat
  rw [LS.CompleteMarkets.ls_tail_dates hsum h]
  have hT' := hT.const_mul (q h)
  have heq : ∀ N, q h * wealth c n q w h N =
      ∑ j ∈ Finset.range N, wealth_depthSum (fun g => q g * c g - w g * n g) h j := by
    intro N
    simp only [wealth, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : wealth_depthSum (fun g => q g / q h * c g - w g / q h * n g) h j =
        wealth_depthSum (fun g => q g * c g - w g * n g) h j / q h := by
      rw [← wealth_depthSum_div]
      exact wealth_depthSum_congr (fun g => by field_simp) h j
    rw [this, mul_div_cancel₀ _ hq]
  simp only [heq] at hT'
  exact tendsto_nhds_unique hlim hT'

end TreeEconomy

/-! ## A concrete economy satisfying the hypotheses of (12.4.16) -/

/-- A deterministic economy (`S = Unit`) with linear technology `F(k, n) = a k + b n`, `A ≡ 1`,
constant capital `k₀`, labour `1`, consumption `(a − δ)k₀ + b`. -/
def wealth_linearEconomy (β δ a b : ℝ) : TreeEconomy Unit where
  β := β
  δ := δ
  pr := fun _ => 1
  A := fun _ => 1
  uc := fun _ _ => 1
  ul := fun _ _ => 1
  F := fun k n => a * k + b * n
  Fk := fun _ _ => a
  Fn := fun _ _ => b

/-- The hypotheses of (12.4.16) hold in the linear economy with prices
`q_t⁰ = ρᵗ`, `ρ = 1/(a + 1 − δ)`, `r_t⁰ = aρᵗ`, `w_t⁰ = bρᵗ` when `a > δ` and `a + 1 − δ > 0`
(so `0 < ρ < 1` and the transversality condition holds), and the wealth at every node is
`(a + 1 − δ)k₀`. -/
theorem wealth_instance (β δ a b k0 : ℝ) (had : δ < a) (hpos : 0 < a + 1 - δ) (h : List Unit) :
    let ρ := 1 / (a + 1 - δ)
    let q : List Unit → ℝ := fun g => ρ ^ g.length
    Tendsto (TreeEconomy.wealth (fun _ => (a - δ) * k0 + b) (fun _ => 1) q
        (fun g => b * q g) h) atTop (𝓝 ((a + 1 - δ) * k0)) := by
  intro ρ q
  let E := wealth_linearEconomy β δ a b
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by
    simp only [ρ]
    rw [div_lt_one hpos]
    linarith
  have hfeas : E.Feasible k0 (fun _ => (a - δ) * k0 + b) (fun _ => 1) (fun _ => k0) := by
    intro g
    cases g <;> simp [E, wealth_linearEconomy] <;> ring
  have h13b : ∀ g : List Unit, q g = ∑ s : Unit, (a * q (s :: g) + q (s :: g) * (1 - E.δ)) := by
    intro g
    simp only [q, Finset.univ_unique, Finset.sum_singleton, List.length_cons, pow_succ, E,
      wealth_linearEconomy, ρ]
    field_simp
    ring
  have htvc : Tendsto (fun N => wealth_depthSum (fun g => q g * k0) h N) atTop (𝓝 0) := by
    have hd : ∀ N, wealth_depthSum (fun g => q g * k0) h N = ρ ^ h.length * k0 * ρ ^ N := by
      intro N
      simp only [wealth_depthSum, Finset.univ_unique, Finset.sum_singleton, q,
        List.length_append, List.length_ofFn, pow_add]
      ring
    simp only [hd]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul (ρ ^ h.length * k0)
  have hq : q h ≠ 0 := pow_ne_zero _ hρ0.ne'
  have hT := E.eq_12_4_16 (r := fun g => a * q g) (w := fun g => b * q g) hfeas
    (fun g => by simp [E, wealth_linearEconomy])
    (fun g => by simp [E, wealth_linearEconomy]; ring)
    (fun g => by simp [E, wealth_linearEconomy]; ring) h13b h hq htvc
  have hval : (a * q h / q h + (1 - E.δ)) * kin k0 (fun _ => k0) h = (a + 1 - δ) * k0 := by
    have hk : kin k0 (fun _ => k0) h = k0 := by cases h <;> rfl
    rw [mul_div_cancel_right₀ _ hq, hk]
    simp only [E, wealth_linearEconomy]
    ring
  rw [hval] at hT
  exact hT

end LS.RecursiveEquilibriumII

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Sequential trading in Arrow securities

Ljungqvist and Sargent (LS), §12.5, pp. 481–486.

A sequential price system is an Arrow-security pricing kernel `Q̃_t(s_{t+1}|sᵗ)` (`Qt h s`), a
wage `w̃_t(sᵗ)` and a rental rate `r̃_t(sᵗ)`.

* The household's first-order conditions (12.5.2) with slack debt limits (`ν = 0`) give
  (12.5.3) (`eq_12_5_3a`, `eq_12_5_3b`).
* The type I firm's zero-profit conditions (12.5.6) are (12.4.9) with `q = 1` (`eq_12_4_9`);
  the type II firm's problem (12.5.7) has a positive finite solution iff (12.5.8) holds
  (`eq_12_5_8`), and it then finances itself exactly by its state-contingent debt (§12.5.5,
  `seq_typeII_financing`).
* The price guesses (12.5.9) built from the Arrow–Debreu prices satisfy (12.5.3), (12.5.6) and
  (12.5.8) (`eq_12_5_9_household`, `eq_12_5_9_firmI`, `eq_12_5_9_firmII`).
* The portfolio `ã_{t+1}(s_{t+1}) = [r̃_{t+1} + 1 − δ]k_{t+1}(sᵗ)`, which is `Υ_{t+1}` of
  (12.4.16), together with the Arrow–Debreu allocation satisfies every budget constraint (12.5.1)
  with equality (`eq_12_5_1`, `seq_portfolio_eq_wealth`), starting from
  `ã₀ = [r₀⁰ + 1 − δ]k₀ = p_{k0}k₀` (`seq_initial_wealth`), and the zero debt limit is slack
  (`seq_debt_limit_slack`).

This is the equivalence of §12.5.4 that the book "leaves to the reader", at the level of the
first-order conditions and budget constraints, which is the level at which §12.4 is argued.
-/

namespace LS.RecursiveEquilibriumII

open Filter Topology

variable {S : Type*} [Fintype S]

namespace TreeEconomy

variable (E : TreeEconomy S)

omit [Fintype S] in
/-- LS, (12.5.3a), p. 483: with (12.5.2a) `η_t = βᵗu_cπ_t` and (12.5.2b)
`−βᵗu_ℓπ_t + η_t w̃_t = 0`, the wage is `w̃_t = u_ℓ/u_c`. -/
theorem eq_12_5_3a {c n : List S → ℝ} {η wt : List S → ℝ} (h : List S) (hβ : E.β ≠ 0)
    (hU : E.Uc c n h ≠ 0) (hpr : E.pr h ≠ 0)
    (h2a : E.β ^ h.length * E.Uc c n h * E.pr h - η h = 0)
    (h2b : -(E.β ^ h.length * E.Ul c n h * E.pr h) + η h * wt h = 0) :
    wt h = E.Ul c n h / E.Uc c n h := by
  have hη : η h = E.β ^ h.length * E.Uc c n h * E.pr h := by linarith
  rw [hη] at h2b
  have hb : E.β ^ h.length ≠ 0 := pow_ne_zero _ hβ
  rw [eq_div_iff hU]
  have h3 : E.β ^ h.length * E.pr h * (wt h * E.Uc c n h - E.Ul c n h) = 0 := by
    linear_combination h2b
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 (mul_ne_zero hb hpr)
  · linarith

omit [Fintype S] in
/-- LS, (12.5.3b), p. 483: with (12.5.2a) and (12.5.2c) at `ν = 0`,
`−η_t Q̃_t(s'|sᵗ) + η_{t+1}(s', sᵗ) = 0`, the Arrow price is
`Q̃_t(s'|sᵗ) = β [u_c(s^{t+1})/u_c(sᵗ)] π_t(s^{t+1}|sᵗ)`. -/
theorem eq_12_5_3b {c n : List S → ℝ} {η : List S → ℝ} {Qt : List S → S → ℝ} (h : List S)
    (s : S) (hβ : E.β ≠ 0) (hU : E.Uc c n h ≠ 0) (hpr : E.pr h ≠ 0)
    (h2a : ∀ g, E.β ^ g.length * E.Uc c n g * E.pr g - η g = 0)
    (h2c : -(η h * Qt h s) + 0 + η (s :: h) = 0) :
    Qt h s = E.β * (E.Uc c n (s :: h) / E.Uc c n h) * (E.pr (s :: h) / E.pr h) := by
  have hη : ∀ g, η g = E.β ^ g.length * E.Uc c n g * E.pr g := fun g => by linarith [h2a g]
  rw [hη, hη, List.length_cons, pow_succ] at h2c
  have hb : E.β ^ h.length ≠ 0 := pow_ne_zero _ hβ
  have hne : E.β ^ h.length * E.Uc c n h * E.pr h ≠ 0 := mul_ne_zero (mul_ne_zero hb hU) hpr
  have key : Qt h s * (E.β ^ h.length * E.Uc c n h * E.pr h) =
      E.β ^ h.length * (E.β * E.Uc c n (s :: h) * E.pr (s :: h)) := by
    linear_combination (-1 : ℝ) * h2c
  have hr : E.β * (E.Uc c n (s :: h) / E.Uc c n h) * (E.pr (s :: h) / E.pr h) =
      E.β ^ h.length * (E.β * E.Uc c n (s :: h) * E.pr (s :: h)) /
        (E.β ^ h.length * E.Uc c n h * E.pr h) := by
    field_simp
  rw [hr, eq_div_iff hne]
  exact key

/-- LS, (12.5.7)–(12.5.8), p. 484: the type II firm's profit
`k̃^{II}_{t+1}{−1 + Σ Q̃_t(s'|sᵗ)[r̃_{t+1}(s') + 1 − δ]}` has a positive finite optimum iff the
zero-profit condition (12.5.8) holds. -/
theorem eq_12_5_8 {Qt : List S → S → ℝ} {rt : List S → ℝ} (h : List S) :
    (∃ x > 0, ∀ y ≥ 0, (-1 + ∑ s, Qt h s * (rt (s :: h) + (1 - E.δ))) * y ≤
        (-1 + ∑ s, Qt h s * (rt (s :: h) + (1 - E.δ))) * x) ↔
      1 = ∑ s, Qt h s * (rt (s :: h) + (1 - E.δ)) := by
  rw [tech_linear_profit_iff]
  constructor <;> intro h <;> linarith

/-- LS, §12.5.5, p. 485: a type II firm that buys `k̃^{II}_{t+1}` and issues claims paying
`[r̃_{t+1}(s') + 1 − δ]k̃^{II}_{t+1}` in each state `s'` raises exactly `k̃^{II}_{t+1}`
by (12.5.8): it breaks even. -/
theorem seq_typeII_financing {Qt : List S → S → ℝ} {rt : List S → ℝ} (h : List S) (k : ℝ)
    (h8 : 1 = ∑ s, Qt h s * (rt (s :: h) + (1 - E.δ))) :
    ∑ s, Qt h s * ((rt (s :: h) + (1 - E.δ)) * k) = k := by
  calc ∑ s, Qt h s * ((rt (s :: h) + (1 - E.δ)) * k)
      = (∑ s, Qt h s * (rt (s :: h) + (1 - E.δ))) * k := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = k := by rw [← h8, one_mul]

/-- LS, (12.5.1), p. 482, and §12.5.4–§12.5.5: with the zero-profit conditions (12.5.6) and
(12.5.8), feasibility and Euler's theorem, the portfolio `ã_t = [r̃_t + 1 − δ]k_t` satisfies
every budget constraint with equality:
`c̃_t + Σ_{s'} ã_{t+1}(s') Q̃_t(s'|sᵗ) = w̃_t ñ_t + ã_t`. -/
theorem eq_12_5_1 {k0 : ℝ} {c n K : List S → ℝ} {Qt : List S → S → ℝ} {wt rt : List S → ℝ}
    (hfeas : E.Feasible k0 c n K)
    (heuler : ∀ g, E.F (kin k0 K g) (n g) =
      E.Fk (kin k0 K g) (n g) * kin k0 K g + E.Fn (kin k0 K g) (n g) * n g)
    (h6a : ∀ g, rt g = E.A g * E.Fk (kin k0 K g) (n g))
    (h6b : ∀ g, wt g = E.A g * E.Fn (kin k0 K g) (n g))
    (h8 : ∀ g, 1 = ∑ s, Qt g s * (rt (s :: g) + (1 - E.δ))) (h : List S) :
    c h + ∑ s, (rt (s :: h) + (1 - E.δ)) * kin k0 K (s :: h) * Qt h s =
      wt h * n h + (rt h + (1 - E.δ)) * kin k0 K h := by
  have hfin := E.seq_typeII_financing h (K h) (h8 h)
  have hs : ∑ s, (rt (s :: h) + (1 - E.δ)) * kin k0 K (s :: h) * Qt h s = K h := by
    rw [← hfin]
    exact Finset.sum_congr rfl fun s _ => by simp only [kin_cons]; ring
  rw [hs, h6a h, h6b h]
  have := hfeas h
  rw [heuler h] at this
  linarith

/-- LS, (12.5.9a–c), p. 485: the sequential prices guessed from Arrow–Debreu prices,
`Q̃_t(s'|sᵗ) = q_{t+1}^t(s^{t+1}) = q_{t+1}⁰/q_t⁰`. -/
noncomputable def seqQ (q : List S → ℝ) (h : List S) (s : S) : ℝ := q (s :: h) / q h

/-- LS, (12.5.9b, c), p. 485: `w̃_t = w_t^t = w_t⁰/q_t⁰` and `r̃_t = r_t^t = r_t⁰/q_t⁰`. -/
noncomputable def seqPrice (q p : List S → ℝ) (h : List S) : ℝ := p h / q h

/-- LS, (12.5.9), p. 485: the guessed prices satisfy the household's conditions (12.5.3a, b) at
the Arrow–Debreu allocation. -/
theorem eq_12_5_9_household {k0 pk0 η : ℝ} {c n K q w r : List S → ℝ}
    (hAD : E.ADConditions k0 c n K q w r pk0 η) (hη : η ≠ 0) (hβ : E.β ≠ 0)
    (hU : ∀ g, E.Uc c n g ≠ 0) (hpr : ∀ g, E.pr g ≠ 0) (h : List S) (s : S) :
    seqPrice q w h = E.Ul c n h / E.Uc c n h ∧
      seqQ q h s = E.β * (E.Uc c n (s :: h) / E.Uc c n h) * (E.pr (s :: h) / E.pr h) := by
  constructor
  · have h1 := hAD.1 h
    have h2 := hAD.2.1 h
    have hb : E.β ^ h.length ≠ 0 := pow_ne_zero _ hβ
    have hq : q h ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1
      exact mul_ne_zero (mul_ne_zero hb (hU h)) (hpr h) h1
    unfold seqPrice
    rw [div_eq_div_iff hq (hU h)]
    apply mul_left_cancel₀ hη
    linear_combination (-E.Uc c n h) * h2 + E.Ul c n h * h1
  · have h1 := E.eq_12_4_15a hAD hη hβ hU hpr [s] h
    simpa [seqQ, pow_one] using h1

/-- LS, (12.5.9) and (12.5.6), pp. 483–485: the guessed factor prices are the marginal products,
`r̃_t = A_tF_k`, `w̃_t = A_tF_n`. -/
theorem eq_12_5_9_firmI {k0 pk0 η : ℝ} {c n K q w r : List S → ℝ}
    (hAD : E.ADConditions k0 c n K q w r pk0 η) (h : List S) (hq : q h ≠ 0) :
    seqPrice q r h = E.A h * E.Fk (kin k0 K h) (n h) ∧
      seqPrice q w h = E.A h * E.Fn (kin k0 K h) (n h) := by
  unfold seqPrice
  rw [← hAD.2.2.1 h, ← hAD.2.2.2.1 h]
  constructor <;> field_simp

/-- LS, (12.5.9) and (12.5.8), pp. 484–485: the guessed prices satisfy the type II firm's
zero-profit condition `1 = Σ Q̃_t(s'|sᵗ)[r̃_{t+1}(s') + 1 − δ]`, by (12.4.13b). -/
theorem eq_12_5_9_firmII {k0 pk0 η : ℝ} {c n K q w r : List S → ℝ}
    (hAD : E.ADConditions k0 c n K q w r pk0 η) (hq : ∀ g, q g ≠ 0) (h : List S) :
    1 = ∑ s, seqQ q h s * (seqPrice q r (s :: h) + (1 - E.δ)) := by
  have h13 := hAD.2.2.2.2.2 h
  unfold seqQ seqPrice
  have : ∑ s, q (s :: h) / q h * (r (s :: h) / q (s :: h) + (1 - E.δ)) =
      (∑ s, (r (s :: h) + q (s :: h) * (1 - E.δ))) / q h := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := hq (s :: h)
    field_simp
  rw [this, ← h13, div_self (hq h)]

/-- LS, §12.5.4, p. 485: the initial wealth required in the sequential economy is
`ã₀ = [r₀⁰ + 1 − δ]k₀ = p_{k0}k₀` (with `q₀⁰ = 1`). -/
theorem seq_initial_wealth {k0 pk0 η : ℝ} {c n K q w r : List S → ℝ}
    (hAD : E.ADConditions k0 c n K q w r pk0 η) (hq0 : q [] = 1) :
    (seqPrice q r [] + (1 - E.δ)) * kin k0 K [] = pk0 * k0 := by
  rw [hAD.2.2.2.2.1, hq0]
  simp [seqPrice, hq0]

/-- LS, §12.5.4–§12.5.5, pp. 485–486: the household's portfolio
`ã_{t+1}(s^{t+1}) = [r̃_{t+1} + 1 − δ]k_{t+1}(sᵗ)` is the wealth `Υ_{t+1}(s^{t+1})` of (12.4.16):
under the hypotheses of (12.4.16) the series defining `Υ` converges to it. -/
theorem seq_portfolio_eq_wealth {k0 : ℝ} {c n K q w r : List S → ℝ}
    (hfeas : E.Feasible k0 c n K)
    (heuler : ∀ g, E.F (kin k0 K g) (n g) =
      E.Fk (kin k0 K g) (n g) * kin k0 K g + E.Fn (kin k0 K g) (n g) * n g)
    (h9a : ∀ g, q g * E.A g * E.Fk (kin k0 K g) (n g) = r g)
    (h9b : ∀ g, q g * E.A g * E.Fn (kin k0 K g) (n g) = w g)
    (h13b : ∀ g, q g = ∑ s, (r (s :: g) + q (s :: g) * (1 - E.δ))) (h : List S)
    (hq : q h ≠ 0)
    (htvc : Tendsto (fun N => wealth_depthSum (fun g => q g * K g) h N) atTop (𝓝 0)) :
    Tendsto (wealth c n q w h) atTop (𝓝 ((seqPrice q r h + (1 - E.δ)) * kin k0 K h)) :=
  E.eq_12_4_16 hfeas heuler h9a h9b h13b h hq htvc

omit [Fintype S] in
/-- LS, p. 486: the zero debt limit does not bind: the portfolio is strictly positive when the
gross return `r̃ + 1 − δ` and the capital stock are positive. -/
theorem seq_debt_limit_slack {rt K : ℝ} (hr : 0 < rt + (1 - E.δ)) (hK : 0 < K) :
    0 < (rt + (1 - E.δ)) * K :=
  mul_pos hr hK

end TreeEconomy

end LS.RecursiveEquilibriumII

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Recursive competitive equilibrium with Arrow securities

Ljungqvist and Sargent (LS), §12.6–§12.9, pp. 486–496.

The exogenous event `s` follows a Markov chain on a finite set `S` with transition
probabilities `P s s'`, and technology is `A_t = s_t A_{t−1}` where the event `s` acts through
its value `sv s` (`rec_techLevel`, `eq_12_6_A`). The aggregate state is `X = [K, A, s]`, an
element of `ℝ × ℝ × S` (`X.1 = K`, `X.2.1 = A` last period's technology, `X.2.2 = s`); from `X`
and a choice `K'` the next state is `X' = [K', As, s']` (`RecEconomy.next`), so the induced
transition `Π(X'|X)` charges the states `next X K' s'` with probabilities `P s s'` and sums over
`X'` are sums over `s'`.

* The planner (§12.7): feasibility (12.7.2), the first-order conditions (12.7.5) derived from
  the first-order conditions of (12.7.1) and the envelope condition of footnote 4
  (`eq_12_7_5a`, `eq_12_7_5b`), and the envelope condition itself by the Benveniste–Scheinkman
  argument (`footnote_12_4`).
* Firms (§12.8.4–§12.8.5): zero profits (12.8.9) are (12.4.9) with `q = 1`; (12.8.11) from the
  linear-profit lemma (`eq_12_8_11`).
* The definition of a recursive competitive equilibrium with Arrow securities (p. 495,
  `RecEconomy.IsRCE`), the market-clearing law of motion (12.9.1)–(12.9.5) (`eq_12_9_3`), and
  the verification of §12.9.2: the planner's policy and the prices read off it, with the
  household's rules (12.9.7), form a recursive competitive equilibrium (`theorem_12_9_2`).

Corrections (all in `docs/corrections.md`):
* item b of the definition and (12.9.6a, b) omit the current event `s`: the type I firm's
  zero-profit conditions (12.8.9) are `r = AsF_k`, `w = AsF_n` (`rce_printed_12_9_6ab_false`);
* (12.9.6c) carries a spurious factor `[A′s′F_K(X′) + 1 − δ]`: the Arrow price is
  `Q(X′|X) = βΠ(X′|X)U_c(X′)/U_c(X)`, as (12.8.6b) and (12.5.3b) require; with the printed
  factor (12.8.11) fails (`rce_printed_12_9_6c_false`).

Departure: item a (the household's Bellman equation (12.8.2)) is checked, as §12.9.2 says,
through the household's first-order conditions (12.8.6) and its budget constraint (12.8.3) at
the equilibrium wealth `a = [r(X) + 1 − δ]K` of (12.9.1b); the definition is stated on a set
`D` of states (e.g. `K, A > 0`) where the first-order conditions are meaningful.
-/

namespace LS.RecursiveEquilibriumII

variable {S : Type*}

/-- LS, §12.6.1, p. 487: the technology level `A_t(sᵗ) = s_t A_{t−1}(s^{t−1})` along a history
(newest event first, `s₀` given), starting from `A₀ = s₀A₋₁`. -/
noncomputable def rec_techLevel (sv : S → ℝ) (Aneg1 : ℝ) (s0 : S) : List S → ℝ
  | [] => sv s0 * Aneg1
  | s :: h => sv s * rec_techLevel sv Aneg1 s0 h

/-- LS, §12.6.1, p. 487: `A_t(sᵗ) = s₀s₁⋯s_t A₋₁`. -/
theorem eq_12_6_A (sv : S → ℝ) (Aneg1 : ℝ) (s0 : S) (h : List S) :
    rec_techLevel sv Aneg1 s0 h = (h.map sv).prod * sv s0 * Aneg1 := by
  induction h with
  | nil => simp [rec_techLevel]
  | cons s h ih =>
    simp only [rec_techLevel, ih, List.map_cons, List.prod_cons]
    ring

/-- LS, §12.6–§12.9, pp. 486–496: the primitives of the recursive stochastic growth model:
discount factor, depreciation, the value `sv s` of the event `s`, Markov transition
probabilities `P s s'`, marginal utilities and production with its partial derivatives. -/
structure RecEconomy (S : Type*) where
  /-- The discount factor. -/
  β : ℝ
  /-- The depreciation rate. -/
  δ : ℝ
  /-- The value of the event `s` multiplying technology, `A_t = s_t A_{t−1}`. -/
  sv : S → ℝ
  /-- Markov transition probabilities `π(s'|s)`. -/
  P : S → S → ℝ
  /-- Marginal utility of consumption `u_c(c, ℓ)`. -/
  uc : ℝ → ℝ → ℝ
  /-- Marginal utility of leisure `u_ℓ(c, ℓ)`. -/
  ul : ℝ → ℝ → ℝ
  /-- The production function `F(k, n)`. -/
  F : ℝ → ℝ → ℝ
  /-- Its partial derivative `F_k(k, n)`. -/
  Fk : ℝ → ℝ → ℝ
  /-- Its partial derivative `F_n(k, n)`. -/
  Fn : ℝ → ℝ → ℝ

namespace RecEconomy

variable (M : RecEconomy S)

/-- LS, (12.7.2b), p. 488: the next state `X' = [K', As, s']`. -/
def next (X : ℝ × ℝ × S) (K' : ℝ) (s' : S) : ℝ × ℝ × S := (K', X.2.1 * M.sv X.2.2, s')

/-- Current technology `As` at the state `X = [K, A, s]`. -/
def tfp (X : ℝ × ℝ × S) : ℝ := X.2.1 * M.sv X.2.2

/-- LS, (12.7.4a), p. 488: `U_c(X) = u_c(Ω^C(X), 1 − Ω^N(X))`. -/
def PUc (OC ON : ℝ × ℝ × S → ℝ) (X : ℝ × ℝ × S) : ℝ := M.uc (OC X) (1 - ON X)

/-- LS, (12.7.4b), p. 488: `U_ℓ(X) = u_ℓ(Ω^C(X), 1 − Ω^N(X))`. -/
def PUl (OC ON : ℝ × ℝ × S → ℝ) (X : ℝ × ℝ × S) : ℝ := M.ul (OC X) (1 - ON X)

/-- LS, (12.7.2a), (12.7.5a), (12.7.5b), pp. 488–489: the planner's policies
`Ω^C, Ω^N, Ω^K` satisfy feasibility with equality and the first-order conditions at every
state of `D`. -/
def PlannerRec [Fintype S] (D : Set (ℝ × ℝ × S)) (OC ON OK : ℝ × ℝ × S → ℝ) : Prop :=
  (∀ X ∈ D, OK X + OC X = M.tfp X * M.F X.1 (ON X) + (1 - M.δ) * X.1) ∧
  (∀ X ∈ D, M.PUl OC ON X = M.PUc OC ON X * M.tfp X * M.Fn X.1 (ON X)) ∧
  (∀ X ∈ D, 1 = M.β * ∑ s', M.P X.2.2 s' *
    (M.PUc OC ON (M.next X (OK X) s') / M.PUc OC ON X) *
    (M.tfp (M.next X (OK X) s') * M.Fk (OK X) (ON (M.next X (OK X) s')) + (1 - M.δ)))

/-! ## The planner (§12.7) -/

/-- LS, (12.7.5a), p. 489: the first-order conditions of (12.7.1) for `C` and `N`,
`u_c = λ` and `u_ℓ = λAsF_n` (with `λ` the multiplier on (12.7.2a)), give
`U_ℓ(X) = U_c(X)AsF_n(X)`. -/
theorem eq_12_7_5a {uc ul lam As Fn : ℝ} (hC : uc = lam) (hN : ul = lam * As * Fn) :
    ul = uc * As * Fn := by
  rw [hN, hC]

/-- LS, (12.7.5b) and footnote 4, p. 489: the first-order condition of (12.7.1) for `K'`,
`U_c(X) = β Σ π(s'|s) v_K(X')`, and the envelope condition
`v_K(X') = U_c(X')[A's'F_k(X') + 1 − δ]` give
`1 = β Σ Π(X'|X) [U_c(X')/U_c(X)] [A's'F_K(X') + 1 − δ]`. -/
theorem eq_12_7_5b [Fintype S] {β δ Uc : ℝ} {P vK Uc' R' : S → ℝ} (hU : Uc ≠ 0)
    (hK : Uc = β * ∑ s', P s' * vK s') (henv : ∀ s', vK s' = Uc' s' * (R' s' + (1 - δ))) :
    1 = β * ∑ s', P s' * (Uc' s' / Uc) * (R' s' + (1 - δ)) := by
  have h : β * ∑ s', P s' * (Uc' s' / Uc) * (R' s' + (1 - δ)) =
      (β * ∑ s', P s' * vK s') / Uc := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [henv s]
    field_simp
  rw [h, ← hK, div_self hU]

/-- LS, footnote 4, p. 489 (the envelope condition, by the Benveniste–Scheinkman argument):
let `v` be the value function and `W(K̃) = u(ÃsF(K̃, N) + (1 − δ)K̃ − K', 1 − N) + β(…)` the value
of keeping the optimal `N, K'` at the state `K̃` while consumption absorbs the change. If
`W ≤ v` near `K`, `W(K) = v(K)` and both are differentiable, then
`v_K(K, A, s) = U_c(X)[AsF_k(X) + 1 − δ]`. -/
theorem footnote_12_4 {u : ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {K N K' As δ cont uc Fk dv : ℝ}
    (hu : HasDerivAt (fun x => u x (1 - N)) uc (As * F K N + (1 - δ) * K - K'))
    (hF : HasDerivAt (fun x => F x N) Fk K) (hv : HasDerivAt v dv K)
    (hle : ∀ᶠ x in nhds K, u (As * F x N + (1 - δ) * x - K') (1 - N) + cont ≤ v x)
    (heq : u (As * F K N + (1 - δ) * K - K') (1 - N) + cont = v K) :
    dv = uc * (As * Fk + (1 - δ)) := by
  have hc : HasDerivAt (fun x => As * F x N + (1 - δ) * x - K') (As * Fk + (1 - δ) * 1) K :=
    ((hF.const_mul As).add ((hasDerivAt_id K).const_mul (1 - δ))).sub_const K'
  have hW : HasDerivAt (fun x => u (As * F x N + (1 - δ) * x - K') (1 - N) + cont)
      (uc * (As * Fk + (1 - δ) * 1)) K := by
    have h := hu.comp K hc
    exact h.add_const cont
  have hmin : IsLocalMin (fun x => v x - (u (As * F x N + (1 - δ) * x - K') (1 - N) + cont)) K := by
    filter_upwards [hle] with x hx
    simp only [heq, sub_self]
    linarith
  have h0 := hmin.hasDerivAt_eq_zero (hv.sub hW)
  rw [mul_one] at h0
  linarith

/-! ## Firms (§12.8.4–§12.8.5) -/

/-- LS, (12.8.10)–(12.8.11), p. 492: the type II firm's problem
`max_{k'} k'{−1 + Σ Q(X'|X)[r(X') + 1 − δ]}` has a positive finite solution iff
`1 = Σ Q(X'|X)[r(X') + 1 − δ]`. -/
theorem eq_12_8_11 [Fintype S] {δ : ℝ} {Q r' : S → ℝ} :
    (∃ x > 0, ∀ y ≥ 0, (-1 + ∑ s', Q s' * (r' s' + (1 - δ))) * y ≤
        (-1 + ∑ s', Q s' * (r' s' + (1 - δ))) * x) ↔
      1 = ∑ s', Q s' * (r' s' + (1 - δ)) := by
  rw [tech_linear_profit_iff]
  constructor <;> intro h <;> linarith

/-! ## Recursive competitive equilibrium (§12.9) -/

/-- LS, (12.9.1b), p. 493: the equilibrium wealth `a = [r(X) + 1 − δ]K` at the state `X`. -/
def abar (r : ℝ × ℝ × S → ℝ) (X : ℝ × ℝ × S) : ℝ := (r X + (1 - M.δ)) * X.1

/-- LS, Definition, p. 495 (corrected in item b): a recursive competitive equilibrium with
Arrow securities on a set of states `D`: prices `r, w, Q`, a perceived law of motion `G` (with
`π̂ = π`, item e, built in), and household rules `σ^c, σ^n, σ^a` such that at every `X ∈ D`,
at the equilibrium wealth `a = [r(X) + 1 − δ]K`,
(a) the household's first-order conditions (12.8.6a, b), its budget (12.8.3) with equality, and
asset-market clearing (12.9.1a) hold;
(b) `r(X) = AsF_k(K, σ^n)`, `w(X) = AsF_n(K, σ^n)`;
(c) (12.8.11) holds;
(d) `G` satisfies (12.9.5). -/
def IsRCE [Fintype S] (D : Set (ℝ × ℝ × S)) (r w : ℝ × ℝ × S → ℝ) (Q : ℝ × ℝ × S → S → ℝ)
    (G : ℝ × ℝ × S → ℝ) (σc σn : ℝ → ℝ × ℝ × S → ℝ) (σa : ℝ → ℝ × ℝ × S → S → ℝ) : Prop :=
  ∀ X ∈ D,
    M.ul (σc (M.abar r X) X) (1 - σn (M.abar r X) X) =
      M.uc (σc (M.abar r X) X) (1 - σn (M.abar r X) X) * w X ∧
    (∀ s', Q X s' = M.β * (M.uc (σc (σa (M.abar r X) X s') (M.next X (G X) s'))
        (1 - σn (σa (M.abar r X) X s') (M.next X (G X) s')) /
          M.uc (σc (M.abar r X) X) (1 - σn (M.abar r X) X)) * M.P X.2.2 s') ∧
    σc (M.abar r X) X + ∑ s', Q X s' * σa (M.abar r X) X s' =
      w X * σn (M.abar r X) X + M.abar r X ∧
    (∀ s', σa (M.abar r X) X s' = M.abar r (M.next X (G X) s')) ∧
    r X = M.tfp X * M.Fk X.1 (σn (M.abar r X) X) ∧
    w X = M.tfp X * M.Fn X.1 (σn (M.abar r X) X) ∧
    1 = ∑ s', Q X s' * (r (M.next X (G X) s') + (1 - M.δ)) ∧
    G X = M.tfp X * M.F X.1 (σn (M.abar r X) X) + (1 - M.δ) * X.1 - σc (M.abar r X) X

/-- LS, (12.9.2)–(12.9.4), pp. 493–494: market clearing. If the household's budget holds with
equality at `a = [r(X) + 1 − δ]K` with the portfolio `a(X') = [r(X') + 1 − δ]K'` (12.9.1), the
type II firm breaks even (12.8.11) and factors are paid their marginal products (12.8.9), then
by Euler's theorem the law of motion is `K' = AsF(K, σ^n) + (1 − δ)K − σ^c`. -/
theorem eq_12_9_3 [Fintype S] {r w : ℝ × ℝ × S → ℝ} {Q : ℝ × ℝ × S → S → ℝ} {X : ℝ × ℝ × S}
    {K' c n : ℝ} (hbud : c + ∑ s', Q X s' * ((r (M.next X K' s') + (1 - M.δ)) * K') =
      w X * n + M.abar r X)
    (hc : 1 = ∑ s', Q X s' * (r (M.next X K' s') + (1 - M.δ)))
    (hr : r X = M.tfp X * M.Fk X.1 n) (hw : w X = M.tfp X * M.Fn X.1 n)
    (heuler : M.F X.1 n = M.Fk X.1 n * X.1 + M.Fn X.1 n * n) :
    K' = M.tfp X * M.F X.1 n + (1 - M.δ) * X.1 - c := by
  have h1 : ∑ s', Q X s' * ((r (M.next X K' s') + (1 - M.δ)) * K') = K' := by
    calc ∑ s', Q X s' * ((r (M.next X K' s') + (1 - M.δ)) * K')
        = (∑ s', Q X s' * (r (M.next X K' s') + (1 - M.δ))) * K' := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = K' := by rw [← hc, one_mul]
  rw [h1] at hbud
  rw [heuler]
  simp only [abar, hr, hw] at hbud
  linarith

/-- LS, (12.9.6)–(12.9.7) and §12.9.2, pp. 495–496 (with (12.9.6) corrected): the theorem the
text leaves as an exercise. If the planner's policies satisfy (12.7.2a) and (12.7.5) on a set
`D` of states and the technology satisfies Euler's theorem on `D`, then `G = Ω^K`, the prices
`r(X) = AsF_k(X)`, `w(X) = AsF_n(X)`,
`Q(X'|X) = βπ(s'|s)U_c(X')/U_c(X)`, the household rules `σ^c = Ω^C`, `σ^n = Ω^N` (12.9.7) and
the portfolio `σ^a(a, X; X') = [r(X') + 1 − δ]Ω^K(X)` form a recursive competitive
equilibrium. -/
theorem theorem_12_9_2 [Fintype S] {D : Set (ℝ × ℝ × S)} {OC ON OK : ℝ × ℝ × S → ℝ}
    (hP : M.PlannerRec D OC ON OK)
    (heuler : ∀ X ∈ D, M.F X.1 (ON X) = M.Fk X.1 (ON X) * X.1 + M.Fn X.1 (ON X) * ON X) :
    let r : ℝ × ℝ × S → ℝ := fun X => M.tfp X * M.Fk X.1 (ON X)
    let w : ℝ × ℝ × S → ℝ := fun X => M.tfp X * M.Fn X.1 (ON X)
    let Q : ℝ × ℝ × S → S → ℝ := fun X s' =>
      M.β * (M.PUc OC ON (M.next X (OK X) s') / M.PUc OC ON X) * M.P X.2.2 s'
    M.IsRCE D r w Q OK (fun _ X => OC X) (fun _ X => ON X)
      (fun _ X s' => M.abar r (M.next X (OK X) s')) := by
  intro r w Q X hX
  have hc : 1 = ∑ s', Q X s' * (r (M.next X (OK X) s') + (1 - M.δ)) := by
    refine (hP.2.2 X hX).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Q, r, next]
    ring
  refine ⟨?_, fun s' => rfl, ?_, fun s' => rfl, rfl, rfl, hc, ?_⟩
  · exact hP.2.1 X hX |>.trans (by simp only [PUc, w]; ring)
  · have h1 : ∑ s', Q X s' * M.abar r (M.next X (OK X) s') = OK X := by
      calc ∑ s', Q X s' * M.abar r (M.next X (OK X) s')
          = (∑ s', Q X s' * (r (M.next X (OK X) s') + (1 - M.δ))) * OK X := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ => by simp only [abar, next]; ring
        _ = OK X := by rw [← hc, one_mul]
    rw [h1]
    have hf := hP.1 X hX
    rw [heuler X hX] at hf
    simp only [abar, w, r]
    linarith
  · have hf := hP.1 X hX
    linarith

/-- LS, Definition item b and (12.9.6a, b), p. 495 (printed error): the printed prices
`r(X) = AF_k`, `w(X) = AF_n` omit the current event `s`. Whenever `s ≠ 1` and `AF_k ≠ 0`
(resp. `AF_n ≠ 0`) they violate the type I firm's zero-profit conditions (12.8.9)
`r = AsF_k`, `w = AsF_n`. -/
theorem rce_printed_12_9_6ab_false {A s Fk Fn : ℝ} (hs : s ≠ 1) :
    (A * Fk ≠ 0 → A * Fk ≠ A * s * Fk) ∧ (A * Fn ≠ 0 → A * Fn ≠ A * s * Fn) := by
  constructor
  · intro h he
    apply hs
    have : A * Fk * (s - 1) = 0 := by linear_combination -he
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 h
    · linarith
  · intro h he
    apply hs
    have : A * Fn * (s - 1) = 0 := by linear_combination -he
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 h
    · linarith

/-- LS, (12.9.6c), p. 495 (printed error): the printed Arrow price
`Q(X'|X) = βΠ(X'|X)[U_c(X')/U_c(X)][A's'F_K(X') + 1 − δ]` violates the type II firm's
zero-profit condition (12.8.11). In a deterministic steady state (one event, `Π = 1`,
`U_c(X') = U_c(X)`) with gross return `R = A's'F_K + 1 − δ` and `βR = 1` — which is
(12.7.5b) — the printed price makes `Σ Q[r' + 1 − δ] = R ≠ 1` whenever `β ≠ 1`; the corrected
price `βU_c(X')/U_c(X)` gives `1`. -/
theorem rce_printed_12_9_6c_false {β R U : ℝ} (hU : U ≠ 0) (hβ1 : β ≠ 1) (hR : β * R = 1) :
    β * 1 * (U / U) * R * R ≠ 1 ∧ β * 1 * (U / U) * R = 1 := by
  rw [div_self hU]
  constructor
  · intro h
    apply hβ1
    have hR1 : R = 1 := by linear_combination h - R * hR
    rw [hR1, mul_one] at hR
    exact hR
  · linear_combination hR

end RecEconomy

end LS.RecursiveEquilibriumII

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A closed-form recursive competitive equilibrium

Ljungqvist and Sargent (LS), §12.7–§12.9, pp. 488–496: a concrete instance of the recursive
planning problem and of the recursive competitive equilibrium with Arrow securities.

Brock and Mirman's economy with labour (the model of footnote 1, p. 472): `u(c, ℓ) = log c +
θ log ℓ`, `F(k, n) = k^α n^{1−α}`, full depreciation `δ = 1`, a finite Markov chain for `s` with
positive values `s`. The planner's policies are
`N = (1 − α)/((1 − α) + θ(1 − αβ))`, `C = (1 − αβ)AsF(K, N)`, `K' = αβAsF(K, N)`, and they
satisfy (12.7.2a) and (12.7.5) at every state with `K, A > 0` (`bm_planner`). By
`theorem_12_9_2` they, with the prices of (12.9.6), form a recursive competitive equilibrium
(`bm_isRCE`); this shows the hypotheses of the verification theorem are satisfiable. The
partial derivatives used are the true ones (`bm_Fk_deriv`, `bm_Fn_deriv`).
-/

namespace LS.RecursiveEquilibriumII

variable {S : Type*}

/-- The Brock–Mirman economy with labour: `u_c = 1/c`, `u_ℓ = θ/ℓ`, `F = k^α n^{1−α}`, `δ = 1`. -/
noncomputable def bmEconomy (β α θ : ℝ) (sv : S → ℝ) (P : S → S → ℝ) : RecEconomy S where
  β := β
  δ := 1
  sv := sv
  P := P
  uc := fun c _ => 1 / c
  ul := fun _ ℓ => θ / ℓ
  F := fun k n => k ^ α * n ^ (1 - α)
  Fk := fun k n => α * k ^ (α - 1) * n ^ (1 - α)
  Fn := fun k n => (1 - α) * k ^ α * n ^ (-α)

/-- The planner's labour supply `N = (1 − α)/((1 − α) + θ(1 − αβ))`. -/
noncomputable def bmN (β α θ : ℝ) : ℝ := (1 - α) / ((1 - α) + θ * (1 - α * β))

/-- The planner's consumption `C = (1 − αβ)AsF(K, N)`. -/
noncomputable def bmC (β α θ : ℝ) (sv : S → ℝ) (X : ℝ × ℝ × S) : ℝ :=
  (1 - α * β) * (X.2.1 * sv X.2.2) * (X.1 ^ α * bmN β α θ ^ (1 - α))

/-- The planner's capital choice `K' = αβAsF(K, N)`. -/
noncomputable def bmK (β α θ : ℝ) (sv : S → ℝ) (X : ℝ × ℝ × S) : ℝ :=
  α * β * (X.2.1 * sv X.2.2) * (X.1 ^ α * bmN β α θ ^ (1 - α))

/-- `F_k = αk^{α−1}n^{1−α}` is the partial derivative of `k^α n^{1−α}` in `k`. -/
theorem bm_Fk_deriv {α k n : ℝ} (hk : 0 < k) :
    HasDerivAt (fun x => x ^ α * n ^ (1 - α)) (α * k ^ (α - 1) * n ^ (1 - α)) k :=
  (Real.hasDerivAt_rpow_const (p := α) (Or.inl hk.ne')).mul_const _

/-- `F_n = (1 − α)k^α n^{−α}` is the partial derivative of `k^α n^{1−α}` in `n`. -/
theorem bm_Fn_deriv {α k n : ℝ} (hn : 0 < n) :
    HasDerivAt (fun y => k ^ α * y ^ (1 - α)) ((1 - α) * k ^ α * n ^ (-α)) n := by
  have h := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hn.ne')).const_mul (k ^ α)
  refine h.congr_deriv ?_
  rw [show (1 : ℝ) - α - 1 = -α by ring]
  ring

/-- `αk^{α−1}n^{1−α} = αF(k, n)/k`. -/
theorem bm_Fk_eq {α k n : ℝ} (hk : 0 < k) :
    α * k ^ (α - 1) * n ^ (1 - α) = α * (k ^ α * n ^ (1 - α)) / k := by
  rw [Real.rpow_sub_one hk.ne']
  field_simp

/-- `(1 − α)k^α n^{−α} = (1 − α)F(k, n)/n`. -/
theorem bm_Fn_eq {α k n : ℝ} (hn : 0 < n) :
    (1 - α) * k ^ α * n ^ (-α) = (1 - α) * (k ^ α * n ^ (1 - α)) / n := by
  rw [show -α = (1 - α) - 1 by ring, Real.rpow_sub_one hn.ne']
  field_simp

/-- Euler's theorem for `k^α n^{1−α}`. -/
theorem bm_euler {α k n : ℝ} (hk : 0 < k) (hn : 0 < n) :
    k ^ α * n ^ (1 - α) =
      α * k ^ (α - 1) * n ^ (1 - α) * k + (1 - α) * k ^ α * n ^ (-α) * n := by
  rw [bm_Fk_eq hk, bm_Fn_eq hn]
  field_simp
  ring

theorem bmN_pos {β α θ : ℝ} (hα1 : α < 1) (hθ : 0 < θ) (hαβ : α * β < 1) :
    0 < bmN β α θ := by
  unfold bmN
  have : 0 < 1 - α := by linarith
  have : 0 < 1 - α * β := by linarith
  positivity

/-- LS, (12.7.2a), (12.7.5a, b), pp. 488–489: the Brock–Mirman policies satisfy the planner's
feasibility and first-order conditions at every state with `K > 0`, `A > 0`, when `0 < α < 1`,
`0 < β`, `αβ < 1`, `θ > 0`, every event value is positive and `P` has unit row sums. -/
theorem bm_planner [Fintype S] {β α θ : ℝ} {sv : S → ℝ} {P : S → S → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hαβ : α * β < 1) (hθ : 0 < θ) (hsv : ∀ s, 0 < sv s)
    (hP : ∀ s, ∑ s', P s s' = 1) :
    (bmEconomy β α θ sv P).PlannerRec {X | 0 < X.1 ∧ 0 < X.2.1} (bmC β α θ sv)
      (fun _ => bmN β α θ) (bmK β α θ sv) := by
  set M := bmEconomy β α θ sv P with hM
  have hN := bmN_pos hα1 hθ hαβ
  have h1αβ : 0 < 1 - α * β := by linarith
  have hY : ∀ X : ℝ × ℝ × S, 0 < X.1 → 0 < X.2.1 →
      0 < X.2.1 * sv X.2.2 * (X.1 ^ α * bmN β α θ ^ (1 - α)) := fun X hK hA => by
    have := hsv X.2.2
    have := Real.rpow_pos_of_pos hK α
    have := Real.rpow_pos_of_pos hN (1 - α)
    positivity
  refine ⟨fun X _ => ?_, fun X hX => ?_, fun X hX => ?_⟩
  · simp only [M, bmEconomy, RecEconomy.tfp, bmC, bmK]
    ring
  · have hYX := hY X hX.1 hX.2
    simp only [M, bmEconomy, RecEconomy.tfp, RecEconomy.PUl, RecEconomy.PUc, bmC]
    rw [bm_Fn_eq hN]
    have hD : 0 < (1 - α) + θ * (1 - α * β) := by
      have : 0 < 1 - α := by linarith
      positivity
    have h1N : 1 - bmN β α θ = θ * (1 - α * β) / ((1 - α) + θ * (1 - α * β)) := by
      unfold bmN
      field_simp
      ring
    rw [h1N]
    have hNe : bmN β α θ = (1 - α) / ((1 - α) + θ * (1 - α * β)) := rfl
    have hYX' : X.2.1 * sv X.2.2 * (X.1 ^ α * bmN β α θ ^ (1 - α)) ≠ 0 := hYX.ne'
    have h1a : (1 - α) ≠ 0 := by linarith
    have hA0 : X.2.1 ≠ 0 := hX.2.ne'
    have hs0 : sv X.2.2 ≠ 0 := (hsv _).ne'
    have hKa : X.1 ^ α ≠ 0 := (Real.rpow_pos_of_pos hX.1 α).ne'
    have hNa : bmN β α θ ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hN (1 - α)).ne'
    field_simp
    rw [hNe]
    field_simp
  · have hYX := hY X hX.1 hX.2
    set Y := X.2.1 * sv X.2.2 * (X.1 ^ α * bmN β α θ ^ (1 - α)) with hYdef
    have hK' : 0 < bmK β α θ sv X := by
      unfold bmK
      rw [show α * β * (X.2.1 * sv X.2.2) * (X.1 ^ α * bmN β α θ ^ (1 - α)) =
        α * β * Y by rw [hYdef]; ring]
      positivity
    have hterm : ∀ s', M.P X.2.2 s' *
        (M.PUc (bmC β α θ sv) (fun _ => bmN β α θ) (M.next X (bmK β α θ sv X) s') /
          M.PUc (bmC β α θ sv) (fun _ => bmN β α θ) X) *
        (M.tfp (M.next X (bmK β α θ sv X) s') *
          M.Fk (bmK β α θ sv X) ((fun _ => bmN β α θ) (M.next X (bmK β α θ sv X) s')) +
          (1 - M.δ)) = P X.2.2 s' / β := by
      intro s'
      have hA' : 0 < X.2.1 * sv X.2.2 := mul_pos hX.2 (hsv _)
      have hY' := hY (M.next X (bmK β α θ sv X) s') hK' hA'
      simp only [M, bmEconomy, RecEconomy.next, RecEconomy.PUc, RecEconomy.tfp, bmC] at hY' ⊢
      rw [bm_Fk_eq hK']
      set Y' := X.2.1 * sv X.2.2 * sv s' *
        (bmK β α θ sv X ^ α * bmN β α θ ^ (1 - α)) with hY'def
      have hKY : bmK β α θ sv X = α * β * Y := by
        simp only [bmK, hYdef]
        ring
      have hY'0 : Y' ≠ 0 := hY'.ne'
      have hC : (1 - α * β) * (X.2.1 * sv X.2.2 * sv s') *
          (bmK β α θ sv X ^ α * bmN β α θ ^ (1 - α)) = (1 - α * β) * Y' := by
        rw [hY'def]
        ring
      have hC0 : (1 - α * β) * (X.2.1 * sv X.2.2) * (X.1 ^ α * bmN β α θ ^ (1 - α)) =
          (1 - α * β) * Y := by
        rw [hYdef]
        ring
      rw [hC, hC0]
      have hF' : X.2.1 * sv X.2.2 * sv s' *
          (α * (bmK β α θ sv X ^ α * bmN β α θ ^ (1 - α)) / bmK β α θ sv X) =
          α * Y' / bmK β α θ sv X := by
        rw [hY'def]
        ring
      rw [hF', hKY]
      have hY0 : Y ≠ 0 := hYX.ne'
      have hα0' : α ≠ 0 := hα0.ne'
      have hβ0 : β ≠ 0 := hβ.ne'
      have h1 : (1 - α * β) ≠ 0 := h1αβ.ne'
      field_simp
      ring
    rw [Finset.sum_congr rfl fun s' _ => hterm s', ← Finset.sum_div, hP, mul_one_div]
    exact (div_self hβ.ne').symm

/-- LS, §12.9.2, pp. 495–496: in the Brock–Mirman economy the planner's policies and the prices
(12.9.6) form a recursive competitive equilibrium with Arrow securities on the states with
`K, A > 0`, with the household's rules (12.9.7) `σ^c = Ω^C`, `σ^n = Ω^N`. -/
theorem bm_isRCE [Fintype S] {β α θ : ℝ} {sv : S → ℝ} {P : S → S → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hαβ : α * β < 1) (hθ : 0 < θ) (hsv : ∀ s, 0 < sv s)
    (hP : ∀ s, ∑ s', P s s' = 1) :
    ∃ (r w : ℝ × ℝ × S → ℝ) (Q : ℝ × ℝ × S → S → ℝ) (σa : ℝ → ℝ × ℝ × S → S → ℝ),
      (bmEconomy β α θ sv P).IsRCE {X | 0 < X.1 ∧ 0 < X.2.1} r w Q (bmK β α θ sv)
        (fun _ X => bmC β α θ sv X) (fun _ _ => bmN β α θ) σa := by
  have hN := bmN_pos hα1 hθ hαβ
  exact ⟨_, _, _, _, (bmEconomy β α θ sv P).theorem_12_9_2
    (bm_planner hα0 hα1 hβ hαβ hθ hsv hP) (fun X hX => bm_euler hX.1 hN)⟩

end LS.RecursiveEquilibriumII

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Appendix 12.A: the permanent income model revisited

Ljungqvist and Sargent (LS), Appendix 12.A, pp. 497–501.

The planner's budget (12.A.2) `c̄_t + b_t = R⁻¹b_{t+1} + y_t` with `k̄_t = −R⁻¹b_t`, `R⁻¹ = β`,
and the endowment `z_{t+1} = A₂₂z_t + C₂w_{t+1}`, `y_t = U_y z_t` (12.A.3). Write
`h = U_y(I − βA₂₂)⁻¹` (a row vector, `piH`).

* (12.A.2) in terms of capital is `c̄_t + k̄_{t+1} = Rk̄_t + y_t` (`eq_12_A_2`).
* The solution (12.A.4)–(12.A.5) obtained by substituting `b = −Rk̄` into Chapter 2's (2.12.9)
  and (2.12.20) (`eq_12_A_4`, `eq_12_A_5`); the corrected (12.A.4) together with the budget
  implies the corrected (12.A.5) (`pi_law_of_motion`), and the linear representations
  (12.A.6)–(12.A.8) (`eq_12_A_6`, `eq_12_A_7`, `eq_12_A_8`).
* Consumption is a martingale: `c̄_{t+1} − c̄_t = (1 − β)hC₂w_{t+1}` (`pi_consumption_increment`,
  `pi_consumption_martingale`), so is the marginal utility `p⁰_t = γ − c̄_t`
  (`pi_price_martingale`).
* Scaled prices (12.A.9) (`eq_12_A_9`); the firm's zero profit (12.A.16) (`eq_12_A_16`); the
  consumer's budget with (12.A.17) reproduces (12.A.2) under `b = −Rk` (`eq_12_A_17`); the
  consumer's first-order condition for capital holds at the planner's allocation
  (`pi_capital_foc`).

Corrections:
* (12.A.4)–(12.A.5) as printed have `−Rk̄_t` and `+RU_y(…)`; with `k̄ = −R⁻¹b` the correct
  rules are `c̄_t = (1 − β)[hz_t + Rk̄_t]` and `k̄_{t+1} = k̄_t − R⁻¹h(A₂₂ − I)z_t`. The printed
  pair violates the budget (12.A.2) (`pi_printed_12_A_45_false`).
* p. 500: "remember that `b_t ≡ Rk_t`" has the wrong sign; only `b_t = −Rk_t` reproduces
  (12.A.2) (`pi_printed_b_sign_false`).
* (12.A.16) `r_t⁰ = α` is the rental rate in units of time-`t` output; as a scaled price in the
  sense of (12.A.9) the firm's zero-profit condition is `r_t⁰ = αp_t⁰`
  (`eq_12_A_16`, `eq_12_A_16_printed_false`).
-/

namespace LS.RecursiveEquilibriumII

open Matrix

variable {m : ℕ}

/-- `h = U_y(I − βA₂₂)⁻¹`, the row vector in (12.A.4)–(12.A.5). -/
noncomputable def piH (β : ℝ) (A22 : Matrix (Fin m) (Fin m) ℝ) (Uy : Fin m → ℝ) : Fin m → ℝ :=
  Uy ᵥ* (1 - β • A22)⁻¹

/-- LS, (12.A.2), p. 497: with `k̄_t = −R⁻¹b_t` the budget `c̄_t + b_t = R⁻¹b_{t+1} + y_t` is
`c̄_t + k̄_{t+1} = Rk̄_t + y_t`. -/
theorem eq_12_A_2 {R c b b' y : ℝ} (hR : R ≠ 0) :
    c + b = R⁻¹ * b' + y ↔ c + (-R⁻¹ * b') = R * (-R⁻¹ * b) + y := by
  have : R * (-R⁻¹ * b) = -b := by field_simp
  rw [this]
  constructor <;> intro h <;> linarith

/-- LS, (12.A.4), p. 497 (corrected): substituting `b_t = −Rk̄_t` into Chapter 2's (2.12.9)
`c_t = (1 − β)[hz_t − b_t]` gives `c̄_t = (1 − β)[hz_t + Rk̄_t]`. -/
theorem eq_12_A_4 {β R c b kbar : ℝ} {h z : Fin m → ℝ} (hc : c = (1 - β) * (h ⬝ᵥ z - b))
    (hb : b = -R * kbar) : c = (1 - β) * (h ⬝ᵥ z + R * kbar) := by
  rw [hc, hb]
  ring

/-- LS, (12.A.5), p. 497 (corrected): substituting `b_t = −Rk̄_t` into Chapter 2's (2.12.20)
`b_{t+1} − b_t = h(A₂₂ − I)z_t` gives `k̄_{t+1} = k̄_t − R⁻¹h(A₂₂ − I)z_t`. -/
theorem eq_12_A_5 {R b b' kbar kbar' : ℝ} {A22 : Matrix (Fin m) (Fin m) ℝ} {h z : Fin m → ℝ}
    (hR : R ≠ 0) (hbb : b' - b = h ⬝ᵥ ((A22 - 1) *ᵥ z)) (hb : b = -R * kbar)
    (hb' : b' = -R * kbar') : kbar' = kbar - R⁻¹ * (h ⬝ᵥ ((A22 - 1) *ᵥ z)) := by
  rw [← hbb, hb, hb']
  field_simp
  ring

/-- The identity behind (12.A.5): `U_y z − (1 − β)hz = −βh(A₂₂ − I)z` when `I − βA₂₂` is
invertible. -/
theorem pi_key {β : ℝ} {A22 : Matrix (Fin m) (Fin m) ℝ} {Uy z : Fin m → ℝ}
    (hM : IsUnit (1 - β • A22).det) :
    Uy ⬝ᵥ z - (1 - β) * (piH β A22 Uy ⬝ᵥ z) =
      -β * (piH β A22 Uy ⬝ᵥ ((A22 - 1) *ᵥ z)) := by
  have e1 : Uy ⬝ᵥ z = piH β A22 Uy ⬝ᵥ ((1 - β • A22) *ᵥ z) := by
    rw [piH, dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ hM, vecMul_one]
  rw [e1, sub_mulVec, one_mulVec, smul_mulVec, sub_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-- LS, (12.A.4)–(12.A.5), p. 497: the corrected consumption rule and the budget
`c̄_t + k̄_{t+1} = Rk̄_t + U_y z_t` imply the corrected law of motion
`k̄_{t+1} = k̄_t − R⁻¹h(A₂₂ − I)z_t` when `βR = 1`. -/
theorem pi_law_of_motion {β R c kbar kbar' : ℝ} {A22 : Matrix (Fin m) (Fin m) ℝ}
    {Uy z : Fin m → ℝ} (hM : IsUnit (1 - β • A22).det) (hβR : β * R = 1)
    (hc : c = (1 - β) * (piH β A22 Uy ⬝ᵥ z + R * kbar))
    (hbud : c + kbar' = R * kbar + Uy ⬝ᵥ z) :
    kbar' = kbar - R⁻¹ * (piH β A22 Uy ⬝ᵥ ((A22 - 1) *ᵥ z)) := by
  have hR : R ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hβR
    exact zero_ne_one hβR
  have hβ : β = R⁻¹ := by field_simp; linarith
  have hk := pi_key (Uy := Uy) (z := z) hM
  rw [← hβ]
  have : kbar' = R * kbar + Uy ⬝ᵥ z - c := by linarith
  rw [this, hc]
  linear_combination hk + kbar * hβR

/-- LS, (12.A.6), p. 498: the state `[k̄_t, z_t]` follows a linear law: `k̄_{t+1}` is linear in
`[k̄_t, z_t]` (with coefficient `1` on `k̄_t`) and `z_{t+1} = A₂₂z_t + C₂w_{t+1}`. -/
theorem eq_12_A_6 {R kbar : ℝ} {A22 : Matrix (Fin m) (Fin m) ℝ} {h z : Fin m → ℝ} :
    kbar - R⁻¹ * (h ⬝ᵥ ((A22 - 1) *ᵥ z)) = 1 * kbar + (-R⁻¹ • (h ᵥ* (A22 - 1))) ⬝ᵥ z := by
  rw [smul_dotProduct, ← dotProduct_mulVec, smul_eq_mul]
  ring

/-- LS, (12.A.7), p. 498: `c̄_t = S_c[k̄_t, z_t]` with `S_c = [(1 − β)R, (1 − β)h]`. -/
theorem eq_12_A_7 {β R kbar : ℝ} {h z : Fin m → ℝ} :
    (1 - β) * (h ⬝ᵥ z + R * kbar) = ((1 - β) * R) * kbar + ((1 - β) • h) ⬝ᵥ z := by
  rw [smul_dotProduct, smul_eq_mul]
  ring

/-- LS, (12.A.8), p. 498: the marginal utility `p⁰_t = γ − c̄_t` is affine in `[k̄_t, z_t]`
(linear `S_p[k̄_t, z_t]` once `z_t` contains a constant component). -/
theorem eq_12_A_8 {β R γ kbar : ℝ} {h z : Fin m → ℝ} :
    γ - (1 - β) * (h ⬝ᵥ z + R * kbar) = γ + (-(1 - β) * R) * kbar + (-(1 - β) • h) ⬝ᵥ z := by
  rw [smul_dotProduct, smul_eq_mul]
  ring

/-- LS, §12.A.4, p. 501 (the random walk): along the corrected rules with
`z_{t+1} = A₂₂z_t + C₂w_{t+1}`, `c̄_{t+1} − c̄_t = (1 − β)hC₂w_{t+1}`. -/
theorem pi_consumption_increment {p : ℕ} {β R kbar : ℝ} {A22 : Matrix (Fin m) (Fin m) ℝ}
    {C2 : Matrix (Fin m) (Fin p) ℝ} {h z : Fin m → ℝ} {w : Fin p → ℝ} (hR : R ≠ 0) :
    (1 - β) * (h ⬝ᵥ (A22 *ᵥ z + C2 *ᵥ w) + R * (kbar - R⁻¹ * (h ⬝ᵥ ((A22 - 1) *ᵥ z)))) -
      (1 - β) * (h ⬝ᵥ z + R * kbar) = (1 - β) * (h ⬝ᵥ (C2 *ᵥ w)) := by
  rw [sub_mulVec, one_mulVec, dotProduct_sub, dotProduct_add]
  field_simp
  ring

/-- LS, §12.A.4, p. 501: consumption is a martingale. For a shock `w_{t+1}` taking finitely many
values `w i` with probabilities `μ i` and mean zero, `E_t c̄_{t+1} = c̄_t`. -/
theorem pi_consumption_martingale {p n : ℕ} {β R kbar : ℝ} {A22 : Matrix (Fin m) (Fin m) ℝ}
    {C2 : Matrix (Fin m) (Fin p) ℝ} {h z : Fin m → ℝ} {w : Fin n → Fin p → ℝ} {μ : Fin n → ℝ}
    (hR : R ≠ 0) (hμ : ∑ i, μ i = 1) (hmean : ∀ j, ∑ i, μ i * w i j = 0) :
    ∑ i, μ i * ((1 - β) * (h ⬝ᵥ (A22 *ᵥ z + C2 *ᵥ w i) +
        R * (kbar - R⁻¹ * (h ⬝ᵥ ((A22 - 1) *ᵥ z))))) = (1 - β) * (h ⬝ᵥ z + R * kbar) := by
  have hinc : ∀ i, (1 - β) * (h ⬝ᵥ (A22 *ᵥ z + C2 *ᵥ w i) +
      R * (kbar - R⁻¹ * (h ⬝ᵥ ((A22 - 1) *ᵥ z)))) =
      (1 - β) * (h ⬝ᵥ z + R * kbar) + (1 - β) * ((h ᵥ* C2) ⬝ᵥ w i) := by
    intro i
    rw [← dotProduct_mulVec, ← pi_consumption_increment hR]
    ring
  have h0 : ∑ i, μ i * ((1 - β) * ((h ᵥ* C2) ⬝ᵥ w i)) = 0 := by
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := hmean j
    calc ∑ i, μ i * ((1 - β) * ((h ᵥ* C2) j * w i j))
        = (1 - β) * (h ᵥ* C2) j * ∑ i, μ i * w i j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [this, mul_zero]
  set Cst := (1 - β) * (h ⬝ᵥ z + R * kbar) with hCst
  simp only [hinc]
  rw [Finset.sum_congr rfl fun i _ => mul_add (μ i) Cst _, Finset.sum_add_distrib, h0, add_zero,
    ← Finset.sum_mul, hμ, one_mul]

/-- LS, (12.A.8) and §12.A.4: the marginal utility `p⁰_t = γ − c̄_t` is a martingale too. -/
theorem pi_price_martingale {n : ℕ} {γ c : ℝ} {c' μ : Fin n → ℝ} (hμ : ∑ i, μ i = 1)
    (hc : ∑ i, μ i * c' i = c) : ∑ i, μ i * (γ - c' i) = γ - c := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ, one_mul, hc]

/-- LS, (12.A.2) and (12.A.4)–(12.A.5) as printed (printed error): with `m = 1`, `A₂₂ = 0`,
`U_y = 1` (so `h = 1`), `k̄_t = 0`, `z_t = 1` and `R = 1/β`, `β > 0`, the printed rules
`c̄_t = (1 − β)[hz_t − Rk̄_t]`, `k̄_{t+1} = k̄_t + Rh(A₂₂ − I)z_t` violate the budget
`c̄_t + k̄_{t+1} = Rk̄_t + y_t`; the corrected rules satisfy it. -/
theorem pi_printed_12_A_45_false {β R : ℝ} (hβ : 0 < β) (hβR : β * R = 1) :
    (1 - β) * (1 * 1 - R * 0) + (0 + R * 1 * (0 - 1) * 1) ≠ R * 0 + 1 ∧
      (1 - β) * (1 * 1 + R * 0) + (0 - R⁻¹ * (1 * (0 - 1) * 1)) = R * 0 + 1 := by
  have hR : 0 < R := by
    rcases le_or_gt R 0 with h | h
    · nlinarith
    · exact h
  constructor
  · intro h
    nlinarith
  · have hβ' : R⁻¹ = β := by
      field_simp
      linarith
    rw [hβ']
    ring

/-- LS, p. 500 (printed error): "remember that `b_t ≡ Rk_t`". With `b_t = Rk_t` the budget
(12.A.2) is not the decentralised budget `c_t + k_{t+1} = Rk_t + y_t`: at `c = 1`, `k_t = 0`,
`y = 0`, `k_{t+1} = −1` the decentralised budget holds but (12.A.2) fails; with `b_t = −Rk_t`
the two coincide for every plan (`eq_12_A_2`). -/
theorem pi_printed_b_sign_false {R : ℝ} (hR : R ≠ 0) :
    (1 : ℝ) + (-1) = R * 0 + 0 ∧ ¬ ((1 : ℝ) + R * 0 = R⁻¹ * (R * (-1)) + 0) := by
  constructor
  · ring
  · field_simp
    norm_num

/-- LS, (12.A.9), p. 498: the scaled Arrow–Debreu price `p⁰_t = q⁰_t/(βᵗπ_t)`, so that
`q⁰_t c_t = βᵗπ_t p⁰_t c_t` and present values are expected discounted sums. -/
theorem eq_12_A_9 {β q pr c : ℝ} (t : ℕ) (hβ : β ≠ 0) (hpr : pr ≠ 0) :
    q * c = β ^ t * pr * (q / (β ^ t * pr)) * c := by
  have : β ^ t ≠ 0 := pow_ne_zero _ hβ
  field_simp

/-- LS, (12.A.14)–(12.A.16), p. 500 (corrected): the firm's profit with technology
`o = αk + y` (12.A.15) is `(p⁰α − r⁰)k`; it has a positive finite optimal `k` iff
`r⁰ = αp⁰`. In units of time-`t` output the rental rate is `r⁰/p⁰ = α`. -/
theorem eq_12_A_16 {α p r y : ℝ} :
    (∃ k > 0, ∀ k' ≥ 0, p * (α * k' + y) - p * y - r * k' ≤ p * (α * k + y) - p * y - r * k) ↔
      r = α * p := by
  have e : ∀ k, p * (α * k + y) - p * y - r * k = (p * α - r) * k := fun k => by ring
  simp only [e]
  rw [tech_linear_profit_iff]
  constructor <;> intro h <;> linarith

/-- LS, (12.A.16), p. 500 (imprecise as printed): with scaled prices `r⁰_t = α` is the
zero-profit condition only when `p⁰_t = 1`; if `p⁰_t ≠ 1` and `α ≠ 0`, the per-unit profit
`p⁰α − α` is not zero, so the firm either shuts down or has unbounded profit. -/
theorem eq_12_A_16_printed_false {α p : ℝ} (hα : α ≠ 0) (hp : p ≠ 1) : p * α - α ≠ 0 := by
  intro h
  apply hp
  have : α * (p - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hα
  · linarith

/-- LS, (12.A.11)–(12.A.13) and (12.A.17), pp. 499–500: with `r⁰ = αp⁰`, `p⁰ ≠ 0` and
`α + 1 − δ = R`, the consumer's date-`t` budget `p⁰(c + x) = p⁰y + r⁰k` with
`k_{t+1} = (1 − δ)k_t + x_t` is `c_t + k_{t+1} = Rk_t + y_t`, which with `b_t = −Rk_t` is
(12.A.2). -/
theorem eq_12_A_17 {α δ R p c k k' y : ℝ} (hp : p ≠ 0) (hR : α + (1 - δ) = R) :
    p * (c + (k' - (1 - δ) * k)) = p * y + (α * p) * k ↔ c + k' = R * k + y := by
  rw [← hR]
  constructor
  · intro h
    apply mul_left_cancel₀ hp
    linear_combination h
  · intro h
    linear_combination p * h

/-- LS, §12.A.3, p. 500: the consumer's first-order condition for `k_{t+1}`,
`p⁰_t = βE_t[r⁰_{t+1} + p⁰_{t+1}(1 − δ)]`, holds at the planner's allocation: with
`r⁰ = αp⁰`, `α + 1 − δ = R`, `βR = 1` and `E_t p⁰_{t+1} = p⁰_t` (`pi_price_martingale`). -/
theorem pi_capital_foc {n : ℕ} {α δ β R p : ℝ} {p' μ : Fin n → ℝ} (hR : α + (1 - δ) = R)
    (hβR : β * R = 1) (hmart : ∑ i, μ i * p' i = p) :
    p = β * ∑ i, μ i * (α * p' i + p' i * (1 - δ)) := by
  have : ∑ i, μ i * (α * p' i + p' i * (1 - δ)) = R * ∑ i, μ i * p' i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hR]
    ring
  rw [this, hmart, ← mul_assoc, hβR, one_mul]

end LS.RecursiveEquilibriumII

set_option linter.style.longLine false
#print axioms LS.RecursiveEquilibriumII.tech_F
#print axioms LS.RecursiveEquilibriumII.eq_12_2_4
#print axioms LS.RecursiveEquilibriumII.eq_12_2_5a
#print axioms LS.RecursiveEquilibriumII.eq_12_2_5b
#print axioms LS.RecursiveEquilibriumII.tech_euler_intensive
#print axioms LS.RecursiveEquilibriumII.footnote_12_3
#print axioms LS.RecursiveEquilibriumII.tech_concave_tangent
#print axioms LS.RecursiveEquilibriumII.tech_linear_profit_iff
#print axioms LS.RecursiveEquilibriumII.tech_linear_profit_pos
#print axioms LS.RecursiveEquilibriumII.tech_linear_profit_neg
#print axioms LS.RecursiveEquilibriumII.eq_12_4_8
#print axioms LS.RecursiveEquilibriumII.eq_12_4_6
#print axioms LS.RecursiveEquilibriumII.eq_12_4_7
#print axioms LS.RecursiveEquilibriumII.eq_12_4_9
#print axioms LS.RecursiveEquilibriumII.tech_typeI_zero_profit
#print axioms LS.RecursiveEquilibriumII.tech_typeI_profit_le
#print axioms LS.RecursiveEquilibriumII.tech_hicks_not_harrod
#print axioms LS.RecursiveEquilibriumII.tech_hicks_mrts
#print axioms LS.RecursiveEquilibriumII.tech_cobb_douglas_harrod
#print axioms LS.RecursiveEquilibriumII.TreeEconomy
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.mk
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.β
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.δ
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.pr
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.A
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.uc
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.ul
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.F
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.Fk
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.Fn
#print axioms LS.RecursiveEquilibriumII.kin
#print axioms LS.RecursiveEquilibriumII.kin_nil
#print axioms LS.RecursiveEquilibriumII.kin_cons
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.Uc
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.Ul
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.Feasible
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.PlannerLabour
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.PlannerEuler
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.PlannerFOC
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.ADConditions
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.eq_12_3_1a
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.eq_12_3_1b
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.eq_12_3_1c
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.eq_12_4_3
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.eq_12_4_13a
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.eq_12_4_13b
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.eq_12_4_14a
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.eq_12_4_14b
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.ad_implies_planner
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.ad_of_planner
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.ad_normalise
#print axioms LS.RecursiveEquilibriumII.wealth_depthSum
#print axioms LS.RecursiveEquilibriumII.wealth_depthSum_zero
#print axioms LS.RecursiveEquilibriumII.wealth_depthSum_succ
#print axioms LS.RecursiveEquilibriumII.wealth_depthSum_sub
#print axioms LS.RecursiveEquilibriumII.wealth_depthSum_congr
#print axioms LS.RecursiveEquilibriumII.wealth_depthSum_div
#print axioms LS.RecursiveEquilibriumII.wealth_telescope
#print axioms LS.RecursiveEquilibriumII.wealth_telescope_tendsto
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.eq_12_4_12
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.wealth_typeII_zero_profit
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.eq_12_4_15a
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.wealth
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.eq_12_4_16
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.wealth_budget_root
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.wealth_eq_tail
#print axioms LS.RecursiveEquilibriumII.wealth_linearEconomy
#print axioms LS.RecursiveEquilibriumII.wealth_instance
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.eq_12_5_3a
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.eq_12_5_3b
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.eq_12_5_8
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.seq_typeII_financing
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.eq_12_5_1
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.seqQ
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.seqPrice
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.eq_12_5_9_household
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.eq_12_5_9_firmI
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.eq_12_5_9_firmII
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.seq_initial_wealth
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.seq_portfolio_eq_wealth
#print axioms LS.RecursiveEquilibriumII.TreeEconomy.seq_debt_limit_slack
#print axioms LS.RecursiveEquilibriumII.rec_techLevel
#print axioms LS.RecursiveEquilibriumII.eq_12_6_A
#print axioms LS.RecursiveEquilibriumII.RecEconomy
#print axioms LS.RecursiveEquilibriumII.RecEconomy.mk
#print axioms LS.RecursiveEquilibriumII.RecEconomy.β
#print axioms LS.RecursiveEquilibriumII.RecEconomy.δ
#print axioms LS.RecursiveEquilibriumII.RecEconomy.sv
#print axioms LS.RecursiveEquilibriumII.RecEconomy.P
#print axioms LS.RecursiveEquilibriumII.RecEconomy.uc
#print axioms LS.RecursiveEquilibriumII.RecEconomy.ul
#print axioms LS.RecursiveEquilibriumII.RecEconomy.F
#print axioms LS.RecursiveEquilibriumII.RecEconomy.Fk
#print axioms LS.RecursiveEquilibriumII.RecEconomy.Fn
#print axioms LS.RecursiveEquilibriumII.RecEconomy.next
#print axioms LS.RecursiveEquilibriumII.RecEconomy.tfp
#print axioms LS.RecursiveEquilibriumII.RecEconomy.PUc
#print axioms LS.RecursiveEquilibriumII.RecEconomy.PUl
#print axioms LS.RecursiveEquilibriumII.RecEconomy.PlannerRec
#print axioms LS.RecursiveEquilibriumII.RecEconomy.eq_12_7_5a
#print axioms LS.RecursiveEquilibriumII.RecEconomy.eq_12_7_5b
#print axioms LS.RecursiveEquilibriumII.RecEconomy.footnote_12_4
#print axioms LS.RecursiveEquilibriumII.RecEconomy.eq_12_8_11
#print axioms LS.RecursiveEquilibriumII.RecEconomy.abar
#print axioms LS.RecursiveEquilibriumII.RecEconomy.IsRCE
#print axioms LS.RecursiveEquilibriumII.RecEconomy.eq_12_9_3
#print axioms LS.RecursiveEquilibriumII.RecEconomy.theorem_12_9_2
#print axioms LS.RecursiveEquilibriumII.RecEconomy.rce_printed_12_9_6ab_false
#print axioms LS.RecursiveEquilibriumII.RecEconomy.rce_printed_12_9_6c_false
#print axioms LS.RecursiveEquilibriumII.bmEconomy
#print axioms LS.RecursiveEquilibriumII.bmN
#print axioms LS.RecursiveEquilibriumII.bmC
#print axioms LS.RecursiveEquilibriumII.bmK
#print axioms LS.RecursiveEquilibriumII.bm_Fk_deriv
#print axioms LS.RecursiveEquilibriumII.bm_Fn_deriv
#print axioms LS.RecursiveEquilibriumII.bm_Fk_eq
#print axioms LS.RecursiveEquilibriumII.bm_Fn_eq
#print axioms LS.RecursiveEquilibriumII.bm_euler
#print axioms LS.RecursiveEquilibriumII.bmN_pos
#print axioms LS.RecursiveEquilibriumII.bm_planner
#print axioms LS.RecursiveEquilibriumII.bm_isRCE
#print axioms LS.RecursiveEquilibriumII.piH
#print axioms LS.RecursiveEquilibriumII.eq_12_A_2
#print axioms LS.RecursiveEquilibriumII.eq_12_A_4
#print axioms LS.RecursiveEquilibriumII.eq_12_A_5
#print axioms LS.RecursiveEquilibriumII.pi_key
#print axioms LS.RecursiveEquilibriumII.pi_law_of_motion
#print axioms LS.RecursiveEquilibriumII.eq_12_A_6
#print axioms LS.RecursiveEquilibriumII.eq_12_A_7
#print axioms LS.RecursiveEquilibriumII.eq_12_A_8
#print axioms LS.RecursiveEquilibriumII.pi_consumption_increment
#print axioms LS.RecursiveEquilibriumII.pi_consumption_martingale
#print axioms LS.RecursiveEquilibriumII.pi_price_martingale
#print axioms LS.RecursiveEquilibriumII.pi_printed_12_A_45_false
#print axioms LS.RecursiveEquilibriumII.pi_printed_b_sign_false
#print axioms LS.RecursiveEquilibriumII.eq_12_A_9
#print axioms LS.RecursiveEquilibriumII.eq_12_A_16
#print axioms LS.RecursiveEquilibriumII.eq_12_A_16_printed_false
#print axioms LS.RecursiveEquilibriumII.eq_12_A_17
#print axioms LS.RecursiveEquilibriumII.pi_capital_foc
