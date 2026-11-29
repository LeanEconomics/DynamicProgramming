/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMPerturbationTools.ChainRules
import HMFunctionApproximation.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Computation of partial derivatives

HM, §2.6.4, pp. 106–110, for the first-order condition (2.40)
`f(λ, c, L) = λ − c^{−η}(1 − L)^{θ(1−η)}` (`f2_40`, written on `ℝ³` as `w = (λ, c, L)`).

* Numerical differentiation (p. 107): the central difference
  `(f(x + h) − f(x − h))/2h` (`centralDiff`) uses two function values; for `C³` functions its
  error is `(f'''(ξ₁) + f'''(ξ₂))h²/12` (`central_diff_error`), hence at most `Mh²/6` when
  `|f'''| ≤ M` (`central_diff_bound`) — the precision depends on `h` (§14.2).
* Symbolic differentiation (p. 107): `f_λ = 1`, `f_c = ηc^{−η−1}(1 − L)^{θ(1−η)}`,
  `f_L = θ(1 − η)c^{−η}(1 − L)^{θ(1−η)−1}` (`eq_2_40_partials`).
* Automatic differentiation (pp. 108–109): forward-mode values `x̃ = [x, x']` carrying the
  gradient (`ADVal`) with the overloaded `+`, `−`, `*` and power (`adAdd`, `adSub`, `adMul`,
  `adPow`); each operation maps exact pairs `[F(w), ∇F(w)]` (`adOf`) to exact pairs
  (`ad_add`, `ad_sub`, `ad_mul`, `ad_pow`, `ad_var`, `ad_const`), so the code list of Table 2.1
  returns in `t̃₈` the value and the exact gradient of (2.40) (`table_2_1`, `table_2_1_exact`).

**Corrections.** p. 107: the symbolic display labels the derivatives `∂f(C, L, Y)/∂λ`,
`∂f(C, L, Y)/∂L` (for `f_c`) and `∂f(C, L, Y)/∂Y` (for `f_L`); the function is `f(λ, c, L)` and the
formulas themselves are right (`eq_2_40_partials`). p. 109: the power rule is printed
`x̃^a = [x^a, a x^{a−1}]`; the derivative component must be `a x^{a−1}x'` (chain rule), as
Table 2.1 itself uses (`ad_pow`); the printed rule fails whenever `x' ≠ 1`
(`ad_pow_printed_false`).
-/

namespace HM.PerturbationTools

open Finset

/-! ### Central differences -/

/-- HM, p. 107: the central difference `(f(x + h) − f(x − h))/(2h)`. -/
noncomputable def centralDiff (f : ℝ → ℝ) (x h : ℝ) : ℝ := (f (x + h) - f (x - h)) / (2 * h)

/-- HM, p. 107 (§14.2): for `C³` `f` and `h ≠ 0`, `(f(x + h) − f(x − h))/(2h) − f'(x) =
(f'''(ξ₁) + f'''(ξ₂))h²/12` for some `ξ₁`, `ξ₂` within `h` of `x`. -/
theorem central_diff_error {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {x h : ℝ} (hh : h ≠ 0) :
    ∃ ξ₁ ∈ Set.uIoo x (x + h), ∃ ξ₂ ∈ Set.uIoo x (x + -h),
      centralDiff f x h - deriv f x =
        (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) * h ^ 2 / 12 := by
  have hU : ContDiffOn ℝ (2 + 1) f Set.univ := by exact_mod_cast hf.contDiffOn
  obtain ⟨ξ₁, h1, e1⟩ := HM.FunctionApproximation.theorem_13_3_1 (k := 2) isOpen_univ hU hh
    (Set.subset_univ _)
  obtain ⟨ξ₂, h2, e2⟩ := HM.FunctionApproximation.theorem_13_3_1 (k := 2) isOpen_univ hU
    (neg_ne_zero.2 hh) (Set.subset_univ _)
  refine ⟨ξ₁, h1, ξ₂, h2, ?_⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
    iteratedDeriv_one, Nat.factorial] at e1 e2
  rw [centralDiff, sub_eq_add_neg x h, e1, e2]
  field_simp
  push_cast
  ring

/-- HM, p. 107: if `|f'''| ≤ M` then the central-difference error is at most `Mh²/6`. -/
theorem central_diff_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {M : ℝ}
    (hM : ∀ y, |iteratedDeriv 3 f y| ≤ M) {x h : ℝ} (hh : h ≠ 0) :
    |centralDiff f x h - deriv f x| ≤ M * h ^ 2 / 6 := by
  obtain ⟨ξ₁, -, ξ₂, -, e⟩ := central_diff_error hf (x := x) hh
  rw [e, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < h ^ 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  have := abs_add_le (iteratedDeriv 3 f ξ₁) (iteratedDeriv 3 f ξ₂)
  have h1 := hM ξ₁
  have h2 := hM ξ₂
  have hh2 : 0 < h ^ 2 := by positivity
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith

/-! ### The example (2.40) -/

/-- **HM, (2.40)**, p. 106: `f(λ, c, L) = λ − c^{−η}(1 − L)^{θ(1−η)}` as a function of
`w = (λ, c, L) ∈ ℝ³`, with `ϑ = θ(1 − η)`. -/
noncomputable def f2_40 (η ϑ : ℝ) (w : Fin 3 → ℝ) : ℝ := w 0 - w 1 ^ (-η) * (1 - w 2) ^ ϑ

/-- A forward-mode AD value `x̃ = [x, x']` (HM, p. 109) with the gradient in `ℝⁿ`. -/
abbrev ADVal (n : ℕ) : Type := ℝ × (Fin n → ℝ)

/-- HM, p. 109: `x̃ + ỹ = [x + y, x' + y']`. -/
def adAdd {n : ℕ} (a b : ADVal n) : ADVal n := (a.1 + b.1, a.2 + b.2)

/-- HM, p. 109: `x̃ − ỹ = [x − y, x' − y']`. -/
def adSub {n : ℕ} (a b : ADVal n) : ADVal n := (a.1 - b.1, a.2 - b.2)

/-- HM, p. 109: `x̃ ∗ ỹ = [xy, x'y + xy']`. -/
def adMul {n : ℕ} (a b : ADVal n) : ADVal n := (a.1 * b.1, b.1 • a.2 + a.1 • b.2)

/-- HM, p. 109 (corrected): `x̃^r = [x^r, r x^{r−1}x']`. -/
noncomputable def adPow {n : ℕ} (a : ADVal n) (r : ℝ) : ADVal n :=
  (a.1 ^ r, (r * a.1 ^ (r - 1)) • a.2)

/-- The exact pair `[F(w), ∇F(w)]` of a function at `w`. -/
noncomputable def adOf {n : ℕ} (F : (Fin n → ℝ) → ℝ) (w : Fin n → ℝ) : ADVal n :=
  (F w, fun j => crPd j F w)

/-- HM, p. 109: a variable is initialised as `[x, eⱼ]` ("its first derivative is equal to
one"). -/
theorem ad_var {n : ℕ} (j : Fin n) (w : Fin n → ℝ) :
    adOf (fun w => w j) w = (w j, Pi.single j 1) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [adOf, crPd]
  have h : HasFDerivAt (fun w : Fin n → ℝ => w j)
      (ContinuousLinearMap.proj (R := ℝ) j) w :=
    hasFDerivAt_apply j w
  rw [h.fderiv]
  simp [Pi.single_apply, eq_comm]

/-- HM, p. 109: a constant is initialised as `[c, 0]`. -/
theorem ad_const {n : ℕ} (c : ℝ) (w : Fin n → ℝ) : adOf (fun _ => c) w = (c, 0) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [adOf, crPd, fderiv_const_apply, _root_.zero_apply, Pi.zero_apply]

/-- HM, p. 109: the overloaded `+` maps exact pairs to the exact pair of the sum. -/
theorem ad_add {n : ℕ} {F G : (Fin n → ℝ) → ℝ} {w : Fin n → ℝ} (hF : DifferentiableAt ℝ F w)
    (hG : DifferentiableAt ℝ G w) :
    adOf (fun w => F w + G w) w = adAdd (adOf F w) (adOf G w) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [adOf, adAdd, Pi.add_apply]
  exact cr_pd_add hF hG i

/-- HM, p. 109: the overloaded `−` maps exact pairs to the exact pair of the difference. -/
theorem ad_sub {n : ℕ} {F G : (Fin n → ℝ) → ℝ} {w : Fin n → ℝ} (hF : DifferentiableAt ℝ F w)
    (hG : DifferentiableAt ℝ G w) :
    adOf (fun w => F w - G w) w = adSub (adOf F w) (adOf G w) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [adOf, adSub, Pi.sub_apply, crPd]
  rw [(hF.hasFDerivAt.fun_sub hG.hasFDerivAt).fderiv]
  rfl

/-- HM, p. 109: the overloaded `∗` (the product rule `[xy, x'y + xy']`) maps exact pairs to the
exact pair of the product. -/
theorem ad_mul {n : ℕ} {F G : (Fin n → ℝ) → ℝ} {w : Fin n → ℝ} (hF : DifferentiableAt ℝ F w)
    (hG : DifferentiableAt ℝ G w) :
    adOf (fun w => F w * G w) w = adMul (adOf F w) (adOf G w) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [adOf, adMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, crPd]
  rw [(hF.hasFDerivAt.fun_mul hG.hasFDerivAt).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- HM, p. 109: the (corrected) power rule `[x^r, r x^{r−1}x']` maps exact pairs to the exact
pair of `F^r` (for `F(w) > 0`). -/
theorem ad_pow {n : ℕ} {F : (Fin n → ℝ) → ℝ} {w : Fin n → ℝ} (hF : DifferentiableAt ℝ F w)
    (hpos : 0 < F w) (r : ℝ) : adOf (fun w => F w ^ r) w = adPow (adOf F w) r := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [adOf, adPow, Pi.smul_apply, smul_eq_mul, crPd]
  rw [(hF.hasFDerivAt.rpow_const (Or.inl hpos.ne')).fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]

/-- **HM, p. 109: the printed power rule `x̃^a = [x^a, a x^{a−1}]` is wrong** unless `x' = 1`:
for `u(t) = 1 + 2t` (`ũ = [1, 2]` at `t = 0`) and `a = 2` the printed derivative is `2`, but
`(u²)'(0) = 4`, which the corrected rule gives. -/
theorem ad_pow_printed_false :
    let a : ADVal 1 := (1, fun _ => 2)
    (2 : ℝ) * a.1 ^ ((2 : ℝ) - 1) = 2 ∧ (adPow a 2).2 0 = 4 ∧
      HasDerivAt (fun t : ℝ => (1 + 2 * t) ^ 2) 4 0 := by
  intro a
  refine ⟨by norm_num [a], by norm_num [a, adPow], ?_⟩
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add 1 |>.pow 2
  convert h using 1
  · funext t; simp
  · norm_num

/-- **HM, (2.40) and the symbolic derivatives**, p. 107: for `c > 0`, `L < 1`,
`f_λ = 1`, `f_c = ηc^{−η−1}(1 − L)^ϑ`, `f_L = ϑc^{−η}(1 − L)^{ϑ−1}` (`ϑ = θ(1 − η)`). -/
theorem eq_2_40_partials (η ϑ : ℝ) (w : Fin 3 → ℝ) (hc : 0 < w 1) (hL : w 2 < 1) :
    adOf (f2_40 η ϑ) w = (f2_40 η ϑ w,
      ![1, η * w 1 ^ (-η - 1) * (1 - w 2) ^ ϑ, ϑ * w 1 ^ (-η) * (1 - w 2) ^ (ϑ - 1)]) := by
  have hL' : 0 < 1 - w 2 := by linarith
  have d0 : ∀ j : Fin 3, DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w j) w := fun j =>
    (hasFDerivAt_apply j w).differentiableAt
  have d1 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => 1 - w 2) w :=
    (differentiableAt_const _).sub (d0 2)
  have d4 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w 1 ^ (-η)) w :=
    (d0 1).rpow_const (Or.inl hc.ne')
  have d6 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => (1 - w 2) ^ ϑ) w :=
    d1.rpow_const (Or.inl hL'.ne')
  have e : f2_40 η ϑ = fun w => w 0 - (w 1 ^ (-η) * (1 - w 2) ^ ϑ) := rfl
  rw [e, ad_sub (d0 0) (d4.fun_mul d6), ad_mul d4 d6, ad_pow (d0 1) hc,
    ad_pow (F := fun w : Fin 3 → ℝ => 1 - w 2) d1 hL', ad_sub (differentiableAt_const _) (d0 2),
    ad_var, ad_var, ad_var, ad_const]
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;>
    simp [adSub, adMul, adPow, Real.rpow_sub_one hc.ne',
      Real.rpow_sub_one hL'.ne'] <;> ring

/-- **HM, Table 2.1**, p. 108: the code list for (2.40) run with the overloaded operations,
`t̃₁ = [λ, e₁]`, `t̃₂ = [c, e₂]`, `t̃₃ = [L, e₃]`, `t̃₄ = t̃₂^{−η}`, `t̃₅ = 1 − t̃₃`, `t̃₆ = t̃₅^ϑ`,
`t̃₇ = t̃₄t̃₆`, `t̃₈ = t̃₁ − t̃₇`, returns in `t̃₈` the value `f` and the gradient
`(1, −ηt₂^{−η−1}t₆·(−1), ϑt₅^{ϑ−1}t₄)` of the table. -/
theorem table_2_1 (η ϑ : ℝ) (w : Fin 3 → ℝ) :
    let t1 : ADVal 3 := (w 0, Pi.single 0 1)
    let t2 : ADVal 3 := (w 1, Pi.single 1 1)
    let t3 : ADVal 3 := (w 2, Pi.single 2 1)
    let t4 := adPow t2 (-η)
    let t5 := adSub (1, 0) t3
    let t6 := adPow t5 ϑ
    let t7 := adMul t4 t6
    let t8 := adSub t1 t7
    t8 = (f2_40 η ϑ w, ![1, η * w 1 ^ (-η - 1) * t6.1, ϑ * t5.1 ^ (ϑ - 1) * t4.1]) := by
  intro t1 t2 t3 t4 t5 t6 t7 t8
  refine Prod.ext (by simp [t8, t7, t6, t5, t4, t3, t2, t1, adSub, adMul, adPow, f2_40]) ?_
  funext i
  fin_cases i <;> simp [t8, t7, t6, t5, t4, t3, t2, t1, adSub, adMul, adPow] <;>
    ring

/-- HM, p. 108: "the algorithm delivers the partial derivatives at the same precision as it
computes the function value": the AD result of Table 2.1 is the exact pair `[f(w), ∇f(w)]`. -/
theorem table_2_1_exact (η ϑ : ℝ) (w : Fin 3 → ℝ) (hc : 0 < w 1) (hL : w 2 < 1) :
    adSub (w 0, Pi.single 0 1) (adMul (adPow (w 1, Pi.single 1 1) (-η))
      (adPow (adSub (1, 0) (w 2, Pi.single 2 1)) ϑ)) = adOf (f2_40 η ϑ) w := by
  have hL' : 0 < 1 - w 2 := by linarith
  have d0 : ∀ j : Fin 3, DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w j) w := fun j =>
    (hasFDerivAt_apply j w).differentiableAt
  have d1 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => 1 - w 2) w :=
    (differentiableAt_const _).sub (d0 2)
  have d4 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w 1 ^ (-η)) w :=
    (d0 1).rpow_const (Or.inl hc.ne')
  have d6 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => (1 - w 2) ^ ϑ) w :=
    d1.rpow_const (Or.inl hL'.ne')
  have e : f2_40 η ϑ = fun w => w 0 - (w 1 ^ (-η) * (1 - w 2) ^ ϑ) := rfl
  rw [e, ad_sub (d0 0) (d4.fun_mul d6), ad_mul d4 d6, ad_pow (d0 1) hc,
    ad_pow (F := fun w : Fin 3 → ℝ => 1 - w 2) d1 hL', ad_sub (differentiableAt_const _) (d0 2),
    ad_var, ad_var, ad_var, ad_const]

end HM.PerturbationTools
