/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import RecursiveContracts.LCLagrangian
import Mathlib.Order.Monotone.Basic

/-!
# A Lagrangian method (LS §21.4)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., §21.4, pp. 893–897.

Marcet and Marimon's Lagrangian (21.4.2) for the moneylender, along one endowment path:
* (21.4.3), Abel's partial summation `Σₜ βᵗ αₜ Σⱼ βʲ u(c_{t+j}) = Σₜ βᵗ μₜ u(cₜ)` with the
  cumulative multipliers (21.4.4) `μₜ = μ_{t−1} + αₜ`, `μ_{−1} = 0`: for a finite horizon as an
  identity, for the infinite horizon from Miao's `lc_lagrangian_rewrite`;
* the transformed Lagrangian (21.4.5) for a finite horizon;
* the first-order condition (21.4.6a) `u'(cₜ) = 1/(μₜ + φ)` (Miao's `lc_lagrangian_foc`), and
  `−(μₜ + φ) = P'(w)` from (21.3.12);
* consumption is nondecreasing, constant when `αₜ = 0` and rising when `αₜ > 0`.
-/

namespace LS.IncentivesInsurance

open Finset Miao.RecursiveContracts

/-- LS, (21.4.4), p. 896: the cumulative multipliers `μₜ = μ_{t−1} + αₜ`, `μ_{−1} = 0`
(Miao's `lc_cumMult`, (22.10)). -/
theorem eq_21_4_4 (α : ℕ → ℝ) :
    lc_cumMult α 0 = 0 + α 0 ∧ ∀ t, lc_cumMult α (t + 1) = lc_cumMult α t + α (t + 1) :=
  eq_22_10 α

/-- LS, (21.4.3), p. 895, over a horizon `T`: Abel's partial summation
`Σ_{t<T} βᵗ αₜ Σ_{t ≤ s < T} β^{s−t} xₛ = Σ_{s<T} βˢ μₛ xₛ`. -/
theorem eq_21_4_3_finite (β : ℝ) (α x : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range T, α t * ∑ s ∈ Ico t T, β ^ s * x s =
      ∑ s ∈ range T, β ^ s * lc_cumMult α s * x s := by
  rw [lc_triangle_swap α (fun s => β ^ s * x s) T]
  exact sum_congr rfl fun s _ => by ring

/-- LS, (21.4.3), p. 895, infinite horizon: for bounded utilities `xₜ = u(cₜ)`, nonnegative
multipliers and bounded cumulative multipliers,
`Σₜ βᵗ αₜ Σⱼ βʲ x_{t+j} = Σₜ βᵗ μₜ xₜ` (Miao's `lc_lagrangian_rewrite`). -/
theorem eq_21_4_3 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {x : ℕ → ℝ} {M : ℝ}
    (hx : ∀ t, |x t| ≤ M) (α : ℕ → ℝ) (hα : ∀ t, 0 ≤ α t) {K : ℝ}
    (hK : ∀ t, lc_cumMult α t ≤ K) :
    ∑' t, β ^ t * α t * lc_detValue β x t = ∑' s, β ^ s * lc_cumMult α s * x s :=
  lc_lagrangian_rewrite hβ0 hβ1 hx α hα hK

/-- LS, (21.4.2) and (21.4.5), pp. 895–896, over a horizon `T` along an endowment path, with
`Kₜ = u(yₜ) + βv_aut` and `xₜ = u(cₜ)`: the Lagrangian
`Σₜ βᵗ {(yₜ − cₜ) + αₜ [Σ_{s ≥ t} β^{s−t} xₛ − Kₜ]} + φ [Σₜ βᵗ xₜ − v]` equals
`Σₜ βᵗ {(yₜ − cₜ) + (μₜ + φ) xₜ − (μₜ − μ_{t−1}) Kₜ} − φv`. -/
theorem eq_21_4_5 (β φ v : ℝ) (α y c x K : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range T, β ^ t * ((y t - c t) +
        α t * (∑ s ∈ Ico t T, β ^ (s - t) * x s - K t)) +
      φ * (∑ t ∈ range T, β ^ t * x t - v) =
    ∑ t ∈ range T, β ^ t * ((y t - c t) + (lc_cumMult α t + φ) * x t - α t * K t) - φ * v := by
  have hshift : ∀ t ∈ range T, β ^ t * (α t * ∑ s ∈ Ico t T, β ^ (s - t) * x s) =
      α t * ∑ s ∈ Ico t T, β ^ s * x s := by
    intro t _
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have hts : t ≤ s := (mem_Ico.mp hs).1
    rw [show β ^ s = β ^ t * β ^ (s - t) by rw [← pow_add, Nat.add_sub_cancel' hts]]
    ring
  have h1 : ∑ t ∈ range T, β ^ t * ((y t - c t) +
      α t * (∑ s ∈ Ico t T, β ^ (s - t) * x s - K t)) =
      ∑ t ∈ range T, β ^ t * ((y t - c t) - α t * K t) +
        ∑ t ∈ range T, α t * ∑ s ∈ Ico t T, β ^ s * x s := by
    rw [← sum_congr rfl hshift, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  rw [h1, eq_21_4_3_finite, mul_sub, mul_sum]
  have h2 : ∑ t ∈ range T, β ^ t * ((y t - c t) + (lc_cumMult α t + φ) * x t - α t * K t) =
      ∑ t ∈ range T, β ^ t * ((y t - c t) - α t * K t) +
        ∑ t ∈ range T, β ^ t * lc_cumMult α t * x t + ∑ t ∈ range T, φ * (β ^ t * x t) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  rw [h2]
  ring

/-- LS, (21.4.6a), p. 896: the derivative of `(y − c) + (μₜ + φ) u(c)` in `c` is
`−1 + (μₜ + φ) u'(c)`, so the first-order condition is `u'(cₜ) = 1/(μₜ + φ)`
(Miao's `lc_lagrangian_foc`). -/
theorem eq_21_4_6a {u : ℝ → ℝ} {c du : ℝ} (hu : HasDerivAt u du c) (y m : ℝ) (hm : m ≠ 0) :
    HasDerivAt (fun c' => y - c' + m * u c') (-1 + m * du) c ∧
      (-1 + m * du = 0 ↔ du = 1 / m) :=
  lc_lagrangian_foc hu y m hm

/-- LS, p. 896: "`−(μₜ + φ)` equals `P'(w)`": (21.4.6a) together with (21.3.12)
`u'(c) = −P'(w)⁻¹` gives `P'(w) = −(μₜ + φ)`. -/
theorem lg_multiplier_eq_deriv {du dPw m : ℝ} (hm : m ≠ 0) (h6 : du = 1 / m)
    (h12 : du = -dPw⁻¹) : dPw = -m := by
  rw [h6] at h12
  have hd : dPw ≠ 0 := by
    rintro rfl
    rw [inv_zero, neg_zero, one_div] at h12
    exact hm (inv_eq_zero.mp h12)
  field_simp at h12
  linarith

/-- LS, pp. 896–897: since `αₜ ≥ 0`, `μₜ` is nondecreasing; with `u'(cₜ) = 1/(μₜ + φ)` and `u'`
strictly decreasing, consumption is nondecreasing, constant when `αₜ = 0` (the participation
constraint is slack) and strictly rising when `αₜ > 0`. -/
theorem lg_consumption_path {α c : ℕ → ℝ} {φ : ℝ} {du : ℝ → ℝ} {D : Set ℝ}
    (hdu : StrictAntiOn du D) (hcD : ∀ t, c t ∈ D) (hα : ∀ t, 0 ≤ α t) (hφ : 0 < φ)
    (hfoc : ∀ t, du (c t) = 1 / (lc_cumMult α t + φ)) (t : ℕ) :
    c t ≤ c (t + 1) ∧ (α (t + 1) = 0 → c (t + 1) = c t) ∧
      (0 < α (t + 1) → c t < c (t + 1)) := by
  have hμ : ∀ s, 0 ≤ lc_cumMult α s := fun s => sum_nonneg fun i _ => hα i
  have hstep := (eq_22_10 α).2 t
  have hpos : ∀ s, 0 < lc_cumMult α s + φ := fun s => by linarith [hμ s]
  have key : ∀ {a b : ℝ}, 0 < a → a < b → 1 / b < 1 / a := fun ha hab =>
    one_div_lt_one_div_of_lt ha hab
  have hlt : 0 < α (t + 1) → c t < c (t + 1) := by
    intro h
    have h1 := key (hpos t) (show lc_cumMult α t + φ < lc_cumMult α (t + 1) + φ by
      rw [hstep]; linarith)
    rw [← hfoc, ← hfoc] at h1
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with h' | h'
    · exact absurd (hdu (hcD _) (hcD _) h') (not_lt.mpr h1.le)
    · rw [h'] at h1; exact lt_irrefl _ h1
  have heq : α (t + 1) = 0 → c (t + 1) = c t := by
    intro h
    have : du (c (t + 1)) = du (c t) := by rw [hfoc, hfoc, hstep, h, add_zero]
    exact hdu.injOn (hcD _) (hcD _) this
  refine ⟨?_, heq, hlt⟩
  rcases (hα (t + 1)).lt_or_eq with h | h
  · exact (hlt h).le
  · exact (heq h.symm).ge

end LS.IncentivesInsurance
