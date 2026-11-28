/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCredibleGovernmentI.OnePeriod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field

/-!
# The taxation example

LS, §24.3.1, pp. 1016–1018. Households value leisure `ℓ`, private consumption `c` and government
spending `g` by `U = ℓ + log(α + c) + log(α + g)` with `α ∈ (0, 1/2)`, the resource constraint is
`c + g = 1 − ℓ`, and the government finances `g` by a flat tax `τ` on labour income. In the
notation of §24.2: `ξ = ℓ`, `x` the average leisure, `y = τ`, and
`u(ξ, x, y) = ξ + log(α + (1 − y)(1 − ξ)) + log(α + y(1 − x))` (`tax_u`).

* `tax_household`: the household's leisure rule is `ℓ(τ) = α/(1 − τ)` for `τ ∈ [0, 1 − α]` and
  `ℓ(τ) = 1` for `τ > 1 − α`, the unique maximiser on `[0, 1]`. Here
  `ℓ(τ) = α / max(1 − τ, α)` (`tax_ell`), which is that rule and is continuous.
* `tax_CE_iff`: competitive equilibria are the pairs `x = ℓ(τ)`, i.e. `h = f = ℓ`.
* `tax_Wc_interior`, `tax_Wc_corner`: competitive welfare
  `W^c(τ) = α/(1 − τ) + log(α + (1 − 2α)τ − τ²)` on `[0, 1 − α]` and `1 + 2 log α` above.
* `tax_best_response`: for `ℓ < 1` the government's best response is `τ = 1/2`, uniquely; for
  `ℓ = 1` every `τ` is a best response (the map `H` of p. 1018).
* `tax_nash_iff`: the Nash equilibria are `τ = 1/2` and every `τ ∈ [1 − α, 1]` (no work,
  `c = g = 0`); `tax_nash_production`: the only one with production is `τ = 1/2`, with welfare
  `W^c(1/2) = 2α − 2 log 2`.
* `tax_dictatorial`: the dictatorial outcome is `ℓ = 0`, `c = g = 1/2`, `W^d = 2 log(α + 1/2)`.
* `tax_ramsey_exists`, `tax_ramsey_lt_half`: a Ramsey tax rate exists, and every Ramsey tax rate
  lies in `(0, 1/2)`, where `c`, `g` and `1 − ℓ` are positive (`tax_ramsey_allocation`); the
  government would reset the Ramsey tax to `1/2` once labour supply is set
  (`tax_time_inconsistency`).
-/

namespace LS.CredibleGovernmentI

/-- The household's utility `u(ξ, x, y) = ξ + log(α + (1 − y)(1 − ξ)) + log(α + y(1 − x))` of
the taxation example (LS, p. 1018). -/
noncomputable def tax_u (α ξ x y : ℝ) : ℝ :=
  ξ + Real.log (α + (1 - y) * (1 - ξ)) + Real.log (α + y * (1 - x))

/-- The government's one-period return `r(x, y) = u(x, x, y)`. -/
noncomputable def tax_r (α x y : ℝ) : ℝ := tax_u α x x y

/-- The leisure rule `ℓ(τ) = α / max(1 − τ, α)`: `α/(1 − τ)` for `τ ≤ 1 − α`, `1` above
(LS, p. 1017). -/
noncomputable def tax_ell (α τ : ℝ) : ℝ := α / max (1 - τ) α

/-- Competitive welfare `W^c(τ) = r(ℓ(τ), τ)` (LS, p. 1017). -/
noncomputable def tax_Wc (α τ : ℝ) : ℝ := tax_r α (tax_ell α τ) τ

theorem tax_log_sub_le {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    Real.log z - Real.log w ≤ (z - w) / w := by
  rw [← Real.log_div hz.ne' hw.ne']
  have := Real.log_le_sub_one_of_pos (div_pos hz hw)
  have e : z / w - 1 = (z - w) / w := by field_simp
  linarith

theorem tax_log_sub_lt {z w : ℝ} (hz : 0 < z) (hw : 0 < w) (hzw : z ≠ w) :
    Real.log z - Real.log w < (z - w) / w := by
  rw [← Real.log_div hz.ne' hw.ne']
  have h1 : z / w ≠ 1 := fun h => hzw ((div_eq_one_iff_eq hw.ne').1 h)
  have := Real.log_lt_sub_one_of_pos (div_pos hz hw) h1
  have e : z / w - 1 = (z - w) / w := by field_simp
  linarith

/-- LS, p. 1017: `ℓ(τ) = α/(1 − τ)` for `τ ∈ [0, 1 − α]`. -/
theorem tax_ell_interior {α τ : ℝ} (hτ : τ ≤ 1 - α) : tax_ell α τ = α / (1 - τ) := by
  unfold tax_ell
  rw [max_eq_left (by linarith)]

/-- LS, p. 1017: `ℓ(τ) = 1` for `τ ≥ 1 − α`. -/
theorem tax_ell_corner {α τ : ℝ} (hα : 0 < α) (hτ : 1 - α ≤ τ) : tax_ell α τ = 1 := by
  unfold tax_ell
  rw [max_eq_right (by linarith)]
  exact div_self hα.ne'

theorem tax_ell_nonneg {α : ℝ} (hα : 0 < α) (τ : ℝ) : 0 ≤ tax_ell α τ :=
  div_nonneg hα.le (hα.le.trans (le_max_right _ _))

theorem tax_ell_le_one {α : ℝ} (hα : 0 < α) (τ : ℝ) : tax_ell α τ ≤ 1 :=
  (div_le_one (hα.trans_le (le_max_right _ _))).2 (le_max_right _ _)

/-- `ℓ(τ) < 1` exactly for `τ < 1 − α`: then the household works. -/
theorem tax_ell_lt_one {α τ : ℝ} (hα : 0 < α) (hτ : τ < 1 - α) : tax_ell α τ < 1 := by
  rw [tax_ell_interior hτ.le, div_lt_one (by linarith)]
  linarith

theorem tax_ell_continuous {α : ℝ} (hα : 0 < α) : Continuous (tax_ell α) :=
  continuous_const.div ((continuous_const.sub continuous_id).max continuous_const)
    (fun _ => (hα.trans_le (le_max_right _ _)).ne')

/-- **The household's leisure rule** (LS, p. 1017). For `τ ∈ [0, 1]`, `ℓ(τ)` maximises
`u(ξ, x, τ)` over `ξ ∈ [0, 1]`, uniquely. -/
theorem tax_household {α τ x ξ : ℝ} (hα : 0 < α) (hτ1 : τ ≤ 1) (hξ1 : ξ ≤ 1) :
    tax_u α ξ x τ ≤ tax_u α (tax_ell α τ) x τ ∧
      (ξ ≠ tax_ell α τ → tax_u α ξ x τ < tax_u α (tax_ell α τ) x τ) := by
  unfold tax_u
  have hz : 0 < α + (1 - τ) * (1 - ξ) := by nlinarith
  rcases le_or_gt τ (1 - α) with hτ | hτ
  · rw [tax_ell_interior hτ]
    have hk : α ≤ 1 - τ := by linarith
    have hk0 : 0 < 1 - τ := by linarith
    have hw : α + (1 - τ) * (1 - α / (1 - τ)) = 1 - τ := by field_simp; ring
    rw [hw]
    have e : ((α + (1 - τ) * (1 - ξ)) - (1 - τ)) / (1 - τ) = α / (1 - τ) - ξ := by
      field_simp; ring
    refine ⟨?_, fun hne => ?_⟩
    · have := tax_log_sub_le hz hk0
      rw [e] at this
      linarith
    · have hzw : α + (1 - τ) * (1 - ξ) ≠ 1 - τ := by
        intro h
        apply hne
        field_simp
        linarith
      have := tax_log_sub_lt hz hk0 hzw
      rw [e] at this
      linarith
  · rw [tax_ell_corner hα hτ.le]
    have hw : α + (1 - τ) * (1 - 1) = α := by ring
    rw [hw]
    have hb : (1 - τ) * (1 - ξ) / α ≤ 1 - ξ := by
      rw [div_le_iff₀ hα]
      nlinarith
    have hl := tax_log_sub_le hz hα
    have e : (α + (1 - τ) * (1 - ξ) - α) / α = (1 - τ) * (1 - ξ) / α := by ring
    rw [e] at hl
    refine ⟨by linarith, fun hne => ?_⟩
    have hξ1' : ξ < 1 := lt_of_le_of_ne hξ1 hne
    have hb' : (1 - τ) * (1 - ξ) / α < 1 - ξ := by
      rw [div_lt_iff₀ hα]
      nlinarith
    linarith

/-- LS, p. 1017–1018: the competitive equilibria of the taxation example are the pairs
`x = ℓ(τ)` (so `f(x, y) = h(y) = ℓ(y)`). -/
theorem tax_CE_iff {α τ x : ℝ} (hα : 0 < α) (hτ1 : τ ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∀ ξ, 0 ≤ ξ → ξ ≤ 1 → tax_u α ξ x τ ≤ tax_u α x x τ) ↔ x = tax_ell α τ := by
  constructor
  · intro h
    by_contra hne
    have h1 := (tax_household (x := x) hα hτ1 hx1).2 hne
    have h2 := h (tax_ell α τ) (tax_ell_nonneg hα τ) (tax_ell_le_one hα τ)
    linarith
  · rintro rfl ξ hξ0 hξ1
    exact (tax_household hα hτ1 hξ1).1

/-- LS, p. 1017: `W^c(τ) = α/(1 − τ) + log(α + (1 − 2α)τ − τ²)` for `τ ∈ [0, 1 − α]`. -/
theorem tax_Wc_interior {α τ : ℝ} (hα : 0 < α) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 - α) :
    tax_Wc α τ = α / (1 - τ) + Real.log (α + (1 - 2 * α) * τ - τ ^ 2) := by
  unfold tax_Wc tax_r tax_u
  rw [tax_ell_interior hτ]
  have hk0 : 0 < 1 - τ := by linarith
  have h1 : α + (1 - τ) * (1 - α / (1 - τ)) = 1 - τ := by field_simp; ring
  have h2 : α + τ * (1 - α / (1 - τ)) = (α + (1 - 2 * α) * τ - τ ^ 2) / (1 - τ) := by
    field_simp; ring
  have hq : 0 < α + (1 - 2 * α) * τ - τ ^ 2 := by nlinarith
  rw [h1, h2, Real.log_div hq.ne' hk0.ne']
  ring

/-- LS, p. 1017: `W^c(τ) = 1 + 2 log α` for `τ ∈ [1 − α, 1]` (no work, `c = g = 0`). -/
theorem tax_Wc_corner {α τ : ℝ} (hα : 0 < α) (hτ : 1 - α ≤ τ) :
    tax_Wc α τ = 1 + 2 * Real.log α := by
  unfold tax_Wc tax_r tax_u
  rw [tax_ell_corner hα hτ]
  simp only [sub_self, mul_zero, add_zero]
  ring

/-- **The government's best response** (LS, pp. 1017–1018). For `ℓ ∈ [0, 1)` the tax `τ = 1/2`
maximises `r(ℓ, τ)` over `τ ∈ [0, 1]`, uniquely; for `ℓ = 1` the return does not depend on `τ`.
-/
theorem tax_best_response {α ℓ : ℝ} (hα : 0 < α) :
    (ℓ < 1 → ∀ τ, 0 ≤ τ → τ ≤ 1 →
      tax_r α ℓ τ ≤ tax_r α ℓ (1 / 2) ∧ (τ ≠ 1 / 2 → tax_r α ℓ τ < tax_r α ℓ (1 / 2))) ∧
      (∀ τ, tax_r α 1 τ = 1 + 2 * Real.log α) := by
  refine ⟨fun hℓ τ hτ0 hτ1 => ?_, fun τ => ?_⟩
  · unfold tax_r tax_u
    set k := 1 - ℓ with hk
    have hk0 : 0 < k := by linarith
    have ha : 0 < α + (1 - τ) * k := by nlinarith
    have hb : 0 < α + τ * k := by nlinarith
    have hm : 0 < α + (1 - 1 / 2) * k := by nlinarith
    have hm' : 0 < α + 1 / 2 * k := by nlinarith
    have e1 : Real.log (α + (1 - τ) * k) + Real.log (α + τ * k) =
        Real.log ((α + (1 - τ) * k) * (α + τ * k)) := (Real.log_mul ha.ne' hb.ne').symm
    have e2 : Real.log (α + (1 - 1 / 2) * k) + Real.log (α + 1 / 2 * k) =
        Real.log ((α + (1 - 1 / 2) * k) * (α + 1 / 2 * k)) := (Real.log_mul hm.ne' hm'.ne').symm
    have hprod : (α + (1 - τ) * k) * (α + τ * k) ≤ (α + (1 - 1 / 2) * k) * (α + 1 / 2 * k) := by
      nlinarith [sq_nonneg (τ - 1 / 2), mul_pos hk0 hk0]
    refine ⟨?_, fun hne => ?_⟩
    · have := Real.log_le_log (mul_pos ha hb) hprod
      linarith
    · have hsq : 0 < (τ - 1 / 2) ^ 2 := by
        have : τ - 1 / 2 ≠ 0 := sub_ne_zero.2 hne
        positivity
      have hprod' : (α + (1 - τ) * k) * (α + τ * k) <
          (α + (1 - 1 / 2) * k) * (α + 1 / 2 * k) := by
        nlinarith [mul_pos hk0 hk0, mul_pos (mul_pos hk0 hk0) hsq]
      have := Real.log_lt_log (mul_pos ha hb) hprod'
      linarith
  · unfold tax_r tax_u
    simp only [sub_self, mul_zero, add_zero]
    ring

/-- A Nash equilibrium of the taxation example (Definition 5 with `X = Y = [0, 1]`): `x = ℓ` is
a competitive equilibrium given `τ` and `τ` maximises `r(x, ·)` on `[0, 1]`. -/
def tax_IsNash (α x τ : ℝ) : Prop :=
  (0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ τ ∧ τ ≤ 1 ∧ ∀ ξ, 0 ≤ ξ → ξ ≤ 1 → tax_u α ξ x τ ≤ tax_u α x x τ) ∧
    ∀ η, 0 ≤ η → η ≤ 1 → tax_r α x η ≤ tax_r α x τ

/-- **Nash equilibria of the taxation example** (LS, p. 1017). `(x, τ)` is a Nash equilibrium
iff `x = ℓ(τ)` and either `τ = 1/2` or `τ ∈ [1 − α, 1]` (the continuum of no-work equilibria). -/
theorem tax_nash_iff {α x τ : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    tax_IsNash α x τ ↔ 0 ≤ τ ∧ τ ≤ 1 ∧ x = tax_ell α τ ∧ (τ = 1 / 2 ∨ 1 - α ≤ τ) := by
  constructor
  · rintro ⟨⟨hx0, hx1, hτ0, hτ1, hCE⟩, hbr⟩
    have hx : x = tax_ell α τ := (tax_CE_iff hα hτ1 hx0 hx1).1 hCE
    refine ⟨hτ0, hτ1, hx, ?_⟩
    rcases le_or_gt (1 - α) τ with h | h
    · exact Or.inr h
    · left
      by_contra hne
      have hℓ : x < 1 := hx ▸ tax_ell_lt_one hα h
      have := ((tax_best_response hα).1 hℓ τ hτ0 hτ1).2 hne
      have := hbr (1 / 2) (by norm_num) (by norm_num)
      linarith
  · rintro ⟨hτ0, hτ1, rfl, hτ⟩
    have hx0 := tax_ell_nonneg hα τ
    have hx1 := tax_ell_le_one hα τ
    refine ⟨⟨hx0, hx1, hτ0, hτ1, (tax_CE_iff hα hτ1 hx0 hx1).2 rfl⟩, fun η hη0 hη1 => ?_⟩
    rcases hτ with rfl | hτ
    · have hℓ : tax_ell α (1 / 2) < 1 := tax_ell_lt_one hα (by linarith)
      exact ((tax_best_response hα).1 hℓ η hη0 hη1).1
    · rw [tax_ell_corner hα hτ, (tax_best_response (ℓ := 1) hα).2,
        (tax_best_response (ℓ := 1) hα).2]

/-- LS, p. 1017: the only Nash equilibrium with production (`ℓ < 1`) is `τ = 1/2`, with
`ℓ = 2α`, `c = g = 1/2 − α` and welfare `W^c(1/2) = 2α − 2 log 2`; in the others `ℓ = 1` and
`c = g = 0`. -/
theorem tax_nash_production {α x τ : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hN : tax_IsNash α x τ) :
    (x < 1 ↔ τ = 1 / 2) ∧ (τ = 1 / 2 → x = 2 * α ∧ (1 - τ) * (1 - x) = 1 / 2 - α ∧
      τ * (1 - x) = 1 / 2 - α ∧ tax_Wc α τ = 2 * α - 2 * Real.log 2) ∧
      (x = 1 → (1 - τ) * (1 - x) = 0 ∧ τ * (1 - x) = 0) := by
  obtain ⟨hτ0, hτ1, rfl, hτ⟩ := (tax_nash_iff hα hα2).1 hN
  have hhalf : tax_ell α (1 / 2) = 2 * α := by
    rw [tax_ell_interior (by linarith)]; ring
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ⟨by rw [h]; ring, by rw [h]; ring⟩⟩
  · rcases hτ with h' | h'
    · exact h'
    · rw [tax_ell_corner hα h'] at h; exact absurd h (lt_irrefl 1)
  · rw [h, hhalf]; linarith
  · subst h
    refine ⟨hhalf, by rw [hhalf]; ring, by rw [hhalf]; ring, ?_⟩
    rw [tax_Wc_interior hα (by norm_num) (by linarith)]
    have e : α + (1 - 2 * α) * (1 / 2) - (1 / 2) ^ 2 = (2 ^ 2)⁻¹ := by ring
    rw [e, Real.log_inv, Real.log_pow]
    push_cast
    ring

/-- **The dictatorial outcome** (LS, p. 1017). Subject only to `c + g = 1 − ℓ`, `c, g ≥ 0`,
`ℓ ∈ [0, 1]`, welfare is at most `W^d = 2 log(α + 1/2)`, attained at `ℓ = 0`, `c = g = 1/2`. -/
theorem tax_dictatorial {α ℓ c g : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (hℓ0 : 0 ≤ ℓ)
    (hℓ1 : ℓ ≤ 1) (hc : 0 ≤ c) (hg : 0 ≤ g) (hres : c + g = 1 - ℓ) :
    ℓ + Real.log (α + c) + Real.log (α + g) ≤ 2 * Real.log (α + 1 / 2) ∧
      (0 : ℝ) + Real.log (α + 1 / 2) + Real.log (α + 1 / 2) = 2 * Real.log (α + 1 / 2) := by
  refine ⟨?_, by ring⟩
  have hac : 0 < α + c := by linarith
  have hag : 0 < α + g := by linarith
  set m := α + (1 - ℓ) / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have hprod : (α + c) * (α + g) ≤ m * m := by
    rw [hm]; nlinarith [sq_nonneg (c - g)]
  have h1 : Real.log (α + c) + Real.log (α + g) ≤ 2 * Real.log m := by
    rw [← Real.log_mul hac.ne' hag.ne', two_mul, ← Real.log_mul hm0.ne' hm0.ne']
    exact Real.log_le_log (mul_pos hac hag) hprod
  have hd0 : 0 < α + 1 / 2 := by linarith
  have h2 := tax_log_sub_le hm0 hd0
  have h3 : (m - (α + 1 / 2)) / (α + 1 / 2) = -(ℓ / 2) / (α + 1 / 2) := by rw [hm]; ring
  rw [h3] at h2
  have h4 : ℓ ≤ ℓ / (α + 1 / 2) := by
    rw [le_div_iff₀ hd0]; nlinarith
  have h5 : -(ℓ / 2) / (α + 1 / 2) = -(ℓ / (α + 1 / 2)) / 2 := by ring
  rw [h5] at h2
  linarith

/-- `r(ℓ, 1/2) = ℓ + 2 log(α + (1 − ℓ)/2)` is decreasing in `ℓ` on `[0, 1]` (used for the worst
one-period value in §24.14.4). -/
theorem tax_r_half_antitone {α ℓ₁ ℓ₂ : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (h0 : 0 ≤ ℓ₁)
    (h12 : ℓ₁ ≤ ℓ₂) (h1 : ℓ₂ ≤ 1) : tax_r α ℓ₂ (1 / 2) ≤ tax_r α ℓ₁ (1 / 2) := by
  have e : ∀ ℓ, tax_r α ℓ (1 / 2) = ℓ + 2 * Real.log (α + (1 - ℓ) / 2) := fun ℓ => by
    unfold tax_r tax_u
    have : (1 - 1 / 2) * (1 - ℓ) = 1 / 2 * (1 - ℓ) := by ring
    rw [this, show 1 / 2 * (1 - ℓ) = (1 - ℓ) / 2 by ring]
    ring
  rw [e, e]
  have hm1 : 0 < α + (1 - ℓ₁) / 2 := by linarith
  have hm2 : 0 < α + (1 - ℓ₂) / 2 := by linarith
  have hl := tax_log_sub_le hm2 hm1
  have h3 : (α + (1 - ℓ₂) / 2 - (α + (1 - ℓ₁) / 2)) / (α + (1 - ℓ₁) / 2) =
      -((ℓ₂ - ℓ₁) / (2 * α + (1 - ℓ₁))) := by field_simp; ring
  rw [h3] at hl
  have h4 : ℓ₂ - ℓ₁ ≤ 2 * ((ℓ₂ - ℓ₁) / (2 * α + (1 - ℓ₁))) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]; nlinarith
  linarith

/-- For `τ ≥ 1/2`, `W^c(τ) ≤ W^c(1/2)`. -/
theorem tax_Wc_le_half {α τ : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (hτ0 : 1 / 2 ≤ τ) :
    tax_Wc α τ ≤ tax_Wc α (1 / 2) := by
  have hint : ∀ t, 1 / 2 ≤ t → t ≤ 1 - α → tax_Wc α t ≤ tax_Wc α (1 / 2) := by
    intro t ht0 ht1
    rw [tax_Wc_interior hα (by linarith) ht1, tax_Wc_interior hα (by norm_num) (by linarith)]
    have e : α + (1 - 2 * α) * (1 / 2) - (1 / 2) ^ 2 = 1 / 4 := by ring
    rw [e]
    set q := α + (1 - 2 * α) * t - t ^ 2 with hq
    have hq0 : 0 < q := by rw [hq]; nlinarith
    have hl := tax_log_sub_le hq0 (by norm_num : (0 : ℝ) < 1 / 4)
    set s := 1 - t with hs
    have hs0 : α ≤ s := by rw [hs]; linarith
    have hs1 : s ≤ 1 / 2 := by rw [hs]; linarith
    have hspos : 0 < s := by linarith
    have hpoly : α / s - 2 * α + (q - 1 / 4) / (1 / 4) ≤ 0 := by
      have hQ : 0 ≤ -2 * s ^ 2 + (1 + 4 * α) * s - α := by
        nlinarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs1)]
      have hp : α - 2 * α * s + 4 * (q - 1 / 4) * s ≤ 0 := by
        have hqs : q = s * (1 + 2 * α - s) - α := by rw [hq, hs]; ring
        rw [hqs]
        nlinarith [mul_nonneg (sub_nonneg.2 hs1) hQ]
      have : α / s - 2 * α + (q - 1 / 4) / (1 / 4) =
          (α - 2 * α * s + 4 * (q - 1 / 4) * s) / s := by field_simp
      rw [this]
      exact div_nonpos_of_nonpos_of_nonneg hp hspos.le
    have e2 : α / (1 - 1 / 2) = 2 * α := by ring
    rw [e2]
    linarith
  rcases le_or_gt τ (1 - α) with h | h
  · exact hint τ hτ0 h
  · rw [tax_Wc_corner hα h.le, ← tax_Wc_corner hα (le_refl (1 - α))]
    exact hint (1 - α) (by linarith) le_rfl

/-- `W^c(1/2 − α) > W^c(1/2)`. -/
theorem tax_Wc_half_lt {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    tax_Wc α (1 / 2) < tax_Wc α (1 / 2 - α) := by
  rw [tax_Wc_interior hα (by norm_num) (by linarith),
    tax_Wc_interior hα (by linarith) (by linarith)]
  have e1 : α + (1 - 2 * α) * (1 / 2) - (1 / 2) ^ 2 = 1 / 4 := by ring
  have e2 : α + (1 - 2 * α) * (1 / 2 - α) - (1 / 2 - α) ^ 2 = (1 + 4 * α ^ 2) / 4 := by ring
  rw [e1, e2]
  have hp : (0 : ℝ) < (1 + 4 * α ^ 2) / 4 := by positivity
  have hl := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + 4 * α ^ 2)
  have e3 : Real.log ((1 + 4 * α ^ 2) / 4) = Real.log (1 + 4 * α ^ 2) + Real.log (1 / 4) := by
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by norm_num)]
  rw [e3]
  have e4 : 1 - (1 + 4 * α ^ 2)⁻¹ = 4 * α ^ 2 / (1 + 4 * α ^ 2) := by field_simp; ring
  rw [e4] at hl
  have e5 : α / (1 - (1 / 2 - α)) = 2 * α / (1 + 2 * α) := by
    rw [show (1 : ℝ) - (1 / 2 - α) = (1 + 2 * α) / 2 by ring, div_div_eq_mul_div]; ring
  have e6 : α / (1 - 1 / 2) = 2 * α := by ring
  rw [e5, e6]
  have h7 : 2 * α - 2 * α / (1 + 2 * α) < 4 * α ^ 2 / (1 + 4 * α ^ 2) := by
    have e7 : 2 * α - 2 * α / (1 + 2 * α) = 4 * α ^ 2 / (1 + 2 * α) := by field_simp; ring
    rw [e7]
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    nlinarith
  linarith

/-- `W^c(0) < W^c(1 − 2α)`: a small positive tax beats no tax. -/
theorem tax_Wc_zero_lt {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    tax_Wc α 0 < tax_Wc α (1 - 2 * α) := by
  rw [tax_Wc_interior hα le_rfl (by linarith), tax_Wc_interior hα (by linarith) (by linarith)]
  have e1 : α + (1 - 2 * α) * 0 - 0 ^ 2 = α := by ring
  have e2 : α + (1 - 2 * α) * (1 - 2 * α) - (1 - 2 * α) ^ 2 = α := by ring
  have e3 : α / (1 - (1 - 2 * α)) = 1 / 2 := by field_simp; ring
  rw [e1, e2, e3, sub_zero, div_one]
  linarith

/-- `W^c` is continuous on `[0, 1]`. -/
theorem tax_Wc_continuousOn {α : ℝ} (hα : 0 < α) : ContinuousOn (tax_Wc α) (Set.Icc 0 1) := by
  have hℓ := tax_ell_continuous hα
  unfold tax_Wc tax_r tax_u
  refine ((hℓ.continuousOn).add ?_).add ?_
  · refine ContinuousOn.log (by fun_prop) fun τ hτ => ?_
    have := tax_ell_le_one hα τ
    nlinarith [hτ.1, hτ.2]
  · refine ContinuousOn.log (by fun_prop) fun τ hτ => ?_
    have := tax_ell_le_one hα τ
    nlinarith [hτ.1, hτ.2]

/-- **Definitions 3–4 for the taxation example** (LS, p. 1017): a Ramsey tax rate, maximising
`W^c` on `[0, 1]`, exists. -/
theorem tax_ramsey_exists {α : ℝ} (hα : 0 < α) :
    ∃ τR ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1, tax_Wc α τ ≤ tax_Wc α τR := by
  obtain ⟨τR, hτR, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one) (tax_Wc_continuousOn hα)
  exact ⟨τR, hτR, fun τ hτ => hmax hτ⟩

/-- **The Ramsey tax rate** (LS, p. 1017): "because `α ∈ (0, .5)`, the Ramsey plan sets
`τ < .5`". Every maximiser of `W^c` on `[0, 1]` lies in `(0, 1/2)`. -/
theorem tax_ramsey_lt_half {α τR : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hτR : τR ∈ Set.Icc (0 : ℝ) 1) (hmax : ∀ τ ∈ Set.Icc (0 : ℝ) 1, tax_Wc α τ ≤ tax_Wc α τR) :
    0 < τR ∧ τR < 1 / 2 := by
  constructor
  · rcases hτR.1.lt_or_eq with h | h
    · exact h
    · have := hmax (1 - 2 * α) ⟨by linarith, by linarith⟩
      rw [← h] at this
      linarith [tax_Wc_zero_lt hα hα2]
  · by_contra hge
    push Not at hge
    have h1 := tax_Wc_le_half hα hα2 hge
    have h2 := hmax (1 / 2 - α) ⟨by linarith, by linarith⟩
    linarith [tax_Wc_half_lt hα hα2]

/-- LS, p. 1017: at a tax rate `τ ∈ (0, 1/2)` (in particular the Ramsey rate) `c`, `g` and
`1 − ℓ` are positive. -/
theorem tax_ramsey_allocation {α τ : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (h0 : 0 < τ)
    (h1 : τ < 1 / 2) :
    0 < 1 - tax_ell α τ ∧ 0 < (1 - τ) * (1 - tax_ell α τ) ∧ 0 < τ * (1 - tax_ell α τ) := by
  have hℓ : 0 < 1 - tax_ell α τ := by linarith [tax_ell_lt_one hα (by linarith : τ < 1 - α)]
  exact ⟨hℓ, mul_pos (by linarith) hℓ, mul_pos h0 hℓ⟩

/-- LS, pp. 1017–1018, the time inconsistency problem: once households have set the Ramsey
labour supply `ℓ(τ^R)`, the government gains by resetting the tax to `1/2`. -/
theorem tax_time_inconsistency {α τR : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hτR : τR ∈ Set.Icc (0 : ℝ) 1) (hmax : ∀ τ ∈ Set.Icc (0 : ℝ) 1, tax_Wc α τ ≤ tax_Wc α τR) :
    tax_r α (tax_ell α τR) τR < tax_r α (tax_ell α τR) (1 / 2) := by
  obtain ⟨h0, h1⟩ := tax_ramsey_lt_half hα hα2 hτR hmax
  exact ((tax_best_response hα).1 (tax_ell_lt_one hα (by linarith))
    τR hτR.1 hτR.2).2 h1.ne

end LS.CredibleGovernmentI
