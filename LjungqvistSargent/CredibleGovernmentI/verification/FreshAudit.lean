import DynamicGames.CGOnePeriod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import DynamicGames.CGBestWorst
import DynamicGames.CGValueSet
import DynamicGames.CGStokeyExample
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The one-period economy

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §24.2 and §24.3.2,
pp. 1013–1020.

The general objects are those of Miao's §21.4.1 (the dependency `DynamicGames`, module
`CGOnePeriod`): the set of competitive equilibria `cg_CE u`, Ramsey plans `cg_IsRamsey` and
Nash equilibria `cg_IsNash`, with the government's one-period return `r(x, y) = u(x, x, y)`.
Proved here in LS's phrasing:

* Definitions 1–2 (`definition_24_1`, `definition_24_2`): with a unique household maximiser
  `f(x, y)`, `x = f(x, y)` iff `(x, y)` is a competitive equilibrium; with a competitive
  response `h` that is the unique one, `C = {(x, y) | x = h(y)}`.
* Definitions 3–4 (`definition_24_3`): the Ramsey problem `max_y u(h(y), h(y), y)` is the
  problem `max_{(x, y) ∈ C} u(x, x, y)`.
* Definition 5 (`definition_24_5`): with a best response `H`, a Nash equilibrium is a pair
  in `C` with `y = H(x)`.
* `op_vN_le_vR` (p. 1016): `v^N ≤ v^R`; `op_dictatorial_ge_ramsey` (p. 1015): the dictatorial
  outcome is at least as good as the Ramsey outcome.
* Table 24.3.1 (§24.3.2): with LS's off-diagonal payoffs (`0` when `ξ ≠ x_i`, `i = j`, and
  `20` when `i ≠ j`) the competitive equilibria are exactly the starred pairs
  (`table_24_3_1_CE`); the Ramsey outcome is `(x_H, y_H)`, the unique Nash equilibrium is
  `(x_L, y_L)`, and the dictatorial outcome `(x_H, y_L)` is not competitive (`table_24_3_1`).
  Actions are `Fin 2` with `0, 1 = L, H`.
-/

namespace LS.CredibleGovernmentI

open Miao.DynamicGames

variable {X Y : Type*}

/-- **Definition 1** (LS, p. 1014). If `f(x, y)` is the unique maximiser of `u(·, x, y)`, then
`x` is a competitive equilibrium given `y` (`x = f(x, y)`) iff `u(x, x, y) = max_ξ u(ξ, x, y)`,
i.e. `(x, y) ∈ C`. -/
theorem definition_24_1 (u : X → X → Y → ℝ) (f : X → Y → X)
    (hf : ∀ x y ξ, u ξ x y ≤ u (f x y) x y)
    (huniq : ∀ x y ξ, (∀ ξ', u ξ' x y ≤ u ξ x y) → ξ = f x y) (x : X) (y : Y) :
    x = f x y ↔ (x, y) ∈ cg_CE u := by
  constructor
  · intro h ξ
    have := hf x y ξ
    rw [← h] at this
    exact this
  · intro h
    exact huniq x y x h

/-- **Definition 2** (LS, p. 1014). If `h(y)` is the unique competitive equilibrium given `y`,
then `C = {(x, y) | u(x, x, y) = max_ξ u(ξ, x, y)} = {(x, y) | x = h(y)}`. -/
theorem definition_24_2 (u : X → X → Y → ℝ) (h : Y → X) (hC : ∀ y, (h y, y) ∈ cg_CE u)
    (huniq : ∀ x y, (x, y) ∈ cg_CE u → x = h y) :
    cg_CE u = {q | q.1 = h q.2} := by
  ext ⟨x, y⟩
  constructor
  · exact huniq x y
  · intro hx
    have hx' : x = h y := hx
    rw [hx']
    exact hC y

/-- **Definitions 3–4** (LS, p. 1014). With `C` the graph of `h`, `(h(y^R), y^R)` is a Ramsey
outcome (a maximiser of `u(x, x, y)` over `C`) iff `y^R` solves `max_y u(h(y), h(y), y)`. -/
theorem definition_24_3 (r : X → Y → ℝ) (h : Y → X) (yR : Y) :
    cg_IsRamsey {q | q.1 = h q.2} r (h yR) yR ↔ ∀ y, r (h y) y ≤ r (h yR) yR := by
  constructor
  · rintro ⟨-, hmax⟩ y
    exact hmax (h y, y) rfl
  · intro hmax
    refine ⟨rfl, ?_⟩
    rintro ⟨x, y⟩ (hx : x = h y)
    rw [hx]
    exact hmax y

/-- **Definition 5** (LS, p. 1015) and p. 1016. If `H(x)` is the unique maximiser of
`u(x, x, ·)` (the government's best response), then `(x, y)` is a Nash equilibrium iff
`(x, y) ∈ C` and `y = H(x)`. -/
theorem definition_24_5 (C : Set (X × Y)) (r : X → Y → ℝ) (H : X → Y)
    (hH : ∀ x η, r x η ≤ r x (H x)) (huniq : ∀ x y, (∀ η, r x η ≤ r x y) → y = H x)
    (x : X) (y : Y) : cg_IsNash C r x y ↔ (x, y) ∈ C ∧ y = H x := by
  constructor
  · rintro ⟨hC, hmax⟩
    exact ⟨hC, huniq x y hmax⟩
  · rintro ⟨hC, rfl⟩
    exact ⟨hC, hH x⟩

/-- LS, p. 1016: `v^N = r(x^N, y^N) ≤ max_{(x, y) ∈ C} r(x, y) = v^R`. -/
theorem op_vN_le_vR {C : Set (X × Y)} {r : X → Y → ℝ} {xN xR : X} {yN yR : Y}
    (hN : cg_IsNash C r xN yN) (hR : cg_IsRamsey C r xR yR) : r xN yN ≤ r xR yR :=
  cg_vN_le_vR hN hR

/-- LS, p. 1015: the Ramsey outcome is no better than the dictatorial outcome, which solves
the unrestricted problem `max_{x, y} u(x, x, y)`. -/
theorem op_dictatorial_ge_ramsey {C : Set (X × Y)} {r : X → Y → ℝ} {xR xd : X} {yR yd : Y}
    (hd : ∀ x y, r x y ≤ r xd yd) (_hR : cg_IsRamsey C r xR yR) : r xR yR ≤ r xd yd :=
  hd xR yR

/-- The payoffs `u(ξ, x_i, y_j)` of Table 24.3.1 (LS, p. 1019) with `0, 1 = L, H`:
`u(x_i, x_i, y_j)` from the table, `0` when `ξ ≠ x_i` and `i = j`, `20` when `ξ ≠ x_i` and
`i ≠ j`. -/
noncomputable def op_bbU (ξ x y : Fin 2) : ℝ :=
  if ξ = x then
    (if x = 0 then (if y = 0 then 3 else 1) else (if y = 0 then 12 else 10))
  else if x = y then 0 else 20

/-- The government's return `r(x, y) = u(x, x, y)` of Table 24.3.1. -/
noncomputable def op_bbR (x y : Fin 2) : ℝ := op_bbU x x y

/-- Table 24.3.1 (LS, p. 1019): the competitive equilibria are the starred pairs
`(x_L, y_L)` and `(x_H, y_H)`. -/
theorem table_24_3_1_CE : cg_CE op_bbU = {q | q.1 = q.2} := by
  ext ⟨x, y⟩
  simp only [cg_mem_CE, Set.mem_ofPred_eq]
  constructor
  · intro h
    fin_cases x <;> fin_cases y
    · rfl
    · have := h 1; norm_num [op_bbU] at this
    · have := h 0; norm_num [op_bbU] at this
    · rfl
  · rintro rfl ξ
    fin_cases x <;> fin_cases ξ <;> norm_num [op_bbU]

/-- **Table 24.3.1** (LS, p. 1019). The Ramsey outcome is `(x_H, y_H)` (value `10`) and the
unique Nash equilibrium is `(x_L, y_L)` (value `3`); given `x_H`, the government is tempted to
`y_L` (`12 > 10`); and the dictatorial outcome `(x_H, y_L)` (value `12`) is not a competitive
equilibrium (`u(x_H, x_H, y_L) = 12 < 20 = u(x_L, x_H, y_L)`). -/
theorem table_24_3_1 :
    cg_IsRamsey (cg_CE op_bbU) op_bbR 1 1 ∧
      (∀ x y, cg_IsRamsey (cg_CE op_bbU) op_bbR x y → x = 1 ∧ y = 1) ∧
      cg_IsNash (cg_CE op_bbU) op_bbR 0 0 ∧
      (∀ x y, cg_IsNash (cg_CE op_bbU) op_bbR x y → x = 0 ∧ y = 0) ∧
      op_bbR 1 1 < op_bbR 1 0 ∧ (∀ x y, op_bbR x y ≤ op_bbR 1 0) ∧
      ((1 : Fin 2), (0 : Fin 2)) ∉ cg_CE op_bbU ∧ op_bbU 1 1 0 < op_bbU 0 1 0 := by
  rw [table_24_3_1_CE]
  refine ⟨⟨rfl, ?_⟩, fun x y h => ?_, ⟨rfl, fun y' => ?_⟩, fun x y h => ?_, ?_, fun x y => ?_,
    ?_, ?_⟩
  · rintro ⟨x, y⟩ (hq : x = y)
    subst hq
    fin_cases x <;> norm_num [op_bbR, op_bbU]
  · obtain ⟨hxy, hmax⟩ := h
    have hxy' : x = y := hxy
    subst hxy'
    have := hmax (1, 1) rfl
    fin_cases x
    · norm_num [op_bbR, op_bbU] at this
    · exact ⟨rfl, rfl⟩
  · fin_cases y' <;> norm_num [op_bbR, op_bbU]
  · obtain ⟨hxy, hmax⟩ := h
    have hxy' : x = y := hxy
    subst hxy'
    fin_cases x
    · exact ⟨rfl, rfl⟩
    · have := hmax 0; norm_num [op_bbR, op_bbU] at this
  · norm_num [op_bbR, op_bbU]
  · fin_cases x <;> fin_cases y <;> norm_num [op_bbR, op_bbU]
  · simp
  · norm_num [op_bbU]

end LS.CredibleGovernmentI

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The infinitely repeated economy and subgame perfect equilibrium

LS, §§24.5–24.7, pp. 1026–1033.

The repeated economy is Miao's (`DynamicGames`, modules `CGRepeated`, `CGBestWorst`): a strategy
profile `σ = (σʰ, σᵍ)` is a map `CGProfile X Y = List (X × Y) → X × Y` from the history
`[(x₁, y₁), …, (x_{t−1}, y_{t−1})]` (oldest first) to the period-`t` pair, `cg_cont σ h` is the
continuation profile `σ|_(xᵗ, yᵗ)`, `cg_path σ` the outcome path (indexed from `0`) and
`cg_U δ r σ = cg_pathValue δ r (cg_path σ)` the value `V_g(σ)`. The return `r` is bounded
(`|r| ≤ M`, as for continuous `r` on compact `X × Y`) and `0 ≤ δ < 1`.

* (24.5.1)–(24.5.3): `eq_24_5_1` (LS's normalisation `((1 − δ)/δ) ∑_{t ≥ 1} δᵗ r_t` is
  `cg_pathValue`), `eq_24_5_2`, `eq_24_5_3`, and the induced path and continuation strategies
  (`rep_path_spec`, `rep_cont_apply`).
* **Definition 6** is LS's one-shot form (`ls_IsSPE`): after every history the prescribed pair
  is competitive and no one-period government deviation `η` followed by `σ|_(xᵗ; y^{t−1}, η)`
  pays. `definition_24_6`: it is equivalent to Miao's `cg_IsSPE`, in which the government may
  deviate to any strategy (one-shot deviation principle).
* `proposition_24_1` (continuations of an SPE are SPEs), (24.6.1)–(24.6.2) (`eq_24_6_1`,
  `eq_24_6_2`; the left continuation in (24.6.2) is printed `σ|(η, x_s; ν, y_s)` and should read
  `σ|(ν, xˢ; η, yˢ)`), and the **Lemma** (`lemma_24_6`).
* §24.7.1: Nash repetition is an SPE with all values `v^N` (`rep_nash_repetition`).
* §24.7.2: the trigger strategy (24.7.1) (`rep_trigger`, `eq_24_7_1`) is an SPE with value
  `ṽ = r(x̃, ỹ)` if (24.7.2) holds, and (24.7.2) holds at every `η ≠ ỹ` if it is one
  (`eq_24_7_2`); (24.7.2) iff (24.7.3) (`eq_24_7_3`);
  `rep_trigger_cutoff`: with one-shot gain `G = max_η r(x̃, η) − r(x̃, ỹ)` and `ṽ > v^N`, the
  trigger works iff `δ ≥ G/(G + ṽ − v^N)` (§24.7.3: reversion to Nash supports Ramsey only for
  `δ` large enough).
-/

namespace LS.CredibleGovernmentI

open Miao.DynamicGames

variable {X Y : Type*}

/-- LS, (24.5.1), p. 1026: `V_g(x⃗, y⃗) = ((1 − δ)/δ) ∑_{t ≥ 1} δᵗ r(x_t, y_t)` (with the first
period at index `0`) equals the normalised value `(1 − δ) ∑_{t ≥ 0} δᵗ r_t` of Miao. -/
theorem eq_24_5_1 {δ : ℝ} (hδ : δ ≠ 0) (r : X → Y → ℝ) (p : ℕ → X × Y) :
    cg_pathValue δ r p = (1 - δ) / δ * ∑' t, δ ^ (t + 1) * r (p t).1 (p t).2 := by
  unfold cg_pathValue
  have e : ∀ t : ℕ, δ ^ (t + 1) * r (p t).1 (p t).2 = δ * (δ ^ t * r (p t).1 (p t).2) :=
    fun t => by ring
  simp_rw [e]
  rw [tsum_mul_left]
  field_simp

/-- LS, (24.5.2), p. 1027: `V_g(x⃗, y⃗) = (1 − δ) r(x₁, y₁) + δ V_g({x_t, y_t}_{t ≥ 2})`. -/
theorem eq_24_5_2 {δ M : ℝ} {r : X → Y → ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) (p : ℕ → X × Y) :
    cg_pathValue δ r p =
      (1 - δ) * r (p 0).1 (p 0).2 + δ * cg_pathValue δ r (fun s => p (s + 1)) :=
  cg_pathValue_succ hδ0 hδ1 hM p

/-- LS, §24.5.1, p. 1027: a profile generates its path recursively,
`(x(σ)_t, y(σ)_t) = σ_t(x(σ)^{t−1}, y(σ)^{t−1})`. -/
theorem rep_path_spec (σ : CGProfile X Y) (t : ℕ) :
    cg_path σ t = σ (cg_prefix (cg_path σ) t) := cg_path_spec σ t

/-- LS, §24.5.2, pp. 1027–1028: the continuation strategy `σ|_(xᵗ, yᵗ)` applies `σ` to the
history `(x₁, …, x_t, ν₁, …, ν_s; y₁, …, y_t, η₁, …, η_s)`. -/
theorem rep_cont_apply (σ : CGProfile X Y) (h k : List (X × Y)) :
    cg_cont σ h k = σ (h ++ k) := rfl

/-- LS, (24.5.3), p. 1028: `V_g(σ) = (1 − δ) r(x₁, y₁) + δ V_g(σ|_(x₁, y₁))`. -/
theorem eq_24_5_3 {δ M : ℝ} {r : X → Y → ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) (σ : CGProfile X Y) :
    cg_U δ r σ = (1 - δ) * r (σ []).1 (σ []).2 + δ * cg_U δ r (cg_cont σ [σ []]) :=
  cg_U_rec hδ0 hδ1 hM σ

/-- **Definition 6** (LS, p. 1029). `σ` is a subgame perfect equilibrium if for each history
`h = (x^{t−1}, y^{t−1})`: (a) the prescribed `(x_t, y_t) = σ_t(h)` is a competitive
equilibrium, and (b) for each `η ∈ Y`,
`(1 − δ) r(x_t, y_t) + δ V_g(σ|_(xᵗ, yᵗ)) ≥ (1 − δ) r(x_t, η) + δ V_g(σ|_(xᵗ; y^{t−1}, η))`. -/
def ls_IsSPE (δ : ℝ) (r : X → Y → ℝ) (C : Set (X × Y)) (σ : CGProfile X Y) : Prop :=
  ∀ h, σ h ∈ C ∧ ∀ η, (1 - δ) * r (σ h).1 η + δ * cg_U δ r (cg_cont σ (h ++ [((σ h).1, η)])) ≤
    (1 - δ) * r (σ h).1 (σ h).2 + δ * cg_U δ r (cg_cont σ (h ++ [σ h]))

/-- **Definition 6** (LS, p. 1029): LS's one-shot definition of an SPE is equivalent to Miao's
(`cg_IsSPE`: no government strategy does better after any history), by the one-shot deviation
principle. -/
theorem definition_24_6 {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (σ : CGProfile X Y) :
    ls_IsSPE δ r C σ ↔ cg_IsSPE δ r C σ := by
  rw [cg_isSPE_iff_oneShot hδ0 hδ1 hM]
  have e : ∀ h, cg_cont σ h [] = σ h := fun h => by simp [cg_cont]
  refine forall_congr' fun h => ?_
  unfold cg_OneShot
  rw [e, ← cg_U_cont_rec hδ0 hδ1 hM σ h]
  refine and_congr Iff.rfl (forall_congr' fun η => ?_)
  rw [cg_cont_cont]

/-- **Proposition 1** (LS, p. 1029). If `σ` is an SPE, then so is `σ|_(ν, η)` for every
`(ν, η) ∈ X × Y`. -/
theorem proposition_24_1 {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {σ : CGProfile X Y} (hσ : ls_IsSPE δ r C σ)
    (ν : X) (η : Y) : ls_IsSPE δ r C (cg_cont σ [(ν, η)]) := by
  rw [definition_24_6 hδ0 hδ1 hM] at hσ ⊢
  exact hσ.cont hδ0 hδ1 hM _

/-- LS, (24.6.1), p. 1030: the continuation `σ|_(ν, η)` prescribes, after its history
`(x^{s−1}, y^{s−1})`, the pair `σ` prescribes after `(ν, x^{s−1}; η, y^{s−1})`; for an SPE it is
competitive. -/
theorem eq_24_6_1 {C : Set (X × Y)} {δ : ℝ} {r : X → Y → ℝ} {σ : CGProfile X Y}
    (hσ : ls_IsSPE δ r C σ) (ν : X) (η : Y) (h : List (X × Y)) :
    cg_cont σ [(ν, η)] h = σ ((ν, η) :: h) ∧ cg_cont σ [(ν, η)] h ∈ C :=
  ⟨rfl, (hσ ((ν, η) :: h)).1⟩

/-- LS, (24.6.2), p. 1030, with corrected indices. The incentive constraint of `σ|_(ν, η)` after
its history `h = (x^{s−1}, y^{s−1})` is the constraint (b) of Definition 6 for `σ` after
`(ν, x^{s−1}; η, y^{s−1})`: its continuations are `σ|_(ν, xˢ; η, yˢ)` (printed
`σ|(η, x_s; ν, y_s)`) and `σ|_(ν, xˢ; η, y^{s−1}, η̃)`. -/
theorem eq_24_6_2 {δ : ℝ} {r : X → Y → ℝ} (σ : CGProfile X Y) (ν : X) (η : Y)
    (h : List (X × Y)) (q : X × Y) :
    cg_cont (cg_cont σ [(ν, η)]) (h ++ [q]) = cg_cont σ ((ν, η) :: (h ++ [q])) ∧
      cg_U δ r (cg_cont (cg_cont σ [(ν, η)]) (h ++ [q])) =
        cg_U δ r (cg_cont σ ((ν, η) :: (h ++ [q]))) := by
  have e : cg_cont (cg_cont σ [(ν, η)]) (h ++ [q]) = cg_cont σ ((ν, η) :: (h ++ [q])) := by
    rw [cg_cont_cont]; rfl
  exact ⟨e, by rw [e]⟩

/-- **Lemma** (LS, p. 1030). With first-period outcome `(x, y) = σ₁`, `σ` is an SPE iff
(1) every `σ|_(ν, η)` is an SPE, (2) `(x, y)` is a competitive equilibrium, and
(3) `(1 − δ) r(x, y) + δ V_g(σ|_(x, y)) ≥ (1 − δ) r(x, η) + δ V_g(σ|_(x, η))` for all `η`. -/
theorem lemma_24_6 {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) (σ : CGProfile X Y) :
    ls_IsSPE δ r C σ ↔ (∀ ν η, ls_IsSPE δ r C (cg_cont σ [(ν, η)])) ∧ σ [] ∈ C ∧
      ∀ η, (1 - δ) * r (σ []).1 η + δ * cg_U δ r (cg_cont σ [((σ []).1, η)]) ≤
        (1 - δ) * r (σ []).1 (σ []).2 + δ * cg_U δ r (cg_cont σ [σ []]) := by
  simp only [definition_24_6 hδ0 hδ1 hM]
  exact lemma_21_4_1 hδ0 hδ1 hM σ

/-- LS, §24.7.1, p. 1031. If `(x^N, y^N)` is a Nash equilibrium, the profile that plays it after
every history is an SPE with value `v^N = r(x^N, y^N)`, and every continuation value is `v^N`. -/
theorem rep_nash_repetition {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {xN : X} {yN : Y}
    (hN : cg_IsNash C r xN yN) :
    ls_IsSPE δ r C (fun _ => (xN, yN)) ∧ cg_U δ r (fun _ => (xN, yN)) = r xN yN ∧
      ∀ h, cg_U δ r (cg_cont (fun _ => (xN, yN)) h) = r xN yN := by
  obtain ⟨hspe, hv⟩ := cg_nash_repetition_spe hδ0 hδ1 hM hN.1 hN.2
  exact ⟨(definition_24_6 hδ0 hδ1 hM _).2 hspe, hv, fun _ => hv⟩

/-- The trigger strategy (24.7.1): play `(x̃, ỹ)` as long as it has always been played, and play
the Nash pair `(x^N, y^N)` forever after any other outcome. -/
noncomputable def rep_trigger (xt : X) (yt : Y) (xN : X) (yN : Y) : CGProfile X Y :=
  cg_follow (fun _ => (xt, yt)) (fun _ => (xN, yN)) 0

theorem rep_follow_const (q : X × Y) (τ : CGProfile X Y) (t : ℕ) :
    cg_follow (fun _ => q) τ t = cg_follow (fun _ => q) τ 0 := by
  funext h
  induction h generalizing t with
  | nil => rfl
  | cons a h ih =>
    simp only [cg_follow]
    split_ifs
    · rw [ih (t + 1), ih (0 + 1)]
    · rfl

open Classical in
/-- LS, (24.7.1), p. 1032: `σ̃₁ = (x̃, ỹ)`, `σ̃|_(x, y) = σ̃` if `(x, y) = (x̃, ỹ)` and `σ^N`
otherwise. -/
theorem eq_24_7_1 (xt : X) (yt : Y) (xN : X) (yN : Y) (q : X × Y) :
    rep_trigger xt yt xN yN [] = (xt, yt) ∧
      cg_cont (rep_trigger xt yt xN yN) [q] =
        if q = (xt, yt) then rep_trigger xt yt xN yN else fun _ => (xN, yN) := by
  classical
  refine ⟨rfl, ?_⟩
  unfold rep_trigger
  rw [cg_follow_cont_single, rep_follow_const]

/-- LS, (24.7.2), p. 1032. With `(x̃, ỹ) ∈ C` and a Nash equilibrium `(x^N, y^N)`, the trigger
strategy (24.7.1) has value `ṽ = r(x̃, ỹ)`; if
`ṽ = (1 − δ) r(x̃, ỹ) + δṽ ≥ (1 − δ) r(x̃, η) + δ v^N` for all `η`, it is an SPE;
conversely, if it is an SPE, this inequality holds for every `η ≠ ỹ`. -/
theorem eq_24_7_2 {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) {xt xN : X} {yt yN : Y} (ht : (xt, yt) ∈ C)
    (hN : cg_IsNash C r xN yN) :
    cg_U δ r (rep_trigger xt yt xN yN) = r xt yt ∧
      ((∀ η, (1 - δ) * r xt η + δ * r xN yN ≤ r xt yt) →
        ls_IsSPE δ r C (rep_trigger xt yt xN yN)) ∧
      (ls_IsSPE δ r C (rep_trigger xt yt xN yN) →
        ∀ η, η ≠ yt → (1 - δ) * r xt η + δ * r xN yN ≤ r xt yt) := by
  classical
  have hval : cg_U δ r (rep_trigger xt yt xN yN) = r xt yt := by
    unfold rep_trigger
    rw [cg_follow_U, cg_Ut_zero, cg_pathValue_const hδ0 hδ1]
  have hNv : cg_U δ r (fun _ => (xN, yN)) = r xN yN := cg_U_const hδ0 hδ1 _
  refine ⟨hval, fun hIC => ?_, fun hspe η hη => ?_⟩
  · rw [definition_24_6 hδ0 hδ1 hM]
    unfold rep_trigger
    refine (cg_follow_spe hδ0 hδ1 hM (cg_nash_repetition_spe hδ0 hδ1 hM hN.1 hN.2).1
      (fun _ => ht) (fun t η _ => ?_)).1
    rw [hNv, cg_Ut, cg_pathValue_const hδ0 hδ1]
    exact hIC η
  · have h3 := ((lemma_24_6 hδ0 hδ1 hM _).1 hspe).2.2 η
    have e0 : rep_trigger xt yt xN yN [] = (xt, yt) := rfl
    rw [e0] at h3
    have hq : ((xt, η) : X × Y) ≠ (xt, yt) := by simp [hη]
    rw [(eq_24_7_1 xt yt xN yN (xt, η)).2, (eq_24_7_1 xt yt xN yN (xt, yt)).2] at h3
    simp only [hq, ↓reduceIte, hNv, hval] at h3
    linarith

/-- LS, (24.7.3), p. 1032: with `ṽ = r(x̃, ỹ)`, inequality (24.7.2) for all `η` is equivalent to
`max_η r(x̃, η) − r(x̃, ỹ) ≤ (δ/(1 − δ))(ṽ − v^N)`. -/
theorem eq_24_7_3 {δ : ℝ} {r : X → Y → ℝ} (hδ1 : δ < 1) (xt : X) (yt : Y)
    (vN : ℝ) :
    (∀ η, (1 - δ) * r xt η + δ * vN ≤ r xt yt) ↔
      ∀ η, r xt η - r xt yt ≤ δ / (1 - δ) * (r xt yt - vN) := by
  have h1 : 0 < 1 - δ := by linarith
  refine forall_congr' fun η => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  constructor <;> intro h <;> nlinarith

/-- LS, §24.7.3, p. 1033 (and §24.14.4): with one-shot gain `G = max_η r(x̃, η) − r(x̃, ỹ)`
(attained) and `ṽ = r(x̃, ỹ) > v^N`, reversion to Nash supports repetition of `(x̃, ỹ)`, i.e.
(24.7.2) holds, iff `δ ≥ G / (G + ṽ − v^N)`. -/
theorem rep_trigger_cutoff {δ G vN : ℝ} {r : X → Y → ℝ} (hδ1 : δ < 1) {xt : X} {yt : Y}
    (hG : ∀ η, r xt η - r xt yt ≤ G) (hGatt : ∃ η, r xt η - r xt yt = G)
    (hv : vN < r xt yt) :
    (∀ η, (1 - δ) * r xt η + δ * vN ≤ r xt yt) ↔ G / (G + (r xt yt - vN)) ≤ δ := by
  obtain ⟨η₀, hη₀⟩ := hGatt
  have hG0 : 0 ≤ G := by
    have : r xt yt - r xt yt ≤ G := hG yt
    linarith
  have hden : 0 < G + (r xt yt - vN) := by linarith
  rw [div_le_iff₀ hden]
  constructor
  · intro h
    have := h η₀
    nlinarith
  · intro h η
    have := hG η
    nlinarith

end LS.CredibleGovernmentI

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The APS machinery and self-enforcing equilibria

LS, §§24.8–24.10, pp. 1034–1040.

LS's admissibility (Definition 7) uses two continuation values: `w₁` after the expected
pair and a single `w₂` after any deviation. Miao's `cg_Admissible` (dependency `DynamicGames`,
module `CGValueSet`) allows a continuation value `w(ξ, η)` for every first-period outcome.
`aps_B_eq_image` shows that LS's `B(W)` (`ls_B`) is the image of Miao's tuple set `cg_K W`, so
the two operators agree on compact sets (`aps_B_eq_cg`), and LS's is never larger
(`aps_B_subset_cg`).

* (24.8.1): `eq_24_8_1` (given the least SPE value, a competitive pair is a first-period
  outcome of an SPE iff two SPE values `(v₁, v₂)` satisfy the incentive constraint; the
  SPE pastes `σ¹` after `(x, y)` and `σ²` after anything else, with value `(1 − δ) r + δ v₁`).
* Definitions 7–9 (`ls_Admissible`, `ls_B`, `ls_SelfGenerating`), the monotonicity of `B`
  (`aps_B_mono`), and compactness (`aps_B_isCompact`, for compact `X`, `Y`, closed `C`,
  continuous `r`).
* **Theorem 1** (`theorem_24_1`): a bounded self-generating `W` has `B(W) ⊆ V`.
* p. 1038: `V ⊆ B(V)` (`aps_V_subset_B`, with a least SPE value), `V` is compact
  (`aps_V_isCompact`), `V = B(V)` and `V` is the largest bounded fixed point (`aps_V_eq_B`), and
  the algorithm (`aps_algorithm`: `W₀ = [min_C r, max_C r]` with `V ⊆ B(W₀) ⊆ W₀`, the problem for
  `w̄₁`, and the decreasing compact iterates `W_{j+1} = B(W_j)` with `⋂_j W_j = V`).
* §24.10: Definition 10 (`ls_SelfEnforcing`), (24.10.2)–(24.10.3) (`eq_24_10_2`: the worst value
  solves the program with the worst value itself as punishment), the profile (24.10.4)
  (`aps_selfEnf`), and **Proposition 2** corrected (`proposition_24_2`): from any SPE with the
  worst value, (24.10.4) builds a self-enforcing SPE with the same first period, the same
  continuation after adherence and the worst value. As printed ("a subgame perfect equilibrium
  associated with `v̲` is self-enforcing") it is false: `proposition_24_2_counterexample`.
* §24.10.1: Nash repetition is self-enforcing (`aps_nash_selfEnforcing`).
-/

namespace LS.CredibleGovernmentI

open Miao.DynamicGames

variable {X Y : Type*}

/-- The set of SPE values `V = {V_g(σ) | σ is an SPE}` (LS, p. 1034), with LS's Definition 6. -/
def ls_V (δ : ℝ) (r : X → Y → ℝ) (C : Set (X × Y)) : Set ℝ :=
  {v | ∃ σ, ls_IsSPE δ r C σ ∧ cg_U δ r σ = v}

/-- LS's `V` is Miao's `cg_V` (the two definitions of an SPE agree, `definition_24_6`). -/
theorem aps_V_eq {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) : ls_V δ r C = cg_V δ r C := by
  ext v
  simp only [ls_V, cg_V, Set.mem_ofPred_eq, definition_24_6 hδ0 hδ1 hM]

/-- **Definition 7** (LS, p. 1034): `(x, y, w₁, w₂)` is admissible with respect to `W` if
`(x, y) ∈ C`, `(w₁, w₂) ∈ W × W` and (24.8.2)
`(1 − δ) r(x, y) + δ w₁ ≥ (1 − δ) r(x, η) + δ w₂` for all `η`. -/
def ls_Admissible (δ : ℝ) (r : X → Y → ℝ) (C : Set (X × Y)) (W : Set ℝ) (x : X) (y : Y)
    (w₁ w₂ : ℝ) : Prop :=
  (x, y) ∈ C ∧ w₁ ∈ W ∧ w₂ ∈ W ∧ ∀ η, (1 - δ) * r x η + δ * w₂ ≤ (1 - δ) * r x y + δ * w₁

/-- **Definition 8** (LS, p. 1036): `B(W)`, the values `(1 − δ) r(x, y) + δ w₁` of admissible
tuples. -/
def ls_B (δ : ℝ) (r : X → Y → ℝ) (C : Set (X × Y)) (W : Set ℝ) : Set ℝ :=
  {v | ∃ x y w₁ w₂, ls_Admissible δ r C W x y w₁ w₂ ∧ v = (1 - δ) * r x y + δ * w₁}

/-- **Definition 9** (LS, p. 1036): `W` is self-generating if `W ⊆ B(W)`. -/
def ls_SelfGenerating (δ : ℝ) (r : X → Y → ℝ) (C : Set (X × Y)) (W : Set ℝ) : Prop :=
  W ⊆ ls_B δ r C W

/-- LS's `B(W)` is the image of Miao's tuple set `cg_K W` under
`((x, y), w₁, w₂) ↦ (1 − δ) r(x, y) + δ w₁`. -/
theorem aps_B_eq_image (δ : ℝ) (r : X → Y → ℝ) (C : Set (X × Y)) (W : Set ℝ) :
    ls_B δ r C W =
      (fun q : (X × Y) × ℝ × ℝ => (1 - δ) * r q.1.1 q.1.2 + δ * q.2.1) '' cg_K δ r C W := by
  ext v
  constructor
  · rintro ⟨x, y, w₁, w₂, ⟨hC, h1, h2, hIC⟩, rfl⟩
    exact ⟨((x, y), w₁, w₂), ⟨hC, h1, h2, hIC⟩, rfl⟩
  · rintro ⟨⟨⟨x, y⟩, w₁, w₂⟩, ⟨hC, h1, h2, hIC⟩, rfl⟩
    exact ⟨x, y, w₁, w₂, ⟨hC, h1, h2, hIC⟩, rfl⟩

/-- LS's `B(W)` is contained in Miao's (a two-value tuple is a tuple with continuation values
`w₁` at `(x, y)` and `w₂` elsewhere). -/
theorem aps_B_subset_cg (δ : ℝ) (r : X → Y → ℝ) (C : Set (X × Y)) (W : Set ℝ) :
    ls_B δ r C W ⊆ cg_B δ r C W := by
  classical
  rintro _ ⟨x, y, w₁, w₂, ⟨hC, h1, h2, hIC⟩, rfl⟩
  refine ⟨x, y, fun q => if q = (x, y) then w₁ else w₂, ⟨hC, fun q => ?_, fun η => ?_⟩, ?_⟩
  · dsimp only
    split_ifs
    · exact h1
    · exact h2
  · by_cases hη : η = y
    · subst hη; exact le_rfl
    · have hq : ((x, η) : X × Y) ≠ (x, y) := by simp [hη]
      simp only [hq, ↓reduceIte]
      exact hIC η
  · simp

/-- For compact `W`, LS's `B(W)` equals Miao's (`0 ≤ δ`). -/
theorem aps_B_eq_cg {δ : ℝ} (hδ0 : 0 ≤ δ) (r : X → Y → ℝ) (C : Set (X × Y)) {W : Set ℝ}
    (hW : IsCompact W) : ls_B δ r C W = cg_B δ r C W := by
  rw [aps_B_eq_image, cg_B_eq_image hδ0 hW]

/-- **Monotonicity of `B`** (LS, p. 1036): `W ⊆ W'` implies `B(W) ⊆ B(W')`. -/
theorem aps_B_mono (δ : ℝ) (r : X → Y → ℝ) (C : Set (X × Y)) : Monotone (ls_B δ r C) := by
  rintro W W' hW _ ⟨x, y, w₁, w₂, ⟨hC, h1, h2, hIC⟩, rfl⟩
  exact ⟨x, y, w₁, w₂, ⟨hC, hW h1, hW h2, hIC⟩, rfl⟩

/-- LS, p. 1036: `B` maps compact sets into compact sets (compact `X`, `Y`, closed `C`,
continuous `r`). -/
theorem aps_B_isCompact [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] {δ : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hC : IsClosed C)
    (hr : Continuous (fun q : X × Y => r q.1 q.2)) {W : Set ℝ} (hW : IsCompact W) :
    IsCompact (ls_B δ r C W) := by
  rw [aps_B_eq_image]
  exact (cg_K_isCompact hC hr hW).image
    ((continuous_const.mul (hr.comp continuous_fst)).add (continuous_const.mul continuous_snd.fst))

/-- **Theorem 1** (LS, p. 1037). If `W ⊆ ℝ` is bounded and self-generating, then `B(W) ⊆ V`. -/
theorem theorem_24_1 {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) {W : Set ℝ} (hWb : Bornology.IsBounded W)
    (hSG : ls_SelfGenerating δ r C W) : ls_B δ r C W ⊆ ls_V δ r C := by
  rw [aps_V_eq hδ0 hδ1 hM]
  have hSG' : cg_SelfGenerating δ r C W := hSG.trans (aps_B_subset_cg δ r C W)
  exact (aps_B_subset_cg δ r C W).trans (lemma_21_4_3 hδ0 hδ1 hM hWb hSG')

/-- LS, (24.8.1), pp. 1034–1035. Let `v_min` be the least SPE value and `(x, y) ∈ C`. There is an
SPE with first-period outcome `(x, y)` iff there are `v₁, v₂ ∈ V` with
`(1 − δ) r(x, y) + δ v₁ ≥ (1 − δ) r(x, η) + δ v₂` for all `η`; the SPE can be taken with value
`(1 − δ) r(x, y) + δ v₁`. -/
theorem eq_24_8_1 {δ M vmin : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) (hmin : IsLeast (ls_V δ r C) vmin) {x : X} {y : Y}
    (hC : (x, y) ∈ C) :
    ((∃ σ, ls_IsSPE δ r C σ ∧ σ [] = (x, y)) ↔
      ∃ v₁ ∈ ls_V δ r C, ∃ v₂ ∈ ls_V δ r C,
        ∀ η, (1 - δ) * r x η + δ * v₂ ≤ (1 - δ) * r x y + δ * v₁) ∧
      ∀ v₁ ∈ ls_V δ r C, ∀ v₂ ∈ ls_V δ r C,
        (∀ η, (1 - δ) * r x η + δ * v₂ ≤ (1 - δ) * r x y + δ * v₁) →
          ∃ σ, ls_IsSPE δ r C σ ∧ σ [] = (x, y) ∧ cg_U δ r σ = (1 - δ) * r x y + δ * v₁ := by
  classical
  have hcon : ∀ v₁ ∈ ls_V δ r C, ∀ v₂ ∈ ls_V δ r C,
      (∀ η, (1 - δ) * r x η + δ * v₂ ≤ (1 - δ) * r x y + δ * v₁) →
        ∃ σ, ls_IsSPE δ r C σ ∧ σ [] = (x, y) ∧ cg_U δ r σ = (1 - δ) * r x y + δ * v₁ := by
    rintro _ ⟨σ₁, h₁, rfl⟩ _ ⟨σ₂, h₂, rfl⟩ hIC
    set τ : X × Y → CGProfile X Y := fun q => if q = (x, y) then σ₁ else σ₂ with hτ
    have hc : ∀ q, cg_cont (cg_paste (x, y) τ) [q] = τ q := fun q => rfl
    have e : cg_paste (x, y) τ [] = (x, y) := rfl
    refine ⟨cg_paste (x, y) τ, ?_, e, ?_⟩
    · rw [lemma_24_6 hδ0 hδ1 hM]
      refine ⟨fun ν η => ?_, by rw [e]; exact hC, fun η => ?_⟩
      · rw [hc, hτ]
        dsimp only
        split_ifs
        · exact h₁
        · exact h₂
      · rw [e, hc, hc]
        by_cases hη : η = y
        · subst hη; exact le_rfl
        · have hq : ((x, η) : X × Y) ≠ (x, y) := by simp [hη]
          simp only [hτ, hq, ↓reduceIte]
          exact hIC η
    · rw [cg_U_rec hδ0 hδ1 hM, e, hc]
      simp [hτ]
  refine ⟨⟨?_, fun ⟨v₁, h₁, v₂, h₂, hIC⟩ => ?_⟩, hcon⟩
  · rintro ⟨σ, hσ, h0⟩
    obtain ⟨hcont, -, hdev⟩ := (lemma_24_6 hδ0 hδ1 hM σ).1 hσ
    refine ⟨_, ⟨_, hcont x y, rfl⟩, vmin, hmin.1, fun η => ?_⟩
    have h1 := hdev η
    rw [h0] at h1
    have h2 : vmin ≤ cg_U δ r (cg_cont σ [(x, η)]) := hmin.2 ⟨_, hcont x η, rfl⟩
    have h3 : δ * vmin ≤ δ * cg_U δ r (cg_cont σ [(x, η)]) :=
      mul_le_mul_of_nonneg_left h2 hδ0
    simp only at h1
    linarith
  · obtain ⟨σ, hσ, h0, -⟩ := hcon v₁ h₁ v₂ h₂ hIC
    exact ⟨σ, hσ, h0⟩

/-- LS, p. 1038, fact 1 ("by the lemma"): `V ⊆ B(V)`, given a least SPE value to serve as the
single punishment `w₂`. -/
theorem aps_V_subset_B {δ M vmin : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (hmin : IsLeast (ls_V δ r C) vmin) :
    ls_V δ r C ⊆ ls_B δ r C (ls_V δ r C) := by
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨hcont, hC, hdev⟩ := (lemma_24_6 hδ0 hδ1 hM σ).1 hσ
  refine ⟨(σ []).1, (σ []).2, cg_U δ r (cg_cont σ [σ []]), vmin,
    ⟨hC, ⟨_, hcont _ _, rfl⟩, hmin.1, fun η => ?_⟩, cg_U_rec hδ0 hδ1 hM σ⟩
  have h1 := hdev η
  have h2 : vmin ≤ cg_U δ r (cg_cont σ [((σ []).1, η)]) := hmin.2 ⟨_, hcont _ _, rfl⟩
  have h3 := mul_le_mul_of_nonneg_left h2 hδ0
  linarith

/-- LS, p. 1038: `V` is compact (compact Hausdorff `X`, `Y`, closed `C`, continuous `r`); it is
the intersection of the compact iterates `B^j([min_C r, max_C r])`. -/
theorem aps_V_isCompact [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] [T2Space X] [T2Space Y] {δ M a b : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (hC : IsClosed C)
    (hr : Continuous (fun q : X × Y => r q.1 q.2))
    (hab : ∀ q ∈ C, a ≤ r q.1 q.2 ∧ r q.1 q.2 ≤ b) : IsCompact (ls_V δ r C) := by
  obtain ⟨-, -, hcpt, hint⟩ := cg_aps_step3 hδ0 hδ1 hM hC hr hab
  rw [aps_V_eq hδ0 hδ1 hM, ← hint]
  exact (hcpt 0).of_isClosed_subset (isClosed_iInter fun j => (hcpt j).isClosed)
    (Set.iInter_subset _ 0)

/-- LS, p. 1038, facts 1–2. With a least SPE value: `V = B(V)`, `V` is bounded, and every bounded
`W` with `B(W) = W` is contained in `V`: `V` is the largest bounded fixed point of `B`. -/
theorem aps_V_eq_B {δ M vmin : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (hmin : IsLeast (ls_V δ r C) vmin) :
    ls_V δ r C = ls_B δ r C (ls_V δ r C) ∧ Bornology.IsBounded (ls_V δ r C) ∧
      ∀ W, Bornology.IsBounded W → ls_B δ r C W = W → W ⊆ ls_V δ r C := by
  have hb : Bornology.IsBounded (ls_V δ r C) := by
    rw [aps_V_eq hδ0 hδ1 hM]; exact cg_V_isBounded hδ0 hδ1 hM
  have hsub := aps_V_subset_B hδ0 hδ1 hM hmin
  refine ⟨Set.Subset.antisymm hsub (theorem_24_1 hδ0 hδ1 hM hb hsub), hb, fun W hWb hfix => ?_⟩
  have hSG : ls_SelfGenerating δ r C W := hfix.symm.subset
  exact hfix.symm.subset.trans (theorem_24_1 hδ0 hδ1 hM hWb hSG)

/-- **The algorithm** (LS, p. 1038). With `a ≤ r ≤ b` on `C` (e.g. `a = min_C r`,
`b = max_C r`), compact Hausdorff `X`, `Y`, closed `C` and continuous `r`:
step 1, `V ⊆ W₀ = [a, b]` and `B(W₀) ⊆ W₀`; step 2, for `a ≤ b` the greatest element of
`B(W₀)` solves `max_{(x, y) ∈ C} (1 − δ) r(x, y) + δb` subject to
`(1 − δ) r(x, y) + δb ≥ (1 − δ) r(x, η) + δa` for all `η`; step 3, the iterates
`W_{j+1} = B(W_j)` decrease, contain `V`, are compact, and `⋂_j W_j = V`. -/
theorem aps_algorithm [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] [T2Space X] [T2Space Y] {δ M a b : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (hC : IsClosed C)
    (hr : Continuous (fun q : X × Y => r q.1 q.2))
    (hab : ∀ q ∈ C, a ≤ r q.1 q.2 ∧ r q.1 q.2 ≤ b) :
    (ls_V δ r C ⊆ Set.Icc a b ∧ ls_B δ r C (Set.Icc a b) ⊆ Set.Icc a b) ∧
      (a ≤ b → ∀ m, IsGreatest (ls_B δ r C (Set.Icc a b)) m ↔
        IsGreatest {v | ∃ x y, (x, y) ∈ C ∧
          (∀ η, (1 - δ) * r x η + δ * a ≤ (1 - δ) * r x y + δ * b) ∧
          v = (1 - δ) * r x y + δ * b} m) ∧
      (∀ j, (ls_B δ r C)^[j + 1] (Set.Icc a b) ⊆ (ls_B δ r C)^[j] (Set.Icc a b)) ∧
      (∀ j, ls_V δ r C ⊆ (ls_B δ r C)^[j] (Set.Icc a b)) ∧
      (∀ j, IsCompact ((ls_B δ r C)^[j] (Set.Icc a b))) ∧
      ⋂ j, (ls_B δ r C)^[j] (Set.Icc a b) = ls_V δ r C := by
  have hit : ∀ j, (ls_B δ r C)^[j] (Set.Icc a b) = (cg_B δ r C)^[j] (Set.Icc a b) ∧
      IsCompact ((cg_B δ r C)^[j] (Set.Icc a b)) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, isCompact_Icc⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1,
        aps_B_eq_cg hδ0 r C ih.2]
      exact ⟨rfl, (lemma_21_4_2 hδ0 hC hr).2 _ ih.2⟩
  obtain ⟨h1, h2, h3, h4⟩ := cg_aps_step3 hδ0 hδ1 hM hC hr hab
  rw [aps_V_eq hδ0 hδ1 hM]
  refine ⟨?_, fun hle m => ?_, fun j => ?_, fun j => ?_, fun j => ?_, ?_⟩
  · rw [aps_B_eq_cg hδ0 r C isCompact_Icc]
    exact cg_aps_step1 hδ0 hδ1 hM hab
  · rw [aps_B_eq_cg hδ0 r C isCompact_Icc]
    exact cg_aps_step2_max hδ0 hle m
  · rw [(hit (j + 1)).1, (hit j).1]; exact h1 j
  · rw [(hit j).1]; exact h2 j
  · rw [(hit j).1]; exact h3 j
  · simp_rw [fun j => (hit j).1]
    exact h4

/-- **Definition 10** (LS, p. 1039): an SPE `σ` with first-period outcome `(x̃, ỹ)` is
self-enforcing if `σ|_(x, y) = σ` for every `(x, y) ≠ (x̃, ỹ)` (24.10.1). -/
def ls_SelfEnforcing (σ : CGProfile X Y) : Prop :=
  ∀ q, q ≠ σ [] → cg_cont σ [q] = σ

/-- LS, (24.10.2)–(24.10.3), p. 1039. If `v̲` is the least SPE value, it is the least value of
`(1 − δ) r(x, y) + δ v` over `(x, y) ∈ C` and `v ∈ V` subject to the incentive constraint with
`v̲` itself as the punishment: `(1 − δ) r(x, y) + δ v ≥ (1 − δ) r(x, η) + δ v̲` for all `η`. -/
theorem eq_24_10_2 {δ M vmin : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (hmin : IsLeast (ls_V δ r C) vmin) :
    IsLeast {w | ∃ x y v, (x, y) ∈ C ∧ v ∈ ls_V δ r C ∧
      (∀ η, (1 - δ) * r x η + δ * vmin ≤ (1 - δ) * r x y + δ * v) ∧
      w = (1 - δ) * r x y + δ * v} vmin := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ, hv⟩ := hmin.1
    have hB := aps_V_subset_B hδ0 hδ1 hM hmin ⟨σ, hσ, hv⟩
    obtain ⟨x, y, w₁, w₂, ⟨hC, h1, h2, hIC⟩, hval⟩ := hB
    refine ⟨x, y, w₁, hC, h1, fun η => ?_, hval⟩
    have := hIC η
    have h3 := mul_le_mul_of_nonneg_left (hmin.2 h2) hδ0
    linarith
  · rintro _ ⟨x, y, v, hC, hv, hIC, rfl⟩
    have hW : insert vmin (ls_V δ r C) ⊆ ls_V δ r C :=
      Set.insert_subset hmin.1 le_rfl
    have hmem : (1 - δ) * r x y + δ * v ∈ ls_B δ r C (ls_V δ r C) :=
      ⟨x, y, v, vmin, ⟨hC, hv, hmin.1, hIC⟩, rfl⟩
    have hb : Bornology.IsBounded (ls_V δ r C) := by
      rw [aps_V_eq hδ0 hδ1 hM]; exact cg_V_isBounded hδ0 hδ1 hM
    have hsub := aps_V_subset_B hδ0 hδ1 hM hmin
    exact hmin.2 (theorem_24_1 hδ0 hδ1 hM hb hsub hmem)

open Classical in
/-- The profile (24.10.4) (LS, p. 1039): play `q₀`; after `q₀` continue with `τ`; after any other
first-period outcome restart. -/
noncomputable def aps_selfEnf (q₀ : X × Y) (τ : CGProfile X Y) : CGProfile X Y
  | [] => q₀
  | q :: h => if q = q₀ then τ h else aps_selfEnf q₀ τ h

open Classical in
theorem aps_selfEnf_cont_single (q₀ : X × Y) (τ : CGProfile X Y) (q : X × Y) :
    cg_cont (aps_selfEnf q₀ τ) [q] = if q = q₀ then τ else aps_selfEnf q₀ τ := by
  funext h
  by_cases hq : q = q₀
  · simp [cg_cont, aps_selfEnf, hq]
  · simp [cg_cont, aps_selfEnf, hq]

theorem aps_selfEnf_cont (q₀ : X × Y) (τ : CGProfile X Y) (h : List (X × Y)) :
    cg_cont (aps_selfEnf q₀ τ) h = aps_selfEnf q₀ τ ∨
      ∃ h', cg_cont (aps_selfEnf q₀ τ) h = cg_cont τ h' := by
  classical
  induction h with
  | nil => exact Or.inl (cg_cont_nil _)
  | cons q h ih =>
    have e : cg_cont (aps_selfEnf q₀ τ) (q :: h) =
        cg_cont (cg_cont (aps_selfEnf q₀ τ) [q]) h := by rw [cg_cont_cont]; rfl
    rw [e, aps_selfEnf_cont_single]
    by_cases hq : q = q₀
    · simp only [hq, ↓reduceIte]
      exact Or.inr ⟨h, rfl⟩
    · simp only [hq, ↓reduceIte]
      exact ih

/-- **Proposition 2** (LS, p. 1040), corrected. Let `v̲` be the least SPE value and `σ` an SPE
with value `v̲` and first-period outcome `(x̃, ỹ)`. The profile (24.10.4), which plays `(x̃, ỹ)`,
continues with `σ_ṽ = σ|_(x̃, ỹ)` after `(x̃, ỹ)` and restarts after any other outcome, is a
self-enforcing SPE with value `v̲`. In particular a self-enforcing SPE attains `v̲`. -/
theorem proposition_24_2 {δ M vmin : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (hmin : IsLeast (ls_V δ r C) vmin)
    {σ : CGProfile X Y} (hσ : ls_IsSPE δ r C σ) (hv : cg_U δ r σ = vmin) :
    ls_IsSPE δ r C (aps_selfEnf (σ []) (cg_cont σ [σ []])) ∧
      ls_SelfEnforcing (aps_selfEnf (σ []) (cg_cont σ [σ []])) ∧
      cg_U δ r (aps_selfEnf (σ []) (cg_cont σ [σ []])) = vmin ∧
      cg_cont (aps_selfEnf (σ []) (cg_cont σ [σ []])) [σ []] = cg_cont σ [σ []] := by
  classical
  set q₀ := σ [] with hq₀
  set τ := cg_cont σ [q₀] with hτ
  set ρ := aps_selfEnf q₀ τ with hρ
  have e0 : ρ [] = q₀ := rfl
  have hval : cg_U δ r ρ = vmin := by
    rw [cg_U_rec hδ0 hδ1 hM, e0, hρ, aps_selfEnf_cont_single]
    simp only [↓reduceIte]
    rw [← hv, cg_U_rec hδ0 hδ1 hM σ]
  have hτspe : cg_IsSPE δ r C τ :=
    (definition_24_6 hδ0 hδ1 hM _).1 (proposition_24_1 hδ0 hδ1 hM hσ q₀.1 q₀.2)
  have hσ' := (definition_24_6 hδ0 hδ1 hM σ).1 hσ
  have hroot : cg_OneShot δ r C ρ := by
    refine ⟨by rw [e0]; exact (hσ' []).1, fun η => ?_⟩
    rw [e0, hρ, aps_selfEnf_cont_single, ← hρ, hval]
    by_cases hη : ((q₀.1, η) : X × Y) = q₀
    · simp only [hη, ↓reduceIte]
      rw [← hval, cg_U_rec hδ0 hδ1 hM ρ, e0, hρ, aps_selfEnf_cont_single]
      simp only [↓reduceIte]
      have : η = q₀.2 := by rw [← hη]
      rw [this]
    · simp only [hη, ↓reduceIte, hval]
      have h1 := (hσ'.root hδ0 hδ1 hM).2 η
      rw [hv] at h1
      have h2 : vmin ≤ cg_U δ r (cg_cont σ [((σ []).1, η)]) := by
        refine hmin.2 ⟨_, proposition_24_1 hδ0 hδ1 hM hσ _ _, rfl⟩
      have h3 := mul_le_mul_of_nonneg_left h2 hδ0
      linarith
  have hspe : cg_IsSPE δ r C ρ := by
    rw [cg_isSPE_iff_oneShot hδ0 hδ1 hM]
    intro h
    rcases aps_selfEnf_cont q₀ τ h with e | ⟨h', e⟩
    · rw [e]; exact hroot
    · rw [e]; exact (cg_isSPE_iff_oneShot hδ0 hδ1 hM τ).1 hτspe h'
  refine ⟨(definition_24_6 hδ0 hδ1 hM ρ).2 hspe, fun q hq => ?_, hval, ?_⟩
  · rw [hρ, aps_selfEnf_cont_single]
    rw [e0] at hq
    simp only [hq, ↓reduceIte]
  · rw [hρ, aps_selfEnf_cont_single]
    simp only [↓reduceIte]

/-- **Proposition 2** as printed (LS, p. 1040: "a subgame perfect equilibrium `σ` associated with
`v̲` is self-enforcing") is false. With one household action, government actions `Bool`,
`r ≡ 0` and `C` everything, every profile is an SPE with value `0 = v̲`, but the SPE that plays
`false` after the outcome `false` and `true` otherwise is not self-enforcing. -/
theorem proposition_24_2_counterexample :
    let σ : CGProfile Unit Bool := fun h => if h = [((), false)] then ((), false) else ((), true)
    IsLeast (ls_V (1 / 2) (fun (_ : Unit) (_ : Bool) => (0 : ℝ)) Set.univ) 0 ∧
      ls_IsSPE (1 / 2) (fun (_ : Unit) (_ : Bool) => (0 : ℝ)) Set.univ σ ∧
      cg_U (1 / 2) (fun (_ : Unit) (_ : Bool) => (0 : ℝ)) σ = 0 ∧ ¬ ls_SelfEnforcing σ := by
  intro σ
  have hU : ∀ ρ : CGProfile Unit Bool,
      cg_U (1 / 2) (fun (_ : Unit) (_ : Bool) => (0 : ℝ)) ρ = 0 := fun ρ => by
    simp [cg_U, cg_pathValue]
  have hspe : ∀ ρ : CGProfile Unit Bool,
      ls_IsSPE (1 / 2) (fun (_ : Unit) (_ : Bool) => (0 : ℝ)) Set.univ ρ :=
    fun ρ h => ⟨Set.mem_univ _, fun η => by simp only [hU]; norm_num⟩
  refine ⟨⟨⟨σ, hspe σ, hU σ⟩, ?_⟩, hspe σ, hU σ, fun hse => ?_⟩
  · rintro _ ⟨ρ, -, rfl⟩
    rw [hU]
  · have h1 := congrFun (hse ((), false) (by simp [σ])) []
    simp [σ, cg_cont] at h1

/-- LS, §24.10.1, p. 1040: infinite repetition of the one-period Nash outcome is
self-enforcing. -/
theorem aps_nash_selfEnforcing (q : X × Y) : ls_SelfEnforcing (fun _ : List (X × Y) => q) :=
  fun _ _ => rfl

end LS.CredibleGovernmentI

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Recursive strategies, best and worst SPE values, and attaining the worst

LS, §§24.11–24.14.3, pp. 1040–1050.

Recursive strategies are Miao's (`DynamicGames`, `CGRecursive`): `cg_recStrat zh zg Vf v` is the
profile of `(φ, v)` with `φ = (zʰ, zᵍ, V)`; the state map is `Vf` since `V` names the value set.

* Definition 11 and (24.11.1)–(24.11.3): `definition_24_11`, `eq_24_11_2`, `eq_24_11_3`.
* **Definition 12** (p. 1042). The "if" direction is false as printed (conditions (1)–(3) at the
  initial state only): `definition_24_12_counterexample` (Miao's counterexample, in Stokey's
  example at `δ = 0.9`). Proved: the corrected "if" direction, with the conditions at every state
  of a bounded set closed under `V` and promise keeping (`definition_24_12_if`), and the "only if"
  direction (`definition_24_12_only_if`).
* §24.12.1: Nash repetition as a recursive SPE (`rs_nash_recursive`).
* §24.12.2: under (24.12.1) the trigger strategy is a recursive SPE with value `v^b`
  (`eq_24_12_1`); (24.12.2) is the case of equality (`eq_24_12_2`).
* §24.12.3: the stick-and-carrot strategy (24.12.3)–(24.12.4) is an SPE with value `ṽ` when both
  the stick's and the carrot's incentive constraints hold (`eq_24_12_4`); the book imposes only
  the stick's, which does not suffice (`eq_24_12_4_counterexample`, Miao's counterexample at
  `δ = 0.9`); it is self-enforcing (`rs_stickCarrot_selfEnforcing`).
* §24.13: `V ⊆ [min_C r, r(x^R, y^R)]` (`rs_V_subset_Icc`); the worst value
  `v̲ = min_y r(h(y), H(h(y))) = min_y max_η r(h(y), η)` when the binding continuation `v₁` is an
  SPE value (`eq_24_13_3`, footnote 16); the best value is self-rewarding (`rs_vmax`); (24.13.4)
  (`eq_24_13_4`) and the bound on the temptation as `δ ↘ 0` (`rs_temptation_small_delta`); the
  four equations (24.13.5)–(24.13.8) (`eq_24_13_5`).
* §24.14: a recursive strategy that punishes every deviation with the worst value
  (`rs_punish`, `rs_punish_spe`); method 1's continuation values
  `v_{j+1} = (v_j − (1 − δ) r[h(y#), y#])/δ` (`rs_m1`, `rs_m1_closed`, `rs_m1_mono`,
  `rs_m1_unbounded`; step 2 of §24.14.1 is printed with `v₂` where `v₁` is meant); and
  methods 1–3 as SPEs attaining `v̲` (`rs_method1`, `rs_method2`, `rs_method3`), with the incentive
  constraints at the prescriptions of step 4 / `y**` / `ỹ` as explicit hypotheses (the book says
  only "it can be checked").
-/

namespace LS.CredibleGovernmentI

open Miao.DynamicGames

variable {X Y : Type*}

/-- **Definition 11** and (24.11.1) (LS, p. 1040): the outcome path of the recursive strategy
`(φ, v₁)` is `x_t = zʰ(v_t)`, `y_t = zᵍ(v_t)` with `v_{t+1} = V(v_t, x_t, y_t)`. -/
theorem definition_24_11 (zh : ℝ → X) (zg : ℝ → Y) (Vf : ℝ → X → Y → ℝ) (v : ℝ) (n : ℕ) :
    cg_path (cg_recStrat zh zg Vf v) n =
        (zh (cg_recSeq zh zg Vf v n), zg (cg_recSeq zh zg Vf v n)) ∧
      cg_recSeq zh zg Vf v 0 = v ∧
      cg_recSeq zh zg Vf v (n + 1) = Vf (cg_recSeq zh zg Vf v n)
        (zh (cg_recSeq zh zg Vf v n)) (zg (cg_recSeq zh zg Vf v n)) :=
  definition_21_4_5 zh zg Vf v n

/-- LS, (24.11.2), p. 1041: `V_g(φ, v) = (1 − δ) r(zʰ(v), zᵍ(v)) + δ V_g(φ, V[v, zʰ(v), zᵍ(v)])`. -/
theorem eq_24_11_2 {δ M : ℝ} {r : X → Y → ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) (zh : ℝ → X) (zg : ℝ → Y) (Vf : ℝ → X → Y → ℝ) (v : ℝ) :
    cg_U δ r (cg_recStrat zh zg Vf v) = (1 - δ) * r (zh v) (zg v) +
      δ * cg_U δ r (cg_recStrat zh zg Vf (Vf v (zh v) (zg v))) := by
  rw [cg_U_rec hδ0 hδ1 hM, cg_recStrat_cont_single]
  rfl

/-- LS, (24.11.3), p. 1041: if the states stay in a bounded set `S` on which promise keeping
`s = (1 − δ) r(zʰ(s), zᵍ(s)) + δ V(s, zʰ(s), zᵍ(s))` holds, then the state is a promised value:
`v = V_g(φ, v)`. -/
theorem eq_24_11_3 {δ M K : ℝ} {r : X → Y → ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) {zh : ℝ → X} {zg : ℝ → Y} {Vf : ℝ → X → Y → ℝ} {S : Set ℝ}
    (hK : ∀ s ∈ S, |s| ≤ K) (hinv : ∀ s ∈ S, ∀ ξ η, Vf s ξ η ∈ S)
    (hpk : ∀ s ∈ S, (1 - δ) * r (zh s) (zg s) + δ * Vf s (zh s) (zg s) = s) :
    ∀ v ∈ S, v = cg_U δ r (cg_recStrat zh zg Vf v) :=
  fun v hv => (cg_recStrat_value hδ0 hδ1 hM hK hinv hpk v hv).symm

/-- **Definition 12** (LS, p. 1042), "if" direction, corrected: if on a bounded set `S` of
states, closed under `V`, promise keeping and conditions (1) and (3) hold at every state, then from
every `v ∈ S` the recursive strategy is an SPE with value `v`. -/
theorem definition_24_12_if {δ M K : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {zh : ℝ → X} {zg : ℝ → Y} {Vf : ℝ → X → Y → ℝ}
    {S : Set ℝ} (hK : ∀ s ∈ S, |s| ≤ K) (hinv : ∀ s ∈ S, ∀ ξ η, Vf s ξ η ∈ S)
    (hpk : ∀ s ∈ S, (1 - δ) * r (zh s) (zg s) + δ * Vf s (zh s) (zg s) = s)
    (hC : ∀ s ∈ S, (zh s, zg s) ∈ C)
    (hIC : ∀ s ∈ S, ∀ η, (1 - δ) * r (zh s) η + δ * Vf s (zh s) η ≤ s) :
    ∀ v ∈ S, ls_IsSPE δ r C (cg_recStrat zh zg Vf v) ∧ cg_U δ r (cg_recStrat zh zg Vf v) = v := by
  intro v hv
  obtain ⟨h1, h2⟩ := cg_recursive_spe hδ0 hδ1 hM hK hinv hpk hC hIC v hv
  exact ⟨(definition_24_6 hδ0 hδ1 hM _).2 h1, h2⟩

/-- **Definition 12** (LS, p. 1042), "only if" direction: if the states are promised values
(promise keeping on a bounded set `S ∋ v` closed under `V`) and `(φ, v)` is an SPE, then
`v ∈ V`, (1) `(zʰ(v), zᵍ(v)) ∈ C`, (2) every `V(v, ξ, η) ∈ V` and (3) (24.11.4) holds. -/
theorem definition_24_12_only_if {δ M K : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {zh : ℝ → X} {zg : ℝ → Y} {Vf : ℝ → X → Y → ℝ}
    {S : Set ℝ} (hK : ∀ s ∈ S, |s| ≤ K) (hinv : ∀ s ∈ S, ∀ ξ η, Vf s ξ η ∈ S)
    (hpk : ∀ s ∈ S, (1 - δ) * r (zh s) (zg s) + δ * Vf s (zh s) (zg s) = s) {v : ℝ}
    (hv : v ∈ S) (hspe : ls_IsSPE δ r C (cg_recStrat zh zg Vf v)) :
    v ∈ ls_V δ r C ∧ (zh v, zg v) ∈ C ∧ (∀ ξ η, Vf v ξ η ∈ ls_V δ r C) ∧
      ∀ η, (1 - δ) * r (zh v) η + δ * Vf v (zh v) η ≤ v := by
  rw [aps_V_eq hδ0 hδ1 hM]
  exact cg_recursive_spe_only_if hδ0 hδ1 hM hK hinv hpk hv
    ((definition_24_6 hδ0 hδ1 hM _).1 hspe)

/-- **Definition 12** as printed is false in the "if" direction (LS, p. 1042). In Stokey's
example (Miao's Example 21.4.2) at `δ = 0.9`, the recursive strategy with `zʰ(8) = x_M`,
`zʰ(v) = x_H` otherwise, `zᵍ ≡ y_M`, `V(v, x, y) = 8` if `x = x_M` and `0` otherwise satisfies
`v = 8 ∈ V` and (1)–(3) at `v`, but is not an SPE: after `(x_H, y_M)` the state is `0` and the
prescribed `(x_H, y_M)` is not competitive. -/
theorem definition_24_12_counterexample :
    (8 : ℝ) ∈ ls_V (9 / 10) cg_r422 cg_C422 ∧ (cg_cexZh 8, (1 : Fin 3)) ∈ cg_C422 ∧
      (∀ y, cg_cexV 8 (cg_cexZh 8) y ∈ ls_V (9 / 10) cg_r422 cg_C422) ∧
      (8 : ℝ) = (1 - 9 / 10) * cg_r422 (cg_cexZh 8) 1 + 9 / 10 * cg_cexV 8 (cg_cexZh 8) 1 ∧
      (∀ y, (1 - 9 / 10) * cg_r422 (cg_cexZh 8) y + 9 / 10 * cg_cexV 8 (cg_cexZh 8) y ≤ 8) ∧
      ¬ ls_IsSPE (9 / 10) cg_r422 cg_C422 (cg_recStrat cg_cexZh (fun _ => 1) cg_cexV 8) := by
  have hδ0 : (0 : ℝ) ≤ 9 / 10 := by norm_num
  have hδ1 : (9 / 10 : ℝ) < 1 := by norm_num
  rw [aps_V_eq hδ0 hδ1 cg_r422_abs_le, definition_24_6 hδ0 hδ1 cg_r422_abs_le]
  exact cg_definition_21_4_5_counterexample

/-- LS, §24.12.1, p. 1044: `v₁ = v^N`, `zʰ ≡ x^N`, `zᵍ ≡ y^N`, `V ≡ v^N` is a recursive SPE with
value `v^N`; condition (3) collapses to `r(x^N, y^N) ≥ r(x^N, H(x^N))`. -/
theorem rs_nash_recursive {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {xN : X} {yN : Y} (hN : cg_IsNash C r xN yN) :
    ls_IsSPE δ r C (cg_recStrat (fun _ => xN) (fun _ => yN) (fun _ _ _ => r xN yN) (r xN yN)) ∧
      cg_U δ r (cg_recStrat (fun _ => xN) (fun _ => yN) (fun _ _ _ => r xN yN) (r xN yN)) =
        r xN yN := by
  have h1 : 0 ≤ 1 - δ := by linarith
  refine definition_24_12_if (S := {r xN yN}) (K := |r xN yN|) hδ0 hδ1 hM
    (fun s hs => by rw [hs]) (fun _ _ _ _ => rfl) (fun s hs => by rw [hs]; ring)
    (fun _ _ => hN.1) (fun s hs η => ?_) _ rfl
  rw [hs]
  have := hN.2 η
  nlinarith

/-- LS, (24.12.1), p. 1044 (Barro–Gordon, Stokey). With a Nash equilibrium `(x^N, y^N)`, a
competitive `(x^b, y^b)` with `v^b = r(x^b, y^b)`, `H(x^b)` a best response to `x^b`, and
`r(x^b, H(x^b)) − r(x^b, y^b) ≤ (δ/(1 − δ))(v^b − v^N)`, the recursive trigger strategy (play
`(x^b, y^b)` while the state is `v^b`, move to `v^N` after any other outcome) is an SPE with value
`v^b`. -/
theorem eq_24_12_1 {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) {xb xN : X} {yb yN Hb : Y} (hb : (xb, yb) ∈ C)
    (hN : cg_IsNash C r xN yN) (hH : ∀ η, r xb η ≤ r xb Hb)
    (h241 : r xb Hb - r xb yb ≤ δ / (1 - δ) * (r xb yb - r xN yN)) :
    ls_IsSPE δ r C (cg_recStrat (cg_trigZh (r xb yb) xb xN) (cg_trigZg (r xb yb) yb yN)
        (cg_trigV (r xb yb) (r xN yN) xb yb) (r xb yb)) ∧
      cg_U δ r (cg_recStrat (cg_trigZh (r xb yb) xb xN) (cg_trigZg (r xb yb) yb yN)
        (cg_trigV (r xb yb) (r xN yN) xb yb) (r xb yb)) = r xb yb := by
  have hIC : ∀ η, (1 - δ) * r xb η + δ * r xN yN ≤ r xb yb := by
    rw [eq_24_7_3 hδ1]
    exact fun η => (sub_le_sub_right (hH η) _).trans h241
  obtain ⟨h1, h2⟩ := example_21_4_5 hδ0 hδ1 hM hb hN.1 hN.2 hIC
  exact ⟨(definition_24_6 hδ0 hδ1 hM _).2 h1, h2⟩

/-- LS, (24.12.2), p. 1045: with `H(x^b)` a best response, the incentive constraint (24.12.1)
holds iff `v^b = r(x^b, y^b) ≥ (1 − δ) r(x^b, H(x^b)) + δ v^N`; the best value supportable by
reversion to Nash makes this an equality. -/
theorem eq_24_12_2 {δ : ℝ} {r : X → Y → ℝ} (hδ1 : δ < 1) (xb : X) (yb Hb : Y) (vN : ℝ) :
    r xb Hb - r xb yb ≤ δ / (1 - δ) * (r xb yb - vN) ↔
      (1 - δ) * r xb Hb + δ * vN ≤ r xb yb := by
  have h1 : 0 < 1 - δ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  constructor <;> intro h <;> nlinarith

/-- LS, (24.12.3)–(24.12.4), p. 1046, corrected. Let the stick `(x#, y#)` and the carrot
`(x^R, y^R)` be competitive, `v^R = r(x^R, y^R)` and `ṽ = (1 − δ) r(x#, y#) + δ v^R`. If the
stick's constraint (24.12.3) `ṽ ≥ (1 − δ) r(x#, η) + δṽ` and the carrot's constraint
`v^R ≥ (1 − δ) r(x^R, η) + δṽ` hold for all `η`, the stick-and-carrot strategy (24.12.4) is an
SPE with value `ṽ`. The book imposes only (24.12.3) (see `eq_24_12_4_counterexample`). -/
theorem eq_24_12_4 {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) {xR xs : X} {yR ys : Y} (hR : (xR, yR) ∈ C) (hs : (xs, ys) ∈ C)
    (hstick : ∀ η, (1 - δ) * r xs η + δ * ((1 - δ) * r xs ys + δ * r xR yR) ≤
      (1 - δ) * r xs ys + δ * r xR yR)
    (hcarrot : ∀ η, (1 - δ) * r xR η + δ * ((1 - δ) * r xs ys + δ * r xR yR) ≤ r xR yR) :
    ls_IsSPE δ r C (cg_recStrat (cg_scZh (r xR yR) xR xs) (cg_scZg (r xR yR) yR ys)
        (cg_scV (r xR yR) ((1 - δ) * r xs ys + δ * r xR yR) xR xs yR ys)
        ((1 - δ) * r xs ys + δ * r xR yR)) ∧
      cg_U δ r (cg_recStrat (cg_scZh (r xR yR) xR xs) (cg_scZg (r xR yR) yR ys)
        (cg_scV (r xR yR) ((1 - δ) * r xs ys + δ * r xR yR) xR xs yR ys)
        ((1 - δ) * r xs ys + δ * r xR yR)) = (1 - δ) * r xs ys + δ * r xR yR := by
  obtain ⟨h1, h2⟩ := example_21_4_6 hδ0 hδ1 hM hR hs hstick hcarrot
  exact ⟨(definition_24_6 hδ0 hδ1 hM _).2 h1, h2⟩

/-- The stick-and-carrot SPE of LS p. 1046 as printed is incomplete: in Stokey's example at
`δ = 0.9`, with the stick `(x_H, y_H)` and the carrot `(x_L, y_L)`,
`ṽ = 0.1 · 0 + 0.9 · 9.7 = 8.73` satisfies (24.12.3), but the strategy (24.12.4) is not an SPE:
in the carrot phase deviating to `y_M` pays `0.1 · 30 + 0.9 · 8.73 = 10.857 > 9.7`. -/
theorem eq_24_12_4_counterexample :
    (∀ η, (1 - 9 / 10) * cg_r422 0 η + 9 / 10 * ((1 - 9 / 10) * cg_r422 0 0 + 9 / 10 *
      cg_r422 2 2) ≤ (1 - 9 / 10) * cg_r422 0 0 + 9 / 10 * cg_r422 2 2) ∧
      ¬ ls_IsSPE (9 / 10) cg_r422 cg_C422 (cg_recStrat (cg_scZh (cg_r422 2 2) 2 0)
        (cg_scZg (cg_r422 2 2) 2 0)
        (cg_scV (cg_r422 2 2) ((1 - 9 / 10) * cg_r422 0 0 + 9 / 10 * cg_r422 2 2) 2 0 2 0)
        ((1 - 9 / 10) * cg_r422 0 0 + 9 / 10 * cg_r422 2 2)) := by
  rw [definition_24_6 (by norm_num) (by norm_num) cg_r422_abs_le]
  exact cg_example_21_4_6_counterexample

/-- LS, p. 1046: "the equilibrium is self-enforcing": after any deviation from the prescribed
first-period pair, the stick-and-carrot strategy restarts. -/
theorem rs_stickCarrot_selfEnforcing (vR vt : ℝ) (xR xs : X) (yR ys : Y) :
    ls_SelfEnforcing (cg_recStrat (cg_scZh vR xR xs) (cg_scZg vR yR ys)
      (cg_scV vR vt xR xs yR ys) vt) := by
  classical
  intro q hq
  rw [cg_recStrat_cont_single]
  congr 1
  unfold cg_scV
  have hq' : ¬ (q.1 = cg_scZh vR xR xs vt ∧ q.2 = cg_scZg vR yR ys vt) := by
    rintro ⟨h1, h2⟩
    exact hq (Prod.ext h1 h2)
  simp only [hq', ↓reduceIte]

/-- LS, §24.13, claim 1, p. 1047: `V ⊆ [min_{(x, y) ∈ C} r(x, y), r(x^R, y^R)]`. -/
theorem rs_V_subset_Icc {δ M a : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (ha : ∀ q ∈ C, a ≤ r q.1 q.2) {xR : X} {yR : Y}
    (hR : cg_IsRamsey C r xR yR) : ls_V δ r C ⊆ Set.Icc a (r xR yR) := by
  rw [aps_V_eq hδ0 hδ1 hM]
  exact cg_V_subset_Icc hδ0 hδ1 hM fun q hq => ⟨ha q hq, hR.2 q hq⟩

/-- LS, (24.13.1)–(24.13.3) and footnote 16, p. 1047. Let `(x#, y#) ∈ C` with
`c = r(x#, H(x#)) = max_η r(x#, η)`, and suppose every competitive `(x, y)` has a deviation worth
at least `c` (`c = min_y max_η r(h(y), η)`). If the continuation `v₁` that makes the incentive
constraint bind, `(1 − δ) r(x#, y#) + δ v₁ = c`, is an SPE value, then `c` is the worst SPE
value `v̲`. -/
theorem eq_24_13_3 {δ M c v₁ : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {xs : X} {ys : Y} (hs : (xs, ys) ∈ C)
    (hcle : ∀ η, r xs η ≤ c) (hlow : ∀ x y, (x, y) ∈ C → ∃ η, c ≤ r x η)
    (hv1 : v₁ ∈ ls_V δ r C) (heq : (1 - δ) * r xs ys + δ * v₁ = c) :
    IsLeast (ls_V δ r C) c := by
  rw [aps_V_eq hδ0 hδ1 hM] at hv1 ⊢
  exact cg_vmin_eq hδ0 hδ1 hM hs hcle hlow hv1 heq

/-- LS, footnote 16, p. 1047: every SPE value is at least `min_y max_η r(h(y), η)`; here, at
least any `c` such that every competitive `(x, y)` has a deviation `η` with `r(x, η) ≥ c`. -/
theorem rs_V_lower {δ M c : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) (hc : ∀ x y, (x, y) ∈ C → ∃ η, c ≤ r x η) :
    ∀ v ∈ ls_V δ r C, c ≤ v := by
  rw [aps_V_eq hδ0 hδ1 hM]
  exact cg_V_lower hδ0 hδ1 hM hc

/-- LS, p. 1048: the best SPE is self-rewarding. Every competitive `(x, y)` with
`r(x, y) ≥ (1 − δ) r(x, η) + δ v̲` for all `η` gives an SPE value `r(x, y)`, and a greatest SPE
value `v̄` is the largest such `r(x, y)`. -/
theorem rs_vmax {δ M vmin vmax : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (hmin : IsLeast (ls_V δ r C) vmin) :
    {v | ∃ x y, (x, y) ∈ C ∧ (∀ η, (1 - δ) * r x η + δ * vmin ≤ r x y) ∧ v = r x y} ⊆
        ls_V δ r C ∧
      (IsGreatest (ls_V δ r C) vmax → IsGreatest
        {v | ∃ x y, (x, y) ∈ C ∧ (∀ η, (1 - δ) * r x η + δ * vmin ≤ r x y) ∧ v = r x y}
        vmax) := by
  rw [aps_V_eq hδ0 hδ1 hM] at hmin ⊢
  exact cg_vmax hδ0 hδ1 hM hmin

/-- LS, (24.13.4), p. 1048: solving
`(1 − δ) r[h(y), y] + δ v₁ = (1 − δ) r{h(y), H[h(y)]} + δ v̲` for `v₁` gives
`v₁ = ((1 − δ)/δ)(r{h(y), H[h(y)]} − r[h(y), y]) + v̲`. -/
theorem eq_24_13_4 {δ rmin rdev v₁ vmin : ℝ} (hδ : δ ≠ 0) :
    (1 - δ) * rmin + δ * v₁ = (1 - δ) * rdev + δ * vmin ↔
      v₁ = (1 - δ) / δ * (rdev - rmin) + vmin :=
  cg_v1_formula hδ

/-- LS, p. 1048, after (24.13.4): if `v₁ ≤ v̄`, the temptation `r{h(y), H[h(y)]} − r[h(y), y]` is
at most `(δ/(1 − δ))(v̄ − v̲)`, which vanishes as `δ ↘ 0`. -/
theorem rs_temptation_small_delta {δ rmin rdev v₁ vmin vmax : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hv1 : v₁ = (1 - δ) / δ * (rdev - rmin) + vmin) (hle : v₁ ≤ vmax) :
    rdev - rmin ≤ δ / (1 - δ) * (vmax - vmin) := by
  have h1 : 0 < 1 - δ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  have h2 : (1 - δ) / δ * (rdev - rmin) ≤ vmax - vmin := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ0] at h2
  linarith

/-- LS, (24.13.5)–(24.13.8), p. 1049: if `(x̲, y̲)`, `(x̄, ȳ)` are competitive,
`v̲ ≥ r(x̲, η)` for all `η` (`v̲ = r(h(y̲), H(h(y̲)))`),
`v̄ = ((1 − δ)/δ)(v̲ − r(x̲, y̲)) + v̲`, `v̄ = r(x̄, ȳ)` and
`v̄ ≥ (1 − δ) r(x̄, η) + δ v̲` for all `η`, then `v̲` and `v̄` are SPE values. -/
theorem eq_24_13_5 {δ M vmin vmax : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {xmin xmax : X} {ymin ymax : Y}
    (hCmin : (xmin, ymin) ∈ C) (hCmax : (xmax, ymax) ∈ C) (hH : ∀ η, r xmin η ≤ vmin)
    (h2 : vmax = (1 - δ) / δ * (vmin - r xmin ymin) + vmin) (h3 : vmax = r xmax ymax)
    (h4 : ∀ η, (1 - δ) * r xmax η + δ * vmin ≤ r xmax ymax) :
    vmin ∈ ls_V δ r C ∧ vmax ∈ ls_V δ r C := by
  rw [aps_V_eq hδ0.le hδ1 hM]
  exact cg_four_equations hδ0 hδ1 hM hCmin hCmax hH h2 h3 h4

open Classical in
/-- The recursive strategy that prescribes `z(s)` at the state `s`, moves to `n(s)` after `z(s)`
and to the worst value `v̲` after any other outcome (LS, §24.14). -/
noncomputable def rs_punish (z : ℝ → X × Y) (n : ℝ → ℝ) (vmin : ℝ) : ℝ → CGProfile X Y :=
  cg_recStrat (fun s => (z s).1) (fun s => (z s).2)
    (fun s x y => if (x, y) = z s then n s else vmin)

/-- LS, §24.14: on a bounded set `S ∋ v̲` of states closed under `n`, if every prescription is
competitive, promises are kept (`s = (1 − δ) r(z(s)) + δ n(s)`) and deviations punished with `v̲`
do not pay (`(1 − δ) r(z(s)₁, η) + δ v̲ ≤ s`), then from every `s ∈ S` the strategy `rs_punish`
is an SPE with value `s`. -/
theorem rs_punish_spe {δ M vmin : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {S : Set ℝ} (hSb : Bornology.IsBounded S)
    {z : ℝ → X × Y} {n : ℝ → ℝ} (hvmin : vmin ∈ S) (hn : ∀ s ∈ S, n s ∈ S)
    (hC : ∀ s ∈ S, z s ∈ C) (hpk : ∀ s ∈ S, (1 - δ) * r (z s).1 (z s).2 + δ * n s = s)
    (hIC : ∀ s ∈ S, ∀ η, (1 - δ) * r (z s).1 η + δ * vmin ≤ s) :
    ∀ s ∈ S, ls_IsSPE δ r C (rs_punish z n vmin s) ∧ cg_U δ r (rs_punish z n vmin s) = s := by
  classical
  obtain ⟨K, hK⟩ := isBounded_iff_forall_norm_le.1 hSb
  have hz : ∀ s, ((z s).1, (z s).2) = z s := fun s => rfl
  refine definition_24_12_if (K := K) hδ0 hδ1 hM (fun s hs => by
      have := hK s hs; rwa [Real.norm_eq_abs] at this)
    (fun s hs ξ η => ?_) (fun s hs => ?_) (fun s hs => hC s hs) (fun s hs η => ?_)
  · split_ifs
    · exact hn s hs
    · exact hvmin
  · simp only [hz, ↓reduceIte]
    exact hpk s hs
  · split_ifs with h
    · have : η = (z s).2 := by rw [← h]
      rw [this]
      exact (hpk s hs).le
    · exact hIC s hs η

/-- The continuation values of method 1 (LS, §24.14.1, steps 1–3, p. 1050): `v₀ = v̲` and
`v_j = (1 − δ) r[h(y#), y#] + δ v_{j+1}`, i.e. `v_{j+1} = (v_j − (1 − δ) r#)/δ`. (Step 2 is
printed "solve `v̲ = (1 − δ) r[h(y#), y#] + δ v₂` for `v₁`"; it should read `δ v₁`.) -/
noncomputable def rs_m1 (δ rs v0 : ℝ) : ℕ → ℝ
  | 0 => v0
  | j + 1 => (rs_m1 δ rs v0 j - (1 - δ) * rs) / δ

/-- Method 1: promise keeping `v_j = (1 − δ) r# + δ v_{j+1}`, and the closed form
`v_j = r# + (v̲ − r#)/δʲ`. -/
theorem rs_m1_closed {δ rs v0 : ℝ} (hδ : δ ≠ 0) (j : ℕ) :
    rs_m1 δ rs v0 j = (1 - δ) * rs + δ * rs_m1 δ rs v0 (j + 1) ∧
      rs_m1 δ rs v0 j = rs + (v0 - rs) / δ ^ j := by
  refine ⟨?_, ?_⟩
  · simp only [rs_m1]
    field_simp
    ring
  · induction j with
    | zero => simp [rs_m1]
    | succ j ih =>
      simp only [rs_m1, ih]
      field_simp
      ring

/-- Method 1: if `v̲ ≥ r#` the continuation values increase, `v̲ = v₀ ≤ v₁ ≤ ⋯`. -/
theorem rs_m1_mono {δ rs v0 : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hv : rs ≤ v0) (j : ℕ) :
    v0 ≤ rs_m1 δ rs v0 j ∧ rs_m1 δ rs v0 j ≤ rs_m1 δ rs v0 (j + 1) := by
  have key : ∀ j, rs ≤ rs_m1 δ rs v0 j → rs_m1 δ rs v0 j ≤ rs_m1 δ rs v0 (j + 1) := by
    intro j hj
    simp only [rs_m1]
    rw [le_div_iff₀ hδ0]
    nlinarith
  have hge : ∀ j, v0 ≤ rs_m1 δ rs v0 j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (key j (hv.trans ih))
  exact ⟨hge j, key j (hv.trans (hge j))⟩

/-- Method 1, step 3 terminates: if `v̲ > r#`, the continuation values eventually exceed any
bound `v̄` (they grow geometrically). -/
theorem rs_m1_unbounded {δ rs v0 : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hv : rs < v0) (B : ℝ) :
    ∃ j, B < rs_m1 δ rs v0 j := by
  have ha : 0 < (v0 - rs) / (|B - rs| + 1) := div_pos (by linarith) (by positivity)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one ha hδ1
  refine ⟨j, ?_⟩
  rw [(rs_m1_closed hδ0.ne' j).2]
  have hp : 0 < δ ^ j := pow_pos hδ0 j
  have h1 : |B - rs| + 1 < (v0 - rs) / δ ^ j := by
    rw [lt_div_iff₀ hp]
    rw [lt_div_iff₀ (by positivity)] at hj
    linarith
  linarith [le_abs_self (B - rs)]

/-- **Method 1** (LS, §24.14.1, p. 1050). Let `(x#, y#)` be competitive with
`r(x#, η) ≤ v̲` for all `η` (`v̲ = r(x#, H(x#))`), and let `v_j` be the continuation values of
steps 2–3 (`rs_m1`) up to `j = J`. At step 4 suppose `v_J = (1 − δ) r(x̃, ỹ) + δ v̄` with
`(x̃, ỹ)` competitive, and that `v̄ = r(x̄, ȳ)` is supported by repeating a competitive `(x̄, ȳ)`
(step 5). If the prescriptions `(x̃, ỹ)` and `(x̄, ȳ)` satisfy their incentive constraints with
punishment `v̲`, the resulting recursive strategy is an SPE with value `v̲`. -/
theorem rs_method1 {δ M vmin vbar : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {xs xt xb : X} {ys yt yb : Y}
    (hsC : (xs, ys) ∈ C) (hH : ∀ η, r xs η ≤ vmin) (J : ℕ) (ht : (xt, yt) ∈ C)
    (h4 : (1 - δ) * r xt yt + δ * vbar = rs_m1 δ (r xs ys) vmin J)
    (hIC4 : ∀ η, (1 - δ) * r xt η + δ * vmin ≤ rs_m1 δ (r xs ys) vmin J)
    (hb : (xb, yb) ∈ C) (hvb : r xb yb = vbar)
    (hICb : ∀ η, (1 - δ) * r xb η + δ * vmin ≤ vbar) :
    ∃ σ, ls_IsSPE δ r C σ ∧ cg_U δ r σ = vmin := by
  classical
  set v : ℕ → ℝ := rs_m1 δ (r xs ys) vmin with hv
  have hrs : r xs ys ≤ vmin := hH ys
  have hmono : ∀ j, vmin ≤ v j := fun j => (rs_m1_mono hδ0 hδ1 hrs j).1
  set S : Set ℝ := (v '' Set.Iic J) ∪ {vbar} with hS
  set P : ℝ → Prop := fun s => ∃ j < J, s = v j with hP
  let z : ℝ → X × Y := fun s => if P s then (xs, ys) else if s = v J then (xt, yt) else (xb, yb)
  let n : ℝ → ℝ := fun s => if P s then (s - (1 - δ) * r xs ys) / δ else vbar
  have hSb : Bornology.IsBounded S :=
    ((Set.finite_Iic J).image v |>.union (Set.finite_singleton vbar)).isBounded
  have hv0 : vmin ∈ S := Or.inl ⟨0, Nat.zero_le J, rfl⟩
  have hcase : ∀ s ∈ S, P s ∨ (¬ P s ∧ s = v J) ∨ (¬ P s ∧ s ≠ v J ∧ s = vbar) := by
    intro s hs
    by_cases hp : P s
    · exact Or.inl hp
    · rcases hs with ⟨j, hj, rfl⟩ | hs
      · have hjJ : j = J := by
          by_contra hne
          exact hp ⟨j, lt_of_le_of_ne hj hne, rfl⟩
        exact Or.inr (Or.inl ⟨hp, by rw [hjJ]⟩)
      · by_cases hJ : s = v J
        · exact Or.inr (Or.inl ⟨hp, hJ⟩)
        · exact Or.inr (Or.inr ⟨hp, hJ, hs⟩)
  have hzP : ∀ s, P s → z s = (xs, ys) := fun s h => by simp only [z, h, ↓reduceIte]
  have hnP : ∀ s, P s → n s = (s - (1 - δ) * r xs ys) / δ := fun s h => by
    simp only [n, h, ↓reduceIte]
  have hzJ : ∀ s, ¬ P s → s = v J → z s = (xt, yt) := fun s h h' => by
    subst h'; simp only [z, h, ↓reduceIte]
  have hzb : ∀ s, ¬ P s → s ≠ v J → z s = (xb, yb) := fun s h h' => by
    simp only [z, h, h', ↓reduceIte]
  have hnb : ∀ s, ¬ P s → n s = vbar := fun s h => by simp only [n, h, ↓reduceIte]
  have hspe := rs_punish_spe (C := C) (z := z) (n := n) hδ0.le hδ1 hM hSb hv0
    (fun s hs => by
      rcases hcase s hs with hp | ⟨hp, -⟩ | ⟨hp, -, -⟩
      · obtain ⟨j, hj, rfl⟩ := hp
        rw [hnP _ ⟨j, hj, rfl⟩]
        exact Or.inl ⟨j + 1, hj, rfl⟩
      · rw [hnb s hp]; exact Or.inr rfl
      · rw [hnb s hp]; exact Or.inr rfl)
    (fun s hs => by
      rcases hcase s hs with hp | ⟨hp, hJ⟩ | ⟨hp, hJ, -⟩
      · rw [hzP s hp]; exact hsC
      · rw [hzJ s hp hJ]; exact ht
      · rw [hzb s hp hJ]; exact hb)
    (fun s hs => by
      rcases hcase s hs with hp | ⟨hp, hJ⟩ | ⟨hp, hJ, hsb⟩
      · rw [hzP s hp, hnP s hp]
        field_simp
        ring
      · rw [hzJ s hp hJ, hnb s hp, hJ]; exact h4
      · rw [hzb s hp hJ, hnb s hp, hsb, hvb]; ring)
    (fun s hs η => by
      rcases hcase s hs with hp | ⟨hp, hJ⟩ | ⟨hp, hJ, hsb⟩
      · rw [hzP s hp]
        obtain ⟨j, -, rfl⟩ := hp
        have := hH η
        have h1 : 0 ≤ 1 - δ := by linarith
        nlinarith [hmono j]
      · rw [hzJ s hp hJ, hJ]; exact hIC4 η
      · rw [hzb s hp hJ, hsb]; exact hICb η)
    vmin hv0
  exact ⟨_, hspe⟩

/-- **Method 2** (LS, §24.14.2, p. 1050): as method 1, but stop at the first `J` at which the
continuation value `v_J = v** = r[h(y**), y**]` can be kept forever by repeating
`(x**, y**)`; if `(x**, y**)` satisfies its incentive constraint with punishment `v̲`, the
strategy is an SPE with value `v̲`. -/
theorem rs_method2 {δ M vmin : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {xs xss : X} {ys yss : Y}
    (hsC : (xs, ys) ∈ C) (hH : ∀ η, r xs η ≤ vmin) (J : ℕ) (hss : (xss, yss) ∈ C)
    (hv : r xss yss = rs_m1 δ (r xs ys) vmin J)
    (hIC : ∀ η, (1 - δ) * r xss η + δ * vmin ≤ rs_m1 δ (r xs ys) vmin J) :
    ∃ σ, ls_IsSPE δ r C σ ∧ cg_U δ r σ = vmin :=
  rs_method1 hδ0 hδ1 hM hsC hH J hss (by rw [hv]; ring) hIC hss hv hIC

/-- **Method 3** (LS, §24.14.3, p. 1050): from `v̲` play the stick `(x#, y#)` with the binding
continuation `v₁` (`(1 − δ) r(x#, y#) + δ v₁ = v̲`), then repeat a competitive `(x̃, ỹ)` with
`r(x̃, ỹ) = v₁` forever. If `(x̃, ỹ)` satisfies its incentive constraint with punishment `v̲`
(the book: "it can be checked"), this is an SPE with value `v̲`. -/
theorem rs_method3 {δ M vmin v₁ : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {xs xt : X} {ys yt : Y}
    (hsC : (xs, ys) ∈ C) (hH : ∀ η, r xs η ≤ vmin) (h1 : (1 - δ) * r xs ys + δ * v₁ = vmin)
    (ht : (xt, yt) ∈ C) (hv : r xt yt = v₁) (hIC : ∀ η, (1 - δ) * r xt η + δ * vmin ≤ v₁) :
    ∃ σ, ls_IsSPE δ r C σ ∧ cg_U δ r σ = vmin := by
  have h1' : 0 ≤ 1 - δ := by linarith
  refine rs_method1 hδ0 hδ1 hM hsC hH 0 hsC h1 (fun η => ?_) ht hv hIC
  have := hH η
  simp only [rs_m1]
  nlinarith

end LS.CredibleGovernmentI

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The repeated taxation example

LS, §24.14.4, pp. 1051–1052: the taxation economy of §24.3.1 repeated forever, with the tax
rates restricted to `Y = [0, τ̄]`, `τ̄ = 1 − α − ε < 1 − α`, and `X = [0, 1]` (`taxr_X`, `taxr_Y`,
`taxr_r`, `taxr_C`). The book's parameters are `α = 0.3`, `δ = 0.8`, `τ̄ = 0.6`.

* `taxr_nash_iff`: for `1/2 ≤ τ̄ < 1 − α` the unique Nash equilibrium is `τ = 1/2`
  ("the model exhibits a unique Nash equilibrium with `τ = 0.5`").
* `taxr_V_lower`: every SPE value is at least `v̲ = r(ℓ(τ̄), 1/2) = min_y max_η r(h(y), η)`
  (`r(ℓ, 1/2)` decreases in `ℓ` and `ℓ` increases in `τ`), and `v̲ = max_η r(ℓ(τ̄), η)`.
* `taxr_worst_value`: if `(1 − δ) v^N + δ v̲ ≤ (1 − δ) W^c(τ̄) + δ v^N`, the interval `[v̲, v^N]` is
  self-generating, so it consists of SPE values and `v̲` is the worst SPE value.
* `taxr_book_worst`: at the book's parameters the condition holds, `v̲ = 3/4 + 2 log(17/40)`
  (`≈ −0.9613`) is the worst SPE value, `v^N = W^c(1/2) = 3/5 − 2 log 2` (`≈ −0.7863`), and
  `W^c(τ̄) = 3/4 + log(9/50)`.
* `taxr_book_abreu`: Abreu's value `v_abreu = (1 − δ) W^c(τ̄) + δ v^R` exceeds `v^N` for every
  Ramsey value `v^R` on `[0, τ̄]` ("Abreu's stick-and-carrot strategy fails to attain a value
  lower than the repeated Nash outcome").
* `taxr_nash_reversion_cutoff`: reversion to Nash supports a Ramsey plan `τ^R` iff
  `δ ≥ G/(G + v^R − v^N)` with `G = r(ℓ(τ^R), 1/2) − W^c(τ^R)` the one-shot gain. With the
  section's numbers this cutoff is about `0.2647`, not the printed `0.2194` (a numerical
  recomputation, recorded in the corrections; the decimal is not proved here).
-/

namespace LS.CredibleGovernmentI

open Miao.DynamicGames

/-- Household actions `X = [0, 1]` (leisure). -/
abbrev taxr_X : Type := Set.Icc (0 : ℝ) 1

/-- Government actions `Y = [0, τ̄]` (tax rates). -/
abbrev taxr_Y (τb : ℝ) : Type := Set.Icc (0 : ℝ) τb

/-- The government's return on `X × Y`. -/
noncomputable def taxr_r (α τb : ℝ) (x : taxr_X) (y : taxr_Y τb) : ℝ := tax_r α x y

/-- The competitive equilibria `x = ℓ(τ)`. -/
def taxr_C (α τb : ℝ) : Set (taxr_X × taxr_Y τb) := {q | (q.1 : ℝ) = tax_ell α q.2}

theorem taxr_abs_log_le {α a : ℝ} (hα : 0 < α) (ha : α ≤ a) (ha2 : a ≤ 2) :
    |Real.log a| ≤ 1 + |Real.log α| := by
  have hapos : 0 < a := hα.trans_le ha
  rw [abs_le]
  constructor
  · have := Real.log_le_log hα ha
    linarith [neg_abs_le (Real.log α)]
  · have := Real.log_le_sub_one_of_pos hapos
    linarith [abs_nonneg (Real.log α)]

/-- The return is bounded: `|r| ≤ 3 + 2 |log α|` on `[0, 1] × [0, τ̄]` (`τ̄ ≤ 1`). -/
theorem taxr_abs_le {α τb : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (hτb : τb ≤ 1)
    (x : taxr_X) (y : taxr_Y τb) : |taxr_r α τb x y| ≤ 3 + 2 * |Real.log α| := by
  obtain ⟨x, hx0, hx1⟩ := x
  obtain ⟨y, hy0, hy1⟩ := y
  unfold taxr_r tax_r tax_u
  simp only
  have h1 := taxr_abs_log_le (a := α + (1 - y) * (1 - x)) hα (by nlinarith) (by nlinarith)
  have h2 := taxr_abs_log_le (a := α + y * (1 - x)) hα (by nlinarith) (by nlinarith)
  have h3 : |x| ≤ 1 := abs_le.2 ⟨by linarith, hx1⟩
  calc |x + Real.log (α + (1 - y) * (1 - x)) + Real.log (α + y * (1 - x))|
      ≤ |x| + |Real.log (α + (1 - y) * (1 - x))| + |Real.log (α + y * (1 - x))| :=
        abs_add_three _ _ _
    _ ≤ 3 + 2 * |Real.log α| := by linarith

/-- LS, §24.14.4, p. 1051: with `1/2 ≤ τ̄ < 1 − α`, `(x, τ)` is a Nash equilibrium iff `τ = 1/2`
(and then `x = ℓ(1/2)`). -/
theorem taxr_nash_iff {α τb : ℝ} (hα : 0 < α) (hτb : 1 / 2 ≤ τb) (hτb2 : τb < 1 - α)
    (x : taxr_X) (y : taxr_Y τb) :
    cg_IsNash (taxr_C α τb) (taxr_r α τb) x y ↔ (y : ℝ) = 1 / 2 ∧ (x : ℝ) = tax_ell α (1 / 2) := by
  obtain ⟨x, hx0, hx1⟩ := x
  obtain ⟨y, hy0, hy1⟩ := y
  have hlt : ∀ t, t ≤ τb → tax_ell α t < 1 := fun t ht => tax_ell_lt_one hα (by linarith)
  constructor
  · rintro ⟨hC, hmax⟩
    have hx : x = tax_ell α y := hC
    simp only
    by_contra hne
    have hy : y ≠ 1 / 2 := fun h => hne ⟨h, by rw [hx, h]⟩
    have h1 := ((tax_best_response hα).1 (hx ▸ hlt y hy1) y hy0 (by linarith)).2 hy
    have h2 := hmax ⟨1 / 2, by norm_num, hτb⟩
    unfold taxr_r at h2
    simp only at h2
    linarith
  · rintro ⟨hy, hx⟩
    simp only at hy hx
    subst hy
    refine ⟨hx, fun η => ?_⟩
    obtain ⟨η, hη0, hη1⟩ := η
    unfold taxr_r
    simp only
    rw [hx]
    exact ((tax_best_response hα).1 (hlt _ hτb) η hη0 (by linarith)).1

/-- LS, §24.14.4 and footnote 16: `v̲ = r(ℓ(τ̄), 1/2)` is the government's best one-period return
given `ℓ(τ̄)`, and every SPE value is at least `v̲` (`v̲ = min_y max_η r(h(y), η)`). -/
theorem taxr_V_lower {α τb δ : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (hτb : 1 / 2 ≤ τb)
    (hτb2 : τb < 1 - α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∀ η, 0 ≤ η → η ≤ τb → tax_r α (tax_ell α τb) η ≤ tax_r α (tax_ell α τb) (1 / 2)) ∧
      ∀ v ∈ ls_V δ (taxr_r α τb) (taxr_C α τb), tax_r α (tax_ell α τb) (1 / 2) ≤ v := by
  have hτ1 : τb ≤ 1 := by linarith
  refine ⟨fun η hη0 hη1 => ((tax_best_response hα).1 (tax_ell_lt_one hα hτb2) η hη0
    (by linarith)).1, ?_⟩
  refine rs_V_lower hδ0 hδ1 (taxr_abs_le hα hα2 hτ1) ?_
  rintro ⟨x, hx0, hx1⟩ ⟨y, hy0, hy1⟩ hC
  have hx : x = tax_ell α y := hC
  refine ⟨⟨1 / 2, by norm_num, hτb⟩, ?_⟩
  unfold taxr_r
  simp only
  rw [hx]
  refine tax_r_half_antitone hα hα2 (tax_ell_nonneg hα y) ?_ (tax_ell_le_one hα τb)
  rw [tax_ell_interior (by linarith), tax_ell_interior (by linarith)]
  exact div_le_div_of_nonneg_left hα.le (by linarith) (by linarith)

/-- LS, §24.14.4: if `(1 − δ) v^N + δ v̲ ≤ (1 − δ) W^c(τ̄) + δ v^N`, with `v̲ = r(ℓ(τ̄), 1/2)` and
`v^N = W^c(1/2)`, the interval `[v̲, v^N]` is self-generating: each value is supported either by
the stick `τ̄` or by the Nash tax `1/2`, with `v̲` as the punishment. Hence every value in
`[v̲, v^N]` is an SPE value and `v̲` is the worst SPE value. -/
theorem taxr_worst_value {α τb δ : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (hτb : 1 / 2 ≤ τb)
    (hτb2 : τb < 1 - α) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcov : (1 - δ) * tax_Wc α (1 / 2) + δ * tax_r α (tax_ell α τb) (1 / 2) ≤
      (1 - δ) * tax_Wc α τb + δ * tax_Wc α (1 / 2)) :
    Set.Icc (tax_r α (tax_ell α τb) (1 / 2)) (tax_Wc α (1 / 2)) ⊆
        ls_V δ (taxr_r α τb) (taxr_C α τb) ∧
      IsLeast (ls_V δ (taxr_r α τb) (taxr_C α τb)) (tax_r α (tax_ell α τb) (1 / 2)) := by
  have hτ1 : τb ≤ 1 := by linarith
  set vl := tax_r α (tax_ell α τb) (1 / 2) with hvl
  set vN := tax_Wc α (1 / 2) with hvN
  set Wb := tax_Wc α τb with hWb
  have hM := taxr_abs_le (τb := τb) hα hα2 hτ1
  obtain ⟨hbr, hlow⟩ := taxr_V_lower hα hα2 hτb hτb2 hδ0.le hδ1
  have hWl : Wb ≤ vl := hbr τb (by linarith) le_rfl
  let ys : taxr_Y τb := ⟨τb, by linarith, le_rfl⟩
  let xs : taxr_X := ⟨tax_ell α τb, tax_ell_nonneg hα τb, tax_ell_le_one hα τb⟩
  let yh : taxr_Y τb := ⟨1 / 2, by norm_num, hτb⟩
  let xh : taxr_X := ⟨tax_ell α (1 / 2), tax_ell_nonneg hα _, tax_ell_le_one hα _⟩
  have hsC : (xs, ys) ∈ taxr_C α τb := rfl
  have hhC : (xh, yh) ∈ taxr_C α τb := rfl
  have hNash : ∀ η : taxr_Y τb, taxr_r α τb xh η ≤ vN :=
    fun η => ((taxr_nash_iff hα hτb hτb2 xh yh).2 ⟨rfl, rfl⟩).2 η
  have hstick : ∀ η : taxr_Y τb, taxr_r α τb xs η ≤ vl :=
    fun η => hbr η.1 η.2.1 η.2.2
  have hrs : taxr_r α τb xs ys = Wb := rfl
  have hrh : taxr_r α τb xh yh = vN := rfl
  have h1 : 0 < 1 - δ := by linarith
  have hSG : ls_SelfGenerating δ (taxr_r α τb) (taxr_C α τb) (Set.Icc vl vN) := by
    rintro v ⟨hv0, hv1⟩
    rcases le_or_gt v ((1 - δ) * Wb + δ * vN) with hcase | hcase
    · refine ⟨xs, ys, (v - (1 - δ) * Wb) / δ, vl, ⟨hsC, ⟨?_, ?_⟩, ⟨le_rfl, hv0.trans hv1⟩,
        fun η => ?_⟩, ?_⟩
      · rw [le_div_iff₀ hδ0]; nlinarith
      · rw [div_le_iff₀ hδ0]; linarith
      · rw [hrs, mul_div_cancel₀ _ hδ0.ne']
        have := mul_le_mul_of_nonneg_left (hstick η) h1.le
        linarith
      · rw [hrs, mul_div_cancel₀ _ hδ0.ne']; ring
    · refine ⟨xh, yh, (v - (1 - δ) * vN) / δ, vl, ⟨hhC, ⟨?_, ?_⟩, ⟨le_rfl, hv0.trans hv1⟩,
        fun η => ?_⟩, ?_⟩
      · rw [le_div_iff₀ hδ0]; linarith
      · rw [div_le_iff₀ hδ0]; nlinarith
      · rw [hrh, mul_div_cancel₀ _ hδ0.ne']
        have := mul_le_mul_of_nonneg_left (hNash η) h1.le
        have h2 : δ * vl ≤ v - (1 - δ) * vN := by linarith
        linarith
      · rw [hrh, mul_div_cancel₀ _ hδ0.ne']; ring
  have hb : Bornology.IsBounded (Set.Icc vl vN) := Metric.isBounded_Icc vl vN
  have hsub : Set.Icc vl vN ⊆ ls_V δ (taxr_r α τb) (taxr_C α τb) :=
    hSG.trans (theorem_24_1 hδ0.le hδ1 hM hb hSG)
  refine ⟨hsub, hsub ⟨le_rfl, ?_⟩, hlow⟩
  have := hbr (1 / 2) (by norm_num) hτb
  have e : tax_r α (tax_ell α τb) (1 / 2) ≤ tax_r α (tax_ell α (1 / 2)) (1 / 2) := by
    refine tax_r_half_antitone hα hα2 (tax_ell_nonneg hα _) ?_ (tax_ell_le_one hα τb)
    rw [tax_ell_interior (by linarith), tax_ell_interior (by linarith)]
    exact div_le_div_of_nonneg_left hα.le (by linarith) (by linarith)
  exact e

/-- **The numerical example** (LS, §24.14.4, p. 1051), at `α = 0.3`, `δ = 0.8`, `τ̄ = 0.6`:
`v^N = W^c(1/2) = 3/5 − 2 log 2` (`≈ −0.7863`), `W^c(τ̄) = 3/4 + log(9/50)` (`≈ −0.9648`),
`v̲ = r(ℓ(τ̄), 1/2) = 3/4 + 2 log(17/40)` (`≈ −0.9613`), and `v̲` is the worst SPE value, with every
value in `[v̲, v^N]` an SPE value. -/
theorem taxr_book_worst :
    tax_Wc (3 / 10) (1 / 2) = 3 / 5 - 2 * Real.log 2 ∧
      tax_Wc (3 / 10) (3 / 5) = 3 / 4 + Real.log (9 / 50) ∧
      tax_r (3 / 10) (tax_ell (3 / 10) (3 / 5)) (1 / 2) = 3 / 4 + 2 * Real.log (17 / 40) ∧
      Set.Icc (3 / 4 + 2 * Real.log (17 / 40)) (3 / 5 - 2 * Real.log 2) ⊆
        ls_V (4 / 5) (taxr_r (3 / 10) (3 / 5)) (taxr_C (3 / 10) (3 / 5)) ∧
      IsLeast (ls_V (4 / 5) (taxr_r (3 / 10) (3 / 5)) (taxr_C (3 / 10) (3 / 5)))
        (3 / 4 + 2 * Real.log (17 / 40)) := by
  have hN : tax_Wc (3 / 10) (1 / 2) = 3 / 5 - 2 * Real.log 2 := by
    rw [tax_Wc_interior (by norm_num) (by norm_num) (by norm_num)]
    have e : (3 / 10 : ℝ) + (1 - 2 * (3 / 10)) * (1 / 2) - (1 / 2) ^ 2 = (2 ^ 2)⁻¹ := by norm_num
    rw [e, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hW : tax_Wc (3 / 10) (3 / 5) = 3 / 4 + Real.log (9 / 50) := by
    rw [tax_Wc_interior (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hl : tax_ell (3 / 10) (3 / 5) = 3 / 4 := by
    rw [tax_ell_interior (by norm_num)]; norm_num
  have hv : tax_r (3 / 10) (tax_ell (3 / 10) (3 / 5)) (1 / 2) = 3 / 4 + 2 * Real.log (17 / 40) := by
    rw [hl]
    unfold tax_r tax_u
    norm_num
    ring
  have hcov : (1 - 4 / 5) * tax_Wc (3 / 10) (1 / 2) +
      4 / 5 * tax_r (3 / 10) (tax_ell (3 / 10) (3 / 5)) (1 / 2) ≤
      (1 - 4 / 5) * tax_Wc (3 / 10) (3 / 5) + 4 / 5 * tax_Wc (3 / 10) (1 / 2) := by
    rw [hN, hW, hv]
    have e1 : Real.log (17 / 40) = Real.log (17 / 20) - Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have e2 : Real.log (9 / 50) = Real.log (18 / 25) - 2 * Real.log 2 := by
      rw [show (18 / 25 : ℝ) = 9 / 50 * 2 ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast
      ring
    have b1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17 / 20)
    have b2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 18 / 25)
    rw [e1, e2]
    norm_num at b1 b2 ⊢
    linarith
  obtain ⟨h1, h2⟩ := taxr_worst_value (α := 3 / 10) (τb := 3 / 5) (δ := 4 / 5) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcov
  rw [hN, hv] at h1
  rw [hv] at h2
  exact ⟨hN, hW, hv, h1, h2⟩

/-- LS, §24.14.4, p. 1051: "Abreu's stick-and-carrot strategy fails to attain a value lower than
the repeated Nash outcome". For any Ramsey value `v^R = max_{τ ∈ [0, τ̄]} W^c(τ)`, the
stick-and-carrot value `v_abreu = (1 − δ) W^c(τ̄) + δ v^R` exceeds `v^N` at the book's
parameters. -/
theorem taxr_book_abreu {vR : ℝ} (hR : ∀ τ, 0 ≤ τ → τ ≤ 3 / 5 → tax_Wc (3 / 10) τ ≤ vR) :
    tax_Wc (3 / 10) (1 / 2) < (1 - 4 / 5) * tax_Wc (3 / 10) (3 / 5) + 4 / 5 * vR := by
  have hR3 := hR (3 / 10) (by norm_num) (by norm_num)
  rw [tax_Wc_interior (by norm_num) (by norm_num) (by norm_num)] at hR3
  rw [tax_Wc_interior (by norm_num) (by norm_num) (by norm_num),
    tax_Wc_interior (by norm_num) (by norm_num) (by norm_num)]
  norm_num at hR3 ⊢
  have e : Real.log (9 / 50) + 4 * Real.log (33 / 100) + 10 * Real.log 2 =
      Real.log 2 + Real.log (9 / 50 * (33 / 100) ^ 4 * 2 ^ 9) := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have b1 := Real.one_sub_inv_le_log_of_pos
    (by norm_num : (0 : ℝ) < 9 / 50 * (33 / 100) ^ 4 * 2 ^ 9)
  have b2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have e2 : Real.log (1 / 4) = -2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring
  norm_num at b1 b2
  rw [e2]
  linarith

/-- LS, §24.14.4, p. 1052, the cutoff for Nash reversion. Let `τ^R ∈ [0, τ̄]` maximise `W^c` on
`[0, τ̄]`, with `v^R = W^c(τ^R)`, `v^N = W^c(1/2)`, and one-shot gain
`G = r(ℓ(τ^R), 1/2) − W^c(τ^R)`. Reversion to Nash supports repetition of the Ramsey outcome,
i.e. `(1 − δ) r(ℓ(τ^R), η) + δ v^N ≤ v^R` for all `η ∈ [0, τ̄]`, iff `δ ≥ G/(G + v^R − v^N)`. -/
theorem taxr_nash_reversion_cutoff {α τb δ τR : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hτb : 1 / 2 ≤ τb) (hτb2 : τb < 1 - α) (hδ1 : δ < 1) (hτR0 : 0 ≤ τR) (hτR1 : τR ≤ τb)
    (hmax : ∀ τ, 0 ≤ τ → τ ≤ τb → tax_Wc α τ ≤ tax_Wc α τR) :
    (∀ η, 0 ≤ η → η ≤ τb →
      (1 - δ) * tax_r α (tax_ell α τR) η + δ * tax_Wc α (1 / 2) ≤ tax_Wc α τR) ↔
      (tax_r α (tax_ell α τR) (1 / 2) - tax_Wc α τR) /
        (tax_r α (tax_ell α τR) (1 / 2) - tax_Wc α τR + (tax_Wc α τR - tax_Wc α (1 / 2))) ≤
        δ := by
  let yR : taxr_Y τb := ⟨τR, hτR0, hτR1⟩
  let xR : taxr_X := ⟨tax_ell α τR, tax_ell_nonneg hα τR, tax_ell_le_one hα τR⟩
  have hbr : ∀ η, 0 ≤ η → η ≤ τb → tax_r α (tax_ell α τR) η ≤ tax_r α (tax_ell α τR) (1 / 2) :=
    fun η h0 h1 => ((tax_best_response hα).1 (tax_ell_lt_one hα (by linarith)) η h0
      (by linarith)).1
  have hvR : tax_Wc α (1 / 2) < tax_Wc α τR :=
    (tax_Wc_half_lt hα hα2).trans_le (hmax _ (by linarith) (by linarith))
  have key := rep_trigger_cutoff (r := taxr_r α τb) (δ := δ) (vN := tax_Wc α (1 / 2))
    (G := tax_r α (tax_ell α τR) (1 / 2) - tax_Wc α τR) (xt := xR) (yt := yR) hδ1
    (fun η => by
      have := hbr η.1 η.2.1 η.2.2
      unfold taxr_r tax_Wc; simp only [xR, yR]; linarith)
    ⟨⟨1 / 2, by norm_num, hτb⟩, by unfold taxr_r tax_Wc; simp only [xR, yR]⟩
    (by unfold taxr_r; simp only [xR, yR]; exact hvR)
  have e : taxr_r α τb xR yR = tax_Wc α τR := rfl
  rw [e] at key
  rw [← key]
  constructor
  · intro h η
    exact h η.1 η.2.1 η.2.2
  · intro h η h0 h1
    exact h ⟨η, h0, h1⟩

end LS.CredibleGovernmentI

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The finitely repeated economy

LS, §24.4, p. 1020, and footnote 8: "In a finite horizon economy with a unique Nash equilibrium,
we won't be able to sustain anything better than a Nash equilibrium outcome in any earlier
period."

The one-period economy is repeated `T` times. Profiles are those of the infinite economy
(`CGProfile`), used only after histories of length `< T`; the value of `n` remaining periods is
`(1 − δ) ∑_{s < n} δˢ r_s` (`fin_U`, the truncation of (24.5.1), computed recursively), and an SPE
of the `T`-fold repetition (`fin_IsSPE`) is Definition 6 after every history of length `< T`.

* `fin_U_succ`, `fin_U_const`: the recursion and the value of a constant profile.
* `fin_unique_nash`: if the one-period economy has a unique Nash equilibrium `(x^N, y^N)`, every
  SPE of the `T`-fold repetition prescribes `(x^N, y^N)` after every history (backward
  induction).
-/

namespace LS.CredibleGovernmentI

open Miao.DynamicGames

variable {X Y : Type*}

/-- The value `(1 − δ) ∑_{s < n} δˢ r(x_s, y_s)` of the first `n` periods of a profile. -/
noncomputable def fin_U (δ : ℝ) (r : X → Y → ℝ) : ℕ → CGProfile X Y → ℝ
  | 0, _ => 0
  | n + 1, σ => (1 - δ) * r (σ []).1 (σ []).2 + δ * fin_U δ r n (cg_cont σ [σ []])

/-- Definition 6 for the `T`-fold repetition (LS, §24.4): after every history `h` of length
`< T`, the prescribed pair is competitive and no one-period deviation `η` pays, with the
remaining `T − |h| − 1` periods valued by `fin_U`. -/
def fin_IsSPE (δ : ℝ) (r : X → Y → ℝ) (C : Set (X × Y)) (T : ℕ) (σ : CGProfile X Y) : Prop :=
  ∀ h : List (X × Y), h.length < T → σ h ∈ C ∧ ∀ η,
    (1 - δ) * r (σ h).1 η + δ * fin_U δ r (T - h.length - 1) (cg_cont σ (h ++ [((σ h).1, η)])) ≤
      (1 - δ) * r (σ h).1 (σ h).2 + δ * fin_U δ r (T - h.length - 1) (cg_cont σ (h ++ [σ h]))

/-- The recursion `fin_U (n + 1) σ = (1 − δ) r(σ₁) + δ fin_U n (σ|_{σ₁})`. -/
theorem fin_U_succ (δ : ℝ) (r : X → Y → ℝ) (n : ℕ) (σ : CGProfile X Y) :
    fin_U δ r (n + 1) σ = (1 - δ) * r (σ []).1 (σ []).2 + δ * fin_U δ r n (cg_cont σ [σ []]) :=
  rfl

/-- The value of `n` periods of a constant profile is `(1 − δⁿ) r(q)`. -/
theorem fin_U_const (δ : ℝ) (r : X → Y → ℝ) (q : X × Y) (n : ℕ) :
    fin_U δ r n (fun _ => q) = (1 - δ ^ n) * r q.1 q.2 := by
  induction n with
  | zero => simp [fin_U]
  | succ n ih =>
    rw [fin_U_succ]
    have e : cg_cont (fun _ : List (X × Y) => q) [q] = fun _ => q := rfl
    rw [e, ih]
    ring

/-- **LS, §24.4, p. 1020.** If `(x^N, y^N)` is the unique Nash equilibrium of the one-period
economy and `0 ≤ δ < 1`, then every SPE of the `T`-fold repetition prescribes `(x^N, y^N)`
after every history: nothing better than the Nash outcome can be sustained in any period. -/
theorem fin_unique_nash {δ : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ1 : δ < 1) {xN : X}
    {yN : Y} (huniq : ∀ x y, (x, y) ∈ C → (∀ η, r x η ≤ r x y) → x = xN ∧ y = yN) {T : ℕ}
    {σ : CGProfile X Y} (hσ : fin_IsSPE δ r C T σ) :
    ∀ h : List (X × Y), h.length < T → σ h = (xN, yN) := by
  have h1 : 0 < 1 - δ := by linarith
  have key : ∀ k, ∀ h : List (X × Y), h.length + k = T →
      fin_U δ r k (cg_cont σ h) = fin_U δ r k (fun _ => (xN, yN)) ∧
        (0 < k → σ h = (xN, yN)) := by
    intro k
    induction k with
    | zero => exact fun h _ => ⟨rfl, fun h0 => absurd h0 (lt_irrefl 0)⟩
    | succ k ih =>
      intro h hlen
      have hlt : h.length < T := by omega
      have hk : T - h.length - 1 = k := by omega
      have hch : ∀ q, fin_U δ r k (cg_cont σ (h ++ [q])) = fin_U δ r k (fun _ => (xN, yN)) :=
        fun q => (ih (h ++ [q]) (by simp; omega)).1
      obtain ⟨hC, hdev⟩ := hσ h hlt
      rw [hk] at hdev
      have hN : σ h = (xN, yN) := by
        have hbr : ∀ η, r (σ h).1 η ≤ r (σ h).1 (σ h).2 := by
          intro η
          have := hdev η
          rw [hch, hch] at this
          have : (1 - δ) * r (σ h).1 η ≤ (1 - δ) * r (σ h).1 (σ h).2 := by linarith
          exact le_of_mul_le_mul_left this h1
        obtain ⟨e1, e2⟩ := huniq _ _ hC hbr
        exact Prod.ext e1 e2
      refine ⟨?_, fun _ => hN⟩
      have e0 : cg_cont σ h [] = σ h := by simp [cg_cont]
      rw [fin_U_succ, fin_U_succ, e0, cg_cont_cont, hch, hN]
      rfl
  intro h hlen
  exact (key (T - h.length) h (by omega)).2 (by omega)

end LS.CredibleGovernmentI

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 24.1–24.3

LS, pp. 1054–1058.

**Exercise 24.1** (Benoit–Krishna). Actions are `Fin 2` (`0, 1 = M, H`) in the first table and
`Fin 3` (`0, 1, 2 = L, M, H`) in the second; competitive equilibria are the diagonal pairs. The
`T`-fold repetition is that of `FiniteRepetition`, with the discounted sum
`(1 − δ) ∑_{s < T} δˢ r_s` (the truncation of (24.5.1)).
* (a) the Nash equilibrium is `(x_M, y_M)` and the Ramsey outcome `(x_H, y_H)`;
  (b)–(c) with the unique Nash equilibrium every SPE of the twice or thrice repeated economy plays
  `(x_M, y_M)` after every history, so the Ramsey outcome cannot be supported in any period;
* (d) the Nash equilibria of the second table are `(x_L, y_L)` and `(x_M, y_M)`;
  (e) twice repeated: play `(x_H, y_H)`, then `(x_M, y_M)` after `(x_H, y_H)` and `(x_L, y_L)`
  otherwise; this is an SPE iff `δ ≥ 5/7` (the deviation gain `20 − 15 = 5` against the loss
  `δ(10 − 3)`); (f) three times at `δ = 0.8`: Ramsey twice, then `(x_M, y_M)`, with `(x_L, y_L)`
  after any deviation, is an SPE, and it is not unique.
* `ex_V_not_interval` (§24.13, claim 1): in the infinitely repeated second economy at
  `δ = 1/100`, `3` and `10` are SPE values but `5` is not, so the SPE value set need not be an
  interval `[v̲, v̄]`.

**Exercise 24.2** (Stokey). `Fin 2` with `0, 1 = L, H`; the table is LS's
(`u(x_H, x_H, y_L) = 20`; Miao's Exercise 21.6 has `15` there, so its results do not transfer).
* (a) Ramsey outcome `(x_H, y_H)`; (c) no pure-strategy Nash equilibrium;
* for `20/29 ≤ δ < 1`, `V = [1, 10]` (`ex242_V`): (e) worst value `1`, (g) best value `10`;
* (f) `δ = (1/10)^{1/20} ≈ 0.8913` (`ex242_delta`) lies in `[20/29, 1)`, and infinite repetition
  of the Ramsey outcome is an SPE; (h)–(k) with `δ²⁰ = 1/10` the worst SPE path is `(x_L, y_L)`
  for 20 periods and `(x_H, y_H)` thereafter, and `v_j = δ^{−j}` (`j ≤ 20`) is the continuation
  value of `σʲ`, whose path is `(x_L, y_L)` for `20 − j` periods and then `(x_H, y_H)`;
* (l) repetition of the Ramsey outcome needs `δ ≥ 10/19` and works for `δ ≥ 20/29`; the exact
  lowest `δ` is not formalised (beyond the text, deferred).

**Exercise 24.3** (Kydland–Prescott), `r(x, y) = −½[(U* − θ(y − x))² + y²]` on `[0, 10]²`:
(a)–(e) closed forms (`H(x) = θ(U* + θx)/(1 + θ²)`, Nash `y = θU*`, Ramsey `y = 0`, `v^R > v^N`);
(h) Nash repetition as a recursive SPE; (i)–(j) at `δ = 0.95`, `U* = 5`, `θ = 1`: `v^R = −12.5`,
`v^N = −25`, the worst value `v̲ = −56.25` (attained by method 3) and Abreu's value `−15`;
(k) `δ_c = 1/(2 + θ²)` (`= 1/3`); (l) `δ̃_c = 1/8` with worst value `−56.25` there; (m) at
`δ = 0.08` every SPE value lies strictly between `−56.25` and `−12.5`.
-/

namespace LS.CredibleGovernmentI

open Miao.DynamicGames

/-! ### Exercise 24.1 -/

/-- The payoffs of the first table of Exercise 24.1 (`0, 1 = M, H`): `r(x, y) = u(x, x, y)`. -/
noncomputable def ex241_r2 (x y : Fin 2) : ℝ :=
  if x = 0 then (if y = 0 then 10 else 4) else (if y = 0 then 20 else 15)

/-- The payoffs of the second table of Exercise 24.1 (`0, 1, 2 = L, M, H`). -/
noncomputable def ex241_r3 (x y : Fin 3) : ℝ :=
  if x = 0 then (if y = 0 then 3 else if y = 1 then 1 else 0)
  else if x = 1 then (if y = 0 then 7 else if y = 1 then 10 else 4)
  else (if y = 0 then 9 else if y = 1 then 20 else 15)

/-- The competitive equilibria of Exercise 24.1: the diagonal. -/
def ex241_C (n : ℕ) : Set (Fin n × Fin n) := {q | q.1 = q.2}

/-- **Exercise 24.1 (a)** (LS, p. 1055): the unique Nash equilibrium is `(x_M, y_M)` and the
Ramsey outcome is `(x_H, y_H)`. -/
theorem exercise_24_1_a :
    cg_IsNash (ex241_C 2) ex241_r2 0 0 ∧
      (∀ x y, cg_IsNash (ex241_C 2) ex241_r2 x y → x = 0 ∧ y = 0) ∧
      cg_IsRamsey (ex241_C 2) ex241_r2 1 1 ∧
      (∀ x y, cg_IsRamsey (ex241_C 2) ex241_r2 x y → x = 1 ∧ y = 1) := by
  refine ⟨⟨rfl, fun y => ?_⟩, fun x y h => ?_, ⟨rfl, ?_⟩, fun x y h => ?_⟩
  · fin_cases y <;> norm_num [ex241_r2]
  · obtain ⟨hxy, hmax⟩ := h
    have hxy' : x = y := hxy
    subst hxy'
    fin_cases x
    · exact ⟨rfl, rfl⟩
    · have := hmax 0; norm_num [ex241_r2] at this
  · rintro ⟨x, y⟩ (hq : x = y)
    subst hq
    fin_cases x <;> norm_num [ex241_r2]
  · obtain ⟨hxy, hmax⟩ := h
    have hxy' : x = y := hxy
    subst hxy'
    have := hmax (1, 1) rfl
    fin_cases x
    · norm_num [ex241_r2] at this
    · exact ⟨rfl, rfl⟩

theorem ex241_uniq2 : ∀ x y, (x, y) ∈ ex241_C 2 → (∀ η, ex241_r2 x η ≤ ex241_r2 x y) →
    x = 0 ∧ y = 0 := fun x y hC hmax => exercise_24_1_a.2.1 x y ⟨hC, hmax⟩

/-- **Exercise 24.1 (b)** (LS, p. 1055): in the twice repeated economy every SPE plays the Nash
outcome `(x_M, y_M)` in both periods, so the Ramsey outcome cannot be supported in the first
period by reverting to Nash. -/
theorem exercise_24_1_b {δ : ℝ} (hδ1 : δ < 1) (σ : CGProfile (Fin 2) (Fin 2))
    (hσ : fin_IsSPE δ ex241_r2 (ex241_C 2) 2 σ) :
    σ [] = (0, 0) ∧ (∀ q, σ [q] = (0, 0)) ∧ σ [] ≠ (1, 1) := by
  have h := fin_unique_nash hδ1 ex241_uniq2 hσ
  refine ⟨h [] (by simp), fun q => h [q] (by simp), ?_⟩
  rw [h [] (by simp)]
  decide

/-- **Exercise 24.1 (c)** (LS, p. 1055): in the thrice repeated economy every SPE plays the Nash
outcome after every history; the Ramsey outcome is supported neither in the first nor in the
second period. -/
theorem exercise_24_1_c {δ : ℝ} (hδ1 : δ < 1) (σ : CGProfile (Fin 2) (Fin 2))
    (hσ : fin_IsSPE δ ex241_r2 (ex241_C 2) 3 σ) :
    σ [] ≠ (1, 1) ∧ ∀ q, σ [q] ≠ (1, 1) := by
  have h := fin_unique_nash hδ1 ex241_uniq2 hσ
  refine ⟨by rw [h [] (by simp)]; decide, fun q => by rw [h [q] (by simp)]; decide⟩

/-- **Exercise 24.1 (d)** (LS, p. 1055): the Nash equilibria of the second table are
`(x_L, y_L)` and `(x_M, y_M)`; the Ramsey outcome is `(x_H, y_H)`. -/
theorem exercise_24_1_d :
    (∀ x y, cg_IsNash (ex241_C 3) ex241_r3 x y ↔ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1)) ∧
      cg_IsRamsey (ex241_C 3) ex241_r3 2 2 := by
  refine ⟨fun x y => ⟨fun ⟨hxy, hmax⟩ => ?_, fun h => ?_⟩, ⟨rfl, ?_⟩⟩
  · have hxy' : x = y := hxy
    subst hxy'
    fin_cases x
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · have := hmax 1; norm_num [ex241_r3] at this
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, fun η => by fin_cases η <;> norm_num [ex241_r3]⟩
    · exact ⟨rfl, fun η => by fin_cases η <;> norm_num [ex241_r3]⟩
  · rintro ⟨x, y⟩ (hq : x = y)
    subst hq
    fin_cases x <;> norm_num [ex241_r3]

/-- The SPE of Exercise 24.1 (e): `(x_H, y_H)`, then `(x_M, y_M)` after `(x_H, y_H)` and
`(x_L, y_L)` otherwise. -/
noncomputable def ex241_σe : CGProfile (Fin 3) (Fin 3)
  | [] => (2, 2)
  | [q] => if q = (2, 2) then (1, 1) else (0, 0)
  | _ => (0, 0)

/-- **Exercise 24.1 (e)** (LS, p. 1055). In the twice repeated economy the profile `ex241_σe`
supports the Ramsey outcome in the first period; it is an SPE iff `δ ≥ 5/7` (the deviation gain
`20 − 15` must not exceed the discounted loss `δ(10 − 3)`). -/
theorem exercise_24_1_e {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ex241_σe [] = (2, 2) ∧ (fin_IsSPE δ ex241_r3 (ex241_C 3) 2 ex241_σe ↔ 5 / 7 ≤ δ) := by
  have h1 : 0 < 1 - δ := by linarith
  refine ⟨rfl, ⟨fun h => ?_, fun hδ => ?_⟩⟩
  · have := (h [] (by simp)).2 1
    simp [ex241_σe, cg_cont, fin_U, ex241_r3] at this
    nlinarith
  · intro h hlen
    rcases h with _ | ⟨q, _ | ⟨q', t⟩⟩
    · refine ⟨rfl, fun η => ?_⟩
      fin_cases η <;> simp [ex241_σe, cg_cont, fin_U, ex241_r3] <;> nlinarith
    · refine ⟨?_, fun η => ?_⟩
      · by_cases hq : q = (2, 2)
        · simp [ex241_σe, hq, ex241_C]
        · simp [ex241_σe, hq, ex241_C]
      · by_cases hq : q = (2, 2)
        · fin_cases η <;> simp [ex241_σe, hq, fin_U, ex241_r3] <;> nlinarith
        · fin_cases η <;> simp [ex241_σe, hq, fin_U, ex241_r3] <;> nlinarith
    · simp at hlen

/-- The SPE of Exercise 24.1 (f): `(x_H, y_H)` twice and then `(x_M, y_M)` along the path; after
any deviation `(x_L, y_L)` forever. -/
noncomputable def ex241_σf : CGProfile (Fin 3) (Fin 3)
  | [] => (2, 2)
  | [q] => if q = (2, 2) then (2, 2) else (0, 0)
  | [q₁, q₂] => if q₁ = (2, 2) ∧ q₂ = (2, 2) then (1, 1) else (0, 0)
  | _ => (0, 0)

/-- Another SPE for Exercise 24.1 (f): as `ex241_σf`, except that after a first-period deviation
the third period plays `(x_M, y_M)`. -/
noncomputable def ex241_σf' : CGProfile (Fin 3) (Fin 3)
  | [] => (2, 2)
  | [q] => if q = (2, 2) then (2, 2) else (0, 0)
  | [q₁, q₂] => if q₁ = (2, 2) then (if q₂ = (2, 2) then (1, 1) else (0, 0)) else (1, 1)
  | _ => (0, 0)

/-- **Exercise 24.1 (f)** (LS, p. 1055). At `δ = 0.8`, in the thrice repeated economy the profile
`ex241_σf` is an SPE that supports the Ramsey outcome `(x_H, y_H)` in the first two periods. It
is not unique: `ex241_σf'` is a different SPE with the same outcome path. -/
theorem exercise_24_1_f :
    fin_IsSPE (4 / 5) ex241_r3 (ex241_C 3) 3 ex241_σf ∧ ex241_σf [] = (2, 2) ∧
      ex241_σf [(2, 2)] = (2, 2) ∧ ex241_σf [(2, 2), (2, 2)] = (1, 1) ∧
      fin_IsSPE (4 / 5) ex241_r3 (ex241_C 3) 3 ex241_σf' ∧ ex241_σf' [] = (2, 2) ∧
      ex241_σf' [(2, 2)] = (2, 2) ∧ ex241_σf' [(2, 2), (2, 2)] = (1, 1) ∧
      ex241_σf ≠ ex241_σf' := by
  refine ⟨?_, rfl, by simp [ex241_σf], by simp [ex241_σf], ?_, rfl, by simp [ex241_σf'],
    by simp [ex241_σf'], fun h => ?_⟩
  · intro h hlen
    rcases h with _ | ⟨q, _ | ⟨q', _ | ⟨q'', t⟩⟩⟩
    · refine ⟨rfl, fun η => ?_⟩
      fin_cases η <;> norm_num [ex241_σf, cg_cont, fin_U, ex241_r3]
    · by_cases hq : q = (2, 2)
      · subst hq
        refine ⟨by simp [ex241_σf, ex241_C], fun η => ?_⟩
        fin_cases η <;> norm_num [ex241_σf, cg_cont, fin_U, ex241_r3]
      · refine ⟨by simp [ex241_σf, hq, ex241_C], fun η => ?_⟩
        fin_cases η <;> norm_num [ex241_σf, hq, cg_cont, fin_U, ex241_r3]
    · by_cases hq : q = (2, 2) ∧ q' = (2, 2)
      · refine ⟨by simp [ex241_σf, hq, ex241_C], fun η => ?_⟩
        fin_cases η <;> norm_num [ex241_σf, hq, cg_cont, fin_U, ex241_r3]
      · refine ⟨by simp only [ex241_σf, hq, ↓reduceIte]; rfl, fun η => ?_⟩
        simp only [ex241_σf, hq, ↓reduceIte]
        fin_cases η <;> norm_num [fin_U, ex241_r3]
    · exact absurd hlen (by simp)
  · intro h hlen
    rcases h with _ | ⟨q, _ | ⟨q', _ | ⟨q'', t⟩⟩⟩
    · refine ⟨rfl, fun η => ?_⟩
      fin_cases η <;> norm_num [ex241_σf', cg_cont, fin_U, ex241_r3]
    · by_cases hq : q = (2, 2)
      · subst hq
        refine ⟨by simp [ex241_σf', ex241_C], fun η => ?_⟩
        fin_cases η <;> norm_num [ex241_σf', cg_cont, fin_U, ex241_r3]
      · refine ⟨by simp [ex241_σf', hq, ex241_C], fun η => ?_⟩
        fin_cases η <;> norm_num [ex241_σf', hq, cg_cont, fin_U, ex241_r3]
    · by_cases hq : q = (2, 2)
      · by_cases hq' : q' = (2, 2)
        · refine ⟨by simp [ex241_σf', hq, hq', ex241_C], fun η => ?_⟩
          fin_cases η <;> norm_num [ex241_σf', hq, hq', cg_cont, fin_U, ex241_r3]
        · refine ⟨by simp [ex241_σf', hq, hq', ex241_C], fun η => ?_⟩
          fin_cases η <;> norm_num [ex241_σf', hq, hq', cg_cont, fin_U, ex241_r3]
      · refine ⟨by simp [ex241_σf', hq, ex241_C], fun η => ?_⟩
        fin_cases η <;> norm_num [ex241_σf', hq, cg_cont, fin_U, ex241_r3]
    · exact absurd hlen (by simp)
  · have := congrFun h [(2, 1), (0, 0)]
    simp [ex241_σf, ex241_σf'] at this

theorem ex241_r3_abs_le (x y : Fin 3) : |ex241_r3 x y| ≤ 20 := by
  fin_cases x <;> fin_cases y <;> norm_num [ex241_r3, abs_le]

/-- LS, §24.13, claim 1 (p. 1047), "the set of equilibrium values is a compact subset `[v̲, v̄]`":
`V` is compact but need not be an interval. In the infinitely repeated second economy of
Exercise 24.1 at `δ = 1/100`, the two Nash repetitions give SPE values `3` and `10`, but `5` is
not an SPE value. -/
theorem ex_V_not_interval :
    (3 : ℝ) ∈ ls_V (1 / 100) ex241_r3 (ex241_C 3) ∧ (10 : ℝ) ∈ ls_V (1 / 100) ex241_r3 (ex241_C 3) ∧
      (5 : ℝ) ∉ ls_V (1 / 100) ex241_r3 (ex241_C 3) := by
  have hδ0 : (0 : ℝ) ≤ 1 / 100 := by norm_num
  have hδ1 : (1 / 100 : ℝ) < 1 := by norm_num
  have hN := exercise_24_1_d.1
  obtain ⟨hL, hLv, -⟩ :=
    rep_nash_repetition hδ0 hδ1 ex241_r3_abs_le ((hN 0 0).2 (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨hM, hMv, -⟩ :=
    rep_nash_repetition hδ0 hδ1 ex241_r3_abs_le ((hN 1 1).2 (Or.inr ⟨rfl, rfl⟩))
  refine ⟨⟨_, hL, by rw [hLv]; norm_num [ex241_r3]⟩, ⟨_, hM, by rw [hMv]; norm_num [ex241_r3]⟩, ?_⟩
  rintro ⟨σ, hσ, hv⟩
  rw [eq_24_5_3 hδ0 hδ1 ex241_r3_abs_le] at hv
  have hC : (σ []).1 = (σ []).2 := (hσ []).1
  have hw := abs_le.1 (cg_abs_U_le hδ0 hδ1 ex241_r3_abs_le (cg_cont σ [σ []]))
  generalize cg_U (1 / 100) ex241_r3 (cg_cont σ [σ []]) = w at hv hw
  generalize σ [] = q at hv hC
  obtain ⟨x, y⟩ := q
  simp only at hC hv
  subst hC
  fin_cases x <;> norm_num [ex241_r3] at hv <;> linarith [hw.1, hw.2]

/-! ### Exercise 24.2 -/

/-- The outcome path of `rs_punish` from `v`: if `s₀ = v` and `s_{k+1} = n(s_k)`, the path is
`z(s_k)`. -/
theorem ex_punish_path {X Y : Type*} (z : ℝ → X × Y) (n : ℝ → ℝ) (vmin v : ℝ) (s : ℕ → ℝ)
    (h0 : s 0 = v) (hs : ∀ k, s (k + 1) = n (s k)) :
    ∀ k, cg_path (rs_punish z n vmin v) k = z (s k) := by
  classical
  unfold rs_punish
  have hseq : ∀ k, cg_recSeq (fun s => (z s).1) (fun s => (z s).2)
      (fun s x y => if (x, y) = z s then n s else vmin) v k = s k := by
    intro k
    induction k with
    | zero => rw [h0]; rfl
    | succ k ih =>
      rw [(definition_24_11 _ _ _ v k).2.2, ih, hs]
      simp
  intro k
  rw [(definition_24_11 _ _ _ v k).1, hseq]

/-- The payoffs `u(x_i, x_i, y_j)` of Exercise 24.2 (LS, p. 1056), `0, 1 = L, H`:
`r(x_L, y_L) = 0`, `r(x_L, y_H) = 1`, `r(x_H, y_L) = 20`, `r(x_H, y_H) = 10`. -/
noncomputable def ex242_r (x y : Fin 2) : ℝ :=
  if x = 0 then (if y = 0 then 0 else 1) else (if y = 0 then 20 else 10)

theorem ex242_r_abs_le (x y : Fin 2) : |ex242_r x y| ≤ 20 := by
  fin_cases x <;> fin_cases y <;> norm_num [ex242_r, abs_le]

/-- **Exercise 24.2 (a)** (LS, p. 1056): the Ramsey outcome is `(x_H, y_H)`, with value `10`. -/
theorem exercise_24_2_a :
    cg_IsRamsey (ex241_C 2) ex242_r 1 1 ∧
      (∀ x y, cg_IsRamsey (ex241_C 2) ex242_r x y → x = 1 ∧ y = 1) ∧ ex242_r 1 1 = 10 := by
  refine ⟨⟨rfl, ?_⟩, fun x y h => ?_, by norm_num [ex242_r]⟩
  · rintro ⟨x, y⟩ (hq : x = y)
    subst hq
    fin_cases x <;> norm_num [ex242_r]
  · obtain ⟨hxy, hmax⟩ := h
    have hxy' : x = y := hxy
    subst hxy'
    have := hmax (1, 1) rfl
    fin_cases x
    · norm_num [ex242_r] at this
    · exact ⟨rfl, rfl⟩

/-- **Exercise 24.2 (b)–(c)** (LS, p. 1056): a Nash equilibrium is a competitive pair with `y` a
best response to `x` (Definition 5); there is none in pure strategies. -/
theorem exercise_24_2_c : ∀ x y, ¬ cg_IsNash (ex241_C 2) ex242_r x y := by
  rintro x y ⟨hxy, hmax⟩
  have hxy' : x = y := hxy
  subst hxy'
  fin_cases x
  · have := hmax 1; norm_num [ex242_r] at this
  · have := hmax 0; norm_num [ex242_r] at this

/-- **Exercise 24.2 (d)** (LS, p. 1056): an SPE of the infinitely repeated economy is Definition 6
(`ls_IsSPE`), equivalently Miao's `cg_IsSPE`. -/
theorem exercise_24_2_d {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (σ : CGProfile (Fin 2) (Fin 2)) :
    ls_IsSPE δ ex242_r (ex241_C 2) σ ↔ cg_IsSPE δ ex242_r (ex241_C 2) σ :=
  definition_24_6 hδ0 hδ1 ex242_r_abs_le σ

/-- The prescription of the recursive SPE of Exercise 24.2: `(x_L, y_L)` at states `v ≤ 10δ`,
`(x_H, y_H)` above. -/
noncomputable def ex242_z (δ v : ℝ) : Fin 2 × Fin 2 := if v ≤ 10 * δ then (0, 0) else (1, 1)

/-- The continuation after adherence: `v/δ` at `(x_L, y_L)`, `(v − 10(1 − δ))/δ` at `(x_H, y_H)`;
the punishment is the worst value `1`. -/
noncomputable def ex242_n (δ v : ℝ) : ℝ := if v ≤ 10 * δ then v / δ else (v - 10 * (1 - δ)) / δ

/-- For `20/29 ≤ δ < 1`, from every state `v ∈ [1, 10]` the recursive strategy
`rs_punish (ex242_z δ) (ex242_n δ) 1` is an SPE with value `v`. -/
theorem ex242_spe {δ : ℝ} (hδ : 20 / 29 ≤ δ) (hδ1 : δ < 1) :
    ∀ v ∈ Set.Icc (1 : ℝ) 10, ls_IsSPE δ ex242_r (ex241_C 2) (rs_punish (ex242_z δ) (ex242_n δ) 1 v)
      ∧ cg_U δ ex242_r (rs_punish (ex242_z δ) (ex242_n δ) 1 v) = v := by
  have hδ0 : 0 < δ := by linarith
  refine rs_punish_spe hδ0.le hδ1 ex242_r_abs_le (Metric.isBounded_Icc 1 10)
    ⟨le_rfl, by norm_num⟩ (fun s hs => ?_) (fun s _ => ?_) (fun s hs => ?_) (fun s hs η => ?_)
  · obtain ⟨h1, h2⟩ := hs
    unfold ex242_n
    split_ifs with h
    · exact ⟨by rw [le_div_iff₀ hδ0]; linarith, by rw [div_le_iff₀ hδ0]; linarith⟩
    · push Not at h
      exact ⟨by rw [le_div_iff₀ hδ0]; linarith, by rw [div_le_iff₀ hδ0]; linarith⟩
  · unfold ex242_z
    split_ifs
    · rfl
    · rfl
  · unfold ex242_z ex242_n
    split_ifs
    · simp only [ex242_r]; norm_num; field_simp
    · simp only [ex242_r]; norm_num; field_simp; ring
  · obtain ⟨h1, h2⟩ := hs
    unfold ex242_z
    split_ifs with h
    · fin_cases η <;> norm_num [ex242_r] <;> linarith
    · push Not at h
      fin_cases η <;> norm_num [ex242_r] <;> linarith

/-- For `20/29 ≤ δ < 1` the SPE value set of Exercise 24.2 is `V = [1, 10]`. -/
theorem ex242_V {δ : ℝ} (hδ : 20 / 29 ≤ δ) (hδ1 : δ < 1) :
    ls_V δ ex242_r (ex241_C 2) = Set.Icc 1 10 := by
  have hδ0 : 0 ≤ δ := by linarith
  refine Set.Subset.antisymm (fun v hv => ⟨?_, ?_⟩) (fun v hv => ⟨_, ex242_spe hδ hδ1 v hv⟩)
  · refine rs_V_lower hδ0 hδ1 ex242_r_abs_le (fun x y hC => ?_) v hv
    have hxy : x = y := hC
    subst hxy
    fin_cases x
    · exact ⟨1, by norm_num [ex242_r]⟩
    · exact ⟨0, by norm_num [ex242_r]⟩
  · have := rs_V_subset_Icc (a := 0) hδ0 hδ1 ex242_r_abs_le (fun q hq => ?_)
      exercise_24_2_a.1 hv
    · have h10 : ex242_r 1 1 = 10 := exercise_24_2_a.2.2
      rw [h10] at this
      exact this.2
    · obtain ⟨x, y⟩ := q
      have hxy : x = y := hq
      subst hxy
      fin_cases x <;> norm_num [ex242_r]

/-- **Exercise 24.2 (e)** (LS, p. 1056): for `20/29 ≤ δ < 1` the worst SPE value is
`1 = min_y max_η r(h(y), η)`. -/
theorem exercise_24_2_e {δ : ℝ} (hδ : 20 / 29 ≤ δ) (hδ1 : δ < 1) :
    IsLeast (ls_V δ ex242_r (ex241_C 2)) 1 := by
  rw [ex242_V hδ hδ1]
  exact isLeast_Icc (by norm_num)

/-- **Exercise 24.2 (g)** (LS, p. 1056): for `20/29 ≤ δ < 1` the best SPE value is the Ramsey
value `10`. -/
theorem exercise_24_2_g {δ : ℝ} (hδ : 20 / 29 ≤ δ) (hδ1 : δ < 1) :
    IsGreatest (ls_V δ ex242_r (ex241_C 2)) 10 := by
  rw [ex242_V hδ hδ1]
  exact isGreatest_Icc (by norm_num)

/-- Exercise 24.2 (f): `δ = (1/10)^{1/20}` satisfies `δ²⁰ = 1/10`, and any `δ > 0` with
`δ²⁰ = 1/10` lies in `[20/29, 1)`. -/
theorem ex242_delta :
    ((1 / 10 : ℝ) ^ ((1 : ℝ) / 20)) ^ 20 = 1 / 10 ∧ 0 < (1 / 10 : ℝ) ^ ((1 : ℝ) / 20) ∧
      ∀ δ : ℝ, 0 < δ → δ ^ 20 = 1 / 10 → 20 / 29 ≤ δ ∧ δ < 1 := by
  refine ⟨?_, Real.rpow_pos_of_pos (by norm_num) _, fun δ hδ0 h20 => ⟨?_, ?_⟩⟩
  · rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  · by_contra h
    push Not at h
    have h1 : δ ^ 20 < (20 / 29 : ℝ) ^ 20 := pow_lt_pow_left₀ h hδ0.le (by norm_num)
    rw [h20] at h1
    norm_num at h1
  · by_contra h
    push Not at h
    have := one_le_pow₀ (n := 20) h
    rw [h20] at this
    norm_num at this

/-- **Exercise 24.2 (f)** (LS, p. 1056). At `δ = .8913` (any `δ > 0` with `δ²⁰ = 1/10`) infinite
repetition of the Ramsey outcome is an SPE outcome: the recursive strategy from the state `10`
plays `(x_H, y_H)` forever and punishes any deviation with the worst value `1`. -/
theorem exercise_24_2_f {δ : ℝ} (hδ0 : 0 < δ) (h20 : δ ^ 20 = 1 / 10) :
    ls_IsSPE δ ex242_r (ex241_C 2) (rs_punish (ex242_z δ) (ex242_n δ) 1 10) ∧
      cg_path (rs_punish (ex242_z δ) (ex242_n δ) 1 10) = fun _ => (1, 1) := by
  obtain ⟨hδ, hδ1⟩ := ex242_delta.2.2 δ hδ0 h20
  have h10 : ¬ (10 : ℝ) ≤ 10 * δ := by linarith
  refine ⟨(ex242_spe hδ hδ1 10 ⟨by norm_num, le_rfl⟩).1, funext fun k => ?_⟩
  rw [ex_punish_path _ _ 1 10 (fun _ => 10) rfl (fun k => ?_) k]
  · simp only [ex242_z, h10, ↓reduceIte]
  · simp only [ex242_n, h10, ↓reduceIte]
    field_simp
    ring

/-- The state sequence of the worst SPE of Exercise 24.2 when `δ²⁰ = 1/10`:
`s_k = δ^{−k}` for `k ≤ 20`, then `10`. -/
noncomputable def ex242_s (δ : ℝ) (k : ℕ) : ℝ := if k ≤ 20 then 1 / δ ^ k else 10

theorem ex242_s_step {δ : ℝ} (hδ0 : 0 < δ) (h20 : δ ^ 20 = 1 / 10) (k : ℕ) :
    ex242_s δ (k + 1) = ex242_n δ (ex242_s δ k) ∧ (ex242_s δ k ≤ 10 * δ ↔ k < 20) := by
  obtain ⟨-, hδ1⟩ := ex242_delta.2.2 δ hδ0 h20
  have hp : ∀ j, 0 < δ ^ j := fun j => pow_pos hδ0 j
  have h20' : 1 / δ ^ 20 = 10 := by rw [h20]; norm_num
  have hlt : ¬ (10 : ℝ) ≤ 10 * δ := by linarith
  rcases lt_or_ge k 20 with hk | hk
  · have hle : 1 / δ ^ k ≤ 10 * δ := by
      have h1 : δ ^ 20 ≤ δ ^ (k + 1) := pow_le_pow_of_le_one hδ0.le hδ1.le (by omega)
      rw [h20, pow_succ] at h1
      rw [div_le_iff₀ (hp k)]
      nlinarith
    have hk' : k ≤ 20 := by omega
    have hk1 : k + 1 ≤ 20 := by omega
    have hsk : ex242_s δ k = 1 / δ ^ k := by simp only [ex242_s, hk', ↓reduceIte]
    refine ⟨?_, ⟨fun _ => hk, fun _ => by rw [hsk]; exact hle⟩⟩
    rw [hsk]
    simp only [ex242_s, ex242_n, hle, hk1, ↓reduceIte]
    rw [pow_succ]
    field_simp
  · have hsk : ex242_s δ k = 10 := by
      simp only [ex242_s]
      split_ifs with h
      · have : k = 20 := by omega
        rw [this, h20']
      · rfl
    have hk1 : ¬ (k + 1 ≤ 20) := by omega
    have hsk1 : ex242_s δ (k + 1) = 10 := by simp only [ex242_s, hk1, ↓reduceIte]
    refine ⟨?_, ⟨fun h => absurd (hsk ▸ h) hlt, fun h => absurd h (by omega)⟩⟩
    rw [hsk, hsk1]
    simp only [ex242_n, hlt, ↓reduceIte]
    field_simp
    ring

/-- **Exercise 24.2 (h)–(k)** (LS, pp. 1056–1057), with `δ²⁰ = 1/10` (`δ = .8913`). For
`j ≤ 20`, `v_j = δ^{−j}` is an SPE value, the continuation value that induces adherence to the
first-period outcome `(x_L, y_L)` of `σ^{j−1}` (`(1 − δ) r(x_L, y_L) + δ v_j = v_{j−1}`), and the
outcome path of `σʲ` is `(x_L, y_L)` for `20 − j` periods and `(x_H, y_H)` thereafter
(`v₀ = 1` is the worst SPE, part (h)). -/
theorem exercise_24_2_k {δ : ℝ} (hδ0 : 0 < δ) (h20 : δ ^ 20 = 1 / 10) {j : ℕ} (hj : j ≤ 20) :
    ls_IsSPE δ ex242_r (ex241_C 2) (rs_punish (ex242_z δ) (ex242_n δ) 1 (1 / δ ^ j)) ∧
      cg_U δ ex242_r (rs_punish (ex242_z δ) (ex242_n δ) 1 (1 / δ ^ j)) = 1 / δ ^ j ∧
      (0 < j → (1 - δ) * ex242_r 0 0 + δ * (1 / δ ^ j) = 1 / δ ^ (j - 1)) ∧
      ∀ k, cg_path (rs_punish (ex242_z δ) (ex242_n δ) 1 (1 / δ ^ j)) k =
        if j + k < 20 then (0, 0) else (1, 1) := by
  obtain ⟨hδ, hδ1⟩ := ex242_delta.2.2 δ hδ0 h20
  have hsj : ex242_s δ j = 1 / δ ^ j := by simp only [ex242_s, hj, ↓reduceIte]
  have hmem : 1 / δ ^ j ∈ Set.Icc (1 : ℝ) 10 := by
    have hp := pow_pos hδ0 j
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hp, one_mul]; exact pow_le_one₀ hδ0.le hδ1.le
    · have h1 : δ ^ 20 ≤ δ ^ j := pow_le_pow_of_le_one hδ0.le hδ1.le hj
      rw [div_le_iff₀ hp]
      rw [h20] at h1
      linarith
  obtain ⟨hspe, hval⟩ := ex242_spe hδ hδ1 _ hmem
  refine ⟨hspe, hval, fun hj0 => ?_, fun k => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [ex242_r, Nat.add_sub_cancel]
    norm_num
    rw [pow_succ]
    field_simp
  · rw [ex_punish_path _ _ 1 _ (fun k => ex242_s δ (j + k)) (by rw [Nat.add_zero, hsj])
      (fun k => by rw [← Nat.add_assoc]; exact (ex242_s_step hδ0 h20 (j + k)).1) k]
    simp only [ex242_z]
    by_cases h : j + k < 20
    · have h' := (ex242_s_step hδ0 h20 (j + k)).2.2 h
      simp only [h', h, ↓reduceIte]
    · have h' : ¬ ex242_s δ (j + k) ≤ 10 * δ :=
        fun h' => h ((ex242_s_step hδ0 h20 (j + k)).2.1 h')
      simp only [h', h, ↓reduceIte]

/-- **Exercise 24.2 (h)** (LS, p. 1056): with `δ²⁰ = 1/10` the worst SPE (value `1`) has outcome
path `(x_L, y_L)` for the first 20 periods and `(x_H, y_H)` thereafter. -/
theorem exercise_24_2_h {δ : ℝ} (hδ0 : 0 < δ) (h20 : δ ^ 20 = 1 / 10) :
    ls_IsSPE δ ex242_r (ex241_C 2) (rs_punish (ex242_z δ) (ex242_n δ) 1 1) ∧
      cg_U δ ex242_r (rs_punish (ex242_z δ) (ex242_n δ) 1 1) = 1 ∧
      IsLeast (ls_V δ ex242_r (ex241_C 2)) 1 ∧
      ∀ k, cg_path (rs_punish (ex242_z δ) (ex242_n δ) 1 1) k =
        if k < 20 then (0, 0) else (1, 1) := by
  obtain ⟨hδ, hδ1⟩ := ex242_delta.2.2 δ hδ0 h20
  have h := exercise_24_2_k hδ0 h20 (j := 0) (by norm_num)
  simp only [pow_zero, div_one, zero_add] at h
  exact ⟨h.1, h.2.1, exercise_24_2_e hδ hδ1, h.2.2.2⟩

/-- **Exercise 24.2 (i)** (LS, p. 1056): `v₁ = 1/δ`; `σ¹` plays `(x_L, y_L)` for 19 periods. -/
theorem exercise_24_2_i {δ : ℝ} (hδ0 : 0 < δ) (h20 : δ ^ 20 = 1 / 10) :
    (1 - δ) * ex242_r 0 0 + δ * (1 / δ) = 1 ∧
      ∀ k, cg_path (rs_punish (ex242_z δ) (ex242_n δ) 1 (1 / δ ^ 1)) k =
        if 1 + k < 20 then (0, 0) else (1, 1) := by
  have h := exercise_24_2_k hδ0 h20 (j := 1) (by norm_num)
  refine ⟨?_, h.2.2.2⟩
  have := h.2.2.1 (by norm_num)
  simpa using this

/-- **Exercise 24.2 (j)** (LS, p. 1057): `v₂ = 1/δ²` induces adherence to the first-period
outcome of `σ¹`; `σ²` plays `(x_L, y_L)` for 18 periods. -/
theorem exercise_24_2_j {δ : ℝ} (hδ0 : 0 < δ) (h20 : δ ^ 20 = 1 / 10) :
    (1 - δ) * ex242_r 0 0 + δ * (1 / δ ^ 2) = 1 / δ ∧
      ∀ k, cg_path (rs_punish (ex242_z δ) (ex242_n δ) 1 (1 / δ ^ 2)) k =
        if 2 + k < 20 then (0, 0) else (1, 1) := by
  have h := exercise_24_2_k hδ0 h20 (j := 2) (by norm_num)
  refine ⟨?_, h.2.2.2⟩
  have := h.2.2.1 (by norm_num)
  simpa using this

/-- **Exercise 24.2 (l)** (LS, p. 1057), bounds. If infinite repetition of the Ramsey outcome is
an SPE outcome then `δ ≥ 10/19`; and it is one for every `δ ∈ [20/29, 1)`. (The exact lowest
`δ` is not formalised.) -/
theorem exercise_24_2_l {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ((∃ σ, ls_IsSPE δ ex242_r (ex241_C 2) σ ∧ cg_path σ = fun _ => (1, 1)) → 10 / 19 ≤ δ) ∧
      (20 / 29 ≤ δ → ∃ σ, ls_IsSPE δ ex242_r (ex241_C 2) σ ∧ cg_path σ = fun _ => (1, 1)) := by
  refine ⟨fun ⟨σ, hσ, hp⟩ => ?_, fun hδ => ?_⟩
  · have hU : cg_U δ ex242_r σ = 10 := by
      unfold cg_U
      rw [hp, cg_pathValue_const hδ0 hδ1]
      norm_num [ex242_r]
    have h0 : σ [] = (1, 1) := by
      have := congrFun hp 0
      simpa [cg_path] using this
    obtain ⟨hcont, -, hdev⟩ := (lemma_24_6 hδ0 hδ1 ex242_r_abs_le σ).1 hσ
    have h1 := hdev 0
    rw [← eq_24_5_3 hδ0 hδ1 ex242_r_abs_le, hU, h0] at h1
    have h2 := rs_V_lower (c := 1) hδ0 hδ1 ex242_r_abs_le (fun x y hC => by
      have hxy : x = y := hC
      subst hxy
      fin_cases x
      · exact ⟨1, by norm_num [ex242_r]⟩
      · exact ⟨0, by norm_num [ex242_r]⟩) _ ⟨_, hcont 1 0, rfl⟩
    norm_num [ex242_r] at h1
    nlinarith
  · refine ⟨_, (ex242_spe hδ hδ1 10 ⟨by norm_num, le_rfl⟩).1, funext fun k => ?_⟩
    have h10 : ¬ (10 : ℝ) ≤ 10 * δ := by linarith
    rw [ex_punish_path _ _ 1 10 (fun _ => 10) rfl (fun k => ?_) k]
    · simp only [ex242_z, h10, ↓reduceIte]
    · have : δ ≠ 0 := by linarith
      simp only [ex242_n, h10, ↓reduceIte]
      field_simp
      ring

/-! ### Exercise 24.3 -/

/-- The government's return of Exercise 24.3 (LS, p. 1057):
`r(x, y) = −½[(U* − θ(y − x))² + y²]`. -/
noncomputable def ex243_r (U θ x y : ℝ) : ℝ := -(1 / 2) * ((U - θ * (y - x)) ^ 2 + y ^ 2)

/-- The government's best response `H(x) = θ(U* + θx)/(1 + θ²)`. -/
noncomputable def ex243_H (U θ x : ℝ) : ℝ := θ * (U + θ * x) / (1 + θ ^ 2)

/-- Actions `[0, 10]`. -/
abbrev ex243_K : Type := Set.Icc (0 : ℝ) 10

/-- The return on `[0, 10]²`. -/
noncomputable def ex243_rK (U θ : ℝ) (x y : ex243_K) : ℝ := ex243_r U θ x y

/-- Competitive equilibria `x = y`. -/
def ex243_C : Set (ex243_K × ex243_K) := {q | (q.1 : ℝ) = q.2}

/-- **Exercise 24.3 (a)** (LS, p. 1058): a private agent's forecast `ξ = y` uniquely maximises
`−½(y − ξ)²`, so in a competitive equilibrium `x = y` and `U = U*`. -/
theorem exercise_24_3_a (U θ x y : ℝ) :
    (∀ ξ, -(1 / 2) * (y - ξ) ^ 2 ≤ -(1 / 2) * (y - x) ^ 2) ↔ x = y ∧ U - θ * (y - x) = U := by
  constructor
  · intro h
    have h1 := h y
    have hx : x = y := by nlinarith [sq_nonneg (y - x), pow_eq_zero_iff (n := 2) (a := y - x)]
    refine ⟨hx, by rw [hx]; ring⟩
  · rintro ⟨rfl, -⟩ ξ
    nlinarith [sq_nonneg (x - ξ)]

/-- **Exercise 24.3 (b)** (LS, p. 1058): the best response. For all `y`,
`r(x, y) = r(x, H(x)) − ½(1 + θ²)(y − H(x))²`, so `H(x) = θ(U* + θx)/(1 + θ²)` is the unique
maximiser, with `r(x, H(x)) = −½(U* + θx)²/(1 + θ²)`; for `U*, θ ≥ 0` and `θU* ≤ 10` it maps
`[0, 10]` into `[0, 10]`. -/
theorem exercise_24_3_b (U θ x y : ℝ) :
    ex243_r U θ x y = ex243_r U θ x (ex243_H U θ x) - 1 / 2 * (1 + θ ^ 2) * (y - ex243_H U θ x) ^ 2
      ∧ ex243_r U θ x (ex243_H U θ x) = -(1 / 2) * (U + θ * x) ^ 2 / (1 + θ ^ 2) ∧
      (0 ≤ U → 0 ≤ θ → θ * U ≤ 10 → 0 ≤ x → x ≤ 10 →
        0 ≤ ex243_H U θ x ∧ ex243_H U θ x ≤ 10) := by
  have hk : 0 < 1 + θ ^ 2 := by positivity
  refine ⟨?_, ?_, fun hU hθ hθU hx0 hx1 => ⟨?_, ?_⟩⟩
  · unfold ex243_r ex243_H; field_simp; ring
  · unfold ex243_r ex243_H; field_simp; ring
  · unfold ex243_H; positivity
  · unfold ex243_H
    rw [div_le_iff₀ hk]
    nlinarith [mul_nonneg (sq_nonneg θ) (sub_nonneg.2 hx1)]

theorem ex243_br {U θ x : ℝ} (y : ℝ) : ex243_r U θ x y ≤ ex243_r U θ x (ex243_H U θ x) := by
  rw [(exercise_24_3_b U θ x y).1]
  have : 0 ≤ 1 / 2 * (1 + θ ^ 2) * (y - ex243_H U θ x) ^ 2 := by positivity
  linarith

/-- **Exercise 24.3 (c)** (LS, p. 1058): the Nash equilibrium is `x = y = θU*`, uniquely, with
value `v^N = −½U*²(1 + θ²)`. -/
theorem exercise_24_3_c (U θ x y : ℝ) :
    (x = y ∧ ∀ η, ex243_r U θ x η ≤ ex243_r U θ x y) ↔ x = θ * U ∧ y = θ * U ∧
      ex243_r U θ x y = -(1 / 2) * U ^ 2 * (1 + θ ^ 2) := by
  have hk : 0 < 1 + θ ^ 2 := by positivity
  have hfix : ex243_H U θ (θ * U) = θ * U := by unfold ex243_H; field_simp
  constructor
  · rintro ⟨rfl, hmax⟩
    have h1 := hmax (ex243_H U θ x)
    rw [(exercise_24_3_b U θ x x).1] at h1
    have h2 : (x - ex243_H U θ x) ^ 2 = 0 := by
      have : 0 ≤ (x - ex243_H U θ x) ^ 2 := sq_nonneg _
      nlinarith
    have h3 : x = ex243_H U θ x := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2; linarith
    have hx : x = θ * U := by
      unfold ex243_H at h3
      field_simp at h3
      nlinarith
    refine ⟨hx, hx, ?_⟩
    rw [hx]; unfold ex243_r; ring
  · rintro ⟨rfl, rfl, -⟩
    refine ⟨rfl, fun η => ?_⟩
    have := ex243_br (U := U) (θ := θ) (x := θ * U) η
    rwa [hfix] at this

/-- **Exercise 24.3 (d)** (LS, p. 1058): the Ramsey problem `max_y r(y, y) = −½(U*² + y²)` is
solved by `y = 0` uniquely, with `v^R = −½U*²`. -/
theorem exercise_24_3_d (U θ y : ℝ) :
    ex243_r U θ y y ≤ ex243_r U θ 0 0 ∧ (ex243_r U θ y y = ex243_r U θ 0 0 → y = 0) ∧
      ex243_r U θ 0 0 = -(1 / 2) * U ^ 2 := by
  unfold ex243_r
  refine ⟨by nlinarith [sq_nonneg y], fun h => ?_, by ring⟩
  have : y ^ 2 = 0 := by nlinarith
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

/-- **Exercise 24.3 (e)** (LS, p. 1058): the Ramsey outcome is better than the Nash outcome. -/
theorem exercise_24_3_e {U θ : ℝ} (hU : 0 < U) (hθ : 0 < θ) :
    ex243_r U θ (θ * U) (θ * U) < ex243_r U θ 0 0 := by
  unfold ex243_r
  nlinarith [mul_pos (mul_pos hθ hθ) (mul_pos hU hU)]

theorem ex243_abs_le {U θ : ℝ} (hU : 0 ≤ U) (hθ : 0 ≤ θ) (x y : ex243_K) :
    |ex243_rK U θ x y| ≤ 1 / 2 * ((U + 10 * θ) ^ 2 + 100) := by
  obtain ⟨x, hx0, hx1⟩ := x
  obtain ⟨y, hy0, hy1⟩ := y
  unfold ex243_rK ex243_r
  simp only
  rw [abs_le]
  constructor
  · have h1 : 0 ≤ 10 * θ + θ * (y - x) := by nlinarith
    have h2 : 0 ≤ 2 * U + 10 * θ - θ * (y - x) := by nlinarith
    nlinarith [mul_nonneg h1 h2]
  · nlinarith [sq_nonneg (U - θ * (y - x)), sq_nonneg y]

/-- **Exercise 24.3 (h)** (LS, p. 1058): with `U*, θ ≥ 0` and `θU* ≤ 10`, the recursive strategy
`v₁ = v^N`, `zʰ ≡ zᵍ ≡ θU*`, `V ≡ v^N` is an SPE that repeats the one-period Nash outcome. -/
theorem exercise_24_3_h {U θ δ : ℝ} (hU : 0 ≤ U) (hθ : 0 ≤ θ) (hθU : θ * U ≤ 10) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) :
    let xN : ex243_K := ⟨θ * U, by positivity, hθU⟩
    ls_IsSPE δ (ex243_rK U θ) ex243_C (cg_recStrat (fun _ => xN) (fun _ => xN)
        (fun _ _ _ => ex243_rK U θ xN xN) (ex243_rK U θ xN xN)) ∧
      cg_U δ (ex243_rK U θ) (cg_recStrat (fun _ => xN) (fun _ => xN)
        (fun _ _ _ => ex243_rK U θ xN xN) (ex243_rK U θ xN xN)) = ex243_rK U θ xN xN := by
  intro xN
  refine rs_nash_recursive hδ0 hδ1 (ex243_abs_le hU hθ) ⟨rfl, fun η => ?_⟩
  exact ((exercise_24_3_c U θ (θ * U) (θ * U)).2 ⟨rfl, rfl, by unfold ex243_r; ring⟩).2 η

/-- `r(x, y)` at `U* = 5`, `θ = 1`. -/
theorem ex243_r5 (x y : ex243_K) :
    ex243_rK 5 1 x y = -(1 / 2) * ((5 - ((y : ℝ) - x)) ^ 2 + (y : ℝ) ^ 2) := by
  unfold ex243_rK ex243_r; ring

/-- At `U* = 5`, `θ = 1`: every SPE value is at least `v̲ = −225/4 = min_x r(x, H(x))` (attained
at `x = 10`), and at most `v^R = −25/2`. -/
theorem ex243_V_bounds {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∀ v ∈ ls_V δ (ex243_rK 5 1) ex243_C, -225 / 4 ≤ v ∧ v ≤ -25 / 2 := by
  have hM := ex243_abs_le (U := 5) (θ := 1) (by norm_num) (by norm_num)
  intro v hv
  refine ⟨rs_V_lower hδ0 hδ1 hM (fun x y _ => ?_) v hv, ?_⟩
  · obtain ⟨x, hx0, hx1⟩ := x
    refine ⟨⟨(5 + x) / 2, by linarith, by linarith⟩, ?_⟩
    rw [ex243_r5]
    simp only
    nlinarith
  · have hR : cg_IsRamsey ex243_C (ex243_rK 5 1) ⟨0, le_rfl, by norm_num⟩
        ⟨0, le_rfl, by norm_num⟩ := by
      refine ⟨rfl, fun q hq => ?_⟩
      have hq' : (q.1 : ℝ) = q.2 := hq
      rw [ex243_r5, ex243_r5, hq']
      simp only
      nlinarith [sq_nonneg (q.2 : ℝ)]
    have := rs_V_subset_Icc (a := -1000) hδ0 hδ1 hM (fun q _ => by
      have := (abs_le.1 (hM q.1 q.2)).1; norm_num at this ⊢; linarith) hR hv
    have e : ex243_rK 5 1 ⟨0, le_rfl, by norm_num⟩ ⟨0, le_rfl, by norm_num⟩ = -25 / 2 := by
      rw [ex243_r5]; norm_num
    rw [e] at this
    exact this.2

/-- The repeated action `ỹ = √(1650/19) ≈ 9.32` of method 3 in Exercise 24.3 (j), with
`r(ỹ, ỹ) = −2125/38`. -/
noncomputable def ex243_yt : ex243_K :=
  ⟨Real.sqrt (1650 / 19), Real.sqrt_nonneg _, by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1650 / 19 by norm_num)
    nlinarith [Real.sqrt_nonneg (1650 / 19 : ℝ)]⟩

open Classical in
/-- The prescription of the worst SPE of Exercise 24.3 (j): the stick `x = y = 10` at the state
`v̲ = −225/4`, and `ỹ` at the state `v₁ = −2125/38`. -/
noncomputable def ex243_zj (s : ℝ) : ex243_K × ex243_K :=
  if s = -225 / 4 then (⟨10, by norm_num, le_rfl⟩, ⟨10, by norm_num, le_rfl⟩)
  else (ex243_yt, ex243_yt)

/-- **Exercise 24.3 (j)** (LS, p. 1058), at `δ = 0.95`, `U* = 5`, `θ = 1`: a recursive SPE that
attains the worst value `v̲ = −225/4` (method 3 of §24.14.3). From `v̲` play the stick
`x = y = 10` with continuation `v₁ = −2125/38`; at `v₁` repeat `ỹ = √(1650/19)` forever
(`r(ỹ, ỹ) = v₁`); after any deviation return to `v̲`. Its outcome path is `(10, 10)` and then
`(ỹ, ỹ)` forever. -/
theorem exercise_24_3_j :
    ls_IsSPE (19 / 20) (ex243_rK 5 1) ex243_C
        (rs_punish ex243_zj (fun _ => -2125 / 38) (-225 / 4) (-225 / 4)) ∧
      cg_U (19 / 20) (ex243_rK 5 1)
        (rs_punish ex243_zj (fun _ => -2125 / 38) (-225 / 4) (-225 / 4)) = -225 / 4 ∧
      ∀ k, cg_path (rs_punish ex243_zj (fun _ => -2125 / 38) (-225 / 4) (-225 / 4)) k =
        if k = 0 then (⟨10, by norm_num, le_rfl⟩, ⟨10, by norm_num, le_rfl⟩)
        else (ex243_yt, ex243_yt) := by
  have hM := ex243_abs_le (U := 5) (θ := 1) (by norm_num) (by norm_num)
  have hyt2 : (ex243_yt : ℝ) ^ 2 = 1650 / 19 := Real.sq_sqrt (by norm_num)
  have hyt0 : 0 ≤ (ex243_yt : ℝ) := ex243_yt.2.1
  have hyt93 : 93 / 10 ≤ (ex243_yt : ℝ) := by nlinarith
  have hne : (-2125 / 38 : ℝ) ≠ -225 / 4 := by norm_num
  have hz1 : ex243_zj (-225 / 4) = (⟨10, by norm_num, le_rfl⟩, ⟨10, by norm_num, le_rfl⟩) := by
    simp [ex243_zj]
  have hz2 : ex243_zj (-2125 / 38) = (ex243_yt, ex243_yt) := by simp [ex243_zj, hne]
  have hS : ∀ s ∈ ({-225 / 4, -2125 / 38} : Set ℝ), s = -225 / 4 ∨ s = -2125 / 38 :=
    fun s hs => hs
  obtain ⟨hspe, hval⟩ := rs_punish_spe (C := ex243_C) (z := ex243_zj) (n := fun _ => -2125 / 38)
    (by norm_num : (0 : ℝ) ≤ 19 / 20) (by norm_num) hM
    ((Set.finite_singleton _).insert _).isBounded (Or.inl rfl) (fun _ _ => Or.inr rfl)
    (fun s hs => by rcases hS s hs with rfl | rfl <;> simp only [hz1, hz2] <;> rfl)
    (fun s hs => by
      rcases hS s hs with rfl | rfl
      · rw [hz1, ex243_r5]; norm_num
      · rw [hz2, ex243_r5, hyt2]; norm_num)
    (fun s hs η => by
      rcases hS s hs with rfl | rfl
      · rw [hz1, ex243_r5]; nlinarith [sq_nonneg (2 * (η : ℝ) - 15)]
      · rw [hz2, ex243_r5]; nlinarith [sq_nonneg (2 * (η : ℝ) - 5 - ex243_yt)])
    (-225 / 4) (Or.inl rfl)
  refine ⟨hspe, hval, fun k => ?_⟩
  rw [ex_punish_path ex243_zj (fun _ => -2125 / 38) (-225 / 4) (-225 / 4)
    (fun k => if k = 0 then -225 / 4 else -2125 / 38) (by simp) (fun k => by simp) k]
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte, hz1]
  · simp only [hk, ↓reduceIte, hz2]

/-- **Exercise 24.3 (i)** (LS, p. 1058), at `δ = 0.95`, `U* = 5`, `θ = 1`. The worst SPE value
is `v̲ = −225/4 = −56.25` (every SPE value is at least `min_x r(x, H(x))`, and the SPE of
`exercise_24_3_j` attains it). The repeated Ramsey value is `v^R = −25/2`, the Nash value
`v^N = −25`, and Abreu's stick-and-carrot strategy (stick `10`, carrot `0`) is an SPE with value
`−15`. -/
theorem exercise_24_3_i :
    IsLeast (ls_V (19 / 20) (ex243_rK 5 1) ex243_C) (-225 / 4) ∧
      ex243_rK 5 1 ⟨0, le_rfl, by norm_num⟩ ⟨0, le_rfl, by norm_num⟩ = -25 / 2 ∧
      ex243_rK 5 1 ⟨5, by norm_num, by norm_num⟩ ⟨5, by norm_num, by norm_num⟩ = -25 ∧
      (-15 : ℝ) ∈ ls_V (19 / 20) (ex243_rK 5 1) ex243_C := by
  have hM := ex243_abs_le (U := 5) (θ := 1) (by norm_num) (by norm_num)
  have hδ0 : (0 : ℝ) < 19 / 20 := by norm_num
  have hδ1 : (19 / 20 : ℝ) < 1 := by norm_num
  let x10 : ex243_K := ⟨10, by norm_num, le_rfl⟩
  let x0 : ex243_K := ⟨0, le_rfl, by norm_num⟩
  obtain ⟨hσ, hv, -⟩ := exercise_24_3_j
  refine ⟨⟨⟨_, hσ, hv⟩, fun v hv => (ex243_V_bounds hδ0.le hδ1 v hv).1⟩,
    by rw [ex243_r5]; norm_num, by rw [ex243_r5]; norm_num, ?_⟩
  have hst : ∀ η, (1 - 19 / 20) * ex243_rK 5 1 x10 η + 19 / 20 * ((1 - 19 / 20) *
      ex243_rK 5 1 x10 x10 + 19 / 20 * ex243_rK 5 1 x0 x0) ≤
      (1 - 19 / 20) * ex243_rK 5 1 x10 x10 + 19 / 20 * ex243_rK 5 1 x0 x0 := fun η => by
    rw [ex243_r5, ex243_r5, ex243_r5]
    simp only [x10, x0]
    nlinarith [sq_nonneg (2 * (η : ℝ) - 15)]
  have hca : ∀ η, (1 - 19 / 20) * ex243_rK 5 1 x0 η + 19 / 20 * ((1 - 19 / 20) *
      ex243_rK 5 1 x10 x10 + 19 / 20 * ex243_rK 5 1 x0 x0) ≤ ex243_rK 5 1 x0 x0 := fun η => by
    rw [ex243_r5, ex243_r5, ex243_r5]
    simp only [x10, x0]
    nlinarith [sq_nonneg (η : ℝ)]
  obtain ⟨h1, h2⟩ := eq_24_12_4 (C := ex243_C) hδ0.le hδ1 hM rfl rfl hst hca
  refine ⟨_, h1, ?_⟩
  rw [h2, ex243_r5, ex243_r5]; norm_num

/-- **Exercise 24.3 (k)** (LS, p. 1058). With `U*, θ > 0` and `θU* ≤ 10`, reversion to Nash
supports the Ramsey outcome `y = 0` (the incentive constraint (24.7.2) holds) iff
`δ ≥ δ_c = 1/(2 + θ²)`; then the trigger strategy is an SPE. At `θ = 1`, `δ_c = 1/3`. -/
theorem exercise_24_3_k {U θ δ : ℝ} (hU : 0 < U) (hθ : 0 < θ) (hθU : θ * U ≤ 10) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) :
    let x0 : ex243_K := ⟨0, le_rfl, by norm_num⟩
    let xN : ex243_K := ⟨θ * U, by positivity, hθU⟩
    ((∀ η, (1 - δ) * ex243_rK U θ x0 η + δ * ex243_rK U θ xN xN ≤ ex243_rK U θ x0 x0) ↔
        1 / (2 + θ ^ 2) ≤ δ) ∧
      (1 / (2 + θ ^ 2) ≤ δ → ls_IsSPE δ (ex243_rK U θ) ex243_C (rep_trigger x0 x0 xN xN)) ∧
      (θ = 1 → 1 / (2 + θ ^ 2) = 1 / 3) := by
  intro x0 xN
  have hk : 1 < 1 + θ ^ 2 := by nlinarith
  set k := 1 + θ ^ 2 with hkdef
  set A := U ^ 2 / 2 with hA
  have hApos : 0 < A := by positivity
  have hH0 : ex243_H U θ 0 = θ * U / k := by unfold ex243_H; rw [hkdef]; ring
  have hH0mem : 0 ≤ θ * U / k ∧ θ * U / k ≤ 10 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hr0H : ex243_r U θ 0 (θ * U / k) = -(A / k) := by
    have := (exercise_24_3_b U θ 0 0).2.1
    rw [hH0] at this; rw [this, hA, hkdef]; ring
  have hrN : ex243_rK U θ xN xN = -(A * k) := by
    unfold ex243_rK ex243_r; simp only [xN]; rw [hA, hkdef]; ring
  have hr00 : ex243_rK U θ x0 x0 = -A := by
    unfold ex243_rK ex243_r; simp only [x0]; rw [hA]; ring
  have hbr : ∀ η : ex243_K, ex243_rK U θ x0 η ≤ -(A / k) := fun η => by
    have := ex243_br (U := U) (θ := θ) (x := 0) η
    rw [hH0, hr0H] at this; exact this
  have key : (1 - δ) * (-(A / k)) + δ * (-(A * k)) ≤ -A ↔ 1 / (2 + θ ^ 2) ≤ δ := by
    have e : (1 - δ) * (-(A / k)) + δ * (-(A * k)) + A = A * (k - 1) * (1 - δ * (1 + k)) / k := by
      field_simp; ring
    have hpos : 0 < A * (k - 1) / k := by
      apply div_pos (mul_pos hApos (by linarith)) (by linarith)
    have e2 : (2 + θ ^ 2) = 1 + k := by rw [hkdef]; ring
    rw [e2, div_le_iff₀ (by linarith)]
    constructor
    · intro h
      have : A * (k - 1) * (1 - δ * (1 + k)) / k ≤ 0 := by linarith
      rw [mul_div_right_comm] at this
      have := (mul_nonpos_iff.1 this)
      rcases this with ⟨h1, h2⟩ | ⟨h1, _⟩
      · linarith
      · linarith
    · intro h
      have : A * (k - 1) * (1 - δ * (1 + k)) / k ≤ 0 := by
        rw [mul_div_right_comm]
        exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
      linarith
  have hiff : (∀ η, (1 - δ) * ex243_rK U θ x0 η + δ * ex243_rK U θ xN xN ≤
      ex243_rK U θ x0 x0) ↔ 1 / (2 + θ ^ 2) ≤ δ := by
    rw [← key, hrN, hr00]
    constructor
    · intro h
      have := h ⟨θ * U / k, hH0mem.1, hH0mem.2⟩
      have e : ex243_rK U θ x0 ⟨θ * U / k, hH0mem.1, hH0mem.2⟩ = -(A / k) := by
        unfold ex243_rK; exact hr0H
      rw [e] at this; exact this
    · intro h η
      have := mul_le_mul_of_nonneg_left (hbr η) (by linarith : (0 : ℝ) ≤ 1 - δ)
      linarith
  refine ⟨hiff, fun hδ => ?_, fun h1 => by rw [h1]; norm_num⟩
  have hNash : cg_IsNash ex243_C (ex243_rK U θ) xN xN :=
    ⟨rfl, fun η =>
      ((exercise_24_3_c U θ (θ * U) (θ * U)).2 ⟨rfl, rfl, by unfold ex243_r; ring⟩).2 η⟩
  exact (eq_24_7_2 (C := ex243_C) hδ0 hδ1 (ex243_abs_le hU.le hθ.le) rfl hNash).2.1 (hiff.2 hδ)

/-- **Exercise 24.3 (l)** (LS, p. 1058), at `U* = 5`, `θ = 1`. Repetition of the Ramsey outcome
is an SPE outcome (with the worst punishment available) iff `δ ≥ δ̃_c = 1/8`; for such `δ` it is
supported by reverting to Abreu's stick-and-carrot SPE. At `δ̃_c = 1/8` the worst SPE value is
`−225/4`, attained by that stick-and-carrot strategy. -/
theorem exercise_24_3_l {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ((∃ σ, ls_IsSPE δ (ex243_rK 5 1) ex243_C σ ∧
        cg_path σ = fun _ => (⟨0, le_rfl, by norm_num⟩, ⟨0, le_rfl, by norm_num⟩)) ↔
      1 / 8 ≤ δ) ∧ IsLeast (ls_V (1 / 8) (ex243_rK 5 1) ex243_C) (-225 / 4) := by
  have hM := ex243_abs_le (U := 5) (θ := 1) (by norm_num) (by norm_num)
  let x10 : ex243_K := ⟨10, by norm_num, le_rfl⟩
  let x0 : ex243_K := ⟨0, le_rfl, by norm_num⟩
  have hsc : ∀ d : ℝ, 0 ≤ d → d < 1 → 1 / 8 ≤ d →
      ls_IsSPE d (ex243_rK 5 1) ex243_C (cg_recStrat (cg_scZh (ex243_rK 5 1 x0 x0) x0 x10)
        (cg_scZg (ex243_rK 5 1 x0 x0) x0 x10)
        (cg_scV (ex243_rK 5 1 x0 x0) ((1 - d) * ex243_rK 5 1 x10 x10 + d * ex243_rK 5 1 x0 x0)
          x0 x10 x0 x10)
        ((1 - d) * ex243_rK 5 1 x10 x10 + d * ex243_rK 5 1 x0 x0)) ∧
      cg_U d (ex243_rK 5 1) (cg_recStrat (cg_scZh (ex243_rK 5 1 x0 x0) x0 x10)
        (cg_scZg (ex243_rK 5 1 x0 x0) x0 x10)
        (cg_scV (ex243_rK 5 1 x0 x0) ((1 - d) * ex243_rK 5 1 x10 x10 + d * ex243_rK 5 1 x0 x0)
          x0 x10 x0 x10)
        ((1 - d) * ex243_rK 5 1 x10 x10 + d * ex243_rK 5 1 x0 x0)) =
        (1 - d) * ex243_rK 5 1 x10 x10 + d * ex243_rK 5 1 x0 x0 := by
    intro d hd0 hd1 hd
    refine eq_24_12_4 hd0 hd1 hM rfl rfl (fun η => ?_) (fun η => ?_)
    · rw [ex243_r5, ex243_r5, ex243_r5]
      simp only [x10, x0]
      nlinarith [sq_nonneg (2 * (η : ℝ) - 15), mul_nonneg (sub_nonneg.2 hd) (by linarith :
        (0 : ℝ) ≤ 1 - d)]
    · rw [ex243_r5, ex243_r5, ex243_r5]
      simp only [x10, x0]
      nlinarith [sq_nonneg (2 * (η : ℝ) - 5), mul_nonneg (sub_nonneg.2 hd) (by linarith :
        (0 : ℝ) ≤ 1 - d)]
  refine ⟨⟨fun ⟨σ, hσ, hp⟩ => ?_, fun hδ => ?_⟩, ?_⟩
  · have hU : cg_U δ (ex243_rK 5 1) σ = -25 / 2 := by
      unfold cg_U
      rw [hp, cg_pathValue_const hδ0 hδ1, ex243_r5]
      norm_num
    have h0 : σ [] = (x0, x0) := by
      have := congrFun hp 0
      simpa [cg_path] using this
    obtain ⟨hcont, -, hdev⟩ := (lemma_24_6 hδ0 hδ1 hM σ).1 hσ
    have h1 := hdev ⟨5 / 2, by norm_num, by norm_num⟩
    rw [← eq_24_5_3 hδ0 hδ1 hM, hU, h0] at h1
    have h2 := (ex243_V_bounds hδ0 hδ1 _ ⟨_, hcont x0 ⟨5 / 2, by norm_num, by norm_num⟩, rfl⟩).1
    rw [ex243_r5] at h1
    simp only [x0] at h1
    norm_num at h1
    nlinarith
  · obtain ⟨h1, h2⟩ := hsc δ hδ0 hδ1 hδ
    have hτ := (definition_24_6 hδ0 hδ1 hM _).1 h1
    have hd : ∀ (t : ℕ) (η : ex243_K), η ≠ ((fun _ => (x0, x0)) t : ex243_K × ex243_K).2 →
        (1 - δ) * ex243_rK 5 1 ((fun _ => (x0, x0)) t : ex243_K × ex243_K).1 η +
          δ * cg_U δ (ex243_rK 5 1) (cg_recStrat (cg_scZh (ex243_rK 5 1 x0 x0) x0 x10)
            (cg_scZg (ex243_rK 5 1 x0 x0) x0 x10)
            (cg_scV (ex243_rK 5 1 x0 x0)
              ((1 - δ) * ex243_rK 5 1 x10 x10 + δ * ex243_rK 5 1 x0 x0) x0 x10 x0 x10)
            ((1 - δ) * ex243_rK 5 1 x10 x10 + δ * ex243_rK 5 1 x0 x0)) ≤
          cg_Ut δ (ex243_rK 5 1) (fun _ => (x0, x0)) t := by
      intro t η _
      rw [h2, cg_Ut, cg_pathValue_const hδ0 hδ1, ex243_r5, ex243_r5, ex243_r5]
      simp only [x10, x0]
      nlinarith [sq_nonneg (2 * (η : ℝ) - 5), mul_nonneg (sub_nonneg.2 hδ) (by linarith :
        (0 : ℝ) ≤ 1 - δ)]
    obtain ⟨hspe, hpath⟩ := cg_follow_spe hδ0 hδ1 hM hτ (fun _ => rfl) hd
    exact ⟨_, (definition_24_6 hδ0 hδ1 hM _).2 hspe, hpath⟩
  · obtain ⟨h1, h2⟩ := hsc (1 / 8) (by norm_num) (by norm_num) le_rfl
    refine ⟨⟨_, h1, ?_⟩, fun v hv => (ex243_V_bounds (by norm_num) (by norm_num) v hv).1⟩
    rw [h2, ex243_r5, ex243_r5]
    norm_num

/-- **Exercise 24.3 (m)** (LS, p. 1058), at `δ = 0.08 < δ̃_c`, `U* = 5`, `θ = 1`: every SPE
value lies strictly between `−225/4` and the Ramsey value `−25/2`; neither bound is attained.
(The exact best and worst values solve the four equations (24.13.5)–(24.13.8); they are not
computed here.) -/
theorem exercise_24_3_m :
    ∀ v ∈ ls_V (2 / 25) (ex243_rK 5 1) ex243_C, -225 / 4 < v ∧ v < -25 / 2 := by
  have hM := ex243_abs_le (U := 5) (θ := 1) (by norm_num) (by norm_num)
  have hδ0 : (0 : ℝ) ≤ 2 / 25 := by norm_num
  have hδ1 : (2 / 25 : ℝ) < 1 := by norm_num
  have hB := ex243_V_bounds hδ0 hδ1
  rintro _ ⟨σ, hσ, rfl⟩
  have hv := hB _ ⟨σ, hσ, rfl⟩
  obtain ⟨hcont, hC, hdev⟩ := (lemma_24_6 hδ0 hδ1 hM σ).1 hσ
  have hrec := eq_24_5_3 hδ0 hδ1 hM σ
  have hW := hB _ ⟨_, hcont (σ []).1 (σ []).2, rfl⟩
  have hCq : ((σ []).1 : ℝ) = (σ []).2 := hC
  have hrq : ex243_rK 5 1 (σ []).1 (σ []).2 = -(1 / 2) * (25 + ((σ []).1 : ℝ) ^ 2) := by
    rw [ex243_r5, ← hCq]; ring
  have hx0 : 0 ≤ ((σ []).1 : ℝ) := (σ []).1.2.1
  have hx1 : ((σ []).1 : ℝ) ≤ 10 := (σ []).1.2.2
  have hdevt : ∀ t (ht0 : 0 ≤ t) (ht1 : t ≤ 10),
      (1 - 2 / 25) * (-(1 / 2) * ((5 - (t - ((σ []).1 : ℝ))) ^ 2 + t ^ 2)) + 2 / 25 * (-225 / 4)
        ≤ cg_U (2 / 25) (ex243_rK 5 1) σ := by
    intro t ht0 ht1
    have h1 := hdev ⟨t, ht0, ht1⟩
    have h2 := (hB _ ⟨_, hcont (σ []).1 ⟨t, ht0, ht1⟩, rfl⟩).1
    rw [← hrec, ex243_r5] at h1
    simp only at h1
    nlinarith
  rw [hrq] at hrec
  set x : ℝ := ((σ []).1 : ℝ) with hx
  set W := cg_U (2 / 25) (ex243_rK 5 1) (cg_cont σ [σ []]) with hWdef
  constructor
  · by_contra h
    push Not at h
    have h1 := hdevt ((5 + x) / 2) (by linarith) (by linarith)
    have hx10 : 10 ≤ x := by nlinarith
    nlinarith
  · by_contra h
    push Not at h
    have hxx : x = 0 := by nlinarith
    have h1 := hdevt (5 / 2) (by norm_num) (by norm_num)
    rw [hxx] at h1
    nlinarith

end LS.CredibleGovernmentI

set_option linter.style.longLine false
#print axioms LS.CredibleGovernmentI.definition_24_1
#print axioms LS.CredibleGovernmentI.definition_24_2
#print axioms LS.CredibleGovernmentI.definition_24_3
#print axioms LS.CredibleGovernmentI.definition_24_5
#print axioms LS.CredibleGovernmentI.op_vN_le_vR
#print axioms LS.CredibleGovernmentI.op_dictatorial_ge_ramsey
#print axioms LS.CredibleGovernmentI.op_bbU
#print axioms LS.CredibleGovernmentI.op_bbR
#print axioms LS.CredibleGovernmentI.table_24_3_1_CE
#print axioms LS.CredibleGovernmentI.table_24_3_1
#print axioms LS.CredibleGovernmentI.tax_u
#print axioms LS.CredibleGovernmentI.tax_r
#print axioms LS.CredibleGovernmentI.tax_ell
#print axioms LS.CredibleGovernmentI.tax_Wc
#print axioms LS.CredibleGovernmentI.tax_log_sub_le
#print axioms LS.CredibleGovernmentI.tax_log_sub_lt
#print axioms LS.CredibleGovernmentI.tax_ell_interior
#print axioms LS.CredibleGovernmentI.tax_ell_corner
#print axioms LS.CredibleGovernmentI.tax_ell_nonneg
#print axioms LS.CredibleGovernmentI.tax_ell_le_one
#print axioms LS.CredibleGovernmentI.tax_ell_lt_one
#print axioms LS.CredibleGovernmentI.tax_ell_continuous
#print axioms LS.CredibleGovernmentI.tax_household
#print axioms LS.CredibleGovernmentI.tax_CE_iff
#print axioms LS.CredibleGovernmentI.tax_Wc_interior
#print axioms LS.CredibleGovernmentI.tax_Wc_corner
#print axioms LS.CredibleGovernmentI.tax_best_response
#print axioms LS.CredibleGovernmentI.tax_IsNash
#print axioms LS.CredibleGovernmentI.tax_nash_iff
#print axioms LS.CredibleGovernmentI.tax_nash_production
#print axioms LS.CredibleGovernmentI.tax_dictatorial
#print axioms LS.CredibleGovernmentI.tax_r_half_antitone
#print axioms LS.CredibleGovernmentI.tax_Wc_le_half
#print axioms LS.CredibleGovernmentI.tax_Wc_half_lt
#print axioms LS.CredibleGovernmentI.tax_Wc_zero_lt
#print axioms LS.CredibleGovernmentI.tax_Wc_continuousOn
#print axioms LS.CredibleGovernmentI.tax_ramsey_exists
#print axioms LS.CredibleGovernmentI.tax_ramsey_lt_half
#print axioms LS.CredibleGovernmentI.tax_ramsey_allocation
#print axioms LS.CredibleGovernmentI.tax_time_inconsistency
#print axioms LS.CredibleGovernmentI.eq_24_5_1
#print axioms LS.CredibleGovernmentI.eq_24_5_2
#print axioms LS.CredibleGovernmentI.rep_path_spec
#print axioms LS.CredibleGovernmentI.rep_cont_apply
#print axioms LS.CredibleGovernmentI.eq_24_5_3
#print axioms LS.CredibleGovernmentI.ls_IsSPE
#print axioms LS.CredibleGovernmentI.definition_24_6
#print axioms LS.CredibleGovernmentI.proposition_24_1
#print axioms LS.CredibleGovernmentI.eq_24_6_1
#print axioms LS.CredibleGovernmentI.eq_24_6_2
#print axioms LS.CredibleGovernmentI.lemma_24_6
#print axioms LS.CredibleGovernmentI.rep_nash_repetition
#print axioms LS.CredibleGovernmentI.rep_trigger
#print axioms LS.CredibleGovernmentI.rep_follow_const
#print axioms LS.CredibleGovernmentI.eq_24_7_1
#print axioms LS.CredibleGovernmentI.eq_24_7_2
#print axioms LS.CredibleGovernmentI.eq_24_7_3
#print axioms LS.CredibleGovernmentI.rep_trigger_cutoff
#print axioms LS.CredibleGovernmentI.ls_V
#print axioms LS.CredibleGovernmentI.aps_V_eq
#print axioms LS.CredibleGovernmentI.ls_Admissible
#print axioms LS.CredibleGovernmentI.ls_B
#print axioms LS.CredibleGovernmentI.ls_SelfGenerating
#print axioms LS.CredibleGovernmentI.aps_B_eq_image
#print axioms LS.CredibleGovernmentI.aps_B_subset_cg
#print axioms LS.CredibleGovernmentI.aps_B_eq_cg
#print axioms LS.CredibleGovernmentI.aps_B_mono
#print axioms LS.CredibleGovernmentI.aps_B_isCompact
#print axioms LS.CredibleGovernmentI.theorem_24_1
#print axioms LS.CredibleGovernmentI.eq_24_8_1
#print axioms LS.CredibleGovernmentI.aps_V_subset_B
#print axioms LS.CredibleGovernmentI.aps_V_isCompact
#print axioms LS.CredibleGovernmentI.aps_V_eq_B
#print axioms LS.CredibleGovernmentI.aps_algorithm
#print axioms LS.CredibleGovernmentI.ls_SelfEnforcing
#print axioms LS.CredibleGovernmentI.eq_24_10_2
#print axioms LS.CredibleGovernmentI.aps_selfEnf
#print axioms LS.CredibleGovernmentI.aps_selfEnf_cont_single
#print axioms LS.CredibleGovernmentI.aps_selfEnf_cont
#print axioms LS.CredibleGovernmentI.proposition_24_2
#print axioms LS.CredibleGovernmentI.proposition_24_2_counterexample
#print axioms LS.CredibleGovernmentI.aps_nash_selfEnforcing
#print axioms LS.CredibleGovernmentI.definition_24_11
#print axioms LS.CredibleGovernmentI.eq_24_11_2
#print axioms LS.CredibleGovernmentI.eq_24_11_3
#print axioms LS.CredibleGovernmentI.definition_24_12_if
#print axioms LS.CredibleGovernmentI.definition_24_12_only_if
#print axioms LS.CredibleGovernmentI.definition_24_12_counterexample
#print axioms LS.CredibleGovernmentI.rs_nash_recursive
#print axioms LS.CredibleGovernmentI.eq_24_12_1
#print axioms LS.CredibleGovernmentI.eq_24_12_2
#print axioms LS.CredibleGovernmentI.eq_24_12_4
#print axioms LS.CredibleGovernmentI.eq_24_12_4_counterexample
#print axioms LS.CredibleGovernmentI.rs_stickCarrot_selfEnforcing
#print axioms LS.CredibleGovernmentI.rs_V_subset_Icc
#print axioms LS.CredibleGovernmentI.eq_24_13_3
#print axioms LS.CredibleGovernmentI.rs_V_lower
#print axioms LS.CredibleGovernmentI.rs_vmax
#print axioms LS.CredibleGovernmentI.eq_24_13_4
#print axioms LS.CredibleGovernmentI.rs_temptation_small_delta
#print axioms LS.CredibleGovernmentI.eq_24_13_5
#print axioms LS.CredibleGovernmentI.rs_punish
#print axioms LS.CredibleGovernmentI.rs_punish_spe
#print axioms LS.CredibleGovernmentI.rs_m1
#print axioms LS.CredibleGovernmentI.rs_m1_closed
#print axioms LS.CredibleGovernmentI.rs_m1_mono
#print axioms LS.CredibleGovernmentI.rs_m1_unbounded
#print axioms LS.CredibleGovernmentI.rs_method1
#print axioms LS.CredibleGovernmentI.rs_method2
#print axioms LS.CredibleGovernmentI.rs_method3
#print axioms LS.CredibleGovernmentI.taxr_X
#print axioms LS.CredibleGovernmentI.taxr_Y
#print axioms LS.CredibleGovernmentI.taxr_r
#print axioms LS.CredibleGovernmentI.taxr_C
#print axioms LS.CredibleGovernmentI.taxr_abs_log_le
#print axioms LS.CredibleGovernmentI.taxr_abs_le
#print axioms LS.CredibleGovernmentI.taxr_nash_iff
#print axioms LS.CredibleGovernmentI.taxr_V_lower
#print axioms LS.CredibleGovernmentI.taxr_worst_value
#print axioms LS.CredibleGovernmentI.taxr_book_worst
#print axioms LS.CredibleGovernmentI.taxr_book_abreu
#print axioms LS.CredibleGovernmentI.taxr_nash_reversion_cutoff
#print axioms LS.CredibleGovernmentI.fin_U
#print axioms LS.CredibleGovernmentI.fin_IsSPE
#print axioms LS.CredibleGovernmentI.fin_U_succ
#print axioms LS.CredibleGovernmentI.fin_U_const
#print axioms LS.CredibleGovernmentI.fin_unique_nash
#print axioms LS.CredibleGovernmentI.ex241_r2
#print axioms LS.CredibleGovernmentI.ex241_r3
#print axioms LS.CredibleGovernmentI.ex241_C
#print axioms LS.CredibleGovernmentI.exercise_24_1_a
#print axioms LS.CredibleGovernmentI.ex241_uniq2
#print axioms LS.CredibleGovernmentI.exercise_24_1_b
#print axioms LS.CredibleGovernmentI.exercise_24_1_c
#print axioms LS.CredibleGovernmentI.exercise_24_1_d
#print axioms LS.CredibleGovernmentI.ex241_σe
#print axioms LS.CredibleGovernmentI.exercise_24_1_e
#print axioms LS.CredibleGovernmentI.ex241_σf
#print axioms LS.CredibleGovernmentI.ex241_σf'
#print axioms LS.CredibleGovernmentI.exercise_24_1_f
#print axioms LS.CredibleGovernmentI.ex241_r3_abs_le
#print axioms LS.CredibleGovernmentI.ex_V_not_interval
#print axioms LS.CredibleGovernmentI.ex_punish_path
#print axioms LS.CredibleGovernmentI.ex242_r
#print axioms LS.CredibleGovernmentI.ex242_r_abs_le
#print axioms LS.CredibleGovernmentI.exercise_24_2_a
#print axioms LS.CredibleGovernmentI.exercise_24_2_c
#print axioms LS.CredibleGovernmentI.exercise_24_2_d
#print axioms LS.CredibleGovernmentI.ex242_z
#print axioms LS.CredibleGovernmentI.ex242_n
#print axioms LS.CredibleGovernmentI.ex242_spe
#print axioms LS.CredibleGovernmentI.ex242_V
#print axioms LS.CredibleGovernmentI.exercise_24_2_e
#print axioms LS.CredibleGovernmentI.exercise_24_2_g
#print axioms LS.CredibleGovernmentI.ex242_delta
#print axioms LS.CredibleGovernmentI.exercise_24_2_f
#print axioms LS.CredibleGovernmentI.ex242_s
#print axioms LS.CredibleGovernmentI.ex242_s_step
#print axioms LS.CredibleGovernmentI.exercise_24_2_k
#print axioms LS.CredibleGovernmentI.exercise_24_2_h
#print axioms LS.CredibleGovernmentI.exercise_24_2_i
#print axioms LS.CredibleGovernmentI.exercise_24_2_j
#print axioms LS.CredibleGovernmentI.exercise_24_2_l
#print axioms LS.CredibleGovernmentI.ex243_r
#print axioms LS.CredibleGovernmentI.ex243_H
#print axioms LS.CredibleGovernmentI.ex243_K
#print axioms LS.CredibleGovernmentI.ex243_rK
#print axioms LS.CredibleGovernmentI.ex243_C
#print axioms LS.CredibleGovernmentI.exercise_24_3_a
#print axioms LS.CredibleGovernmentI.exercise_24_3_b
#print axioms LS.CredibleGovernmentI.ex243_br
#print axioms LS.CredibleGovernmentI.exercise_24_3_c
#print axioms LS.CredibleGovernmentI.exercise_24_3_d
#print axioms LS.CredibleGovernmentI.exercise_24_3_e
#print axioms LS.CredibleGovernmentI.ex243_abs_le
#print axioms LS.CredibleGovernmentI.exercise_24_3_h
#print axioms LS.CredibleGovernmentI.ex243_r5
#print axioms LS.CredibleGovernmentI.ex243_V_bounds
#print axioms LS.CredibleGovernmentI.ex243_yt
#print axioms LS.CredibleGovernmentI.ex243_zj
#print axioms LS.CredibleGovernmentI.exercise_24_3_j
#print axioms LS.CredibleGovernmentI.exercise_24_3_i
#print axioms LS.CredibleGovernmentI.exercise_24_3_k
#print axioms LS.CredibleGovernmentI.exercise_24_3_l
#print axioms LS.CredibleGovernmentI.exercise_24_3_m
