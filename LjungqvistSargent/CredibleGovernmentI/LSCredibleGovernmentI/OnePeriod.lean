/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import DynamicGames.CGOnePeriod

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
