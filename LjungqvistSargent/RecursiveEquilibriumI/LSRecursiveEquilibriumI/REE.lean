/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRecursiveEquilibriumI.FirmProblem
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# Recursive competitive equilibrium of the adjustment-cost industry

Ljungqvist and Sargent (LS), §7.2, pp. 228–229: the actual law of motion (7.2.10), the
definition of a recursive competitive (rational expectations) equilibrium, the operator `M`, and
the claim that `M` is not a contraction and that iterations on `M` can diverge.

With `n` identical firms, each using the policy `h(y, Y) = y + κ₀ − κ₂Y` of `FirmProblem`, the
actual law is `Y' = nh(Y/n, Y) = nκ₀ + (1 − nκ₂)Y` (`eq_7_2_10`). So `M` maps the perceived
`(H₀, H₁)` to `(nκ₀(H), 1 − nκ₂(H))` (`mapM`). We prove:

* the book's definition (`IsRCE`) holds for the policy and value of `FirmProblem` whenever `H` is
  a fixed point of `M` with `|H₁| ≤ 1` (`rce_of_fixed`), and conversely the `H` of an RCE with
  that policy is a fixed point of `M` (`rce_fixed_point`);
* `M(H) = H` iff `H₁` solves `dβH₁² − (d(1 + β) + nA₁β)H₁ + d = 0` and `H₀ = (1 − H₁)A₀/A₁`
  (`ree_iff`); among `|H₁| ≤ 1` there is exactly one equilibrium, with `0 < H₁ < 1`
  (`ree_exists_unique`); its steady state is the competitive output `A₀/A₁`, where the price is
  zero (`ree_steady_state`); an RCE exists (`rce_exists`);
* **`M` is not a contraction and iterations diverge** (p. 228): for `β = 1/2`, `d = A₁ = n = 1`,
  `M` swaps `H₁ = 0` and `H₁ = 1`, so iterating `M` from `H₁ = 0` never converges
  (`ree_iteration_diverges`, `ree_not_contraction`), although the equilibrium exists;
* footnote 5: the relaxed map `γM + (1 − γ)I` has the same fixed points as `M` for `γ ≠ 0`
  (`footnote_7_5`).
-/

namespace LS.RecursiveEquilibriumI

open Filter Topology

/-- LS, p. 228: the operator `M`, mapping a perceived law `(H₀, H₁)` to the actual law
`(nκ₀(H), 1 − nκ₂(H))`. -/
noncomputable def mapM (n β d A0 A1 : ℝ) (H : ℝ × ℝ) : ℝ × ℝ :=
  (n * firmK0 β d A0 A1 H.1 H.2, 1 - n * firmK2 β d A1 H.2)

/-- LS, (7.2.10), p. 228: with `n` firms, `Y_t = ny_t` turns the policy into the actual law
`Y_{t+1} = nh(Y_t/n, Y_t) = M(H)₀ + M(H)₁Y_t`. -/
theorem eq_7_2_10 {n : ℝ} (hn : n ≠ 0) (β d A0 A1 H0 H1 Y : ℝ) :
    n * firmH β d A0 A1 H0 H1 (Y / n) Y =
      (mapM n β d A0 A1 (H0, H1)).1 + (mapM n β d A0 A1 (H0, H1)).2 * Y := by
  simp only [firmH, mapM]
  field_simp
  ring

/-- LS, p. 228: a recursive competitive equilibrium of the model with adjustment costs: a value
function `v(y, Y)`, a policy `h(y, Y)` and a law `H(Y)` such that (a) given `H`, `v` satisfies
the Bellman equation (7.2.5) and `h` attains it, and (b) `H(Y) = nh(Y/n, Y)`. -/
def IsRCE (n β d A0 A1 : ℝ) (v h : ℝ → ℝ → ℝ) (H : ℝ → ℝ) : Prop :=
  (∀ y Y, IsGreatest (Set.range fun y' => firmReturn d A0 A1 y Y y' + β * v y' (H Y)) (v y Y) ∧
      v y Y = firmReturn d A0 A1 y Y (h y Y) + β * v (h y Y) (H Y)) ∧
    ∀ Y, H Y = n * h (Y / n) Y

/-- LS, p. 228: a fixed point `H` of `M` with `|H₁| ≤ 1` gives a recursive competitive
equilibrium, with the value and policy of the firm's problem. -/
theorem rce_of_fixed {n β d A0 A1 H0 H1 : ℝ} (hn : n ≠ 0) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hd : 0 < d) (hH : |H1| ≤ 1) (hfix : mapM n β d A0 A1 (H0, H1) = (H0, H1)) :
    IsRCE n β d A0 A1 (firmV β d A0 A1 H0 H1) (firmH β d A0 A1 H0 H1) (lawH H0 H1) := by
  refine ⟨fun y Y => eq_7_2_5 hβ0 hβ1 hd hH y Y, fun Y => ?_⟩
  rw [eq_7_2_10 hn, hfix]
  rfl

/-- LS, p. 228: "the `H` component of a rational expectations equilibrium is a fixed point of
the operator `M`": if `(v, h, H)` is an RCE with the firm's policy `h` and a linear `H`, then
`M(H) = H`. -/
theorem rce_fixed_point {n β d A0 A1 H0 H1 : ℝ} (hn : n ≠ 0) {v : ℝ → ℝ → ℝ}
    (hR : IsRCE n β d A0 A1 v (firmH β d A0 A1 H0 H1) (lawH H0 H1)) :
    mapM n β d A0 A1 (H0, H1) = (H0, H1) := by
  have h0 := hR.2 0
  have h1 := hR.2 1
  rw [eq_7_2_10 hn] at h0 h1
  simp only [lawH, mul_zero, add_zero, mul_one] at h0 h1
  ext
  · exact h0.symm
  · simp only; linarith

/-- The equilibrium quadratic `dβx² − (d(1 + β) + nA₁β)x + d`. -/
def reeQuad (n β d A1 x : ℝ) : ℝ := d * β * x ^ 2 - (d * (1 + β) + n * A1 * β) * x + d

/-- The fixed-point condition on `H₁` is the equilibrium quadratic. -/
theorem ree_H1_iff {n β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) :
    (mapM n β d A0 A1 (H0, H1)).2 = H1 ↔ reeQuad n β d A1 H1 = 0 := by
  have h1 := firm_one_sub_ne hβ0 hβ1 hH
  have key : (mapM n β d A0 A1 (H0, H1)).2 - H1 = reeQuad n β d A1 H1 / (d * (1 - β * H1)) := by
    simp only [mapM, firmK2, reeQuad]
    field_simp
    ring
  rw [← sub_eq_zero, key, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (by positivity)
  · exact Or.inl

/-- LS, p. 228: `M(H) = H` (with `|H₁| ≤ 1`) iff `H₁` solves the equilibrium quadratic and
`H₀ = (1 − H₁)A₀/A₁`. -/
theorem ree_iff {n β d A0 A1 H0 H1 : ℝ} (hn : 0 < n) (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hA1 : 0 < A1) (hH : |H1| ≤ 1) :
    mapM n β d A0 A1 (H0, H1) = (H0, H1) ↔
      reeQuad n β d A1 H1 = 0 ∧ H0 = (1 - H1) * A0 / A1 := by
  have h1 := firm_one_sub_ne hβ0 hβ1 hH
  have h2 : 0 < 1 - β := by linarith
  have hK : 0 < d * (1 - β) * (1 - β * H1) + n * β * A1 := by positivity
  have key : (mapM n β d A0 A1 (H0, H1)).1 - H0 = (n * β * (A0 * (1 - β * H1) - A1 * H0) -
      H0 * (d * (1 - β) * (1 - β * H1))) / (d * (1 - β) * (1 - β * H1)) := by
    simp only [mapM, firmK0]
    field_simp
  have hden : d * (1 - β) * (1 - β * H1) ≠ 0 := by positivity
  rw [Prod.ext_iff, ← ree_H1_iff (A0 := A0) (H0 := H0) hβ0 hβ1 hd hH]
  constructor
  · rintro ⟨e1, e2⟩
    refine ⟨e2, ?_⟩
    have hq := (ree_H1_iff (A0 := A0) (H0 := H0) hβ0 hβ1 hd hH).1 e2
    have hnum : n * β * (A0 * (1 - β * H1) - A1 * H0) -
        H0 * (d * (1 - β) * (1 - β * H1)) = 0 := by
      have := sub_eq_zero.2 e1
      rw [key, div_eq_zero_iff] at this
      exact this.resolve_right hden
    rw [eq_div_iff hA1.ne']
    have e3 : (H0 * A1 - (1 - H1) * A0) * (d * (1 - β) * (1 - β * H1) + n * β * A1) = 0 := by
      simp only [reeQuad] at hq
      linear_combination (-A1) * hnum - A0 * (1 - β) * hq
    rcases mul_eq_zero.1 e3 with h | h
    · linarith
    · linarith
  · rintro ⟨e2, e1⟩
    refine ⟨?_, e2⟩
    have hq := (ree_H1_iff (A0 := A0) (H0 := H0) hβ0 hβ1 hd hH).1 e2
    rw [← sub_eq_zero, key, div_eq_zero_iff]
    left
    rw [e1]
    simp only [reeQuad] at hq
    field_simp
    linear_combination (-(A0 * (1 - β))) * hq

/-- The equilibrium quadratic has at most one root in `[−1, 1]`. -/
theorem ree_quad_unique {n β d A1 x y : ℝ} (hn : 0 ≤ n) (hβ1 : β < 1) (hd : 0 < d)
    (hβ0 : 0 < β) (hA1 : 0 ≤ A1) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (hqx : reeQuad n β d A1 x = 0) (hqy : reeQuad n β d A1 y = 0) : x = y := by
  have e : (x - y) * (d * β * (x + y) - (d * (1 + β) + n * A1 * β)) = 0 := by
    simp only [reeQuad] at hqx hqy
    linear_combination hqx - hqy
  have hneg : d * β * (x + y) - (d * (1 + β) + n * A1 * β) < 0 := by
    have hxy : x + y ≤ 2 := by linarith [hx.2, hy.2]
    have : d * β * (x + y) ≤ d * β * 2 := mul_le_mul_of_nonneg_left hxy (by positivity)
    have : 0 ≤ n * A1 * β := by positivity
    nlinarith
  rcases mul_eq_zero.1 e with h | h
  · linarith
  · linarith

theorem ree_quad_continuous (n β d A1 : ℝ) : Continuous (reeQuad n β d A1) := by
  unfold reeQuad; fun_prop

/-- If the quadratic changes sign on `[a, b] ⊆ [−1, 1]`, from positive to negative, then its
root in `[−1, 1]` lies in `(a, b)`. -/
theorem ree_root_bracket {n β d A1 a b x : ℝ} (hn : 0 ≤ n) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hd : 0 < d) (hA1 : 0 ≤ A1) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hqa : 0 < reeQuad n β d A1 a) (hqb : reeQuad n β d A1 b < 0)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hqx : reeQuad n β d A1 x = 0) : a < x ∧ x < b := by
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' hab (ree_quad_continuous n β d A1).continuousOn
    ⟨hqb, hqa⟩
  have := ree_quad_unique hn hβ1 hd hβ0 hA1 ⟨by linarith [hr.1], by linarith [hr.2]⟩ hx hr0 hqx
  subst this
  exact hr

/-- LS, p. 228: the equilibrium exists and is unique among laws with `|H₁| ≤ 1`, and
`0 < H₁ < 1`. -/
theorem ree_exists_unique {n β d A0 A1 : ℝ} (hn : 0 < n) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hd : 0 < d) (hA1 : 0 < A1) :
    ∃! H : ℝ × ℝ, |H.2| ≤ 1 ∧ mapM n β d A0 A1 H = H ∧ 0 < H.2 ∧ H.2 < 1 := by
  have hq0 : 0 < reeQuad n β d A1 0 := by simp [reeQuad, hd]
  have hq1 : reeQuad n β d A1 1 < 0 := by
    simp only [reeQuad]; nlinarith [mul_pos (mul_pos hn hA1) hβ0]
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' zero_le_one
    (ree_quad_continuous n β d A1).continuousOn ⟨hq1, hq0⟩
  have hrabs : |r| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], hr.2.le⟩
  refine ⟨((1 - r) * A0 / A1, r), ⟨hrabs, (ree_iff hn hβ0 hβ1 hd hA1 hrabs).2 ⟨hr0, rfl⟩,
    hr.1, hr.2⟩, ?_⟩
  rintro ⟨H0, H1⟩ ⟨hH, hfix, -, -⟩
  obtain ⟨hq, e⟩ := (ree_iff hn hβ0 hβ1 hd hA1 hH).1 hfix
  have := ree_quad_unique hn.le hβ1 hd hβ0 hA1.le (abs_le.1 hH) (abs_le.1 hrabs) hq hr0
  subst this
  rw [e]

/-- LS, p. 228: a recursive competitive equilibrium exists. -/
theorem rce_exists {n β d A0 A1 : ℝ} (hn : 0 < n) (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hA1 : 0 < A1) : ∃ v h : ℝ → ℝ → ℝ, ∃ H : ℝ → ℝ, IsRCE n β d A0 A1 v h H := by
  obtain ⟨⟨H0, H1⟩, ⟨hH, hfix, -⟩, -⟩ := ree_exists_unique (A0 := A0) hn hβ0 hβ1 hd hA1
  exact ⟨_, _, _, rce_of_fixed hn.ne' hβ0 hβ1 hd hH hfix⟩

/-- The steady state of the equilibrium law is the competitive output `A₀/A₁`, at which the
price `A₀ − A₁Y` is zero. -/
theorem ree_steady_state {A0 A1 H0 H1 : ℝ} (hA1 : A1 ≠ 0) (e : H0 = (1 - H1) * A0 / A1) :
    lawH H0 H1 (A0 / A1) = A0 / A1 ∧ A0 - A1 * (A0 / A1) = 0 := by
  constructor
  · simp only [lawH, e]; field_simp; ring
  · field_simp; ring

theorem ree_example_M (A0 a : ℝ) :
    (mapM 1 (1 / 2) 1 A0 1 (a, 0)).2 = 1 ∧ (mapM 1 (1 / 2) 1 A0 1 (a, 1)).2 = 0 := by
  constructor <;> norm_num [mapM, firmK2]

/-- The `H₁` component of `M` depends only on `H₁`. -/
theorem mapM_snd (n β d A0 A1 : ℝ) (H : ℝ × ℝ) :
    (mapM n β d A0 A1 H).2 = 1 - n * firmK2 β d A1 H.2 := rfl

theorem ree_example_iterate (A0 H0 : ℝ) (k : ℕ) :
    ((mapM 1 (1 / 2) 1 A0 1)^[k] (H0, 0)).2 = if k % 2 = 0 then 0 else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', mapM_snd, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have : (k + 1) % 2 = 1 := by omega
      simp only [h, this, ↓reduceIte, one_ne_zero]
      norm_num [firmK2]
    · have : (k + 1) % 2 = 0 := by omega
      simp only [h, this, ↓reduceIte, one_ne_zero]
      norm_num [firmK2]

/-- LS, p. 228: **direct iterations on `M` can diverge.** With `β = 1/2`, `d = A₁ = n = 1`,
iterating `M` from any `(H₀, 0)` never converges, although an equilibrium exists. -/
theorem ree_iteration_diverges (A0 H0 : ℝ) :
    (∃ H : ℝ × ℝ, |H.2| ≤ 1 ∧ mapM 1 (1 / 2) 1 A0 1 H = H) ∧
      ¬ ∃ L : ℝ × ℝ, Tendsto (fun k => (mapM 1 (1 / 2) 1 A0 1)^[k] (H0, 0)) atTop (𝓝 L) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨H, ⟨h1, h2, -⟩, -⟩ := ree_exists_unique (A0 := A0) one_pos
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) one_pos one_pos
    exact ⟨H, h1, h2⟩
  · rintro ⟨L, hL⟩
    set s : ℕ → ℝ := fun k => ((mapM 1 (1 / 2) 1 A0 1)^[k] (H0, 0)).2
    have hs : Tendsto s atTop (𝓝 L.2) := (continuous_snd.tendsto L).comp hL
    have hd : Tendsto (fun k => s (k + 1) - s k) atTop (𝓝 0) := by
      simpa using ((tendsto_add_atTop_iff_nat 1).2 hs).sub hs
    have habs : Tendsto (fun k => |s (k + 1) - s k|) atTop (𝓝 0) := by
      simpa using hd.abs
    have hone : (fun k => |s (k + 1) - s k|) = fun _ => (1 : ℝ) := by
      funext k
      simp only [s, ree_example_iterate]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · have : (k + 1) % 2 = 1 := by omega
        simp [h, this]
      · have : (k + 1) % 2 = 0 := by omega
        simp [h, this]
    rw [hone] at habs
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds habs)

/-- LS, p. 228: **`M` is not a contraction**: for `β = 1/2`, `d = A₁ = n = 1` there is no
`q < 1` with `|M(H)₁ − M(H')₁| ≤ q|H₁ − H₁'|` on `|H₁| ≤ 1`. -/
theorem ree_not_contraction (A0 : ℝ) :
    ¬ ∃ q < 1, ∀ H H' : ℝ × ℝ, |H.2| ≤ 1 → |H'.2| ≤ 1 →
      |(mapM 1 (1 / 2) 1 A0 1 H).2 - (mapM 1 (1 / 2) 1 A0 1 H').2| ≤ q * |H.2 - H'.2| := by
  rintro ⟨q, hq, h⟩
  have := h (0, 0) (0, 1) (by simp) (by simp)
  rw [(ree_example_M A0 0).1, (ree_example_M A0 0).2] at this
  norm_num at this
  linarith

/-- LS, p. 228, footnote 5: the relaxed operator `γM + (1 − γ)I` (`γ ≠ 0`) has the same fixed
points as `M`. -/
theorem footnote_7_5 {γ : ℝ} (hγ : γ ≠ 0) (M : ℝ × ℝ → ℝ × ℝ) (H : ℝ × ℝ) :
    γ • M H + (1 - γ) • H = H ↔ M H = H := by
  constructor
  · intro h
    have : γ • (M H - H) = 0 := by
      rw [smul_sub]
      calc γ • M H - γ • H = γ • M H + (1 - γ) • H - H := by rw [sub_smul, one_smul]; abel
        _ = 0 := by rw [h, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hγ)
  · intro h
    rw [h, ← add_smul]
    simp

end LS.RecursiveEquilibriumI
