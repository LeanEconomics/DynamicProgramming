/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.IntermediateValue
import EulerTransversality

/-!
# Preferences, endowments and the turnpike root

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §28.2, pp. 1171-1172.

The period utility `u` of §28.2 is increasing, strictly concave, differentiable with a continuous
derivative, and satisfies the Inada condition `u'(c) → +∞` as `c ↓ 0` (28.2.1). We record it as
a `Utility` with the derivative `du` given explicitly, and prove that log utility and power
utility `c^(1-δ)/(1-δ)` are instances. Strict concavity follows from the strictly decreasing
derivative; the tangent inequality is taken from `Extensions/EulerTransversality`.

* `Utility.exists_root`, `Utility.root_unique`: for `κ > 0` and `w > 0` the equation
  `u'(c) = κ u'(w - c)` has exactly one root in `(0, w)`; it lies above `w/2` iff `κ < 1`
  (`Utility.root_gt_half`, `Utility.root_eq_half`, `Utility.root_lt_half`) and it falls as `κ`
  rises (`Utility.root_anti`). With `κ = β`, `w = 1` this is the turnpike root of (28.4.4).
* `per2 A B` is the period-two sequence `A, B, A, B, ...` (the endowments and the periodic
  allocations of the chapter); `hasSum_per2` sums `∑ β^t per2 A B t = (A + βB)/(1 - β²)`.
* `Utility.jensen_two`: averaging a two-point consumption profile with weights
  `1/(1+β), β/(1+β)` strictly raises `u(x) + βu(z)`; this is the source of every Pareto
  improvement over a periodic allocation in the chapter.

Departure: the book allows zero consumption; competitors here have strictly positive
consumption (with the Inada condition and `u(0) = -∞` for log utility this is no loss).
-/

open Filter Topology

namespace LS.CreditCurrency

/-- LS, §28.2, p. 1172: a period utility `u`, increasing, strictly concave, with continuous
derivative `du` on `(0, ∞)` and the Inada condition (28.2.1). -/
structure Utility where
  /-- the period utility -/
  u : ℝ → ℝ
  /-- its derivative -/
  du : ℝ → ℝ
  hasDeriv : ∀ c, 0 < c → HasDerivAt u (du c) c
  du_pos : ∀ c, 0 < c → 0 < du c
  du_anti : StrictAntiOn du (Set.Ioi 0)
  du_cont : ContinuousOn du (Set.Ioi 0)
  inada : Tendsto du (𝓝[>] 0) atTop

namespace Utility

variable (U : Utility)

/-- LS, §28.2, p. 1172: `u` is strictly concave on `(0, ∞)`. -/
theorem strictConcave : StrictConcaveOn ℝ (Set.Ioi 0) U.u := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0) ?_ ?_
  · exact fun x hx => (U.hasDeriv x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(U.hasDeriv x hx).deriv, (U.hasDeriv y hy).deriv]
    exact U.du_anti hx hy hxy

/-- The tangent inequality `u(y) ≤ u(x) + u'(x)(y - x)`. -/
theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : U.u y ≤ U.u x + U.du x * (y - x) :=
  DPExtensions.EulerTransversality.concave_tangent U.strictConcave.concaveOn hx hy
    (U.hasDeriv x hx)

/-- The strict tangent inequality for `y ≠ x`. -/
theorem tangent_strict {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    U.u y < U.u x + U.du x * (y - x) := by
  have hm : (0 : ℝ) < (x + y) / 2 := by linarith
  have h1 := U.tangent hx hm
  have h2 := U.strictConcave.2 (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy) hxy
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h2
  have he : 1 / 2 * x + 1 / 2 * y = (x + y) / 2 := by ring
  rw [he] at h2
  nlinarith

/-- `u` is strictly increasing on `(0, ∞)`. -/
theorem u_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : U.u x < U.u y := by
  have h := U.tangent_strict (by linarith : 0 < y) hx (ne_of_gt hxy)
  have := U.du_pos y (by linarith)
  nlinarith

/-- `u'` reverses strict order on `(0, ∞)`. -/
theorem du_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : U.du y < U.du x :=
  U.du_anti (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 (by linarith)) hxy

/-- `u'` reverses order on `(0, ∞)`. -/
theorem du_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : U.du y ≤ U.du x := by
  rcases hxy.lt_or_eq with h | h
  · exact (U.du_lt hx h).le
  · rw [h]

/-- `u'(x) < u'(y)` iff `y < x`. -/
theorem du_lt_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : U.du x < U.du y ↔ y < x := by
  constructor
  · intro h
    by_contra h'
    exact absurd (U.du_le hx (not_lt.1 h')) (not_le.2 h)
  · exact fun h => U.du_lt hy h

/-- `u'` is injective on `(0, ∞)`. -/
theorem du_inj {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : U.du x = U.du y) : x = y := by
  rcases lt_trichotomy x y with h' | h' | h'
  · exact absurd h (ne_of_gt (U.du_lt hx h'))
  · exact h'
  · exact absurd h (ne_of_lt (U.du_lt hy h'))

/-- The Inada condition (28.2.1) in usable form: below any `b > 0` there are points where `u'`
exceeds any bound. -/
theorem exists_du_gt {b : ℝ} (hb : 0 < b) (K : ℝ) : ∃ x, 0 < x ∧ x ≤ b ∧ K < U.du x := by
  have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), K < U.du x := U.inada.eventually_gt_atTop K
  have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo 0 b := Ioo_mem_nhdsGT hb
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
  exact ⟨x, hx2.1, hx2.2.le, hx1⟩

/-- LS, (28.4.4), p. 1178 (existence): for `κ > 0` and `w > 0` the equation
`u'(c) = κ u'(w - c)` has a root `c ∈ (0, w)`. -/
theorem exists_root {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) :
    ∃ c, 0 < c ∧ c < w ∧ U.du c = κ * U.du (w - c) := by
  have hw2 : (0 : ℝ) < w / 2 := by linarith
  obtain ⟨a, ha0, haw, ha⟩ := U.exists_du_gt hw2 (κ * U.du (w / 2))
  obtain ⟨x, hx0, hxw, hx⟩ := U.exists_du_gt hw2 (U.du (w / 2) / κ)
  set h : ℝ → ℝ := fun c => U.du c - κ * U.du (w - c) with hh
  have hab : a ≤ w - x := by linarith
  have hcont : ContinuousOn h (Set.Icc a (w - x)) := by
    have hm : Set.MapsTo (fun c : ℝ => w - c) (Set.Icc a (w - x)) (Set.Ioi 0) := by
      intro c hc
      simp only [Set.mem_Ioi]
      linarith [hc.2]
    have hc2 : ContinuousOn (fun c => U.du (w - c)) (Set.Icc a (w - x)) :=
      U.du_cont.comp (continuousOn_const.sub continuousOn_id) hm
    refine ContinuousOn.sub (U.du_cont.mono fun c hc => ?_) (continuousOn_const.mul hc2)
    exact Set.mem_Ioi.2 (lt_of_lt_of_le ha0 hc.1)
  have hha : 0 ≤ h a := by
    have : U.du (w - a) ≤ U.du (w / 2) := U.du_le hw2 (by linarith)
    simp only [hh]
    nlinarith
  have hhb : h (w - x) ≤ 0 := by
    have e : w - (w - x) = x := by ring
    have : U.du (w - x) ≤ U.du (w / 2) := U.du_le hw2 (by linarith)
    have h3 : U.du (w / 2) < κ * U.du x := by rwa [div_lt_iff₀' hκ] at hx
    simp only [hh, e]
    linarith
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hab hcont ⟨hhb, hha⟩
  refine ⟨c, lt_of_lt_of_le ha0 hc.1, by linarith [hc.2], ?_⟩
  simp only [hh] at hc0
  linarith

/-- LS, (28.4.4), p. 1178 (uniqueness): the root of `u'(c) = κ u'(w - c)` in `(0, w)` is
unique. -/
theorem root_unique {κ w c₁ c₂ : ℝ} (hκ : 0 < κ) (h1 : 0 < c₁) (h1w : c₁ < w) (h2 : 0 < c₂)
    (h2w : c₂ < w) (e1 : U.du c₁ = κ * U.du (w - c₁)) (e2 : U.du c₂ = κ * U.du (w - c₂)) :
    c₁ = c₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have a1 := U.du_lt h1 h
    have a2 := U.du_lt (by linarith : 0 < w - c₂) (by linarith : w - c₂ < w - c₁)
    nlinarith
  · have a1 := U.du_lt h2 h
    have a2 := U.du_lt (by linarith : 0 < w - c₁) (by linarith : w - c₁ < w - c₂)
    nlinarith

/-- LS, p. 1178: "Because `β < 1`, it follows that `c₀ ∈ (.5, 1)`": for `κ < 1` the root
exceeds `w/2`. -/
theorem root_gt_half {κ w c : ℝ} (hκ1 : κ < 1) (hc : 0 < c) (hcw : c < w)
    (e : U.du c = κ * U.du (w - c)) : w / 2 < c := by
  by_contra h
  have h1 : U.du (w - c) ≤ U.du c := U.du_le hc (by linarith)
  have h2 := U.du_pos (w - c) (by linarith)
  nlinarith

/-- For `κ = 1` the root is `w/2`. -/
theorem root_eq_half {w c : ℝ} (hc : 0 < c) (hcw : c < w) (e : U.du c = 1 * U.du (w - c)) :
    c = w / 2 :=
  U.root_unique one_pos hc hcw (by linarith) (by linarith) e (by ring_nf)

/-- For `κ > 1` the root is below `w/2`. -/
theorem root_lt_half {κ w c : ℝ} (hκ1 : 1 < κ) (hcw : c < w)
    (e : U.du c = κ * U.du (w - c)) : c < w / 2 := by
  by_contra h
  have h1 : U.du c ≤ U.du (w - c) := U.du_le (by linarith) (by linarith)
  have h2 := U.du_pos (w - c) (by linarith)
  nlinarith

/-- The root falls as `κ` rises. -/
theorem root_anti {κ₁ κ₂ w c₁ c₂ : ℝ} (hκ1 : 0 < κ₁) (hκ : κ₁ < κ₂) (h1 : 0 < c₁)
    (h1w : c₁ < w) (h2w : c₂ < w) (e1 : U.du c₁ = κ₁ * U.du (w - c₁))
    (e2 : U.du c₂ = κ₂ * U.du (w - c₂)) : c₂ < c₁ := by
  by_contra h
  have a1 : U.du c₂ ≤ U.du c₁ := U.du_le h1 (not_lt.1 h)
  have a2 : U.du (w - c₁) ≤ U.du (w - c₂) := U.du_le (by linarith) (by linarith)
  have a3 := U.du_pos (w - c₂) (by linarith)
  have a4 := U.du_pos (w - c₁) (by linarith)
  nlinarith

/-- Jensen's inequality for the two-period profile `(x, z)` with weights `1/(1+β)`,
`β/(1+β)`: `u(x) + βu(z) < (1+β) u((x + βz)/(1+β))` when `x ≠ z`. -/
theorem jensen_two {β x z : ℝ} (hβ : 0 < β) (hx : 0 < x) (hz : 0 < z) (hxz : x ≠ z) :
    U.u x + β * U.u z < (1 + β) * U.u ((x + β * z) / (1 + β)) := by
  have hb : (0 : ℝ) < 1 + β := by linarith
  have h := U.strictConcave.2 (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hz) hxz
    (by positivity : (0 : ℝ) < 1 / (1 + β)) (by positivity : (0 : ℝ) < β / (1 + β))
    (by field_simp)
  simp only [smul_eq_mul] at h
  have he : 1 / (1 + β) * x + β / (1 + β) * z = (x + β * z) / (1 + β) := by
    field_simp
  rw [he] at h
  have h2 : 1 / (1 + β) * U.u x + β / (1 + β) * U.u z = (U.u x + β * U.u z) / (1 + β) := by
    field_simp
  rw [h2, div_lt_iff₀ hb] at h
  linarith

end Utility

/-- LS, §28.7, p. 1187: log utility `u(c) = log c` is a `Utility`. -/
noncomputable def logUtility : Utility where
  u := Real.log
  du := fun c => c⁻¹
  hasDeriv := fun _ hc => Real.hasDerivAt_log hc.ne'
  du_pos := fun _ hc => inv_pos.2 hc
  du_anti := fun _ hx _ _ hxy => inv_strictAnti₀ (Set.mem_Ioi.1 hx) hxy
  du_cont := continuousOn_inv₀.mono fun _ hx => ne_of_gt (Set.mem_Ioi.1 hx)
  inada := tendsto_inv_nhdsGT_zero

/-- LS, §28.7, p. 1187: power utility `u(c) = c^(1-δ)/(1-δ)`, `δ > 0`, `δ ≠ 1`, with
`u'(c) = c^(-δ)`, is a `Utility`. -/
noncomputable def powerUtility (δ : ℝ) (hδ : 0 < δ) (h1 : δ ≠ 1) : Utility where
  u := fun c => c ^ (1 - δ) / (1 - δ)
  du := fun c => c ^ (-δ)
  hasDeriv := fun c hc => by
    have h := (Real.hasDerivAt_rpow_const (p := 1 - δ) (Or.inl hc.ne')).div_const (1 - δ)
    have hne : (1 : ℝ) - δ ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    have he : (1 - δ) * c ^ (1 - δ - 1) / (1 - δ) = c ^ (-δ) := by
      rw [mul_div_cancel_left₀ _ hne]
      ring_nf
    rwa [he] at h
  du_pos := fun _ hc => Real.rpow_pos_of_pos hc _
  du_anti := fun x hx _ _ hxy => Real.rpow_lt_rpow_of_neg (Set.mem_Ioi.1 hx) hxy (by linarith)
  du_cont := fun x hx =>
    (Real.continuousAt_rpow_const x (-δ) (Or.inl (ne_of_gt (Set.mem_Ioi.1 hx)))).continuousWithinAt
  inada := tendsto_rpow_neg_nhdsGT_zero (by linarith)

/-- The period-two sequence `A, B, A, B, ...`. -/
noncomputable def per2 (A B : ℝ) (t : ℕ) : ℝ := if Even t then A else B

@[simp] theorem per2_zero (A B : ℝ) : per2 A B 0 = A := by simp [per2]

theorem per2_succ (A B : ℝ) (t : ℕ) : per2 A B (t + 1) = per2 B A t := by
  unfold per2
  rcases Nat.even_or_odd t with h | h
  · have : ¬ Even (t + 1) := Nat.not_even_iff_odd.2 h.add_one
    simp [h, this]
  · have : Even (t + 1) := h.add_one
    simp [Nat.not_even_iff_odd.2 h, this]

theorem per2_two_mul (A B : ℝ) (k : ℕ) : per2 A B (2 * k) = A := by
  simp [per2]

theorem per2_two_mul_add_one (A B : ℝ) (k : ℕ) : per2 A B (2 * k + 1) = B := by
  rw [per2_succ, per2_two_mul]

/-- The odd agent's endowment `1, 0, 1, 0, ...` (LS, §28.2, p. 1172). -/
noncomputable def yo : ℕ → ℝ := per2 1 0

/-- The even agent's endowment `0, 1, 0, 1, ...` (LS, §28.2, p. 1172). -/
noncomputable def ye : ℕ → ℝ := per2 0 1

/-- The endowments add to one every period (LS, §28.2, p. 1172). -/
theorem yo_add_ye (t : ℕ) : yo t + ye t = 1 := by
  unfold yo ye per2
  split_ifs <;> norm_num

/-- A period-two discounted sum: `∑ β^t per2 A B t = (A + βB)/(1 - β²)`. -/
theorem hasSum_per2 {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (A B : ℝ) :
    HasSum (fun t => β ^ t * per2 A B t) ((A + β * B) / (1 - β ^ 2)) := by
  have hb2 : β ^ 2 < 1 := by nlinarith
  have hg := hasSum_geometric_of_lt_one (sq_nonneg β) hb2
  have he : HasSum (fun k => β ^ (2 * k) * per2 A B (2 * k)) (A / (1 - β ^ 2)) := by
    have h3 : (fun k : ℕ => β ^ (2 * k) * per2 A B (2 * k)) = fun k => (β ^ 2) ^ k * A := by
      funext k
      rw [per2_two_mul, pow_mul]
    rw [h3, div_eq_mul_inv, mul_comm A]
    exact hg.mul_right A
  have ho : HasSum (fun k => β ^ (2 * k + 1) * per2 A B (2 * k + 1))
      (β * B / (1 - β ^ 2)) := by
    have h3 : (fun k : ℕ => β ^ (2 * k + 1) * per2 A B (2 * k + 1)) =
        fun k => (β ^ 2) ^ k * (β * B) := by
      funext k
      rw [per2_two_mul_add_one, pow_succ, pow_mul]
      ring
    rw [h3, div_eq_mul_inv, mul_comm (β * B)]
    exact hg.mul_right (β * B)
  have h4 : HasSum (fun t => β ^ t * per2 A B t) (A / (1 - β ^ 2) + β * B / (1 - β ^ 2)) :=
    HasSum.even_add_odd he ho
  rwa [← add_div] at h4

/-- A constant discounted sum: `∑ β^t c = c/(1 - β)`. -/
theorem hasSum_const {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (c : ℝ) :
    HasSum (fun t => β ^ t * c) (c / (1 - β)) := by
  have := (hasSum_geometric_of_lt_one h0 h1).mul_right c
  convert this using 1
  field_simp

end LS.CreditCurrency
