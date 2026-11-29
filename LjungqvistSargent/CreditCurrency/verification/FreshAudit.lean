import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.IntermediateValue
import EulerTransversality
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The household's saving problem: sufficiency and necessity of the first-order conditions

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §28.4, pp. 1177-1178,
and §§28.6-28.10.

Every household problem of the chapter (fiat money, money with transfers, storage, silver,
inside money) is, in real terms, the problem of choosing `c_t > 0` and asset holdings `a_t`
with a lower bound `a_t ≥ L_t` to maximise `∑ β^t u(c_t)` subject to

`c_0 + a_0 ≤ y_0 + w`,  `c_{t+1} + a_{t+1} ≤ y_{t+1} + R_t a_t`,

where `w` is initial real wealth and `R_t` the gross real return from `t` to `t+1`. For fiat
money with prices `p_t`, `a_t = m_t/p_t` and `R_t = p_t/p_{t+1}` (`nominal_iff_real`).

* `hh_partial_bound`, `hh_optimal_of_euler`: the Lagrangian first-order conditions of §28.4,
  in the form (28.4.2) — `βR_t u'(c_{t+1}) ≤ u'(c_t)`, with equality when `a_t > L_t` — and the
  transversality condition `β^t u'(c_t)(a_t - L_t) → 0` are sufficient for optimality. The proof
  is a telescoping supergradient argument (Ekeland-Scheinkman), using the tangent inequality of
  `Extensions/EulerTransversality`; the reduced-form theorem there does not apply directly
  because the endowment varies with time.
* `hh_perturb`, `hh_euler_le_of_optimal`, `hh_euler_eq_of_optimal`: conversely, an optimal plan
  satisfies (28.4.2), with equality when the asset constraint is slack (one-sided and two-sided
  perturbations of saving between `t` and `t+1`).
* `optimal2_of_optimal`, `optimal_of_optimal2`, `optimal2_of_optimal_le`: two assets with equal
  returns aggregate into one (the two-money model, inside money, fiat money with silver); a
  dominated nonnegative asset (storage at `δ ≤ R`) can be dropped.
-/

open Filter Topology

namespace LS.CreditCurrency

/-- The discounted utility sequence `t ↦ β^t u(c_t)`. -/
noncomputable def disc (U : Utility) (β : ℝ) (c : ℕ → ℝ) (t : ℕ) : ℝ := β ^ t * U.u (c t)

/-- A plan `(c, a)` is feasible for income `y`, returns `R`, lower bounds `L` and initial
wealth `w` (LS, (28.4.1), p. 1177, in real terms). -/
def Feasible (y R L : ℕ → ℝ) (w : ℝ) (c a : ℕ → ℝ) : Prop :=
  (∀ t, 0 < c t) ∧ (∀ t, L t ≤ a t) ∧ c 0 + a 0 ≤ y 0 + w ∧
    ∀ t, c (t + 1) + a (t + 1) ≤ y (t + 1) + R t * a t

/-- A feasible plan with summable utility is optimal if no feasible plan with summable utility
gives a higher discounted sum (LS, §28.4, p. 1177). -/
def Optimal (U : Utility) (β : ℝ) (y R L : ℕ → ℝ) (w : ℝ) (c a : ℕ → ℝ) : Prop :=
  Feasible y R L w c a ∧ Summable (disc U β c) ∧
    ∀ c' a', Feasible y R L w c' a' → Summable (disc U β c') →
      ∑' t, disc U β c' t ≤ ∑' t, disc U β c t

/-- The discounted utility of a period-two allocation. -/
theorem disc_per2 (U : Utility) (β A B : ℝ) :
    disc U β (per2 A B) = fun t => β ^ t * per2 (U.u A) (U.u B) t := by
  funext t
  simp only [disc, per2]
  split_ifs <;> rfl

/-- The value of a period-two allocation: `(u(A) + βu(B))/(1 - β²)`. -/
theorem hasSum_disc_per2 (U : Utility) {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (A B : ℝ) :
    HasSum (disc U β (per2 A B)) ((U.u A + β * U.u B) / (1 - β ^ 2)) := by
  rw [disc_per2]
  exact hasSum_per2 h0 h1 _ _

/-- A transversality condition holds along bounded sequences when `0 ≤ β < 1`. -/
theorem tvc_of_bounded {β K : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) {f : ℕ → ℝ}
    (hf : ∀ t, |f t| ≤ K) : Tendsto (fun t => β ^ t * f t) atTop (𝓝 0) := by
  have hg : Tendsto (fun t : ℕ => β ^ t * K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const K
  refine squeeze_zero_norm (fun t => ?_) hg
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 t)]
  exact mul_le_mul_of_nonneg_left (hf t) (pow_nonneg h0 t)

variable (U : Utility) {β : ℝ} {y R L : ℕ → ℝ} {w : ℝ}

/-- LS, (28.4.2), p. 1177 (sufficiency, finite horizon): if the plan `(c, a)` meets its
budgets with equality and satisfies (28.4.2) with complementary slackness, every feasible plan
`(c', a')` satisfies `∑_{t ≤ T} β^t (u(c'_t) - u(c_t)) ≤ β^T u'(c_T)(a_T - a'_T)`. -/
theorem hh_partial_bound (hβ : 0 ≤ β) {c a : ℕ → ℝ} (hf : Feasible y R L w c a)
    (heq0 : c 0 + a 0 = y 0 + w) (heq : ∀ t, c (t + 1) + a (t + 1) = y (t + 1) + R t * a t)
    (heu : ∀ t, β * R t * U.du (c (t + 1)) ≤ U.du (c t))
    (hcs : ∀ t, L t < a t → β * R t * U.du (c (t + 1)) = U.du (c t))
    {c' a' : ℕ → ℝ} (hf' : Feasible y R L w c' a') (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), (disc U β c' t - disc U β c t) ≤
      β ^ T * U.du (c T) * (a T - a' T) := by
  induction T with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, disc, pow_zero, one_mul]
    have h1 := U.tangent (hf.1 0) (hf'.1 0)
    have h2 := U.du_pos (c 0) (hf.1 0)
    have h3 := hf'.2.2.1
    nlinarith
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hcT := hf.1 (T + 1)
    have h1 := U.tangent hcT (hf'.1 (T + 1))
    have h2 := U.du_pos (c (T + 1)) hcT
    have h3 := hf'.2.2.2 T
    have h4 := heq T
    have hb : 0 ≤ β ^ T := pow_nonneg hβ T
    have key : (a T - a' T) * (U.du (c T) - β * R T * U.du (c (T + 1))) ≤ 0 := by
      rcases (hf.2.1 T).lt_or_eq with h | h
      · rw [hcs T h]
        simp
      · have : a T - a' T ≤ 0 := by linarith [hf'.2.1 T]
        exact mul_nonpos_of_nonpos_of_nonneg this (by linarith [heu T])
    have hdiff : c' (T + 1) - c (T + 1) ≤ R T * (a' T - a T) - (a' (T + 1) - a (T + 1)) := by
      linarith
    have h5 : U.u (c' (T + 1)) - U.u (c (T + 1)) ≤
        U.du (c (T + 1)) * (R T * (a' T - a T) - (a' (T + 1) - a (T + 1))) := by
      have := mul_le_mul_of_nonneg_left hdiff h2.le
      linarith
    have h6 : disc U β c' (T + 1) - disc U β c (T + 1) ≤
        β ^ (T + 1) * (U.du (c (T + 1)) * (R T * (a' T - a T) - (a' (T + 1) - a (T + 1)))) := by
      simp only [disc]
      have := mul_le_mul_of_nonneg_left h5 (pow_nonneg hβ (T + 1))
      linarith
    have h7 := mul_le_mul_of_nonneg_left key hb
    rw [pow_succ] at h6 ⊢
    nlinarith

/-- LS, (28.4.2), p. 1177 (sufficiency): budgets met with equality, the first-order condition
(28.4.2) with complementary slackness, and the transversality condition
`β^t u'(c_t)(a_t - L_t) → 0` imply that the plan is optimal. -/
theorem hh_optimal_of_euler (hβ : 0 ≤ β) {c a : ℕ → ℝ} (hf : Feasible y R L w c a)
    (heq0 : c 0 + a 0 = y 0 + w) (heq : ∀ t, c (t + 1) + a (t + 1) = y (t + 1) + R t * a t)
    (heu : ∀ t, β * R t * U.du (c (t + 1)) ≤ U.du (c t))
    (hcs : ∀ t, L t < a t → β * R t * U.du (c (t + 1)) = U.du (c t))
    (htvc : Tendsto (fun t => β ^ t * (U.du (c t) * (a t - L t))) atTop (𝓝 0))
    (hs : Summable (disc U β c)) : Optimal U β y R L w c a := by
  refine ⟨hf, hs, fun c' a' hf' hs' => ?_⟩
  have hsum := (hs'.sub hs).hasSum
  have hlim : Tendsto (fun T => ∑ t ∈ Finset.range (T + 1), (disc U β c' t - disc U β c t))
      atTop (𝓝 (∑' t, (disc U β c' t - disc U β c t))) :=
    hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hle : ∀ T, ∑ t ∈ Finset.range (T + 1), (disc U β c' t - disc U β c t) ≤
      β ^ T * (U.du (c T) * (a T - L T)) := by
    intro T
    have h1 := hh_partial_bound U hβ hf heq0 heq heu hcs hf' T
    have h2 : U.du (c T) * (a T - a' T) ≤ U.du (c T) * (a T - L T) :=
      mul_le_mul_of_nonneg_left (by linarith [hf'.2.1 T]) (U.du_pos _ (hf.1 T)).le
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hβ T)
    linarith
  have := le_of_tendsto_of_tendsto' hlim htvc hle
  rw [hs'.tsum_sub hs] at this
  linarith

/-- The perturbed plan that saves `ε` more at date `t`. -/
noncomputable def pertC (R : ℕ → ℝ) (c : ℕ → ℝ) (t : ℕ) (ε : ℝ) (s : ℕ) : ℝ :=
  if s = t then c t - ε else if s = t + 1 then c (t + 1) + R t * ε else c s

/-- The asset holdings of the perturbed plan. -/
noncomputable def pertA (a : ℕ → ℝ) (t : ℕ) (ε : ℝ) (s : ℕ) : ℝ :=
  if s = t then a t + ε else a s

omit U in
/-- Saving `ε` more at `t` and consuming the proceeds at `t + 1` keeps the plan feasible
whenever consumption stays positive and the asset bound holds. -/
theorem feasible_pert {c a : ℕ → ℝ} (hf : Feasible y R L w c a) (t : ℕ) {ε : ℝ}
    (h1 : 0 < c t - ε) (h2 : 0 < c (t + 1) + R t * ε) (h3 : L t ≤ a t + ε) :
    Feasible y R L w (pertC R c t ε) (pertA a t ε) := by
  obtain ⟨hc, ha, h0, hs⟩ := hf
  refine ⟨fun s => ?_, fun s => ?_, ?_, fun s => ?_⟩
  · unfold pertC
    split_ifs with e1 e2
    · exact h1
    · exact h2
    · exact hc s
  · unfold pertA
    split_ifs with e1
    · rw [e1]; exact h3
    · exact ha s
  · unfold pertC pertA
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      simp only [ite_true]
      linarith
    · have e1 : (0 : ℕ) ≠ t := by omega
      have e2 : (0 : ℕ) ≠ t + 1 := by omega
      simp only [e1, e2, ite_false]
      exact h0
  · unfold pertC pertA
    by_cases e1 : s + 1 = t
    · have e2 : s ≠ t := by omega
      simp only [e1, e2, ite_true, ite_false]
      have := hs s
      rw [e1] at this
      linarith
    · by_cases e3 : s = t
      · subst e3
        have e4 : s + 1 ≠ s := by omega
        simp only [e4, ite_true, ite_false]
        have := hs s
        linarith
      · have e4 : s + 1 ≠ t + 1 := by omega
        simp only [e1, e3, e4, ite_false]
        exact hs s

/-- The utility gain of the perturbation, concentrated on dates `t` and `t + 1`. -/
theorem hasSum_disc_pert {c : ℕ → ℝ} (hs : Summable (disc U β c)) (t : ℕ)
    (ε : ℝ) : HasSum (disc U β (pertC R c t ε))
      (∑' s, disc U β c s + β ^ t * ((U.u (c t - ε) - U.u (c t)) +
        β * (U.u (c (t + 1) + R t * ε) - U.u (c (t + 1))))) := by
  set d : ℕ → ℝ := fun s => disc U β (pertC R c t ε) s - disc U β c s with hd
  have hd0 : ∀ s ∉ ({t, t + 1} : Finset ℕ), d s = 0 := by
    intro s hs'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs'
    simp only [hd, disc, pertC, hs'.1, hs'.2, ite_false, sub_self]
  have hdsum : HasSum d _ := hasSum_sum_of_ne_finset_zero hd0
  have htt : t ≠ t + 1 := by omega
  have hval : ∑ s ∈ ({t, t + 1} : Finset ℕ), d s = β ^ t * ((U.u (c t - ε) - U.u (c t)) +
      β * (U.u (c (t + 1) + R t * ε) - U.u (c (t + 1)))) := by
    rw [Finset.sum_pair htt]
    simp only [hd, disc, pertC, ite_true, htt.symm, ite_false, pow_succ]
    ring
  rw [hval] at hdsum
  have := hs.hasSum.add hdsum
  convert this using 1
  funext s
  simp only [hd]
  ring

/-- Optimality rules out every feasible perturbation of saving between `t` and `t + 1`. -/
theorem hh_perturb (hβ : 0 < β) {c a : ℕ → ℝ} (ho : Optimal U β y R L w c a) (t : ℕ) {ε : ℝ}
    (h1 : 0 < c t - ε) (h2 : 0 < c (t + 1) + R t * ε) (h3 : L t ≤ a t + ε) :
    U.u (c t - ε) + β * U.u (c (t + 1) + R t * ε) ≤ U.u (c t) + β * U.u (c (t + 1)) := by
  have hp := hasSum_disc_pert U ho.2.1 t ε (R := R)
  have hle := ho.2.2 _ _ (feasible_pert ho.1 t h1 h2 h3) hp.summable
  rw [hp.tsum_eq] at hle
  have hbt : 0 < β ^ t := pow_pos hβ t
  have : β ^ t * ((U.u (c t - ε) - U.u (c t)) +
      β * (U.u (c (t + 1) + R t * ε) - U.u (c (t + 1)))) ≤ 0 := by linarith
  have h4 := (mul_nonpos_iff_pos_imp_nonpos.1 this).1 hbt
  linarith

/-- The derivative of the perturbation at `ε = 0`. -/
theorem hasDerivAt_pert {c : ℕ → ℝ} (hc : ∀ s, 0 < c s) (t : ℕ) :
    HasDerivAt (fun ε => U.u (c t - ε) + β * U.u (c (t + 1) + R t * ε))
      (-U.du (c t) + β * (U.du (c (t + 1)) * R t)) 0 := by
  have hd1 : HasDerivAt U.u (U.du (c t)) (c t - 0) := by
    rw [sub_zero]; exact U.hasDeriv _ (hc t)
  have hd2 : HasDerivAt U.u (U.du (c (t + 1))) (c (t + 1) + R t * 0) := by
    rw [mul_zero, add_zero]; exact U.hasDeriv _ (hc (t + 1))
  have e1 := hd1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub (c t))
  have e2 := hd2.comp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).const_mul (R t)).const_add (c (t + 1)))
  have := e1.add (e2.const_mul β)
  convert this using 1
  · funext ε
    simp [Function.comp_def]
  · simp

/-- LS, (28.4.2), p. 1177 (necessity): an optimal plan satisfies
`βR_t u'(c_{t+1}) ≤ u'(c_t)`. -/
theorem hh_euler_le_of_optimal (hβ : 0 < β) {c a : ℕ → ℝ} (ho : Optimal U β y R L w c a)
    (t : ℕ) : β * R t * U.du (c (t + 1)) ≤ U.du (c t) := by
  have hc := ho.1.1
  set g : ℝ → ℝ := fun ε => U.u (c t - ε) + β * U.u (c (t + 1) + R t * ε) with hg
  have hd := (hasDerivAt_pert U (β := β) (R := R) hc t).tendsto_slope_zero_right
  have hK : (0 : ℝ) < c (t + 1) / (|R t| + 1) := div_pos (hc _) (by positivity)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (min (c t) (c (t + 1) / (|R t| + 1))) :=
    Ioo_mem_nhdsGT (lt_min (hc t) hK)
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε⁻¹ • (g (0 + ε) - g 0) ≤ 0 := by
    filter_upwards [hev] with ε hε
    have hε1 : ε < c t := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε2 : ε < c (t + 1) / (|R t| + 1) := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have h2 : 0 < c (t + 1) + R t * ε := by
      rw [lt_div_iff₀ (by positivity)] at hε2
      have := neg_abs_le (R t)
      nlinarith [hε.1, abs_nonneg (R t)]
    have hp := hh_perturb U hβ ho t (by linarith) h2 (by linarith [ho.1.2.1 t, hε.1])
    simp only [hg, zero_add, sub_zero, mul_zero, add_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hε.1.le) (by linarith)
  have := le_of_tendsto hd hev2
  linarith

/-- LS, (28.4.2), p. 1177 (necessity, slack constraint): if `a_t > L_t`, an optimal plan
satisfies `βR_t u'(c_{t+1}) = u'(c_t)`. -/
theorem hh_euler_eq_of_optimal (hβ : 0 < β) {c a : ℕ → ℝ} (ho : Optimal U β y R L w c a)
    (t : ℕ) (ha : L t < a t) : β * R t * U.du (c (t + 1)) = U.du (c t) := by
  refine le_antisymm (hh_euler_le_of_optimal U hβ ho t) ?_
  have hc := ho.1.1
  set g : ℝ → ℝ := fun ε => U.u (c t - ε) + β * U.u (c (t + 1) + R t * ε) with hg
  have hd := (hasDerivAt_pert U (β := β) (R := R) hc t).tendsto_slope_zero_left
  have hK : (0 : ℝ) < c (t + 1) / (|R t| + 1) := div_pos (hc _) (by positivity)
  have hm : (0 : ℝ) < min (a t - L t) (c (t + 1) / (|R t| + 1)) := lt_min (by linarith) hK
  have hev : ∀ᶠ ε in 𝓝[<] (0 : ℝ),
      ε ∈ Set.Ioo (-min (a t - L t) (c (t + 1) / (|R t| + 1))) 0 :=
    Ioo_mem_nhdsLT (by linarith)
  have hev2 : ∀ᶠ ε in 𝓝[<] (0 : ℝ), 0 ≤ ε⁻¹ • (g (0 + ε) - g 0) := by
    filter_upwards [hev] with ε hε
    have hε1 : -ε < a t - L t := by
      linarith [hε.1, min_le_left (a t - L t) (c (t + 1) / (|R t| + 1))]
    have hε2 : -ε < c (t + 1) / (|R t| + 1) := by
      linarith [hε.1, min_le_right (a t - L t) (c (t + 1) / (|R t| + 1))]
    have h2 : 0 < c (t + 1) + R t * ε := by
      rw [lt_div_iff₀ (by positivity)] at hε2
      have := le_abs_self (R t)
      nlinarith [hε.2, abs_nonneg (R t)]
    have hp := hh_perturb U hβ ho t (by linarith [hc t, hε.2]) h2 (by linarith)
    simp only [hg, zero_add, sub_zero, mul_zero, add_zero, smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 hε.2.le) (by linarith)
  have := ge_of_tendsto hd hev2
  linarith

/-- Feasibility for a household holding fiat money at prices `p_t`, with nominal transfers
`x_t` and a gross nominal factor `ρ` on money carried in (LS, (28.4.1), p. 1177, and its
variants in §28.6 and Exercise 28.4). -/
def NominalFeasible (p y x : ℕ → ℝ) (ρ mi : ℝ) (c m : ℕ → ℝ) : Prop :=
  (∀ t, 0 < c t) ∧ (∀ t, 0 ≤ m t) ∧ p 0 * c 0 + m 0 ≤ p 0 * y 0 + x 0 + ρ * mi ∧
    ∀ t, p (t + 1) * c (t + 1) + m (t + 1) ≤ p (t + 1) * y (t + 1) + x (t + 1) + ρ * m t

/-- Optimality for the nominal money-holding problem (LS, §28.4, p. 1177). -/
def NominalOptimal (U : Utility) (β : ℝ) (p y x : ℕ → ℝ) (ρ mi : ℝ) (c m : ℕ → ℝ) : Prop :=
  NominalFeasible p y x ρ mi c m ∧ Summable (disc U β c) ∧
    ∀ c' m', NominalFeasible p y x ρ mi c' m' → Summable (disc U β c') →
      ∑' t, disc U β c' t ≤ ∑' t, disc U β c t

omit U in
/-- LS, (28.4.1), p. 1177: the nominal budget constraints are the real ones with real balances
`m_t/p_t`, real income `y_t + x_t/p_t`, return `ρp_t/p_{t+1}` and initial wealth `ρm_{-1}/p_0`. -/
theorem nominal_iff_real {p y x : ℕ → ℝ} (hp : ∀ t, 0 < p t) {ρ mi : ℝ} {c m : ℕ → ℝ} :
    NominalFeasible p y x ρ mi c m ↔ Feasible (fun t => y t + x t / p t)
      (fun t => ρ * p t / p (t + 1)) (fun _ => 0) (ρ * mi / p 0) c (fun t => m t / p t) := by
  have hp0 := (hp 0).ne'
  have k0 : c 0 + m 0 / p 0 = (p 0 * c 0 + m 0) / p 0 := by field_simp
  have k1 : y 0 + x 0 / p 0 + ρ * mi / p 0 = (p 0 * y 0 + x 0 + ρ * mi) / p 0 := by field_simp
  have ks : ∀ t, c (t + 1) + m (t + 1) / p (t + 1) =
      (p (t + 1) * c (t + 1) + m (t + 1)) / p (t + 1) := fun t => by
    have := (hp (t + 1)).ne'; field_simp
  have kr : ∀ t, y (t + 1) + x (t + 1) / p (t + 1) + ρ * p t / p (t + 1) * (m t / p t) =
      (p (t + 1) * y (t + 1) + x (t + 1) + ρ * m t) / p (t + 1) := fun t => by
    have := (hp (t + 1)).ne'; have := (hp t).ne'; field_simp
  unfold NominalFeasible Feasible
  rw [k0, k1, div_le_div_iff_of_pos_right (hp 0)]
  simp only [ks, kr, div_le_div_iff_of_pos_right (hp _), div_nonneg_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun t => Or.inl ⟨h2 t, (hp t).le⟩, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun t => ?_, h3, h4⟩
    rcases h2 t with h | h
    · exact h.1
    · exact absurd h.2 (not_le.2 (hp t))

/-- The nominal problem in real terms (LS, §28.4, p. 1177). -/
theorem nominalOptimal_iff {p y x : ℕ → ℝ} (hp : ∀ t, 0 < p t) {ρ mi : ℝ} {c m : ℕ → ℝ} :
    NominalOptimal U β p y x ρ mi c m ↔ Optimal U β (fun t => y t + x t / p t)
      (fun t => ρ * p t / p (t + 1)) (fun _ => 0) (ρ * mi / p 0) c (fun t => m t / p t) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(nominal_iff_real hp).1 h1, h2, fun c' a' hf hs => h3 c' (fun t => p t * a' t) ?_ hs⟩
    rw [nominal_iff_real hp]
    have : (fun t => p t * a' t / p t) = a' := by
      funext t; have := (hp t).ne'; field_simp
    rwa [this]
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(nominal_iff_real hp).2 h1, h2, fun c' m' hf hs =>
      h3 c' _ ((nominal_iff_real hp).1 hf) hs⟩

/-- Feasibility with two assets, returns `R₁, R₂`, bounds `L₁, L₂`. -/
def Feasible2 (y R₁ R₂ L₁ L₂ : ℕ → ℝ) (w : ℝ) (c a₁ a₂ : ℕ → ℝ) : Prop :=
  (∀ t, 0 < c t) ∧ (∀ t, L₁ t ≤ a₁ t) ∧ (∀ t, L₂ t ≤ a₂ t) ∧ c 0 + a₁ 0 + a₂ 0 ≤ y 0 + w ∧
    ∀ t, c (t + 1) + a₁ (t + 1) + a₂ (t + 1) ≤ y (t + 1) + R₁ t * a₁ t + R₂ t * a₂ t

/-- Optimality with two assets. -/
def Optimal2 (U : Utility) (β : ℝ) (y R₁ R₂ L₁ L₂ : ℕ → ℝ) (w : ℝ) (c a₁ a₂ : ℕ → ℝ) :
    Prop :=
  Feasible2 y R₁ R₂ L₁ L₂ w c a₁ a₂ ∧ Summable (disc U β c) ∧
    ∀ c' a₁' a₂', Feasible2 y R₁ R₂ L₁ L₂ w c' a₁' a₂' → Summable (disc U β c') →
      ∑' t, disc U β c' t ≤ ∑' t, disc U β c t

omit U in
/-- With equal returns, a two-asset plan is a one-asset plan in total holdings. -/
theorem feasible_of_feasible2 {R₁ R₂ L₁ L₂ : ℕ → ℝ} (hR : ∀ t, R₂ t = R₁ t) {c a₁ a₂ : ℕ → ℝ}
    (h : Feasible2 y R₁ R₂ L₁ L₂ w c a₁ a₂) :
    Feasible y R₁ (fun t => L₁ t + L₂ t) w c (fun t => a₁ t + a₂ t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, fun t => add_le_add (h2 t) (h3 t), by linarith, fun t => ?_⟩
  have := h5 t
  rw [hR t] at this
  linarith

omit U in
/-- With equal returns, a one-asset plan splits into a two-asset plan holding `L₂` of the
second asset. -/
theorem feasible2_of_feasible {R₁ R₂ L₁ L₂ : ℕ → ℝ} (hR : ∀ t, R₂ t = R₁ t) {c a : ℕ → ℝ}
    (h : Feasible y R₁ (fun t => L₁ t + L₂ t) w c a) :
    Feasible2 y R₁ R₂ L₁ L₂ w c (fun t => a t - L₂ t) L₂ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun t => by linarith [h2 t], fun t => le_rfl, by linarith, fun t => ?_⟩
  have := h4 t
  rw [hR t]
  linarith

/-- With equal returns, an optimal one-asset plan in total holdings is optimal with two assets
(any split of the holdings will do). -/
theorem optimal2_of_optimal {R₁ R₂ L₁ L₂ : ℕ → ℝ} (hR : ∀ t, R₂ t = R₁ t) {c a₁ a₂ : ℕ → ℝ}
    (hf : Feasible2 y R₁ R₂ L₁ L₂ w c a₁ a₂)
    (ho : Optimal U β y R₁ (fun t => L₁ t + L₂ t) w c (fun t => a₁ t + a₂ t)) :
    Optimal2 U β y R₁ R₂ L₁ L₂ w c a₁ a₂ :=
  ⟨hf, ho.2.1, fun c' _ _ hf' hs' => ho.2.2 c' _ (feasible_of_feasible2 hR hf') hs'⟩

/-- With equal returns, an optimal two-asset plan is optimal in total holdings. -/
theorem optimal_of_optimal2 {R₁ R₂ L₁ L₂ : ℕ → ℝ} (hR : ∀ t, R₂ t = R₁ t) {c a₁ a₂ : ℕ → ℝ}
    (ho : Optimal2 U β y R₁ R₂ L₁ L₂ w c a₁ a₂) :
    Optimal U β y R₁ (fun t => L₁ t + L₂ t) w c (fun t => a₁ t + a₂ t) :=
  ⟨feasible_of_feasible2 hR ho.1, ho.2.1, fun c' _ hf' hs' =>
    ho.2.2 c' _ _ (feasible2_of_feasible hR hf') hs'⟩

omit U in
/-- A nonnegative second asset with a lower return can be folded into the first. -/
theorem feasible_of_feasible2_le {R₁ R₂ L₁ L₂ : ℕ → ℝ} (hR : ∀ t, R₂ t ≤ R₁ t)
    (hL : ∀ t, 0 ≤ L₂ t) {c a₁ a₂ : ℕ → ℝ} (h : Feasible2 y R₁ R₂ L₁ L₂ w c a₁ a₂) :
    Feasible y R₁ L₁ w c (fun t => a₁ t + a₂ t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, fun t => by linarith [h2 t, h3 t, hL t], by linarith, fun t => ?_⟩
  have := h5 t
  have : R₂ t * a₂ t ≤ R₁ t * a₂ t :=
    mul_le_mul_of_nonneg_right (hR t) ((hL t).trans (h3 t))
  linarith

/-- A dominated nonnegative asset is not needed: an optimal one-asset plan is optimal when a
second nonnegative asset with a lower return is also available. -/
theorem optimal2_of_optimal_le {R₁ R₂ L₁ L₂ : ℕ → ℝ} (hR : ∀ t, R₂ t ≤ R₁ t)
    (hL : ∀ t, 0 ≤ L₂ t) {c a₁ a₂ : ℕ → ℝ} (hf : Feasible2 y R₁ R₂ L₁ L₂ w c a₁ a₂)
    (ho : Optimal U β y R₁ L₁ w c (fun t => a₁ t + a₂ t)) :
    Optimal2 U β y R₁ R₂ L₁ L₂ w c a₁ a₂ :=
  ⟨hf, ho.2.1, fun c' _ _ hf' hs' => ho.2.2 c' _ (feasible_of_feasible2_le hR hL hf') hs'⟩

end LS.CreditCurrency

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Complete markets: Pareto optima, Arrow-Debreu equilibrium, the Ricardian proposition

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §28.3.1-28.3.3,
pp. 1172-1176.

* **Pareto problem** (§28.3.1): for a weight `θ ∈ (0,1)` the first-order condition (28.3.3)
  `u'(c^o)/u'(1 - c^o) = (1 - θ)/θ` has a unique root `c^o(θ)` (`eq_28_3_3_exists`), every
  allocation meeting it each period is constant at `c^o(θ)` (`eq_28_3_3`), and the constant
  allocation maximises the weighted welfare (28.3.1) subject to (28.3.2)
  (`pareto_weighted_max`, strictly against any other allocation `pareto_weighted_strict`), so
  no feasible allocation Pareto-dominates it (`pareto_optimal_const`).
* **Arrow-Debreu equilibrium** (§28.3.2, Definition 1): the household first-order conditions
  are sufficient (`ad_optimal_of_foc`, strictly `ad_strict`); a constant allocation meeting them
  forces `q_t = q_0 β^t` (`eq_28_3_4`); the budget values `1/(1 - β²)`, `β/(1 - β²)` and
  `c/(1 - β)` give (28.3.5) (`eq_28_3_5`); `definition_1_equilibrium` verifies the equilibrium,
  the household optimum is unique (`ad_unique`), and the equilibrium allocation is Pareto optimal
  (`ad_pareto_optimal`).
* **Ricardian proposition** (§28.3.3, Definition 2): with lump-sum taxes the equilibrium
  allocation is `c^i = c^i_0 - τ^i(1 - β)` (`ricardian_allocation`), and the equilibrium is
  invariant to any retiming of taxes that keeps each agent's present value
  (`ricardian_proposition`).

Departure: the book writes the resource constraint of Definition 2 as `N(c^o + c^e) + G = N`
while the government budget sums taxes over the two types without `N`; the two are consistent
only with `G` measured per pair of households, which is the normalisation used here.
-/

open Filter Topology

namespace LS.CreditCurrency

variable (U : Utility) {β : ℝ}

/-- A feasible allocation for the Pareto problem (28.3.2): positive consumptions adding to at
most one (LS, p. 1173). -/
def ParetoFeasible (co ce : ℕ → ℝ) : Prop := ∀ t, 0 < co t ∧ 0 < ce t ∧ co t + ce t ≤ 1

/-- The discounted value of a constant consumption stream: `u(c)/(1 - β)`. -/
theorem hasSum_disc_const {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (c : ℝ) :
    HasSum (disc U β fun _ => c) (U.u c / (1 - β)) := hasSum_const h0 h1 _

/-- LS, (28.3.3), p. 1173 (existence): for `θ ∈ (0,1)` the first-order condition
`θu'(c) = (1 - θ)u'(1 - c)` has a root `c^o(θ) ∈ (0,1)`. -/
theorem eq_28_3_3_exists {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ c, 0 < c ∧ c < 1 ∧ θ * U.du c = (1 - θ) * U.du (1 - c) := by
  obtain ⟨c, hc0, hc1, hc⟩ := U.exists_root (κ := (1 - θ) / θ) (div_pos (by linarith) h0) one_pos
  refine ⟨c, hc0, hc1, ?_⟩
  rw [hc]
  field_simp

/-- LS, (28.3.3), p. 1173: an allocation with `c^e_t = 1 - c^o_t` that meets the first-order
condition `θu'(c^o_t) - (1 - θ)u'(c^e_t) = 0` every period is constant, equal to `c^o(θ)`. -/
theorem eq_28_3_3 {θ c : ℝ} (h0 : 0 < θ) (hc0 : 0 < c) (hc1 : c < 1)
    (hc : θ * U.du c = (1 - θ) * U.du (1 - c)) {co : ℕ → ℝ} (hco0 : ∀ t, 0 < co t)
    (hco1 : ∀ t, co t < 1) (hfoc : ∀ t, θ * U.du (co t) - (1 - θ) * U.du (1 - co t) = 0) :
    ∀ t, co t = c := by
  intro t
  have hk : 0 < (1 - θ) / θ ∨ (1 - θ) / θ ≤ 0 := lt_or_ge 0 _
  have e1 : U.du (co t) = (1 - θ) / θ * U.du (1 - co t) := by
    field_simp; linarith [hfoc t]
  have e2 : U.du c = (1 - θ) / θ * U.du (1 - c) := by
    field_simp; linarith
  rcases hk with hk | hk
  · exact U.root_unique hk (hco0 t) (hco1 t) hc0 hc1 e1 e2
  · have := U.du_pos _ (hco0 t)
    have := U.du_pos (1 - co t) (by linarith [hco1 t])
    nlinarith

/-- The pointwise step of the Pareto problem: at the root `c^o(θ)`, the weighted period utility
`θu(x) + (1 - θ)u(z)` with `x + z ≤ 1` is at most `θu(c) + (1 - θ)u(1 - c)`, strictly unless
`x = c`. -/
theorem pareto_pointwise {θ c x z : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hc : θ * U.du c = (1 - θ) * U.du (1 - c)) (hx : 0 < x) (hz : 0 < z) (hxz : x + z ≤ 1) :
    θ * U.u x + (1 - θ) * U.u z ≤ θ * U.u c + (1 - θ) * U.u (1 - c) ∧
      (x ≠ c → θ * U.u x + (1 - θ) * U.u z < θ * U.u c + (1 - θ) * U.u (1 - c)) := by
  have t1 := U.tangent hc0 hx
  have t2 := U.tangent (by linarith : (0 : ℝ) < 1 - c) hz
  have hd := U.du_pos c hc0
  have hθ : 0 < 1 - θ := by linarith
  have h3 : θ * U.u x + (1 - θ) * U.u z ≤ θ * U.u c + (1 - θ) * U.u (1 - c) +
      θ * U.du c * (x + z - 1) := by nlinarith
  have h4 : θ * U.du c * (x + z - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  refine ⟨by linarith, fun hne => ?_⟩
  have t1' := U.tangent_strict hc0 hx (Ne.symm hne)
  have h5 : θ * U.u x + (1 - θ) * U.u z < θ * U.u c + (1 - θ) * U.u (1 - c) +
      θ * U.du c * (x + z - 1) := by nlinarith
  linarith

/-- LS, (28.3.1)-(28.3.3), p. 1173: the constant allocation `(c^o(θ), 1 - c^o(θ))` maximises the
weighted welfare `θ∑β^t u(c^o_t) + (1 - θ)∑β^t u(c^e_t)` over feasible allocations. -/
theorem pareto_weighted_max (h0 : 0 ≤ β) (h1 : β < 1) {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hc0 : 0 < c) (hc1 : c < 1) (hc : θ * U.du c = (1 - θ) * U.du (1 - c))
    {co ce : ℕ → ℝ} (hf : ParetoFeasible co ce) (hso : Summable (disc U β co))
    (hse : Summable (disc U β ce)) :
    θ * ∑' t, disc U β co t + (1 - θ) * ∑' t, disc U β ce t ≤
      θ * (U.u c / (1 - β)) + (1 - θ) * (U.u (1 - c) / (1 - β)) := by
  have hA := ((hasSum_disc_const U h0 h1 c).mul_left θ).add
    ((hasSum_disc_const U h0 h1 (1 - c)).mul_left (1 - θ))
  have hB := (hso.hasSum.mul_left θ).add (hse.hasSum.mul_left (1 - θ))
  refine hasSum_le (fun t => ?_) hB hA
  have hp := (pareto_pointwise U hθ0 hθ1 hc0 hc1 hc (hf t).1 (hf t).2.1 (hf t).2.2).1
  simp only [disc]
  have hb := pow_nonneg h0 t
  nlinarith

/-- The Pareto problem, strictly: an allocation that differs from `c^o(θ)` at some date has
strictly lower weighted welfare. -/
theorem pareto_weighted_strict (h0 : 0 < β) (h1 : β < 1) {θ c : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hc0 : 0 < c) (hc1 : c < 1) (hc : θ * U.du c = (1 - θ) * U.du (1 - c))
    {co ce : ℕ → ℝ} (hf : ParetoFeasible co ce) (hso : Summable (disc U β co))
    (hse : Summable (disc U β ce)) {s : ℕ} (hs : co s ≠ c) :
    θ * ∑' t, disc U β co t + (1 - θ) * ∑' t, disc U β ce t <
      θ * (U.u c / (1 - β)) + (1 - θ) * (U.u (1 - c) / (1 - β)) := by
  have hA := ((hasSum_disc_const U h0.le h1 c).mul_left θ).add
    ((hasSum_disc_const U h0.le h1 (1 - c)).mul_left (1 - θ))
  have hB := (hso.hasSum.mul_left θ).add (hse.hasSum.mul_left (1 - θ))
  refine hasSum_lt (f := fun t => θ * disc U β co t + (1 - θ) * disc U β ce t)
    (g := fun t => θ * disc U β (fun _ => c) t + (1 - θ) * disc U β (fun _ => 1 - c) t)
    (i := s) (fun t => ?_) ?_ hB hA
  · have hp := (pareto_pointwise U hθ0 hθ1 hc0 hc1 hc (hf t).1 (hf t).2.1 (hf t).2.2).1
    simp only [disc]
    have hb := pow_nonneg h0.le t
    nlinarith
  · have hp := (pareto_pointwise U hθ0 hθ1 hc0 hc1 hc (hf s).1 (hf s).2.1 (hf s).2.2).2 hs
    simp only [disc]
    have hb := pow_pos h0 s
    nlinarith

/-- LS, §28.3.1, p. 1173: the constant allocation `(c^o(θ), 1 - c^o(θ))` is Pareto optimal: no
feasible allocation makes both types at least as well off and one strictly better off. -/
theorem pareto_optimal_const (h0 : 0 ≤ β) (h1 : β < 1) {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hc0 : 0 < c) (hc1 : c < 1) (hc : θ * U.du c = (1 - θ) * U.du (1 - c))
    {co ce : ℕ → ℝ} (hf : ParetoFeasible co ce) (hso : Summable (disc U β co))
    (hse : Summable (disc U β ce)) (ho : U.u c / (1 - β) ≤ ∑' t, disc U β co t)
    (he : U.u (1 - c) / (1 - β) ≤ ∑' t, disc U β ce t) :
    ∑' t, disc U β co t = U.u c / (1 - β) ∧ ∑' t, disc U β ce t = U.u (1 - c) / (1 - β) := by
  have hw := pareto_weighted_max U h0 h1 hθ0 hθ1 hc0 hc1 hc hf hso hse
  have hθ' : 0 < 1 - θ := by linarith
  constructor
  · by_contra hne
    have := lt_of_le_of_ne ho (Ne.symm hne)
    nlinarith
  · by_contra hne
    have := lt_of_le_of_ne he (Ne.symm hne)
    nlinarith

/-- Arrow-Debreu optimality of a consumption plan at prices `q` and wealth `W` (LS, §28.3.2,
p. 1173): positive consumption, the budget `∑ q_t c_t ≤ W`, and no budget-feasible plan with
summable utility does better. -/
def ADOptimal (U : Utility) (β : ℝ) (q : ℕ → ℝ) (W : ℝ) (c : ℕ → ℝ) : Prop :=
  (∀ t, 0 < c t) ∧ Summable (fun t => q t * c t) ∧ ∑' t, q t * c t ≤ W ∧
    Summable (disc U β c) ∧ ∀ c' : ℕ → ℝ, (∀ t, 0 < c' t) → Summable (fun t => q t * c' t) →
      ∑' t, q t * c' t ≤ W → Summable (disc U β c') → ∑' t, disc U β c' t ≤ ∑' t, disc U β c t

/-- LS, §28.3.2, pp. 1173-1174 (sufficiency): the first-order conditions
`β^t u'(c_t) = μq_t` with `μ > 0` and the budget at equality make `c` optimal. -/
theorem ad_optimal_of_foc (h0 : 0 ≤ β) {q c : ℕ → ℝ} {μ W : ℝ} (hμ : 0 < μ)
    (hc : ∀ t, 0 < c t) (hfoc : ∀ t, β ^ t * U.du (c t) = μ * q t)
    (hq : Summable (fun t => q t * c t)) (hW : ∑' t, q t * c t = W)
    (hs : Summable (disc U β c)) : ADOptimal U β q W c := by
  refine ⟨hc, hq, hW.le, hs, fun c' hc' hq' hW' hs' => ?_⟩
  have hpt : ∀ t, disc U β c' t ≤ disc U β c t + μ * (q t * c' t - q t * c t) := by
    intro t
    have h1 := U.tangent (hc t) (hc' t)
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg h0 t)
    simp only [disc]
    have : β ^ t * (U.du (c t) * (c' t - c t)) = μ * (q t * c' t - q t * c t) := by
      rw [← mul_assoc, hfoc t]; ring
    linarith
  have hR : Summable (fun t => disc U β c t + μ * (q t * c' t - q t * c t)) :=
    hs.add ((hq'.sub hq).mul_left μ)
  have := hs'.tsum_le_tsum hpt hR
  rw [hs.tsum_add ((hq'.sub hq).mul_left μ), tsum_mul_left, hq'.tsum_sub hq] at this
  have : μ * (∑' t, q t * c' t - ∑' t, q t * c t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hμ.le (by linarith)
  linarith

/-- LS, §28.3.2 (uniqueness): under the first-order conditions, every other budget-feasible plan
is strictly worse. -/
theorem ad_strict (h0 : 0 < β) {q c : ℕ → ℝ} {μ W : ℝ} (hμ : 0 < μ)
    (hc : ∀ t, 0 < c t) (hfoc : ∀ t, β ^ t * U.du (c t) = μ * q t)
    (hq : Summable (fun t => q t * c t)) (hW : ∑' t, q t * c t = W)
    (hs : Summable (disc U β c)) {c' : ℕ → ℝ} (hc' : ∀ t, 0 < c' t)
    (hq' : Summable (fun t => q t * c' t)) (hW' : ∑' t, q t * c' t ≤ W)
    (hs' : Summable (disc U β c')) {s : ℕ} (hne : c' s ≠ c s) :
    ∑' t, disc U β c' t < ∑' t, disc U β c t := by
  have key : ∀ t, β ^ t * (U.du (c t) * (c' t - c t)) = μ * (q t * c' t - q t * c t) := by
    intro t; rw [← mul_assoc, hfoc t]; ring
  have hpt : ∀ t, disc U β c' t ≤ disc U β c t + μ * (q t * c' t - q t * c t) := by
    intro t
    have h2 := mul_le_mul_of_nonneg_left (U.tangent (hc t) (hc' t)) (pow_nonneg h0.le t)
    simp only [disc]
    linarith [key t]
  have hlt : disc U β c' s < disc U β c s + μ * (q s * c' s - q s * c s) := by
    have h2 := mul_lt_mul_of_pos_left (U.tangent_strict (hc s) (hc' s) (Ne.symm hne))
      (pow_pos h0 s)
    simp only [disc]
    linarith [key s]
  have hR : Summable (fun t => disc U β c t + μ * (q t * c' t - q t * c t)) :=
    hs.add ((hq'.sub hq).mul_left μ)
  have := hs'.tsum_lt_tsum hpt hlt hR
  rw [hs.tsum_add ((hq'.sub hq).mul_left μ), tsum_mul_left, hq'.tsum_sub hq] at this
  have : μ * (∑' t, q t * c' t - ∑' t, q t * c t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hμ.le (by linarith)
  linarith

omit U in
/-- LS, (28.3.4), p. 1174: if a constant allocation `c̄` meets the first-order conditions
`β^t u'(c̄) = μ q_t` then `q_t = q_0 β^t`. -/
theorem eq_28_3_4 {q : ℕ → ℝ} {d μ : ℝ} (hμ : 0 < μ) (hfoc : ∀ t, β ^ t * d = μ * q t) :
    ∀ t, q t = q 0 * β ^ t := by
  intro t
  have h0 := hfoc 0
  have ht := hfoc t
  simp only [pow_zero, one_mul] at h0
  apply mul_left_cancel₀ hμ.ne'
  rw [← ht, h0]
  ring

omit U in
/-- LS, p. 1174: at the prices (28.3.4) the odd agent's endowment is worth `1/(1 - β²)` ... -/
theorem ad_value_odd (h0 : 0 ≤ β) (h1 : β < 1) :
    HasSum (fun t => β ^ t * yo t) (1 / (1 - β ^ 2)) := by
  have := hasSum_per2 h0 h1 1 0
  simpa [yo] using this

omit U in
/-- ... and the even agent's is worth `β/(1 - β²)` (LS, p. 1174). -/
theorem ad_value_even (h0 : 0 ≤ β) (h1 : β < 1) :
    HasSum (fun t => β ^ t * ye t) (β / (1 - β ^ 2)) := by
  have := hasSum_per2 h0 h1 0 1
  simpa [ye] using this

omit U in
/-- LS, (28.3.5), p. 1174: a constant consumption `c` exhausts the odd agent's budget,
`c/(1 - β) = 1/(1 - β²)`, iff `c = 1/(1 + β)`, and the even agent's, `c/(1 - β) = β/(1 - β²)`,
iff `c = β/(1 + β)`. -/
theorem eq_28_3_5 (h0 : 0 ≤ β) (h1 : β < 1) (c : ℝ) :
    (c / (1 - β) = 1 / (1 - β ^ 2) ↔ c = 1 / (1 + β)) ∧
      (c / (1 - β) = β / (1 - β ^ 2) ↔ c = β / (1 + β)) := by
  have hb : 1 - β ≠ 0 := by linarith
  have hb' : 1 + β ≠ 0 := by linarith
  have hb2 : 1 - β ^ 2 = (1 - β) * (1 + β) := by ring
  rw [hb2]
  constructor <;> constructor <;> intro h
  · field_simp at h ⊢; linarith
  · rw [h]; field_simp
  · field_simp at h ⊢; linarith
  · rw [h]; field_simp

/-- LS, Definition 1, p. 1174: a competitive equilibrium is a price sequence and an allocation
such that each type's plan is optimal at its endowment's value and markets clear. -/
def Definition1 (U : Utility) (β : ℝ) (q co ce : ℕ → ℝ) : Prop :=
  ADOptimal U β q (∑' t, q t * yo t) co ∧ ADOptimal U β q (∑' t, q t * ye t) ce ∧
    ∀ t, co t + ce t = 1

/-- LS, (28.3.4)-(28.3.5), pp. 1174-1175: the prices `q_t = β^t` with the constant allocations
`c^o = 1/(1 + β)`, `c^e = β/(1 + β)` are a competitive equilibrium. -/
theorem definition_1_equilibrium (h0 : 0 < β) (h1 : β < 1) :
    Definition1 U β (fun t => β ^ t) (fun _ => 1 / (1 + β)) (fun _ => β / (1 + β)) := by
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hb2 : (1 : ℝ) - β ^ 2 ≠ 0 := by nlinarith
  have hb1 : (1 : ℝ) - β ≠ 0 := by linarith
  refine ⟨?_, ?_, fun t => by field_simp⟩
  · rw [(ad_value_odd h0.le h1).tsum_eq]
    refine ad_optimal_of_foc U h0.le (μ := U.du (1 / (1 + β))) (U.du_pos _ (by positivity))
      (fun _ => by positivity) (fun t => by ring) (hasSum_const h0.le h1 _).summable ?_
      (hasSum_disc_const U h0.le h1 _).summable
    rw [(hasSum_const h0.le h1 _).tsum_eq, (eq_28_3_5 h0.le h1 _).1.2 rfl]
  · rw [(ad_value_even h0.le h1).tsum_eq]
    refine ad_optimal_of_foc U h0.le (μ := U.du (β / (1 + β))) (U.du_pos _ (by positivity))
      (fun _ => by positivity) (fun t => by ring) (hasSum_const h0.le h1 _).summable ?_
      (hasSum_disc_const U h0.le h1 _).summable
    rw [(hasSum_const h0.le h1 _).tsum_eq, (eq_28_3_5 h0.le h1 _).2.2 rfl]

/-- LS, §28.3.2, p. 1174 (uniqueness of the household optimum): at the prices `q_t = β^t`, the
odd household's only optimal plan is the constant `1/(1 + β)`. -/
theorem ad_unique (h0 : 0 < β) (h1 : β < 1) {c : ℕ → ℝ}
    (hc : ADOptimal U β (fun t => β ^ t) (∑' t, β ^ t * yo t) c) : ∀ t, c t = 1 / (1 + β) := by
  have hE := (definition_1_equilibrium U h0 h1).1
  have hb : (0 : ℝ) < 1 + β := by linarith
  by_contra hne
  obtain ⟨s, hs⟩ := not_forall.1 hne
  have hval := (ad_value_odd h0.le h1).tsum_eq
  have h3 := ad_strict U h0 (μ := U.du (1 / (1 + β))) (U.du_pos _ (by positivity))
    (c := fun _ => 1 / (1 + β)) (q := fun t => β ^ t) (fun _ => by positivity) (fun t => by ring)
    (hasSum_const h0.le h1 _).summable
    (by rw [(hasSum_const h0.le h1 _).tsum_eq, (eq_28_3_5 h0.le h1 _).1.2 rfl, hval])
    (hasSum_disc_const U h0.le h1 _).summable hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hs
  have h4 := hc.2.2.2.2 _ hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.1
  linarith

/-- LS, p. 1175: "the competitive equilibrium allocation corresponds to a particular Pareto
optimal allocation": with the weight `θ = u'(c^e)/(u'(c^o) + u'(c^e))` the equilibrium
allocation meets (28.3.3), so no feasible allocation Pareto-dominates it. -/
theorem ad_pareto_optimal (h0 : 0 < β) (h1 : β < 1) {co ce : ℕ → ℝ} (hf : ParetoFeasible co ce)
    (hso : Summable (disc U β co)) (hse : Summable (disc U β ce))
    (ho : U.u (1 / (1 + β)) / (1 - β) ≤ ∑' t, disc U β co t)
    (he : U.u (β / (1 + β)) / (1 - β) ≤ ∑' t, disc U β ce t) :
    ∑' t, disc U β co t = U.u (1 / (1 + β)) / (1 - β) ∧
      ∑' t, disc U β ce t = U.u (β / (1 + β)) / (1 - β) := by
  have hb : (0 : ℝ) < 1 + β := by linarith
  have e1 : 1 - 1 / (1 + β) = β / (1 + β) := by field_simp; ring
  set a := U.du (1 / (1 + β))
  set b := U.du (β / (1 + β))
  have ha : 0 < a := U.du_pos _ (by positivity)
  have hb' : 0 < b := U.du_pos _ (by positivity)
  have hθ0 : 0 < b / (a + b) := by positivity
  have hθ1 : b / (a + b) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hfoc : b / (a + b) * U.du (1 / (1 + β)) = (1 - b / (a + b)) * U.du (1 - 1 / (1 + β)) := by
    rw [e1]; field_simp; ring
  have := pareto_optimal_const U h0.le h1 hθ0 hθ1 (by positivity)
    (by rw [div_lt_one hb]; linarith) hfoc hf hso hse ho (by rwa [e1])
  rwa [e1] at this

/-- LS, Definition 2, p. 1175: a competitive equilibrium with lump-sum taxes `τ^i_t` and
government purchases `G_t` (per pair of households): optimal plans at after-tax wealth, the
government's present-value budget, and market clearing. -/
def Definition2 (U : Utility) (β : ℝ) (q τo τe G co ce : ℕ → ℝ) : Prop :=
  ADOptimal U β q (∑' t, q t * (yo t - τo t)) co ∧
    ADOptimal U β q (∑' t, q t * (ye t - τe t)) ce ∧
    ∑' t, q t * G t = ∑' t, q t * τo t + ∑' t, q t * τe t ∧ ∀ t, co t + ce t + G t = 1

/-- LS, §28.3.3, p. 1175: with `q_t = β^t`, constant purchases `G` and taxes whose present
values `τ^o, τ^e` satisfy the government budget `τ^o + τ^e = G/(1 - β)`, the allocations
`c^o = 1/(1 + β) - τ^o(1 - β)` and `c^e = β/(1 + β) - τ^e(1 - β)` (when positive) are an
equilibrium. -/
theorem ricardian_allocation (h0 : 0 < β) (h1 : β < 1) {τo τe : ℕ → ℝ} {Po Pe G : ℝ}
    (hτo : HasSum (fun t => β ^ t * τo t) Po) (hτe : HasSum (fun t => β ^ t * τe t) Pe)
    (hgov : G / (1 - β) = Po + Pe) (hco : 0 < 1 / (1 + β) - Po * (1 - β))
    (hce : 0 < β / (1 + β) - Pe * (1 - β)) :
    Definition2 U β (fun t => β ^ t) τo τe (fun _ => G) (fun _ => 1 / (1 + β) - Po * (1 - β))
      (fun _ => β / (1 + β) - Pe * (1 - β)) := by
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hb1 : (1 : ℝ) - β ≠ 0 := by linarith
  have hb2 : (1 : ℝ) - β ^ 2 ≠ 0 := by nlinarith
  have wo : ∑' t, β ^ t * (yo t - τo t) = 1 / (1 - β ^ 2) - Po := by
    simp only [mul_sub]
    exact ((ad_value_odd h0.le h1).sub hτo).tsum_eq
  have we : ∑' t, β ^ t * (ye t - τe t) = β / (1 - β ^ 2) - Pe := by
    simp only [mul_sub]
    exact ((ad_value_even h0.le h1).sub hτe).tsum_eq
  refine ⟨?_, ?_, ?_, fun t => ?_⟩
  · rw [wo]
    refine ad_optimal_of_foc U h0.le (μ := U.du (1 / (1 + β) - Po * (1 - β)))
      (U.du_pos _ hco) (fun _ => hco) (fun t => by ring) (hasSum_const h0.le h1 _).summable ?_
      (hasSum_disc_const U h0.le h1 _).summable
    rw [(hasSum_const h0.le h1 _).tsum_eq]
    field_simp
    ring
  · rw [we]
    refine ad_optimal_of_foc U h0.le (μ := U.du (β / (1 + β) - Pe * (1 - β)))
      (U.du_pos _ hce) (fun _ => hce) (fun t => by ring) (hasSum_const h0.le h1 _).summable ?_
      (hasSum_disc_const U h0.le h1 _).summable
    rw [(hasSum_const h0.le h1 _).tsum_eq]
    field_simp
    ring
  · rw [(hasSum_const h0.le h1 G).tsum_eq, hτo.tsum_eq, hτe.tsum_eq, hgov]
  · have : G = (Po + Pe) * (1 - β) := by field_simp at hgov; linarith
    rw [this]
    field_simp
    ring

/-- LS, Ricardian Proposition, p. 1176: an equilibrium is invariant to changes in the timing of
tax collections that leave each agent's present value of taxes unaltered. -/
theorem ricardian_proposition {q τo τe τo' τe' G co ce : ℕ → ℝ}
    (hE : Definition2 U β q τo τe G co ce) (hyo : Summable fun t => q t * yo t)
    (hye : Summable fun t => q t * ye t) (ho : Summable fun t => q t * τo t)
    (he : Summable fun t => q t * τe t) (ho' : Summable fun t => q t * τo' t)
    (he' : Summable fun t => q t * τe' t)
    (hPo : ∑' t, q t * τo' t = ∑' t, q t * τo t) (hPe : ∑' t, q t * τe' t = ∑' t, q t * τe t) :
    Definition2 U β q τo' τe' G co ce := by
  have k : ∀ (y τ τ' : ℕ → ℝ), Summable (fun t => q t * y t) → Summable (fun t => q t * τ t) →
      Summable (fun t => q t * τ' t) → ∑' t, q t * τ' t = ∑' t, q t * τ t →
      ∑' t, q t * (y t - τ' t) = ∑' t, q t * (y t - τ t) := by
    intro y τ τ' hy hτ hτ' h
    simp only [mul_sub]
    rw [hy.tsum_sub hτ', hy.tsum_sub hτ, h]
  obtain ⟨h1, h2, h3, h4⟩ := hE
  refine ⟨?_, ?_, ?_, h4⟩
  · rwa [k yo τo τo' hyo ho ho' hPo]
  · rwa [k ye τe τe' hye he he' hPe]
  · rw [hPo, hPe]; exact h3

end LS.CreditCurrency

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The loan-market interpretation of the Arrow-Debreu equilibrium

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §28.3.4, p. 1176.

Gross one-period returns are `R_t = q_t/q_{t+1}` (so `R_t = β⁻¹` at `q_t = β^t`,
`gov_return_eq`).

* **The government** (`gov_debt_identity`, `gov_pv_iff`, `gov_debt_eq_pv`): with deficits
  `d_t = G_t - τ_t`, a debt sequence `B_{t+1}` satisfying `B_1 = d_0` (that is,
  `R_0 B_0 + d_0 = B_1` with `B_0 = 0`) and `R_{t+1}B_{t+1} + d_{t+1} = B_{t+2}` has
  `q_tB_{t+1} = ∑_{s ≤ t} q_s d_s`; so the present-value budget `∑ q_t d_t = 0` holds iff
  `q_tB_{t+1} → 0`, and then `B_{t+1}` is the present value of the surpluses from `t + 1` on, as
  in the book's definition of `B_1` and `B_2`.
* **Consumers** (`loan_to_ad`, `ad_to_loan`): one-period budgets `c_t + b_t ≤ y_t + R_{t-1}b_{t-1}`
  with `b_{-1} = 0` and the no-Ponzi condition `liminf q_tb_t ≥ 0` imply the Arrow-Debreu budget;
  conversely every Arrow-Debreu-feasible plan is financed by the loans
  `b_t = q_t⁻¹∑_{s ≤ t} q_s(y_s - c_s)`, which satisfy the no-Ponzi condition. Hence
  (`loan_optimal_of_ad`, `ad_implementable`) "the Arrow-Debreu allocation can be implemented
  with a sequence of one-period loan markets".

The no-Ponzi condition is implicit in the book; without it the sequential budget set is larger.
-/

open Filter Topology

namespace LS.CreditCurrency

/-- LS, p. 1176: in the equilibrium of §28.3.2, `R_t = q_{t-1}/q_t = β⁻¹`. -/
theorem gov_return_eq {β : ℝ} (hβ : 0 < β) (t : ℕ) : β ^ t / β ^ (t + 1) = β⁻¹ := by
  rw [pow_succ]
  field_simp

/-- LS, §28.3.4, p. 1176: a debt sequence obeying the one-period government budgets satisfies
`q_tB_{t+1} = ∑_{s ≤ t} q_s d_s`. -/
theorem gov_debt_identity {q d B : ℕ → ℝ} (hq : ∀ t, 0 < q t) (hB1 : B 1 = d 0)
    (hrec : ∀ t, q t / q (t + 1) * B (t + 1) + d (t + 1) = B (t + 2)) (t : ℕ) :
    q t * B (t + 1) = ∑ s ∈ Finset.range (t + 1), q s * d s := by
  induction t with
  | zero => simp [hB1]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih, ← hrec t]
    have := (hq (t + 1)).ne'
    field_simp

/-- LS, §28.3.4, p. 1176: the government's present-value budget holds iff the discounted debt
`q_tB_{t+1}` vanishes in the limit. -/
theorem gov_pv_iff {q d B : ℕ → ℝ} (hq : ∀ t, 0 < q t) (hB1 : B 1 = d 0)
    (hrec : ∀ t, q t / q (t + 1) * B (t + 1) + d (t + 1) = B (t + 2))
    (hs : Summable fun t => q t * d t) :
    ∑' t, q t * d t = 0 ↔ Tendsto (fun t => q t * B (t + 1)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t => q t * B (t + 1)) atTop (𝓝 (∑' t, q t * d t)) := by
    have := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun t => ?_
    simp only [Function.comp_apply]
    exact (gov_debt_identity hq hB1 hrec t).symm
  constructor
  · intro h; rwa [h] at hlim
  · intro h; exact tendsto_nhds_unique hlim h

/-- LS, §28.3.4, p. 1176: when the present-value budget holds, `B_{t+1}` is the present value at
`t` of the surpluses `τ_s - G_s = -d_s` from `t + 1` on (the book's `B_1`, `B_2`, ...). -/
theorem gov_debt_eq_pv {q d B : ℕ → ℝ} (hq : ∀ t, 0 < q t) (hB1 : B 1 = d 0)
    (hrec : ∀ t, q t / q (t + 1) * B (t + 1) + d (t + 1) = B (t + 2))
    (hpv : HasSum (fun t => q t * d t) 0) (t : ℕ) :
    B (t + 1) = ∑' s, q (s + (t + 1)) / q t * (-d (s + (t + 1))) := by
  have h1 := gov_debt_identity hq hB1 hrec t
  have h2 := hpv.summable.sum_add_tsum_nat_add (t + 1)
  rw [hpv.tsum_eq] at h2
  have h3 : ∑' s, q (s + (t + 1)) / q t * (-d (s + (t + 1))) =
      -(∑' s, q (s + (t + 1)) * d (s + (t + 1))) / q t := by
    rw [← tsum_neg, ← tsum_div_const]
    congr 1; funext s; ring
  rw [h3]
  have := (hq t).ne'
  field_simp
  linarith

/-- Sequential one-period loan budgets `c_t + b_t ≤ y_t + R_{t-1}b_{t-1}`, `b_{-1} = 0`
(LS, §28.3.4, p. 1176; Exercise 28.2, p. 1200). -/
def LoanFeasible (y R : ℕ → ℝ) (c b : ℕ → ℝ) : Prop :=
  (∀ t, 0 < c t) ∧ c 0 + b 0 ≤ y 0 ∧ ∀ t, c (t + 1) + b (t + 1) ≤ y (t + 1) + R t * b t

/-- The no-Ponzi condition `liminf q_tb_t ≥ 0`. -/
def NoPonzi (q b : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ T in atTop, -ε ≤ q T * b T

/-- Summing the discounted one-period budgets:
`∑_{s ≤ T} q_s(c_s - y_s) + q_Tb_T ≤ 0` when `q_{t+1}R_t = q_t`. -/
theorem loan_partial {q y R c b : ℕ → ℝ} (hq : ∀ t, 0 < q t) (hR : ∀ t, q (t + 1) * R t = q t)
    (hf : LoanFeasible y R c b) (T : ℕ) :
    ∑ s ∈ Finset.range (T + 1), q s * (c s - y s) + q T * b T ≤ 0 := by
  induction T with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    have := mul_le_mul_of_nonneg_left hf.2.1 (hq 0).le
    nlinarith
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have h := mul_le_mul_of_nonneg_left (hf.2.2 T) (hq (T + 1)).le
    have e : q (T + 1) * (y (T + 1) + R T * b T) = q (T + 1) * y (T + 1) + q T * b T := by
      rw [mul_add, ← mul_assoc, hR T]
    nlinarith

/-- LS, §28.3.4, p. 1176: a sequential loan plan satisfying the no-Ponzi condition satisfies the
Arrow-Debreu budget `∑ q_t c_t ≤ ∑ q_t y_t`. -/
theorem loan_to_ad {q y R c b : ℕ → ℝ} (hq : ∀ t, 0 < q t) (hR : ∀ t, q (t + 1) * R t = q t)
    (hy : ∀ t, 0 ≤ y t) (hsy : Summable fun t => q t * y t) (hf : LoanFeasible y R c b)
    (hnp : NoPonzi q b) :
    Summable (fun t => q t * c t) ∧ ∑' t, q t * c t ≤ ∑' t, q t * y t := by
  have hp : ∀ T, ∑ s ∈ Finset.range (T + 1), q s * c s ≤
      ∑ s ∈ Finset.range (T + 1), q s * y s - q T * b T := by
    intro T
    have := loan_partial hq hR hf T
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    linarith
  have hnn : ∀ t, 0 ≤ q t * c t := fun t => (mul_pos (hq t) (hf.1 t)).le
  have hyle : ∀ n, ∑ s ∈ Finset.range n, q s * y s ≤ ∑' t, q t * y t :=
    fun n => hsy.sum_le_tsum _ (fun t _ => mul_nonneg (hq t).le (hy t))
  have hbd : ∀ n, ∑ s ∈ Finset.range n, q s * c s ≤ ∑' t, q t * y t + 1 := by
    intro n
    obtain ⟨T, hT⟩ := (eventually_ge_atTop n).and (hnp 1 one_pos) |>.exists
    have h1 : ∑ s ∈ Finset.range n, q s * c s ≤ ∑ s ∈ Finset.range (T + 1), q s * c s :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun t _ _ => hnn t)
    linarith [hp T, hyle (T + 1), hT.2]
  have hsc : Summable (fun t => q t * c t) := summable_of_sum_range_le hnn hbd
  refine ⟨hsc, le_of_forall_pos_le_add fun ε hε => ?_⟩
  have hl1 := hsc.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hl2 := (hsy.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add_const ε
  refine le_of_tendsto_of_tendsto hl1 hl2 ?_
  filter_upwards [hnp ε hε] with T hT
  simp only [Function.comp_apply]
  linarith [hp T]

/-- LS, §28.3.4, p. 1176: every Arrow-Debreu-feasible plan is financed by the one-period loans
`b_t = q_t⁻¹ ∑_{s ≤ t} q_s(y_s - c_s)`: the sequential budgets hold with equality and the
no-Ponzi condition holds. -/
theorem ad_to_loan {q y R c : ℕ → ℝ} (hq : ∀ t, 0 < q t) (hR : ∀ t, q (t + 1) * R t = q t)
    (hc : ∀ t, 0 < c t) (hsc : Summable fun t => q t * c t) (hsy : Summable fun t => q t * y t)
    (hW : ∑' t, q t * c t ≤ ∑' t, q t * y t) :
    LoanFeasible y R c (fun T => (∑ s ∈ Finset.range (T + 1), q s * (y s - c s)) / q T) ∧
      NoPonzi q (fun T => (∑ s ∈ Finset.range (T + 1), q s * (y s - c s)) / q T) := by
  refine ⟨⟨hc, ?_, fun t => ?_⟩, fun ε hε => ?_⟩
  · have := (hq 0).ne'
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    field_simp
    linarith
  · have h1 := (hq (t + 1)).ne'
    have h2 := (hq t).ne'
    have hR' : R t = q t / q (t + 1) := by field_simp; linarith [hR t]
    dsimp only
    rw [Finset.sum_range_succ, hR']
    field_simp
    ring_nf
    linarith
  · have hs : Summable fun t => q t * (y t - c t) := by
      simp only [mul_sub]; exact hsy.sub hsc
    have hpos : 0 ≤ ∑' t, q t * (y t - c t) := by
      simp only [mul_sub]; rw [hsy.tsum_sub hsc]; linarith
    have hl := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hev := hl.eventually (Ioi_mem_nhds (by linarith : ∑' t, q t * (y t - c t) - ε <
      ∑' t, q t * (y t - c t)))
    filter_upwards [hev] with T hT
    simp only [Function.comp_apply] at hT
    have := (hq T).ne'
    rw [mul_div_cancel₀ _ this]
    linarith

/-- Optimality in the economy with one-period loans and the no-Ponzi condition. -/
def LoanOptimal (U : Utility) (β : ℝ) (y R q : ℕ → ℝ) (c b : ℕ → ℝ) : Prop :=
  LoanFeasible y R c b ∧ NoPonzi q b ∧ Summable (disc U β c) ∧
    ∀ c' b', LoanFeasible y R c' b' → NoPonzi q b' → Summable (disc U β c') →
      ∑' t, disc U β c' t ≤ ∑' t, disc U β c t

/-- LS, §28.3.4, p. 1176: an Arrow-Debreu optimum financed by one-period loans is optimal in the
loan economy. -/
theorem loan_optimal_of_ad (U : Utility) {β : ℝ} {q y R c b : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hR : ∀ t, q (t + 1) * R t = q t) (hy : ∀ t, 0 ≤ y t) (hsy : Summable fun t => q t * y t)
    (had : ADOptimal U β q (∑' t, q t * y t) c) (hf : LoanFeasible y R c b)
    (hnp : NoPonzi q b) : LoanOptimal U β y R q c b := by
  refine ⟨hf, hnp, had.2.2.2.1, fun c' b' hf' hnp' hs' => ?_⟩
  obtain ⟨h1, h2⟩ := loan_to_ad hq hR hy hsy hf' hnp'
  exact had.2.2.2.2 c' hf'.1 h1 h2 hs'

/-- LS, §28.3.4, p. 1176: "The Arrow-Debreu allocation in this economy can be implemented with a
sequence of one-period loan markets": the equilibrium consumption `1/(1 + β)` of the odd agent is
financed by loans at `R_t = β⁻¹` and is optimal in the loan economy. -/
theorem ad_implementable (U : Utility) {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    ∃ b, LoanOptimal U β yo (fun _ => β⁻¹) (fun t => β ^ t) (fun _ => 1 / (1 + β)) b := by
  have hq : ∀ t, (0 : ℝ) < β ^ t := fun t => pow_pos h0 t
  have hR : ∀ t, β ^ (t + 1) * β⁻¹ = β ^ t := fun t => by
    rw [pow_succ]; field_simp
  have hy : ∀ t, 0 ≤ yo t := fun t => by unfold yo per2; split_ifs <;> norm_num
  have hsy := (ad_value_odd h0.le h1).summable
  have had := (definition_1_equilibrium U h0 h1).1
  obtain ⟨hf, hnp⟩ := ad_to_loan hq hR (c := fun _ => 1 / (1 + β)) (fun _ => by positivity)
    had.2.1 hsy had.2.2.1
  exact ⟨_, loan_optimal_of_ad U hq hR hy hsy had hf hnp⟩

end LS.CreditCurrency

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A monetary economy and Townsend's turnpike

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §28.4-28.5,
pp. 1177-1181.

Loan markets are shut and the even agents start with `M/N` units of fiat currency.

* `per2_optimal`: the workhorse verification theorem. A period-two plan with constant return
  `R̄` and constant asset bound `L̄` that meets its budgets and the period-two Euler conditions
  is optimal (from `hh_optimal_of_euler`; the transversality condition holds because the plan is
  bounded).
* `eq_28_4_4`: (28.4.4) `u'(c₀) = βu'(1 - c₀)` has a unique root, and `c₀ ∈ (.5, 1)`;
  `eq_28_4_5`: the price level `p = M/(N(1 - c₀))`.
* `definition_3_equilibrium`: the stationary allocation (28.4.3) with constant price level
  (28.4.5) and money passed from the agent without goods to the agent with goods is a
  competitive equilibrium in the sense of **Definition 3**. Conversely
  (`definition_3_necessary`), any equilibrium of the form (28.4.3) with a constant price level in
  which odd agents hold money at `t = 0` has `c₀` solving (28.4.4), the price level (28.4.5),
  and the even agents holding no money at `t = 0`.
* `fig_28_4_1_slopes`: the slopes `-1` and `-1/β²` of the indifference curves in Figure 28.4.1.
* `periodic_dominated`, `monetary_not_pareto`: the monetary allocation is not Pareto optimal;
  the constant allocation `x = (c₀ + β(1 - c₀))/(1 + β)` makes both types strictly better off.
* §28.5: along Townsend's turnpike, the endowment of an east- or west-heading agent is the
  odd or even sequence (`turnpike_endowment_east`, `turnpike_endowment_west`), and agents who
  meet once never meet again (`turnpike_never_meet_again`), so no IOU between them can be
  collected.
-/

open Filter Topology

namespace LS.CreditCurrency

variable (U : Utility) {β : ℝ}

/-- A period-two plan with constant return `R̄` and constant lower bound `L̄` that meets the
budgets with equality and the period-two Euler conditions with complementary slackness is
optimal. -/
theorem per2_optimal (h0 : 0 ≤ β) (h1 : β < 1) {Y0 Y1 C0 C1 A0 A1 Rb Lb w : ℝ}
    (hC0 : 0 < C0) (hC1 : 0 < C1) (hA0 : Lb ≤ A0) (hA1 : Lb ≤ A1)
    (hw : C0 + A0 = Y0 + w) (hb0 : C0 + A0 = Y0 + Rb * A1) (hb1 : C1 + A1 = Y1 + Rb * A0)
    (he0 : β * Rb * U.du C1 ≤ U.du C0) (hs0 : Lb < A0 → β * Rb * U.du C1 = U.du C0)
    (he1 : β * Rb * U.du C0 ≤ U.du C1) (hs1 : Lb < A1 → β * Rb * U.du C0 = U.du C1) :
    Optimal U β (per2 Y0 Y1) (fun _ => Rb) (fun _ => Lb) w (per2 C0 C1) (per2 A0 A1) := by
  have hpos : ∀ t, 0 < per2 C0 C1 t := fun t => by unfold per2; split_ifs <;> assumption
  have hL : ∀ t, Lb ≤ per2 A0 A1 t := fun t => by unfold per2; split_ifs <;> assumption
  have hstep : ∀ t, per2 C0 C1 (t + 1) + per2 A0 A1 (t + 1) =
      per2 Y0 Y1 (t + 1) + Rb * per2 A0 A1 t := by
    intro t
    simp only [per2_succ]
    unfold per2
    split_ifs <;> linarith
  have hf : Feasible (per2 Y0 Y1) (fun _ => Rb) (fun _ => Lb) w (per2 C0 C1) (per2 A0 A1) :=
    ⟨hpos, hL, by simp only [per2_zero]; linarith, fun t => (hstep t).le⟩
  refine hh_optimal_of_euler U h0 hf (by simp only [per2_zero]; linarith) hstep
    (fun t => ?_) (fun t => ?_) ?_ (hasSum_disc_per2 U h0 h1 C0 C1).summable
  · simp only [per2_succ]; unfold per2; split_ifs <;> assumption
  · simp only [per2_succ]; unfold per2; split_ifs <;> assumption
  · refine tvc_of_bounded h0 h1 (K := |U.du C0 * (A0 - Lb)| + |U.du C1 * (A1 - Lb)|)
      fun t => ?_
    unfold per2
    split_ifs
    · linarith [abs_nonneg (U.du C1 * (A1 - Lb))]
    · linarith [abs_nonneg (U.du C0 * (A0 - Lb))]

/-- LS, (28.4.4), p. 1178: `β - u'(c₀)/u'(1 - c₀) = 0` has exactly one root in `(0, 1)`, and
"because `β < 1`, it follows that `c₀ ∈ (.5, 1)`". -/
theorem eq_28_4_4 (h0 : 0 < β) (h1 : β < 1) :
    ∃ c₀, (1 / 2 < c₀ ∧ c₀ < 1 ∧ β - U.du c₀ / U.du (1 - c₀) = 0) ∧
      ∀ c, 0 < c → c < 1 → β - U.du c / U.du (1 - c) = 0 → c = c₀ := by
  obtain ⟨c₀, hc0, hc1, hc⟩ := U.exists_root (κ := β) h0 one_pos
  have hd : ∀ c, c < 1 → 0 < U.du (1 - c) := fun c hc => U.du_pos _ (by linarith)
  have key : ∀ c, c < 1 → (β - U.du c / U.du (1 - c) = 0 ↔ U.du c = β * U.du (1 - c)) := by
    intro c hc
    have := (hd c hc).ne'
    constructor <;> intro h
    · field_simp at h; linarith
    · rw [h]; field_simp; ring
  refine ⟨c₀, ⟨by linarith [U.root_gt_half h1 hc0 hc1 hc], hc1, (key c₀ hc1).2 hc⟩,
    fun c hc0' hc1' h => U.root_unique h0 hc0' hc1' hc0 hc1 ((key c hc1').1 h) hc⟩

/-- LS, (28.4.5), p. 1178: the odd agent's time-0 budget `pc₀ + M/N = p` gives
`p = M/(N(1 - c₀))`. -/
theorem eq_28_4_5 {p c₀ MN : ℝ} (hc : c₀ < 1) (h : p * c₀ + MN = p * 1) : p = MN / (1 - c₀) := by
  have : 1 - c₀ ≠ 0 := by linarith
  field_simp
  linarith

/-- LS, Definition 3, p. 1178: a competitive equilibrium of the monetary economy: positive
(finite) price levels, optimal plans for both types given initial money holdings, and market
clearing for goods and money (`MN = M/N`). -/
def Definition3 (U : Utility) (β MN : ℝ) (p co ce mo me : ℕ → ℝ) (moi mei : ℝ) : Prop :=
  (∀ t, 0 < p t) ∧ NominalOptimal U β p yo (fun _ => 0) 1 moi co mo ∧
    NominalOptimal U β p ye (fun _ => 0) 1 mei ce me ∧ (∀ t, co t + ce t = 1) ∧
    (∀ t, mo t + me t = MN) ∧ moi + mei = MN

/-- Real income of a household receiving no transfers. -/
theorem real_income_zero (p y : ℕ → ℝ) : (fun t => y t + (fun _ => (0 : ℝ)) t / p t) = y := by
  funext t; simp

/-- The real return on money at a constant price level is one. -/
theorem real_return_const {p : ℝ} (hp : 0 < p) :
    (fun t : ℕ => (1 : ℝ) * (fun _ => p) t / (fun _ => p) (t + 1)) = fun _ => 1 := by
  funext t; field_simp

/-- LS, (28.4.3)-(28.4.5), p. 1178: the stationary allocation
`c^o = (c₀, 1 - c₀, ...)`, `c^e = (1 - c₀, c₀, ...)` with `c₀` the root of (28.4.4), the constant
price level `p = M/(N(1 - c₀))` and money held by whoever has just received goods is a
competitive equilibrium (Definition 3). -/
theorem definition_3_equilibrium (h0 : 0 < β) (h1 : β < 1) {c₀ MN : ℝ} (hc0 : 0 < c₀)
    (hc1 : c₀ < 1) (hc : U.du c₀ = β * U.du (1 - c₀)) (hMN : 0 < MN) :
    Definition3 U β MN (fun _ => MN / (1 - c₀)) (per2 c₀ (1 - c₀)) (per2 (1 - c₀) c₀)
      (per2 MN 0) (per2 0 MN) 0 MN := by
  have hc1' : 0 < 1 - c₀ := by linarith
  have hp : 0 < MN / (1 - c₀) := div_pos hMN hc1'
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  have hβ2 : β * (β * U.du (1 - c₀)) ≤ U.du (1 - c₀) := by nlinarith
  refine ⟨fun _ => hp, ?_, ?_, fun t => ?_, fun t => ?_, by ring⟩
  · rw [nominalOptimal_iff U (fun _ => hp), real_income_zero, real_return_const hp]
    have : (fun t => per2 MN 0 t / (MN / (1 - c₀))) = per2 (1 - c₀) 0 := by
      funext t; unfold per2; split_ifs
      · field_simp
      · simp
    rw [this, show (1 : ℝ) * 0 / (MN / (1 - c₀)) = 0 by ring]
    exact per2_optimal U h0.le h1 hc0 hc1' hc1'.le le_rfl (by ring) (by ring) (by ring)
      (by nlinarith) (fun _ => by linarith) (by nlinarith) (fun h => absurd h (lt_irrefl 0))
  · rw [nominalOptimal_iff U (fun _ => hp), real_income_zero, real_return_const hp]
    have : (fun t => per2 0 MN t / (MN / (1 - c₀))) = per2 0 (1 - c₀) := by
      funext t; unfold per2; split_ifs
      · simp
      · field_simp
    rw [this, show (1 : ℝ) * MN / (MN / (1 - c₀)) = 1 - c₀ by field_simp]
    exact per2_optimal U h0.le h1 hc1' hc0 le_rfl hc1'.le (by ring) (by ring) (by ring)
      (by nlinarith) (fun h => absurd h (lt_irrefl 0)) (by nlinarith) (fun _ => by linarith)
  · unfold per2; split_ifs <;> ring
  · unfold per2; split_ifs <;> ring

/-- LS, (28.4.3)-(28.4.5), p. 1178 (necessity): in any competitive equilibrium of the form
(28.4.3) with a constant price level `p` in which the odd agents hold money at `t = 0`, `c₀`
solves (28.4.4), the even agents hold no money at `t = 0`, and `p = M/(N(1 - c₀))`. -/
theorem definition_3_necessary (h0 : 0 < β) (h1 : β < 1) {c₀ MN p : ℝ} {mo me : ℕ → ℝ}
    (hE : Definition3 U β MN (fun _ => p) (per2 c₀ (1 - c₀)) (per2 (1 - c₀) c₀) mo me 0 MN)
    (hmo : 0 < mo 0) :
    U.du c₀ = β * U.du (1 - c₀) ∧ me 0 = 0 ∧ p = MN / (1 - c₀) := by
  obtain ⟨hp, ho, he, -, hm, -⟩ := hE
  have hp0 := hp 0
  have ho' := (nominalOptimal_iff U hp).1 ho
  have he' := (nominalOptimal_iff U hp).1 he
  have hc0 : 0 < c₀ := by simpa using ho.1.1 0
  have hc1 : 0 < 1 - c₀ := by simpa using he.1.1 0
  have eo := hh_euler_eq_of_optimal U h0 ho' 0 (by simpa using div_pos hmo hp0)
  have hR : (1 : ℝ) * p / p = 1 := by field_simp
  simp only [hR, mul_one, per2_zero, zero_add, per2_succ] at eo
  have euler : U.du c₀ = β * U.du (1 - c₀) := eo.symm
  have hme : me 0 = 0 := by
    rcases (he.1.2.1 0).lt_or_eq with h | h
    · have ee := hh_euler_eq_of_optimal U h0 he' 0 (by simpa using div_pos h hp0)
      simp only [hR, mul_one, per2_zero, zero_add, per2_succ] at ee
      have hu' := U.du_pos (1 - c₀) hc1
      have hb : β * β < 1 := by nlinarith
      rw [euler] at ee
      nlinarith [mul_pos (sub_pos.2 hb) hu']
    · exact h.symm
  refine ⟨euler, hme, ?_⟩
  have b1 := ho.1.2.2.1
  have b2 := he.1.2.2.1
  have hmo0 : mo 0 = MN := by linarith [hm 0]
  simp only [per2_zero, yo, ye, mul_zero, mul_one, add_zero, zero_add] at b1 b2
  rw [hme] at b2
  have : p * (1 - c₀) = MN := by linarith
  have hne : 1 - c₀ ≠ 0 := hc1.ne'
  field_simp
  linarith

/-- LS, Figure 28.4.1, p. 1179: at the stationary equilibrium the indifference curve through `X`
has slope `-u'(c₀)/(βu'(1 - c₀)) = -1`, and through `Y` slope `-u'(1 - c₀)/(βu'(c₀)) = -1/β²`. -/
theorem fig_28_4_1_slopes (h0 : 0 < β) {c₀ : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β * U.du (1 - c₀)) :
    -U.du c₀ / (β * U.du (1 - c₀)) = -1 ∧ -U.du (1 - c₀) / (β * U.du c₀) = -1 / β ^ 2 := by
  have hu := (U.du_pos _ (by linarith : (0 : ℝ) < 1 - c₀)).ne'
  have := (U.du_pos _ hc0).ne'
  constructor
  · rw [hc]; field_simp
  · rw [hc]; field_simp

/-- A period-two profile `(A, B, A, B, ...)` with `A ≠ B` is strictly worse than the constant
`(A + βB)/(1 + β)`: `(u(A) + βu(B))/(1 - β²) < u((A + βB)/(1 + β))/(1 - β)`. -/
theorem periodic_dominated (h0 : 0 < β) (h1 : β < 1) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAB : A ≠ B) : (U.u A + β * U.u B) / (1 - β ^ 2) < U.u ((A + β * B) / (1 + β)) / (1 - β) := by
  have hj := U.jensen_two h0 hA hB hAB
  have hb1 : 0 < 1 - β := by linarith
  have hb2 : 1 - β ^ 2 = (1 - β) * (1 + β) := by ring
  rw [hb2, div_lt_div_iff₀ (by positivity) hb1]
  nlinarith

/-- LS, p. 1178: "this equilibrium allocation is not Pareto optimal": the constant allocation
`x = (c₀ + β(1 - c₀))/(1 + β)` for odd agents and `1 - x` for even agents is feasible and gives
both types strictly higher utility than the stationary monetary allocation. -/
theorem monetary_not_pareto (h0 : 0 < β) (h1 : β < 1) {c₀ : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β * U.du (1 - c₀)) :
    (U.u c₀ + β * U.u (1 - c₀)) / (1 - β ^ 2) <
        U.u ((c₀ + β * (1 - c₀)) / (1 + β)) / (1 - β) ∧
      (U.u (1 - c₀) + β * U.u c₀) / (1 - β ^ 2) <
        U.u (1 - (c₀ + β * (1 - c₀)) / (1 + β)) / (1 - β) := by
  have hhalf := U.root_gt_half h1 hc0 hc1 hc
  have hne : c₀ ≠ 1 - c₀ := by intro h; linarith
  have e : 1 - (c₀ + β * (1 - c₀)) / (1 + β) = ((1 - c₀) + β * c₀) / (1 + β) := by
    field_simp; ring
  refine ⟨periodic_dominated U h0 h1 hc0 (by linarith) hne, ?_⟩
  rw [e]
  exact periodic_dominated U h0 h1 (by linarith) hc0 (Ne.symm hne)

/-- The endowment of a good at trading post `n`: one unit at even posts for east-heading agents
(LS, §28.5, p. 1180). -/
noncomputable def eastEndowment (n : ℤ) : ℝ := if Even n then 1 else 0

/-- One unit at odd posts for west-heading agents (LS, §28.5, p. 1180). -/
noncomputable def westEndowment (n : ℤ) : ℝ := if Even n then 0 else 1

/-- LS, §28.5, pp. 1180-1181: an east-heading agent who starts at an even post (type `o`) is at
post `n₀ + t` at `t` and receives the odd agents' endowment `1, 0, 1, 0, ...`; one who starts at
an odd post (type `e`) receives `0, 1, 0, 1, ...`. -/
theorem turnpike_endowment_east (n₀ : ℤ) (t : ℕ) :
    eastEndowment (n₀ + t) = if Even n₀ then yo t else ye t := by
  unfold eastEndowment yo ye per2
  rcases Int.even_or_odd n₀ with h | h <;> rcases Nat.even_or_odd t with ht | ht
  · simp [h, ht, h.add (Int.even_coe_nat t |>.2 ht)]
  · have : ¬ Even (n₀ + t) := Int.not_even_iff_odd.2 (h.add_odd (by exact_mod_cast ht))
    simp [h, Nat.not_even_iff_odd.2 ht, this]
  · have : ¬ Even (n₀ + t) := Int.not_even_iff_odd.2 (h.add_even (by exact_mod_cast ht))
    simp [Int.not_even_iff_odd.2 h, ht, this]
  · have : Even (n₀ + t) := h.add_odd (by exact_mod_cast ht)
    simp [Int.not_even_iff_odd.2 h, Nat.not_even_iff_odd.2 ht, this]

/-- LS, §28.5, pp. 1180-1181: a west-heading agent who starts at an odd post (type `o`) is at
post `n₀ - t` at `t` and receives `1, 0, 1, 0, ...`; one who starts at an even post (type `e`)
receives `0, 1, 0, 1, ...`. -/
theorem turnpike_endowment_west (n₀ : ℤ) (t : ℕ) :
    westEndowment (n₀ - t) = if Even n₀ then ye t else yo t := by
  unfold westEndowment yo ye per2
  rcases Int.even_or_odd n₀ with h | h <;> rcases Nat.even_or_odd t with ht | ht
  · simp [h, ht, h.sub (Int.even_coe_nat t |>.2 ht)]
  · have : ¬ Even (n₀ - t) := Int.not_even_iff_odd.2 (h.sub_odd (by exact_mod_cast ht))
    simp [h, Nat.not_even_iff_odd.2 ht, this]
  · have : ¬ Even (n₀ - t) := Int.not_even_iff_odd.2 (h.sub_even (by exact_mod_cast ht))
    simp [Int.not_even_iff_odd.2 h, ht, this]
  · have : Even (n₀ - t) := h.sub_odd (by exact_mod_cast ht)
    simp [Int.not_even_iff_odd.2 h, Nat.not_even_iff_odd.2 ht, this]

/-- LS, §28.5, pp. 1180-1181: an east-heading agent (at `n₁ + t`) and a west-heading agent (at
`n₂ - t`) who share a trading post at date `t` share no trading post at any other date, so an
IOU between them can never be collected. -/
theorem turnpike_never_meet_again {n₁ n₂ : ℤ} {t t' : ℕ} (hmeet : n₁ + t = n₂ - t)
    (hagain : n₁ + t' = n₂ - t') : t' = t := by
  have : (2 : ℤ) * t' = 2 * t := by linarith
  exact_mod_cast (mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) this)

end LS.CreditCurrency

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Friedman rule

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §28.6, pp. 1182-1185.

The currency stock follows `M_t = (1 + τ)M_{t-1}` through lump-sum transfers `τM_{t-1}/(2N)` to
every household. Write `MN = M_{-1}/N`.

* `eq_28_6_1`: the quantity-theory guess `M_t/p_t = k` gives `p_t = (1 + τ)p_{t-1}`.
* `eq_28_6_2_exists`: (28.6.2) `u'(c₀) = (β/(1 + τ))u'(1 - c₀)` has a unique root;
  `friedman_p0`: `(1 - c₀)p₀ = (M_{-1}/N)(1 + τ/2)`.
* `eq_28_6_3_iff`: given (28.6.2), the even agent's condition (28.6.3) holds iff
  `(u'(c₀)/u'(1 - c₀))² ≤ 1` iff `c₀ ≥ .5` iff `1 + τ ≥ β`.
* `friedman_equilibrium`: for every `1 + τ ≥ β` the periodic allocation with `p_t = (1+τ)^tp₀`
  is a competitive equilibrium; `friedman_necessary`: conversely an equilibrium of this form
  with odd agents holding money forces (28.6.2) and `1 + τ ≥ β` (this is Exercise 28.5).
* Welfare (§28.6.1): the closed forms of `U^o(c₀)`, `U^e(c₀)` (`welfare_hasSum_odd`,
  `welfare_hasSum_even`), their derivatives and strict concavity (`welfare_deriv_odd`,
  `welfare_deriv_even`, `welfare_strictConcave_odd`, `welfare_strictConcave_even`); the odd
  agents' optimum is (28.6.4), the zero-inflation equilibrium (`welfare_odd_max`); the even
  agents' unconstrained optimum lies below `.5` and on `[.5, 1)` they prefer the smallest `c₀`
  (`welfare_even_max_lt_half`, `welfare_even_decreasing`); both types prefer zero inflation to any
  positive inflation (`prefer_zero_inflation`); `Ū = (u(c₀) + u(1 - c₀))/(2(1 - β))` is
  maximised uniquely at `c₀ = .5` (`welfare_veil`, `welfare_veil_max`), which is the Friedman rule
  `1 + τ = β` (`friedman_rule`).
* Figure 28.6.1: every stationary monetary allocation other than Friedman's rule is
  Pareto-dominated (`fig_28_6_1_inside`) and Friedman's rule is Pareto optimal
  (`fig_28_6_1_friedman_optimal`).
-/

open Filter Topology

namespace LS.CreditCurrency

variable (U : Utility) {β : ℝ}

/-- LS, (28.6.1), p. 1182: if `M_t = (1 + τ)M_{t-1}` and `M_t/p_t = k ≠ 0` for all `t`, then
`p_t = (1 + τ)p_{t-1}`. -/
theorem eq_28_6_1 {τ k : ℝ} {M p : ℕ → ℝ} (hk : k ≠ 0) (hp : ∀ t, 0 < p t)
    (hM : ∀ t, M (t + 1) = (1 + τ) * M t) (hq : ∀ t, M t / p t = k) (t : ℕ) :
    p (t + 1) = (1 + τ) * p t := by
  have h1 := hq (t + 1)
  have h2 := hq t
  have a := (hp t).ne'
  have b := (hp (t + 1)).ne'
  rw [div_eq_iff b] at h1
  rw [div_eq_iff a] at h2
  rw [hM t, h2] at h1
  have : k * ((1 + τ) * p t - p (t + 1)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hk
  · linarith

/-- LS, (28.6.2), p. 1182: for `1 + τ > 0` the equation `1/(1 + τ) - u'(c₀)/(βu'(1 - c₀)) = 0`,
i.e. `u'(c₀) = (β/(1 + τ))u'(1 - c₀)`, has a unique root in `(0, 1)`. -/
theorem eq_28_6_2_exists (h0 : 0 < β) {τ : ℝ} (hτ : 0 < 1 + τ) :
    ∃ c₀, (0 < c₀ ∧ c₀ < 1 ∧ U.du c₀ = β / (1 + τ) * U.du (1 - c₀)) ∧
      ∀ c, 0 < c → c < 1 → U.du c = β / (1 + τ) * U.du (1 - c) → c = c₀ := by
  obtain ⟨c₀, hc0, hc1, hc⟩ := U.exists_root (κ := β / (1 + τ)) (div_pos h0 hτ) one_pos
  exact ⟨c₀, ⟨hc0, hc1, hc⟩, fun c h1 h2 h => U.root_unique (div_pos h0 hτ) h1 h2 hc0 hc1 h hc⟩

/-- LS, p. 1182: the odd agent's time-0 budget `p₀c₀ + M₀/N = p₀ + τM_{-1}/(2N)` with
`M₀ = (1 + τ)M_{-1}` gives `(1 - c₀)p₀ = (M_{-1}/N)(1 + τ/2)`. -/
theorem friedman_p0 {τ p₀ c₀ MN : ℝ} (h : p₀ * c₀ + (1 + τ) * MN = p₀ * 1 + τ * MN / 2) :
    (1 - c₀) * p₀ = MN * (1 + τ / 2) := by linarith

/-- LS, (28.6.3), p. 1183: given (28.6.2), the even agent's condition
`1/(1 + τ) ≤ u'(1 - c₀)/(βu'(c₀))` holds iff `(u'(c₀)/u'(1 - c₀))² ≤ 1`, iff `c₀ ≥ .5`, iff
`1 + τ ≥ β`. -/
theorem eq_28_6_3_iff (h0 : 0 < β) {τ c₀ : ℝ} (hτ : 0 < 1 + τ) (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β / (1 + τ) * U.du (1 - c₀)) :
    (1 / (1 + τ) ≤ U.du (1 - c₀) / (β * U.du c₀) ↔ (U.du c₀ / U.du (1 - c₀)) ^ 2 ≤ 1) ∧
      ((U.du c₀ / U.du (1 - c₀)) ^ 2 ≤ 1 ↔ 1 / 2 ≤ c₀) ∧ (1 / 2 ≤ c₀ ↔ β ≤ 1 + τ) := by
  have ha : 0 < U.du c₀ := U.du_pos _ hc0
  have hb : 0 < U.du (1 - c₀) := U.du_pos _ (by linarith)
  have hab : U.du c₀ / U.du (1 - c₀) = β / (1 + τ) := by rw [hc]; field_simp
  have hL : 1 / (1 + τ) ≤ U.du (1 - c₀) / (β * U.du c₀) ↔ β ≤ 1 + τ := by
    rw [div_le_div_iff₀ hτ (by positivity), hc]
    have e : 1 * (β * (β / (1 + τ) * U.du (1 - c₀))) =
        (β ^ 2 / (1 + τ) ^ 2) * (U.du (1 - c₀) * (1 + τ)) := by field_simp
    rw [e, mul_le_iff_le_one_left (by positivity), div_le_one (by positivity),
      sq_le_sq₀ h0.le hτ.le]
  have hR : (U.du c₀ / U.du (1 - c₀)) ^ 2 ≤ 1 ↔ β ≤ 1 + τ := by
    rw [hab, div_pow, div_le_one (by positivity), sq_le_sq₀ h0.le hτ.le]
  have hH : 1 / 2 ≤ c₀ ↔ β ≤ 1 + τ := by
    constructor
    · intro h
      by_contra h'
      have hk : 1 < β / (1 + τ) := by rw [lt_div_iff₀ hτ]; linarith
      have := U.root_lt_half hk hc1 hc
      linarith
    · intro h
      rcases h.lt_or_eq with h | h
      · have hk : β / (1 + τ) < 1 := by rw [div_lt_one hτ]; exact h
        linarith [U.root_gt_half hk hc0 hc1 hc]
      · have : U.du c₀ = 1 * U.du (1 - c₀) := by rw [hc, h, div_self hτ.ne']
        linarith [U.root_eq_half hc0 hc1 this]
  exact ⟨hL.trans hR.symm, hR.trans hH.symm, hH⟩

/-- The nominal transfer to each household at `t`: `τM_{t-1}/(2N) = τ(1 + τ)^t MN/2`. -/
noncomputable def friedmanTransfer (τ MN : ℝ) (t : ℕ) : ℝ := τ * (1 + τ) ^ t * MN / 2

/-- A competitive equilibrium with money growth `1 + τ` and lump-sum transfers (LS, §28.6,
p. 1182; Definition 3 with the government budget `M_t = (1 + τ)M_{t-1}`). -/
def FriedmanEqm (U : Utility) (β τ MN : ℝ) (p co ce mo me : ℕ → ℝ) (moi mei : ℝ) : Prop :=
  (∀ t, 0 < p t) ∧ NominalOptimal U β p yo (friedmanTransfer τ MN) 1 moi co mo ∧
    NominalOptimal U β p ye (friedmanTransfer τ MN) 1 mei ce me ∧ (∀ t, co t + ce t = 1) ∧
    (∀ t, mo t + me t = (1 + τ) ^ (t + 1) * MN) ∧ moi + mei = MN

/-- LS, (28.6.1)-(28.6.3), pp. 1182-1183: for any `τ` with `1 + τ ≥ β`, the periodic allocation
(28.4.3) with `c₀` the root of (28.6.2), `p_t = (1 + τ)^tp₀`, `(1 - c₀)p₀ = MN(1 + τ/2)` and all
money held by whoever has just received goods is a competitive equilibrium. -/
theorem friedman_equilibrium (h0 : 0 < β) (h1 : β < 1) {τ c₀ MN : ℝ} (hτ : β ≤ 1 + τ)
    (hc0 : 0 < c₀) (hc1 : c₀ < 1) (hc : U.du c₀ = β / (1 + τ) * U.du (1 - c₀)) (hMN : 0 < MN) :
    FriedmanEqm U β τ MN (fun t => (1 + τ) ^ t * (MN * (1 + τ / 2) / (1 - c₀)))
      (per2 c₀ (1 - c₀)) (per2 (1 - c₀) c₀)
      (fun t => per2 1 0 t * ((1 + τ) ^ (t + 1) * MN))
      (fun t => per2 0 1 t * ((1 + τ) ^ (t + 1) * MN)) 0 MN := by
  have hτ0 : 0 < 1 + τ := by linarith
  have hc1' : 0 < 1 - c₀ := by linarith
  have hh : 0 < 1 + τ / 2 := by linarith
  set p₀ := MN * (1 + τ / 2) / (1 - c₀) with hp₀
  have hp0 : 0 < p₀ := by positivity
  have hp : ∀ t, 0 < (1 + τ) ^ t * p₀ := fun t => by positivity
  set k := (1 + τ) * MN / p₀ with hk
  set s := τ * MN / (2 * p₀) with hs
  have h2τ : (2 : ℝ) + τ ≠ 0 := by linarith
  have hks : k - s = 1 - c₀ := by
    rw [hk, hs, hp₀]; field_simp; ring
  have hks2 : s + k / (1 + τ) = 1 - c₀ := by
    rw [← hks, hk, hs]; field_simp; ring
  have hinc : ∀ (Y0 Y1 : ℝ), (fun t => per2 Y0 Y1 t + friedmanTransfer τ MN t /
      ((1 + τ) ^ t * p₀)) = per2 (Y0 + s) (Y1 + s) := by
    intro Y0 Y1; funext t
    have : friedmanTransfer τ MN t / ((1 + τ) ^ t * p₀) = s := by
      unfold friedmanTransfer; rw [hs]; have := (pow_pos hτ0 t).ne'; field_simp
    rw [this]; unfold per2; split_ifs <;> rfl
  have hret : (fun t : ℕ => (1 : ℝ) * ((1 + τ) ^ t * p₀) / ((1 + τ) ^ (t + 1) * p₀)) =
      fun _ => 1 / (1 + τ) := by
    funext t; rw [pow_succ]; have := (pow_pos hτ0 t).ne'; field_simp
  have hhold : ∀ (A B : ℝ), (fun t => per2 A B t * ((1 + τ) ^ (t + 1) * MN) /
      ((1 + τ) ^ t * p₀)) = per2 (A * k) (B * k) := by
    intro A B; funext t; rw [hk, pow_succ]; have := (pow_pos hτ0 t).ne'
    unfold per2; split_ifs <;> field_simp
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  have half := ((eq_28_6_3_iff U h0 hτ0 hc0 hc1 hc).2.2).2 hτ
  have hle : U.du c₀ ≤ U.du (1 - c₀) := U.du_le (by linarith) (by linarith)
  have e0 : β * (1 / (1 + τ)) * U.du (1 - c₀) = U.du c₀ := by rw [hc]; ring
  have e1 : β * (1 / (1 + τ)) * U.du c₀ ≤ U.du (1 - c₀) := by
    have : β / (1 + τ) ≤ 1 := by rw [div_le_one hτ0]; exact hτ
    have h2 : β * (1 / (1 + τ)) * U.du c₀ ≤ U.du c₀ := by
      rw [← div_eq_mul_one_div]; nlinarith
    linarith
  have hkpos : 0 < k := by positivity
  have hks3 : s + 1 / (1 + τ) * k = 1 - c₀ := by rw [← hks2]; ring
  refine ⟨hp, ?_, ?_, fun t => ?_, fun t => ?_, by ring⟩
  · unfold yo
    rw [nominalOptimal_iff U hp, hinc, hret, hhold]
    simp only [one_mul, zero_mul, mul_zero, zero_div]
    exact per2_optimal U h0.le h1 hc0 hc1' hkpos.le le_rfl (by linarith) (by linarith)
      (by linarith [hks3]) e0.le (fun _ => e0) e1 (fun h => absurd h (lt_irrefl 0))
  · unfold ye
    rw [nominalOptimal_iff U hp, hinc, hret, hhold]
    simp only [one_mul, zero_mul, pow_zero]
    exact per2_optimal U h0.le h1 hc1' hc0 le_rfl hkpos.le
      (by rw [← hks2, hk]; field_simp; ring) (by linarith) (by linarith [hks3]) e1
      (fun h => absurd h (lt_irrefl 0)) e0.le (fun _ => e0)
  · unfold per2; split_ifs <;> ring
  · dsimp only; unfold per2; split_ifs <;> ring

/-- LS, (28.6.2)-(28.6.3), p. 1183, and Exercise 28.5, p. 1202 (necessity): in any equilibrium
of the form (28.4.3) with `p_t = (1 + τ)^tp₀` in which odd agents hold money at `t = 0`, `c₀`
solves (28.6.2), `c₀ ≥ .5`, and `1 + τ ≥ β`. -/
theorem friedman_necessary (h0 : 0 < β) {τ c₀ MN p₀ : ℝ} (hτ : 0 < 1 + τ)
    {mo me : ℕ → ℝ}
    (hE : FriedmanEqm U β τ MN (fun t => (1 + τ) ^ t * p₀) (per2 c₀ (1 - c₀))
      (per2 (1 - c₀) c₀) mo me 0 MN) (hmo : 0 < mo 0) :
    U.du c₀ = β / (1 + τ) * U.du (1 - c₀) ∧ 1 / 2 ≤ c₀ ∧ β ≤ 1 + τ := by
  obtain ⟨hp, ho, he, -⟩ := hE
  have hp0 : 0 < p₀ := by simpa using hp 0
  have ho' := (nominalOptimal_iff U hp).1 ho
  have he' := (nominalOptimal_iff U hp).1 he
  have hc0 : 0 < c₀ := by simpa using ho.1.1 0
  have hc1 : 0 < 1 - c₀ := by simpa using he.1.1 0
  have hR : (1 : ℝ) * ((1 + τ) ^ 0 * p₀) / ((1 + τ) ^ (0 + 1) * p₀) = 1 / (1 + τ) := by
    rw [zero_add, pow_one, pow_zero]; field_simp
  have eo := hh_euler_eq_of_optimal U h0 ho' 0 (by simpa using div_pos hmo hp0)
  have ee := hh_euler_le_of_optimal U h0 he' 0
  simp only [hR, per2_zero, per2_succ] at eo ee
  have hroot : U.du c₀ = β / (1 + τ) * U.du (1 - c₀) := by rw [← eo]; ring
  have h3 : 1 / (1 + τ) ≤ U.du (1 - c₀) / (β * U.du c₀) := by
    have := U.du_pos c₀ hc0
    rw [div_le_div_iff₀ hτ (by positivity)]
    have e2 := mul_le_mul_of_nonneg_right ee hτ.le
    have e3 : β * (1 / (1 + τ)) * U.du c₀ * (1 + τ) = β * U.du c₀ := by field_simp
    linarith
  have hiff := eq_28_6_3_iff U h0 hτ hc0 (by linarith) hroot
  have half := hiff.2.1.1 (hiff.1.1 h3)
  exact ⟨hroot, half, hiff.2.2.1 half⟩

/-- LS, §28.6.1, p. 1183: the odd agents' utility over allocations (28.4.3) is
`U^o(c₀) = (u(c₀) + βu(1 - c₀))/(1 - β²)`. -/
theorem welfare_hasSum_odd (h0 : 0 ≤ β) (h1 : β < 1) (c₀ : ℝ) :
    HasSum (disc U β (per2 c₀ (1 - c₀))) ((U.u c₀ + β * U.u (1 - c₀)) / (1 - β ^ 2)) :=
  hasSum_disc_per2 U h0 h1 _ _

/-- LS, §28.6.1, p. 1183: `U^e(c₀) = (u(1 - c₀) + βu(c₀))/(1 - β²)`. -/
theorem welfare_hasSum_even (h0 : 0 ≤ β) (h1 : β < 1) (c₀ : ℝ) :
    HasSum (disc U β (per2 (1 - c₀) c₀)) ((U.u (1 - c₀) + β * U.u c₀) / (1 - β ^ 2)) :=
  hasSum_disc_per2 U h0 h1 _ _

/-- LS, §28.6.1, p. 1183: `U^o′(c₀) = (u'(c₀) - βu'(1 - c₀))/(1 - β²)`. -/
theorem welfare_deriv_odd {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    HasDerivAt (fun x => (U.u x + β * U.u (1 - x)) / (1 - β ^ 2))
      ((U.du c - β * U.du (1 - c)) / (1 - β ^ 2)) c := by
  have h1 := U.hasDeriv c hc0
  have h2 := (U.hasDeriv (1 - c) (by linarith)).comp c ((hasDerivAt_id c).const_sub 1)
  have := (h1.add (h2.const_mul β)).div_const (1 - β ^ 2)
  convert this using 1
  · funext x; simp only [Function.comp_def, Pi.add_apply]
  · ring

/-- LS, §28.6.1, p. 1183: `U^e′(c₀) = (-u'(1 - c₀) + βu'(c₀))/(1 - β²)`. -/
theorem welfare_deriv_even {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    HasDerivAt (fun x => (U.u (1 - x) + β * U.u x) / (1 - β ^ 2))
      ((-U.du (1 - c) + β * U.du c) / (1 - β ^ 2)) c := by
  have h1 := U.hasDeriv c hc0
  have h2 := (U.hasDeriv (1 - c) (by linarith)).comp c ((hasDerivAt_id c).const_sub 1)
  have := (h2.add (h1.const_mul β)).div_const (1 - β ^ 2)
  convert this using 1
  · funext x; simp only [Function.comp_def, Pi.add_apply]
  · ring

/-- LS, §28.6.1, p. 1183: `U^o` is strictly concave on `(0, 1)`. -/
theorem welfare_strictConcave_odd (h0 : 0 ≤ β) (h1 : β < 1) :
    StrictConcaveOn ℝ (Set.Ioo 0 1) (fun x => (U.u x + β * U.u (1 - x)) / (1 - β ^ 2)) := by
  have hb : 0 < 1 - β ^ 2 := by nlinarith
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo 0 1)
    (fun x hx => (welfare_deriv_odd U hx.1 hx.2).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]
  intro x hx y hy hxy
  rw [(welfare_deriv_odd U hx.1 hx.2).deriv, (welfare_deriv_odd U hy.1 hy.2).deriv]
  have a1 := U.du_lt hx.1 hxy
  have a2 := U.du_le (by linarith [hy.2] : (0 : ℝ) < 1 - y) (by linarith : 1 - y ≤ 1 - x)
  rw [div_lt_div_iff_of_pos_right hb]
  nlinarith

/-- LS, §28.6.1, p. 1183: `U^e` is strictly concave on `(0, 1)`. -/
theorem welfare_strictConcave_even (h0 : 0 ≤ β) (h1 : β < 1) :
    StrictConcaveOn ℝ (Set.Ioo 0 1) (fun x => (U.u (1 - x) + β * U.u x) / (1 - β ^ 2)) := by
  have hb : 0 < 1 - β ^ 2 := by nlinarith
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo 0 1)
    (fun x hx => (welfare_deriv_even U hx.1 hx.2).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]
  intro x hx y hy hxy
  rw [(welfare_deriv_even U hx.1 hx.2).deriv, (welfare_deriv_even U hy.1 hy.2).deriv]
  have a1 := U.du_le hx.1 hxy.le
  have a2 := U.du_lt (by linarith [hy.2] : (0 : ℝ) < 1 - y) (by linarith : 1 - y < 1 - x)
  rw [div_lt_div_iff_of_pos_right hb]
  nlinarith

/-- LS, (28.6.4), pp. 1183-1184: the odd agents' preferred `c₀` is the root of
`u'(c₀)/(βu'(1 - c₀)) = 1`, the zero-inflation equilibrium: every other `c ∈ (0,1)` gives
strictly lower `U^o`. -/
theorem welfare_odd_max (h0 : 0 ≤ β) (h1 : β < 1) {cs c : ℝ} (hs0 : 0 < cs) (hs1 : cs < 1)
    (hs : U.du cs = β * U.du (1 - cs)) (hc0 : 0 < c) (hc1 : c < 1) (hne : c ≠ cs) :
    (U.u c + β * U.u (1 - c)) / (1 - β ^ 2) < (U.u cs + β * U.u (1 - cs)) / (1 - β ^ 2) := by
  have hb : 0 < 1 - β ^ 2 := by nlinarith
  rw [div_lt_div_iff_of_pos_right hb]
  have t1 := U.tangent_strict hs0 hc0 (Ne.symm hne)
  have t2 := U.tangent (by linarith : (0 : ℝ) < 1 - cs) (by linarith : (0 : ℝ) < 1 - c)
  have t3 := mul_le_mul_of_nonneg_left t2 h0
  have e : β * (U.du (1 - cs) * (1 - c - (1 - cs))) = U.du cs * (cs - c) := by rw [hs]; ring
  have e2 : β * (U.u (1 - cs) + U.du (1 - cs) * (1 - c - (1 - cs))) =
      β * U.u (1 - cs) + U.du cs * (cs - c) := by rw [mul_add, e]
  linarith

/-- LS, p. 1184: the even agents' preferred allocation, `U^e′(c₀) = 0`, has `c₀ < .5`. -/
theorem welfare_even_max_lt_half (h1 : β < 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hd : -U.du (1 - c) + β * U.du c = 0) : c < 1 / 2 := by
  have e : U.du (1 - c) = β * U.du (1 - (1 - c)) := by rw [sub_sub_cancel]; linarith
  have := U.root_gt_half h1 (by linarith) (by linarith) e
  linarith

/-- LS, p. 1184: on `[.5, 1)` the even agents' utility is strictly decreasing, so their
preferred stationary monetary equilibrium is the one with the smallest permissible `c₀ = .5`. -/
theorem welfare_even_decreasing (h0 : 0 < β) (h1 : β < 1) {c c' : ℝ} (hc : 1 / 2 ≤ c)
    (hcc : c < c') (hc1 : c' < 1) :
    (U.u (1 - c') + β * U.u c') / (1 - β ^ 2) < (U.u (1 - c) + β * U.u c) / (1 - β ^ 2) := by
  have hb : 0 < 1 - β ^ 2 := by nlinarith
  rw [div_lt_div_iff_of_pos_right hb]
  have t1 := U.tangent (by linarith : (0 : ℝ) < 1 - c) (by linarith : (0 : ℝ) < 1 - c')
  have t2 := U.tangent (by linarith : (0 : ℝ) < c) (by linarith : (0 : ℝ) < c')
  have hle : U.du c ≤ U.du (1 - c) := U.du_le (by linarith) (by linarith)
  have hu := U.du_pos c (by linarith)
  have key : (c' - c) * (β * U.du c - U.du (1 - c)) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by nlinarith)
  nlinarith

/-- LS, p. 1184: "all agents, both odd and even, ... prefer no inflation to positive inflation":
if `c₀(0)` and `c₀(τ)` are the roots of (28.6.2) at `τ = 0` and at some `τ > 0`, then both
`U^o` and `U^e` are strictly higher at `c₀(0)`. -/
theorem prefer_zero_inflation (h0 : 0 < β) (h1 : β < 1) {τ cz ct : ℝ} (hτ : 0 < τ)
    (hz0 : 0 < cz) (hz1 : cz < 1) (hz : U.du cz = β / (1 + 0) * U.du (1 - cz))
    (ht0 : 0 < ct) (ht1 : ct < 1) (ht : U.du ct = β / (1 + τ) * U.du (1 - ct)) :
    cz < ct ∧ (U.u ct + β * U.u (1 - ct)) / (1 - β ^ 2) <
        (U.u cz + β * U.u (1 - cz)) / (1 - β ^ 2) ∧
      (U.u (1 - ct) + β * U.u ct) / (1 - β ^ 2) <
        (U.u (1 - cz) + β * U.u cz) / (1 - β ^ 2) := by
  have hlt : β / (1 + τ) < β / (1 + 0) := by
    apply div_lt_div_of_pos_left h0 (by norm_num) (by linarith)
  have hczt : cz < ct := U.root_anti (div_pos h0 (by linarith)) hlt ht0 ht1 hz1 ht hz
  have hz' : U.du cz = β * U.du (1 - cz) := by rw [hz]; ring
  have hhalf : 1 / 2 < cz := U.root_gt_half (κ := β) h1 hz0 hz1 hz'
  exact ⟨hczt, welfare_odd_max U h0.le h1 hz0 hz1 hz' ht0 ht1 (ne_of_gt hczt),
    welfare_even_decreasing U h0 h1 hhalf.le hczt ht1⟩

/-- LS, p. 1184: under the veil of ignorance `Ū(c₀) = U^o(c₀)/2 + U^e(c₀)/2
= (u(c₀) + u(1 - c₀))/(2(1 - β))`. -/
theorem welfare_veil (h0 : 0 ≤ β) (h1 : β < 1) (c : ℝ) :
    (1 / 2) * ((U.u c + β * U.u (1 - c)) / (1 - β ^ 2)) +
        (1 / 2) * ((U.u (1 - c) + β * U.u c) / (1 - β ^ 2)) =
      (U.u c + U.u (1 - c)) / (2 * (1 - β)) := by
  have hb : (1 : ℝ) - β ≠ 0 := by linarith
  have hb' : (1 : ℝ) + β ≠ 0 := by linarith
  have h2 : (1 : ℝ) - β ^ 2 = (1 - β) * (1 + β) := by ring
  rw [h2]
  field_simp
  ring

/-- LS, p. 1184: the ex ante preferred allocation `Ū′(c₀) = 0` is `c₀ = .5`: every other
`c ∈ (0, 1)` gives strictly lower `Ū`. -/
theorem welfare_veil_max (h1 : β < 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hne : c ≠ 1 / 2) :
    (U.u c + U.u (1 - c)) / (2 * (1 - β)) < (U.u (1 / 2) + U.u (1 - 1 / 2)) / (2 * (1 - β)) := by
  have hb : 0 < 2 * (1 - β) := by linarith
  rw [div_lt_div_iff_of_pos_right hb]
  have t1 := U.tangent_strict (by norm_num : (0 : ℝ) < 1 / 2) hc0 (Ne.symm hne)
  have t2 := U.tangent (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (0 : ℝ) < 1 - c)
  norm_num at t1 t2 ⊢
  linarith

/-- LS, p. 1184: the ex ante optimum `c₀ = .5` is supported iff `1 + τ = β`, and then
`p_t/p_{t+1} = 1/(1 + τ) = u'(c^o_t)/(βu'(c^o_{t+1})) = u'(c^e_t)/(βu'(c^e_{t+1})) = 1/β`:
the real return on money equals the common marginal rate of substitution and the net nominal
interest rate is zero (Friedman's rule). -/
theorem friedman_rule (h0 : 0 < β) {τ : ℝ} (hτ : 0 < 1 + τ) :
    (U.du (1 / 2) = β / (1 + τ) * U.du (1 - 1 / 2) ↔ 1 + τ = β) ∧
      (1 + τ = β → 1 / (1 + τ) = U.du (1 / 2) / (β * U.du (1 / 2)) ∧
        U.du (1 / 2) / (β * U.du (1 / 2)) = 1 / β ∧ β⁻¹ * (1 + τ) = 1) := by
  have hu := U.du_pos (1 / 2) (by norm_num)
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [e]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ⟨?_, ?_, ?_⟩⟩
  · have h2 : (β / (1 + τ) - 1) * U.du (1 / 2) = 0 := by rw [sub_mul, ← h]; ring
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have : β / (1 + τ) = 1 := by linarith
      rw [div_eq_one_iff_eq hτ.ne'] at this
      exact this.symm
    · exact absurd h3 hu.ne'
  · rw [h, div_self h0.ne', one_mul]
  · rw [h]; field_simp
  · field_simp
  · rw [h]; field_simp

/-- LS, Figure 28.6.1, p. 1185: except for Friedman's rule (`c₀ = .5`), every stationary monetary
allocation lies inside the utility possibility frontier: a constant allocation makes both types
strictly better off. -/
theorem fig_28_6_1_inside (h0 : 0 < β) (h1 : β < 1) {c₀ : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hne : c₀ ≠ 1 / 2) :
    (U.u c₀ + β * U.u (1 - c₀)) / (1 - β ^ 2) <
        U.u ((c₀ + β * (1 - c₀)) / (1 + β)) / (1 - β) ∧
      (U.u (1 - c₀) + β * U.u c₀) / (1 - β ^ 2) <
        U.u (1 - (c₀ + β * (1 - c₀)) / (1 + β)) / (1 - β) := by
  have hne' : c₀ ≠ 1 - c₀ := by intro h; exact hne (by linarith)
  have e : 1 - (c₀ + β * (1 - c₀)) / (1 + β) = ((1 - c₀) + β * c₀) / (1 + β) := by
    have : (1 : ℝ) + β ≠ 0 := by linarith
    field_simp; ring
  refine ⟨periodic_dominated U h0 h1 hc0 (by linarith) hne', ?_⟩
  rw [e]
  exact periodic_dominated U h0 h1 (by linarith) hc0 (Ne.symm hne')

/-- LS, Figure 28.6.1, p. 1185: Friedman's rule allocation `c^o = c^e = .5` is Pareto optimal (it
is the Pareto optimum with weight `θ = .5`). -/
theorem fig_28_6_1_friedman_optimal (h0 : 0 ≤ β) (h1 : β < 1) {co ce : ℕ → ℝ}
    (hf : ParetoFeasible co ce) (hso : Summable (disc U β co)) (hse : Summable (disc U β ce))
    (ho : U.u (1 / 2) / (1 - β) ≤ ∑' t, disc U β co t)
    (he : U.u (1 - 1 / 2) / (1 - β) ≤ ∑' t, disc U β ce t) :
    ∑' t, disc U β co t = U.u (1 / 2) / (1 - β) ∧
      ∑' t, disc U β ce t = U.u (1 - 1 / 2) / (1 - β) :=
  pareto_optimal_const U h0 h1 (θ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hf hso hse ho he

end LS.CreditCurrency

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Inflationary finance and legal restrictions

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §28.7-28.8,
pp. 1185-1192.

The government prints money to buy `g = G/N` goods per period: `M_t - M_{t-1} = p_tG`.

* `eq_28_7_2`: real balances `m̃_t = M_t/(Np_t)` obey `m̃_t = R_{t-1}m̃_{t-1} + g`.
* `definition_4_equilibrium`: given `(c₀, R)` solving (28.7.4) and (28.7.5), the periodic
  allocation (28.7.3), `p_t = p₀R^{-t}` with `p₀ = M_{-1}/(N(1 - c₀ - g))` and `M_t/N = (1-c₀)p_t`
  is a competitive equilibrium (**Definition 4**); `eq_28_7_5`, `eq_28_7_6`, `inflation_p0`.
* `eq_28_7_7`: for power utility, (28.7.6) holds iff `m₀ = m̃(R) = x/(1 + x)` with
  `x = (βR^{1-δ})^{1/δ}`; `eq_28_7_8_of_root`: a root of (28.7.8) `m̃(R)(1 - R) = g` gives an
  equilibrium pair `(c₀, R)`.
* **Correction** (`money_demand_strictMono`, `money_demand_const`, `money_demand_strictAnti`,
  `money_demand_slope_misprint`): the demand for real balances is strictly increasing in `R` for
  `δ < 1`, constant for `δ = 1` and strictly decreasing for `δ > 1`, the reverse of the two slope
  statements on p. 1188. Figure 28.7.3 (labelled `δ = 2`) shows a curve rising from about `.1`;
  `fig_28_7_3_check` proves that at `R = .1` demand exceeds `.75` for `δ = 2` but is below `.1`
  for `δ = 1/2`.
* Revenue `m̃(R)(1 - R)`: for `δ ≥ 1` it is strictly decreasing, so (28.7.8) has at most one
  root (`revenue_unique`); for `δ > 1` there is exactly one root for every `g ∈ (0, 1)`
  (`revenue_exists_gt_one`), and for `δ = 1` the root is `R = 1 - g(1 + β)/β`
  (`revenue_root_log`). For `δ < 1` revenue vanishes as `R → 0` and at `R = 1` (a Laffer curve),
  so every `g` below the revenue at some `R̂` has two roots (`laffer_two_roots`).
* §28.8: the marginal rates of substitution are `R` and `1/(β²R) > 1` (`legal_mrs_odd`,
  `legal_mrs_even`); lowering `c₀` slightly while keeping the revenue `g` makes both types
  strictly better off (`legal_pareto_improvement`), and the new allocation is the minimum-saving
  scheme `F = 1 - c₀'` at the higher return `R' = (1 - c₀' - g)/(1 - c₀')`
  (`legal_scheme_return`). The budget line is `c₁ = R(1 - c₀)`; the printed `c₁ = (1 - R)c₀`
  does not pass through the endowment point `(1, 0)` (`legal_budget_line_misprint`).
-/

open Filter Topology

namespace LS.CreditCurrency

variable (U : Utility) {β : ℝ}

/-- LS, (28.7.2), p. 1186: dividing the government budget `M_t - M_{t-1} = p_tG` by `Np_t` gives
`m̃_t = R_{t-1}m̃_{t-1} + g` with `m̃_t = M_t/(Np_t)` and `R_{t-1} = p_{t-1}/p_t`. -/
theorem eq_28_7_2 {Mt Mt1 pt pt1 g : ℝ} (hp : 0 < pt) (hp1 : 0 < pt1)
    (h : Mt - Mt1 = pt * g) : Mt / pt = pt1 / pt * (Mt1 / pt1) + g := by
  field_simp
  linarith

/-- LS, Definition 4, p. 1186 (per `N`): price levels, money supplies `MN_t = M_t/N` with
`M_{-1}/N = MNi`, optimal plans, the government budget, and market clearing. -/
def Definition4 (U : Utility) (β g MNi : ℝ) (p MN co ce mo me : ℕ → ℝ) (moi mei : ℝ) : Prop :=
  (∀ t, 0 < p t) ∧ NominalOptimal U β p yo (fun _ => 0) 1 moi co mo ∧
    NominalOptimal U β p ye (fun _ => 0) 1 mei ce me ∧
    (MN 0 - MNi = p 0 * g ∧ ∀ t, MN (t + 1) - MN t = p (t + 1) * g) ∧
    (∀ t, co t + ce t + g = 1) ∧ (∀ t, mo t + me t = MN t) ∧ moi + mei = MNi

/-- LS, (28.7.5), p. 1186: `(1 - c₀)R = 1 - c₀ - g` iff `R = (1 - c₀ - g)/(1 - c₀)`. -/
theorem eq_28_7_5 {c₀ g R : ℝ} (hc : c₀ < 1) :
    (1 - c₀) * R = 1 - c₀ - g ↔ R = (1 - c₀ - g) / (1 - c₀) := by
  have : 1 - c₀ ≠ 0 := by linarith
  constructor <;> intro h
  · field_simp; linarith
  · rw [h]; field_simp

/-- LS, (28.7.6), p. 1187: with (28.7.5), (28.7.4) reads `βR = u'(1 - m₀)/u'(Rm₀)` where
`m₀ = 1 - c₀`. -/
theorem eq_28_7_6 {c₀ g R : ℝ} (hc : c₀ < 1) (h5 : R = (1 - c₀ - g) / (1 - c₀))
    (h4 : U.du c₀ = β * R * U.du (1 - c₀ - g)) (hpos : 0 < 1 - c₀ - g) :
    β * R = U.du (1 - (1 - c₀)) / U.du (R * (1 - c₀)) := by
  have hne : 1 - c₀ ≠ 0 := by linarith
  have e : R * (1 - c₀) = 1 - c₀ - g := by rw [h5]; field_simp
  rw [e, sub_sub_cancel, h4]
  have := (U.du_pos _ hpos).ne'
  field_simp

/-- LS, p. 1188: the time-0 government budget `m̃ - g = M_{-1}/(Np₀)` with `m̃ = 1 - c₀` gives
`p₀ = M_{-1}/(N(1 - c₀ - g))`. -/
theorem inflation_p0 {c₀ g MNi p₀ : ℝ} (hp : 0 < p₀) (hpos : 0 < 1 - c₀ - g)
    (h : (1 - c₀) - g = MNi / p₀) : p₀ = MNi / (1 - c₀ - g) := by
  field_simp
  rw [eq_div_iff hp.ne'] at h
  linarith

/-- LS, (28.7.3)-(28.7.5), pp. 1186-1188: if `0 < g`, `0 < c₀`, `c₀ + g < 1`,
`R = (1 - c₀ - g)/(1 - c₀)` and (28.7.4) `u'(c₀) = βRu'(1 - c₀ - g)`, then the periodic
allocation (28.7.3), the price levels `p_t = p₀/R^t` with `p₀ = M_{-1}/(N(1 - c₀ - g))`, the
money supply `M_t/N = (1 - c₀)p_t`, and money held by whoever has just received goods form a
competitive equilibrium (Definition 4). -/
theorem definition_4_equilibrium (h0 : 0 < β) (h1 : β < 1) {c₀ g R MNi : ℝ} (hg : 0 < g)
    (hc0 : 0 < c₀) (hcg : c₀ + g < 1) (h5 : R = (1 - c₀ - g) / (1 - c₀))
    (h4 : U.du c₀ = β * R * U.du (1 - c₀ - g)) (hMN : 0 < MNi) :
    Definition4 U β g MNi (fun t => MNi / (1 - c₀ - g) / R ^ t)
      (fun t => (1 - c₀) * (MNi / (1 - c₀ - g) / R ^ t)) (per2 c₀ (1 - c₀ - g))
      (per2 (1 - c₀ - g) c₀) (fun t => per2 1 0 t * ((1 - c₀) * (MNi / (1 - c₀ - g) / R ^ t)))
      (fun t => per2 0 1 t * ((1 - c₀) * (MNi / (1 - c₀ - g) / R ^ t))) 0 MNi := by
  have hc1 : 0 < 1 - c₀ := by linarith
  have hcg' : 0 < 1 - c₀ - g := by linarith
  have hR0 : 0 < R := by rw [h5]; positivity
  have hR1 : R < 1 := by rw [h5, div_lt_one hc1]; linarith
  have hRc : R * (1 - c₀) = 1 - c₀ - g := by rw [h5]; field_simp
  set p₀ := MNi / (1 - c₀ - g) with hp₀
  have hp0 : 0 < p₀ := by positivity
  have hp : ∀ t, 0 < p₀ / R ^ t := fun t => by positivity
  have hret : (fun t : ℕ => (1 : ℝ) * (p₀ / R ^ t) / (p₀ / R ^ (t + 1))) = fun _ => R := by
    funext t; rw [pow_succ]; have := (pow_pos hR0 t).ne'; field_simp
  have hhold : ∀ (A B : ℝ), (fun t => per2 A B t * ((1 - c₀) * (p₀ / R ^ t)) / (p₀ / R ^ t)) =
      per2 (A * (1 - c₀)) (B * (1 - c₀)) := by
    intro A B; funext t; have := (pow_pos hR0 t).ne'
    unfold per2; split_ifs <;> field_simp
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos _ hcg'
  have hβR : β * R < 1 := by nlinarith
  have e0 : β * R * U.du (1 - c₀ - g) = U.du c₀ := h4.symm
  have e1 : β * R * U.du c₀ ≤ U.du (1 - c₀ - g) := by
    rw [h4]
    have : β * R * (β * R) < 1 := by nlinarith
    nlinarith
  refine ⟨hp, ?_, ?_, ⟨?_, fun t => ?_⟩, fun t => ?_, fun t => ?_, by ring⟩
  · rw [nominalOptimal_iff U hp, real_income_zero, hret, hhold]
    simp only [one_mul, zero_mul, zero_div]
    unfold yo
    exact per2_optimal U h0.le h1 hc0 hcg' hc1.le le_rfl (by ring) (by ring) (by linarith)
      e0.le (fun _ => e0) e1 (fun h => absurd h (lt_irrefl 0))
  · rw [nominalOptimal_iff U hp, real_income_zero, hret, hhold]
    simp only [one_mul, zero_mul, pow_zero, div_one]
    unfold ye
    exact per2_optimal U h0.le h1 hcg' hc0 le_rfl hc1.le
      (by rw [hp₀]; field_simp; ring) (by linarith) (by ring) e1
      (fun h => absurd h (lt_irrefl 0)) e0.le (fun _ => e0)
  · dsimp only; rw [pow_zero, div_one, hp₀]; field_simp; ring
  · have := (pow_pos hR0 t).ne'
    have : (1 - c₀) * (p₀ / R ^ (t + 1)) - (1 - c₀) * (p₀ / R ^ t) =
        p₀ / R ^ (t + 1) * ((1 - c₀) * (1 - R)) := by rw [pow_succ]; field_simp
    rw [this, show (1 - c₀) * (1 - R) = g by linarith]
  · unfold per2; split_ifs <;> ring
  · dsimp only; unfold per2; split_ifs <;> ring

/-- The demand for real balances (28.7.7): `m̃(R) = x/(1 + x)` with `x = (βR^{1-δ})^{1/δ}`. -/
noncomputable def mtilde (β δ R : ℝ) : ℝ :=
  (β * R ^ (1 - δ)) ^ δ⁻¹ / (1 + (β * R ^ (1 - δ)) ^ δ⁻¹)

/-- `x(R) = (βR^{1-δ})^{1/δ} = β^{1/δ}R^{(1-δ)/δ}`. -/
theorem mtilde_x_eq {δ R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    (β * R ^ (1 - δ)) ^ δ⁻¹ = β ^ δ⁻¹ * R ^ ((1 - δ) * δ⁻¹) := by
  rw [Real.mul_rpow hβ.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]

/-- `x(R) = (βR)^{1/δ}/R`. -/
theorem mtilde_x_eq' {δ R : ℝ} (hβ : 0 < β) (hR : 0 < R) (hδ : δ ≠ 0) :
    (β * R ^ (1 - δ)) ^ δ⁻¹ = (β * R) ^ δ⁻¹ / R := by
  rw [mtilde_x_eq hβ hR, Real.mul_rpow hβ.le hR.le, mul_div_assoc]
  congr 1
  have : (1 - δ) * δ⁻¹ = δ⁻¹ - 1 := by field_simp
  rw [this, Real.rpow_sub_one hR.ne']

/-- LS, (28.7.7), p. 1187: with power utility `u'(c) = c^{-δ}`, the condition (28.7.6)
`βR = u'(1 - m₀)/u'(Rm₀)` holds iff `m₀ = m̃(R)`. -/
theorem eq_28_7_7 {δ R m : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hR : 0 < R) (hm0 : 0 < m)
    (hm1 : m < 1) : β * R = (1 - m) ^ (-δ) / (R * m) ^ (-δ) ↔ m = mtilde β δ R := by
  have h1m : 0 < 1 - m := by linarith
  set z := R * m / (1 - m) with hz
  have hz0 : 0 < z := by positivity
  have key : (1 - m) ^ (-δ) / (R * m) ^ (-δ) = z ^ δ := by
    rw [Real.rpow_neg h1m.le, Real.rpow_neg (by positivity), hz,
      Real.div_rpow (by positivity) h1m.le]
    have := (Real.rpow_pos_of_pos h1m δ).ne'
    have := (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < R * m) δ).ne'
    field_simp
  rw [key]
  unfold mtilde
  rw [mtilde_x_eq' hβ hR hδ.ne']
  have hX : 0 < (β * R) ^ δ⁻¹ / R := by positivity
  constructor
  · intro h
    have hz' : z = (β * R) ^ δ⁻¹ := by rw [h, Real.rpow_rpow_inv hz0.le hδ.ne']
    have hzR : z / R = m / (1 - m) := by rw [hz]; field_simp
    rw [← hz', hzR]
    field_simp
    ring
  · intro h
    have hmz : z = (β * R) ^ δ⁻¹ := by
      rw [hz, h]
      field_simp
      rw [add_sub_cancel_right, div_self hR.ne']
    rw [hmz, Real.rpow_inv_rpow (by positivity) hδ.ne']

/-- `x/(1 + x)` is strictly increasing on `[0, ∞)`. -/
theorem frac_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : a / (1 + a) < b / (1 + b) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Correction to p. 1188**: for `δ < 1` the demand for real balances is strictly increasing in
`R`. -/
theorem money_demand_strictMono {δ : ℝ} (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    StrictMonoOn (mtilde β δ) (Set.Ioi 0) := by
  intro R₁ h1 R₂ _ h12
  unfold mtilde
  have hR1 : 0 < R₁ := h1
  have a := Real.rpow_lt_rpow hR1.le h12 (by linarith : (0 : ℝ) < 1 - δ)
  have b : β * R₁ ^ (1 - δ) < β * R₂ ^ (1 - δ) := mul_lt_mul_of_pos_left a hβ
  have hp : 0 < R₁ ^ (1 - δ) := Real.rpow_pos_of_pos hR1 _
  have hpos : 0 < β * R₁ ^ (1 - δ) := mul_pos hβ hp
  have c := Real.rpow_lt_rpow hpos.le b (inv_pos.2 hδ0)
  exact frac_lt (Real.rpow_nonneg hpos.le _) c

/-- LS, p. 1188: for `δ = 1` the demand for real balances is the constant `β/(1 + β)`. -/
theorem money_demand_const (R : ℝ) : mtilde β 1 R = β / (1 + β) := by
  unfold mtilde
  simp

/-- **Correction to p. 1188**: for `δ > 1` the demand for real balances is strictly decreasing in
`R`. -/
theorem money_demand_strictAnti {δ : ℝ} (hβ : 0 < β) (hδ1 : 1 < δ) :
    StrictAntiOn (mtilde β δ) (Set.Ioi 0) := by
  intro R₁ h1 R₂ h2 h12
  unfold mtilde
  have a := Real.rpow_lt_rpow_of_neg (Set.mem_Ioi.1 h1) h12 (by linarith : 1 - δ < 0)
  have b : β * R₂ ^ (1 - δ) < β * R₁ ^ (1 - δ) := mul_lt_mul_of_pos_left a hβ
  have hpos : 0 < β * R₂ ^ (1 - δ) := by
    have := Real.rpow_pos_of_pos (Set.mem_Ioi.1 h2) (1 - δ); positivity
  have c := Real.rpow_lt_rpow hpos.le b (inv_pos.2 (by linarith : (0 : ℝ) < δ))
  exact frac_lt (Real.rpow_nonneg hpos.le _) c

/-- **Counterexample to the slope statements on p. 1188** ("for `δ ≥ 1`, the demand function
for currency slopes upward"; "the demand for real balances is downward sloping ... when
`δ < 1`"): at `δ = 2` demand falls from `R = 1/2` to `R = 1`, and at `δ = 1/2` it rises. -/
theorem money_demand_slope_misprint (hβ : 0 < β) :
    mtilde β 2 1 < mtilde β 2 (1 / 2) ∧ mtilde β (1 / 2) (1 / 2) < mtilde β (1 / 2) 1 :=
  ⟨money_demand_strictAnti hβ (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1) (by norm_num),
    money_demand_strictMono hβ (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1) (by norm_num)⟩

/-- **Figure 28.7.3** (p. 1189, labelled `β = .95`, `δ = 2`) plots demand rising from about `.1`
at `R = .1`. In fact at `R = .1` demand exceeds `.75` for `δ = 2` and is below `.1` for
`δ = 1/2`: the figure is drawn for `δ = 1/2`. -/
theorem fig_28_7_3_check :
    3 / 4 < mtilde (19 / 20) 2 (1 / 10) ∧ mtilde (19 / 20) (1 / 2) (1 / 10) < 1 / 10 := by
  constructor
  · unfold mtilde
    have e : (19 / 20 : ℝ) * (1 / 10) ^ ((1 : ℝ) - 2) = 19 / 2 := by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num
    rw [e]
    have h3 : (3 : ℝ) < (19 / 2) ^ (2 : ℝ)⁻¹ := by
      rw [show (3 : ℝ) = (9) ^ (2 : ℝ)⁻¹ by
        rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, Real.rpow_rpow_inv (by norm_num)
          (by norm_num)]]
      exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    rw [lt_div_iff₀ (by positivity)]
    linarith
  · unfold mtilde
    have e : ((19 / 20 : ℝ) * (1 / 10) ^ ((1 : ℝ) - 1 / 2)) ^ (1 / 2 : ℝ)⁻¹ =
        (19 / 20) ^ 2 * (1 / 10) := by
      rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, Real.rpow_two, mul_pow,
        ← Real.rpow_two ((1 / 10 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        show ((1 : ℝ) - 1 / 2) * 2 = 1 by norm_num, Real.rpow_one]
    rw [e]
    norm_num

/-- The revenue from the inflation tax, `m̃(R)(1 - R)` (LS, (28.7.8), p. 1187). -/
noncomputable def revenue (β δ R : ℝ) : ℝ := mtilde β δ R * (1 - R)

/-- `m̃(R) > 0`. -/
theorem mtilde_pos {δ R : ℝ} (hβ : 0 < β) (hR : 0 < R) : 0 < mtilde β δ R := by
  unfold mtilde
  have : 0 < β * R ^ (1 - δ) := by have := Real.rpow_pos_of_pos hR (1 - δ); positivity
  have := Real.rpow_pos_of_pos this δ⁻¹
  positivity

/-- `m̃(R) < 1`. -/
theorem mtilde_lt_one {δ R : ℝ} (hβ : 0 < β) (hR : 0 < R) : mtilde β δ R < 1 := by
  unfold mtilde
  have : 0 < β * R ^ (1 - δ) := by have := Real.rpow_pos_of_pos hR (1 - δ); positivity
  have := Real.rpow_pos_of_pos this δ⁻¹
  rw [div_lt_one (by positivity)]
  linarith

/-- LS, p. 1188: "there is a unique equilibrium for every `δ ≥ 1`": revenue is strictly decreasing
on `(0, 1)`, so (28.7.8) has at most one root there. -/
theorem revenue_unique {δ g R₁ R₂ : ℝ} (hβ : 0 < β) (hδ : 1 ≤ δ) (h1 : 0 < R₁) (h1' : R₁ < 1)
    (h2 : 0 < R₂) (h2' : R₂ < 1) (e1 : revenue β δ R₁ = g) (e2 : revenue β δ R₂ = g) :
    R₁ = R₂ := by
  have anti : ∀ a b, 0 < a → a < b → b < 1 → revenue β δ b < revenue β δ a := by
    intro a b ha hab hb
    have hm : mtilde β δ b ≤ mtilde β δ a := by
      rcases hδ.lt_or_eq with h | h
      · exact (money_demand_strictAnti hβ h ha (lt_trans ha hab : 0 < b) hab).le
      · rw [← h, money_demand_const, money_demand_const]
    have hpa := mtilde_pos (δ := δ) hβ ha
    have hpb := mtilde_pos (δ := δ) hβ (lt_trans ha hab)
    unfold revenue
    nlinarith
  rcases lt_trichotomy R₁ R₂ with h | h | h
  · linarith [anti R₁ R₂ h1 h h2']
  · exact h
  · linarith [anti R₂ R₁ h2 h h1']

/-- LS, (28.7.8) with `δ = 1`: the unique stationary equilibrium has `R = 1 - g(1 + β)/β`. -/
theorem revenue_root_log {g R : ℝ} (hβ : 0 < β) :
    revenue β 1 R = g ↔ R = 1 - g * (1 + β) / β := by
  unfold revenue
  rw [money_demand_const]
  have : (1 : ℝ) + β ≠ 0 := by linarith
  constructor <;> intro h
  · field_simp at h ⊢; linarith
  · rw [h]; field_simp; ring

/-- `m̃` is continuous on `(0, ∞)`. -/
theorem mtilde_continuousOn {δ : ℝ} (hβ : 0 < β) : ContinuousOn (mtilde β δ) (Set.Ioi 0) := by
  intro R hR
  have hR' : 0 < R := hR
  have hx : ContinuousAt (fun R => (β * R ^ (1 - δ)) ^ δ⁻¹) R := by
    have hpos : β * R ^ (1 - δ) ≠ 0 := by
      have := Real.rpow_pos_of_pos hR' (1 - δ); positivity
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const R (1 - δ)
      (Or.inl hR'.ne'))).rpow_const (Or.inl hpos)
  have hx0 : 0 ≤ (β * R ^ (1 - δ)) ^ δ⁻¹ := Real.rpow_nonneg (by
    have := Real.rpow_pos_of_pos hR' (1 - δ); positivity) _
  exact (hx.div (continuousAt_const.add hx)
    (add_pos_of_pos_of_nonneg one_pos hx0).ne').continuousWithinAt

/-- Revenue is continuous on `(0, ∞)`. -/
theorem revenue_continuousOn {δ : ℝ} (hβ : 0 < β) : ContinuousOn (revenue β δ) (Set.Ioi 0) :=
  (mtilde_continuousOn hβ).mul (continuousOn_const.sub continuousOn_id)

/-- For `δ > 1`, revenue tends to `1` as `R → 0`. -/
theorem revenue_tendsto_gt_one {δ : ℝ} (hβ : 0 < β) (hδ : 1 < δ) :
    Tendsto (revenue β δ) (𝓝[>] 0) (𝓝 1) := by
  have he : (1 - δ) * δ⁻¹ < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (inv_pos.2 (by linarith))
  have hx : Tendsto (fun R => (β * R ^ (1 - δ)) ^ δ⁻¹) (𝓝[>] 0) atTop := by
    have := (tendsto_rpow_neg_nhdsGT_zero he).const_mul_atTop (Real.rpow_pos_of_pos hβ δ⁻¹)
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with R hR
    exact (mtilde_x_eq hβ hR).symm
  have hf : Tendsto (fun x : ℝ => x / (1 + x)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => 1 - (1 + x)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
        tendsto_id))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    field_simp
    ring
  have h2 : Tendsto (fun R : ℝ => 1 - R) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun R : ℝ => 1 - R) (𝓝 0) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := (hf.comp hx).mul h2
  rw [mul_one] at this
  exact this

/-- LS, p. 1188 (existence for `δ > 1`): for every `g ∈ (0, 1)` there is exactly one `R ∈ (0,1)`
solving (28.7.8). -/
theorem revenue_exists_gt_one {δ g : ℝ} (hβ : 0 < β) (hδ : 1 < δ) (hg0 : 0 < g) (hg1 : g < 1) :
    ∃ R, 0 < R ∧ R < 1 ∧ revenue β δ R = g ∧
      ∀ R', 0 < R' → R' < 1 → revenue β δ R' = g → R' = R := by
  have hev : ∀ᶠ R in 𝓝[>] (0 : ℝ), g < revenue β δ R ∧ R ∈ Set.Ioo 0 1 :=
    ((revenue_tendsto_gt_one hβ hδ).eventually (lt_mem_nhds hg1)).and (Ioo_mem_nhdsGT one_pos)
  obtain ⟨R₀, hR₀, hR₀'⟩ := hev.exists
  have hcont : ContinuousOn (revenue β δ) (Set.Icc R₀ 1) :=
    (revenue_continuousOn hβ).mono fun x hx => Set.mem_Ioi.2 (lt_of_lt_of_le hR₀'.1 hx.1)
  have h1 : revenue β δ 1 = 0 := by unfold revenue; ring
  obtain ⟨R, hR, hRg⟩ := intermediate_value_Icc' hR₀'.2.le hcont ⟨by linarith, hR₀.le⟩
  have hR1 : R < 1 := by
    rcases hR.2.lt_or_eq with h | h
    · exact h
    · rw [h, h1] at hRg; linarith
  exact ⟨R, lt_of_lt_of_le hR₀'.1 hR.1, hR1, hRg, fun R' h1' h2' e =>
    revenue_unique hβ hδ.le h1' h2' (lt_of_lt_of_le hR₀'.1 hR.1) hR1 e hRg⟩

/-- For `δ < 1`, revenue tends to `0` as `R → 0`. -/
theorem revenue_tendsto_lt_one {δ : ℝ} (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (revenue β δ) (𝓝[>] 0) (𝓝 0) := by
  have he : 0 < (1 - δ) * δ⁻¹ := mul_pos (by linarith) (inv_pos.2 hδ0)
  have hx : Tendsto (fun R => (β * R ^ (1 - δ)) ^ δ⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => R ^ ((1 - δ) * δ⁻¹)) (𝓝 0) (𝓝 (0 ^ ((1 - δ) * δ⁻¹))) :=
      Real.continuousAt_rpow_const 0 _ (Or.inr he.le)
    rw [Real.zero_rpow he.ne'] at h1
    have h2 : Tendsto (fun R : ℝ => β ^ δ⁻¹ * R ^ ((1 - δ) * δ⁻¹)) (𝓝[>] 0)
        (𝓝 (β ^ δ⁻¹ * 0)) := (h1.const_mul _).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with R hR
    exact (mtilde_x_eq hβ hR).symm
  have hf : Tendsto (fun x : ℝ => x / (1 + x)) (𝓝 0) (𝓝 0) := by
    have : ContinuousAt (fun x : ℝ => x / (1 + x)) 0 :=
      continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
    simpa using this.tendsto
  have h2 : Tendsto (fun R : ℝ => 1 - R) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun R : ℝ => 1 - R) (𝓝 0) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := (hf.comp hx).mul h2
  rw [zero_mul] at this
  exact this

/-- LS, p. 1188 (Figure 28.7.2): for `δ < 1` there is a Laffer curve: revenue vanishes as `R → 0`
and at `R = 1`, so any deficit `g` below the revenue at some `R̂ ∈ (0, 1)` is financed by two
distinct stationary rates of return `R₁ < R̂ < R₂`. -/
theorem laffer_two_roots {δ g Rh : ℝ} (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hg : 0 < g)
    (hR0 : 0 < Rh) (hR1 : Rh < 1) (hgR : g < revenue β δ Rh) :
    ∃ R₁ R₂, 0 < R₁ ∧ R₁ < Rh ∧ Rh < R₂ ∧ R₂ < 1 ∧ revenue β δ R₁ = g ∧
      revenue β δ R₂ = g := by
  have hev : ∀ᶠ R in 𝓝[>] (0 : ℝ), revenue β δ R < g ∧ R ∈ Set.Ioo 0 Rh :=
    ((revenue_tendsto_lt_one hβ hδ0 hδ1).eventually (gt_mem_nhds hg)).and (Ioo_mem_nhdsGT hR0)
  obtain ⟨R₀, hR₀, hR₀'⟩ := hev.exists
  have hc1 : ContinuousOn (revenue β δ) (Set.Icc R₀ Rh) :=
    (revenue_continuousOn hβ).mono fun x hx => Set.mem_Ioi.2 (lt_of_lt_of_le hR₀'.1 hx.1)
  have hc2 : ContinuousOn (revenue β δ) (Set.Icc Rh 1) :=
    (revenue_continuousOn hβ).mono fun x hx => Set.mem_Ioi.2 (lt_of_lt_of_le hR0 hx.1)
  have h1 : revenue β δ 1 = 0 := by unfold revenue; ring
  obtain ⟨R₁, hR₁, e1⟩ := intermediate_value_Icc hR₀'.2.le hc1 ⟨hR₀.le, hgR.le⟩
  obtain ⟨R₂, hR₂, e2⟩ := intermediate_value_Icc' hR1.le hc2 ⟨by linarith, hgR.le⟩
  refine ⟨R₁, R₂, lt_of_lt_of_le hR₀'.1 hR₁.1, ?_, ?_, ?_, e1, e2⟩
  · rcases hR₁.2.lt_or_eq with h | h
    · exact h
    · rw [h] at e1; linarith
  · rcases hR₂.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at e2; linarith
  · rcases hR₂.2.lt_or_eq with h | h
    · exact h
    · rw [h, h1] at e2; linarith

/-- LS, (28.7.4)-(28.7.8), p. 1187: with power utility, a root `R > 0` of (28.7.8) gives
`c₀ = 1 - m̃(R)` satisfying (28.7.5) and (28.7.4) in the form `c₀^{-δ} = βR(1 - c₀ - g)^{-δ}`. -/
theorem eq_28_7_8_of_root {δ g R : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hR0 : 0 < R)
    (hroot : revenue β δ R = g) :
    R = (1 - (1 - mtilde β δ R) - g) / (1 - (1 - mtilde β δ R)) ∧
      (1 - mtilde β δ R) ^ (-δ) = β * R * (1 - (1 - mtilde β δ R) - g) ^ (-δ) := by
  have hm0 := mtilde_pos (δ := δ) hβ hR0
  have hm1 := mtilde_lt_one (δ := δ) hβ hR0
  set m := mtilde β δ R with hm
  have hg : 1 - (1 - m) - g = R * m := by unfold revenue at hroot; rw [← hm] at hroot; linarith
  refine ⟨?_, ?_⟩
  · rw [hg, sub_sub_cancel]; field_simp
  · rw [hg]
    have h7 := (eq_28_7_7 hβ hδ hR0 hm0 hm1).2 rfl
    have := (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < R * m) (-δ)).ne'
    rw [h7]
    field_simp

/-- LS, (28.7.7)-(28.7.8) and Definition 4, pp. 1186-1188: with power utility (`δ ≠ 1`), every
root `R ∈ (0, 1)` of `m̃(R)(1 - R) = g` with `g > 0` gives a competitive equilibrium with
`c₀ = 1 - m̃(R)`. -/
theorem power_definition_4 {δ g R MNi : ℝ} (hδ : 0 < δ) (hδ1 : δ ≠ 1) (h0 : 0 < β)
    (h1 : β < 1) (hg : 0 < g) (hR0 : 0 < R) (hroot : revenue β δ R = g) (hMN : 0 < MNi) :
    Definition4 (powerUtility δ hδ hδ1) β g MNi
      (fun t => MNi / (1 - (1 - mtilde β δ R) - g) / R ^ t)
      (fun t => (1 - (1 - mtilde β δ R)) * (MNi / (1 - (1 - mtilde β δ R) - g) / R ^ t))
      (per2 (1 - mtilde β δ R) (1 - (1 - mtilde β δ R) - g))
      (per2 (1 - (1 - mtilde β δ R) - g) (1 - mtilde β δ R))
      (fun t => per2 1 0 t * ((1 - (1 - mtilde β δ R)) *
        (MNi / (1 - (1 - mtilde β δ R) - g) / R ^ t)))
      (fun t => per2 0 1 t * ((1 - (1 - mtilde β δ R)) *
        (MNi / (1 - (1 - mtilde β δ R) - g) / R ^ t))) 0 MNi := by
  have hm0 := mtilde_pos (δ := δ) h0 hR0
  have hm1 := mtilde_lt_one (δ := δ) h0 hR0
  obtain ⟨h5, h4⟩ := eq_28_7_8_of_root (g := g) h0 hδ hR0 hroot
  have hgm : g < mtilde β δ R := by
    unfold revenue at hroot; nlinarith
  exact definition_4_equilibrium (powerUtility δ hδ hδ1) h0 h1 hg (by linarith) (by linarith)
    h5 h4 hMN

/-- LS, p. 1190: the odd agents' marginal rate of substitution in the equilibrium with
inflationary finance is `u'(c₀)/(βu'(1 - c₀ - g)) = R`. -/
theorem legal_mrs_odd {c₀ g R : ℝ} (h0 : 0 < β) (hpos : 0 < 1 - c₀ - g)
    (h4 : U.du c₀ = β * R * U.du (1 - c₀ - g)) :
    U.du c₀ / (β * U.du (1 - c₀ - g)) = R := by
  have := (U.du_pos _ hpos).ne'
  rw [h4]
  field_simp

/-- LS, p. 1191: the even agents' marginal rate of substitution is
`u'(1 - c₀ - g)/(βu'(c₀)) = 1/(β²R) > 1` (because `R < 1`). -/
theorem legal_mrs_even {c₀ g R : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hpos : 0 < 1 - c₀ - g) (hR0 : 0 < R) (hR1 : R < 1)
    (h4 : U.du c₀ = β * R * U.du (1 - c₀ - g)) :
    U.du (1 - c₀ - g) / (β * U.du c₀) = 1 / (β ^ 2 * R) ∧ 1 < 1 / (β ^ 2 * R) := by
  have := (U.du_pos _ hpos).ne'
  refine ⟨?_, ?_⟩
  · rw [h4]; field_simp
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith

/-- The utilities of the periodic allocation (28.7.3) as functions of `c`. -/
noncomputable def legalUo (U : Utility) (β g c : ℝ) : ℝ := U.u c + β * U.u (1 - c - g)

/-- The even agents' two-period utility index. -/
noncomputable def legalUe (U : Utility) (β g c : ℝ) : ℝ := U.u (1 - c - g) + β * U.u c

/-- LS, §28.8, pp. 1189-1192: in the equilibrium with inflationary finance (`g > 0`, so `R < 1`),
there is `c₀' < c₀` such that the periodic allocation `(c₀', 1 - c₀' - g)`, which raises the
same revenue `g`, gives both odd and even agents strictly higher utility. -/
theorem legal_pareto_improvement (h0 : 0 < β) (h1 : β < 1) {c₀ g R : ℝ} (hc0 : 0 < c₀)
    (hpos : 0 < 1 - c₀ - g) (hR0 : 0 < R) (hR1 : R < 1)
    (h4 : U.du c₀ = β * R * U.du (1 - c₀ - g)) :
    ∃ c₀', 0 < c₀' ∧ c₀' < c₀ ∧ legalUo U β g c₀ < legalUo U β g c₀' ∧
      legalUe U β g c₀ < legalUe U β g c₀' := by
  have hu := U.du_pos _ hpos
  have hu0 := U.du_pos _ hc0
  have hdo : HasDerivAt (legalUo U β g) (U.du c₀ - β * U.du (1 - c₀ - g)) c₀ := by
    have a := U.hasDeriv c₀ hc0
    have b := (U.hasDeriv (1 - c₀ - g) hpos).comp c₀
      (((hasDerivAt_id c₀).const_sub 1).sub_const g)
    have := a.add (b.const_mul β)
    unfold legalUo
    convert this using 1
    · funext x; simp
    · ring
  have hde : HasDerivAt (legalUe U β g) (-U.du (1 - c₀ - g) + β * U.du c₀) c₀ := by
    have a := U.hasDeriv c₀ hc0
    have b := (U.hasDeriv (1 - c₀ - g) hpos).comp c₀
      (((hasDerivAt_id c₀).const_sub 1).sub_const g)
    have := b.add (a.const_mul β)
    unfold legalUe
    convert this using 1
    · funext x; simp [Function.comp_def]
    · ring
  have dneg1 : U.du c₀ - β * U.du (1 - c₀ - g) < 0 := by rw [h4]; nlinarith
  have dneg2 : -U.du (1 - c₀ - g) + β * U.du c₀ < 0 := by
    rw [h4]
    have : β * (β * R) < 1 := by nlinarith
    nlinarith
  have e1 := hdo.tendsto_slope_zero_left.eventually (gt_mem_nhds dneg1)
  have e2 := hde.tendsto_slope_zero_left.eventually (gt_mem_nhds dneg2)
  have e3 : ∀ᶠ ε in 𝓝[<] (0 : ℝ), ε ∈ Set.Ioo (-c₀) 0 := Ioo_mem_nhdsLT (by linarith)
  obtain ⟨ε, ⟨h5, h6⟩, h7⟩ := (e1.and e2 |>.and e3).exists
  simp only [smul_eq_mul] at h5 h6
  have hε : ε < 0 := h7.2
  refine ⟨c₀ + ε, by linarith [h7.1], by linarith, ?_, ?_⟩
  · have := (mul_neg_iff.1 h5)
    rcases this with h | h
    · exact absurd h.1 (not_lt.2 (inv_nonpos.2 hε.le))
    · linarith [h.2]
  · have := (mul_neg_iff.1 h6)
    rcases this with h | h
    · exact absurd h.1 (not_lt.2 (inv_nonpos.2 hε.le))
    · linarith [h.2]

/-- LS, pp. 1190-1192: the improving allocation is implemented by a minimum saving `F = 1 - c₀'`
at the return `R' = (1 - c₀' - g)/(1 - c₀')`, which exceeds `R`; the odd agent's point
`(1 - F, R'F)` lies on the post-government feasibility line `c_t + c_{t+1} = 1 - g`. -/
theorem legal_scheme_return {c₀ c₀' g : ℝ} (hg : 0 < g) (hc : c₀' < c₀)
    (hpos : 0 < 1 - c₀ - g) :
    (1 - c₀ - g) / (1 - c₀) < (1 - c₀' - g) / (1 - c₀') ∧
      (1 - (1 - c₀')) + (1 - c₀' - g) / (1 - c₀') * (1 - c₀') = 1 - g := by
  have h1 : 0 < 1 - c₀ := by linarith
  have h2 : 0 < 1 - c₀' := by linarith
  constructor
  · rw [div_lt_div_iff₀ h1 h2]; nlinarith
  · field_simp; ring

/-- LS, p. 1192 (misprint): the budget line through the endowment point `(1, 0)` is
`c₁ = R(1 - c₀)`; the printed `c₁ = (1 - R)c₀` misses `(1, 0)` whenever `R ≠ 1`. -/
theorem legal_budget_line_misprint {R : ℝ} (hR : R ≠ 1) :
    R * (1 - 1) = 0 ∧ (1 - R) * 1 ≠ 0 := by
  refine ⟨by ring, ?_⟩
  rw [mul_one]
  exact sub_ne_zero.2 (Ne.symm hR)

end LS.CreditCurrency

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A two-money model and exchange-rate indeterminacy

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §28.9, pp. 1193-1195.

Two governments issue currencies, `M_{it} - M_{i,t-1} = p_{it}G_{it}` (28.9.1); households may
hold both. All money quantities are per `N`.

* `eq_28_9_2`: if some household holds both currencies every period, the two first-order
  conditions at equality force a constant exchange rate `p_{1t} = ep_{2t}` (28.9.2).
* `twoFeasible_iff`, `twoOptimal_iff`: the two-currency budgets are a two-asset problem in real
  balances `m_{jt}/p_{jt}` with returns `p_{jt}/p_{j,t+1}`; with a constant exchange rate the
  returns coincide and (Household) the problem aggregates into one asset, world real balances.
* `eq_28_9_3`: adding the time-0 government budgets gives
  `(M_{1,-1} + eM_{2,-1})/(Np_{10}) = 1 - c₀ - g` when world real balances are `1 - c₀`.
* `definition_5_equilibrium`: for **every** exchange rate `e > 0`, the allocation (28.7.3) with
  `(c₀, R)` solving (28.7.4)-(28.7.5) (`g = g₁ + g₂`), `p_{1t} = p_{10}/R^t`, `p_{2t} = p_{1t}/e`,
  `p_{10}` from (28.9.3) and money supplies from (28.9.1) is a competitive equilibrium with two
  valued fiat currencies (**Definition 5**).
* `exchange_rate_indeterminacy`: the **Exchange Rate Indeterminacy Proposition**: given an
  equilibrium of this form with exchange rate `e`, for every `ê > 0` there is an equilibrium with
  the same consumption allocation, exchange rate `ê`, and price level
  `p̂_{10} = p_{10}(M_{1,-1} + êM_{2,-1})/(M_{1,-1} + eM_{2,-1})`.
-/

open Filter Topology

namespace LS.CreditCurrency

variable (U : Utility) {β : ℝ}

/-- LS, (28.9.2), p. 1193, with footnote 5: if `βu'(c_{t+1})/p_{j,t+1} = u'(c_t)/p_{jt}` for
both currencies `j = 1, 2` and all `t`, then `p_{1t} = ep_{2t}` with `e = p_{10}/p_{20}`. -/
theorem eq_28_9_2 {D p1 p2 : ℕ → ℝ} (hD : ∀ t, 0 < D t) (hp1 : ∀ t, 0 < p1 t)
    (hp2 : ∀ t, 0 < p2 t) (h1 : ∀ t, β * D (t + 1) / p1 (t + 1) = D t / p1 t)
    (h2 : ∀ t, β * D (t + 1) / p2 (t + 1) = D t / p2 t) :
    ∀ t, p1 t = p1 0 / p2 0 * p2 t := by
  have step : ∀ t, p1 (t + 1) / p2 (t + 1) = p1 t / p2 t := by
    intro t
    have a := h1 t
    have b := h2 t
    have := (hp1 t).ne'; have := (hp2 t).ne'; have := (hp1 (t + 1)).ne'
    have := (hp2 (t + 1)).ne'; have := (hD t).ne'; have := (hD (t + 1)).ne'
    rw [div_eq_div_iff (by positivity) (by positivity)] at a b
    rw [div_eq_div_iff (by positivity) (by positivity)]
    apply mul_left_cancel₀ (hD t).ne'
    linear_combination (-(p2 t)) * a + (p1 t) * b
  have hc : ∀ t, p1 t / p2 t = p1 0 / p2 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [step t, ih]
  intro t
  have := (hp2 t).ne'
  rw [← hc t]
  field_simp

/-- The two-currency budgets of household `h` (LS, p. 1193), with prices `p_{1t}, p_{2t}` and
initial holdings `m_{1,-1}, m_{2,-1}`. -/
def TwoFeasible (p1 p2 y : ℕ → ℝ) (m1i m2i : ℝ) (c m1 m2 : ℕ → ℝ) : Prop :=
  (∀ t, 0 < c t) ∧ (∀ t, 0 ≤ m1 t) ∧ (∀ t, 0 ≤ m2 t) ∧
    c 0 + m1 0 / p1 0 + m2 0 / p2 0 ≤ y 0 + m1i / p1 0 + m2i / p2 0 ∧
    ∀ t, c (t + 1) + m1 (t + 1) / p1 (t + 1) + m2 (t + 1) / p2 (t + 1) ≤
      y (t + 1) + m1 t / p1 (t + 1) + m2 t / p2 (t + 1)

/-- Optimality for the two-currency household problem (LS, p. 1193). -/
def TwoOptimal (U : Utility) (β : ℝ) (p1 p2 y : ℕ → ℝ) (m1i m2i : ℝ) (c m1 m2 : ℕ → ℝ) :
    Prop :=
  TwoFeasible p1 p2 y m1i m2i c m1 m2 ∧ Summable (disc U β c) ∧
    ∀ c' m1' m2', TwoFeasible p1 p2 y m1i m2i c' m1' m2' → Summable (disc U β c') →
      ∑' t, disc U β c' t ≤ ∑' t, disc U β c t

omit U in
/-- The two-currency budgets in real balances `m_{jt}/p_{jt}` with returns `p_{jt}/p_{j,t+1}`. -/
theorem twoFeasible_iff {p1 p2 y : ℕ → ℝ} (hp1 : ∀ t, 0 < p1 t) (hp2 : ∀ t, 0 < p2 t)
    {m1i m2i : ℝ} {c m1 m2 : ℕ → ℝ} :
    TwoFeasible p1 p2 y m1i m2i c m1 m2 ↔ Feasible2 y (fun t => p1 t / p1 (t + 1))
      (fun t => p2 t / p2 (t + 1)) (fun _ => 0) (fun _ => 0) (m1i / p1 0 + m2i / p2 0) c
      (fun t => m1 t / p1 t) (fun t => m2 t / p2 t) := by
  have k1 : ∀ t, p1 t / p1 (t + 1) * (m1 t / p1 t) = m1 t / p1 (t + 1) := fun t => by
    have := (hp1 t).ne'; have := (hp1 (t + 1)).ne'; field_simp
  have k2 : ∀ t, p2 t / p2 (t + 1) * (m2 t / p2 t) = m2 t / p2 (t + 1) := fun t => by
    have := (hp2 t).ne'; have := (hp2 (t + 1)).ne'; field_simp
  unfold TwoFeasible Feasible2
  simp only [k1, k2, ← add_assoc]
  have n1 : ∀ t, (0 ≤ m1 t / p1 t ↔ 0 ≤ m1 t) := fun t =>
    ⟨fun h => by
      have := mul_nonneg h (hp1 t).le; rwa [div_mul_cancel₀ _ (hp1 t).ne'] at this,
     fun h => div_nonneg h (hp1 t).le⟩
  have n2 : ∀ t, (0 ≤ m2 t / p2 t ↔ 0 ≤ m2 t) := fun t =>
    ⟨fun h => by
      have := mul_nonneg h (hp2 t).le; rwa [div_mul_cancel₀ _ (hp2 t).ne'] at this,
     fun h => div_nonneg h (hp2 t).le⟩
  simp only [n1, n2]

/-- Optimality in the two-currency problem is two-asset optimality in real balances. -/
theorem twoOptimal_iff {p1 p2 y : ℕ → ℝ} (hp1 : ∀ t, 0 < p1 t) (hp2 : ∀ t, 0 < p2 t)
    {m1i m2i : ℝ} {c m1 m2 : ℕ → ℝ} :
    TwoOptimal U β p1 p2 y m1i m2i c m1 m2 ↔ Optimal2 U β y (fun t => p1 t / p1 (t + 1))
      (fun t => p2 t / p2 (t + 1)) (fun _ => 0) (fun _ => 0) (m1i / p1 0 + m2i / p2 0) c
      (fun t => m1 t / p1 t) (fun t => m2 t / p2 t) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(twoFeasible_iff hp1 hp2).1 h1, h2, fun c' a1 a2 hf hs => ?_⟩
    refine h3 c' (fun t => p1 t * a1 t) (fun t => p2 t * a2 t) ?_ hs
    rw [twoFeasible_iff hp1 hp2]
    have e1 : (fun t => p1 t * a1 t / p1 t) = a1 := by
      funext t; have := (hp1 t).ne'; field_simp
    have e2 : (fun t => p2 t * a2 t / p2 t) = a2 := by
      funext t; have := (hp2 t).ne'; field_simp
    rw [e1, e2]; exact hf
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(twoFeasible_iff hp1 hp2).2 h1, h2, fun c' m1' m2' hf hs =>
      h3 c' _ _ ((twoFeasible_iff hp1 hp2).1 hf) hs⟩

omit U in
/-- With equal returns, two nonnegative holdings whose total is a feasible one-asset plan form a
feasible two-asset plan. -/
theorem feasible2_of_agg {y R₁ R₂ : ℕ → ℝ} {w : ℝ} (hR : ∀ t, R₂ t = R₁ t) {c a₁ a₂ : ℕ → ℝ}
    (h : Feasible y R₁ (fun _ => 0) w c (fun t => a₁ t + a₂ t)) (h1 : ∀ t, 0 ≤ a₁ t)
    (h2 : ∀ t, 0 ≤ a₂ t) : Feasible2 y R₁ R₂ (fun _ => 0) (fun _ => 0) w c a₁ a₂ := by
  obtain ⟨hc, -, h0, hs⟩ := h
  refine ⟨hc, h1, h2, by linarith, fun t => ?_⟩
  have := hs t
  rw [hR t]
  linarith

omit U in
/-- LS, (28.9.3), p. 1195: adding the time-0 budgets (28.9.1) of the two governments with
`p_{10} = ep_{20}` gives `M₁₀/p₁₀ + M₂₀/p₂₀ = (M_{1,-1} + eM_{2,-1})/p₁₀ + g₁ + g₂`; with world
real balances `1 - c₀` this is (28.9.3). -/
theorem eq_28_9_3 {M10 M20 M1i M2i p10 p20 g1 g2 e c₀ : ℝ} (hp1 : 0 < p10) (hp2 : 0 < p20)
    (he : p10 = e * p20) (h1 : M10 - M1i = p10 * g1) (h2 : M20 - M2i = p20 * g2)
    (hw : M10 / p10 + M20 / p20 = 1 - c₀) :
    M10 / p10 + M20 / p20 = (M1i + e * M2i) / p10 + (g1 + g2) ∧
      (M1i + e * M2i) / p10 = 1 - c₀ - (g1 + g2) := by
  have he0 : 0 < e := by
    have : e = p10 / p20 := by field_simp; linarith
    rw [this]; positivity
  have k : M10 / p10 + M20 / p20 = (M1i + e * M2i) / p10 + (g1 + g2) := by
    have := hp1.ne'; have := hp2.ne'; have := he0.ne'
    rw [show M10 = M1i + p10 * g1 by linarith, show M20 = M2i + p20 * g2 by linarith, he]
    field_simp
    ring
  exact ⟨k, by linarith⟩

/-- LS, Definition 5, p. 1194 (per `N`): a competitive equilibrium with two valued fiat
currencies. -/
def Definition5 (U : Utility) (β g1 g2 M1i M2i : ℝ) (p1 p2 M1 M2 co ce m1o m1e m2o m2e : ℕ → ℝ)
    (m1oi m1ei m2oi m2ei : ℝ) : Prop :=
  (∀ t, 0 < p1 t) ∧ (∀ t, 0 < p2 t) ∧ TwoOptimal U β p1 p2 yo m1oi m2oi co m1o m2o ∧
    TwoOptimal U β p1 p2 ye m1ei m2ei ce m1e m2e ∧
    (M1 0 - M1i = p1 0 * g1 ∧ ∀ t, M1 (t + 1) - M1 t = p1 (t + 1) * g1) ∧
    (M2 0 - M2i = p2 0 * g2 ∧ ∀ t, M2 (t + 1) - M2 t = p2 (t + 1) * g2) ∧
    (∀ t, co t + ce t + (g1 + g2) = 1) ∧ (∀ t, m1o t + m1e t = M1 t) ∧
    (∀ t, m2o t + m2e t = M2 t) ∧ m1oi + m1ei = M1i ∧ m2oi + m2ei = M2i

/-- The currency supply generated by (28.9.1): `M_t = M_{-1} + g∑_{s ≤ t} p_s`. -/
noncomputable def moneySupply (Mi g : ℝ) (p : ℕ → ℝ) (t : ℕ) : ℝ :=
  Mi + g * ∑ s ∈ Finset.range (t + 1), p s

/-- The supply (28.9.1) satisfies the government budgets. -/
theorem moneySupply_budget (Mi g : ℝ) (p : ℕ → ℝ) :
    moneySupply Mi g p 0 - Mi = p 0 * g ∧
      ∀ t, moneySupply Mi g p (t + 1) - moneySupply Mi g p t = p (t + 1) * g := by
  unfold moneySupply
  refine ⟨by simp; ring, fun t => ?_⟩
  rw [Finset.sum_range_succ]
  ring

/-- LS, pp. 1194-1195: with `p_{1t} = p_{10}/R^t`, `p_{2t} = p_{1t}/e`, the supplies (28.9.1),
(28.7.5) and (28.9.3), world real balances are constant at `1 - c₀`:
`M_{1t} + eM_{2t} = (1 - c₀)p_{1t}`. -/
theorem world_money {c₀ g1 g2 R e M1i M2i p10 : ℝ} (hR : 0 < R) (he : 0 < e)
    (h5 : (1 - c₀) * R = 1 - c₀ - (g1 + g2)) (h3 : M1i + e * M2i = (1 - c₀ - (g1 + g2)) * p10)
    (t : ℕ) :
    moneySupply M1i g1 (fun t => p10 / R ^ t) t +
        e * moneySupply M2i g2 (fun t => p10 / R ^ t / e) t = (1 - c₀) * (p10 / R ^ t) := by
  induction t with
  | zero =>
    unfold moneySupply
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, div_one]
    have := he.ne'
    field_simp
    nlinarith
  | succ t ih =>
    unfold moneySupply at ih ⊢
    rw [Finset.sum_range_succ (fun s => p10 / R ^ s) (t + 1),
      Finset.sum_range_succ (fun s => p10 / R ^ s / e) (t + 1)]
    have := he.ne'
    have hRt := (pow_pos hR t).ne'
    have key : M1i + g1 * ∑ s ∈ Finset.range (t + 1), p10 / R ^ s +
        e * (M2i + g2 * ∑ s ∈ Finset.range (t + 1), p10 / R ^ s / e) =
        (1 - c₀) * (p10 / R ^ t) := ih
    have e1 : M1i + g1 * (∑ s ∈ Finset.range (t + 1), p10 / R ^ s + p10 / R ^ (t + 1)) +
        e * (M2i + g2 * (∑ s ∈ Finset.range (t + 1), p10 / R ^ s / e +
          p10 / R ^ (t + 1) / e)) =
        (M1i + g1 * ∑ s ∈ Finset.range (t + 1), p10 / R ^ s +
          e * (M2i + g2 * ∑ s ∈ Finset.range (t + 1), p10 / R ^ s / e)) +
          (g1 + g2) * (p10 / R ^ (t + 1)) := by
      field_simp; ring
    rw [e1, key, pow_succ]
    have e2 : (1 - c₀) * (p10 / R ^ t) + (g1 + g2) * (p10 / (R ^ t * R)) =
        p10 / (R ^ t * R) * ((1 - c₀) * R + (g1 + g2)) := by
      have := hR.ne'; field_simp
    rw [e2, h5]
    ring

/-- LS, §28.9, pp. 1194-1195: for every exchange rate `e > 0`, the allocation (28.7.3) with
`(c₀, R)` solving (28.7.4)-(28.7.5) for `g = g₁ + g₂`, the price levels `p_{1t} = p_{10}/R^t`,
`p_{2t} = p_{1t}/e` with `p_{10} = (M_{1,-1} + eM_{2,-1})/(1 - c₀ - g)` (28.9.3), the supplies
(28.9.1), and all currency held by whoever has just received goods is a competitive equilibrium
with two valued fiat currencies (Definition 5). -/
theorem definition_5_equilibrium (h0 : 0 < β) (h1 : β < 1) {c₀ g1 g2 R e M1i M2i : ℝ}
    (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hg : 0 < g1 + g2) (hc0 : 0 < c₀) (hcg : c₀ + (g1 + g2) < 1)
    (h5 : R = (1 - c₀ - (g1 + g2)) / (1 - c₀))
    (h4 : U.du c₀ = β * R * U.du (1 - c₀ - (g1 + g2))) (he : 0 < e) (hM1 : 0 ≤ M1i)
    (hM2 : 0 ≤ M2i) (hM : 0 < M1i + e * M2i) :
    Definition5 U β g1 g2 M1i M2i
      (fun t => (M1i + e * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t)
      (fun t => (M1i + e * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t / e)
      (moneySupply M1i g1 (fun t => (M1i + e * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t))
      (moneySupply M2i g2 (fun t => (M1i + e * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t / e))
      (per2 c₀ (1 - c₀ - (g1 + g2))) (per2 (1 - c₀ - (g1 + g2)) c₀)
      (fun t => per2 1 0 t *
        moneySupply M1i g1 (fun t => (M1i + e * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t) t)
      (fun t => per2 0 1 t *
        moneySupply M1i g1 (fun t => (M1i + e * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t) t)
      (fun t => per2 1 0 t *
        moneySupply M2i g2 (fun t => (M1i + e * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t / e) t)
      (fun t => per2 0 1 t *
        moneySupply M2i g2 (fun t => (M1i + e * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t / e) t)
      0 M1i 0 M2i := by
  set g := g1 + g2 with hgdef
  have hc1 : 0 < 1 - c₀ := by linarith
  have hcg' : 0 < 1 - c₀ - g := by linarith
  have hR0 : 0 < R := by rw [h5]; positivity
  have hR1 : R < 1 := by rw [h5, div_lt_one hc1]; linarith
  have hRc : (1 - c₀) * R = 1 - c₀ - g := by rw [h5]; field_simp
  set p10 := (M1i + e * M2i) / (1 - c₀ - g) with hp10
  have hp10' : 0 < p10 := by positivity
  set p1 : ℕ → ℝ := fun t => p10 / R ^ t with hp1d
  set p2 : ℕ → ℝ := fun t => p10 / R ^ t / e with hp2d
  have hp1 : ∀ t, 0 < p1 t := fun t => by simp only [hp1d]; positivity
  have hp2 : ∀ t, 0 < p2 t := fun t => by simp only [hp2d]; positivity
  set M1 := moneySupply M1i g1 p1 with hM1d
  set M2 := moneySupply M2i g2 p2 with hM2d
  have h3 : M1i + e * M2i = (1 - c₀ - g) * p10 := by rw [hp10]; field_simp
  have hW : ∀ t, M1 t / p1 t + M2 t / p2 t = 1 - c₀ := by
    intro t
    have hw := world_money hR0 he hRc h3 t
    have hP : p1 t ≠ 0 := (hp1 t).ne'
    have hP2 : p2 t = p1 t / e := rfl
    have hw' : M1 t + e * M2 t = (1 - c₀) * p1 t := hw
    have he' := he.ne'
    have k : M1 t / p1 t + M2 t / p2 t = (M1 t + e * M2 t) / p1 t := by
      rw [hP2]; field_simp
    rw [k, hw']
    field_simp
  have hM1n : ∀ t, 0 ≤ M1 t := fun t => by
    simp only [hM1d, moneySupply]
    exact add_nonneg hM1 (mul_nonneg hg1 (Finset.sum_nonneg fun s _ => (hp1 s).le))
  have hM2n : ∀ t, 0 ≤ M2 t := fun t => by
    simp only [hM2d, moneySupply]
    exact add_nonneg hM2 (mul_nonneg hg2 (Finset.sum_nonneg fun s _ => (hp2 s).le))
  have hR12 : ∀ t, p2 t / p2 (t + 1) = p1 t / p1 (t + 1) := fun t => by
    simp only [hp1d, hp2d]; have := he.ne'; field_simp
  have hRet : (fun t => p1 t / p1 (t + 1)) = fun _ => R := by
    funext t; simp only [hp1d]; rw [pow_succ]; have := (pow_pos hR0 t).ne'; field_simp
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos _ hcg'
  have e0 : β * R * U.du (1 - c₀ - g) = U.du c₀ := h4.symm
  have e1 : β * R * U.du c₀ ≤ U.du (1 - c₀ - g) := by
    rw [h4]
    have hβR : β * R < 1 := by nlinarith
    have hβR0 : 0 < β * R := mul_pos h0 hR0
    have : β * R * (β * R) < 1 := by nlinarith
    nlinarith
  have hsplit : ∀ (A B : ℝ) (t : ℕ), per2 A B t * M1 t / p1 t + per2 A B t * M2 t / p2 t =
      per2 (A * (1 - c₀)) (B * (1 - c₀)) t := by
    intro A B t
    have := hW t
    rw [mul_div_assoc, mul_div_assoc, ← mul_add, this]
    unfold per2; split_ifs <;> rfl
  have hw0 : (M1i / p1 0 + M2i / p2 0) = 1 - c₀ - g := by
    simp only [hp1d, hp2d, pow_zero, div_one]
    have := he.ne'
    rw [hp10]
    field_simp
  have hL : (fun t : ℕ => (fun _ => (0 : ℝ)) t + (fun _ => (0 : ℝ)) t) = fun _ => 0 := by
    funext t; simp
  have hper : ∀ t, 0 ≤ per2 1 0 t := fun t => by unfold per2; split_ifs <;> norm_num
  have hper' : ∀ t, 0 ≤ per2 0 1 t := fun t => by unfold per2; split_ifs <;> norm_num
  have hodd : Optimal U β yo (fun t => p1 t / p1 (t + 1)) (fun _ => 0) (0 / p1 0 + 0 / p2 0)
      (per2 c₀ (1 - c₀ - g)) (fun t => per2 1 0 t * M1 t / p1 t + per2 1 0 t * M2 t / p2 t) := by
    have e : (fun t => per2 1 0 t * M1 t / p1 t + per2 1 0 t * M2 t / p2 t) =
        per2 (1 - c₀) 0 := by
      funext t; rw [hsplit]; simp
    rw [e, hRet, show (0 : ℝ) / p1 0 + 0 / p2 0 = 0 by simp]
    unfold yo
    exact per2_optimal U h0.le h1 hc0 hcg' hc1.le le_rfl (by ring) (by ring)
      (by linarith [hRc]) e0.le (fun _ => e0) e1 (fun h => absurd h (lt_irrefl 0))
  have heven : Optimal U β ye (fun t => p1 t / p1 (t + 1)) (fun _ => 0)
      (M1i / p1 0 + M2i / p2 0) (per2 (1 - c₀ - g) c₀)
      (fun t => per2 0 1 t * M1 t / p1 t + per2 0 1 t * M2 t / p2 t) := by
    have e : (fun t => per2 0 1 t * M1 t / p1 t + per2 0 1 t * M2 t / p2 t) =
        per2 0 (1 - c₀) := by
      funext t; rw [hsplit]; simp
    rw [e, hRet, hw0]
    unfold ye
    exact per2_optimal U h0.le h1 hcg' hc0 le_rfl hc1.le (by ring) (by linarith [hRc])
      (by ring) e1 (fun h => absurd h (lt_irrefl 0)) e0.le (fun _ => e0)
  refine ⟨hp1, hp2, ?_, ?_, moneySupply_budget _ _ _, moneySupply_budget _ _ _,
    fun t => ?_, fun t => ?_, fun t => ?_, by ring, by ring⟩
  · rw [twoOptimal_iff U hp1 hp2]
    have hf := feasible2_of_agg hR12 hodd.1
      (fun t => div_nonneg (mul_nonneg (hper t) (hM1n t)) (hp1 t).le)
      (fun t => div_nonneg (mul_nonneg (hper t) (hM2n t)) (hp2 t).le)
    refine optimal2_of_optimal U hR12 hf ?_
    rw [hL]
    exact hodd
  · rw [twoOptimal_iff U hp1 hp2]
    have hf := feasible2_of_agg hR12 heven.1
      (fun t => div_nonneg (mul_nonneg (hper' t) (hM1n t)) (hp1 t).le)
      (fun t => div_nonneg (mul_nonneg (hper' t) (hM2n t)) (hp2 t).le)
    refine optimal2_of_optimal U hR12 hf ?_
    rw [hL]
    exact heven
  · unfold per2; split_ifs <;> ring
  · dsimp only; unfold per2; split_ifs <;> ring
  · dsimp only; unfold per2; split_ifs <;> ring

/-- LS, **Exchange Rate Indeterminacy Proposition**, p. 1195: given the initial currency stocks,
held by the even agents, an equilibrium exists for **every** constant exchange rate `ê > 0`
(Definition 5), with the same consumption allocation; its country-1 price level is
`p̂₁₀ = p₁₀(M_{1,-1} + êM_{2,-1})/(M_{1,-1} + eM_{2,-1})`, where `p₁₀` is the price level at any
other exchange rate `e`. -/
theorem exchange_rate_indeterminacy (h0 : 0 < β) (h1 : β < 1) {c₀ g1 g2 R e M1i M2i : ℝ}
    (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hg : 0 < g1 + g2) (hc0 : 0 < c₀) (hcg : c₀ + (g1 + g2) < 1)
    (h5 : R = (1 - c₀ - (g1 + g2)) / (1 - c₀))
    (h4 : U.du c₀ = β * R * U.du (1 - c₀ - (g1 + g2))) (hM1 : 0 ≤ M1i) (hM2 : 0 ≤ M2i)
    (hM : 0 < M1i + e * M2i) :
    ∀ ê, 0 < ê → 0 < M1i + ê * M2i →
      Definition5 U β g1 g2 M1i M2i
        (fun t => (M1i + ê * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t)
        (fun t => (M1i + ê * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t / ê)
        (moneySupply M1i g1 (fun t => (M1i + ê * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t))
        (moneySupply M2i g2 (fun t => (M1i + ê * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t / ê))
        (per2 c₀ (1 - c₀ - (g1 + g2))) (per2 (1 - c₀ - (g1 + g2)) c₀)
        (fun t => per2 1 0 t *
          moneySupply M1i g1 (fun t => (M1i + ê * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t) t)
        (fun t => per2 0 1 t *
          moneySupply M1i g1 (fun t => (M1i + ê * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t) t)
        (fun t => per2 1 0 t *
          moneySupply M2i g2 (fun t => (M1i + ê * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t / ê) t)
        (fun t => per2 0 1 t *
          moneySupply M2i g2 (fun t => (M1i + ê * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t / ê) t)
        0 M1i 0 M2i ∧
      (M1i + ê * M2i) / (1 - c₀ - (g1 + g2)) =
        (M1i + e * M2i) / (1 - c₀ - (g1 + g2)) * ((M1i + ê * M2i) / (M1i + e * M2i)) := by
  intro ê hê hM'
  refine ⟨definition_5_equilibrium U h0 h1 hg1 hg2 hg hc0 hcg h5 h4 hê hM1 hM2 hM', ?_⟩
  have : 1 - c₀ - (g1 + g2) ≠ 0 := by linarith
  have h2 : M1i + M2i * e ≠ 0 := by rw [mul_comm]; exact hM.ne'
  field_simp

end LS.CreditCurrency

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A model of commodity money

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §28.10, pp. 1196-1199.

Silver has a gross return of one and trades abroad at `v` goods per unit; even agents start with
`S` units. In units of goods, silver holdings are `a_t = vm_t` and initial wealth is `W = vS`,
so each household solves the saving problem with `R = 1` and `a_t ≥ 0`.

* `eq_28_10_1`: adding the budgets, `c^o_t + c^e_t = 1 + v(S_{t-1} - S_t)`.
* `commodity_odd_optimal`: the odd agents' allocation is `(c₀, 1 - c₀, ...)` with `c₀` from
  (28.4.4).
* `commodity_case1`: if `u'(vS) ≥ βu'(c₀)` the even agents consume `vS` at `t = 0`, selling all
  their silver, and then `(c₀, 1 - c₀, ...)`; `commodity_case1_exports`: net exports of silver at
  `t = 0` are `S - (1 - c₀)/v`.
* `eq_28_10_2`: on the run-down path `u'(c_{t-1}) = βu'(c_t)` forces `c_t < c_{t-1}`;
  `eq_28_10_3`: nonnegative carry-over gives `∑_{t ≤ T} c_t ≤ vS + (T + 1)/2` (`T` odd) or
  `vS + T/2` (`T` even); `fn_8_zero_holdings_even`: the even agent can end a run-down only on an
  even date.
* `commodity_case2`: if `u'(vS) < βu'(c₀)` there is an equilibrium: an even horizon `T ≥ 2`, a
  strictly decreasing run-down `c_0 > ... > c_T` with `u'(c_{t-1}) = βu'(c_t)` and holdings
  positive or zero, the silver exhausted at `T`, glued to the tail `(c₀, 1 - c₀, ...)` from the
  odd date `T + 1`. The horizon is found as the **smallest** even `T` at which the Euler
  inequality `u'(c_T) ≥ βu'(c₀)` holds; the nonnegativity of holdings then follows, so this `T`
  is also the largest horizon satisfying (28.10.2)-(28.10.3) with nonnegative carry-over, as the
  book says.
* `definition_6_exists`: a competitive equilibrium (Definition 6) exists for every `S > 0`.
* `fiat_virtue`: §28.10.2, the fiat-money equilibrium, which adds `1 - c₀` to the even agents'
  time-0 wealth, makes even agents strictly better off and odd agents no worse off.

The run-down consumptions are defined through the inverse `Utility.duInv` of marginal utility,
which is proved continuous (`Utility.duInv_continuousAt`).
-/

open Filter Topology

namespace LS.CreditCurrency

namespace Utility

variable (U : Utility)

/-- The Inada condition and continuity: every `y ≥ u'(x)` is a marginal utility `u'(c)` with
`0 < c ≤ x`. -/
theorem exists_du_eq {x y : ℝ} (hx : 0 < x) (hy : U.du x ≤ y) :
    ∃ c, 0 < c ∧ c ≤ x ∧ U.du c = y := by
  obtain ⟨a, ha0, hax, ha⟩ := U.exists_du_gt hx y
  have hcont : ContinuousOn U.du (Set.Icc a x) :=
    U.du_cont.mono fun c hc => Set.mem_Ioi.2 (lt_of_lt_of_le ha0 hc.1)
  obtain ⟨c, hc, hcy⟩ := intermediate_value_Icc' hax hcont ⟨hy, ha.le⟩
  exact ⟨c, lt_of_lt_of_le ha0 hc.1, hc.2, hcy⟩

open Classical in
/-- The inverse of marginal utility (`1` off its range). -/
noncomputable def duInv (y : ℝ) : ℝ := if h : ∃ c, 0 < c ∧ U.du c = y then h.choose else 1

/-- `duInv` inverts `u'` on its range. -/
theorem duInv_spec {y : ℝ} (h : ∃ c, 0 < c ∧ U.du c = y) :
    0 < U.duInv y ∧ U.du (U.duInv y) = y := by
  have e : U.duInv y = h.choose := by unfold duInv; simp [h]
  rw [e]
  exact h.choose_spec

/-- `duInv (u'(c)) = c`. -/
theorem duInv_du {c : ℝ} (hc : 0 < c) : U.duInv (U.du c) = c := by
  have h := U.duInv_spec ⟨c, hc, rfl⟩
  exact U.du_inj h.1 hc h.2

/-- `duInv` is continuous at every marginal utility `u'(c)`, `c > 0`. -/
theorem duInv_continuousAt {c : ℝ} (hc : 0 < c) : ContinuousAt U.duInv (U.du c) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set e := min ε (c / 2) with he
  have he0 : 0 < e := lt_min hε (by linarith)
  have hec : e < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hlo : 0 < c - e := by linarith
  have h1 := U.du_lt hlo (by linarith : c - e < c)
  have h2 := U.du_lt hc (by linarith : c < c + e)
  refine ⟨min (U.du (c - e) - U.du c) (U.du c - U.du (c + e)), lt_min (by linarith)
    (by linarith), fun {y} hy => ?_⟩
  rw [Real.dist_eq, abs_lt] at hy
  have m1 := min_le_left (U.du (c - e) - U.du c) (U.du c - U.du (c + e))
  have m2 := min_le_right (U.du (c - e) - U.du c) (U.du c - U.du (c + e))
  have hy1 : y < U.du (c - e) := by linarith [hy.2]
  have hy2 : U.du (c + e) < y := by linarith [hy.1]
  obtain ⟨c', hc', -, hc'y⟩ := U.exists_du_eq (by linarith : 0 < c + e) hy2.le
  obtain ⟨hp, hpy⟩ := U.duInv_spec ⟨c', hc', hc'y⟩
  rw [U.duInv_du hc, Real.dist_eq, abs_lt]
  have a1 : c - e < U.duInv y := by
    by_contra h
    have := U.du_le hp (not_lt.1 h)
    linarith
  have a2 : U.duInv y < c + e := by
    by_contra h
    have := U.du_le (by linarith) (not_lt.1 h)
    linarith
  constructor <;> linarith [min_le_left ε (c / 2)]

/-- The Euler path from `x`: `chi t x` solves `u'(chi t x) = u'(x)/β^t`. -/
noncomputable def chi (β : ℝ) (t : ℕ) (x : ℝ) : ℝ := U.duInv (U.du x / β ^ t)

variable {β : ℝ}

/-- `chi t x > 0`, `chi t x ≤ x` and `u'(chi t x) = u'(x)/β^t`. -/
theorem chi_spec (h0 : 0 < β) (h1 : β ≤ 1) {x : ℝ} (hx : 0 < x) (t : ℕ) :
    0 < U.chi β t x ∧ U.chi β t x ≤ x ∧ U.du (U.chi β t x) = U.du x / β ^ t := by
  have hb : 0 < β ^ t := pow_pos h0 t
  have hb1 : β ^ t ≤ 1 := pow_le_one₀ h0.le h1
  have hge : U.du x ≤ U.du x / β ^ t := by
    rw [le_div_iff₀ hb]
    have := U.du_pos x hx
    nlinarith
  obtain ⟨c, hc, hcx, hcy⟩ := U.exists_du_eq hx hge
  obtain ⟨hp, hpy⟩ := U.duInv_spec ⟨c, hc, hcy⟩
  refine ⟨hp, ?_, hpy⟩
  have := U.du_inj hp hc (hpy.trans hcy.symm)
  unfold chi
  rw [this]
  exact hcx

/-- `chi 0 x = x`. -/
theorem chi_zero {x : ℝ} (hx : 0 < x) : U.chi β 0 x = x := by
  unfold chi
  rw [pow_zero, div_one, U.duInv_du hx]

/-- The Euler equation along the path: `β u'(chi (t+1) x) = u'(chi t x)`. -/
theorem chi_euler (h0 : 0 < β) (h1 : β ≤ 1) {x : ℝ} (hx : 0 < x) (t : ℕ) :
    β * U.du (U.chi β (t + 1) x) = U.du (U.chi β t x) := by
  rw [(U.chi_spec h0 h1 hx (t + 1)).2.2, (U.chi_spec h0 h1 hx t).2.2, pow_succ]
  field_simp

/-- The path is strictly decreasing in `t` when `β < 1`. -/
theorem chi_succ_lt (h0 : 0 < β) (h1 : β < 1) {x : ℝ} (hx : 0 < x) (t : ℕ) :
    U.chi β (t + 1) x < U.chi β t x := by
  have e := U.chi_euler h0 h1.le hx t
  have p1 := U.chi_spec h0 h1.le hx (t + 1)
  have p0 := U.chi_spec h0 h1.le hx t
  have hd := U.du_pos _ p1.1
  rw [← U.du_lt_iff p0.1 p1.1]
  nlinarith

/-- The path is decreasing in `t`. -/
theorem chi_anti (h0 : 0 < β) (h1 : β < 1) {x : ℝ} (hx : 0 < x) {s t : ℕ} (hst : s ≤ t) :
    U.chi β t x ≤ U.chi β s x := by
  induction t with
  | zero => rw [Nat.le_zero.1 hst]
  | succ t ih =>
    rcases Nat.lt_or_ge s (t + 1) with h | h
    · exact (U.chi_succ_lt h0 h1 hx t).le.trans (ih (by omega))
    · rw [show s = t + 1 by omega]

/-- The path is strictly increasing in the starting point. -/
theorem chi_lt (h0 : 0 < β) (h1 : β ≤ 1) {x x' : ℝ} (hx : 0 < x) (hxx : x < x') (t : ℕ) :
    U.chi β t x < U.chi β t x' := by
  have p := U.chi_spec h0 h1 hx t
  have p' := U.chi_spec h0 h1 (by linarith : 0 < x') t
  rw [← U.du_lt_iff p'.1 p.1, p.2.2, p'.2.2]
  exact div_lt_div_of_pos_right (U.du_lt hx hxx) (pow_pos h0 t)

/-- The path is continuous in the starting point. -/
theorem chi_continuousOn (h0 : 0 < β) (h1 : β ≤ 1) (t : ℕ) :
    ContinuousOn (U.chi β t) (Set.Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  have p := U.chi_spec h0 h1 hx' t
  have hin : ContinuousAt (fun x => U.du x / β ^ t) x :=
    ((U.du_cont x hx).continuousAt (Ioi_mem_nhds hx')).div_const _
  have hout : ContinuousAt U.duInv (U.du x / β ^ t) := by
    rw [← p.2.2]; exact U.duInv_continuousAt p.1
  have hc := ContinuousAt.comp (f := fun x => U.du x / β ^ t) hout hin
  exact hc.continuousWithinAt

end Utility

variable (U : Utility) {β : ℝ}

/-- LS, (28.10.1), p. 1197: adding the budgets of an odd and an even agent at equality,
`c^o_t + c^e_t = 1 + v(S_{t-1} - S_t)` with `S_t = m^o_t + m^e_t`. -/
theorem eq_28_10_1 {co ce yo' ye' mo me mo1 me1 v : ℝ} (hy : yo' + ye' = 1)
    (ho : co + mo * v = yo' + mo1 * v) (he : ce + me * v = ye' + me1 * v) :
    co + ce = 1 + v * ((mo1 + me1) - (mo + me)) := by linarith

/-- LS, p. 1197: the odd agents' optimal plan with silver at gross return one is
`(c₀, 1 - c₀, ...)`, holding `1 - c₀` (in goods) from even to odd dates. -/
theorem commodity_odd_optimal (h0 : 0 < β) (h1 : β < 1) {c₀ : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β * U.du (1 - c₀)) :
    Optimal U β yo (fun _ => 1) (fun _ => 0) 0 (per2 c₀ (1 - c₀)) (per2 (1 - c₀) 0) := by
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) (by linarith)
  unfold yo
  exact per2_optimal U h0.le h1 hc0 (by linarith) (by linarith) le_rfl (by ring) (by ring)
    (by ring) (by nlinarith) (fun _ => by linarith) (by nlinarith)
    (fun h => absurd h (lt_irrefl 0))

/-- LS, Definition 6, p. 1197 (holdings in goods, `a_t = vm_t`, initial wealth `W = vS`): an
allocation and nonnegative silver holdings that solve both agents' problems. -/
def Definition6 (U : Utility) (β W : ℝ) (co ce ao ae : ℕ → ℝ) : Prop :=
  Optimal U β yo (fun _ => 1) (fun _ => 0) 0 co ao ∧
    Optimal U β ye (fun _ => 1) (fun _ => 0) W ce ae

/-- The total endowment of the even agent over `[0, 2k]` is `k`. -/
theorem sum_ye_even (k : ℕ) : ∑ s ∈ Finset.range (2 * k + 1), ye s = k := by
  induction k with
  | zero => simp [ye]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    simp only [ye, per2_two_mul_add_one, show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
      per2_two_mul]
    push_cast
    ring

/-- The total endowment of the even agent over `[0, T]` is `(T + 1)/2` (natural division). -/
theorem sum_ye (T : ℕ) : ∑ s ∈ Finset.range (T + 1), ye s = ((T + 1) / 2 : ℕ) := by
  rcases Nat.even_or_odd T with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    rw [show k + k + 1 = 2 * k + 1 by ring, sum_ye_even]
    congr 1
    omega
  · subst hk
    rw [Finset.sum_range_succ, show 2 * k + 1 = 2 * k + 1 by rfl, sum_ye_even]
    simp only [ye, per2_two_mul_add_one]
    rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    push_cast
    ring

/-- LS, (28.10.2), p. 1198: on the run-down path `u'(c_{t-1}) = βu'(c_t)` with `β < 1` forces
`c_t < c_{t-1}`. -/
theorem eq_28_10_2 (h1 : β < 1) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (h : U.du c = β * U.du c') : c' < c := by
  have := U.du_pos c' hc'
  rw [← U.du_lt_iff hc hc']
  nlinarith

/-- LS, (28.10.3), p. 1198: if the even agent carries nonnegative silver through `T`, then
`∑_{t ≤ T} c_t ≤ vS + (T + 1)/2` for odd `T` and `≤ vS + T/2` for even `T`. -/
theorem eq_28_10_3 {W : ℝ} {c a : ℕ → ℝ} (hf : Feasible ye (fun _ => 1) (fun _ => 0) W c a)
    (T : ℕ) : ∑ t ∈ Finset.range (T + 1), c t ≤ W + ((T + 1) / 2 : ℕ) ∧
      (Odd T → ∑ t ∈ Finset.range (T + 1), c t ≤ W + ((T + 1 : ℝ) / 2)) ∧
      (Even T → ∑ t ∈ Finset.range (T + 1), c t ≤ W + ((T : ℝ) / 2)) := by
  have key : ∀ T, ∑ t ∈ Finset.range (T + 1), c t + a T ≤
      W + ∑ t ∈ Finset.range (T + 1), ye t := by
    intro T
    induction T with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      have := hf.2.2.1; linarith
    | succ T ih =>
      rw [Finset.sum_range_succ c (T + 1), Finset.sum_range_succ ye (T + 1)]
      have := hf.2.2.2 T; simp only [one_mul] at this; linarith
  have h1 : ∑ t ∈ Finset.range (T + 1), c t ≤ W + ((T + 1) / 2 : ℕ) := by
    have h0 : 0 ≤ a T := hf.2.1 T
    have := key T; rw [sum_ye] at this; linarith
  refine ⟨h1, fun ho => ?_, fun he => ?_⟩
  · obtain ⟨k, hk⟩ := ho
    have : ((T + 1) / 2 : ℕ) = ((T + 1 : ℝ) / 2) := by
      rw [hk, show (2 * k + 1 + 1) / 2 = k + 1 by omega]; push_cast; ring
    rw [← this]; exact h1
  · obtain ⟨k, hk⟩ := he
    have : ((T + 1) / 2 : ℕ) = ((T : ℝ) / 2) := by
      rw [hk, show (k + k + 1) / 2 = k by omega]; push_cast; ring
    rw [← this]; exact h1

/-- LS, footnote 8, p. 1198: the even agent can hold zero silver only at the end of an even
date: holding zero at an odd date `t` would leave nothing to consume at the even date `t + 1`,
where the endowment is zero. So the run-down horizon is even. -/
theorem fn_8_zero_holdings_even {W : ℝ} {c a : ℕ → ℝ}
    (hf : Feasible ye (fun _ => 1) (fun _ => 0) W c a) {t : ℕ} (ht : a t = 0) : Even t := by
  by_contra h
  have hodd := Nat.not_even_iff_odd.1 h
  have hb := hf.2.2.2 t
  have hy : ye (t + 1) = 0 := by
    unfold ye; rw [per2_succ]; unfold per2; simp [Nat.not_even_iff_odd.2 hodd]
  rw [hy, ht] at hb
  have h0 : 0 ≤ a (t + 1) := hf.2.1 (t + 1)
  have h1 : 0 < c (t + 1) := hf.1 (t + 1)
  have hb' : c (t + 1) + a (t + 1) ≤ 0 + 1 * 0 := hb
  linarith

/-- LS, p. 1198, case `u'(vS) ≥ βu'(c₀)`: the even agents' plan `(vS, c₀, 1 - c₀, c₀, ...)`,
selling all silver at `t = 0`, is optimal. -/
theorem commodity_case1 (h0 : 0 < β) (h1 : β < 1) {c₀ W : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hW : 0 < W) (hcase : β * U.du c₀ ≤ U.du W) :
    Optimal U β ye (fun _ => 1) (fun _ => 0) W (Function.update (per2 (1 - c₀) c₀) 0 W)
      (per2 0 (1 - c₀)) := by
  have hc1' : 0 < 1 - c₀ := by linarith
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  set c := Function.update (per2 (1 - c₀) c₀) 0 W with hcdef
  have hcs : ∀ t, c (t + 1) = per2 (1 - c₀) c₀ (t + 1) := fun t => by
    rw [hcdef, Function.update_of_ne (by omega)]
  have hc0' : c 0 = W := by rw [hcdef, Function.update_self]
  have hpos : ∀ t, 0 < c t := fun t => by
    rcases t with _ | t
    · rw [hc0']; exact hW
    · rw [hcs]; unfold per2; split_ifs <;> assumption
  have hstep : ∀ t, c (t + 1) + per2 0 (1 - c₀) (t + 1) = ye (t + 1) + 1 * per2 0 (1 - c₀) t := by
    intro t; rw [hcs]; unfold ye; simp only [per2_succ, one_mul]; unfold per2
    split_ifs <;> ring
  have hf : Feasible ye (fun _ => 1) (fun _ => 0) W c (per2 0 (1 - c₀)) :=
    ⟨hpos, fun t => by dsimp only; unfold per2; split_ifs <;> linarith,
      by rw [hc0']; simp [ye], fun t => (hstep t).le⟩
  have hs : Summable (disc U β c) := by
    have h := (hasSum_disc_per2 U h0.le h1 (1 - c₀) c₀).update 0 (β ^ 0 * U.u W)
    refine h.summable.congr fun t => ?_
    rcases t with _ | t
    · simp [disc, hc0']
    · rw [Function.update_of_ne (by omega)]; simp only [disc, hcs]
  refine hh_optimal_of_euler U h0.le hf (by rw [hc0']; simp [ye]) hstep (fun t => ?_)
    (fun t ht => ?_) ?_ hs
  · rcases t with _ | t
    · rw [hc0', hcs, per2_succ, per2_zero, mul_one]; exact hcase
    · rw [hcs, hcs]; simp only [per2_succ, mul_one]; unfold per2
      split_ifs
      · linarith
      · nlinarith
  · rcases t with _ | t
    · simp [per2] at ht
    · rw [hcs, hcs]
      simp only [per2_succ, mul_one] at ht ⊢
      unfold per2 at ht ⊢
      split_ifs at ht ⊢ with h
      · linarith
      · simp at ht
  · refine tvc_of_bounded h0.le h1 (K := |U.du c₀ * (1 - c₀)|) fun t => ?_
    rcases t with _ | t
    · simp only [per2_zero, sub_self, mul_zero, abs_zero, abs_mul]; positivity
    · rw [hcs]; simp only [per2_succ]; unfold per2
      split_ifs
      · simp
      · simp only [sub_self, mul_zero, abs_zero, abs_mul]; positivity

/-- The run-down consumption over `[0, 2k]` along the Euler path from `x`. -/
noncomputable def runSum (U : Utility) (β : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ t ∈ Finset.range (2 * k + 1), U.chi β t x

/-- For every `k` some starting point `x` spends exactly `W + k` over `[0, 2k]`. -/
theorem runSum_root (h0 : 0 < β) (h1 : β < 1) {W : ℝ} (hW : 0 < W) (k : ℕ) :
    ∃ x, 0 < x ∧ runSum U β k x = W + k := by
  set τ := W + k with hτ
  have hτ0 : 0 < τ := by positivity
  have hn : (0 : ℝ) < 2 * k + 2 := by positivity
  set lo := τ / (2 * k + 2) with hlo
  have hlo0 : 0 < lo := by positivity
  have hloτ : lo ≤ τ := by
    rw [hlo, div_le_iff₀ hn]; nlinarith
  have hcont : ContinuousOn (runSum U β k) (Set.Icc lo τ) := by
    unfold runSum
    exact continuousOn_finsetSum _ fun t _ => (U.chi_continuousOn h0 h1.le t).mono
      fun x hx => Set.mem_Ioi.2 (lt_of_lt_of_le hlo0 hx.1)
  have hup : τ ≤ runSum U β k τ := by
    unfold runSum
    have := Finset.single_le_sum (s := Finset.range (2 * k + 1)) (f := fun t => U.chi β t τ)
      (fun t _ => (U.chi_spec h0 h1.le hτ0 t).1.le) (Finset.mem_range.2 (by omega : 0 < 2 * k + 1))
    simp only [U.chi_zero hτ0] at this
    exact this
  have hdown : runSum U β k lo ≤ τ := by
    unfold runSum
    have : ∑ t ∈ Finset.range (2 * k + 1), U.chi β t lo ≤
        ∑ t ∈ Finset.range (2 * k + 1), lo :=
      Finset.sum_le_sum fun t _ => (U.chi_spec h0 h1.le hlo0 t).2.1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    have h2 : ((2 * k + 1 : ℕ) : ℝ) * lo ≤ τ := by
      rw [hlo]; push_cast; rw [mul_div_assoc', div_le_iff₀ hn]; nlinarith
    linarith
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hloτ hcont ⟨hdown, hup⟩
  exact ⟨x, lt_of_lt_of_le hlo0 hx.1, hxe⟩

/-- Splitting the last two dates off a run-down sum. -/
theorem runSum_succ (k : ℕ) (x : ℝ) :
    runSum U β (k + 1) x = runSum U β k x + U.chi β (2 * k + 1) x + U.chi β (2 * k + 2) x := by
  unfold runSum
  rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
    Finset.sum_range_succ]

/-- A pair `(y, z)` with `u'(y) = βu'(z)` and `y + z > 1` has `z > 1 - c₀`. -/
theorem pair_gt {c₀ y z : ℝ} (hc0 : 0 < c₀) (hc : U.du c₀ = β * U.du (1 - c₀))
    (h0 : 0 < β) (hz : 0 < z) (hyz : U.du y = β * U.du z) (hs : 1 < y + z) :
    1 - c₀ < z := by
  by_contra h
  have a1 : U.du (1 - c₀) ≤ U.du z := U.du_le hz (not_lt.1 h)
  have a2 : U.du c₀ ≤ U.du y := by rw [hc, hyz]; exact mul_le_mul_of_nonneg_left a1 h0.le
  have a3 : y ≤ c₀ := by
    by_contra h'
    exact absurd (U.du_lt hc0 (not_le.1 h')) (not_lt.2 a2)
  linarith

/-- The glued consumption plan: the run-down `chi t x` up to `T`, then `(c₀, 1 - c₀, ...)` from
the odd date `T + 1`. -/
noncomputable def gluedC (U : Utility) (β c₀ x : ℝ) (T t : ℕ) : ℝ :=
  if t ≤ T then U.chi β t x else per2 (1 - c₀) c₀ t

/-- The run-down holdings `W + ∑_{s ≤ t} y_s - ∑_{s ≤ t} c_s` up to `T`, then the tail. -/
noncomputable def gluedA (U : Utility) (β c₀ W x : ℝ) (T t : ℕ) : ℝ :=
  if t ≤ T then W + ∑ s ∈ Finset.range (t + 1), ye s - ∑ s ∈ Finset.range (t + 1), U.chi β s x
  else per2 0 (1 - c₀) t

/-- The run-down holdings are nonnegative when the terminal pair sums to at least one. -/
theorem glued_holdings_nonneg (h0 : 0 < β) (h1 : β < 1) {W x : ℝ} (hx : 0 < x) {K : ℕ}
    (hK : 1 ≤ K) (hsum : runSum U β K x = W + K)
    (hpair : 1 ≤ U.chi β (2 * K - 1) x + U.chi β (2 * K) x) :
    ∀ t ≤ 2 * K, 0 ≤ W + ∑ s ∈ Finset.range (t + 1), ye s -
      ∑ s ∈ Finset.range (t + 1), U.chi β s x := by
  set A : ℕ → ℝ := fun t => W + ∑ s ∈ Finset.range (t + 1), ye s -
    ∑ s ∈ Finset.range (t + 1), U.chi β s x with hA
  have hback : ∀ t, A t = A (t + 1) + U.chi β (t + 1) x - ye (t + 1) := by
    intro t; simp only [hA]; rw [Finset.sum_range_succ ye (t + 1),
      Finset.sum_range_succ (fun s => U.chi β s x) (t + 1)]; ring
  have hAT : A (2 * K) = 0 := by
    simp only [hA]; rw [sum_ye_even]; unfold runSum at hsum; rw [hsum]; ring
  have yodd : ∀ m, ye (2 * m + 1) = 1 := fun m => by simp [ye, per2_two_mul_add_one]
  have yeven : ∀ m, ye (2 * m + 2) = 0 := fun m => by
    simp only [ye, show 2 * m + 2 = 2 * (m + 1) by ring, per2_two_mul]
  have heven : ∀ i ≤ K, 0 ≤ A (2 * (K - i)) := by
    intro i
    induction i with
    | zero => intro _; rw [Nat.sub_zero, hAT]
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      set m := K - i - 1 with hm
      have e1 : 2 * (K - (i + 1)) = 2 * m := by omega
      have e2 : 2 * (K - i) = 2 * m + 2 := by omega
      rw [e2] at ih'
      rw [e1, hback (2 * m), hback (2 * m + 1), yodd, show 2 * m + 1 + 1 = 2 * m + 2 by ring,
        yeven]
      have c1 : U.chi β (2 * K) x ≤ U.chi β (2 * m + 2) x := U.chi_anti h0 h1 hx (by omega)
      have c2 : U.chi β (2 * K - 1) x ≤ U.chi β (2 * m + 1) x := U.chi_anti h0 h1 hx (by omega)
      linarith
  intro t ht
  rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
  · have := heven (K - m) (by omega)
    rwa [show 2 * (K - (K - m)) = t by omega] at this
  · have := heven (K - m - 1) (by omega)
    rw [show 2 * (K - (K - m - 1)) = 2 * m + 2 by omega] at this
    have hp := (U.chi_spec h0 h1.le hx (2 * m + 2)).1
    change 0 ≤ A t
    rw [hm, hback (2 * m + 1), show 2 * m + 1 + 1 = 2 * m + 2 by ring, yeven]
    linarith

/-- LS, pp. 1198-1199 (verification): a run-down from `x` over an even horizon `T = 2K ≥ 2` that
spends `W + K`, ends with `c_T ≥ 1 - c₀` and satisfies the Euler inequality
`u'(c_T) ≥ βu'(c₀)`, glued to the tail `(c₀, 1 - c₀, ...)` from `T + 1`, is optimal for the even
agent. -/
theorem glued_optimal (h0 : 0 < β) (h1 : β < 1) {c₀ W x : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hx : 0 < x) {K : ℕ} (hK : 1 ≤ K)
    (hsum : runSum U β K x = W + K) (hend : 1 - c₀ ≤ U.chi β (2 * K) x)
    (heul : β * U.du c₀ ≤ U.du (U.chi β (2 * K) x)) :
    Optimal U β ye (fun _ => 1) (fun _ => 0) W (gluedC U β c₀ x (2 * K))
      (gluedA U β c₀ W x (2 * K)) := by
  set T := 2 * K with hT
  have hc1' : 0 < 1 - c₀ := by linarith
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  have hspec := fun t => U.chi_spec h0 h1.le hx t
  -- the terminal pair
  have hpenult : c₀ ≤ U.chi β (T - 1) x := by
    have e := U.chi_euler h0 h1.le hx (T - 1)
    rw [show T - 1 + 1 = T by omega] at e
    have a1 : U.du (U.chi β T x) ≤ U.du (1 - c₀) := U.du_le hc1' hend
    have a2 : U.du (U.chi β (T - 1) x) ≤ U.du c₀ := by
      rw [← e, hc]; exact mul_le_mul_of_nonneg_left a1 h0.le
    by_contra h
    exact absurd (U.du_lt (hspec _).1 (not_le.1 h)) (not_lt.2 a2)
  have hnn := glued_holdings_nonneg U h0 h1 hx hK hsum (by linarith)
  have hcl : ∀ t, t ≤ T → gluedC U β c₀ x T t = U.chi β t x := fun t ht => by
    unfold gluedC; simp only [ht, ↓reduceIte]
  have hcg : ∀ t, T < t → gluedC U β c₀ x T t = per2 (1 - c₀) c₀ t := fun t ht => by
    unfold gluedC; simp only [show ¬ t ≤ T by omega, ↓reduceIte]
  have hal : ∀ t, t ≤ T → gluedA U β c₀ W x T t = W + ∑ s ∈ Finset.range (t + 1), ye s -
      ∑ s ∈ Finset.range (t + 1), U.chi β s x := fun t ht => by
    unfold gluedA; simp only [ht, ↓reduceIte]
  have hag : ∀ t, T < t → gluedA U β c₀ W x T t = per2 0 (1 - c₀) t := fun t ht => by
    unfold gluedA; simp only [show ¬ t ≤ T by omega, ↓reduceIte]
  have hAT : gluedA U β c₀ W x T T = 0 := by
    rw [hal T le_rfl, sum_ye_even]; unfold runSum at hsum; rw [hsum]; ring
  have hTodd : ¬ Even (T + 1) := by rw [hT]; exact Nat.not_even_iff_odd.2 (odd_two_mul_add_one K)
  have hpos : ∀ t, 0 < gluedC U β c₀ x T t := fun t => by
    rcases le_or_gt t T with h | h
    · rw [hcl t h]; exact (hspec t).1
    · rw [hcg t h]; unfold per2; split_ifs <;> assumption
  have hann : ∀ t, (fun _ => (0 : ℝ)) t ≤ gluedA U β c₀ W x T t := fun t => by
    change 0 ≤ _
    rcases le_or_gt t T with h | h
    · rw [hal t h]; exact hnn t h
    · rw [hag t h]; unfold per2; split_ifs <;> linarith
  have hb0 : gluedC U β c₀ x T 0 + gluedA U β c₀ W x T 0 = ye 0 + W := by
    rw [hcl 0 (by omega), hal 0 (by omega)]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    ring
  have hstep : ∀ t, gluedC U β c₀ x T (t + 1) + gluedA U β c₀ W x T (t + 1) =
      ye (t + 1) + 1 * gluedA U β c₀ W x T t := by
    intro t
    rcases lt_trichotomy (t + 1) (T + 1) with h | h | h
    · rw [hcl (t + 1) (by omega), hal (t + 1) (by omega), hal t (by omega),
        Finset.sum_range_succ ye (t + 1), Finset.sum_range_succ (fun s => U.chi β s x) (t + 1)]
      ring
    · have ht : t = T := by omega
      rw [ht, hcg (T + 1) (by omega), hag (T + 1) (by omega), hAT]
      simp only [per2, ye, hTodd, ↓reduceIte]
      ring
    · rw [hcg (t + 1) (by omega), hag (t + 1) (by omega), hag t (by omega)]
      unfold ye; simp only [per2_succ, one_mul]; unfold per2; split_ifs <;> ring
  have heu : ∀ t, β * 1 * U.du (gluedC U β c₀ x T (t + 1)) ≤ U.du (gluedC U β c₀ x T t) := by
    intro t
    rcases lt_trichotomy (t + 1) (T + 1) with h | h | h
    · rw [hcl (t + 1) (by omega), hcl t (by omega), mul_one, U.chi_euler h0 h1.le hx t]
    · have ht : t = T := by omega
      rw [ht, hcg (T + 1) (by omega), hcl T le_rfl, mul_one]
      simp only [per2, hTodd, ↓reduceIte]
      exact heul
    · rw [hcg (t + 1) (by omega), hcg t (by omega), mul_one]
      simp only [per2_succ]; unfold per2
      split_ifs <;> nlinarith
  have hcs : ∀ t, (fun _ => (0 : ℝ)) t < gluedA U β c₀ W x T t →
      β * 1 * U.du (gluedC U β c₀ x T (t + 1)) = U.du (gluedC U β c₀ x T t) := by
    intro t ht
    rcases lt_trichotomy (t + 1) (T + 1) with h | h | h
    · rw [hcl (t + 1) (by omega), hcl t (by omega), mul_one, U.chi_euler h0 h1.le hx t]
    · have htT : t = T := by omega
      rw [htT, hAT] at ht; exact absurd ht (lt_irrefl 0)
    · rw [hag t (by omega)] at ht
      rw [hcg (t + 1) (by omega), hcg t (by omega), mul_one]
      simp only [per2_succ]
      unfold per2 at ht ⊢
      split_ifs at ht ⊢ with hh
      · simp at ht
      · linarith
  have htvc : Tendsto (fun t => β ^ t * (U.du (gluedC U β c₀ x T t) *
      (gluedA U β c₀ W x T t - (fun _ => (0 : ℝ)) t))) atTop (𝓝 0) := by
    set F : ℕ → ℝ := fun s => |U.du (gluedC U β c₀ x T s) *
      (gluedA U β c₀ W x T s - (fun _ => (0 : ℝ)) s)| with hF
    refine tvc_of_bounded h0.le h1
      (K := ∑ s ∈ Finset.range (T + 1), F s + |U.du c₀ * (1 - c₀)|) fun t => ?_
    have hK0 : 0 ≤ ∑ s ∈ Finset.range (T + 1), F s :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hab := abs_nonneg (U.du c₀ * (1 - c₀))
    rcases le_or_gt t T with h | h
    · have := Finset.single_le_sum (f := F) (fun s _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega : t < T + 1))
      exact le_trans this (by linarith)
    · rw [hcg t h, hag t h]; unfold per2; split_ifs
      · have e : U.du (1 - c₀) * (0 - (fun _ => (0 : ℝ)) t) = 0 := by simp
        rw [e, abs_zero]; linarith
      · have e : 1 - c₀ - (fun _ => (0 : ℝ)) t = 1 - c₀ := by simp
        rw [e]; linarith
  have hsum' : Summable (disc U β (gluedC U β c₀ x T)) := by
    have hp := (hasSum_disc_per2 U h0.le h1 (1 - c₀) c₀).summable
    have hd : Summable (fun t => disc U β (gluedC U β c₀ x T) t -
        disc U β (per2 (1 - c₀) c₀) t) := by
      apply summable_of_ne_finset_zero (s := Finset.range (T + 1))
      intro t ht
      rw [Finset.mem_range, not_lt] at ht
      simp only [disc, hcg t (by omega), sub_self]
    refine (hp.add hd).congr fun t => ?_
    ring
  exact hh_optimal_of_euler U h0.le ⟨hpos, hann, hb0.le, fun t => (hstep t).le⟩ hb0 hstep heu
    hcs htvc hsum'

/-- At the horizon the run-down holdings are exhausted. -/
theorem gluedA_horizon {c₀ W x : ℝ} {K : ℕ} (hsum : runSum U β K x = W + K) :
    gluedA U β c₀ W x (2 * K) (2 * K) = 0 := by
  unfold gluedA
  simp only [le_refl, ↓reduceIte]
  rw [sum_ye_even]
  unfold runSum at hsum
  rw [hsum]
  ring

/-- LS, pp. 1198-1199, case `u'(vS) < βu'(c₀)`: an equilibrium plan for the even agents exists.
It runs silver down over an even horizon `T = 2K ≥ 2` with strictly decreasing consumption and
`u'(c_{t-1}) = βu'(c_t)` (28.10.2), exhausts the silver at `T`, satisfies `u'(c_T) ≥ βu'(c₀)`,
and continues with `(c₀, 1 - c₀, ...)` from the odd date `T + 1`. The horizon is the smallest
even date at which the Euler inequality holds. -/
theorem commodity_case2 (h0 : 0 < β) (h1 : β < 1) {c₀ W : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hW : 0 < W) (hcase : U.du W < β * U.du c₀) :
    ∃ (K : ℕ) (x : ℝ), 1 ≤ K ∧ 0 < x ∧
      Optimal U β ye (fun _ => 1) (fun _ => 0) W (gluedC U β c₀ x (2 * K))
        (gluedA U β c₀ W x (2 * K)) ∧
      (∀ t < 2 * K, gluedC U β c₀ x (2 * K) (t + 1) < gluedC U β c₀ x (2 * K) t ∧
        U.du (gluedC U β c₀ x (2 * K) t) = β * U.du (gluedC U β c₀ x (2 * K) (t + 1))) ∧
      gluedA U β c₀ W x (2 * K) (2 * K) = 0 ∧
      β * U.du c₀ ≤ U.du (gluedC U β c₀ x (2 * K) (2 * K)) := by
  classical
  choose xs hxs0 hxs using fun k => runSum_root U h0 h1 hW k
  have hu := U.du_pos c₀ hc0
  have hex : ∃ k, β * U.du c₀ ≤ U.du (U.chi β (2 * k) (xs k)) := by
    obtain ⟨cs, hcs0, -, hcsd⟩ := U.exists_du_eq hW hcase.le
    have hhalf := U.root_gt_half h1 hc0 hc1 hc
    have hcs : c₀ < cs := by
      by_contra h
      have := U.du_le hcs0 (not_lt.1 h)
      nlinarith
    obtain ⟨k, hk⟩ := exists_nat_ge ((W - cs) / (2 * cs - 1))
    refine ⟨k, ?_⟩
    have hb : W + k ≤ cs * (2 * k + 1) := by
      rw [div_le_iff₀ (by linarith)] at hk; nlinarith
    have hmin : ((2 * k + 1 : ℕ) : ℝ) * U.chi β (2 * k) (xs k) ≤ runSum U β k (xs k) := by
      unfold runSum
      have := Finset.card_nsmul_le_sum (Finset.range (2 * k + 1)) (fun t => U.chi β t (xs k))
        (U.chi β (2 * k) (xs k)) (fun t ht => U.chi_anti h0 h1 (hxs0 k)
          (by rw [Finset.mem_range] at ht; omega))
      rwa [Finset.card_range, nsmul_eq_mul] at this
    rw [hxs k] at hmin
    push_cast at hmin
    have hle : U.chi β (2 * k) (xs k) ≤ cs := by
      by_contra h
      have : cs * (2 * k + 1) < U.chi β (2 * k) (xs k) * (2 * k + 1) :=
        mul_lt_mul_of_pos_right (not_le.1 h) (by positivity)
      nlinarith
    rw [← hcsd]
    exact U.du_le (U.chi_spec h0 h1.le (hxs0 k) _).1 hle
  set K := Nat.find hex with hKdef
  have hKspec : β * U.du c₀ ≤ U.du (U.chi β (2 * K) (xs K)) := Nat.find_spec hex
  have hK1 : 1 ≤ K := by
    by_contra h
    have hK0 : K = 0 := by omega
    rw [hK0] at hKspec
    have e0 : runSum U β 0 (xs 0) = xs 0 := by
      simp [runSum, U.chi_zero (hxs0 0)]
    have : xs 0 = W := by rw [← e0, hxs 0]; simp
    rw [mul_zero, U.chi_zero (hxs0 0), this] at hKspec
    linarith
  set j := K - 1 with hj
  have hKj : K = j + 1 := by omega
  have hmin : ¬ β * U.du c₀ ≤ U.du (U.chi β (2 * j) (xs j)) := Nat.find_min hex (by omega)
  have hx := hxs0 K
  have hend : 1 - c₀ ≤ U.chi β (2 * K) (xs K) := by
    have hspK := U.chi_spec h0 h1.le hx (2 * K)
    rcases le_or_gt (xs j) (xs K) with hxx | hxx
    · have hspj := U.chi_spec h0 h1.le (hxs0 j) (2 * j)
      have hb2 : 0 < β ^ (2 * j) := pow_pos h0 _
      have e1 : β ^ (2 * K) = β ^ (2 * j) * β ^ 2 := by rw [hKj, ← pow_add]; ring_nf
      have a1 : U.du (U.chi β (2 * K) (xs K)) ≤ U.du (xs j) / β ^ (2 * K) := by
        rw [hspK.2.2]
        exact div_le_div_of_nonneg_right (U.du_le (hxs0 j) hxx) (pow_pos h0 _).le
      have a2 : U.du (xs j) / β ^ (2 * K) < U.du (1 - c₀) := by
        rw [e1, ← div_div, ← hspj.2.2, div_lt_iff₀ (by positivity)]
        have := not_le.1 hmin
        nlinarith
      by_contra h
      have := U.du_lt (hspK.1) (not_le.1 h)
      linarith
    · have hlt : ∑ t ∈ Finset.range (2 * j + 1), U.chi β t (xs K) <
          runSum U β j (xs j) :=
        Finset.sum_lt_sum_of_nonempty Finset.nonempty_range_add_one
          fun t _ => U.chi_lt h0 h1.le hx hxx t
      have hsplit := runSum_succ U (β := β) j (xs K)
      rw [← hKj, hxs K] at hsplit
      rw [hxs j] at hlt
      unfold runSum at hsplit
      have hs : 1 < U.chi β (2 * j + 1) (xs K) + U.chi β (2 * j + 2) (xs K) := by
        have hKr : (K : ℝ) = j + 1 := by rw [hKj]; push_cast; ring
        linarith
      have e := U.chi_euler h0 h1.le hx (2 * j + 1)
      have hz := (U.chi_spec h0 h1.le hx (2 * j + 2)).1
      have := pair_gt U hc0 hc h0 hz e.symm hs
      have e2 : 2 * j + 2 = 2 * K := by omega
      rw [e2] at this
      exact this.le
  refine ⟨K, xs K, hK1, hx, glued_optimal U h0 h1 hc0 hc1 hc hx hK1 (hxs K) hend hKspec,
    fun t ht => ?_, gluedA_horizon U (hxs K), ?_⟩
  · unfold gluedC
    simp only [show t + 1 ≤ 2 * K by omega, show t ≤ 2 * K by omega, ↓reduceIte]
    exact ⟨U.chi_succ_lt h0 h1 hx t, (U.chi_euler h0 h1.le hx t).symm⟩
  · unfold gluedC
    simp only [le_refl, ↓reduceIte]
    exact hKspec

/-- LS, §28.10.1, p. 1198: for every initial silver wealth `W = vS > 0` the even agents have an
optimal plan (case 1 or case 2). -/
theorem even_optimal_exists (h0 : 0 < β) (h1 : β < 1) {c₀ W : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hW : 0 < W) :
    ∃ c a, Optimal U β ye (fun _ => 1) (fun _ => 0) W c a := by
  rcases le_or_gt (β * U.du c₀) (U.du W) with h | h
  · exact ⟨_, _, commodity_case1 U h0 h1 hc0 hc1 hc hW h⟩
  · obtain ⟨K, x, -, -, ho, -⟩ := commodity_case2 U h0 h1 hc0 hc1 hc hW h
    exact ⟨_, _, ho⟩

/-- LS, Definition 6, p. 1197: a competitive equilibrium of the commodity-money economy exists
for every `S > 0` and `v > 0`, with the odd agents' allocation `(c₀, 1 - c₀, ...)`. -/
theorem definition_6_exists (h0 : 0 < β) (h1 : β < 1) {c₀ v S : ℝ} (hc0 : 0 < c₀)
    (hc1 : c₀ < 1) (hc : U.du c₀ = β * U.du (1 - c₀)) (hv : 0 < v) (hS : 0 < S) :
    ∃ ce ae, Definition6 U β (v * S) (per2 c₀ (1 - c₀)) ce (per2 (1 - c₀) 0) ae := by
  obtain ⟨ce, ae, he⟩ := even_optimal_exists U h0 h1 hc0 hc1 hc (mul_pos hv hS)
  exact ⟨ce, ae, commodity_odd_optimal U h0 h1 hc0 hc1 hc, he⟩

/-- LS, §28.10.2, p. 1199 (virtue of fiat money): endowing the even agents also with fiat money
worth `1 - c₀` at the price level `p = M/(N(1 - c₀))` raises their time-0 wealth from `W` to
`W + (1 - c₀)` (fiat money and silver both return one), and every optimal plan at the higher
wealth is strictly better than every optimal plan at `W`; the odd agents' allocation is
unchanged, so the fiat equilibrium Pareto-dominates the commodity-money equilibrium. -/
theorem fiat_virtue {c₀ W : ℝ} (hc1 : c₀ < 1) {c a c' a' : ℕ → ℝ}
    (ho : Optimal U β ye (fun _ => 1) (fun _ => 0) W c a)
    (ho' : Optimal U β ye (fun _ => 1) (fun _ => 0) (W + (1 - c₀)) c' a') :
    ∑' t, disc U β c t < ∑' t, disc U β c' t := by
  set c'' := Function.update c 0 (c 0 + (1 - c₀)) with hc''
  have hf := ho.1
  have hpos : ∀ t, 0 < c'' t := fun t => by
    rcases t with _ | t
    · rw [hc'', Function.update_self]; linarith [hf.1 0]
    · rw [hc'', Function.update_of_ne (by omega)]; exact hf.1 _
  have hf'' : Feasible ye (fun _ => 1) (fun _ => 0) (W + (1 - c₀)) c'' a :=
    ⟨hpos, hf.2.1, by rw [hc'', Function.update_self]; linarith [hf.2.2.1], fun t => by
      rw [hc'', Function.update_of_ne (by omega)]; exact hf.2.2.2 t⟩
  have hsum := ho.2.1.hasSum.update 0 (β ^ 0 * U.u (c 0 + (1 - c₀)))
  have hdisc : Function.update (disc U β c) 0 (β ^ 0 * U.u (c 0 + (1 - c₀))) = disc U β c'' := by
    funext t
    rcases t with _ | t
    · simp [disc, hc'']
    · rw [Function.update_of_ne (by omega)]
      simp only [disc, hc'', Function.update_of_ne (by omega : t + 1 ≠ 0)]
  rw [hdisc] at hsum
  have hle := ho'.2.2 c'' a hf'' hsum.summable
  rw [hsum.tsum_eq] at hle
  have hinc := U.u_lt (hf.1 0) (by linarith : c 0 < c 0 + (1 - c₀))
  have hd0 : disc U β c 0 = U.u (c 0) := by simp [disc]
  rw [hd0, pow_zero, one_mul] at hle
  linarith

/-- LS, p. 1198: in case `u'(vS) ≥ βu'(c₀)` net exports of silver at `t = 0` are `S - (1 - c₀)/v`:
the country starts with `S` and ends the period with the odd agent's holding `m^o_0`, worth
`vm^o_0 = 1 - c₀`, while the even agent holds none. -/
theorem commodity_case1_exports {S v c₀ mo me : ℝ} (hv : 0 < v) (hmo : v * mo = 1 - c₀)
    (hme : v * me = 0) : S - (mo + me) = S - (1 - c₀) / v := by
  have hv' := hv.ne'
  have h1 : mo = (1 - c₀) / v := by field_simp; linarith
  have h2 : me = 0 := by
    rcases mul_eq_zero.1 hme with h | h
    · exact absurd h hv'
    · exact h
  rw [h1, h2, add_zero]

end LS.CreditCurrency

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises of Chapter 28

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., Exercises 28.1-28.11,
pp. 1200-1206. All eleven exercises are analytic.

* 28.1 (`exercise_28_1`): with period-three endowments the Arrow-Debreu equilibrium is
  `q_t = β^t`, `c^o = (1 + β)/(1 + β + β²)`, `c^e = β²/(1 + β + β²)`.
* 28.2 (`exercise_28_2_b`, `exercise_28_2_c`): one-period loans at `R = β⁻¹` implement the
  Arrow-Debreu allocation, which is Pareto optimal.
* 28.3 (`exercise_28_3_b`): tree prices `a^j_t = ∑_{s>t} β^{s-t}y^j_s`, constant portfolios, and
  the Arrow-Debreu allocation (short sales excluded).
* 28.4 (`exercise_28_4`): proportional transfers `(z - 1)m_{t-1}`: `p_t = zp_{t-1}`, and the
  allocation is the zero-inflation one for every `z`, so agents are indifferent across `z`.
* 28.5 (`exercise_28_5`): no equilibrium of the class (28.4.3) with `1 + τ < β`.
* 28.6 (`exercise_28_6`, `exercise_28_6_alpha_one`): log utility and initial split `α`: an
  equilibrium stationary from `t = 1` with `p₀ = H(1 + β(1 - α))/β`, `p = H(1 + β)/β`; for
  `α = 1` the even agents cannot consume at `t = 0`, so no equilibrium with positive consumption.
* 28.7 (`exercise_28_7_a`, `exercise_28_7_b`, `exercise_28_7_b_dominates`, `exercise_28_7_c`):
  autarky with storage, the fiat-money equilibrium that dominates it, and for `δ = 1` a continuum
  of stationary price levels.
* 28.8 (`exercise_28_8`, `exercise_28_8_iff`, `exercise_28_8_price_mono`): altered endowments.
* 28.9 (`exercise_28_9_b`, `exercise_28_9_c`, `exercise_28_9_c_printed`, `exercise_28_9_c_price`,
  `exercise_28_9_ef_eqm`, `exercise_28_9_e`, `exercise_28_9_e_printed`, `exercise_28_9_f`): inside
  money. **Corrections**: the printed initial debts are reversed (odd agents must owe `F` at
  `t = 0`; with the printed ones no stationary equilibrium exists), and under the printed limit
  `b_t ≥ -F/R` the rate reaches `β⁻¹` at `F = 1/(2(1 + β))`, not at `β/(1 + β)`. Part (d) is
  `exercise_28_9_c` at `F = (1 - c₀)/2`, where real balances `1 - c₀ - 2F` vanish.
* 28.10 (`exercise_28_10`): the time-0 return `r ∈ (x + F, 1)` on currency and loans.
* 28.11 (`exercise_28_11`, `exercise_28_11_quantity_theory_fails`): the real-bills experiment;
  the price level does not depend on `Δ`.

Tools: `upd_optimal` (plans that are period-two from `t = 1`), `hh_budget_binds` (optimal plans
exhaust their budgets), `split_optimal2`, `unused_optimal2`, `inside_odd_single`,
`inside_even_single`.
-/

open Filter Topology

namespace LS.CreditCurrency

variable (U : Utility) {β : ℝ}

/-- A plan that is period-two from `t = 1` on, with its own date-0 values (consumption, holdings,
return and bound), is optimal when it meets its budgets and Euler conditions. -/
theorem upd_optimal (h0 : 0 ≤ β) (h1 : β < 1) {Y0 Y1 C0 C1 A0 A1 Rb Lb c00 a00 R0 L0 w : ℝ}
    (hC0 : 0 < C0) (hC1 : 0 < C1) (hc00 : 0 < c00) (hA0 : Lb ≤ A0) (hA1 : Lb ≤ A1)
    (ha00 : L0 ≤ a00) (hw : c00 + a00 = Y0 + w) (hb10 : C1 + A1 = Y1 + R0 * a00)
    (hb0 : C0 + A0 = Y0 + Rb * A1) (hb1 : C1 + A1 = Y1 + Rb * A0)
    (he00 : β * R0 * U.du C1 ≤ U.du c00) (hs00 : L0 < a00 → β * R0 * U.du C1 = U.du c00)
    (he0 : β * Rb * U.du C1 ≤ U.du C0) (hs0 : Lb < A0 → β * Rb * U.du C1 = U.du C0)
    (he1 : β * Rb * U.du C0 ≤ U.du C1) (hs1 : Lb < A1 → β * Rb * U.du C0 = U.du C1) :
    Optimal U β (per2 Y0 Y1) (Function.update (fun _ => Rb) 0 R0)
      (Function.update (fun _ => Lb) 0 L0) w (Function.update (per2 C0 C1) 0 c00)
      (Function.update (per2 A0 A1) 0 a00) := by
  set c := Function.update (per2 C0 C1) 0 c00 with hc
  set a := Function.update (per2 A0 A1) 0 a00 with ha
  set R := Function.update (fun _ : ℕ => Rb) 0 R0 with hR
  set L := Function.update (fun _ : ℕ => Lb) 0 L0 with hL
  have c0 : c 0 = c00 := by rw [hc, Function.update_self]
  have cs : ∀ t, c (t + 1) = per2 C0 C1 (t + 1) := fun t => by
    rw [hc, Function.update_of_ne (by omega)]
  have a0 : a 0 = a00 := by rw [ha, Function.update_self]
  have as : ∀ t, a (t + 1) = per2 A0 A1 (t + 1) := fun t => by
    rw [ha, Function.update_of_ne (by omega)]
  have R0' : R 0 = R0 := by rw [hR, Function.update_self]
  have Rs : ∀ t, R (t + 1) = Rb := fun t => by rw [hR, Function.update_of_ne (by omega)]
  have L0' : L 0 = L0 := by rw [hL, Function.update_self]
  have Ls : ∀ t, L (t + 1) = Lb := fun t => by rw [hL, Function.update_of_ne (by omega)]
  have hpos : ∀ t, 0 < c t := fun t => by
    rcases t with _ | t
    · rw [c0]; exact hc00
    · rw [cs]; unfold per2; split_ifs <;> assumption
  have hLa : ∀ t, L t ≤ a t := fun t => by
    rcases t with _ | t
    · rw [L0', a0]; exact ha00
    · rw [Ls, as]; unfold per2; split_ifs <;> assumption
  have hstep : ∀ t, c (t + 1) + a (t + 1) = per2 Y0 Y1 (t + 1) + R t * a t := by
    intro t
    rcases t with _ | t
    · rw [cs, as, R0', a0]; simp only [zero_add, per2_succ, per2_zero]; exact hb10
    · rw [cs, as, Rs, as]; simp only [per2_succ]; unfold per2; split_ifs <;> linarith
  have hb00 : c 0 + a 0 = per2 Y0 Y1 0 + w := by rw [c0, a0, per2_zero]; exact hw
  have hf : Feasible (per2 Y0 Y1) R L w c a := ⟨hpos, hLa, hb00.le, fun t => (hstep t).le⟩
  have hsum : Summable (disc U β c) := by
    have h := (hasSum_disc_per2 U h0 h1 C0 C1).update 0 (β ^ 0 * U.u c00)
    refine h.summable.congr fun t => ?_
    rcases t with _ | t
    · simp [disc, c0]
    · rw [Function.update_of_ne (by omega)]; simp only [disc, cs]
  refine hh_optimal_of_euler U h0 hf hb00 hstep (fun t => ?_) (fun t ht => ?_) ?_ hsum
  · rcases t with _ | t
    · rw [R0', c0, cs, per2_succ, per2_zero]; exact he00
    · rw [Rs, cs, cs]; simp only [per2_succ]; unfold per2; split_ifs <;> assumption
  · rcases t with _ | t
    · rw [L0', a0] at ht; rw [R0', c0, cs, per2_succ, per2_zero]; exact hs00 ht
    · rw [Ls, as] at ht; rw [Rs, cs, cs]; simp only [per2_succ] at ht ⊢; unfold per2 at ht ⊢
      split_ifs at ht ⊢
      · exact hs1 ht
      · exact hs0 ht
  · refine tvc_of_bounded h0 h1 (K := |U.du c00 * (a00 - L0)| + |U.du C0 * (A0 - Lb)| +
      |U.du C1 * (A1 - Lb)|) fun t => ?_
    have := abs_nonneg (U.du c00 * (a00 - L0))
    have := abs_nonneg (U.du C0 * (A0 - Lb))
    have := abs_nonneg (U.du C1 * (A1 - Lb))
    rcases t with _ | t
    · rw [c0, a0, L0']; linarith
    · rw [cs, as, Ls]; simp only [per2_succ]; unfold per2; split_ifs <;> linarith

/-- An optimal plan exhausts its budget at every date (utility is strictly increasing). -/
theorem hh_budget_binds {y R L : ℕ → ℝ} {w : ℝ} {c a : ℕ → ℝ} (hβ : 0 < β)
    (ho : Optimal U β y R L w c a) :
    c 0 + a 0 = y 0 + w ∧ ∀ t, c (t + 1) + a (t + 1) = y (t + 1) + R t * a t := by
  have hf := ho.1
  have key : ∀ s : ℕ, ∀ d : ℝ, 0 < d → Feasible y R L w (Function.update c s (c s + d)) a →
      False := by
    intro s d hd hf'
    have hsum := ho.2.1.hasSum.update s (β ^ s * U.u (c s + d))
    have hdisc : Function.update (disc U β c) s (β ^ s * U.u (c s + d)) =
        disc U β (Function.update c s (c s + d)) := by
      funext t
      by_cases h : t = s
      · subst h; simp [disc]
      · rw [Function.update_of_ne h]; simp [disc, Function.update_of_ne h]
    rw [hdisc] at hsum
    have hle := ho.2.2 _ a hf' hsum.summable
    rw [hsum.tsum_eq] at hle
    have hinc := U.u_lt (hf.1 s) (by linarith : c s < c s + d)
    have hbs := pow_pos hβ s
    have : disc U β c s = β ^ s * U.u (c s) := rfl
    nlinarith
  refine ⟨?_, fun t => ?_⟩
  · by_contra hne
    have hlt : c 0 + a 0 < y 0 + w := lt_of_le_of_ne hf.2.2.1 hne
    refine key 0 (y 0 + w - (c 0 + a 0)) (by linarith) ⟨fun s => ?_, hf.2.1, ?_, fun s => ?_⟩
    · by_cases h : s = 0
      · subst h; rw [Function.update_self]; linarith [hf.1 0]
      · rw [Function.update_of_ne h]; exact hf.1 s
    · rw [Function.update_self]; linarith
    · rw [Function.update_of_ne (by omega)]; exact hf.2.2.2 s
  · by_contra hne
    have hlt := lt_of_le_of_ne (hf.2.2.2 t) hne
    refine key (t + 1) (y (t + 1) + R t * a t - (c (t + 1) + a (t + 1))) (by linarith)
      ⟨fun s => ?_, hf.2.1, ?_, fun s => ?_⟩
    · by_cases h : s = t + 1
      · subst h; rw [Function.update_self]; linarith [hf.1 (t + 1)]
      · rw [Function.update_of_ne h]; exact hf.1 s
    · rw [Function.update_of_ne (by omega)]; exact hf.2.2.1
    · by_cases h : s = t
      · subst h; rw [Function.update_self]; linarith
      · rw [Function.update_of_ne (by omega)]; exact hf.2.2.2 s

omit U in
/-- With equal returns, two holdings respecting their own bounds whose total is a feasible
one-asset plan form a feasible two-asset plan. -/
theorem feasible2_of_agg' {y R₁ R₂ L₁ L₂ : ℕ → ℝ} {w : ℝ} (hR : ∀ t, R₂ t = R₁ t)
    {c a₁ a₂ : ℕ → ℝ} (h : Feasible y R₁ (fun t => L₁ t + L₂ t) w c (fun t => a₁ t + a₂ t))
    (h1 : ∀ t, L₁ t ≤ a₁ t) (h2 : ∀ t, L₂ t ≤ a₂ t) :
    Feasible2 y R₁ R₂ L₁ L₂ w c a₁ a₂ := by
  obtain ⟨hc, -, h0, hs⟩ := h
  refine ⟨hc, h1, h2, by linarith, fun t => ?_⟩
  have := hs t
  rw [hR t]
  linarith

/-- The odd endowment of Exercise 28.1, `1, 1, 0, 1, 1, 0, ...`. -/
noncomputable def yo3 (t : ℕ) : ℝ := if t % 3 = 2 then 0 else 1

/-- The even endowment of Exercise 28.1, `0, 0, 1, 0, 0, 1, ...`. -/
noncomputable def ye3 (t : ℕ) : ℝ := if t % 3 = 2 then 1 else 0

/-- `∑ β^t ye3 t = β²/(1 - β³)`. -/
theorem hasSum_ye3 (h0 : 0 ≤ β) (h1 : β < 1) :
    HasSum (fun t => β ^ t * ye3 t) (β ^ 2 / (1 - β ^ 3)) := by
  have hb3 : β ^ 3 < 1 := by
    have : β ^ 3 ≤ β := by nlinarith [pow_le_one₀ h0 h1.le (n := 2)]
    linarith
  have hg := (hasSum_geometric_of_lt_one (pow_nonneg h0 3) hb3).mul_left (β ^ 2)
  have hinj : Function.Injective (fun k : ℕ => 3 * k + 2) := fun a b h => by simp at h; omega
  rw [← hinj.hasSum_iff]
  · have e : ((fun t => β ^ t * ye3 t) ∘ fun k : ℕ => 3 * k + 2) =
        fun k => β ^ 2 * (β ^ 3) ^ k := by
      funext k
      simp only [Function.comp_apply, ye3, show (3 * k + 2) % 3 = 2 by omega, ↓reduceIte,
        mul_one]
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [e, div_eq_mul_inv]
    exact hg
  · intro t ht
    simp only [ye3]
    split_ifs with h
    · exact absurd ⟨t / 3, by simp; omega⟩ ht
    · ring

/-- `∑ β^t yo3 t = (1 + β)/(1 - β³)`. -/
theorem hasSum_yo3 (h0 : 0 ≤ β) (h1 : β < 1) :
    HasSum (fun t => β ^ t * yo3 t) ((1 + β) / (1 - β ^ 3)) := by
  have hg := hasSum_geometric_of_lt_one h0 h1
  have h3 := (hg.sub (hasSum_ye3 h0 h1))
  have e : (fun t => β ^ t - β ^ t * ye3 t) = fun t => β ^ t * yo3 t := by
    funext t; simp only [ye3, yo3]; split_ifs <;> ring
  rw [e] at h3
  convert h3 using 1
  have hb : (1 : ℝ) - β ≠ 0 := by linarith
  have hb3 : (1 : ℝ) - β ^ 3 = (1 - β) * (1 + β + β ^ 2) := by ring
  have hq : (0 : ℝ) < 1 + β + β ^ 2 := by positivity
  rw [hb3]
  field_simp
  ring

/-- LS, Exercise 28.1, p. 1200: with endowments `1, 1, 0, ...` and `0, 0, 1, ...`, the prices
`q_t = β^t` with `c^o = (1 + β)/(1 + β + β²)` and `c^e = β²/(1 + β + β²)` are an Arrow-Debreu
equilibrium. -/
theorem exercise_28_1 (h0 : 0 < β) (h1 : β < 1) :
    ADOptimal U β (fun t => β ^ t) (∑' t, β ^ t * yo3 t) (fun _ => (1 + β) / (1 + β + β ^ 2)) ∧
      ADOptimal U β (fun t => β ^ t) (∑' t, β ^ t * ye3 t)
        (fun _ => β ^ 2 / (1 + β + β ^ 2)) ∧
      (1 + β) / (1 + β + β ^ 2) + β ^ 2 / (1 + β + β ^ 2) = 1 := by
  have hq : (0 : ℝ) < 1 + β + β ^ 2 := by positivity
  have hb : (1 : ℝ) - β ≠ 0 := by linarith
  have hb3 : (1 : ℝ) - β ^ 3 = (1 - β) * (1 + β + β ^ 2) := by ring
  refine ⟨?_, ?_, by field_simp⟩
  · rw [(hasSum_yo3 h0.le h1).tsum_eq]
    refine ad_optimal_of_foc U h0.le (μ := U.du ((1 + β) / (1 + β + β ^ 2)))
      (U.du_pos _ (by positivity)) (fun _ => by positivity) (fun t => by ring)
      (hasSum_const h0.le h1 _).summable ?_ (hasSum_disc_const U h0.le h1 _).summable
    rw [(hasSum_const h0.le h1 _).tsum_eq, hb3]
    field_simp
  · rw [(hasSum_ye3 h0.le h1).tsum_eq]
    refine ad_optimal_of_foc U h0.le (μ := U.du (β ^ 2 / (1 + β + β ^ 2)))
      (U.du_pos _ (by positivity)) (fun _ => by positivity) (fun t => by ring)
      (hasSum_const h0.le h1 _).summable ?_ (hasSum_disc_const U h0.le h1 _).summable
    rw [(hasSum_const h0.le h1 _).tsum_eq, hb3]
    field_simp

/-- LS, Exercise 28.2(a), p. 1201: a competitive equilibrium with one-period consumption loans
(Arrow-Debreu prices `q_t` with `q_{t+1}R_t = q_t`, optimal plans under the no-Ponzi condition,
and clearing of goods and loans). -/
def LoanEquilibrium (U : Utility) (β : ℝ) (R q co ce bo be : ℕ → ℝ) : Prop :=
  (∀ t, 0 < q t) ∧ (∀ t, q (t + 1) * R t = q t) ∧ LoanOptimal U β yo R q co bo ∧
    LoanOptimal U β ye R q ce be ∧ (∀ t, co t + ce t = 1) ∧ ∀ t, bo t + be t = 0

/-- LS, Exercise 28.2(b), p. 1201: `R_t = β⁻¹`, `c^o = 1/(1 + β)`, `c^e = β/(1 + β)`, with the
odd agents lending `β/(1 + β)` at even dates and nothing at odd dates, is an equilibrium with
one-period loans. -/
theorem exercise_28_2_b (h0 : 0 < β) (h1 : β < 1) :
    LoanEquilibrium U β (fun _ => β⁻¹) (fun t => β ^ t) (fun _ => 1 / (1 + β))
      (fun _ => β / (1 + β)) (per2 (β / (1 + β)) 0) (per2 (-(β / (1 + β))) 0) := by
  have hq : ∀ t, (0 : ℝ) < β ^ t := fun t => pow_pos h0 t
  have hR : ∀ t, β ^ (t + 1) * β⁻¹ = β ^ t := fun t => by rw [pow_succ]; field_simp
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hE := definition_1_equilibrium U h0 h1
  have hyo : ∀ t, 0 ≤ yo t := fun t => by unfold yo per2; split_ifs <;> norm_num
  have hye : ∀ t, 0 ≤ ye t := fun t => by unfold ye per2; split_ifs <;> norm_num
  have np : ∀ A : ℝ, NoPonzi (fun t => β ^ t) (per2 A 0) := by
    intro A ε hε
    have hl := tvc_of_bounded h0.le h1 (f := per2 A 0) (K := |A|) (fun t => by
      unfold per2; split_ifs <;> simp)
    filter_upwards [hl.eventually (Ioi_mem_nhds (by linarith : -ε < 0))] with T hT
    exact le_of_lt hT
  have fo : LoanFeasible yo (fun _ => β⁻¹) (fun _ => 1 / (1 + β)) (per2 (β / (1 + β)) 0) := by
    refine ⟨fun _ => by positivity, by simp [yo]; field_simp; ring_nf; rfl, fun t => ?_⟩
    simp only [yo, per2_succ]; unfold per2; split_ifs
    · field_simp; ring_nf; rfl
    · field_simp; linarith
  have fe : LoanFeasible ye (fun _ => β⁻¹) (fun _ => β / (1 + β))
      (per2 (-(β / (1 + β))) 0) := by
    refine ⟨fun _ => by positivity, by simp [ye], fun t => ?_⟩
    simp only [ye, per2_succ]; unfold per2; split_ifs
    · field_simp; ring_nf; rfl
    · field_simp; linarith
  refine ⟨hq, hR, ?_, ?_, fun t => by field_simp, fun t => by unfold per2; split_ifs <;> ring⟩
  · exact loan_optimal_of_ad U hq hR hyo (ad_value_odd h0.le h1).summable hE.1 fo (np _)
  · exact loan_optimal_of_ad U hq hR hye (ad_value_even h0.le h1).summable hE.2.1 fe (np _)

/-- LS, Exercise 28.2(c), p. 1201: the loan-market allocation is the Arrow-Debreu allocation of
§28.3.2, and it is Pareto optimal. -/
theorem exercise_28_2_c (h0 : 0 < β) (h1 : β < 1) {co ce : ℕ → ℝ} (hf : ParetoFeasible co ce)
    (hso : Summable (disc U β co)) (hse : Summable (disc U β ce))
    (ho : U.u (1 / (1 + β)) / (1 - β) ≤ ∑' t, disc U β co t)
    (he : U.u (β / (1 + β)) / (1 - β) ≤ ∑' t, disc U β ce t) :
    ∑' t, disc U β co t = U.u (1 / (1 + β)) / (1 - β) ∧
      ∑' t, disc U β ce t = U.u (β / (1 + β)) / (1 - β) :=
  ad_pareto_optimal U h0 h1 hf hso hse ho he

/-- LS, Exercise 28.3(a), p. 1201: the stock-market budgets
`c_t + a^o_ts^o_t + a^e_ts^e_t ≤ (a^o_t + y^o_t)s^o_{t-1} + (a^e_t + y^e_t)s^e_{t-1}` with
nonnegative share holdings (short sales excluded). -/
def StockFeasible (ao ae : ℕ → ℝ) (soi sei : ℝ) (c so se : ℕ → ℝ) : Prop :=
  (∀ t, 0 < c t) ∧ (∀ t, 0 ≤ so t) ∧ (∀ t, 0 ≤ se t) ∧
    c 0 + ao 0 * so 0 + ae 0 * se 0 ≤ (ao 0 + yo 0) * soi + (ae 0 + ye 0) * sei ∧
    ∀ t, c (t + 1) + ao (t + 1) * so (t + 1) + ae (t + 1) * se (t + 1) ≤
      (ao (t + 1) + yo (t + 1)) * so t + (ae (t + 1) + ye (t + 1)) * se t

/-- Optimality in the stock-market economy. -/
def StockOptimal (U : Utility) (β : ℝ) (ao ae : ℕ → ℝ) (soi sei : ℝ) (c so se : ℕ → ℝ) :
    Prop :=
  StockFeasible ao ae soi sei c so se ∧ Summable (disc U β c) ∧
    ∀ c' so' se', StockFeasible ao ae soi sei c' so' se' → Summable (disc U β c') →
      ∑' t, disc U β c' t ≤ ∑' t, disc U β c t

/-- With tree prices `q_ta^j_t = q_{t+1}(a^j_{t+1} + y^j_{t+1})`, every stock-market plan meets
the Arrow-Debreu budget with wealth `(a^o_0 + y^o_0)s^o_{-1} + (a^e_0 + y^e_0)s^e_{-1}`. -/
theorem stock_to_ad {q ao ae : ℕ → ℝ} {soi sei : ℝ} {c so se : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hq0 : q 0 = 1) (hao : ∀ t, 0 ≤ ao t) (hae : ∀ t, 0 ≤ ae t)
    (hpo : ∀ t, q t * ao t = q (t + 1) * (ao (t + 1) + yo (t + 1)))
    (hpe : ∀ t, q t * ae t = q (t + 1) * (ae (t + 1) + ye (t + 1)))
    (hf : StockFeasible ao ae soi sei c so se) :
    Summable (fun t => q t * c t) ∧
      ∑' t, q t * c t ≤ (ao 0 + yo 0) * soi + (ae 0 + ye 0) * sei := by
  obtain ⟨hc, hso, hse, h0, hs⟩ := hf
  have hyo : ∀ t, 0 ≤ yo t := fun t => by unfold yo per2; split_ifs <;> norm_num
  have hye : ∀ t, 0 ≤ ye t := fun t => by unfold ye per2; split_ifs <;> norm_num
  have hVn : ∀ t, 0 ≤ (ao (t + 1) + yo (t + 1)) * so t + (ae (t + 1) + ye (t + 1)) * se t :=
    fun t => add_nonneg (mul_nonneg (add_nonneg (hao _) (hyo _)) (hso t))
      (mul_nonneg (add_nonneg (hae _) (hye _)) (hse t))
  have key : ∀ T, ∑ s ∈ Finset.range (T + 1), q s * c s + q (T + 1) *
      ((ao (T + 1) + yo (T + 1)) * so T + (ae (T + 1) + ye (T + 1)) * se T) ≤
      (ao 0 + yo 0) * soi + (ae 0 + ye 0) * sei := by
    intro T
    induction T with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, hq0, one_mul]
      have e1 := hpo 0
      have e2 := hpe 0
      rw [hq0, one_mul, zero_add] at e1 e2
      have k : q 1 * ((ao 1 + yo 1) * so 0 + (ae 1 + ye 1) * se 0) =
          ao 0 * so 0 + ae 0 * se 0 := by rw [e1, e2]; ring
      linarith
    | succ T ih =>
      rw [Finset.sum_range_succ]
      have h := mul_le_mul_of_nonneg_left (hs T) (hq (T + 1)).le
      have e1 := hpo (T + 1)
      have e2 := hpe (T + 1)
      have k : q (T + 1 + 1) * ((ao (T + 1 + 1) + yo (T + 1 + 1)) * so (T + 1) +
          (ae (T + 1 + 1) + ye (T + 1 + 1)) * se (T + 1)) =
          q (T + 1) * ao (T + 1) * so (T + 1) + q (T + 1) * ae (T + 1) * se (T + 1) := by
        linear_combination (-(so (T + 1))) * e1 - (se (T + 1)) * e2
      have h' : q (T + 1) * (c (T + 1) + ao (T + 1) * so (T + 1) + ae (T + 1) * se (T + 1)) =
          q (T + 1) * c (T + 1) + q (T + 1) * ao (T + 1) * so (T + 1) +
            q (T + 1) * ae (T + 1) * se (T + 1) := by ring
      linarith
  have hbd : ∀ n, ∑ s ∈ Finset.range n, q s * c s ≤ (ao 0 + yo 0) * soi + (ae 0 + ye 0) * sei := by
    intro n
    have h1 : ∑ s ∈ Finset.range n, q s * c s ≤ ∑ s ∈ Finset.range (n + 1), q s * c s :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun t _ _ => (mul_pos (hq t) (hc t)).le)
    have h2 := mul_nonneg (hq (n + 1)).le (hVn n)
    linarith [key n]
  have hnn : ∀ t, 0 ≤ q t * c t := fun t => (mul_pos (hq t) (hc t)).le
  have hsum := summable_of_sum_range_le hnn hbd
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hbd⟩

/-- LS, Exercise 28.3(b)-(c), p. 1201: with tree prices
`a^o = (β²/(1 - β²), β/(1 - β²), ...)` and `a^e = (β/(1 - β²), β²/(1 - β²), ...)`, the odd agents
holding the constant share `1/(1 + β)` of each tree and the even agents `β/(1 + β)` is an
equilibrium of the stock-market economy, and its allocation is the Arrow-Debreu allocation. -/
theorem exercise_28_3_b (h0 : 0 < β) (h1 : β < 1) :
    StockOptimal U β (per2 (β ^ 2 / (1 - β ^ 2)) (β / (1 - β ^ 2)))
        (per2 (β / (1 - β ^ 2)) (β ^ 2 / (1 - β ^ 2))) 1 0 (fun _ => 1 / (1 + β))
        (fun _ => 1 / (1 + β)) (fun _ => 1 / (1 + β)) ∧
      StockOptimal U β (per2 (β ^ 2 / (1 - β ^ 2)) (β / (1 - β ^ 2)))
        (per2 (β / (1 - β ^ 2)) (β ^ 2 / (1 - β ^ 2))) 0 1 (fun _ => β / (1 + β))
        (fun _ => β / (1 + β)) (fun _ => β / (1 + β)) ∧
      1 / (1 + β) + β / (1 + β) = 1 := by
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hb2 : (0 : ℝ) < 1 - β ^ 2 := by nlinarith
  have hb1 : (1 : ℝ) - β ≠ 0 := by linarith
  set ao := per2 (β ^ 2 / (1 - β ^ 2)) (β / (1 - β ^ 2)) with hao
  set ae := per2 (β / (1 - β ^ 2)) (β ^ 2 / (1 - β ^ 2)) with hae
  have hq : ∀ t, (0 : ℝ) < β ^ t := fun t => pow_pos h0 t
  have aon : ∀ t, 0 ≤ ao t := fun t => by rw [hao]; unfold per2; split_ifs <;> positivity
  have aen : ∀ t, 0 ≤ ae t := fun t => by rw [hae]; unfold per2; split_ifs <;> positivity
  have hpo : ∀ t, β ^ t * ao t = β ^ (t + 1) * (ao (t + 1) + yo (t + 1)) := fun t => by
    rw [hao]; simp only [yo, per2_succ, pow_succ]; unfold per2; split_ifs
    · field_simp; ring
    · field_simp; ring
  have hpe : ∀ t, β ^ t * ae t = β ^ (t + 1) * (ae (t + 1) + ye (t + 1)) := fun t => by
    rw [hae]; simp only [ye, per2_succ, pow_succ]; unfold per2; split_ifs
    · field_simp; ring
    · field_simp; ring
  have hE := definition_1_equilibrium U h0 h1
  have hsum : ∀ t, ao t + ae t = β / (1 - β) := fun t => by
    rw [hao, hae]; unfold per2
    have : (1 : ℝ) - β ^ 2 = (1 - β) * (1 + β) := by ring
    split_ifs
    · rw [this]; field_simp; ring
    · rw [this]; field_simp
  have hyy := yo_add_ye
  have stock : ∀ (θ soi sei : ℝ), 0 < θ → θ / (1 - β) = (ao 0 + yo 0) * soi + (ae 0 + ye 0) * sei →
      StockFeasible ao ae soi sei (fun _ => θ) (fun _ => θ) (fun _ => θ) := by
    intro θ soi sei hθ hw
    refine ⟨fun _ => hθ, fun _ => hθ.le, fun _ => hθ.le, ?_, fun t => ?_⟩
    · rw [← hw]
      have := hsum 0
      have e : θ + ao 0 * θ + ae 0 * θ = θ * (1 + (ao 0 + ae 0)) := by ring
      rw [e, this]; field_simp; ring_nf; rfl
    · have := hsum (t + 1)
      have := hyy (t + 1)
      nlinarith
  refine ⟨⟨stock _ 1 0 (by positivity) ?_, hE.1.2.2.2.1, fun c' so' se' hf hs => ?_⟩,
    ⟨stock _ 0 1 (by positivity) ?_, hE.2.1.2.2.2.1, fun c' so' se' hf hs => ?_⟩,
    by field_simp⟩
  · rw [hao, hae]; simp only [per2_zero, yo, ye]
    have : (1 : ℝ) - β ^ 2 = (1 - β) * (1 + β) := by ring
    rw [this]; field_simp; ring
  · obtain ⟨h2, h3⟩ := stock_to_ad hq (by simp) aon aen hpo hpe hf
    refine hE.1.2.2.2.2 c' hf.1 h2 ?_ hs
    rw [(ad_value_odd h0.le h1).tsum_eq]
    have e : (ao 0 + yo 0) * 1 + (ae 0 + ye 0) * 0 = 1 / (1 - β ^ 2) := by
      rw [hao]; simp only [per2_zero, yo]; field_simp; ring
    linarith
  · rw [hao, hae]; simp only [per2_zero, yo, ye]
    have : (1 : ℝ) - β ^ 2 = (1 - β) * (1 + β) := by ring
    rw [this]; field_simp; ring
  · obtain ⟨h2, h3⟩ := stock_to_ad hq (by simp) aon aen hpo hpe hf
    refine hE.2.1.2.2.2.2 c' hf.1 h2 ?_ hs
    rw [(ad_value_even h0.le h1).tsum_eq]
    have e : (ao 0 + yo 0) * 0 + (ae 0 + ye 0) * 1 = β / (1 - β ^ 2) := by
      rw [hae]; simp only [per2_zero, ye]; ring
    linarith

/-- LS, Exercise 28.4(a)-(b), p. 1202: with `M_t = zM_{t-1}` and transfers `(z - 1)m^h_{t-1}`
proportional to holdings, for every `z > 0` the periodic allocation (28.4.3) with `c₀` the root of
(28.4.4), `p_t = z^tp₀`, `p₀ = zM_{-1}/(N(1 - c₀))`, is an equilibrium: the real return on money
is `zp_t/p_{t+1} = 1`, so the allocation, and each type's utility, do not depend on `z`. -/
theorem exercise_28_4 (h0 : 0 < β) (h1 : β < 1) {c₀ MN z : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hMN : 0 < MN) (hz : 0 < z) :
    (∀ t, 0 < z ^ t * (z * MN / (1 - c₀))) ∧
      NominalOptimal U β (fun t => z ^ t * (z * MN / (1 - c₀))) yo (fun _ => 0) z 0
        (per2 c₀ (1 - c₀)) (fun t => per2 1 0 t * (z ^ (t + 1) * MN)) ∧
      NominalOptimal U β (fun t => z ^ t * (z * MN / (1 - c₀))) ye (fun _ => 0) z MN
        (per2 (1 - c₀) c₀) (fun t => per2 0 1 t * (z ^ (t + 1) * MN)) ∧
      (∀ t, per2 c₀ (1 - c₀) t + per2 (1 - c₀) c₀ t = 1) ∧
      ∀ t, per2 1 0 t * (z ^ (t + 1) * MN) + per2 0 1 t * (z ^ (t + 1) * MN) =
        z ^ (t + 1) * MN := by
  have hc1' : 0 < 1 - c₀ := by linarith
  set p₀ := z * MN / (1 - c₀) with hp₀
  have hp0 : 0 < p₀ := by positivity
  have hp : ∀ t, 0 < z ^ t * p₀ := fun t => by positivity
  have hret : (fun t : ℕ => z * (z ^ t * p₀) / (z ^ (t + 1) * p₀)) = fun _ => 1 := by
    funext t; rw [pow_succ]; have := (pow_pos hz t).ne'; field_simp
  have hhold : ∀ A B : ℝ, (fun t => per2 A B t * (z ^ (t + 1) * MN) / (z ^ t * p₀)) =
      per2 (A * (1 - c₀)) (B * (1 - c₀)) := by
    intro A B; funext t; rw [pow_succ, hp₀]; have := (pow_pos hz t).ne'
    unfold per2; split_ifs <;> field_simp
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  refine ⟨hp, ?_, ?_, fun t => by unfold per2; split_ifs <;> ring,
    fun t => by unfold per2; split_ifs <;> ring⟩
  · rw [nominalOptimal_iff U hp, real_income_zero, hret, hhold]
    simp only [one_mul, zero_mul, mul_zero, zero_div]
    unfold yo
    exact per2_optimal U h0.le h1 hc0 hc1' hc1'.le le_rfl (by ring) (by ring) (by ring)
      (by nlinarith) (fun _ => by linarith) (by nlinarith) (fun h => absurd h (lt_irrefl 0))
  · rw [nominalOptimal_iff U hp, real_income_zero, hret, hhold]
    simp only [one_mul, zero_mul, pow_zero]
    unfold ye
    exact per2_optimal U h0.le h1 hc1' hc0 le_rfl hc1'.le (by rw [hp₀]; field_simp; ring)
      (by ring) (by ring) (by nlinarith) (fun h => absurd h (lt_irrefl 0)) (by nlinarith)
      (fun _ => by linarith)

/-- LS, Exercise 28.5, p. 1202: if `1 + τ < β` there is no equilibrium with an allocation of the
class (28.4.3), prices `p_t = (1 + τ)^tp₀`, and odd agents holding money at `t = 0`. -/
theorem exercise_28_5 (h0 : 0 < β) {τ c₀ MN p₀ : ℝ} (hτ : 0 < 1 + τ) (hlt : 1 + τ < β)
    {mo me : ℕ → ℝ} (hmo : 0 < mo 0) :
    ¬ FriedmanEqm U β τ MN (fun t => (1 + τ) ^ t * p₀) (per2 c₀ (1 - c₀)) (per2 (1 - c₀) c₀)
      mo me 0 MN := fun hE => by
  have := (friedman_necessary U h0 hτ hE hmo).2.2
  linarith

/-- LS, Exercise 28.6, p. 1202-1203: with log utility and initial currency `αH` for odd and
`(1 - α)H` for even agents, `α ∈ [0, 1)`, there is an equilibrium that is stationary from `t = 1`:
`c₀ = 1/(1 + β)`, `p_t = H(1 + β)/β` for `t ≥ 1`, `p₀ = H(1 + β(1 - α))/β`,
`c^o_0 = 1/(1 + β(1 - α))` and `c^e_0 = β(1 - α)/(1 + β(1 - α))`. -/
theorem exercise_28_6 (h0 : 0 < β) (h1 : β < 1) {α H : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hH : 0 < H) :
    Definition3 logUtility β H
      (Function.update (fun _ => H * (1 + β) / β) 0 (H * (1 + β * (1 - α)) / β))
      (Function.update (per2 (1 / (1 + β)) (1 - 1 / (1 + β))) 0 (1 / (1 + β * (1 - α))))
      (Function.update (per2 (1 - 1 / (1 + β)) (1 / (1 + β))) 0
        (β * (1 - α) / (1 + β * (1 - α))))
      (per2 H 0) (per2 0 H) (α * H) ((1 - α) * H) := by
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hα' : 0 < 1 - α := by linarith
  have hd : (0 : ℝ) < 1 + β * (1 - α) := by positivity
  set P := H * (1 + β) / β with hP
  set p₀ := H * (1 + β * (1 - α)) / β with hp₀
  have hPp : 0 < P := by positivity
  have hp0 : 0 < p₀ := by positivity
  set p := Function.update (fun _ : ℕ => P) 0 p₀ with hpd
  have hp : ∀ t, 0 < p t := fun t => by
    rcases t with _ | t
    · rw [hpd, Function.update_self]; exact hp0
    · rw [hpd, Function.update_of_ne (by omega)]; exact hPp
  set c₀ := 1 / (1 + β) with hc₀
  have hc1 : 1 - c₀ = β / (1 + β) := by rw [hc₀]; field_simp; ring
  have hc0p : 0 < c₀ := by positivity
  have hc1p : 0 < 1 - c₀ := by rw [hc1]; positivity
  have hdu : ∀ x, logUtility.du x = x⁻¹ := fun x => rfl
  have hret : (fun t => (1 : ℝ) * p t / p (t + 1)) =
      Function.update (fun _ => (1 : ℝ)) 0 (p₀ / P) := by
    funext t
    rcases t with _ | t
    · rw [hpd, Function.update_self, Function.update_of_ne (by omega), Function.update_self]; ring
    · rw [hpd, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]; field_simp
  have hhold : ∀ A B : ℝ, (fun t => per2 A B t / p t) =
      Function.update (per2 (A / P) (B / P)) 0 (A / p₀) := by
    intro A B; funext t
    rcases t with _ | t
    · rw [hpd, Function.update_self, Function.update_self, per2_zero]
    · rw [hpd, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      unfold per2; split_ifs <;> rfl
  have hL : Function.update (fun _ : ℕ => (0 : ℝ)) 0 0 = fun _ => 0 := Function.update_eq_self _ _
  have hHP : H / P = 1 - c₀ := by rw [hc1, hP]; field_simp
  have hp0P : p₀ / P = (1 + β * (1 - α)) / (1 + β) := by rw [hp₀, hP]; field_simp
  have hA : logUtility.du c₀ = 1 + β := by rw [hdu, hc₀, one_div, inv_inv]
  have hB : logUtility.du (1 - c₀) = (1 + β) / β := by rw [hdu, hc1, inv_div]
  have hCo : logUtility.du (1 / (1 + β * (1 - α))) = 1 + β * (1 - α) := by
    rw [hdu, one_div, inv_inv]
  have hCe : logUtility.du (β * (1 - α) / (1 + β * (1 - α))) =
      (1 + β * (1 - α)) / (β * (1 - α)) := by rw [hdu, inv_div]
  have hβ2 : β * (1 + β) ≤ (1 + β) / β := by
    rw [le_div_iff₀ h0]
    have : β ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ 1 + β)]
  have hp0ne := hp0.ne'
  have hw : p 0 = p₀ := by rw [hpd, Function.update_self]
  refine ⟨hp, ?_, ?_, fun t => ?_, fun t => by unfold per2; split_ifs <;> ring, by ring⟩
  · rw [nominalOptimal_iff logUtility hp, real_income_zero, hret, hhold, ← hL]
    unfold yo
    rw [hHP, show (0 : ℝ) / P = 0 by simp, hw]
    have e00 : β * (p₀ / P) * logUtility.du (1 - c₀) =
        logUtility.du (1 / (1 + β * (1 - α))) := by
      rw [hB, hCo, hp0P]; field_simp
    have e0 : β * 1 * logUtility.du (1 - c₀) = logUtility.du c₀ := by
      rw [hA, hB]; field_simp
    refine upd_optimal logUtility h0.le h1 hc0p hc1p (by positivity) hc1p.le le_rfl
      (by positivity) ?_ ?_ (by ring) (by ring) e00.le (fun _ => e00) e0.le (fun _ => e0) ?_
      (fun h => absurd h (lt_irrefl 0))
    · rw [hp₀]; field_simp; ring
    · rw [show p₀ / P * (H / p₀) = H / P by field_simp, hHP]; ring
    · rw [hA, hB, mul_one]; exact hβ2
  · rw [nominalOptimal_iff logUtility hp, real_income_zero, hret, hhold, ← hL]
    unfold ye
    rw [hHP, show (0 : ℝ) / P = 0 by simp, hw, show (0 : ℝ) / p₀ = 0 by simp]
    have e0 : β * 1 * logUtility.du (1 - c₀) = logUtility.du c₀ := by
      rw [hA, hB]; field_simp
    have hd2 : β ^ 2 * (1 - α) ≤ 1 := by nlinarith
    refine upd_optimal logUtility h0.le h1 hc1p hc0p (by positivity) le_rfl hc1p.le le_rfl
      ?_ (by ring) (by ring) (by ring) ?_ (fun h => absurd h (lt_irrefl 0)) ?_
      (fun h => absurd h (lt_irrefl 0)) e0.le (fun _ => e0)
    · rw [hp₀]; field_simp; ring
    · rw [hA, hCe, hp0P, le_div_iff₀ (by positivity)]
      have e : β * ((1 + β * (1 - α)) / (1 + β)) * (1 + β) * (β * (1 - α)) =
          (β ^ 2 * (1 - α)) * (1 + β * (1 - α)) := by field_simp
      rw [e]
      nlinarith
    · rw [hA, hB, mul_one]; exact hβ2
  · rcases t with _ | t
    · simp only [Function.update_self]; field_simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      unfold per2; split_ifs <;> ring

/-- LS, Exercise 28.6, **correction**: for `α = 1` the even agents hold neither goods nor currency
at `t = 0`, so no plan with positive consumption is feasible for them (with log utility their
utility is `-∞`); the existence claim holds for `α ∈ [0, 1)` only. -/
theorem exercise_28_6_alpha_one {p c m : ℕ → ℝ} (hp : 0 < p 0) :
    ¬ NominalFeasible p ye (fun _ => 0) 1 ((1 - 1) * 0) c m := by
  rintro ⟨hc, hm, h0, -⟩
  have := mul_pos hp (hc 0)
  simp only [ye, per2_zero, mul_zero, add_zero, sub_self] at h0
  linarith [hm 0]

/-- Splitting a one-asset optimum into a nonnegative first asset and a second asset with bound
`L₂` and the same return. -/
theorem split_optimal2 {y R L₂ : ℕ → ℝ} {w : ℝ} {c a₁ a₂ : ℕ → ℝ}
    (ho : Optimal U β y R L₂ w c (fun t => a₁ t + a₂ t)) (h1 : ∀ t, 0 ≤ a₁ t)
    (h2 : ∀ t, L₂ t ≤ a₂ t) : Optimal2 U β y R R (fun _ => 0) L₂ w c a₁ a₂ := by
  have hL : (fun t => (fun _ => (0 : ℝ)) t + L₂ t) = L₂ := by funext t; simp
  have ho' : Optimal U β y R (fun t => (fun _ => (0 : ℝ)) t + L₂ t) w c
      (fun t => a₁ t + a₂ t) := by rw [hL]; exact ho
  exact optimal2_of_optimal U (fun _ => rfl) (feasible2_of_agg' (fun _ => rfl) ho'.1 h1 h2) ho'

/-- Adding a dominated nonnegative asset (storage at `R₂ ≤ R₁`) that is not used. -/
theorem unused_optimal2 {y R₁ R₂ : ℕ → ℝ} {w : ℝ} {c a : ℕ → ℝ} (hR : ∀ t, R₂ t ≤ R₁ t)
    (ho : Optimal U β y R₁ (fun _ => 0) w c a) :
    Optimal2 U β y R₁ R₂ (fun _ => 0) (fun _ => 0) w c a (fun _ => 0) := by
  have e : (fun t => a t + (fun _ => (0 : ℝ)) t) = a := by funext t; simp
  have hf : Feasible2 y R₁ R₂ (fun _ => 0) (fun _ => 0) w c a (fun _ => 0) := by
    obtain ⟨h1, h2, h3, h4⟩ := ho.1
    exact ⟨h1, h2, fun _ => le_rfl, by simpa using h3, fun t => by simpa using h4 t⟩
  exact optimal2_of_optimal_le U hR (fun _ => le_rfl) hf (by rw [e]; exact ho)

/-- Log utility: the turnpike root is `c₀ = 1/(1 + β)`, with `u'(c₀) = 1 + β` and
`u'(1 - c₀) = (1 + β)/β`. -/
theorem log_root (h0 : 0 < β) :
    logUtility.du (1 / (1 + β)) = β * logUtility.du (1 - 1 / (1 + β)) ∧
      logUtility.du (1 / (1 + β)) = 1 + β ∧ logUtility.du (1 - 1 / (1 + β)) = (1 + β) / β := by
  have hb : (1 : ℝ) + β ≠ 0 := by linarith
  have e : 1 - 1 / (1 + β) = β / (1 + β) := by field_simp; ring
  have hdu : ∀ x, logUtility.du x = x⁻¹ := fun x => rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hdu, hdu, e, one_div, inv_inv, inv_div]; field_simp
  · rw [hdu, one_div, inv_inv]
  · rw [hdu, e, inv_div]

/-- The log-utility consumption pair `(a, b)` with `a + b < 1` is strictly worse than
`(1/(1 + β), β/(1 + β))`: `log a + β log b < log c₀ + β log (1 - c₀)`. -/
theorem log_pair_lt (h0 : 0 < β) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    Real.log a + β * Real.log b < Real.log (1 / (1 + β)) + β * Real.log (1 - 1 / (1 + β)) := by
  have hb1 : (0 : ℝ) < 1 + β := by linarith
  have e : 1 - 1 / (1 + β) = β / (1 + β) := by field_simp; ring
  rw [e]
  have l1 := Real.log_le_sub_one_of_pos (by positivity : 0 < a / (1 / (1 + β)))
  have l2 := Real.log_le_sub_one_of_pos (by positivity : 0 < b / (β / (1 + β)))
  rw [Real.log_div ha.ne' (by positivity)] at l1
  rw [Real.log_div hb.ne' (by positivity)] at l2
  have e1 : a / (1 / (1 + β)) = a * (1 + β) := by field_simp
  have e2 : b / (β / (1 + β)) = b * (1 + β) / β := by field_simp
  rw [e1] at l1
  rw [e2] at l2
  have l3 := mul_le_mul_of_nonneg_left l2 h0.le
  have e3 : β * (b * (1 + β) / β - 1) = b * (1 + β) - β := by field_simp
  rw [e3] at l3
  nlinarith

/-- LS, Exercise 28.7(a), p. 1204: autarky with storage at rate `δ`, log utility and endowments
`(1 - ε, ε, ...)`: for `ε(1 + βδ) < βδ` the odd agents store `k = 1 - ε - c_a` at even dates,
consuming `c_a = (δ(1 - ε) + ε)/(δ(1 + β))` and `c_b = βδc_a`; the even agents consume `ε` at
`t = 0` and then follow the same pattern. Total storage is `k` each period. -/
theorem exercise_28_7_a (h0 : 0 < β) (h1 : β < 1) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε : ε * (1 + β * δ) < β * δ) :
    Optimal logUtility β (per2 (1 - ε) ε) (fun _ => δ) (fun _ => 0) 0
        (per2 ((δ * (1 - ε) + ε) / (δ * (1 + β))) (β * δ * ((δ * (1 - ε) + ε) / (δ * (1 + β)))))
        (per2 (1 - ε - (δ * (1 - ε) + ε) / (δ * (1 + β))) 0) ∧
      Optimal logUtility β (per2 ε (1 - ε)) (fun _ => δ) (fun _ => 0) 0
        (Function.update (per2 (β * δ * ((δ * (1 - ε) + ε) / (δ * (1 + β))))
          ((δ * (1 - ε) + ε) / (δ * (1 + β)))) 0 ε)
        (per2 0 (1 - ε - (δ * (1 - ε) + ε) / (δ * (1 + β)))) := by
  set ca := (δ * (1 - ε) + ε) / (δ * (1 + β)) with hca
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hca0 : 0 < ca := by
    rw [hca]; have : 0 < δ * (1 - ε) + ε := by nlinarith
    positivity
  have hε1 : ε < 1 := by
    by_contra h
    have := not_lt.1 h
    nlinarith [mul_pos h0 hδ0]
  have hk : 0 < 1 - ε - ca := by
    rw [hca, sub_pos, div_lt_iff₀ (by positivity)]; nlinarith
  have hcb : β * δ * ca = ε + δ * (1 - ε - ca) := by
    rw [hca]; field_simp; ring
  have hcb0 : 0 < β * δ * ca := by positivity
  have hdu : ∀ x, logUtility.du x = x⁻¹ := fun x => rfl
  have e0 : β * δ * logUtility.du (β * δ * ca) = logUtility.du ca := by
    rw [hdu, hdu]; field_simp
  have hbd : β * δ < 1 := by nlinarith
  have e1 : β * δ * logUtility.du ca ≤ logUtility.du (β * δ * ca) := by
    rw [hdu, hdu, mul_inv]
    have h2 : 1 ≤ (β * δ)⁻¹ := (one_le_inv₀ (by positivity)).2 hbd.le
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_pos.2 hca0).le
  refine ⟨per2_optimal logUtility h0.le h1 hca0 hcb0 hk.le le_rfl (by ring) (by ring)
    (by linarith) e0.le (fun _ => e0) e1 (fun h => absurd h (lt_irrefl 0)), ?_⟩
  have hR : Function.update (fun _ : ℕ => δ) 0 δ = fun _ => δ := Function.update_eq_self _ _
  have hL : Function.update (fun _ : ℕ => (0 : ℝ)) 0 0 = fun _ => 0 :=
    Function.update_eq_self _ _
  have hA : Function.update (per2 0 (1 - ε - ca)) 0 0 = per2 0 (1 - ε - ca) := by
    rw [← per2_zero 0 (1 - ε - ca)]; exact Function.update_eq_self _ _
  rw [← hR, ← hL, ← hA]
  have he00 : β * δ * logUtility.du ca ≤ logUtility.du ε := by
    rw [hdu, hdu, show β * δ * ca⁻¹ = (β * δ) / ca by ring, div_le_iff₀ hca0,
      inv_mul_eq_div, le_div_iff₀ hε0]
    rw [hca, le_div_iff₀ (by positivity)]
    set D := δ + β * δ ^ 2 + β ^ 2 * δ ^ 2 - 1 with hD
    have hb2 : β ^ 2 * δ ^ 2 < 1 := by nlinarith
    rcases le_or_gt D 0 with hd | hd
    · nlinarith
    · have k1 : ε * (1 + β * δ) * D ≤ β * δ * D := mul_le_mul_of_nonneg_right hε.le hd.le
      nlinarith
  exact upd_optimal logUtility h0.le h1 hcb0 hca0 hε0 le_rfl hk.le le_rfl (by ring)
    (by ring) (by linarith) (by ring) he00 (fun h => absurd h (lt_irrefl 0)) e1
    (fun h => absurd h (lt_irrefl 0)) e0.le (fun _ => e0)

/-- LS, Exercise 28.7(b), p. 1204: with fiat money, for `ε < β/(1 + β)` the stationary allocation
`(1/(1 + β), β/(1 + β), ...)` with real balances `x = 1 - ε - 1/(1 + β)` and no storage is optimal
for both types when both money (return `1`) and storage (return `δ < 1`) are available. -/
theorem exercise_28_7_b (h0 : 0 < β) (h1 : β < 1) {δ ε : ℝ} (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hε : ε < 1 - 1 / (1 + β)) :
    Optimal2 logUtility β (per2 (1 - ε) ε) (fun _ => 1) (fun _ => δ) (fun _ => 0) (fun _ => 0) 0
        (per2 (1 / (1 + β)) (1 - 1 / (1 + β))) (per2 (1 - ε - 1 / (1 + β)) 0) (fun _ => 0) ∧
      Optimal2 logUtility β (per2 ε (1 - ε)) (fun _ => 1) (fun _ => δ) (fun _ => 0) (fun _ => 0)
        (1 - ε - 1 / (1 + β)) (per2 (1 - 1 / (1 + β)) (1 / (1 + β)))
        (per2 0 (1 - ε - 1 / (1 + β))) (fun _ => 0) := by
  obtain ⟨hr, hA, hB⟩ := log_root h0
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hc0 : (0 : ℝ) < 1 / (1 + β) := by positivity
  have hc1 : (0 : ℝ) < 1 - 1 / (1 + β) := by linarith
  have hx : 0 < 1 - ε - 1 / (1 + β) := by linarith
  have e0 : β * 1 * logUtility.du (1 - 1 / (1 + β)) = logUtility.du (1 / (1 + β)) := by
    rw [hr]; ring
  have e1 : β * 1 * logUtility.du (1 / (1 + β)) ≤ logUtility.du (1 - 1 / (1 + β)) := by
    rw [hA, hB, mul_one, le_div_iff₀ h0]
    have : β ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hb.le]
  refine ⟨unused_optimal2 logUtility (fun _ => hδ1) ?_, unused_optimal2 logUtility
    (fun _ => hδ1) ?_⟩
  · exact per2_optimal logUtility h0.le h1 hc0 hc1 hx.le le_rfl (by ring) (by ring)
      (by ring) e0.le (fun _ => e0) e1 (fun h => absurd h (lt_irrefl 0))
  · exact per2_optimal logUtility h0.le h1 hc1 hc0 le_rfl hx.le (by ring) (by ring)
      (by ring) e1 (fun h => absurd h (lt_irrefl 0)) e0.le (fun _ => e0)

/-- LS, Exercise 28.7(b), p. 1204: the fiat-money allocation Pareto-dominates autarky: both types
are strictly better off. -/
theorem exercise_28_7_b_dominates (h0 : 0 < β) (h1 : β < 1) {δ ε : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hε0 : 0 < ε) (hε : ε * (1 + β * δ) < β * δ) (hε' : ε < 1 - 1 / (1 + β)) :
    ∑' t, disc logUtility β (per2 ((δ * (1 - ε) + ε) / (δ * (1 + β)))
        (β * δ * ((δ * (1 - ε) + ε) / (δ * (1 + β))))) t <
      ∑' t, disc logUtility β (per2 (1 / (1 + β)) (1 - 1 / (1 + β))) t ∧
    ∑' t, disc logUtility β (Function.update (per2 (β * δ * ((δ * (1 - ε) + ε) / (δ * (1 + β))))
        ((δ * (1 - ε) + ε) / (δ * (1 + β)))) 0 ε) t <
      ∑' t, disc logUtility β (per2 (1 - 1 / (1 + β)) (1 / (1 + β))) t := by
  set ca := (δ * (1 - ε) + ε) / (δ * (1 + β)) with hca
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hca0 : 0 < ca := by
    rw [hca]; have : 0 < δ * (1 - ε) + ε := by nlinarith
    positivity
  have hcb0 : 0 < β * δ * ca := by positivity
  have hsum : ca + β * δ * ca < 1 := by
    have : ca * (1 + β * δ) < 1 := by
      rw [hca, div_mul_eq_mul_div, div_lt_one (by positivity)]; nlinarith
    linarith
  have hb2 : (0 : ℝ) < 1 - β ^ 2 := by nlinarith
  have hlp := log_pair_lt h0 hca0 hcb0 hsum
  have hc1 : (0 : ℝ) < 1 - 1 / (1 + β) := by linarith
  have e : 1 - (1 - 1 / (1 + β)) = 1 / (1 + β) := by ring
  refine ⟨?_, ?_⟩
  · rw [(hasSum_disc_per2 logUtility h0.le h1 _ _).tsum_eq,
      (hasSum_disc_per2 logUtility h0.le h1 _ _).tsum_eq]
    exact div_lt_div_of_pos_right hlp hb2
  · have hu := (hasSum_disc_per2 logUtility h0.le h1 (β * δ * ca) ca).update 0
      (β ^ 0 * logUtility.u ε)
    have hd : Function.update (disc logUtility β (per2 (β * δ * ca) ca)) 0
        (β ^ 0 * logUtility.u ε) =
          disc logUtility β (Function.update (per2 (β * δ * ca) ca) 0 ε) := by
      funext t; rcases t with _ | t
      · simp [disc]
      · rw [Function.update_of_ne (by omega)]; simp only [disc]
        rw [Function.update_of_ne (by omega)]
    rw [hd] at hu
    rw [hu.tsum_eq, (hasSum_disc_per2 logUtility h0.le h1 _ _).tsum_eq]
    simp only [disc, per2_zero, pow_zero, one_mul]
    have hlog : logUtility.u ε < logUtility.u (1 - 1 / (1 + β)) :=
      logUtility.u_lt hε0 hε'
    have key : (logUtility.u (1 - 1 / (1 + β)) + β * logUtility.u (1 / (1 + β))) /
        (1 - β ^ 2) = logUtility.u (1 - 1 / (1 + β)) + β * ((logUtility.u (1 / (1 + β)) +
          β * logUtility.u (1 - 1 / (1 + β))) / (1 - β ^ 2)) := by
      field_simp; ring
    have key2 : logUtility.u ε - logUtility.u (β * δ * ca) +
        (logUtility.u (β * δ * ca) + β * logUtility.u ca) / (1 - β ^ 2) =
        logUtility.u ε + β * ((logUtility.u ca + β * logUtility.u (β * δ * ca)) /
          (1 - β ^ 2)) := by
      field_simp; ring
    rw [key, key2]
    have : (logUtility.u ca + β * logUtility.u (β * δ * ca)) / (1 - β ^ 2) <
        (logUtility.u (1 / (1 + β)) + β * logUtility.u (1 - 1 / (1 + β))) / (1 - β ^ 2) :=
      div_lt_div_of_pos_right hlp hb2
    nlinarith


/-- LS, Exercise 28.7(c), p. 1204: with `δ = 1` money and storage have the same return, and for
every real value `m ∈ (0, x]` of the money stock, `x = 1 - ε - 1/(1 + β)`, there is an
equilibrium stationary from `t = 1`, with price level `M/(Nm)`: odd agents save `x` at even dates,
`m` in money and `x - m` in storage; the even agents consume `ε + m` at `t = 0`. So there is a
continuum of eventually stationary equilibrium price levels and allocations. -/
theorem exercise_28_7_c (h0 : 0 < β) (h1 : β < 1) {ε m : ℝ} (hε0 : 0 < ε)
    (hm0 : 0 < m) (hmx : m ≤ 1 - ε - 1 / (1 + β)) :
    Optimal2 logUtility β (per2 (1 - ε) ε) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) 0
        (per2 (1 / (1 + β)) (1 - 1 / (1 + β))) (per2 m 0)
        (per2 (1 - ε - 1 / (1 + β) - m) 0) ∧
      Optimal2 logUtility β (per2 ε (1 - ε)) (fun _ => 1) (fun _ => 1) (fun _ => 0)
        (fun _ => 0) m (Function.update (per2 (1 - 1 / (1 + β)) (1 / (1 + β))) 0 (ε + m))
        (per2 0 m) (per2 0 (1 - ε - 1 / (1 + β) - m)) ∧
      1 / (1 + β) + (ε + m) + (1 - ε - 1 / (1 + β) - m) = 1 := by
  obtain ⟨hr, hA, hB⟩ := log_root h0
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hc0 : (0 : ℝ) < 1 / (1 + β) := by positivity
  have hc1 : (0 : ℝ) < 1 - 1 / (1 + β) := by
    have : 1 / (1 + β) < 1 := by rw [div_lt_one hb]; linarith
    linarith
  set x := 1 - ε - 1 / (1 + β) with hx
  have hx0 : 0 < x := lt_of_lt_of_le hm0 hmx
  have e0 : β * 1 * logUtility.du (1 - 1 / (1 + β)) = logUtility.du (1 / (1 + β)) := by
    rw [hr]; ring
  have e1 : β * 1 * logUtility.du (1 / (1 + β)) ≤ logUtility.du (1 - 1 / (1 + β)) := by
    rw [hA, hB, mul_one, le_div_iff₀ h0]
    have : β ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hb.le]
  have hodd : Optimal logUtility β (per2 (1 - ε) ε) (fun _ => 1) (fun _ => 0) 0
      (per2 (1 / (1 + β)) (1 - 1 / (1 + β))) (per2 x 0) :=
    per2_optimal logUtility h0.le h1 hc0 hc1 hx0.le le_rfl (by ring) (by ring)
      (by ring) e0.le (fun _ => e0) e1 (fun h => absurd h (lt_irrefl 0))
  have heven' : Optimal logUtility β (per2 ε (1 - ε)) (Function.update (fun _ => 1) 0 1)
      (Function.update (fun _ => 0) 0 0) m
      (Function.update (per2 (1 - 1 / (1 + β)) (1 / (1 + β))) 0 (ε + m))
      (Function.update (per2 0 x) 0 0) := by
    have he00 : β * 1 * logUtility.du (1 / (1 + β)) ≤ logUtility.du (ε + m) := by
      have := logUtility.du_le (by linarith : (0 : ℝ) < ε + m)
        (by linarith : ε + m ≤ 1 - 1 / (1 + β))
      linarith
    exact upd_optimal logUtility h0.le h1 hc1 hc0 (by linarith) le_rfl hx0.le le_rfl
      (by ring) (by ring) (by ring) (by ring) he00 (fun h => absurd h (lt_irrefl 0)) e1
      (fun h => absurd h (lt_irrefl 0)) e0.le (fun _ => e0)
  have hR : Function.update (fun _ : ℕ => (1 : ℝ)) 0 1 = fun _ => 1 :=
    Function.update_eq_self _ _
  have hL : Function.update (fun _ : ℕ => (0 : ℝ)) 0 0 = fun _ => 0 :=
    Function.update_eq_self _ _
  have hA0 : Function.update (per2 0 x) 0 0 = per2 0 x := by
    rw [← per2_zero 0 x]; exact Function.update_eq_self _ _
  rw [hR, hL, hA0] at heven'
  refine ⟨split_optimal2 logUtility ?_ (fun t => by unfold per2; split_ifs <;> linarith)
    (fun t => by unfold per2; split_ifs <;> linarith),
    split_optimal2 logUtility ?_ (fun t => by unfold per2; split_ifs <;> linarith)
    (fun t => by unfold per2; split_ifs <;> linarith), by ring⟩
  · have e : (fun t => per2 m 0 t + per2 (x - m) 0 t) = per2 x 0 := by
      funext t; unfold per2; split_ifs <;> ring
    rw [e]; exact hodd
  · have e : (fun t => per2 0 m t + per2 0 (x - m) t) = per2 0 x := by
      funext t; unfold per2; split_ifs <;> ring
    rw [e]; exact heven'

/-- LS, Exercise 28.8, p. 1204: with endowments `(1 - F, F, ...)` and `(F, 1 - F, ...)`,
`0 < F < 1 - c₀`, the allocation (28.4.3) with the same `c₀` and the constant price level
`p = M/(N(1 - F - c₀))` is an equilibrium. -/
theorem exercise_28_8 (h0 : 0 < β) (h1 : β < 1) {c₀ F MN : ℝ} (hc0 : 0 < c₀)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hF0 : 0 < F) (hF : F < 1 - c₀) (hMN : 0 < MN) :
    NominalOptimal U β (fun _ => MN / (1 - F - c₀)) (per2 (1 - F) F) (fun _ => 0) 1 0
        (per2 c₀ (1 - c₀)) (per2 MN 0) ∧
      NominalOptimal U β (fun _ => MN / (1 - F - c₀)) (per2 F (1 - F)) (fun _ => 0) 1 MN
        (per2 (1 - c₀) c₀) (per2 0 MN) ∧
      (∀ t, per2 c₀ (1 - c₀) t + per2 (1 - c₀) c₀ t = 1) ∧ ∀ t, per2 MN 0 t + per2 0 MN t = MN := by
  have hc1' : 0 < 1 - c₀ := by linarith
  have hx : 0 < 1 - F - c₀ := by linarith
  have hp : 0 < MN / (1 - F - c₀) := div_pos hMN hx
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  refine ⟨?_, ?_, fun t => by unfold per2; split_ifs <;> ring,
    fun t => by unfold per2; split_ifs <;> ring⟩
  · rw [nominalOptimal_iff U (fun _ => hp), real_income_zero, real_return_const hp]
    have : (fun t => per2 MN 0 t / (MN / (1 - F - c₀))) = per2 (1 - F - c₀) 0 := by
      funext t; unfold per2; split_ifs
      · field_simp
      · simp
    rw [this, show (1 : ℝ) * 0 / (MN / (1 - F - c₀)) = 0 by ring]
    exact per2_optimal U h0.le h1 hc0 hc1' hx.le le_rfl (by ring) (by ring) (by ring)
      (by nlinarith) (fun _ => by linarith) (by nlinarith) (fun h => absurd h (lt_irrefl 0))
  · rw [nominalOptimal_iff U (fun _ => hp), real_income_zero, real_return_const hp]
    have : (fun t => per2 0 MN t / (MN / (1 - F - c₀))) = per2 0 (1 - F - c₀) := by
      funext t; unfold per2; split_ifs
      · simp
      · field_simp
    rw [this, show (1 : ℝ) * MN / (MN / (1 - F - c₀)) = 1 - F - c₀ by field_simp]
    exact per2_optimal U h0.le h1 hc1' hc0 le_rfl hx.le (by ring) (by ring) (by ring)
      (by nlinarith) (fun h => absurd h (lt_irrefl 0)) (by nlinarith) (fun _ => by linarith)

/-- LS, Exercise 28.8, p. 1204: a stationary equilibrium with valued currency (constant price
level, odd agents holding money at `t = 0`) requires `F < 1 - c₀`. -/
theorem exercise_28_8_iff {c₀ F p : ℝ} {c m : ℕ → ℝ} (hp : 0 < p) (hc : c 0 = c₀)
    (hf : NominalFeasible (fun _ => p) (per2 (1 - F) F) (fun _ => 0) 1 0 c m) (hm : 0 < m 0) :
    F < 1 - c₀ := by
  have h := hf.2.2.1
  simp only [per2_zero, mul_zero, add_zero, hc] at h
  nlinarith

/-- LS, Exercise 28.8, p. 1204: the price level `M/(N(1 - F - c₀))` rises with `F`, while the
allocation does not depend on `F`. -/
theorem exercise_28_8_price_mono {c₀ F₁ F₂ MN : ℝ} (hMN : 0 < MN) (h12 : F₁ < F₂)
    (h2 : F₂ < 1 - c₀) : MN / (1 - F₁ - c₀) < MN / (1 - F₂ - c₀) :=
  div_lt_div_of_pos_left hMN (by linarith) (by linarith)

/-- LS, Exercise 28.9(b), p. 1205: if currency is held and private loans are interior, the two
first-order conditions give equal real returns. -/
theorem exercise_28_9_b {Rm Rb D D' : ℝ} (hβ : 0 < β) (hD' : 0 < D')
    (hm : β * Rm * D' = D) (hb : β * Rb * D' = D) : Rm = Rb := by
  have : β * D' * (Rm - Rb) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (by positivity)
  · linarith

/-- LS, Exercise 28.9(c)-(d), p. 1205 (with the corrected initial debts: each odd agent owes `F`
and each even agent is owed `F` at `t = 0`): for `0 < F ≤ (1 - c₀)/2`, the allocation (28.4.3)
with constant price level, `R = 1`, real balances `x = 1 - c₀ - 2F` held by whoever has just
received goods, and the agent without goods borrowing `F` (at the limit) is an equilibrium. -/
theorem exercise_28_9_c (h0 : 0 < β) (h1 : β < 1) {c₀ F : ℝ} (hc0 : 0 < c₀)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hF0 : 0 < F) (hF : 2 * F ≤ 1 - c₀) :
    Optimal2 U β yo (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => -F) (-F)
        (per2 c₀ (1 - c₀)) (per2 (1 - c₀ - 2 * F) 0) (per2 F (-F)) ∧
      Optimal2 U β ye (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => -F)
        (1 - c₀ - 2 * F + F) (per2 (1 - c₀) c₀) (per2 0 (1 - c₀ - 2 * F)) (per2 (-F) F) ∧
      (∀ t, per2 F (-F) t + per2 (-F) F t = 0) ∧
      ∀ t, per2 (1 - c₀ - 2 * F) 0 t + per2 0 (1 - c₀ - 2 * F) t = 1 - c₀ - 2 * F := by
  have hc1' : 0 < 1 - c₀ := by linarith
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  have hx : 0 ≤ 1 - c₀ - 2 * F := by linarith
  have e0 : β * 1 * U.du (1 - c₀) = U.du c₀ := by rw [hc]; ring
  have e1 : β * 1 * U.du c₀ ≤ U.du (1 - c₀) := by nlinarith
  have hodd : Optimal U β (per2 1 0) (fun _ => 1) (fun _ => -F) (-F) (per2 c₀ (1 - c₀))
      (per2 (1 - c₀ - 2 * F + F) (-F)) :=
    per2_optimal U h0.le h1 hc0 hc1' (by linarith) le_rfl (by ring) (by ring) (by ring)
      e0.le (fun _ => e0) e1 (fun h => absurd h (lt_irrefl _))
  have heven : Optimal U β (per2 0 1) (fun _ => 1) (fun _ => -F) (1 - c₀ - 2 * F + F)
      (per2 (1 - c₀) c₀) (per2 (-F) (1 - c₀ - 2 * F + F)) :=
    per2_optimal U h0.le h1 hc1' hc0 le_rfl (by linarith) (by ring) (by ring) (by ring) e1
      (fun h => absurd h (lt_irrefl _)) e0.le (fun _ => e0)
  refine ⟨split_optimal2 U ?_ (fun t => by unfold per2; split_ifs <;> linarith)
    (fun t => by unfold per2; split_ifs <;> linarith),
    split_optimal2 U ?_ (fun t => by unfold per2; split_ifs <;> linarith)
    (fun t => by unfold per2; split_ifs <;> linarith),
    fun t => by unfold per2; split_ifs <;> ring, fun t => by unfold per2; split_ifs <;> ring⟩
  · have e : (fun t => per2 (1 - c₀ - 2 * F) 0 t + per2 F (-F) t) =
        per2 (1 - c₀ - 2 * F + F) (-F) := by
      funext t; unfold per2; split_ifs <;> ring
    rw [e]; unfold yo; exact hodd
  · have e : (fun t => per2 0 (1 - c₀ - 2 * F) t + per2 (-F) F t) =
        per2 (-F) (1 - c₀ - 2 * F + F) := by
      funext t; unfold per2; split_ifs <;> ring
    rw [e]; unfold ye; exact heven

/-- LS, Exercise 28.9(c), p. 1205: the price level `p = M/(N(1 - c₀ - 2F))` rises with `F`
(inside money substitutes for currency), and the allocation is the `F = 0` allocation. -/
theorem exercise_28_9_c_price {c₀ F₁ F₂ MN : ℝ} (hMN : 0 < MN) (h12 : F₁ < F₂)
    (h2 : 2 * F₂ < 1 - c₀) : MN / (1 - c₀ - 2 * F₁) < MN / (1 - c₀ - 2 * F₂) :=
  div_lt_div_of_pos_left hMN (by linarith) (by linarith)

/-- LS, Exercise 28.9(c), **correction**: with the printed initial condition (each odd agent is
*owed* `F` at `t = 0`) there is no stationary equilibrium of the form (28.4.3) with valued currency
and `R = 1`, whatever the bond positions `(B₁, B₂)`: budgets at `t = 0` and `t = 2` would force
`B₂ = F > -F`, and then the first-order conditions at `t = 0` and `t = 1` would both hold with
equality, which is impossible for `β < 1`. -/
theorem exercise_28_9_c_printed (h0 : 0 < β) (h1 : β < 1) {c₀ F x B₁ B₂ : ℝ} (hF : 0 < F)
    (hx : 0 < x) :
    ¬ Optimal2 U β yo (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => -F) F
      (per2 c₀ (1 - c₀)) (per2 x 0) (per2 B₁ B₂) := by
  intro ho
  have hs := optimal_of_optimal2 U (fun _ => rfl) ho
  obtain ⟨hb0, hbs⟩ := hh_budget_binds U h0 hs
  have hc0 : 0 < c₀ := by simpa using ho.1.1 0
  have hc1 : 0 < 1 - c₀ := by simpa [per2_succ] using ho.1.1 1
  have hB1 : -F ≤ B₁ := by simpa using ho.1.2.2.1 0
  have b0 : c₀ + (x + B₁) = 1 + F := by simpa [yo] using hb0
  have b2 : c₀ + (x + B₁) = 1 + B₂ := by
    have := hbs 1; simp [yo, per2_succ] at this; linarith
  have hB2 : B₂ = F := by linarith
  have eu0 := hh_euler_eq_of_optimal U h0 hs 0 (by simp; linarith)
  have eu1 := hh_euler_eq_of_optimal U h0 hs 1 (by simp [per2_succ]; linarith)
  simp only [per2_zero, per2_succ, zero_add, mul_one] at eu0 eu1
  have hu := U.du_pos c₀ hc0
  have hb : β * β < 1 := by nlinarith
  rw [← eu0] at eu1
  nlinarith

/-- LS, Exercise 28.9(e)-(f), p. 1205: a stationary equilibrium without valued currency under the
printed borrowing limit `b_t ≥ -F/R`: if `βR ≤ 1`, `F > 0`, `c_r = 1 - F - F/R > 0` and the lender's
first-order condition `u'(c_r) = βRu'(c_p)` holds with `c_p = F + F/R`, then the agent with goods
lends `F/R`, the agent without goods borrows to the limit, and the plans are optimal (initial
claims at their stationary values: odd agents owe `F` at `t = 0`). -/
theorem exercise_28_9_ef_eqm (h0 : 0 < β) (h1 : β < 1) {F R : ℝ} (hF : 0 < F) (hR : 0 < R)
    (hβR : β * R ≤ 1) (hcr : 0 < 1 - F - F / R)
    (heq : U.du (1 - F - F / R) = β * R * U.du (F + F / R)) :
    Optimal U β yo (fun _ => R) (fun _ => -(F / R)) (-F) (per2 (1 - F - F / R) (F + F / R))
        (per2 (F / R) (-(F / R))) ∧
      Optimal U β ye (fun _ => R) (fun _ => -(F / R)) F (per2 (F + F / R) (1 - F - F / R))
        (per2 (-(F / R)) (F / R)) := by
  have hFR : 0 < F / R := div_pos hF hR
  have hcp : 0 < F + F / R := by linarith
  have hu := U.du_pos _ hcr
  have hu' := U.du_pos _ hcp
  have hRF : R * (F / R) = F := by field_simp
  have e0 : β * R * U.du (F + F / R) = U.du (1 - F - F / R) := heq.symm
  have e1 : β * R * U.du (1 - F - F / R) ≤ U.du (F + F / R) := by
    rw [heq]
    have : β * R * (β * R) ≤ 1 := by nlinarith [mul_pos h0 hR]
    nlinarith [mul_pos h0 hR]
  constructor
  · unfold yo
    exact per2_optimal U h0.le h1 hcr hcp (by linarith) le_rfl (by ring)
      (by rw [mul_neg, hRF]; ring) (by rw [hRF]; ring) e0.le (fun _ => e0) e1
      (fun h => absurd h (lt_irrefl _))
  · unfold ye
    exact per2_optimal U h0.le h1 hcp hcr le_rfl (by linarith) (by ring)
      (by rw [hRF]; ring) (by rw [mul_neg, hRF]; ring) e1 (fun h => absurd h (lt_irrefl _))
      e0.le (fun _ => e0)

/-- LS, Exercise 28.9(f), p. 1205: for `(1 - c₀)/2 ≤ F ≤ 1/(2(1 + β))` there is a stationary
equilibrium without valued currency whose real interest rate `R ∈ [1, β⁻¹]` solves
`u'(1 - F - F/R) = βRu'(F + F/R)`, with `R ∈ (1, β⁻¹)` when `F` is strictly inside the interval.
(The printed upper end `β/(1 + β)` does not match the printed limit `b_t ≥ -F/R`; under it the
rate reaches `β⁻¹` at `F = 1/(2(1 + β))`.) -/
theorem exercise_28_9_f (h0 : 0 < β) (h1 : β < 1) {c₀ F : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hlo : 1 - c₀ ≤ 2 * F) (hhi : F * (2 * (1 + β)) ≤ 1) :
    ∃ R, 1 ≤ R ∧ R ≤ β⁻¹ ∧ U.du (1 - F - F / R) = β * R * U.du (F + F / R) ∧
      (1 - c₀ < 2 * F → F * (2 * (1 + β)) < 1 → 1 < R ∧ R < β⁻¹) := by
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hF : 0 < F := by linarith
  have hhalf := U.root_gt_half h1 hc0 hc1 hc
  have hbi : 1 ≤ β⁻¹ := (one_le_inv₀ h0).2 h1.le
  have h2F : 2 * F < 1 := by nlinarith [mul_pos hF h0]
  set h : ℝ → ℝ := fun R => U.du (1 - F - F / R) - β * R * U.du (F + F / R) with hh
  have hpos : ∀ R, 1 ≤ R → 0 < 1 - F - F / R := by
    intro R hR
    have : F / R ≤ F := div_le_self hF.le hR
    nlinarith
  have hcont : ContinuousOn h (Set.Icc 1 β⁻¹) := by
    have hR0 : ∀ R ∈ Set.Icc (1 : ℝ) β⁻¹, R ≠ 0 := fun R hR => by linarith [hR.1]
    have c1 : ContinuousOn (fun R : ℝ => U.du (1 - F - F / R)) (Set.Icc 1 β⁻¹) :=
      U.du_cont.comp (continuousOn_const.sub (continuousOn_const.div continuousOn_id hR0))
        fun R hR => Set.mem_Ioi.2 (hpos R hR.1)
    have hm2 : Set.MapsTo (fun R : ℝ => F + F / R) (Set.Icc 1 β⁻¹) (Set.Ioi 0) := by
      intro R hR
      have := div_pos hF (by linarith [hR.1] : (0 : ℝ) < R)
      exact Set.mem_Ioi.2 (by simp only; linarith)
    have c2 : ContinuousOn (fun R : ℝ => U.du (F + F / R)) (Set.Icc 1 β⁻¹) :=
      U.du_cont.comp (continuousOn_const.add (continuousOn_const.div continuousOn_id hR0)) hm2
    exact c1.sub ((continuousOn_const.mul continuousOn_id).mul c2)
  have h1v : 0 ≤ h 1 := by
    simp only [hh, div_one, mul_one]
    have a1 : U.du c₀ ≤ U.du (1 - F - F) := U.du_le (by linarith) (by linarith)
    have a2 : U.du (F + F) ≤ U.du (1 - c₀) := U.du_le (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left a2 h0.le
    linarith
  have hβv : h β⁻¹ ≤ 0 := by
    simp only [hh, div_inv_eq_mul, mul_inv_cancel₀ h0.ne']
    have : F + F * β ≤ 1 - F - F * β := by nlinarith
    have := U.du_le (by positivity) this
    simp only [one_mul]
    linarith
  obtain ⟨R, hR, hRe⟩ := intermediate_value_Icc' hbi hcont ⟨hβv, h1v⟩
  refine ⟨R, hR.1, hR.2, by simp only [hh] at hRe; linarith, fun hl hh' => ⟨?_, ?_⟩⟩
  · rcases hR.1.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      rw [← h'] at hRe
      simp only [hh, div_one, mul_one] at hRe
      have a1 : U.du c₀ < U.du (1 - F - F) := U.du_lt (by linarith) (by linarith)
      have a2 : U.du (F + F) < U.du (1 - c₀) := U.du_lt (by linarith) (by linarith)
      have := mul_lt_mul_of_pos_left a2 h0
      linarith
  · rcases hR.2.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      rw [h'] at hRe
      simp only [hh, div_inv_eq_mul, mul_inv_cancel₀ h0.ne', one_mul] at hRe
      have : F + F * β < 1 - F - F * β := by nlinarith
      have := U.du_lt (by positivity) this
      linarith

/-- LS, Exercise 28.9(e), p. 1205: once `F ≥ 1/(2(1 + β))` the borrowing limit is slack: the
stationary equilibrium without valued currency has `R = β⁻¹` and the Pareto-optimal allocation
`(1/2, 1/2)`, with loans `β/(2(1 + β))` (initial claims at their stationary values). For the
printed `F = β/(1 + β)` this applies when `β ≥ 1/2`. -/
theorem exercise_28_9_e (h0 : 0 < β) (h1 : β < 1) {F : ℝ} (hF : 1 ≤ F * (2 * (1 + β))) :
    Optimal U β yo (fun _ => β⁻¹) (fun _ => -(β * F)) (-(1 / (2 * (1 + β)))) (fun _ => 1 / 2)
        (per2 (β / (2 * (1 + β))) (-(β / (2 * (1 + β))))) ∧
      Optimal U β ye (fun _ => β⁻¹) (fun _ => -(β * F)) (1 / (2 * (1 + β))) (fun _ => 1 / 2)
        (per2 (-(β / (2 * (1 + β)))) (β / (2 * (1 + β)))) := by
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hX : β / (2 * (1 + β)) ≤ β * F := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hc : (fun _ : ℕ => (1 : ℝ) / 2) = per2 (1 / 2) (1 / 2) := by
    funext t; unfold per2; split_ifs <;> rfl
  have e : β * β⁻¹ * U.du (1 / 2) = U.du (1 / 2) := by rw [mul_inv_cancel₀ h0.ne', one_mul]
  have k1 : β⁻¹ * (β / (2 * (1 + β))) = 1 / (2 * (1 + β)) := by field_simp
  have hX0 : 0 ≤ β / (2 * (1 + β)) := by positivity
  have hFp : 0 < F := by
    by_contra h
    have := not_lt.1 h
    nlinarith
  have hβF : 0 ≤ β * F := by positivity
  rw [hc]
  constructor
  · unfold yo
    exact per2_optimal U h0.le h1 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (by field_simp; ring) (by rw [mul_neg, k1]; field_simp; ring) (by rw [k1]; field_simp; ring)
      e.le (fun _ => e) e.le (fun _ => e)
  · unfold ye
    exact per2_optimal U h0.le h1 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (by field_simp; ring) (by rw [k1]; field_simp; ring) (by rw [mul_neg, k1]; field_simp; ring)
      e.le (fun _ => e) e.le (fun _ => e)

/-- LS, Exercise 28.9(e), p. 1205: the printed value `F = β/(1 + β)` is the even agents' borrowing
in the Arrow-Debreu loan equilibrium (Exercise 28.2), but that loan violates the printed limit
`b_t ≥ -F/R` at `R = β⁻¹`: it requires repaying `R · β/(1 + β) = 1/(1 + β) > F`. -/
theorem exercise_28_9_e_printed (h0 : 0 < β) (h1 : β < 1) :
    β⁻¹ * (β / (1 + β)) = 1 / (1 + β) ∧ β / (1 + β) < 1 / (1 + β) := by
  have hb : (0 : ℝ) < 1 + β := by linarith
  refine ⟨by field_simp, div_lt_div_of_pos_right h1 hb⟩

/-- The aggregate (money plus bonds) plan of an odd agent in the inside-money economy with `R = 1`
and borrowing limit `F`: hold `1 - c₀ - F` at even dates, `-F` at odd dates. -/
theorem inside_odd_single (h0 : 0 < β) (h1 : β < 1) {c₀ F : ℝ} (hc0 : 0 < c₀)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hF0 : 0 < F) (hF : 2 * F ≤ 1 - c₀) :
    Optimal U β yo (fun _ => 1) (fun _ => -F) (-F) (per2 c₀ (1 - c₀))
      (per2 (1 - c₀ - F) (-F)) := by
  have hc1' : 0 < 1 - c₀ := by linarith
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  have e0 : β * 1 * U.du (1 - c₀) = U.du c₀ := by rw [hc]; ring
  have e1 : β * 1 * U.du c₀ ≤ U.du (1 - c₀) := by nlinarith
  unfold yo
  exact per2_optimal U h0.le h1 hc0 hc1' (by linarith) le_rfl (by ring) (by ring) (by ring)
    e0.le (fun _ => e0) e1 (fun h => absurd h (lt_irrefl _))

/-- The aggregate plan of an even agent in the inside-money economy. -/
theorem inside_even_single (h0 : 0 < β) (h1 : β < 1) {c₀ F : ℝ} (hc0 : 0 < c₀)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hF0 : 0 < F) (hF : 2 * F ≤ 1 - c₀) :
    Optimal U β ye (fun _ => 1) (fun _ => -F) (1 - c₀ - F) (per2 (1 - c₀) c₀)
      (per2 (-F) (1 - c₀ - F)) := by
  have hc1' : 0 < 1 - c₀ := by linarith
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  have e0 : β * 1 * U.du (1 - c₀) = U.du c₀ := by rw [hc]; ring
  have e1 : β * 1 * U.du c₀ ≤ U.du (1 - c₀) := by nlinarith
  unfold ye
  exact per2_optimal U h0.le h1 hc1' hc0 le_rfl (by linarith) (by ring) (by ring) (by ring) e1
    (fun h => absurd h (lt_irrefl _)) e0.le (fun _ => e0)

/-- LS, Exercise 28.10, p. 1205-1206: with no initial debts and currency `M/N` held by the even
agents, and the tail from `t = 1` of Exercise 28.9(c) (`R_t = 1`, real balances
`x = 1 - c₀ - 2F`), the time-0 return `r = p₀/p₁` on currency and loans solves
`u'(1 - (x + F)/r) = βru'(1 - c₀)`; it lies in `(x + F, 1)`, so `p₀ = rp < p`, and the odd agents
consume `c^o_0 = 1 - (x + F)/r > c₀` at `t = 0` while lending `F/r` and buying all the currency.
These plans are optimal for both types (the even agents borrow to the limit `F/r` at `t = 0`). -/
theorem exercise_28_10 (h0 : 0 < β) (h1 : β < 1) {c₀ F : ℝ} (hc0 : 0 < c₀)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hF0 : 0 < F) (hF : 2 * F < 1 - c₀) :
    ∃ r, 1 - c₀ - F < r ∧ r < 1 ∧
      U.du (1 - (1 - c₀ - F) / r) = β * r * U.du (1 - c₀) ∧ c₀ < 1 - (1 - c₀ - F) / r ∧
      Optimal2 U β yo (Function.update (fun _ => 1) 0 r) (Function.update (fun _ => 1) 0 r)
        (fun _ => 0) (Function.update (fun _ => -F) 0 (-F / r)) 0
        (Function.update (per2 c₀ (1 - c₀)) 0 (1 - (1 - c₀ - F) / r))
        (Function.update (per2 (1 - c₀ - 2 * F) 0) 0 ((1 - c₀ - 2 * F) / r))
        (Function.update (per2 F (-F)) 0 (F / r)) ∧
      Optimal2 U β ye (Function.update (fun _ => 1) 0 r) (Function.update (fun _ => 1) 0 r)
        (fun _ => 0) (Function.update (fun _ => -F) 0 (-F / r)) ((1 - c₀ - 2 * F) / r)
        (Function.update (per2 (1 - c₀) c₀) 0 ((1 - c₀ - F) / r))
        (per2 0 (1 - c₀ - 2 * F)) (Function.update (per2 (-F) F) 0 (-F / r)) ∧
      (1 - (1 - c₀ - F) / r) + (1 - c₀ - F) / r = 1 := by
  set X := 1 - c₀ - F with hX
  have hc1' : 0 < 1 - c₀ := by linarith
  have hX0 : 0 < X := by linarith
  have hX1 : X < 1 - c₀ := by linarith
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  have hhalf := U.root_gt_half h1 hc0 (by linarith) hc
  -- the time-0 return
  obtain ⟨z, hz0, hzle, hz⟩ := U.exists_du_gt (by linarith : (0 : ℝ) < 1 - X)
    (β * U.du (1 - c₀))
  have hzc : z < c₀ := by
    rw [← hc] at hz
    by_contra h
    exact absurd (U.du_le hc0 (not_lt.1 h)) (not_le.2 hz)
  set rlo := X / (1 - z) with hrlo
  have hz1 : 0 < 1 - z := by linarith
  have hrlo1 : rlo < 1 := by rw [hrlo, div_lt_one hz1]; linarith
  have hrloX : X < rlo := by
    rw [hrlo, lt_div_iff₀ hz1]; nlinarith
  have hrlo0 : 0 < rlo := by linarith
  set φ : ℝ → ℝ := fun r => U.du (1 - X / r) - β * r * U.du (1 - c₀) with hφ
  have hpos : ∀ r, rlo ≤ r → z ≤ 1 - X / r := by
    intro r hr
    have : X / r ≤ X / rlo := div_le_div_of_nonneg_left hX0.le hrlo0 hr
    have e : X / rlo = 1 - z := by rw [hrlo]; field_simp
    linarith
  have hcont : ContinuousOn φ (Set.Icc rlo 1) := by
    have hr0 : ∀ r ∈ Set.Icc rlo 1, r ≠ 0 := fun r hr => by linarith [hr.1]
    have hm : Set.MapsTo (fun r : ℝ => 1 - X / r) (Set.Icc rlo 1) (Set.Ioi 0) :=
      fun r hr => Set.mem_Ioi.2 (lt_of_lt_of_le hz0 (hpos r hr.1))
    exact (U.du_cont.comp (continuousOn_const.sub (continuousOn_const.div continuousOn_id hr0))
      hm).sub ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
  have hφ1 : φ 1 < 0 := by
    simp only [hφ, div_one, mul_one]
    have : U.du (1 - X) < U.du c₀ := U.du_lt hc0 (by rw [hX]; linarith)
    linarith
  have hφlo : 0 < φ rlo := by
    simp only [hφ]
    have e : 1 - X / rlo = z := by rw [hrlo]; field_simp; ring
    rw [e]
    have : β * rlo * U.du (1 - c₀) < β * U.du (1 - c₀) := by
      have := mul_lt_mul_of_pos_left hrlo1 (mul_pos h0 hu')
      nlinarith
    linarith
  obtain ⟨r, hr, hre⟩ := intermediate_value_Icc' hrlo1.le hcont ⟨hφ1.le, hφlo.le⟩
  have hr1 : r < 1 := by
    rcases hr.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hre; linarith
  have hr0 : 0 < r := by linarith [hr.1]
  have hrX : X < r := lt_of_lt_of_le hrloX hr.1
  have hroot : U.du (1 - X / r) = β * r * U.du (1 - c₀) := by simp only [hφ] at hre; linarith
  have hco0 : 0 < 1 - X / r := lt_of_lt_of_le hz0 (hpos r hr.1)
  have hcgt : c₀ < 1 - X / r := by
    rw [← U.du_lt_iff hco0 hc0, hroot, hc]
    have := mul_lt_mul_of_pos_left hr1 (mul_pos h0 hu')
    nlinarith
  have hrX' : r * (X / r) = X := by field_simp
  have hrF : r * (-F / r) = -F := by field_simp
  -- odd agents
  have e0 : β * 1 * U.du (1 - c₀) = U.du c₀ := by rw [hc]; ring
  have e1 : β * 1 * U.du c₀ ≤ U.du (1 - c₀) := by nlinarith
  have hodd := upd_optimal U h0.le h1 (Y0 := 1) (Y1 := 0) (Rb := 1) (Lb := -F) (w := 0)
    (R0 := r) (L0 := -F / r) (C0 := c₀) (C1 := 1 - c₀) (A0 := X) (A1 := -F)
    (c00 := 1 - X / r) (a00 := X / r) hc0 hc1' hco0 (by linarith : -F ≤ X) le_rfl
    (by rw [div_le_div_iff_of_pos_right hr0]; linarith) (by ring)
    (by rw [hrX', hX]; ring) (by rw [hX]; ring) (by rw [hX]; ring) hroot.symm.le
    (fun _ => hroot.symm) e0.le (fun _ => e0) e1 (fun h => absurd h (lt_irrefl _))
  -- even agents
  have hXr : X / r < 1 - c₀ := by linarith
  have he00 : β * r * U.du c₀ ≤ U.du (X / r) := by
    have a1 : U.du (1 - c₀) < U.du (X / r) := U.du_lt (by positivity) hXr
    have a2 : U.du c₀ < U.du (1 - c₀) := U.du_lt hc1' (by linarith)
    have a3 : β * r < 1 := by nlinarith
    nlinarith
  have heven := upd_optimal U h0.le h1 (Y0 := 0) (Y1 := 1) (Rb := 1) (Lb := -F)
    (w := (1 - c₀ - 2 * F) / r) (R0 := r) (L0 := -F / r) (C0 := 1 - c₀) (C1 := c₀)
    (A0 := -F) (A1 := X) (c00 := X / r) (a00 := -F / r) hc1' hc0 (by positivity : 0 < X / r)
    le_rfl (by linarith : -F ≤ X) le_rfl (by rw [hX]; field_simp; ring)
    (by rw [hrF, hX]; ring) (by rw [hX]; ring) (by rw [hX]; ring) he00
    (fun h => absurd h (lt_irrefl _)) e1 (fun h => absurd h (lt_irrefl _)) e0.le (fun _ => e0)
  refine ⟨r, hrX, hr1, hroot, hcgt, ?_, ?_, by ring⟩
  · refine split_optimal2 U ?_ (fun t => ?_) (fun t => ?_)
    · have e : (fun t => Function.update (per2 (1 - c₀ - 2 * F) 0) 0 ((1 - c₀ - 2 * F) / r) t +
          Function.update (per2 F (-F)) 0 (F / r) t) =
          Function.update (per2 X (-F)) 0 (X / r) := by
        funext t; rcases t with _ | t
        · simp only [Function.update_self]; rw [hX]; field_simp; ring
        · simp only [Function.update_of_ne (show t + 1 ≠ 0 by omega)]
          unfold per2; split_ifs <;> ring
      rw [e]; unfold yo; exact hodd
    · rcases t with _ | t
      · simp only [Function.update_self]; exact div_nonneg (by linarith) hr0.le
      · simp only [Function.update_of_ne (show t + 1 ≠ 0 by omega)]
        unfold per2; split_ifs <;> linarith
    · rcases t with _ | t
      · simp only [Function.update_self]
        rw [div_le_div_iff_of_pos_right hr0]; linarith
      · simp only [Function.update_of_ne (show t + 1 ≠ 0 by omega)]
        unfold per2; split_ifs <;> linarith
  · refine split_optimal2 U ?_ (fun t => ?_) (fun t => ?_)
    · have e : (fun t => per2 0 (1 - c₀ - 2 * F) t +
          Function.update (per2 (-F) F) 0 (-F / r) t) =
          Function.update (per2 (-F) X) 0 (-F / r) := by
        funext t; rcases t with _ | t
        · simp only [Function.update_self, per2_zero, zero_add]
        · simp only [Function.update_of_ne (show t + 1 ≠ 0 by omega)]
          unfold per2; split_ifs <;> ring
      rw [e]; unfold ye; exact heven
    · unfold per2; split_ifs <;> linarith
    · rcases t with _ | t
      · simp only [Function.update_self, le_refl]
      · simp only [Function.update_of_ne (show t + 1 ≠ 0 by omega)]
        unfold per2; split_ifs <;> linarith

/-- LS, Exercise 28.11(a)-(b), p. 1206 (with the corrected initial debts of Exercise 28.9): when
the government issues `M̄ - M = pΔ` to buy `Δ ∈ (0, F)` of the even agents' IOUs and then keeps
the currency stock constant (net interest is zero at `R = 1`), the allocation (28.4.3) with the
constant price level `p = M/(N(1 - c₀ - 2F))` is an equilibrium: the odd agents hold currency
`x + Δ` and lend `F - Δ`, and the bond market clears with the government's `Δ`. The price level
does not depend on `Δ`. -/
theorem exercise_28_11 (h0 : 0 < β) (h1 : β < 1) {c₀ F Δ MN : ℝ} (hc0 : 0 < c₀)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hF0 : 0 < F) (hF : 2 * F < 1 - c₀) (hΔ0 : 0 < Δ)
    (hΔ : Δ < F) (hMN : 0 < MN) :
    Optimal2 U β yo (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => -F) (-F)
        (per2 c₀ (1 - c₀)) (per2 (1 - c₀ - 2 * F + Δ) 0) (per2 (F - Δ) (-F)) ∧
      Optimal2 U β ye (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => -F) (1 - c₀ - F)
        (per2 (1 - c₀) c₀) (per2 0 (1 - c₀ - 2 * F + Δ)) (per2 (-F) (F - Δ)) ∧
      (∀ t, per2 (F - Δ) (-F) t + per2 (-F) (F - Δ) t + Δ = 0) ∧
      (MN + MN / (1 - c₀ - 2 * F) * Δ) / (MN / (1 - c₀ - 2 * F)) = 1 - c₀ - 2 * F + Δ ∧
      (MN + MN / (1 - c₀ - 2 * F) * Δ - MN) / (MN / (1 - c₀ - 2 * F)) = Δ := by
  have hx : 0 < 1 - c₀ - 2 * F := by linarith
  have hodd := inside_odd_single U h0 h1 hc0 hc hF0 hF.le
  have heven := inside_even_single U h0 h1 hc0 hc hF0 hF.le
  have hp : 0 < MN / (1 - c₀ - 2 * F) := div_pos hMN hx
  refine ⟨split_optimal2 U ?_ (fun t => by unfold per2; split_ifs <;> linarith)
    (fun t => by unfold per2; split_ifs <;> linarith),
    split_optimal2 U ?_ (fun t => by unfold per2; split_ifs <;> linarith)
    (fun t => by unfold per2; split_ifs <;> linarith),
    fun t => by unfold per2; split_ifs <;> ring, by field_simp, by field_simp; ring⟩
  · have e : (fun t => per2 (1 - c₀ - 2 * F + Δ) 0 t + per2 (F - Δ) (-F) t) =
        per2 (1 - c₀ - F) (-F) := by
      funext t; unfold per2; split_ifs <;> ring
    rw [e]; exact hodd
  · have e : (fun t => per2 0 (1 - c₀ - 2 * F + Δ) t + per2 (-F) (F - Δ) t) =
        per2 (-F) (1 - c₀ - F) := by
      funext t; unfold per2; split_ifs <;> ring
    rw [e]; exact heven

/-- LS, Exercise 28.11(c), p. 1206: the quantity theory fails: a larger open-market purchase `Δ`
raises the currency stock `M̄ = M + pΔ` while leaving the price level `p` unchanged, so `p/M̄` is
not constant across economies. -/
theorem exercise_28_11_quantity_theory_fails {c₀ F Δ₁ Δ₂ MN : ℝ} (hMN : 0 < MN)
    (hx : 2 * F < 1 - c₀) (hΔ : 0 ≤ Δ₁) (h12 : Δ₁ < Δ₂) :
    MN + MN / (1 - c₀ - 2 * F) * Δ₁ < MN + MN / (1 - c₀ - 2 * F) * Δ₂ ∧
      MN / (1 - c₀ - 2 * F) / (MN + MN / (1 - c₀ - 2 * F) * Δ₁) ≠
        MN / (1 - c₀ - 2 * F) / (MN + MN / (1 - c₀ - 2 * F) * Δ₂) := by
  have hp : 0 < MN / (1 - c₀ - 2 * F) := div_pos hMN (by linarith)
  have hlt : MN + MN / (1 - c₀ - 2 * F) * Δ₁ < MN + MN / (1 - c₀ - 2 * F) * Δ₂ := by
    have := mul_lt_mul_of_pos_left h12 hp; linarith
  have h1 : 0 < MN + MN / (1 - c₀ - 2 * F) * Δ₁ := by positivity
  refine ⟨hlt, fun heq => ?_⟩
  rw [div_eq_div_iff h1.ne' (by linarith)] at heq
  have := mul_lt_mul_of_pos_left hlt hp
  linarith

end LS.CreditCurrency

set_option linter.style.longLine false
#print axioms LS.CreditCurrency.Utility
#print axioms LS.CreditCurrency.Utility.mk
#print axioms LS.CreditCurrency.Utility.u
#print axioms LS.CreditCurrency.Utility.du
#print axioms LS.CreditCurrency.Utility.hasDeriv
#print axioms LS.CreditCurrency.Utility.du_pos
#print axioms LS.CreditCurrency.Utility.du_anti
#print axioms LS.CreditCurrency.Utility.du_cont
#print axioms LS.CreditCurrency.Utility.inada
#print axioms LS.CreditCurrency.Utility.strictConcave
#print axioms LS.CreditCurrency.Utility.tangent
#print axioms LS.CreditCurrency.Utility.tangent_strict
#print axioms LS.CreditCurrency.Utility.u_lt
#print axioms LS.CreditCurrency.Utility.du_lt
#print axioms LS.CreditCurrency.Utility.du_le
#print axioms LS.CreditCurrency.Utility.du_lt_iff
#print axioms LS.CreditCurrency.Utility.du_inj
#print axioms LS.CreditCurrency.Utility.exists_du_gt
#print axioms LS.CreditCurrency.Utility.exists_root
#print axioms LS.CreditCurrency.Utility.root_unique
#print axioms LS.CreditCurrency.Utility.root_gt_half
#print axioms LS.CreditCurrency.Utility.root_eq_half
#print axioms LS.CreditCurrency.Utility.root_lt_half
#print axioms LS.CreditCurrency.Utility.root_anti
#print axioms LS.CreditCurrency.Utility.jensen_two
#print axioms LS.CreditCurrency.logUtility
#print axioms LS.CreditCurrency.powerUtility
#print axioms LS.CreditCurrency.per2
#print axioms LS.CreditCurrency.per2_zero
#print axioms LS.CreditCurrency.per2_succ
#print axioms LS.CreditCurrency.per2_two_mul
#print axioms LS.CreditCurrency.per2_two_mul_add_one
#print axioms LS.CreditCurrency.yo
#print axioms LS.CreditCurrency.ye
#print axioms LS.CreditCurrency.yo_add_ye
#print axioms LS.CreditCurrency.hasSum_per2
#print axioms LS.CreditCurrency.hasSum_const
#print axioms LS.CreditCurrency.disc
#print axioms LS.CreditCurrency.Feasible
#print axioms LS.CreditCurrency.Optimal
#print axioms LS.CreditCurrency.disc_per2
#print axioms LS.CreditCurrency.hasSum_disc_per2
#print axioms LS.CreditCurrency.tvc_of_bounded
#print axioms LS.CreditCurrency.hh_partial_bound
#print axioms LS.CreditCurrency.hh_optimal_of_euler
#print axioms LS.CreditCurrency.pertC
#print axioms LS.CreditCurrency.pertA
#print axioms LS.CreditCurrency.feasible_pert
#print axioms LS.CreditCurrency.hasSum_disc_pert
#print axioms LS.CreditCurrency.hh_perturb
#print axioms LS.CreditCurrency.hasDerivAt_pert
#print axioms LS.CreditCurrency.hh_euler_le_of_optimal
#print axioms LS.CreditCurrency.hh_euler_eq_of_optimal
#print axioms LS.CreditCurrency.NominalFeasible
#print axioms LS.CreditCurrency.NominalOptimal
#print axioms LS.CreditCurrency.nominal_iff_real
#print axioms LS.CreditCurrency.nominalOptimal_iff
#print axioms LS.CreditCurrency.Feasible2
#print axioms LS.CreditCurrency.Optimal2
#print axioms LS.CreditCurrency.feasible_of_feasible2
#print axioms LS.CreditCurrency.feasible2_of_feasible
#print axioms LS.CreditCurrency.optimal2_of_optimal
#print axioms LS.CreditCurrency.optimal_of_optimal2
#print axioms LS.CreditCurrency.feasible_of_feasible2_le
#print axioms LS.CreditCurrency.optimal2_of_optimal_le
#print axioms LS.CreditCurrency.ParetoFeasible
#print axioms LS.CreditCurrency.hasSum_disc_const
#print axioms LS.CreditCurrency.eq_28_3_3_exists
#print axioms LS.CreditCurrency.eq_28_3_3
#print axioms LS.CreditCurrency.pareto_pointwise
#print axioms LS.CreditCurrency.pareto_weighted_max
#print axioms LS.CreditCurrency.pareto_weighted_strict
#print axioms LS.CreditCurrency.pareto_optimal_const
#print axioms LS.CreditCurrency.ADOptimal
#print axioms LS.CreditCurrency.ad_optimal_of_foc
#print axioms LS.CreditCurrency.ad_strict
#print axioms LS.CreditCurrency.eq_28_3_4
#print axioms LS.CreditCurrency.ad_value_odd
#print axioms LS.CreditCurrency.ad_value_even
#print axioms LS.CreditCurrency.eq_28_3_5
#print axioms LS.CreditCurrency.Definition1
#print axioms LS.CreditCurrency.definition_1_equilibrium
#print axioms LS.CreditCurrency.ad_unique
#print axioms LS.CreditCurrency.ad_pareto_optimal
#print axioms LS.CreditCurrency.Definition2
#print axioms LS.CreditCurrency.ricardian_allocation
#print axioms LS.CreditCurrency.ricardian_proposition
#print axioms LS.CreditCurrency.gov_return_eq
#print axioms LS.CreditCurrency.gov_debt_identity
#print axioms LS.CreditCurrency.gov_pv_iff
#print axioms LS.CreditCurrency.gov_debt_eq_pv
#print axioms LS.CreditCurrency.LoanFeasible
#print axioms LS.CreditCurrency.NoPonzi
#print axioms LS.CreditCurrency.loan_partial
#print axioms LS.CreditCurrency.loan_to_ad
#print axioms LS.CreditCurrency.ad_to_loan
#print axioms LS.CreditCurrency.LoanOptimal
#print axioms LS.CreditCurrency.loan_optimal_of_ad
#print axioms LS.CreditCurrency.ad_implementable
#print axioms LS.CreditCurrency.per2_optimal
#print axioms LS.CreditCurrency.eq_28_4_4
#print axioms LS.CreditCurrency.eq_28_4_5
#print axioms LS.CreditCurrency.Definition3
#print axioms LS.CreditCurrency.real_income_zero
#print axioms LS.CreditCurrency.real_return_const
#print axioms LS.CreditCurrency.definition_3_equilibrium
#print axioms LS.CreditCurrency.definition_3_necessary
#print axioms LS.CreditCurrency.fig_28_4_1_slopes
#print axioms LS.CreditCurrency.periodic_dominated
#print axioms LS.CreditCurrency.monetary_not_pareto
#print axioms LS.CreditCurrency.eastEndowment
#print axioms LS.CreditCurrency.westEndowment
#print axioms LS.CreditCurrency.turnpike_endowment_east
#print axioms LS.CreditCurrency.turnpike_endowment_west
#print axioms LS.CreditCurrency.turnpike_never_meet_again
#print axioms LS.CreditCurrency.eq_28_6_1
#print axioms LS.CreditCurrency.eq_28_6_2_exists
#print axioms LS.CreditCurrency.friedman_p0
#print axioms LS.CreditCurrency.eq_28_6_3_iff
#print axioms LS.CreditCurrency.friedmanTransfer
#print axioms LS.CreditCurrency.FriedmanEqm
#print axioms LS.CreditCurrency.friedman_equilibrium
#print axioms LS.CreditCurrency.friedman_necessary
#print axioms LS.CreditCurrency.welfare_hasSum_odd
#print axioms LS.CreditCurrency.welfare_hasSum_even
#print axioms LS.CreditCurrency.welfare_deriv_odd
#print axioms LS.CreditCurrency.welfare_deriv_even
#print axioms LS.CreditCurrency.welfare_strictConcave_odd
#print axioms LS.CreditCurrency.welfare_strictConcave_even
#print axioms LS.CreditCurrency.welfare_odd_max
#print axioms LS.CreditCurrency.welfare_even_max_lt_half
#print axioms LS.CreditCurrency.welfare_even_decreasing
#print axioms LS.CreditCurrency.prefer_zero_inflation
#print axioms LS.CreditCurrency.welfare_veil
#print axioms LS.CreditCurrency.welfare_veil_max
#print axioms LS.CreditCurrency.friedman_rule
#print axioms LS.CreditCurrency.fig_28_6_1_inside
#print axioms LS.CreditCurrency.fig_28_6_1_friedman_optimal
#print axioms LS.CreditCurrency.eq_28_7_2
#print axioms LS.CreditCurrency.Definition4
#print axioms LS.CreditCurrency.eq_28_7_5
#print axioms LS.CreditCurrency.eq_28_7_6
#print axioms LS.CreditCurrency.inflation_p0
#print axioms LS.CreditCurrency.definition_4_equilibrium
#print axioms LS.CreditCurrency.mtilde
#print axioms LS.CreditCurrency.mtilde_x_eq
#print axioms LS.CreditCurrency.mtilde_x_eq'
#print axioms LS.CreditCurrency.eq_28_7_7
#print axioms LS.CreditCurrency.frac_lt
#print axioms LS.CreditCurrency.money_demand_strictMono
#print axioms LS.CreditCurrency.money_demand_const
#print axioms LS.CreditCurrency.money_demand_strictAnti
#print axioms LS.CreditCurrency.money_demand_slope_misprint
#print axioms LS.CreditCurrency.fig_28_7_3_check
#print axioms LS.CreditCurrency.revenue
#print axioms LS.CreditCurrency.mtilde_pos
#print axioms LS.CreditCurrency.mtilde_lt_one
#print axioms LS.CreditCurrency.revenue_unique
#print axioms LS.CreditCurrency.revenue_root_log
#print axioms LS.CreditCurrency.mtilde_continuousOn
#print axioms LS.CreditCurrency.revenue_continuousOn
#print axioms LS.CreditCurrency.revenue_tendsto_gt_one
#print axioms LS.CreditCurrency.revenue_exists_gt_one
#print axioms LS.CreditCurrency.revenue_tendsto_lt_one
#print axioms LS.CreditCurrency.laffer_two_roots
#print axioms LS.CreditCurrency.eq_28_7_8_of_root
#print axioms LS.CreditCurrency.power_definition_4
#print axioms LS.CreditCurrency.legal_mrs_odd
#print axioms LS.CreditCurrency.legal_mrs_even
#print axioms LS.CreditCurrency.legalUo
#print axioms LS.CreditCurrency.legalUe
#print axioms LS.CreditCurrency.legal_pareto_improvement
#print axioms LS.CreditCurrency.legal_scheme_return
#print axioms LS.CreditCurrency.legal_budget_line_misprint
#print axioms LS.CreditCurrency.eq_28_9_2
#print axioms LS.CreditCurrency.TwoFeasible
#print axioms LS.CreditCurrency.TwoOptimal
#print axioms LS.CreditCurrency.twoFeasible_iff
#print axioms LS.CreditCurrency.twoOptimal_iff
#print axioms LS.CreditCurrency.feasible2_of_agg
#print axioms LS.CreditCurrency.eq_28_9_3
#print axioms LS.CreditCurrency.Definition5
#print axioms LS.CreditCurrency.moneySupply
#print axioms LS.CreditCurrency.moneySupply_budget
#print axioms LS.CreditCurrency.world_money
#print axioms LS.CreditCurrency.definition_5_equilibrium
#print axioms LS.CreditCurrency.exchange_rate_indeterminacy
#print axioms LS.CreditCurrency.Utility.exists_du_eq
#print axioms LS.CreditCurrency.Utility.duInv
#print axioms LS.CreditCurrency.Utility.duInv_spec
#print axioms LS.CreditCurrency.Utility.duInv_du
#print axioms LS.CreditCurrency.Utility.duInv_continuousAt
#print axioms LS.CreditCurrency.Utility.chi
#print axioms LS.CreditCurrency.Utility.chi_spec
#print axioms LS.CreditCurrency.Utility.chi_zero
#print axioms LS.CreditCurrency.Utility.chi_euler
#print axioms LS.CreditCurrency.Utility.chi_succ_lt
#print axioms LS.CreditCurrency.Utility.chi_anti
#print axioms LS.CreditCurrency.Utility.chi_lt
#print axioms LS.CreditCurrency.Utility.chi_continuousOn
#print axioms LS.CreditCurrency.eq_28_10_1
#print axioms LS.CreditCurrency.commodity_odd_optimal
#print axioms LS.CreditCurrency.Definition6
#print axioms LS.CreditCurrency.sum_ye_even
#print axioms LS.CreditCurrency.sum_ye
#print axioms LS.CreditCurrency.eq_28_10_2
#print axioms LS.CreditCurrency.eq_28_10_3
#print axioms LS.CreditCurrency.fn_8_zero_holdings_even
#print axioms LS.CreditCurrency.commodity_case1
#print axioms LS.CreditCurrency.runSum
#print axioms LS.CreditCurrency.runSum_root
#print axioms LS.CreditCurrency.runSum_succ
#print axioms LS.CreditCurrency.pair_gt
#print axioms LS.CreditCurrency.gluedC
#print axioms LS.CreditCurrency.gluedA
#print axioms LS.CreditCurrency.glued_holdings_nonneg
#print axioms LS.CreditCurrency.glued_optimal
#print axioms LS.CreditCurrency.gluedA_horizon
#print axioms LS.CreditCurrency.commodity_case2
#print axioms LS.CreditCurrency.even_optimal_exists
#print axioms LS.CreditCurrency.definition_6_exists
#print axioms LS.CreditCurrency.fiat_virtue
#print axioms LS.CreditCurrency.commodity_case1_exports
#print axioms LS.CreditCurrency.upd_optimal
#print axioms LS.CreditCurrency.hh_budget_binds
#print axioms LS.CreditCurrency.feasible2_of_agg'
#print axioms LS.CreditCurrency.yo3
#print axioms LS.CreditCurrency.ye3
#print axioms LS.CreditCurrency.hasSum_ye3
#print axioms LS.CreditCurrency.hasSum_yo3
#print axioms LS.CreditCurrency.exercise_28_1
#print axioms LS.CreditCurrency.LoanEquilibrium
#print axioms LS.CreditCurrency.exercise_28_2_b
#print axioms LS.CreditCurrency.exercise_28_2_c
#print axioms LS.CreditCurrency.StockFeasible
#print axioms LS.CreditCurrency.StockOptimal
#print axioms LS.CreditCurrency.stock_to_ad
#print axioms LS.CreditCurrency.exercise_28_3_b
#print axioms LS.CreditCurrency.exercise_28_4
#print axioms LS.CreditCurrency.exercise_28_5
#print axioms LS.CreditCurrency.exercise_28_6
#print axioms LS.CreditCurrency.exercise_28_6_alpha_one
#print axioms LS.CreditCurrency.split_optimal2
#print axioms LS.CreditCurrency.unused_optimal2
#print axioms LS.CreditCurrency.log_root
#print axioms LS.CreditCurrency.log_pair_lt
#print axioms LS.CreditCurrency.exercise_28_7_a
#print axioms LS.CreditCurrency.exercise_28_7_b
#print axioms LS.CreditCurrency.exercise_28_7_b_dominates
#print axioms LS.CreditCurrency.exercise_28_7_c
#print axioms LS.CreditCurrency.exercise_28_8
#print axioms LS.CreditCurrency.exercise_28_8_iff
#print axioms LS.CreditCurrency.exercise_28_8_price_mono
#print axioms LS.CreditCurrency.exercise_28_9_b
#print axioms LS.CreditCurrency.exercise_28_9_c
#print axioms LS.CreditCurrency.exercise_28_9_c_price
#print axioms LS.CreditCurrency.exercise_28_9_c_printed
#print axioms LS.CreditCurrency.exercise_28_9_ef_eqm
#print axioms LS.CreditCurrency.exercise_28_9_f
#print axioms LS.CreditCurrency.exercise_28_9_e
#print axioms LS.CreditCurrency.exercise_28_9_e_printed
#print axioms LS.CreditCurrency.inside_odd_single
#print axioms LS.CreditCurrency.inside_even_single
#print axioms LS.CreditCurrency.exercise_28_10
#print axioms LS.CreditCurrency.exercise_28_11
#print axioms LS.CreditCurrency.exercise_28_11_quantity_theory_fails
