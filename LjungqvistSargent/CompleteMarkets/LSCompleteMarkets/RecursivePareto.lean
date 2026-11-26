/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.Examples
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Recursive version of the Pareto problem

Ljungqvist and Sargent (LS), §8.12, pp. 285–287.

Two consumers share the constant aggregate endowment `1` (the setting of Example 2), so an
allocation is a plan `x = c¹ ∈ L∞₊` with `x ≤ 1` and `c² = 1 − x`.

* The constant allocation `c` delivers `v = u₁(c)/(1 − β)` and `P(v) = u₂(1 − c)/(1 − β)`, which
  satisfy the recursions of p. 285–286 with `w_s = v` (`ls_rp_recursion`).
* The Pareto frontier (beyond the text, which asserts the properties of `P` it uses): by Jensen's
  inequality along the tree (`ls_rp_jensen`), every allocation that promises consumer 1 at least
  `u₁(c*)/(1 − β)` gives consumer 2 at most `u₂(1 − c*)/(1 − β)` (`ls_rp_frontier`), which the
  constant allocation attains (`ls_U_const`). So `P(v) = u₂(1 − u₁⁻¹((1 − β)v))/(1 − β)`
  (`ls_rp_P`, `ls_rp_P_eq`) on `V = [u₁(ε)/(1 − β), u₁(1)/(1 − β)]`, and `P` is strictly concave
  on `V` (`ls_rp_P_strictConcave`), as the text asserts ("P(v) happens to be strictly concave").
* The first-order conditions (8.12.3) and the envelope condition: `P'(w_s) = P'(v)` forces
  `w_s = v` (`ls_rp_ws_eq_v`), and (8.12.4) forces `c_s` to be independent of `s`
  (`eq_8_12_4`, `ls_rp_ratio_injective`).

Correction: in the first display of p. 285 the probability is `Π_s`, printed `Πᵢ`.
-/

namespace LS.CompleteMarkets

open Miao.CompleteMarkets

variable {S : Type*}

/-- LS, pp. 285–286: at the constant allocation `c` the promised values `v = u₁(c)/(1 − β)` and
`P(v) = u₂(1 − c)/(1 − β)` satisfy `v = Σ_s [u₁(c) + β v] Π_s` and
`P(v) = Σ_s [u₂(1 − c) + β P(v)] Π_s` (continuation values `w_s = v`). -/
theorem ls_rp_recursion [Fintype S] {pS : S → ℝ} (hpS : ∑ s, pS s = 1) {β a b : ℝ}
    (hβ : β < 1) :
    a / (1 - β) = ∑ s, (a + β * (a / (1 - β))) * pS s ∧
      b / (1 - β) = ∑ s, (b + β * (b / (1 - β))) * pS s := by
  have h1 : (1 - β) ≠ 0 := by linarith
  simp only [← Finset.mul_sum, hpS, mul_one]
  constructor <;> field_simp <;> ring

/-- The discounted utility of a constant plan: `Uᵢ(c) = uᵢ(c)/(1 − β)`. -/
theorem ls_U_const [Fintype S] {ι : Type*} (E : POEconomy ι S) (i : ι) (c : ℝ) :
    po_U E i (fun _ => c) = E.u i c * (1 - E.β)⁻¹ := by
  unfold po_U
  rw [tsum_mul_right, ls_tsum_w, mul_comm]

/-- Jensen's inequality along the tree: with the mean `m = (1 − β) Σ βᵗ π_t x_t > 0`,
`Uᵢ(x) ≤ uᵢ(m)/(1 − β)` for concave `uᵢ` differentiable at `m`. -/
theorem ls_rp_jensen [Fintype S] {ι : Type*} (E : POEconomy ι S) (i : ι)
    (hconc : ConcaveOn ℝ (Set.Ici 0) (E.u i)) {x : List S → ℝ} (hx : x ∈ po_Lplus S) {m : ℝ}
    (hm : 0 < m) (hmdef : m = (1 - E.β) * ∑' h, po_w E h * x h)
    (hd : DifferentiableAt ℝ (E.u i) m) : po_U E i x ≤ E.u i m * (1 - E.β)⁻¹ := by
  have hb1 : (1 - E.β) ≠ 0 := by linarith [E.β_lt_one]
  have hsw := po_summable_w E
  have hsx : Summable fun h => po_w E h * x h :=
    eq_13_5 (ls_w_L1 E) (po_Lplus_subset_Linfty hx)
  have hrhs : Summable fun h => po_w E h * (E.u i m + deriv (E.u i) m * (x h - m)) := by
    have := (hsw.mul_right (E.u i m - deriv (E.u i) m * m)).add
      (hsx.mul_left (deriv (E.u i) m))
    refine this.congr fun h => ?_
    ring
  have hle : po_U E i x ≤ ∑' h, po_w E h * (E.u i m + deriv (E.u i) m * (x h - m)) :=
    (eq_13_1 E i hx).tsum_le_tsum (fun h => mul_le_mul_of_nonneg_left
      (po_tangent hconc hm (hx.1 h) hd) (po_w_nonneg E h)) hrhs
  have hval : ∑' h, po_w E h * (E.u i m + deriv (E.u i) m * (x h - m)) =
      E.u i m * (1 - E.β)⁻¹ := by
    have e : (fun h => po_w E h * (E.u i m + deriv (E.u i) m * (x h - m))) =
        fun h => po_w E h * (E.u i m - deriv (E.u i) m * m) +
          deriv (E.u i) m * (po_w E h * x h) := by
      funext h
      ring
    rw [e, (hsw.mul_right _).tsum_add (hsx.mul_left _), tsum_mul_right, tsum_mul_left,
      ls_tsum_w]
    have hx' : ∑' h, po_w E h * x h = m * (1 - E.β)⁻¹ := by
      rw [hmdef]
      field_simp
    rw [hx']
    ring
  linarith

/-- If a nonnegative plan has mean zero, `Σ βᵗ π_t x_t = 0`, then `Uᵢ(x) = uᵢ(0)/(1 − β)`. -/
theorem ls_rp_mean_zero [Fintype S] {ι : Type*} (E : POEconomy ι S) (i : ι) {x : List S → ℝ}
    (hx : x ∈ po_Lplus S) (h0 : ∑' h, po_w E h * x h = 0) :
    po_U E i x = E.u i 0 * (1 - E.β)⁻¹ := by
  have hsx : Summable fun h => po_w E h * x h :=
    eq_13_5 (ls_w_L1 E) (po_Lplus_subset_Linfty hx)
  have hnn : ∀ h, 0 ≤ po_w E h * x h := fun h => mul_nonneg (po_w_nonneg E h) (hx.1 h)
  have hz := (hasSum_zero_iff_of_nonneg hnn).mp (h0 ▸ hsx.hasSum)
  rw [← ls_U_const E i 0]
  unfold po_U
  refine tsum_congr fun h => ?_
  have := congrFun hz h
  rcases mul_eq_zero.mp this with hw | hxh
  · rw [hw, zero_mul, zero_mul]
  · rw [hxh]

/-- The Pareto frontier of §8.12 (beyond the text): if an allocation `(x, 1 − x)` promises
consumer 1 at least `u₁(c*)/(1 − β)`, `0 < c* ≤ 1`, then consumer 2 gets at most
`u₂(1 − c*)/(1 − β)`; the constant allocation `c*` attains both (`ls_U_const`). -/
theorem ls_rp_frontier [Fintype S] (E : POEconomy (Fin 2) S) (hu : ∀ i, ls_Assumption (E.u i))
    {cs : ℝ} (hc0 : 0 < cs) (hc1 : cs ≤ 1) {x : List S → ℝ} (hx : x ∈ po_Lplus S)
    (hx1 : ∀ h, x h ≤ 1) (hU : E.u 0 cs * (1 - E.β)⁻¹ ≤ po_U E 0 x) :
    po_U E 1 (fun h => 1 - x h) ≤ E.u 1 (1 - cs) * (1 - E.β)⁻¹ := by
  have hb : 0 < 1 - E.β := by linarith [E.β_lt_one]
  have hbinv : 0 < (1 - E.β)⁻¹ := inv_pos.mpr hb
  have hx' : (fun h => 1 - x h) ∈ po_Lplus S :=
    ⟨fun h => by linarith [hx1 h], 1, by rintro _ ⟨h, rfl⟩; linarith [hx.1 h]⟩
  have hsw := po_summable_w E
  have hsx : Summable fun h => po_w E h * x h :=
    eq_13_5 (ls_w_L1 E) (po_Lplus_subset_Linfty hx)
  set m := (1 - E.β) * ∑' h, po_w E h * x h with hm
  have hm0 : 0 ≤ m := mul_nonneg hb.le (tsum_nonneg fun h => mul_nonneg (po_w_nonneg E h)
    (hx.1 h))
  have hcompl : ∑' h, po_w E h * (1 - x h) = (1 - m) * (1 - E.β)⁻¹ := by
    have e : (fun h => po_w E h * (1 - x h)) = fun h => po_w E h - po_w E h * x h := by
      funext h; ring
    rw [e, hsw.tsum_sub hsx, ls_tsum_w, hm]
    field_simp
  have hm1 : m ≤ 1 := by
    have : 0 ≤ ∑' h, po_w E h * (1 - x h) :=
      tsum_nonneg fun h => mul_nonneg (po_w_nonneg E h) (by linarith [hx1 h])
    rw [hcompl] at this
    nlinarith
  have hmono : ∀ i a b, 0 ≤ a → a ≤ b → E.u i a ≤ E.u i b := fun i a b ha hab =>
    (hu i).1.monotoneOn (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans hab)) hab
  rcases hm0.lt_or_eq with hmpos | hmz
  · have hj := ls_rp_jensen E 0 (hu 0).2.2.1.concaveOn hx hmpos hm
      (ls_differentiableAt (hu 0) hmpos)
    have hcm : cs ≤ m := by
      by_contra hlt
      push Not at hlt
      have := (hu 0).1 (Set.mem_Ici.mpr hmpos.le) (Set.mem_Ici.mpr hc0.le) hlt
      have := mul_lt_mul_of_pos_right this hbinv
      linarith
    rcases hm1.lt_or_eq with hm1' | hm1'
    · have hj2 := ls_rp_jensen E 1 (hu 1).2.2.1.concaveOn hx' (m := 1 - m) (by linarith)
        (by rw [hcompl]; field_simp) (ls_differentiableAt (hu 1) (by linarith))
      have := hmono 1 (1 - m) (1 - cs) (by linarith) (by linarith)
      have := mul_le_mul_of_nonneg_right this hbinv.le
      linarith
    · have hz : ∑' h, po_w E h * (1 - x h) = 0 := by rw [hcompl, hm1', sub_self, zero_mul]
      rw [ls_rp_mean_zero E 1 hx' hz]
      exact mul_le_mul_of_nonneg_right (hmono 1 0 (1 - cs) le_rfl (by linarith)) hbinv.le
  · have hz : ∑' h, po_w E h * x h = 0 := by
      have : (1 - E.β) * ∑' h, po_w E h * x h = 0 := by rw [← hm, ← hmz]
      exact (mul_eq_zero.mp this).resolve_left hb.ne'
    rw [ls_rp_mean_zero E 0 hx hz] at hU
    have := (hu 0).1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hc0.le) hc0
    have := mul_lt_mul_of_pos_right this hbinv
    linarith

/-- LS, §8.12: the Pareto frontier `P(v) = u₂(1 − u₁⁻¹((1 − β)v))/(1 − β)`, with `u₁⁻¹` taken on
`[ε, 1]`. -/
noncomputable def ls_rp_P (u1 u2 : ℝ → ℝ) (β ε v : ℝ) : ℝ :=
  u2 (1 - Function.invFunOn u1 (Set.Icc ε 1) ((1 - β) * v)) / (1 - β)

/-- On `V = [u₁(ε)/(1 − β), u₁(1)/(1 − β)]` the inverse `u₁⁻¹((1 − β)v)` exists in `[ε, 1]`. -/
theorem ls_rp_inv {u1 : ℝ → ℝ} (hu : ls_Assumption u1) {β ε : ℝ} (hβ : β < 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) {v : ℝ} (hv : v ∈ Set.Icc (u1 ε / (1 - β)) (u1 1 / (1 - β))) :
    Function.invFunOn u1 (Set.Icc ε 1) ((1 - β) * v) ∈ Set.Icc ε 1 ∧
      u1 (Function.invFunOn u1 (Set.Icc ε 1) ((1 - β) * v)) = (1 - β) * v := by
  have hb : 0 < 1 - β := by linarith
  have hcont : ContinuousOn u1 (Set.Icc ε 1) := fun x hx =>
    (ls_differentiableAt hu (hε.trans_le hx.1)).continuousAt.continuousWithinAt
  have hy : (1 - β) * v ∈ u1 '' Set.Icc ε 1 := by
    refine intermediate_value_Icc hε1 hcont ⟨?_, ?_⟩
    · have := hv.1
      rw [div_le_iff₀ hb] at this
      linarith
    · have := hv.2
      rw [le_div_iff₀ hb] at this
      linarith
  exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩

/-- LS, p. 285 ("when a type 1 person is promised `v = u₁(c)/(1 − β)`, a type 2 person attains
life-time utility `P(v) = u₂(1 − c)/(1 − β)`"). -/
theorem ls_rp_P_eq {u1 u2 : ℝ → ℝ} (hu : ls_Assumption u1) {β ε : ℝ} (hβ : β < 1)
    (hε : 0 < ε) {c : ℝ} (hc : c ∈ Set.Icc ε 1) :
    ls_rp_P u1 u2 β ε (u1 c / (1 - β)) = u2 (1 - c) / (1 - β) := by
  have hb : (1 - β) ≠ 0 := by linarith
  unfold ls_rp_P
  rw [mul_div_cancel₀ _ hb]
  have hy : u1 c ∈ u1 '' Set.Icc ε 1 := ⟨c, hc, rfl⟩
  have hinj : Set.InjOn u1 (Set.Icc ε 1) :=
    hu.1.injOn.mono fun x hx => Set.mem_Ici.mpr (hε.le.trans hx.1)
  rw [hinj (Function.invFunOn_mem hy) hc (Function.invFunOn_eq hy)]

/-- LS, p. 286 ("But `P(v)` happens to be strictly concave"): the frontier `P` is strictly
concave on `V = [u₁(ε)/(1 − β), u₁(1)/(1 − β)]`. -/
theorem ls_rp_P_strictConcave {u1 u2 : ℝ → ℝ} (hu1 : ls_Assumption u1) (hu2 : ls_Assumption u2)
    {β ε : ℝ} (hβ : β < 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    StrictConcaveOn ℝ (Set.Icc (u1 ε / (1 - β)) (u1 1 / (1 - β))) (ls_rp_P u1 u2 β ε) := by
  have hb : 0 < 1 - β := by linarith
  refine ⟨convex_Icc _ _, fun v1 hv1 v2 hv2 hne a b ha hb' hab => ?_⟩
  have hmid : a • v1 + b • v2 ∈ Set.Icc (u1 ε / (1 - β)) (u1 1 / (1 - β)) :=
    convex_Icc _ _ hv1 hv2 ha.le hb'.le hab
  obtain ⟨hc1, he1⟩ := ls_rp_inv hu1 hβ hε hε1 hv1
  obtain ⟨hc2, he2⟩ := ls_rp_inv hu1 hβ hε hε1 hv2
  obtain ⟨hcm, hem⟩ := ls_rp_inv hu1 hβ hε hε1 hmid
  unfold ls_rp_P
  simp only [smul_eq_mul] at hem hcm ⊢
  generalize Function.invFunOn u1 (Set.Icc ε 1) ((1 - β) * (a * v1 + b * v2)) = cm at hcm hem ⊢
  generalize Function.invFunOn u1 (Set.Icc ε 1) ((1 - β) * v1) = c1 at hc1 he1 ⊢
  generalize Function.invFunOn u1 (Set.Icc ε 1) ((1 - β) * v2) = c2 at hc2 he2 ⊢
  have hconc1 : ConcaveOn ℝ (Set.Ici 0) u1 := hu1.2.2.1.concaveOn
  have hlin : a * u1 c1 + b * u1 c2 ≤ u1 (a * c1 + b * c2) := by
    have := hconc1.2 (Set.mem_Ici.mpr (hε.le.trans hc1.1)) (Set.mem_Ici.mpr (hε.le.trans hc2.1))
      ha.le hb'.le hab
    simpa only [smul_eq_mul] using this
  have hcm_le : cm ≤ a * c1 + b * c2 := by
    by_contra hlt
    push Not at hlt
    have h0 : 0 ≤ a * c1 + b * c2 := by
      nlinarith [hε.le.trans hc1.1, hε.le.trans hc2.1]
    have := hu1.1 (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr (hε.le.trans hcm.1)) hlt
    rw [hem, he1, he2] at *
    nlinarith
  have hc12 : c1 ≠ c2 := by
    intro h
    apply hne
    have : (1 - β) * v1 = (1 - β) * v2 := by rw [← he1, ← he2, h]
    exact mul_left_cancel₀ hb.ne' this
  have hd1 : 0 ≤ 1 - c1 := by linarith [hc1.2]
  have hd2 : 0 ≤ 1 - c2 := by linarith [hc2.2]
  have hstrict : a * u2 (1 - c1) + b * u2 (1 - c2) < u2 (a * (1 - c1) + b * (1 - c2)) := by
    have := hu2.2.2.1.2 (Set.mem_Ici.mpr hd1) (Set.mem_Ici.mpr hd2)
      (fun h => hc12 (by linarith)) ha hb' hab
    simpa only [smul_eq_mul] using this
  have hmono : u2 (a * (1 - c1) + b * (1 - c2)) ≤ u2 (1 - cm) := by
    have h0 : 0 ≤ a * (1 - c1) + b * (1 - c2) := by positivity
    refine hu2.1.monotoneOn (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr (by linarith)) ?_
    nlinarith
  have key : a * u2 (1 - c1) + b * u2 (1 - c2) < u2 (1 - cm) := by linarith
  have : a * (u2 (1 - c1) / (1 - β)) + b * (u2 (1 - c2) / (1 - β)) =
      (a * u2 (1 - c1) + b * u2 (1 - c2)) / (1 - β) := by ring
  rw [this]
  exact div_lt_div_of_pos_right key hb

/-- LS, (8.12.3b) and the envelope condition, p. 286: `P'(w_s) = −θ = P'(v)`; since `P` is
strictly concave, `w_s = v`. -/
theorem ls_rp_ws_eq_v {P : ℝ → ℝ} {V : Set ℝ} (hP : StrictConcaveOn ℝ V P)
    (hd : ∀ x ∈ V, DifferentiableAt ℝ P x) {ws v θ : ℝ} (hws : ws ∈ V) (hv : v ∈ V)
    (hfoc : deriv P ws + θ = 0) (henv : deriv P v = -θ) : ws = v :=
  (hP.strictAntiOn_deriv hd).injOn hws hv (by linarith)

/-- LS, §8.12: the ratio `u₂'(1 − c)/u₁'(c)` is strictly increasing on `(0, 1)`, so it determines
`c`. -/
theorem ls_rp_ratio_injective {u1 u2 : ℝ → ℝ} (hu1 : ls_Assumption u1) (hu2 : ls_Assumption u2)
    {c c' : ℝ} (hc : c ∈ Set.Ioo 0 1) (hc' : c' ∈ Set.Ioo 0 1)
    (heq : deriv u2 (1 - c) / deriv u1 c = deriv u2 (1 - c') / deriv u1 c') : c = c' := by
  have key : ∀ a b : ℝ, a ∈ Set.Ioo 0 1 → b ∈ Set.Ioo 0 1 → a < b →
      deriv u2 (1 - a) / deriv u1 a < deriv u2 (1 - b) / deriv u1 b := by
    intro a b ha hb hab
    have h1 : deriv u2 (1 - a) < deriv u2 (1 - b) :=
      ls_strictAntiOn_deriv hu2 (Set.mem_Ioi.mpr (by linarith [hb.2]))
        (Set.mem_Ioi.mpr (by linarith [ha.2])) (by linarith)
    have h2 : deriv u1 b < deriv u1 a :=
      ls_strictAntiOn_deriv hu1 (Set.mem_Ioi.mpr ha.1) (Set.mem_Ioi.mpr hb.1) hab
    have pa := ls_deriv_pos hu1 ha.1
    have pb := ls_deriv_pos hu1 hb.1
    have p2 := ls_deriv_pos hu2 (show 0 < 1 - a by linarith [ha.2])
    rw [div_lt_div_iff₀ pa pb]
    nlinarith
  rcases lt_trichotomy c c' with h | h | h
  · exact absurd heq (key c c' hc hc' h).ne
  · exact h
  · exact absurd heq.symm (key c' c hc' hc h).ne

/-- LS, (8.12.3a) and (8.12.4), pp. 286–287: if `−u₂'(1 − c_s) + θ u₁'(c_s) = 0` in every state
`s`, then `u₂'(1 − c_s)/u₁'(c_s) = θ` (`= −P'(v)` by the envelope condition) and `c_s` is the same
in every state. -/
theorem eq_8_12_4 {u1 u2 : ℝ → ℝ} (hu1 : ls_Assumption u1) (hu2 : ls_Assumption u2)
    {c : S → ℝ} (hc : ∀ s, c s ∈ Set.Ioo 0 1) {θ : ℝ}
    (hfoc : ∀ s, -deriv u2 (1 - c s) + θ * deriv u1 (c s) = 0) :
    (∀ s, deriv u2 (1 - c s) / deriv u1 (c s) = θ) ∧ ∀ s s', c s = c s' := by
  have hr : ∀ s, deriv u2 (1 - c s) / deriv u1 (c s) = θ := fun s => by
    have := (ls_deriv_pos hu1 (hc s).1).ne'
    rw [div_eq_iff this]
    linarith [hfoc s]
  exact ⟨hr, fun s s' => ls_rp_ratio_injective hu1 hu2 (hc s) (hc s') (by rw [hr, hr])⟩

end LS.CompleteMarkets
