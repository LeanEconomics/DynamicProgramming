/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import IncompleteMarkets.SIBounded
import IncompleteMarkets.SIPolicies

/-!
# The i.i.d. savings problem: Bellman equation, Euler inequalities, non-monotone assets

Ljungqvist and Sargent (LS), §17.2 and §17.5, pp. 760, 769–771. The model is Miao's
income-fluctuation problem `Miao.IncompleteMarkets.SIModel` (Miao, §8.3.2) in cash on hand,
with borrowing limit `b`. With `b = 0` it is exactly LS's problem: cash on hand is LS's `a_t`
(assets including current income), saving is `a_t − c_t ≥ 0`, and
`a_{t+1} = (1 + r)(a_t − c_t) + y_{t+1}` (`iid_ls_budget`). A solution `S : M.Solution`
(value function `V`, its derivative `V'`, the saving policy) is what LS assume on p. 760: `V`
solves the Bellman equation (17.2.3) and is increasing, strictly concave and differentiable,
with the Benveniste–Scheinkman condition `V'(a) = u'(c(a))`.

* `iid_ls_budget`, `eq_17_2_3`: the budget (17.2.2) and the Bellman equation (17.2.3).
* `iid_integral_finite_law`: for LS's finite income distribution `Prob(y = y_s) = Π_s`, the
  integral against the law is the sum `∑_s Π_s f(y_s)` used in the text.
* `eq_17_5_1`, `eq_17_5_2`: the Euler inequality `u'(c) ≥ β(1 + r) E V'(a')`, with equality when
  saving is positive, and its `V'` form (Benveniste–Scheinkman), derived from the Bellman
  equation by Miao (`SIModel.Solution.euler`).
* `iid_supermartingale_step`: with `β(1 + r) = 1`, `E V'(a') ≤ V'(a)`: the one-step
  supermartingale inequality for `V'(a_t)`.
* `eq_17_5_3`: **assets are not monotone**: with `β(1 + r) = 1`, non-degenerate income and a
  non-binding constraint, the lowest income realization lowers assets, `a'_1 < a`.
* `eq_17_5_4`: `u'(c) ≥ ∑_s Π_s u'(c'_s)` when `β(1 + r) = 1`.
* `iid_next_low_le`, `iid_cons_lower`, `iid_cons_tendsto`: with `β(1 + r) = 1`,
  `c(a) ≥ (1 − β) a + β a_min`, so consumption diverges whenever assets do (the step "the fact
  that assets diverge to infinity means that the individual's consumption also diverges",
  p. 770).

**Departures.** (1) Income has a general law on `[y_min, y_max]` (LS's finite distribution is
the special case `iid_integral_finite_law`). (2) Miao's model has `u` continuous at `0` with the
Inada condition `u'(0+) = ∞`, which excludes the logarithm. (3) That a solution `V` with the
stated properties exists is assumed, as in the book ("`V(a)` inherits some properties from
`u(c)`").
-/

open MeasureTheory Filter Topology

namespace LS.SelfInsurance

open Miao.IncompleteMarkets

variable {M : SIModel} (S : M.Solution)

/-- LS, (17.2.2), p. 760: with no borrowing (`b = 0`), next period's cash on hand after saving
`s = a − c` and income `y` is `(1 + r)s + y`, and the lowest cash on hand is `y_min`. -/
theorem iid_ls_budget (hb : M.b = 0) (s y : ℝ) :
    M.next s y = (1 + M.r) * s + y ∧ M.xmin = M.ymin := by
  simp only [SIModel.next, SIModel.xmin, SIModel.r, hb, mul_zero, sub_zero]
  exact ⟨by ring, trivial⟩

/-- LS, (17.2.3), p. 760: the Bellman equation: `V(a) = u(c(a)) + β E V((1 + r)(a − c(a)) + y)`
and `u(a − s) + β E V((1 + r)s + y) ≤ V(a)` for every saving `s ∈ [0, a]`. -/
theorem eq_17_2_3 {x : ℝ} (hx : M.xmin ≤ x) :
    S.V x = M.u (S.cons x) + M.β * ∫ y, S.V (M.next (S.sav x) y) ∂M.law ∧
      ∀ s ∈ Set.Icc 0 x, M.u (x - s) + M.β * ∫ y, S.V (M.next s y) ∂M.law ≤ S.V x :=
  ⟨S.bellman x hx, S.bellman_le x hx⟩

/-- LS, §17.2, p. 760: for the finite income distribution `Prob(y = y_s) = Π_s`, integrals
against the law are the sums `∑_s Π_s f(y_s)`. -/
theorem iid_integral_finite_law {n : ℕ} (prob : Fin n → ℝ) (hprob : ∀ s, 0 ≤ prob s)
    (ys : Fin n → ℝ)
    (f : ℝ → ℝ) :
    ∫ y, f y ∂(∑ s, ENNReal.ofReal (prob s) • Measure.dirac (ys s)) = ∑ s, prob s * f (ys s) := by
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hprob s), smul_eq_mul]
  · intro s _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- LS, (17.5.1), p. 769: the Euler inequality `u'(c) ≥ β(1 + r) E V'((1 + r)(a − c) + y)`,
with equality if saving `a − c` is positive. -/
theorem eq_17_5_1 {x : ℝ} (hx : M.xmin ≤ x) :
    M.β * M.R * ∫ y, S.dV (M.next (S.sav x) y) ∂M.law ≤ M.du (S.cons x) ∧
      (0 < S.sav x → M.du (S.cons x) = M.β * M.R * ∫ y, S.dV (M.next (S.sav x) y) ∂M.law) :=
  S.euler hx

/-- LS, (17.5.2), p. 769: with the Benveniste–Scheinkman formula `u'(c) = V'(a)`,
`V'(a) ≥ β(1 + r) E V'(a')`, with equality if saving is positive. -/
theorem eq_17_5_2 {x : ℝ} (hx : M.xmin ≤ x) :
    M.β * M.R * S.D (S.sav x) ≤ S.dV x ∧
      (0 < S.sav x → S.dV x = M.β * M.R * S.D (S.sav x)) := by
  rw [S.envelope x hx]
  exact S.euler hx

/-- LS, p. 769: with `β(1 + r) = 1`, `E V'(a') ≤ V'(a)`, the one-step supermartingale inequality
for marginal value along the optimal path. -/
theorem iid_supermartingale_step (hβR : M.β * M.R = 1) {x : ℝ} (hx : M.xmin ≤ x) :
    S.D (S.sav x) ≤ S.dV x := by
  have := (eq_17_5_2 S hx).1
  rwa [hβR, one_mul] at this

/-- With non-degenerate income, `E V'(Rs + y − rb) < V'(Rs + y_min − rb)`. -/
theorem iid_D_lt_low (hnd : 0 < M.law (Set.Ioi M.ymin)) {s : ℝ} (hs : 0 ≤ s) :
    S.D s < S.dV (M.next s M.ymin) := by
  set m := M.next s M.ymin
  have hmx : M.xmin ≤ m := M.next_ge hs le_rfl
  have hint := (integrable_const (S.dV m)).sub (S.integrable_dV hs)
  have hnn : 0 ≤ᵐ[M.law] fun y => S.dV m - S.dV (M.next s y) := by
    filter_upwards [M.supp] with y hy
    refine sub_nonneg.2 (S.dV_strictAnti.antitoneOn (Set.mem_Ici.2 hmx)
      (Set.mem_Ici.2 (M.next_ge hs hy.1)) ?_)
    simp only [m, SIModel.next]; linarith [hy.1]
  have hpos : 0 < ∫ y, (S.dV m - S.dV (M.next s y)) ∂M.law := by
    refine (integral_pos_iff_support_of_nonneg_ae hnn hint).2
      (hnd.trans_le (measure_mono fun y hy => ?_))
    have hlt' : m < M.next s y := by
      simp only [m, SIModel.next]; linarith [Set.mem_Ioi.1 hy]
    exact (sub_pos.2 (S.dV_strictAnti (Set.mem_Ici.2 hmx)
      (Set.mem_Ici.2 (hmx.trans hlt'.le)) hlt')).ne'
  rw [integral_sub (integrable_const _) (S.integrable_dV hs)] at hpos
  simp only [integral_const, probReal_univ, one_smul] at hpos
  change 0 < S.dV m - S.D s at hpos
  linarith

/-- LS, p. 770 (with p. 771): with `β(1 + r) = 1` and saving positive, the lowest income
realization does not raise assets: `(1 + r)(a − c) + y_1 ≤ a` (Sotomayor's bound). -/
theorem iid_next_low_le (hβR : M.β * M.R = 1) {x : ℝ} (hx : M.xmin ≤ x)
    (hpos : 0 < S.sav x) : M.next (S.sav x) M.ymin ≤ x := by
  have he := (eq_17_5_2 S hx).2 hpos
  rw [hβR, one_mul] at he
  have hm : M.xmin ≤ M.next (S.sav x) M.ymin := M.next_ge hpos.le le_rfl
  by_contra hcon
  push Not at hcon
  have h1 := S.dV_strictAnti (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hm) hcon
  have h2 := S.D_le_low hpos.le
  linarith

/-- LS, (17.5.3), p. 770: **assets do not increase monotonically**. With `β(1 + r) = 1`,
non-degenerate income (`Prob(y > y_1) > 0`) and a non-binding constraint (`a − c > 0`), the
lowest income realization strictly lowers assets: `(1 + r)(a − c) + y_1 < a`. -/
theorem eq_17_5_3 (hβR : M.β * M.R = 1) (hnd : 0 < M.law (Set.Ioi M.ymin)) {x : ℝ}
    (hx : M.xmin ≤ x) (hpos : 0 < S.sav x) : M.next (S.sav x) M.ymin < x := by
  have he := (eq_17_5_2 S hx).2 hpos
  rw [hβR, one_mul] at he
  have hm : M.xmin ≤ M.next (S.sav x) M.ymin := M.next_ge hpos.le le_rfl
  by_contra hcon
  push Not at hcon
  have h1 := S.dV_strictAnti.antitoneOn (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hm) hcon
  have h2 := iid_D_lt_low S hnd hpos.le
  linarith

/-- LS, (17.5.4), p. 770: with `β(1 + r) = 1`, `u'(c) ≥ E u'(c')`, with equality if saving is
positive (`c'` is next period's consumption). -/
theorem eq_17_5_4 (hβR : M.β * M.R = 1) {x : ℝ} (hx : M.xmin ≤ x) :
    ∫ y, M.du (S.cons (M.next (S.sav x) y)) ∂M.law ≤ M.du (S.cons x) ∧
      (0 < S.sav x → M.du (S.cons x) = ∫ y, M.du (S.cons (M.next (S.sav x) y)) ∂M.law) := by
  have h := S.eq_8_7 hx
  simp only [hβR, one_mul] at h
  exact h

/-- LS, p. 770: with `β(1 + r) = 1`, consumption is at least `(1 − β)a + βa_min` at every
`a ≥ a_min`. -/
theorem iid_cons_lower (hβR : M.β * M.R = 1) {x : ℝ} (hx : M.xmin ≤ x) :
    (1 - M.β) * x + M.β * M.xmin ≤ S.cons x := by
  have hβ := M.β_pos
  have hβ1 := M.β_lt_one
  rw [SIModel.Solution.cons_eq]
  rcases (S.sav_mem x hx).1.lt_or_eq with hpos | hz
  · have h := iid_next_low_le S hβR hx hpos
    have hR : M.R = M.β⁻¹ := eq_inv_of_mul_eq_one_right hβR
    simp only [SIModel.next, SIModel.xmin] at h ⊢
    rw [hR] at h
    have key : S.sav x ≤ M.β * (x - (M.ymin - M.r * M.b)) := by
      have := mul_le_mul_of_nonneg_left (show M.β⁻¹ * S.sav x ≤ x - (M.ymin - M.r * M.b) by
        linarith) hβ.le
      rwa [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at this
    nlinarith
  · rw [← hz, sub_zero]
    nlinarith

/-- LS, p. 770: with `β(1 + r) = 1`, `c(a) → ∞` as `a → ∞`. -/
theorem iid_cons_tendsto (hβR : M.β * M.R = 1) : Tendsto S.cons atTop atTop := by
  have hβ1 : 0 < 1 - M.β := by linarith [M.β_lt_one]
  have hlin : Tendsto (fun x => (1 - M.β) * x + M.β * M.xmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop hβ1 tendsto_id)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop M.xmin] with x hx
  exact iid_cons_lower S hβR hx

end LS.SelfInsurance
