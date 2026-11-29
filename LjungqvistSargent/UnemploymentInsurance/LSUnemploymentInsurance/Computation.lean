/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSUnemploymentInsurance.Autarky
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Computational details: bounds and the one-variable Bellman equation

LS, §23.2.6, p. 995.

* The upper bound on continuation values: the worker's condition (23.2.4) reads
  `V^u ≥ V^e − [βp′(a)]⁻¹` with equality if `a > 0`; for strictly concave `p`, search effort is
  positive iff `V^u < V^e − [βp′(0)]⁻¹` (`ui_Vu_upper_bound`).
* (23.2.9): promise keeping at equality solved for consumption with an inverse `u⁻¹`
  (`eq_23_2_9`).
* (23.2.10): for `p(a) = 1 − exp(−ra)` the worker's optimal effort is unique and equals
  `max{0, log[rβ(V^e − V^u)]/r}` (`eq_23_2_10`).
* (23.2.11): promise keeping and the worker's optimal choice of effort hold iff `(c, a)` are the
  functions (23.2.9)–(23.2.10) of `(V, V^u)`, so the cost-minimisation over `(c, a, V^u)` reduces
  to a minimisation over `V^u` alone, objective by objective (`eq_23_2_11`,
  `eq_23_2_11_value`).

Not formalised: the lower bound `V_aut ≤ V^u` is presented as a natural choice of grid; the text
gives no argument for it.
-/

namespace LS.UnemploymentInsurance

/-- LS, p. 995: bounds on the continuation value. If `a ≥ 0` satisfies the worker's condition
(23.2.4) at `V^u`, then `V^u ≥ V^e − [βp′(a)]⁻¹` with equality if `a > 0`; and if `p` is
strictly concave on `[0, ∞)` with `p′ > 0` there, search effort is positive iff
`V^u < V^e − [βp′(0)]⁻¹`. -/
theorem ui_Vu_upper_bound {β Ve Vu a : ℝ} {p dp : ℝ → ℝ} (hβ : 0 < β)
    (hp : StrictConcaveOn ℝ (Set.Ici 0) p) (hdp : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt p (dp x) x)
    (hdppos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < dp x) (ha : 0 ≤ a)
    (hfoc : β * dp a * (Ve - Vu) ≤ 1 ∧ (0 < a → β * dp a * (Ve - Vu) = 1)) :
    Ve - 1 / (β * dp a) ≤ Vu ∧ (0 < a → Vu = Ve - 1 / (β * dp a)) ∧
      (0 < a ↔ Vu < Ve - 1 / (β * dp 0)) := by
  have hb : ∀ x ∈ Set.Ici (0 : ℝ), 0 < β * dp x := fun x hx => mul_pos hβ (hdppos x hx)
  have hba := hb a ha
  have h1 : Ve - 1 / (β * dp a) ≤ Vu := by
    have : Ve - Vu ≤ 1 / (β * dp a) := by
      rw [le_div_iff₀ hba]
      linarith [hfoc.1]
    linarith
  have h2 : 0 < a → Vu = Ve - 1 / (β * dp a) := by
    intro hpos
    have : Ve - Vu = 1 / (β * dp a) := by
      rw [eq_div_iff hba.ne']
      linarith [hfoc.2 hpos]
    linarith
  refine ⟨h1, h2, ⟨fun hpos => ?_, fun hlt => ?_⟩⟩
  · have hanti := hp.strictAntiOn_deriv (fun z hz => (hdp z hz).differentiableAt)
    have hlt := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ha) hpos
    rw [(hdp 0 (Set.mem_Ici.2 le_rfl)).deriv, (hdp a ha).deriv] at hlt
    have hb0 := hb 0 (Set.mem_Ici.2 le_rfl)
    have : 1 / (β * dp 0) < 1 / (β * dp a) :=
      one_div_lt_one_div_of_lt hba (mul_lt_mul_of_pos_left hlt hβ)
    rw [h2 hpos]
    linarith
  · by_contra hn
    have h0 : a = 0 := le_antisymm (not_lt.1 hn) ha
    subst h0
    linarith

/-- LS, (23.2.9), p. 995: with `u⁻¹` an inverse of the injective `u`, promise keeping (23.2.6) at
equality holds iff `c = u⁻¹(V + a − β[p(a)V^e + (1 − p(a))V^u])`. -/
theorem eq_23_2_9 {β Ve V Vu a c : ℝ} {u uinv p : ℝ → ℝ} (hinv : ∀ x, u (uinv x) = x)
    (hinj : Function.Injective u) :
    u c - a + β * (p a * Ve + (1 - p a) * Vu) = V ↔
      c = uinv (V + a - β * (p a * Ve + (1 - p a) * Vu)) := by
  constructor
  · intro h
    apply hinj
    rw [hinv]
    linarith
  · intro h
    rw [h, hinv]
    ring

/-- The effort (23.2.10) of the Hopenhayn–Nicolini hazard: `max{0, log[rβ(V^e − V^u)]/r}`. -/
noncomputable def ui_aHN (r β Ve Vu : ℝ) : ℝ := max 0 (Real.log (r * β * (Ve - Vu)) / r)

/-- LS, (23.2.10), p. 995: for `p(a) = 1 − exp(−ra)` with `r > 0`, `β > 0` and `V^u < V^e`, an
effort `a ≥ 0` is optimal for the worker iff `a = max{0, log[rβ(V^e − V^u)]/r}`; the optimal
effort is unique. -/
theorem eq_23_2_10 {r β Ve Vu u0 a : ℝ} (hr : 0 < r) (hβ : 0 < β) (hVu : Vu < Ve)
    (ha : 0 ≤ a) :
    (∀ b, 0 ≤ b → ui_searchObj u0 β Ve (ui_hnP r) Vu b ≤ ui_searchObj u0 β Ve (ui_hnP r) Vu a) ↔
      a = ui_aHN r β Ve Vu := by
  have hpc : ConcaveOn ℝ (Set.Ici 0) (ui_hnP r) :=
    ((ui_hnP_strictConcave hr).subset (Set.subset_univ _) (convex_Ici 0)).concaveOn
  rw [eq_23_2_4 hβ.le hVu.le hpc (fun b _ => ui_hnP_hasDerivAt r b) ha]
  set K := r * β * (Ve - Vu) with hK
  have hKpos : 0 < K := by
    have : 0 < Ve - Vu := by linarith
    positivity
  have hform : ∀ x, β * (r * Real.exp (-(r * x))) * (Ve - Vu) = K * Real.exp (-(r * x)) := by
    intro x
    rw [hK]
    ring
  rw [hform a]
  unfold ui_aHN
  rw [← hK]
  constructor
  · rintro ⟨hle, heq⟩
    rcases ha.lt_or_eq with hpos | hzero
    · have h1 := heq hpos
      have hra : r * a = Real.log K := by
        have : Real.exp (r * a) = K := by
          rw [Real.exp_neg] at h1
          field_simp at h1
          linarith
        rw [← this, Real.log_exp]
      have hval : Real.log K / r = a := by
        field_simp
        linarith
      rw [hval]
      exact (max_eq_right hpos.le).symm
    · subst hzero
      have hK1 : K ≤ 1 := by simpa using hle
      have : Real.log K / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hKpos.le hK1)
        hr.le
      exact (max_eq_left this).symm
  · intro h
    rcases le_or_gt (Real.log K / r) 0 with hl | hl
    · rw [max_eq_left hl] at h
      subst h
      have hK1 : K ≤ 1 := by
        have : Real.log K ≤ 0 := by
          have := mul_nonpos_of_nonpos_of_nonneg hl hr.le
          rwa [div_mul_cancel₀ _ hr.ne'] at this
        rwa [Real.log_nonpos_iff hKpos.le] at this
      refine ⟨by simpa using hK1, fun h0 => absurd h0 (lt_irrefl 0)⟩
    · rw [max_eq_right hl.le] at h
      have hexp : Real.exp (-(r * a)) = K⁻¹ := by
        rw [h, mul_div_cancel₀ _ hr.ne', Real.exp_neg, Real.exp_log hKpos]
      rw [hexp, mul_inv_cancel₀ hKpos.ne']
      exact ⟨le_rfl, fun _ => rfl⟩

/-- LS, (23.2.11), p. 995: with `p(a) = 1 − exp(−ra)`, promise keeping (23.2.6) at equality
together with the worker's optimal choice of effort (the incentive constraint (23.2.4)) holds
iff effort and consumption are given by (23.2.10) and (23.2.9). -/
theorem eq_23_2_11 {r β Ve V Vu a c : ℝ} {u uinv : ℝ → ℝ} (hr : 0 < r) (hβ : 0 < β)
    (hVu : Vu < Ve) (ha : 0 ≤ a) (hinv : ∀ x, u (uinv x) = x) (hinj : Function.Injective u) :
    (u c - a + β * (ui_hnP r a * Ve + (1 - ui_hnP r a) * Vu) = V ∧
      ∀ b, 0 ≤ b → ui_searchObj (u c) β Ve (ui_hnP r) Vu b ≤
        ui_searchObj (u c) β Ve (ui_hnP r) Vu a) ↔
      (a = ui_aHN r β Ve Vu ∧ c = uinv (V + ui_aHN r β Ve Vu -
        β * (ui_hnP r (ui_aHN r β Ve Vu) * Ve + (1 - ui_hnP r (ui_aHN r β Ve Vu)) * Vu))) := by
  rw [eq_23_2_10 hr hβ hVu ha, eq_23_2_9 hinv hinj]
  constructor
  · rintro ⟨hc, ha'⟩
    subst ha'
    exact ⟨rfl, hc⟩
  · rintro ⟨ha', hc⟩
    subst ha'
    exact ⟨hc, rfl⟩

/-- LS, (23.2.11), p. 995: on the constraint set, the objective of (23.2.5) equals the reduced
objective `u⁻¹(V + a − β[p(a)V^e + (1 − p(a))V^u]) + β[1 − p(a)]C(V^u)` with `a` from (23.2.10),
a function of `V^u` alone. -/
theorem eq_23_2_11_value {r β Ve V Vu a c : ℝ} {u uinv C : ℝ → ℝ} (hr : 0 < r) (hβ : 0 < β)
    (hVu : Vu < Ve) (ha : 0 ≤ a) (hinv : ∀ x, u (uinv x) = x) (hinj : Function.Injective u)
    (hPK : u c - a + β * (ui_hnP r a * Ve + (1 - ui_hnP r a) * Vu) = V)
    (hIC : ∀ b, 0 ≤ b → ui_searchObj (u c) β Ve (ui_hnP r) Vu b ≤
        ui_searchObj (u c) β Ve (ui_hnP r) Vu a) :
    c + β * (1 - ui_hnP r a) * C Vu =
      uinv (V + ui_aHN r β Ve Vu - β * (ui_hnP r (ui_aHN r β Ve Vu) * Ve +
        (1 - ui_hnP r (ui_aHN r β Ve Vu)) * Vu)) +
        β * (1 - ui_hnP r (ui_aHN r β Ve Vu)) * C Vu := by
  obtain ⟨h1, h2⟩ := (eq_23_2_11 hr hβ hVu ha hinv hinj).1 ⟨hPK, hIC⟩
  rw [← h2, ← h1]

end LS.UnemploymentInsurance
