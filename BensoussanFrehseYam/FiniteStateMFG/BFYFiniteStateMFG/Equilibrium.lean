/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYFiniteStateMFG.HJB

/-!
# Mean field game equilibrium, mean field type control, and Lasry–Lions uniqueness

Tool project beyond the text of Bensoussan, Frehse and Yam (2013), Section 2.2, pp. 8–9, and
Section 3.1, pp. 11–12, in the finite-state setting.

* **MFG equilibrium** (2.7)–(2.8) (`fsm_IsMFG`): a feedback `v̂` and a flow `m̄` such that `m̄` is
  the law of the state under `v̂` (against `m̄` itself) and `v̂` is optimal against the frozen
  flow `m̄` among all feedbacks with a law and an integrable running cost.
* **MFTC optimum** (2.9)–(2.12) (`fsm_IsMFTC`): the law moves with the feedback (the
  finite-state McKean–Vlasov equation `ṗ = p A(p, v)`), and `v̂` minimises `v ↦ J(v, p_v)`.
* The two problems differ only in the right side of the optimality inequality, as the book
  remarks after (2.12); consequently the MFTC optimal cost is at most the cost at any MFG
  equilibrium (`fsm_mftc_le_mfg`).
* **The HJB–FP system (3.11) gives an MFG equilibrium** (`eq_3_11`), with value `⟨m₀, u(0)⟩`.
* **MFG as a fixed point** of "best response composed with the law" (`fsm_isMFG_iff_mem_mfgMap`).
* **Lasry–Lions uniqueness** (proposal decision 6; not stated in the book): if the jump rates do
  not depend on `m`, the running cost is separable `f(x, m, v) = f₁(x, v) + f₀(x, m)` with `f₀`
  strictly monotone and `h` monotone, two MFG equilibria have the same flow
  (`fsm_lasryLions`). The proof compares costs: each equilibrium feedback is a feasible deviation
  against the other flow, and summing the two optimality inequalities leaves
  `∫₀ᵀ ⟨m₁ − m₂, f₀(m₁) − f₀(m₂)⟩ + ⟨m₁(T) − m₂(T), h(m₁(T)) − h(m₂(T))⟩ ≤ 0`.
  With the flows equal, the HJB solutions coincide too (`fsm_lasryLions_value`).
-/

namespace BFY.FiniteStateMFG

open Set Filter Topology Metric Matrix MeasureTheory
open scoped NNReal

open SargentStachurski.ContinuousTime

variable {X V : Type*} [Fintype X]

/-- BFY, (2.7)–(2.8), p. 8 [level (a)]: finite-state form: `(v̂, m̄)` is a mean field game
equilibrium: `m̄` is the law of the state under `v̂` against `m̄`, and `v̂` is optimal against
the frozen flow `m̄` among feedbacks with a law and an integrable running cost. -/
def fsm_IsMFG (M : fsm_Model X V) (T : ℝ) (m₀ : X → ℝ) (vhat : ℝ → X → V)
    (mbar : ℝ → X → ℝ) : Prop :=
  fsm_IsLaw M T m₀ mbar vhat mbar ∧ IntervalIntegrable (fsm_runCost M mbar vhat mbar) volume 0 T ∧
    ∀ v p, fsm_IsLaw M T m₀ mbar v p → IntervalIntegrable (fsm_runCost M mbar v p) volume 0 T →
      fsm_cost M T mbar vhat mbar ≤ fsm_cost M T mbar v p

/-- BFY, (2.9)–(2.12), pp. 8–9 [level (a)]: finite-state form: `v̂` with McKean–Vlasov law
`m̂` (the law of `v̂` against itself) is an optimal mean field type control. -/
def fsm_IsMFTC (M : fsm_Model X V) (T : ℝ) (m₀ : X → ℝ) (vhat : ℝ → X → V)
    (mhat : ℝ → X → ℝ) : Prop :=
  fsm_IsLaw M T m₀ mhat vhat mhat ∧ IntervalIntegrable (fsm_runCost M mhat vhat mhat) volume 0 T ∧
    ∀ v p, fsm_IsLaw M T m₀ p v p → IntervalIntegrable (fsm_runCost M p v p) volume 0 T →
      fsm_cost M T mhat vhat mhat ≤ fsm_cost M T p v p

/-- BFY, (2.8) vs (2.12), p. 9 [level (a)]: MFTC cost ≤ MFG cost. The cost
of an optimal mean field type control is at most the cost at any mean field game
equilibrium, because an MFG equilibrium flow is the McKean–Vlasov law of its feedback. -/
theorem fsm_mftc_le_mfg (M : fsm_Model X V) {T : ℝ} {m₀ : X → ℝ} {w vhat : ℝ → X → V}
    {mw mbar : ℝ → X → ℝ} (hw : fsm_IsMFTC M T m₀ w mw) (hv : fsm_IsMFG M T m₀ vhat mbar) :
    fsm_cost M T mw w mw ≤ fsm_cost M T mbar vhat mbar :=
  hw.2.2 vhat mbar hv.1 hv.2.1

/-- BFY, (3.11), p. 12 [level (a)]: finite-state form: a solution of the HJB–FP system — `u`
solves the HJB equation against `m̄` with minimising feedback `v̂`, and `m̄` is the law of the
state under `v̂` against `m̄` — is a mean field game equilibrium, with cost `⟨m₀, u(0)⟩`. -/
theorem eq_3_11 (M : fsm_Model X V) {T : ℝ} (hT : 0 ≤ T) {m₀ : X → ℝ} {mbar u : ℝ → X → ℝ}
    {vhat : ℝ → X → V}
    (hu : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt u (fun x => -fsm_lag M x (mbar t) (vhat t x) (u t)) (Icc 0 T) t)
    (hmin : ∀ t ∈ Icc 0 T, ∀ x v,
      fsm_lag M x (mbar t) (vhat t x) (u t) ≤ fsm_lag M x (mbar t) v (u t))
    (huT : ∀ x, u T x = M.h x (mbar T)) (hm : fsm_IsLaw M T m₀ mbar vhat mbar)
    (hint : IntervalIntegrable (fsm_runCost M mbar vhat mbar) volume 0 T) :
    fsm_IsMFG M T m₀ vhat mbar ∧ fsm_cost M T mbar vhat mbar = m₀ ⬝ᵥ u 0 := by
  obtain ⟨heq, hle⟩ := eq_3_10 M hT hu hmin huT hm hint
  exact ⟨⟨hm, hint, hle⟩, heq⟩

/-- The best-response-and-law correspondence: the laws, against the flow `m̄`, of the feedbacks
that are optimal against `m̄`. -/
def fsm_mfgMap (M : fsm_Model X V) (T : ℝ) (m₀ : X → ℝ) (mbar : ℝ → X → ℝ) :
    Set (ℝ → X → ℝ) :=
  {p | ∃ v, fsm_IsLaw M T m₀ mbar v p ∧ IntervalIntegrable (fsm_runCost M mbar v p) volume 0 T ∧
    ∀ v' p', fsm_IsLaw M T m₀ mbar v' p' →
      IntervalIntegrable (fsm_runCost M mbar v' p') volume 0 T →
        fsm_cost M T mbar v p ≤ fsm_cost M T mbar v' p'}

/-- BFY, Section 2.2, p. 8 [level (a)]: MFG as a fixed point. `m̄` is an MFG equilibrium flow
iff it is a fixed point of best response composed with the law, `m̄ ∈ Φ(m̄)`. -/
theorem fsm_isMFG_iff_mem_mfgMap (M : fsm_Model X V) (T : ℝ) (m₀ : X → ℝ)
    (mbar : ℝ → X → ℝ) : (∃ vhat, fsm_IsMFG M T m₀ vhat mbar) ↔ mbar ∈ fsm_mfgMap M T m₀ mbar :=
  ⟨fun ⟨vhat, h⟩ => ⟨vhat, h⟩, fun ⟨vhat, h⟩ => ⟨vhat, h⟩⟩

/-- A law of a feedback is a flow of probability vectors when `m₀` is one. -/
theorem fsm_IsLaw.isDistribution (M : fsm_Model X V) {T : ℝ} {m₀ : X → ℝ}
    (hm₀ : IsDistribution m₀) {mbar p : ℝ → X → ℝ} {v : ℝ → X → V}
    (hp : fsm_IsLaw M T m₀ mbar v p) : ∀ t ∈ Icc 0 T, p t ∈ fsm_simplex := fun t ht =>
  ⟨hp.2.2 t ht, by
    rw [fsm_fp_sum (fun s _ => fsm_gen_isIntensity M _ _) hp.2.1 t ht, hp.1, hm₀.sum_eq_one]⟩

/-- When the jump rates do not depend on `m`, the law of a feedback does not depend on the
flow it faces. -/
theorem fsm_IsLaw.of_rates_indep (M : fsm_Model X V)
    (hQ : ∀ x m m' v y, M.Q x m v y = M.Q x m' v y) {T : ℝ} {m₀ : X → ℝ}
    {mbar mbar' p : ℝ → X → ℝ} {v : ℝ → X → V} (hp : fsm_IsLaw M T m₀ mbar v p) :
    fsm_IsLaw M T m₀ mbar' v p := by
  have hgen : fsm_genPath M mbar' v = fsm_genPath M mbar v := by
    funext t
    ext x y
    simp only [fsm_genPath, fsm_gen, Matrix.of_apply, hQ x (mbar' t) (mbar t)]
  exact ⟨hp.1, by rw [hgen]; exact hp.2.1, hp.2.2⟩

/-- Under a separable running cost, the running cost against another flow differs by the
coupling term. -/
theorem fsm_runCost_sep (M : fsm_Model X V) {f₁ : X → V → ℝ} {f₀ : X → (X → ℝ) → ℝ}
    (hf : ∀ x m v, M.f x m v = f₁ x v + f₀ x m) (mbar mbar' : ℝ → X → ℝ) (v : ℝ → X → V)
    (p : ℝ → X → ℝ) (t : ℝ) :
    fsm_runCost M mbar' v p t =
      fsm_runCost M mbar v p t + ∑ x, p t x * (f₀ x (mbar' t) - f₀ x (mbar t)) := by
  simp only [fsm_runCost, hf, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- **Lasry–Lions uniqueness** (finite-state, finite horizon; proposal decision 6) [level (a)].
If the jump rates do not depend on `m`, `f(x, m, v) = f₁(x, v) + f₀(x, m)` with `f₀(x, ·)`
continuous on the simplex and strictly monotone, `⟨m − m', f₀(m) − f₀(m')⟩ > 0` for distinct
probability vectors, and `h` monotone, `⟨m − m', h(m) − h(m')⟩ ≥ 0`, then two mean field game
equilibria from the same initial law have the same flow on `[0, T]`. -/
theorem fsm_lasryLions (M : fsm_Model X V) (hQ : ∀ x m m' v y, M.Q x m v y = M.Q x m' v y)
    {f₁ : X → V → ℝ} {f₀ : X → (X → ℝ) → ℝ} (hf : ∀ x m v, M.f x m v = f₁ x v + f₀ x m)
    (hf₀c : ∀ x, ContinuousOn (f₀ x) fsm_simplex)
    (hf₀ : ∀ m ∈ fsm_simplex, ∀ m' ∈ fsm_simplex, m ≠ m' →
      0 < ∑ x, (m x - m' x) * (f₀ x m - f₀ x m'))
    (hh : ∀ m ∈ fsm_simplex, ∀ m' ∈ fsm_simplex, 0 ≤ ∑ x, (m x - m' x) * (M.h x m - M.h x m'))
    {T : ℝ} {m₀ : X → ℝ} (hm₀ : IsDistribution m₀) {v₁ v₂ : ℝ → X → V} {m₁ m₂ : ℝ → X → ℝ}
    (h₁ : fsm_IsMFG M T m₀ v₁ m₁) (h₂ : fsm_IsMFG M T m₀ v₂ m₂) : EqOn m₁ m₂ (Icc 0 T) := by
  have hs₁ := fsm_IsLaw.isDistribution M hm₀ h₁.1
  have hs₂ := fsm_IsLaw.isDistribution M hm₀ h₂.1
  have hc₁ : ContinuousOn m₁ (Icc 0 T) := h₁.1.2.1.continuousOn
  have hc₂ : ContinuousOn m₂ (Icc 0 T) := h₂.1.2.1.continuousOn
  -- the coupling terms are continuous on `[0, T]`
  have hcoup : ∀ (p q r : ℝ → X → ℝ), ContinuousOn p (Icc 0 T) → ContinuousOn q (Icc 0 T) →
      ContinuousOn r (Icc 0 T) → (∀ t ∈ Icc 0 T, q t ∈ fsm_simplex) →
      (∀ t ∈ Icc 0 T, r t ∈ fsm_simplex) →
      ContinuousOn (fun t => ∑ x, p t x * (f₀ x (q t) - f₀ x (r t))) (Icc 0 T) :=
    fun p q r hp hq hr hqs hrs => continuousOn_finsetSum _ fun x _ =>
      ((continuous_apply x).comp_continuousOn hp).mul
        (((hf₀c x).comp hq hqs).sub ((hf₀c x).comp hr hrs))
  set g₁ : ℝ → ℝ := fun t => ∑ x, m₂ t x * (f₀ x (m₁ t) - f₀ x (m₂ t)) with hg₁
  set g₂ : ℝ → ℝ := fun t => ∑ x, m₁ t x * (f₀ x (m₂ t) - f₀ x (m₁ t)) with hg₂
  have hg₁c : ContinuousOn g₁ (Icc 0 T) := hcoup m₂ m₁ m₂ hc₂ hc₁ hc₂ hs₁ hs₂
  have hg₂c : ContinuousOn g₂ (Icc 0 T) := hcoup m₁ m₂ m₁ hc₁ hc₂ hc₁ hs₂ hs₁
  rcases le_or_gt T 0 with hT0 | hT0
  · -- degenerate horizon: `Icc 0 T ⊆ {0}`
    intro t ht
    have : t = 0 := le_antisymm (ht.2.trans hT0) ht.1
    rw [this, h₁.1.1, h₂.1.1]
  have hg₁i : IntervalIntegrable g₁ volume 0 T :=
    (hg₁c.intervalIntegrable_of_Icc hT0.le)
  have hg₂i : IntervalIntegrable g₂ volume 0 T :=
    (hg₂c.intervalIntegrable_of_Icc hT0.le)
  -- each equilibrium feedback is a feasible deviation against the other flow
  have hL₂ : fsm_IsLaw M T m₀ m₁ v₂ m₂ := fsm_IsLaw.of_rates_indep M hQ h₂.1
  have hL₁ : fsm_IsLaw M T m₀ m₂ v₁ m₁ := fsm_IsLaw.of_rates_indep M hQ h₁.1
  have hr₂ : fsm_runCost M m₁ v₂ m₂ = fun t => fsm_runCost M m₂ v₂ m₂ t + g₁ t :=
    funext fun t => fsm_runCost_sep M hf m₂ m₁ v₂ m₂ t
  have hr₁ : fsm_runCost M m₂ v₁ m₁ = fun t => fsm_runCost M m₁ v₁ m₁ t + g₂ t :=
    funext fun t => fsm_runCost_sep M hf m₁ m₂ v₁ m₁ t
  have hi₂ : IntervalIntegrable (fsm_runCost M m₁ v₂ m₂) volume 0 T := by
    rw [hr₂]; exact h₂.2.1.add hg₁i
  have hi₁ : IntervalIntegrable (fsm_runCost M m₂ v₁ m₁) volume 0 T := by
    rw [hr₁]; exact h₁.2.1.add hg₂i
  have hle₁ := h₁.2.2 v₂ m₂ hL₂ hi₂
  have hle₂ := h₂.2.2 v₁ m₁ hL₁ hi₁
  simp only [fsm_cost] at hle₁ hle₂
  rw [hr₂, intervalIntegral.integral_add h₂.2.1 hg₁i] at hle₁
  rw [hr₁, intervalIntegral.integral_add h₁.2.1 hg₂i] at hle₂
  -- the terminal pairing
  have hT : 0 ≤ ∑ x, (m₁ T x - m₂ T x) * (M.h x (m₁ T) - M.h x (m₂ T)) :=
    hh _ (hs₁ T ⟨hT0.le, le_rfl⟩) _ (hs₂ T ⟨hT0.le, le_rfl⟩)
  have hTsplit : ∑ x, (m₁ T x - m₂ T x) * (M.h x (m₁ T) - M.h x (m₂ T)) =
      (∑ x, m₁ T x * M.h x (m₁ T) - ∑ x, m₁ T x * M.h x (m₂ T)) +
      (∑ x, m₂ T x * M.h x (m₂ T) - ∑ x, m₂ T x * M.h x (m₁ T)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  -- the running pairing `g = -(g₁ + g₂) ≥ 0` has nonpositive integral
  have hint_le : (∫ t in (0)..T, g₁ t) + ∫ t in (0)..T, g₂ t ≥ 0 := by linarith
  have hsum : ∀ t, g₁ t + g₂ t = -∑ x, (m₁ t x - m₂ t x) * (f₀ x (m₁ t) - f₀ x (m₂ t)) := by
    intro t
    simp only [hg₁, hg₂, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  intro t ht
  by_contra hne
  have hpos : 0 < ∫ s in (0)..T, -(g₁ s + g₂ s) := by
    refine intervalIntegral.integral_pos hT0 (hg₁c.add hg₂c).neg (fun s hs => ?_) ⟨t, ht, ?_⟩
    · have hsI : s ∈ Icc 0 T := Ioc_subset_Icc_self hs
      rw [hsum, neg_neg]
      by_cases hms : m₁ s = m₂ s
      · simp [hms]
      · exact (hf₀ _ (hs₁ s hsI) _ (hs₂ s hsI) hms).le
    · rw [hsum, neg_neg]
      exact hf₀ _ (hs₁ t ht) _ (hs₂ t ht) hne
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add hg₁i hg₂i] at hpos
  linarith

/-- **Lasry–Lions uniqueness, values** (finite action set): under the hypotheses of
`fsm_lasryLions`, two solutions of the HJB–FP system (3.11) have the same flow and the same
value function on `[0, T]`. -/
theorem fsm_lasryLions_value [Finite V] [Nonempty V] (M : fsm_Model X V)
    (hQ : ∀ x m m' v y, M.Q x m v y = M.Q x m' v y)
    {f₁ : X → V → ℝ} {f₀ : X → (X → ℝ) → ℝ} (hf : ∀ x m v, M.f x m v = f₁ x v + f₀ x m)
    (hf₀c : ∀ x, ContinuousOn (f₀ x) fsm_simplex)
    (hf₀ : ∀ m ∈ fsm_simplex, ∀ m' ∈ fsm_simplex, m ≠ m' →
      0 < ∑ x, (m x - m' x) * (f₀ x m - f₀ x m'))
    (hh : ∀ m ∈ fsm_simplex, ∀ m' ∈ fsm_simplex, 0 ≤ ∑ x, (m x - m' x) * (M.h x m - M.h x m'))
    {T : ℝ} (hT : 0 ≤ T) {m₀ : X → ℝ} (hm₀ : IsDistribution m₀) {v₁ v₂ : ℝ → X → V}
    {m₁ m₂ u₁ u₂ : ℝ → X → ℝ}
    (hQc : ∀ x v y, ContinuousOn (fun t => M.Q x (m₁ t) v y) (Icc 0 T))
    (hu₁ : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt u₁ (fun x => -fsm_lag M x (m₁ t) (v₁ t x) (u₁ t)) (Icc 0 T) t)
    (hmin₁ : ∀ t ∈ Icc 0 T, ∀ x v,
      fsm_lag M x (m₁ t) (v₁ t x) (u₁ t) ≤ fsm_lag M x (m₁ t) v (u₁ t))
    (huT₁ : ∀ x, u₁ T x = M.h x (m₁ T)) (hm₁ : fsm_IsLaw M T m₀ m₁ v₁ m₁)
    (hint₁ : IntervalIntegrable (fsm_runCost M m₁ v₁ m₁) volume 0 T)
    (hu₂ : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt u₂ (fun x => -fsm_lag M x (m₂ t) (v₂ t x) (u₂ t)) (Icc 0 T) t)
    (hmin₂ : ∀ t ∈ Icc 0 T, ∀ x v,
      fsm_lag M x (m₂ t) (v₂ t x) (u₂ t) ≤ fsm_lag M x (m₂ t) v (u₂ t))
    (huT₂ : ∀ x, u₂ T x = M.h x (m₂ T)) (hm₂ : fsm_IsLaw M T m₀ m₂ v₂ m₂)
    (hint₂ : IntervalIntegrable (fsm_runCost M m₂ v₂ m₂) volume 0 T) :
    EqOn m₁ m₂ (Icc 0 T) ∧ EqOn u₁ u₂ (Icc 0 T) := by
  have hE₁ := (eq_3_11 M hT hu₁ hmin₁ huT₁ hm₁ hint₁).1
  have hE₂ := (eq_3_11 M hT hu₂ hmin₂ huT₂ hm₂ hint₂).1
  have hm := fsm_lasryLions M hQ hf hf₀c hf₀ hh hm₀ hE₁ hE₂
  refine ⟨hm, ?_⟩
  -- both value functions solve the HJB equation against the same flow `m₁`
  have hsol : ∀ (u : ℝ → X → ℝ) (v : ℝ → X → V) (mb : ℝ → X → ℝ), EqOn mb m₁ (Icc 0 T) →
      (∀ t ∈ Icc 0 T,
        HasDerivWithinAt u (fun x => -fsm_lag M x (mb t) (v t x) (u t)) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, ∀ x w, fsm_lag M x (mb t) (v t x) (u t) ≤ fsm_lag M x (mb t) w (u t)) →
      fsm_IsSol (fsm_hjbField M m₁) T u := fun u v mb hmb hu hmin t ht => by
    have heq : fsm_hjbField M m₁ t (u t) = fun x => -fsm_lag M x (mb t) (v t x) (u t) := by
      funext x
      rw [fsm_hjbField, ← hmb ht, fsm_ham_eq_lag M (hmin t ht x)]
    rw [heq]
    exact hu t ht
  have hs₁ := hsol u₁ v₁ m₁ (fun _ _ => rfl) hu₁ hmin₁
  have hs₂ := hsol u₂ v₂ m₂ (fun t ht => (hm ht).symm) hu₂ hmin₂
  refine fsm_hjb_unique M hQc hs₁ hs₂ ?_
  funext x
  rw [huT₁, huT₂, hm ⟨hT, le_rfl⟩]

end BFY.FiniteStateMFG
