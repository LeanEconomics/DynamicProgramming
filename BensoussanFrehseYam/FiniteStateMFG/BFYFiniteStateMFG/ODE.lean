/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Ordinary differential equations on `ℝ^X` over a finite horizon

Tool project beyond the text of Bensoussan, Frehse and Yam, *Mean Field Games and Mean Field
Type Control Theory* (2013). In the finite-state setting of the tool project the Fokker–Planck
equation (3.4) becomes a forward ODE and the HJB equation (3.9) a backward ODE on `ℝ^X`
(`X` finite, with the sup norm). This module provides the ODE facts both need.

* Global existence on `[0, T]` for a vector field `F t w` that is continuous in `t` and
  globally `K`-Lipschitz in `w` (`fsm_ode_exists`). Mathlib's Picard–Lindelöf theorem is local;
  we apply it to the field composed with the componentwise clamp to `[-R, R]`, which is bounded,
  and Grönwall's inequality shows that for `R` large the solution never feels the clamp.
* Uniqueness (`fsm_ode_unique`), the backward (terminal value) versions by time reversal
  (`fsm_ode_exists_backward`, `fsm_ode_unique_backward`).
* A sign lemma: a function that starts nonnegative and does not decrease while negative stays
  nonnegative (`fsm_nonneg_of_deriv`), used for positivity of the Fokker–Planck flow.

Solutions are written with derivatives within `Icc 0 T` at every point of `Icc 0 T`, so forward
and backward problems share one notion of solution and differ only in where the data sit.
-/

namespace BFY.FiniteStateMFG

open Set Filter Topology Metric
open scoped NNReal

variable {X : Type*} [Fintype X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `α` solves `α̇ = F(t, α)` on `[0, T]` (derivatives within `[0, T]`). -/
def fsm_IsSol (F : ℝ → E → E) (T : ℝ) (α : ℝ → E) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt α (F t (α t)) (Icc 0 T) t

/-- The componentwise clamp of `w` to `[-R, R]`. -/
def fsm_clamp (R : ℝ) (w : X → ℝ) : X → ℝ := fun x => max (-R) (min R (w x))

/-- The clamp is `1`-Lipschitz in the sup norm. -/
theorem fsm_clamp_lipschitz (R : ℝ) : LipschitzWith 1 (fsm_clamp (X := X) R) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun x => ?_
  rw [Real.dist_eq, fsm_clamp, fsm_clamp, max_comm, max_comm (-R)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  exact max_le (dist_nonneg) (by rw [← Real.dist_eq]; exact dist_le_pi_dist v w x)

/-- The clamp is bounded by `R`. -/
theorem fsm_norm_clamp_le {R : ℝ} (hR : 0 ≤ R) (w : X → ℝ) : ‖fsm_clamp R w‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg hR).2 fun x => ?_
  rw [Real.norm_eq_abs, abs_le, fsm_clamp]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- The clamp does not increase the sup norm. -/
theorem fsm_norm_clamp_le_norm {R : ℝ} (hR : 0 ≤ R) (w : X → ℝ) : ‖fsm_clamp R w‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun x => ?_
  have hx : |w x| ≤ ‖w‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w x
  rw [Real.norm_eq_abs, abs_le, fsm_clamp]
  rw [abs_le] at hx
  constructor
  · exact le_max_of_le_right (le_min (by linarith) hx.1)
  · exact max_le (by linarith) ((min_le_right _ _).trans hx.2)

/-- The clamp is the identity on the ball of radius `R`. -/
theorem fsm_clamp_eq {R : ℝ} {w : X → ℝ} (hw : ‖w‖ ≤ R) : fsm_clamp R w = w := by
  funext x
  have hx : |w x| ≤ R := by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm w x).trans hw
  rw [abs_le] at hx
  rw [fsm_clamp, min_eq_right hx.2, max_eq_right hx.1]

/-- A derivative within `[0, T]` at `t < T` is a right derivative. -/
theorem fsm_hasDerivWithinAt_Ici {α : ℝ → E} {α' : E} {T t : ℝ} (ht : t ∈ Ico 0 T)
    (h : HasDerivWithinAt α α' (Icc 0 T) t) : HasDerivWithinAt α α' (Ici t) t :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩)

/-- A derivative within `[0, T]` at `t > 0` is a left derivative. -/
theorem fsm_hasDerivWithinAt_Iic {α : ℝ → E} {α' : E} {T t : ℝ} (ht : t ∈ Ioc 0 T)
    (h : HasDerivWithinAt α α' (Icc 0 T) t) : HasDerivWithinAt α α' (Iic t) t :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2⟩)

/-- A solution is continuous on `[0, T]`. -/
theorem fsm_IsSol.continuousOn {F : ℝ → E → E} {T : ℝ} {α : ℝ → E}
    (h : fsm_IsSol F T α) : ContinuousOn α (Icc 0 T) :=
  fun t ht => (h t ht).continuousWithinAt

/-- **Global existence on `[0, T]`.** If `F` is continuous in `t` and `K`-Lipschitz in `w`
for `t ∈ [0, T]`, the forward problem `α̇ = F(t, α)`, `α(0) = w₀` has a solution on `[0, T]`. -/
theorem fsm_ode_exists {F : ℝ → (X → ℝ) → (X → ℝ)} {T : ℝ} (hT : 0 ≤ T) {K : ℝ≥0}
    (hcont : ∀ w, ContinuousOn (F · w) (Icc 0 T)) (hlip : ∀ t ∈ Icc 0 T, LipschitzWith K (F t))
    (w₀ : X → ℝ) : ∃ α : ℝ → X → ℝ, α 0 = w₀ ∧ fsm_IsSol F T α := by
  -- a bound on `‖F t 0‖`
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hT⟩)
  have hgrow : ∀ t ∈ Icc 0 T, ∀ w, ‖F t w‖ ≤ K * ‖w‖ + B := fun t ht w => by
    have h1 := (hlip t ht).dist_le_mul w 0
    rw [dist_eq_norm, dist_zero_right] at h1
    have h2 := norm_le_norm_sub_add (F t w) (F t 0)
    linarith [hB t ht]
  set R : ℝ := gronwallBound ‖w₀‖ K B T with hRdef
  have hR0 : ‖w₀‖ ≤ R := by
    have h := gronwallBound_mono (norm_nonneg w₀) hB0 K.2 hT
    rwa [gronwallBound_x0] at h
  have hR : 0 ≤ R := (norm_nonneg _).trans hR0
  set G : ℝ → (X → ℝ) → (X → ℝ) := fun t w => F t (fsm_clamp R w) with hG
  set L : ℝ := K * R + B with hL
  have hL0 : 0 ≤ L := by positivity
  have hGb : ∀ t ∈ Icc 0 T, ∀ w, ‖G t w‖ ≤ L := fun t ht w =>
    (hgrow t ht _).trans (by
      change (K : ℝ) * ‖fsm_clamp R w‖ + B ≤ K * R + B
      gcongr; exact fsm_norm_clamp_le hR w)
  have hPL : IsPicardLindelof G (tmin := 0) (tmax := T) ⟨0, le_rfl, hT⟩ w₀
      ⟨L * T, mul_nonneg hL0 hT⟩ 0 ⟨L, hL0⟩ K := by
    refine ⟨fun t ht => ?_, fun w _ => ?_, fun t ht w _ => hGb t ht w, ?_⟩
    · have h := (hlip t ht).comp (fsm_clamp_lipschitz R)
      rw [mul_one] at h
      exact h.lipschitzOnWith
    · exact hcont _
    · change L * max (T - 0) (0 - 0) ≤ L * T - 0
      rw [sub_zero, sub_self, sub_zero, max_eq_left hT]
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hbound : ∀ t ∈ Icc 0 T, ‖α t‖ ≤ R := by
    have hc : ContinuousOn α (Icc 0 T) := fun t ht => (hα t ht).continuousWithinAt
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le (δ := ‖w₀‖) (K := K) (ε := B) hc
      (fun t ht => fsm_hasDerivWithinAt_Ici ht (hα t (Ico_subset_Icc_self ht)))
      (by rw [hα0]) (fun t ht => (hgrow t (Ico_subset_Icc_self ht) _).trans (by
        gcongr; exact fsm_norm_clamp_le_norm hR _))
    intro t ht
    refine (hg t ht).trans ?_
    rw [sub_zero]
    exact gronwallBound_mono (norm_nonneg _) hB0 K.2 ht.2
  refine ⟨α, hα0, fun t ht => ?_⟩
  have h := hα t ht
  simp only [hG, fsm_clamp_eq (hbound t ht)] at h
  exact h

/-- **Uniqueness on `[0, T]`.** Two solutions of a forward problem with a `K`-Lipschitz field
that agree at `0` agree on `[0, T]`. -/
theorem fsm_ode_unique {F : ℝ → (X → ℝ) → (X → ℝ)} {T : ℝ} {K : ℝ≥0}
    (hlip : ∀ t ∈ Icc 0 T, LipschitzWith K (F t)) {α β : ℝ → X → ℝ} (hα : fsm_IsSol F T α)
    (hβ : fsm_IsSol F T β) (h0 : α 0 = β 0) : EqOn α β (Icc 0 T) :=
  ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
    (fun t ht => (hlip t (Ico_subset_Icc_self ht)).lipschitzOnWith) hα.continuousOn
    (fun t ht => fsm_hasDerivWithinAt_Ici ht (hα t (Ico_subset_Icc_self ht)))
    (fun _ _ => trivial) hβ.continuousOn
    (fun t ht => fsm_hasDerivWithinAt_Ici ht (hβ t (Ico_subset_Icc_self ht)))
    (fun _ _ => trivial) h0

/-- **Uniqueness, backward.** Two solutions with a `K`-Lipschitz field that agree at `T` agree
on `[0, T]`. -/
theorem fsm_ode_unique_backward {F : ℝ → (X → ℝ) → (X → ℝ)} {T : ℝ} {K : ℝ≥0}
    (hlip : ∀ t ∈ Icc 0 T, LipschitzWith K (F t)) {α β : ℝ → X → ℝ} (hα : fsm_IsSol F T α)
    (hβ : fsm_IsSol F T β) (hT : α T = β T) : EqOn α β (Icc 0 T) :=
  ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ)
    (fun t ht => (hlip t (Ioc_subset_Icc_self ht)).lipschitzOnWith) hα.continuousOn
    (fun t ht => fsm_hasDerivWithinAt_Iic ht (hα t (Ioc_subset_Icc_self ht)))
    (fun _ _ => trivial) hβ.continuousOn
    (fun t ht => fsm_hasDerivWithinAt_Iic ht (hβ t (Ioc_subset_Icc_self ht)))
    (fun _ _ => trivial) hT

/-- Time reversal `s ↦ T - s` maps `[0, T]` onto itself and turns a derivative `α'` within
`[0, T]` into `-α'`. -/
theorem fsm_hasDerivWithinAt_reverse {α : ℝ → E} {α' : ℝ → E} {T : ℝ}
    (h : ∀ t ∈ Icc 0 T, HasDerivWithinAt α (α' t) (Icc 0 T) t) :
    ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => α (T - s)) (-α' (T - s)) (Icc 0 T) s := by
  intro s hs
  have hmem : T - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hmaps : MapsTo (fun s : ℝ => T - s) (Icc 0 T) (Icc 0 T) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hlin : HasDerivWithinAt (fun s : ℝ => T - s) (-1) (Icc 0 T) s := by
    simpa using (hasDerivWithinAt_id s (Icc 0 T)).const_sub T
  have := (h (T - s) hmem).scomp s hlin hmaps
  simpa [Function.comp_def] using this

/-- **Global existence, backward.** Under the hypotheses of `fsm_ode_exists`, the terminal
value problem `α̇ = F(t, α)`, `α(T) = w_T` has a solution on `[0, T]`. -/
theorem fsm_ode_exists_backward {F : ℝ → (X → ℝ) → (X → ℝ)} {T : ℝ} (hT : 0 ≤ T) {K : ℝ≥0}
    (hcont : ∀ w, ContinuousOn (F · w) (Icc 0 T)) (hlip : ∀ t ∈ Icc 0 T, LipschitzWith K (F t))
    (wT : X → ℝ) : ∃ α : ℝ → X → ℝ, α T = wT ∧ fsm_IsSol F T α := by
  set G : ℝ → (X → ℝ) → (X → ℝ) := fun s w => -F (T - s) w with hG
  have hmaps : ∀ s ∈ Icc (0 : ℝ) T, T - s ∈ Icc 0 T := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hGc : ∀ w, ContinuousOn (G · w) (Icc 0 T) := fun w =>
    ((hcont w).comp (continuousOn_const.sub continuousOn_id) hmaps).neg
  have hGl : ∀ s ∈ Icc 0 T, LipschitzWith K (G s) := fun s hs => by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    rw [hG, dist_neg_neg]
    exact (hlip (T - s) (hmaps s hs)).dist_le_mul v w
  obtain ⟨β, hβ0, hβ⟩ := fsm_ode_exists hT hGc hGl wT
  refine ⟨fun t => β (T - t), by simpa using hβ0, fun t ht => ?_⟩
  have := fsm_hasDerivWithinAt_reverse hβ t ht
  simpa [hG] using this

/-- **Sign lemma.** If `g` is differentiable within `[0, T]`, `g 0 ≥ 0` and `g' ≥ 0` wherever
`g < 0`, then `g ≥ 0` on `[0, T]`. -/
theorem fsm_nonneg_of_deriv {g g' : ℝ → ℝ} {T : ℝ}
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (g' t) (Icc 0 T) t) (h0 : 0 ≤ g 0)
    (hneg : ∀ t ∈ Icc 0 T, g t < 0 → 0 ≤ g' t) : ∀ t ∈ Icc 0 T, 0 ≤ g t := by
  intro t1 ht1
  by_contra hcon
  rw [not_le] at hcon
  have hc : ContinuousOn g (Icc 0 T) := fun t ht => (hg t ht).continuousWithinAt
  set S : Set ℝ := Icc 0 t1 ∩ {s | 0 ≤ g s} with hS
  have hsub : Icc 0 t1 ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht1.2
  have hSc : IsClosed S := by
    have := (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := 0))
    simpa [hS, Set.preimage, Set.inter_comm] using this
  have hSne : S.Nonempty := ⟨0, ⟨le_rfl, ht1.1⟩, h0⟩
  have hSbdd : BddAbove S := ⟨t1, fun s hs => hs.1.2⟩
  set s₀ := sSup S with hs₀
  have hs₀S : s₀ ∈ S := hSc.csSup_mem hSne hSbdd
  have hs₀t1 : s₀ < t1 := lt_of_le_of_ne hs₀S.1.2 (fun h => by
    have := hs₀S.2
    rw [h] at this
    exact absurd this (not_le.2 hcon))
  -- on `(s₀, t1]` the function is negative
  have hnegOn : ∀ s ∈ Ioc s₀ t1, g s < 0 := fun s hs => by
    by_contra hns
    rw [not_lt] at hns
    have : s ≤ s₀ := le_csSup hSbdd ⟨⟨hs₀S.1.1.trans hs.1.le, hs.2⟩, hns⟩
    linarith [hs.1]
  have hmono : MonotoneOn g (Icc s₀ t1) := by
    have hsub' : Icc s₀ t1 ⊆ Icc 0 T := Icc_subset_Icc hs₀S.1.1 ht1.2
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc s₀ t1)
      (hc.mono hsub') (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs
      have hsT : s ∈ Icc 0 T := hsub' (Ioo_subset_Icc_self hs)
      exact ((hg s hsT).hasDerivAt (Icc_mem_nhds (by linarith [hs.1, hs₀S.1.1])
        (by linarith [hs.2, ht1.2]))).hasDerivWithinAt
    · rw [interior_Icc] at hs
      exact hneg s (hsub' (Ioo_subset_Icc_self hs)) (hnegOn s ⟨hs.1, hs.2.le⟩)
  have := hmono ⟨le_rfl, hs₀t1.le⟩ ⟨hs₀t1.le, le_rfl⟩ hs₀t1.le
  linarith [show 0 ≤ g s₀ from hs₀S.2]

end BFY.FiniteStateMFG
