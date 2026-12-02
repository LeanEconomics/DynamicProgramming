import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact
import ContinuousTime.MarkovSemigroups
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ContinuousTime.CTMDP
import SetValuedFixedPoints.Kakutani
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The forward (Fokker–Planck) equation on a finite state space

Tool project beyond the text of Bensoussan, Frehse and Yam (2013). The finite-state counterpart
of the Fokker–Planck equation (3.4), p. 11 (and (4.2), p. 15): with a time-dependent generator
`A(t)` (an intensity matrix at each time: rows sum to zero, off-diagonal entries nonnegative,
`A(t) x y` the jump rate from `x` to `y`), the law `m(t)` of the state is a row vector solving

  `ṁ(t) = m(t) A(t)`, i.e. `ṁ_y = ∑_x m_x A_{xy}`, `m(0) = m₀`

(`ṁ = Aᵀm` in column form; `A*m + div(gm)` of the diffusion becomes `−Aᵀm`).

Proved here, for a generator continuous in time on `[0, T]`:
* existence and uniqueness (`fsm_fp_exists`, `fsm_fp_unique`);
* conservation of mass (`fsm_fp_sum`) and positivity (`fsm_fp_nonneg`), hence preservation of
  probability vectors (`fsm_fp_isDistribution`); positivity is proved by solving the equation
  with the positive part `m⁺` in place of `m`, showing that solution stays nonnegative, and
  invoking uniqueness;
* for a constant generator `Q` the solution is `m₀ e^{tQ}` (`fsm_fp_const`), by the Kolmogorov
  forward equation of Sargent–Stachurski (`kolmogorov_forward`).

The set of probability vectors uses `IsDistribution` of Sargent–Stachurski; it is compact and
convex (`fsm_isCompact_simplex`, `fsm_convex_simplex`).
-/

namespace BFY.FiniteStateMFG

open Set Filter Topology Metric Matrix
open scoped NNReal

open SargentStachurski.ContinuousTime

variable {X : Type*} [Fintype X]

/-- The set of probability vectors on `X`. -/
def fsm_simplex : Set (X → ℝ) := {m | IsDistribution m}

/-- The probability vectors form a convex set. -/
theorem fsm_convex_simplex : Convex ℝ (fsm_simplex : Set (X → ℝ)) := by
  intro m hm m' hm' a b ha hb hab
  refine ⟨fun x => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hm.nonneg x)) (mul_nonneg hb (hm'.nonneg x))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hm.sum_eq_one, hm'.sum_eq_one, mul_one, hab]

/-- The probability vectors form a closed set. -/
theorem fsm_isClosed_simplex : IsClosed (fsm_simplex : Set (X → ℝ)) := by
  have h1 : IsClosed {m : X → ℝ | ∀ x, 0 ≤ m x} := by
    have : {m : X → ℝ | ∀ x, 0 ≤ m x} = ⋂ x, {m | 0 ≤ m x} := by
      ext m
      simp
    rw [this]
    exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
  have h2 : IsClosed {m : X → ℝ | ∑ x, m x = 1} :=
    isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const
  have : (fsm_simplex : Set (X → ℝ)) = {m | ∀ x, 0 ≤ m x} ∩ {m | ∑ x, m x = 1} := by
    ext m
    exact ⟨fun h => ⟨h.nonneg, h.sum_eq_one⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [this]
  exact h1.inter h2

/-- The probability vectors form a compact set. -/
theorem fsm_isCompact_simplex : IsCompact (fsm_simplex : Set (X → ℝ)) := by
  refine Metric.isCompact_of_isClosed_isBounded fsm_isClosed_simplex ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun m hm => ?_⟩
  rw [mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hm.nonneg x), ← hm.sum_eq_one]
  exact Finset.single_le_sum (fun y _ => hm.nonneg y) (Finset.mem_univ x)

/-- A distribution has entries at most one. -/
theorem fsm_le_one_of_mem_simplex {m : X → ℝ} (hm : m ∈ fsm_simplex) (x : X) : m x ≤ 1 := by
  rw [← hm.sum_eq_one]
  exact Finset.single_le_sum (fun y _ => hm.nonneg y) (Finset.mem_univ x)

/-- The simplex is nonempty when `X` is. -/
theorem fsm_simplex_nonempty [Nonempty X] : (fsm_simplex : Set (X → ℝ)).Nonempty := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨Pi.single x₀ 1, fun x => ?_, ?_⟩
  · by_cases h : x = x₀
    · subst h; simp
    · simp [h]
  · simp

/-- Mass balance of an intensity matrix: `∑_y (mA)_y = 0` for every `m`. -/
theorem fsm_sum_vecMul_eq_zero {A : Matrix X X ℝ} (hA : IsIntensity A) (m : X → ℝ) :
    ∑ y, (m ᵥ* A) y = 0 := by
  simp only [vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hA.2]

/-- The entries of `m A` bounded by the sup norm: `‖mA‖ ≤ (card X · B) ‖m‖` if `|A x y| ≤ B`. -/
theorem fsm_norm_vecMul_le {A : Matrix X X ℝ} {B : ℝ} (hB : ∀ x y, |A x y| ≤ B) (m : X → ℝ) :
    ‖m ᵥ* A‖ ≤ (Fintype.card X * B) * ‖m‖ := by
  have hB0 : 0 ≤ B ∨ IsEmpty X := by
    rcases isEmpty_or_nonempty X with h | ⟨⟨x⟩⟩
    · exact Or.inr h
    · exact Or.inl ((abs_nonneg _).trans (hB x x))
  rcases hB0 with hB0 | hX
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun y => ?_
    rw [Real.norm_eq_abs, vecMul, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x, |m x * A x y| ≤ ∑ _x : X, ‖m‖ * B := Finset.sum_le_sum fun x _ => by
          rw [abs_mul]
          exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm m x) (hB x y)
            (abs_nonneg _) (norm_nonneg _)
      _ = (Fintype.card X * B) * ‖m‖ := by rw [Finset.sum_const, Finset.card_univ]; ring
  · rw [Subsingleton.elim (m ᵥ* A) 0, norm_zero]
    simp [Fintype.card_eq_zero]

/-- The same bound for `A *ᵥ u`. -/
theorem fsm_norm_mulVec_le {A : Matrix X X ℝ} {B : ℝ} (hB : ∀ x y, |A x y| ≤ B) (u : X → ℝ) :
    ‖A *ᵥ u‖ ≤ (Fintype.card X * B) * ‖u‖ := by
  rw [← Matrix.vecMul_transpose]
  exact fsm_norm_vecMul_le (fun x y => hB y x) u

omit [Fintype X] in
/-- A generator continuous on `[0, T]` has uniformly bounded entries there. -/
theorem fsm_exists_entry_bound [Finite X] {A : ℝ → Matrix X X ℝ} {T : ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ B := by
  have := Fintype.ofFinite X
  choose C hC using fun p : X × X => isCompact_Icc.exists_bound_of_continuousOn (hA p.1 p.2)
  refine ⟨∑ p, max (C p) 0, Finset.sum_nonneg fun p _ => le_max_right _ _, fun t ht x y => ?_⟩
  calc |A t x y| ≤ max (C (x, y)) 0 := (hC (x, y) t ht).trans (le_max_left _ _)
    _ ≤ ∑ p, max (C p) 0 :=
      Finset.single_le_sum (f := fun p => max (C p) 0) (fun p _ => le_max_right _ _)
        (Finset.mem_univ (x, y))

/-- The Fokker–Planck vector field `m ↦ m A(t)`, finite-state form of `−A*m − div(gm)`
in (3.4). -/
def fsm_fpField (A : ℝ → Matrix X X ℝ) (t : ℝ) (m : X → ℝ) : X → ℝ := m ᵥ* A t

/-- The Fokker–Planck field is Lipschitz, uniformly on `[0, T]`, for a continuous generator. -/
theorem fsm_fpField_lipschitz {A : ℝ → Matrix X X ℝ} {T : ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzWith K (fsm_fpField A t) := by
  obtain ⟨B, hB0, hB⟩ := fsm_exists_entry_bound hA
  refine ⟨⟨Fintype.card X * B, by positivity⟩, fun t ht => ?_⟩
  refine LipschitzWith.of_dist_le_mul fun m m' => ?_
  rw [dist_eq_norm, dist_eq_norm, fsm_fpField, fsm_fpField, ← Matrix.sub_vecMul]
  exact fsm_norm_vecMul_le (hB t ht) _

/-- The Fokker–Planck field is continuous in time for a continuous generator. -/
theorem fsm_fpField_continuousOn {A : ℝ → Matrix X X ℝ} {T : ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) (m : X → ℝ) :
    ContinuousOn (fun t => fsm_fpField A t m) (Icc 0 T) := by
  refine continuousOn_pi.2 fun y => ?_
  simp only [fsm_fpField, vecMul, dotProduct]
  exact continuousOn_finsetSum _ fun x _ => continuousOn_const.mul (hA x y)

/-- **Existence for the forward equation** (finite-state (3.4)): for a generator continuous on
`[0, T]` the problem `ṁ = m A(t)`, `m(0) = m₀` has a solution on `[0, T]`. -/
theorem fsm_fp_exists {A : ℝ → Matrix X X ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) (m₀ : X → ℝ) :
    ∃ m : ℝ → X → ℝ, m 0 = m₀ ∧ fsm_IsSol (fsm_fpField A) T m := by
  obtain ⟨K, hK⟩ := fsm_fpField_lipschitz hA
  exact fsm_ode_exists hT (fsm_fpField_continuousOn hA) hK m₀

/-- **Uniqueness for the forward equation.** -/
theorem fsm_fp_unique {A : ℝ → Matrix X X ℝ} {T : ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) {m m' : ℝ → X → ℝ}
    (hm : fsm_IsSol (fsm_fpField A) T m) (hm' : fsm_IsSol (fsm_fpField A) T m')
    (h0 : m 0 = m' 0) : EqOn m m' (Icc 0 T) := by
  obtain ⟨K, hK⟩ := fsm_fpField_lipschitz hA
  exact fsm_ode_unique hK hm hm' h0

/-- The derivative of the total mass along a solution of `ṁ = mA(t) + r(t)`. -/
theorem fsm_hasDerivWithinAt_sum {m : ℝ → X → ℝ} {m' : X → ℝ} {T t : ℝ}
    (hm : HasDerivWithinAt m m' (Icc 0 T) t) :
    HasDerivWithinAt (fun s => ∑ x, m s x) (∑ x, m' x) (Icc 0 T) t :=
  HasDerivWithinAt.fun_sum fun x _ => (hasDerivWithinAt_pi.1 hm) x

/-- A function with zero derivative within `[0, T]` is constant on `[0, T]`. -/
theorem fsm_const_of_deriv_zero {g : ℝ → ℝ} {T : ℝ}
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g 0 (Icc 0 T) t) : ∀ t ∈ Icc 0 T, g t = g 0 :=
  constant_of_has_deriv_right_zero (fun t ht => (hg t ht).continuousWithinAt)
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩))

/-- **Conservation of mass** along the forward equation. -/
theorem fsm_fp_sum {A : ℝ → Matrix X X ℝ} {T : ℝ} (hgen : ∀ t ∈ Icc 0 T, IsIntensity (A t))
    {m : ℝ → X → ℝ} (hm : fsm_IsSol (fsm_fpField A) T m) :
    ∀ t ∈ Icc 0 T, ∑ x, m t x = ∑ x, m 0 x := by
  refine fsm_const_of_deriv_zero fun t ht => ?_
  have h := fsm_hasDerivWithinAt_sum (hm t ht)
  rwa [fsm_fpField, fsm_sum_vecMul_eq_zero (hgen t ht)] at h

/-- The positive part, componentwise. -/
def fsm_pos (w : X → ℝ) : X → ℝ := fun x => max (w x) 0

/-- The positive part is `1`-Lipschitz in the sup norm. -/
theorem fsm_pos_lipschitz : LipschitzWith 1 (fsm_pos (X := X)) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun x => ?_
  rw [Real.dist_eq, fsm_pos, fsm_pos]
  exact (abs_max_sub_max_le_abs _ _ _).trans (by rw [← Real.dist_eq]; exact dist_le_pi_dist v w x)

/-- **Positivity of the forward equation**: a solution with `m(0) ≥ 0` stays nonnegative on
`[0, T]` when `A(t)` is an intensity matrix continuous in `t`. -/
theorem fsm_fp_nonneg {A : ℝ → Matrix X X ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hgen : ∀ t ∈ Icc 0 T, IsIntensity (A t))
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) {m : ℝ → X → ℝ}
    (hm : fsm_IsSol (fsm_fpField A) T m) (h0 : ∀ x, 0 ≤ m 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ m t x := by
  classical
  obtain ⟨K, hK⟩ := fsm_fpField_lipschitz hA
  -- the auxiliary field `m ↦ m⁺ A(t)`
  set G : ℝ → (X → ℝ) → (X → ℝ) := fun t w => fsm_fpField A t (fsm_pos w) with hG
  have hGc : ∀ w, ContinuousOn (G · w) (Icc 0 T) := fun w => fsm_fpField_continuousOn hA _
  have hGl : ∀ t ∈ Icc 0 T, LipschitzWith K (G t) := fun t ht => by
    have := (hK t ht).comp fsm_pos_lipschitz
    rwa [mul_one] at this
  obtain ⟨β, hβ0, hβ⟩ := fsm_ode_exists hT hGc hGl (m 0)
  have hβnn : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ β t x := by
    intro t ht x
    refine fsm_nonneg_of_deriv (g := fun s => β s x)
      (fun s hs => (hasDerivWithinAt_pi.1 (hβ s hs)) x) (by rw [hβ0]; exact h0 x)
      (fun s hs hneg => ?_) t ht
    simp only [hG, fsm_fpField, vecMul, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hx : fsm_pos (β s) x = 0 := by simp [fsm_pos, hneg.le]
    rw [hx, zero_mul, zero_add]
    exact Finset.sum_nonneg fun y hy => mul_nonneg (le_max_right _ _)
      ((hgen s hs).1 y x (Finset.ne_of_mem_erase hy))
  have hβsol : fsm_IsSol (fsm_fpField A) T β := by
    intro t ht
    have h := hβ t ht
    have hp : fsm_pos (β t) = β t := funext fun x => max_eq_left (hβnn t ht x)
    simp only [hG, hp] at h
    exact h
  have heq := fsm_fp_unique hA hm hβsol hβ0.symm
  intro t ht x
  rw [heq ht]
  exact hβnn t ht x

/-- **Preservation of probability vectors** by the forward equation. -/
theorem fsm_fp_isDistribution {A : ℝ → Matrix X X ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hgen : ∀ t ∈ Icc 0 T, IsIntensity (A t))
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) {m : ℝ → X → ℝ}
    (hm : fsm_IsSol (fsm_fpField A) T m) (h0 : IsDistribution (m 0)) :
    ∀ t ∈ Icc 0 T, IsDistribution (m t) := fun t ht =>
  ⟨fsm_fp_nonneg hT hgen hA hm h0.nonneg t ht, by rw [fsm_fp_sum hgen hm t ht, h0.sum_eq_one]⟩

variable [DecidableEq X]

/-- **Constant generator**: `m(t) = m₀ e^{tQ}` solves the forward equation (the Kolmogorov
forward equation of Sargent–Stachurski, row form). -/
theorem fsm_fp_const_isSol (Q : Matrix X X ℝ) (T : ℝ) (m₀ : X → ℝ) :
    fsm_IsSol (fsm_fpField fun _ => Q) T (fun t => m₀ ᵥ* NormedSpace.exp (t • Q)) := by
  intro t _
  refine HasDerivAt.hasDerivWithinAt (hasDerivAt_pi.2 fun y => ?_)
  simp only [fsm_fpField, vecMul_vecMul]
  simp only [vecMul, dotProduct]
  exact HasDerivAt.fun_sum fun x _ => (kolmogorov_forward Q t x y).const_mul (m₀ x)

/-- For a constant intensity matrix `Q`, the unique solution of the forward equation is
`m₀ e^{tQ}`. -/
theorem fsm_fp_const {Q : Matrix X X ℝ} {T : ℝ} {m : ℝ → X → ℝ}
    (hm : fsm_IsSol (fsm_fpField fun _ => Q) T m) :
    ∀ t ∈ Icc 0 T, m t = m 0 ᵥ* NormedSpace.exp (t • Q) := by
  intro t ht
  have h := fsm_fp_unique (A := fun _ => Q) (fun _ _ => continuousOn_const) hm
    (fsm_fp_const_isSol Q T (m 0)) (by simp) ht
  exact h

end BFY.FiniteStateMFG

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The backward (policy-evaluation) equation and the duality identity

Tool project beyond the text of Bensoussan, Frehse and Yam (2013). The finite-state counterpart
of the linear backward equation (4.14), p. 19, `−∂u/∂t + Au − g·Du = f`, `u(T) = h`: with a
time-dependent generator `A(t)` and a running cost `c(t) ∈ ℝ^X`,

  `−u̇ = A(t) u + c(t)`,  `u(T) = g`.

Proved here:
* existence and uniqueness of the terminal value problem (`fsm_bw_exists`, `fsm_bw_unique`);
* the **duality identity** (the finite-state form of the pairing of `A` with `A*` used throughout
  Chapters 3 and 4): if `ṁ = mA + r` and `−u̇ = Au + c` then
  `d/dt ⟨m, u⟩ = ⟨r, u⟩ − ⟨m, c⟩` (`fsm_duality_deriv`), and integrated over `[0, T]`
  (`fsm_duality`);
* the **cost representation** (4.15), p. 19 (and (3.10)): for the law `m` of a feedback, the
  cost `∫₀ᵀ ⟨m, c⟩ dt + ⟨m(T), g⟩` equals `⟨m₀, u(0)⟩` (`fsm_cost_eq_initial`).
-/

namespace BFY.FiniteStateMFG

open Set Filter Topology Metric Matrix MeasureTheory
open scoped NNReal

open SargentStachurski.ContinuousTime

variable {X : Type*} [Fintype X]

/-- The backward field `u ↦ −(A(t)u + c(t))`, so that `u̇ = fsm_bwField A c t u` is
`−u̇ = Au + c`. -/
def fsm_bwField (A : ℝ → Matrix X X ℝ) (c : ℝ → X → ℝ) (t : ℝ) (u : X → ℝ) : X → ℝ :=
  -(A t *ᵥ u + c t)

/-- The backward field is Lipschitz, uniformly on `[0, T]`, for a continuous generator. -/
theorem fsm_bwField_lipschitz {A : ℝ → Matrix X X ℝ} {T : ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) (c : ℝ → X → ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzWith K (fsm_bwField A c t) := by
  obtain ⟨B, hB0, hB⟩ := fsm_exists_entry_bound hA
  refine ⟨⟨Fintype.card X * B, by positivity⟩, fun t ht => ?_⟩
  refine LipschitzWith.of_dist_le_mul fun u u' => ?_
  rw [dist_eq_norm, dist_eq_norm, fsm_bwField, fsm_bwField,
    show -(A t *ᵥ u + c t) - -(A t *ᵥ u' + c t) = -(A t *ᵥ (u - u')) by
      rw [Matrix.mulVec_sub]; abel, norm_neg]
  exact fsm_norm_mulVec_le (hB t ht) _

/-- The backward field is continuous in time for a continuous generator and running cost. -/
theorem fsm_bwField_continuousOn {A : ℝ → Matrix X X ℝ} {c : ℝ → X → ℝ} {T : ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T))
    (hc : ∀ x, ContinuousOn (fun t => c t x) (Icc 0 T)) (u : X → ℝ) :
    ContinuousOn (fun t => fsm_bwField A c t u) (Icc 0 T) := by
  refine continuousOn_pi.2 fun x => ?_
  simp only [fsm_bwField, Pi.neg_apply, Pi.add_apply, mulVec, dotProduct]
  exact ((continuousOn_finsetSum _ fun y _ => (hA x y).mul continuousOn_const).add (hc x)).neg

/-- **Existence for the backward equation** `−u̇ = A(t)u + c(t)`, `u(T) = g`. -/
theorem fsm_bw_exists {A : ℝ → Matrix X X ℝ} {c : ℝ → X → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T))
    (hc : ∀ x, ContinuousOn (fun t => c t x) (Icc 0 T)) (g : X → ℝ) :
    ∃ u : ℝ → X → ℝ, u T = g ∧ fsm_IsSol (fsm_bwField A c) T u := by
  obtain ⟨K, hK⟩ := fsm_bwField_lipschitz hA c
  exact fsm_ode_exists_backward hT (fsm_bwField_continuousOn hA hc) hK g

/-- **Uniqueness for the backward equation.** -/
theorem fsm_bw_unique {A : ℝ → Matrix X X ℝ} {c : ℝ → X → ℝ} {T : ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) {u u' : ℝ → X → ℝ}
    (hu : fsm_IsSol (fsm_bwField A c) T u) (hu' : fsm_IsSol (fsm_bwField A c) T u')
    (hT : u T = u' T) : EqOn u u' (Icc 0 T) := by
  obtain ⟨K, hK⟩ := fsm_bwField_lipschitz hA c
  exact fsm_ode_unique_backward hK hu hu' hT

/-- Product rule for the pairing `⟨m, u⟩ = ∑_x m_x u_x`. -/
theorem fsm_hasDerivWithinAt_dot {m u : ℝ → X → ℝ} {m' u' : X → ℝ} {s : Set ℝ} {t : ℝ}
    (hm : HasDerivWithinAt m m' s t) (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r => m r ⬝ᵥ u r) (m' ⬝ᵥ u t + m t ⬝ᵥ u') s t := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun x _ =>
    ((hasDerivWithinAt_pi.1 hm) x).mul ((hasDerivWithinAt_pi.1 hu) x)

/-- **Duality identity, differential form.** If `ṁ = mA(t) + r(t)` and `−u̇ = A(t)u + c(t)`
then `d/dt ⟨m, u⟩ = ⟨r, u⟩ − ⟨m, c⟩`: the generator terms cancel since `⟨mA, u⟩ = ⟨m, Au⟩`. -/
theorem fsm_duality_deriv {A : ℝ → Matrix X X ℝ} {r c : ℝ → X → ℝ} {m u : ℝ → X → ℝ}
    {s : Set ℝ} {t : ℝ} (hm : HasDerivWithinAt m (m t ᵥ* A t + r t) s t)
    (hu : HasDerivWithinAt u (fsm_bwField A c t (u t)) s t) :
    HasDerivWithinAt (fun r => m r ⬝ᵥ u r) (r t ⬝ᵥ u t - m t ⬝ᵥ c t) s t := by
  convert fsm_hasDerivWithinAt_dot hm hu using 1
  simp only [fsm_bwField, add_dotProduct, dotProduct_neg, dotProduct_add,
    Matrix.dotProduct_mulVec]
  ring

/-- **Duality identity, integrated.** If `ṁ = mA + r` and `−u̇ = Au + c` on `[0, T]` and
`⟨r, u⟩ − ⟨m, c⟩` is integrable, then
`⟨m(T), u(T)⟩ − ⟨m(0), u(0)⟩ = ∫₀ᵀ (⟨r, u⟩ − ⟨m, c⟩) dt`. -/
theorem fsm_duality {A : ℝ → Matrix X X ℝ} {r c : ℝ → X → ℝ} {m u : ℝ → X → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hm : ∀ t ∈ Icc 0 T, HasDerivWithinAt m (m t ᵥ* A t + r t) (Icc 0 T) t)
    (hu : fsm_IsSol (fsm_bwField A c) T u)
    (hint : IntervalIntegrable (fun t => r t ⬝ᵥ u t - m t ⬝ᵥ c t) volume 0 T) :
    (∫ t in (0)..T, (r t ⬝ᵥ u t - m t ⬝ᵥ c t)) = m T ⬝ᵥ u T - m 0 ⬝ᵥ u 0 := by
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => m s ⬝ᵥ u s)
      (r t ⬝ᵥ u t - m t ⬝ᵥ c t) (Icc 0 T) t := fun t ht => fsm_duality_deriv (hm t ht) (hu t ht)
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
    (fun t ht => (hd t ht).continuousWithinAt) (fun t ht => ?_) hint
  exact (hd t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGT_of_mem ⟨ht.1.le, ht.2⟩)

/-- **Cost representation** (4.15), p. 19, finite-state form: if `m` is the law
(`ṁ = mA`) and `u` solves `−u̇ = Au + c`, `u(T) = g`, then
`∫₀ᵀ ⟨m, c⟩ dt + ⟨m(T), g⟩ = ⟨m(0), u(0)⟩`. -/
theorem fsm_cost_eq_initial {A : ℝ → Matrix X X ℝ} {c : ℝ → X → ℝ} {m u : ℝ → X → ℝ} {T : ℝ}
    {g : X → ℝ} (hT : 0 ≤ T) (hm : fsm_IsSol (fsm_fpField A) T m)
    (hu : fsm_IsSol (fsm_bwField A c) T u) (huT : u T = g)
    (hint : IntervalIntegrable (fun t => m t ⬝ᵥ c t) volume 0 T) :
    (∫ t in (0)..T, m t ⬝ᵥ c t) + m T ⬝ᵥ g = m 0 ⬝ᵥ u 0 := by
  have h := fsm_duality (r := fun _ => 0) hT (fun t ht => by
    simpa [fsm_fpField] using hm t ht) hu
    (by simp only [zero_dotProduct, zero_sub]; exact hint.neg)
  simp only [zero_dotProduct, zero_sub, intervalIntegral.integral_neg] at h
  rw [← huT]
  linarith

end BFY.FiniteStateMFG

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Finite-state mean field models: generators, Lagrangian, Hamiltonian, laws and costs

Tool project beyond the text of Bensoussan, Frehse and Yam (2013). The finite-state
continuous-time counterpart of the data (2.1), p. 7, and of the objects of Sections 2.2 and 3.1:

* a **controlled generator** `Q(x, m, v)`: in state `x`, facing the population law `m` and using
  the action `v`, the agent jumps to `y ≠ x` at rate `Q x m v y ≥ 0`, with `∑_y Q x m v y = 0`
  (the drift `g(x, m, v)` with `A` of (3.2) in the diffusion model); a running cost
  `f(x, m, v)` and a terminal cost `h(x, m)` (`fsm_Model`);
* the generator of a feedback `v : X → V` against the law `m` (`fsm_gen`, an intensity matrix:
  `fsm_gen_isIntensity`), and along a flow `m̄(t)` and a time-dependent feedback (`fsm_genPath`);
* the Lagrangian (3.5) `L(x, m, v, q) = f(x, m, v) + ∑_y Q(x, m, v)(y) q(y)` (`fsm_lag`) and
  the Hamiltonian (3.6) `H(x, m, q) = inf_v L(x, m, v, q)` (`fsm_ham`), with (3.7):
  `H = L(·, v̂)` at a minimiser (`fsm_ham_eq_lag`); for a finite action set the infimum is a
  minimum (`fsm_argmin`, `fsm_ham_eq_lag_argmin`);
* the law of the state under a feedback against a flow (`fsm_IsLaw`: the forward equation
  (2.7)/(3.4) with the initial law `m₀`, nonnegative), and the cost (2.5) of a feedback against a
  flow, `J = ∫₀ᵀ ∑_x p_x f(x, m̄, v) dt + ∑_x p_x(T) h(x, m̄(T))` (`fsm_cost`).
-/

namespace BFY.FiniteStateMFG

open Set Filter Topology Metric Matrix MeasureTheory
open scoped NNReal

open SargentStachurski.ContinuousTime

/-- A finite-state mean field model (BFY (2.1), finite-state form): controlled jump rates
`Q x m v y` (`x → y`), running cost `f x m v` and terminal cost `h x m`. -/
structure fsm_Model (X V : Type*) [Fintype X] where
  /-- The controlled jump rates. -/
  Q : X → (X → ℝ) → V → X → ℝ
  /-- The running cost. -/
  f : X → (X → ℝ) → V → ℝ
  /-- The terminal cost. -/
  h : X → (X → ℝ) → ℝ
  /-- Jump rates are nonnegative. -/
  rate_nonneg : ∀ x m v y, x ≠ y → 0 ≤ Q x m v y
  /-- Rows sum to zero. -/
  rate_sum : ∀ x m v, ∑ y, Q x m v y = 0

variable {X V : Type*} [Fintype X]

/-- The generator of the feedback `v : X → V` against the law `m`. -/
def fsm_gen (M : fsm_Model X V) (m : X → ℝ) (v : X → V) : Matrix X X ℝ :=
  Matrix.of fun x y => M.Q x m (v x) y

/-- The generator of a feedback is an intensity matrix. -/
theorem fsm_gen_isIntensity (M : fsm_Model X V) (m : X → ℝ) (v : X → V) :
    IsIntensity (fsm_gen M m v) :=
  ⟨fun x y hxy => M.rate_nonneg x m (v x) y hxy, fun x => M.rate_sum x m (v x)⟩

/-- The generator along a flow `m̄(t)` and a time-dependent feedback `v(t, ·)`. -/
def fsm_genPath (M : fsm_Model X V) (mbar : ℝ → X → ℝ) (v : ℝ → X → V) : ℝ → Matrix X X ℝ :=
  fun t => fsm_gen M (mbar t) (v t)

/-- BFY, (3.5), p. 11 [level (a)]: finite-state form: the Lagrangian
`L(x, m, v, q) = f(x, m, v) + ∑_y Q(x, m, v)(y) q(y)`. -/
def fsm_lag (M : fsm_Model X V) (x : X) (m : X → ℝ) (v : V) (q : X → ℝ) : ℝ :=
  M.f x m v + ∑ y, M.Q x m v y * q y

/-- BFY, (3.6), p. 11 [level (a)]: finite-state form: the Hamiltonian
`H(x, m, q) = inf_v L(x, m, v, q)`. -/
noncomputable def fsm_ham (M : fsm_Model X V) (x : X) (m : X → ℝ) (q : X → ℝ) : ℝ :=
  ⨅ v, fsm_lag M x m v q

/-- BFY, (3.7), p. 12 [level (a)]: at a minimiser `v̂` of the Lagrangian,
`H(x, m, q) = L(x, m, v̂, q)`. -/
theorem fsm_ham_eq_lag (M : fsm_Model X V) {x : X} {m q : X → ℝ} {vhat : V}
    (hmin : ∀ v, fsm_lag M x m vhat q ≤ fsm_lag M x m v q) :
    fsm_ham M x m q = fsm_lag M x m vhat q :=
  IsLeast.csInf_eq ⟨⟨vhat, rfl⟩, fun _ ⟨v, hv⟩ => hv ▸ hmin v⟩

/-- `L(x, m, ·, q) − L(x, m, ·, q')` is the generator applied to `q − q'`. -/
theorem fsm_lag_sub (M : fsm_Model X V) (x : X) (m : X → ℝ) (v : V) (q q' : X → ℝ) :
    fsm_lag M x m v q - fsm_lag M x m v q' = ∑ y, M.Q x m v y * (q y - q' y) := by
  simp only [fsm_lag, mul_sub, Finset.sum_sub_distrib]
  ring

/-- A minimiser of the Lagrangian over a finite action set. -/
noncomputable def fsm_argmin [Finite V] [Nonempty V] (M : fsm_Model X V) (x : X) (m q : X → ℝ) :
    V :=
  Classical.choose (Finite.exists_min fun v => fsm_lag M x m v q)

/-- `fsm_argmin` minimises the Lagrangian. -/
theorem fsm_argmin_spec [Finite V] [Nonempty V] (M : fsm_Model X V) (x : X) (m q : X → ℝ)
    (v : V) : fsm_lag M x m (fsm_argmin M x m q) q ≤ fsm_lag M x m v q :=
  Classical.choose_spec (Finite.exists_min fun v => fsm_lag M x m v q) v

/-- For a finite action set the Hamiltonian is attained: `H = L(·, argmin)`. -/
theorem fsm_ham_eq_lag_argmin [Finite V] [Nonempty V] (M : fsm_Model X V) (x : X)
    (m q : X → ℝ) : fsm_ham M x m q = fsm_lag M x m (fsm_argmin M x m q) q :=
  fsm_ham_eq_lag M (fsm_argmin_spec M x m q)

/-- For a finite action set the Hamiltonian is a finite minimum. -/
theorem fsm_ham_eq_inf' [Fintype V] [Nonempty V] (M : fsm_Model X V) (x : X) (m q : X → ℝ) :
    fsm_ham M x m q = Finset.univ.inf' Finset.univ_nonempty (fun v => fsm_lag M x m v q) := by
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := V))
    (fun v => fsm_lag M x m v q)
  rw [hv₀]
  exact fsm_ham_eq_lag M fun v => hv₀ ▸ Finset.inf'_le _ (Finset.mem_univ v)

/-- The running cost `∑_x p_x(t) f(x, m̄(t), v(t, x))` of the feedback `v` with state law `p`
against the flow `m̄`. -/
def fsm_runCost (M : fsm_Model X V) (mbar : ℝ → X → ℝ) (v : ℝ → X → V) (p : ℝ → X → ℝ)
    (t : ℝ) : ℝ :=
  ∑ x, p t x * M.f x (mbar t) (v t x)

/-- BFY, (2.5), p. 8 [level (a)]: finite-state form: the cost of the feedback `v` with state
law `p` against the flow `m̄`, `∫₀ᵀ ∑_x p_x f(x, m̄, v) dt + ∑_x p_x(T) h(x, m̄(T))`. -/
noncomputable def fsm_cost (M : fsm_Model X V) (T : ℝ) (mbar : ℝ → X → ℝ) (v : ℝ → X → V)
    (p : ℝ → X → ℝ) : ℝ :=
  (∫ t in (0)..T, fsm_runCost M mbar v p t) + ∑ x, p T x * M.h x (mbar T)

/-- BFY, (2.3), (3.4), pp. 7, 11 [level (a)]: finite-state form: `p` is the law of the state
under the feedback `v` against the flow `m̄`, started from `m₀`:
`ṗ = p A_v(t)`, `p(0) = m₀`, `p ≥ 0`. -/
def fsm_IsLaw (M : fsm_Model X V) (T : ℝ) (m₀ : X → ℝ) (mbar : ℝ → X → ℝ) (v : ℝ → X → V)
    (p : ℝ → X → ℝ) : Prop :=
  p 0 = m₀ ∧ fsm_IsSol (fsm_fpField (fsm_genPath M mbar v)) T p ∧
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ p t x

/-- For a feedback whose generator is continuous in time the law exists, is unique, and stays a
probability vector. -/
theorem fsm_law_exists (M : fsm_Model X V) {T : ℝ} (hT : 0 ≤ T) {m₀ : X → ℝ}
    (hm₀ : IsDistribution m₀) {mbar : ℝ → X → ℝ} {v : ℝ → X → V}
    (hc : ∀ x y, ContinuousOn (fun t => M.Q x (mbar t) (v t x) y) (Icc 0 T)) :
    ∃ p, fsm_IsLaw M T m₀ mbar v p ∧ ∀ t ∈ Icc 0 T, IsDistribution (p t) := by
  obtain ⟨p, hp0, hp⟩ := fsm_fp_exists hT hc m₀
  have hgen : ∀ t ∈ Icc 0 T, IsIntensity (fsm_genPath M mbar v t) := fun t _ =>
    fsm_gen_isIntensity M _ _
  have hd := fsm_fp_isDistribution hT hgen hc hp (by rw [hp0]; exact hm₀)
  exact ⟨p, ⟨hp0, hp, fun t ht => (hd t ht).nonneg⟩, hd⟩

/-- The law of a feedback with continuous generator is unique on `[0, T]`. -/
theorem fsm_law_unique (M : fsm_Model X V) {T : ℝ} {m₀ : X → ℝ} {mbar : ℝ → X → ℝ}
    {v : ℝ → X → V} (hc : ∀ x y, ContinuousOn (fun t => M.Q x (mbar t) (v t x) y) (Icc 0 T))
    {p p' : ℝ → X → ℝ} (hp : fsm_IsLaw M T m₀ mbar v p) (hp' : fsm_IsLaw M T m₀ mbar v p') :
    EqOn p p' (Icc 0 T) :=
  fsm_fp_unique hc hp.2.1 hp'.2.1 (hp.1.trans hp'.1.symm)

end BFY.FiniteStateMFG

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The HJB equation for a given flow, and the verification theorem

Tool project beyond the text of Bensoussan, Frehse and Yam (2013). The finite-state counterpart
of the HJB equation (3.9), p. 12, for a given flow `m̄(t)` of population laws:

  `−u̇(x, t) = H(x, m̄(t), u(t))`,  `u(x, T) = h(x, m̄(T))`,

with the Hamiltonian `H(x, m, q) = inf_v [f(x, m, v) + ∑_y Q(x, m, v)(y) q(y)]` of
`BFYFiniteStateMFG.Model`.

Proved here:
* **existence and uniqueness** for a finite action set when the data are continuous in time along
  the flow (`fsm_hjb_exists`, `fsm_hjb_unique`): the Hamiltonian is Lipschitz in `q` uniformly
  (`fsm_ham_lipschitz`) and continuous in `t` (a finite minimum of continuous functions), so the
  ODE tools apply; a minimising feedback `v̂(t, x)` exists with
  `−u̇ = L(x, m̄, v̂, u)` (`fsm_hjb_exists_feedback`);
* the **verification theorem** (3.10), p. 12 (`fsm_verification`, `eq_3_10`): if `u` solves the
  HJB equation with a minimising feedback `v̂`, then for every feedback `v` with a (nonnegative)
  law `p` the cost satisfies `J(v, m̄) ≥ ⟨p(0), u(0)⟩`, with equality for `v̂` and its law. The
  proof differentiates `⟨p(t), u(t)⟩` (the product rule on finite sums) and integrates the
  resulting inequality (`intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le`); no regularity
  of the competing feedback `v` in time is needed, only integrability of its running cost.
-/

namespace BFY.FiniteStateMFG

open Set Filter Topology Metric Matrix MeasureTheory
open scoped NNReal

open SargentStachurski.ContinuousTime

variable {X V : Type*} [Fintype X]

/-- The HJB field `u ↦ (x ↦ −H(x, m̄(t), u))`. -/
noncomputable def fsm_hjbField (M : fsm_Model X V) (mbar : ℝ → X → ℝ) (t : ℝ) (u : X → ℝ) :
    X → ℝ :=
  fun x => -fsm_ham M x (mbar t) u

/-- `|∑_y Q_y d_y| ≤ (card X · B) ‖d‖` when `|Q_y| ≤ B`. -/
theorem fsm_abs_sum_mul_le {Qr d : X → ℝ} {B : ℝ} (hB : ∀ y, |Qr y| ≤ B) :
    |∑ y, Qr y * d y| ≤ (Fintype.card X * B) * ‖d‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ y, |Qr y * d y| ≤ ∑ _y : X, B * ‖d‖ := Finset.sum_le_sum fun y _ => by
        rw [abs_mul]
        exact mul_le_mul (hB y) (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm d y)
          (abs_nonneg _) ((abs_nonneg _).trans (hB y))
    _ = (Fintype.card X * B) * ‖d‖ := by rw [Finset.sum_const, Finset.card_univ]; ring

/-- The Hamiltonian is Lipschitz in `q` for a finite action set: if `|Q(x, m, v)(y)| ≤ B` for
all `v, y` then `|H(x, m, q) − H(x, m, q')| ≤ (card X · B) ‖q − q'‖`. -/
theorem fsm_ham_lipschitz [Finite V] [Nonempty V] (M : fsm_Model X V) {x : X} {m : X → ℝ}
    {B : ℝ} (hB : ∀ v y, |M.Q x m v y| ≤ B) (q q' : X → ℝ) :
    |fsm_ham M x m q - fsm_ham M x m q'| ≤ (Fintype.card X * B) * ‖q - q'‖ := by
  have key : ∀ q q' : X → ℝ, fsm_ham M x m q - fsm_ham M x m q' ≤
      (Fintype.card X * B) * ‖q - q'‖ := fun q q' => by
    rw [fsm_ham_eq_lag_argmin M x m q', fsm_ham_eq_lag M (fsm_argmin_spec M x m q)]
    have h1 := fsm_argmin_spec M x m q (fsm_argmin M x m q')
    have h2 := fsm_lag_sub M x m (fsm_argmin M x m q') q q'
    have h3 := fsm_abs_sum_mul_le (d := q - q') (hB (fsm_argmin M x m q'))
    simp only [Pi.sub_apply] at h3
    linarith [le_abs_self (∑ y, M.Q x m (fsm_argmin M x m q') y * (q y - q' y))]
  refine abs_le.2 ⟨?_, key q q'⟩
  have := key q' q
  rw [norm_sub_rev] at this
  linarith

/-- Rates continuous in time along the flow are uniformly bounded on `[0, T]`. -/
theorem fsm_exists_rate_bound [Finite V] (M : fsm_Model X V) {mbar : ℝ → X → ℝ} {T : ℝ}
    (hQc : ∀ x v y, ContinuousOn (fun t => M.Q x (mbar t) v y) (Icc 0 T)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ x v y, |M.Q x (mbar t) v y| ≤ B := by
  have := Fintype.ofFinite V
  choose C hC using fun p : X × V × X =>
    isCompact_Icc.exists_bound_of_continuousOn (hQc p.1 p.2.1 p.2.2)
  refine ⟨∑ p, max (C p) 0, Finset.sum_nonneg fun p _ => le_max_right _ _,
    fun t ht x v y => ?_⟩
  calc |M.Q x (mbar t) v y| ≤ max (C (x, v, y)) 0 := (hC (x, v, y) t ht).trans (le_max_left _ _)
    _ ≤ ∑ p, max (C p) 0 :=
      Finset.single_le_sum (f := fun p => max (C p) 0) (fun p _ => le_max_right _ _)
        (Finset.mem_univ (x, v, y))

/-- The HJB field is Lipschitz, uniformly on `[0, T]`. -/
theorem fsm_hjbField_lipschitz [Finite V] [Nonempty V] (M : fsm_Model X V)
    {mbar : ℝ → X → ℝ} {T : ℝ}
    (hQc : ∀ x v y, ContinuousOn (fun t => M.Q x (mbar t) v y) (Icc 0 T)) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzWith K (fsm_hjbField M mbar t) := by
  obtain ⟨B, hB0, hB⟩ := fsm_exists_rate_bound M hQc
  have hC : 0 ≤ (Fintype.card X : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
  refine ⟨⟨Fintype.card X * B, hC⟩, fun t ht => ?_⟩
  refine LipschitzWith.of_dist_le_mul fun q q' => ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).2 fun x => ?_
  simp only [fsm_hjbField, Pi.sub_apply, Real.norm_eq_abs]
  rw [show -fsm_ham M x (mbar t) q - -fsm_ham M x (mbar t) q' =
    -(fsm_ham M x (mbar t) q - fsm_ham M x (mbar t) q') by ring, abs_neg]
  exact fsm_ham_lipschitz M (hB t ht x) q q'

/-- The HJB field is continuous in time when the data are continuous along the flow. -/
theorem fsm_hjbField_continuousOn [Finite V] [Nonempty V] (M : fsm_Model X V)
    {mbar : ℝ → X → ℝ} {T : ℝ}
    (hQc : ∀ x v y, ContinuousOn (fun t => M.Q x (mbar t) v y) (Icc 0 T))
    (hfc : ∀ x v, ContinuousOn (fun t => M.f x (mbar t) v) (Icc 0 T)) (q : X → ℝ) :
    ContinuousOn (fun t => fsm_hjbField M mbar t q) (Icc 0 T) := by
  have := Fintype.ofFinite V
  refine continuousOn_pi.2 fun x => ?_
  simp only [fsm_hjbField, fsm_ham_eq_inf']
  refine ContinuousOn.neg (ContinuousOn.finset_inf'_apply _ fun v _ => ?_)
  simp only [fsm_lag]
  exact (hfc x v).add (continuousOn_finsetSum _ fun y _ => (hQc x v y).mul continuousOn_const)

/-- **Existence for the HJB equation** (3.9), finite-state, finite action set: for data
continuous in time along the flow `m̄`, the backward problem `−u̇ = H(x, m̄(t), u)`,
`u(T) = h(·, m̄(T))` has a solution on `[0, T]`. -/
theorem fsm_hjb_exists [Finite V] [Nonempty V] (M : fsm_Model X V) {mbar : ℝ → X → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hQc : ∀ x v y, ContinuousOn (fun t => M.Q x (mbar t) v y) (Icc 0 T))
    (hfc : ∀ x v, ContinuousOn (fun t => M.f x (mbar t) v) (Icc 0 T)) :
    ∃ u : ℝ → X → ℝ, (∀ x, u T x = M.h x (mbar T)) ∧ fsm_IsSol (fsm_hjbField M mbar) T u := by
  obtain ⟨K, hK⟩ := fsm_hjbField_lipschitz M hQc
  obtain ⟨u, huT, hu⟩ := fsm_ode_exists_backward hT (fsm_hjbField_continuousOn M hQc hfc) hK
    (fun x => M.h x (mbar T))
  exact ⟨u, fun x => by rw [huT], hu⟩

/-- **Uniqueness for the HJB equation** (finite action set). -/
theorem fsm_hjb_unique [Finite V] [Nonempty V] (M : fsm_Model X V) {mbar : ℝ → X → ℝ} {T : ℝ}
    (hQc : ∀ x v y, ContinuousOn (fun t => M.Q x (mbar t) v y) (Icc 0 T)) {u u' : ℝ → X → ℝ}
    (hu : fsm_IsSol (fsm_hjbField M mbar) T u) (hu' : fsm_IsSol (fsm_hjbField M mbar) T u')
    (hT : u T = u' T) : EqOn u u' (Icc 0 T) := by
  obtain ⟨K, hK⟩ := fsm_hjbField_lipschitz M hQc
  exact fsm_ode_unique_backward hK hu hu' hT

/-- **HJB in feedback form** (finite action set): there are a solution `u` and a feedback
`v̂(t, x) = argmin_v L(x, m̄(t), v, u(t))` with `−u̇ = L(x, m̄, v̂, u)` and `v̂` minimising. -/
theorem fsm_hjb_exists_feedback [Finite V] [Nonempty V] (M : fsm_Model X V)
    {mbar : ℝ → X → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hQc : ∀ x v y, ContinuousOn (fun t => M.Q x (mbar t) v y) (Icc 0 T))
    (hfc : ∀ x v, ContinuousOn (fun t => M.f x (mbar t) v) (Icc 0 T)) :
    ∃ (u : ℝ → X → ℝ) (vhat : ℝ → X → V), (∀ x, u T x = M.h x (mbar T)) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt u (fun x => -fsm_lag M x (mbar t) (vhat t x) (u t))
        (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, ∀ x v,
        fsm_lag M x (mbar t) (vhat t x) (u t) ≤ fsm_lag M x (mbar t) v (u t) := by
  obtain ⟨u, huT, hu⟩ := fsm_hjb_exists M hT hQc hfc
  refine ⟨u, fun t x => fsm_argmin M x (mbar t) (u t), huT, fun t ht => ?_,
    fun t _ x v => fsm_argmin_spec M x (mbar t) (u t) v⟩
  have h := hu t ht
  have heq : fsm_hjbField M mbar t (u t) =
      fun x => -fsm_lag M x (mbar t) (fsm_argmin M x (mbar t) (u t)) (u t) :=
    funext fun x => by rw [fsm_hjbField, fsm_ham_eq_lag_argmin]
  rw [heq] at h
  exact h

/-- The derivative of `⟨p(t), u(t)⟩` along a law `p` of `v` and an HJB solution `u` in
feedback form: `⟨p A_v, u⟩ − ∑_x p_x L(x, m̄, v̂, u)`. -/
theorem fsm_hasDerivWithinAt_pairing (M : fsm_Model X V) {mbar u p : ℝ → X → ℝ}
    {vhat v : ℝ → X → V} {T t : ℝ}
    (hu : HasDerivWithinAt u (fun x => -fsm_lag M x (mbar t) (vhat t x) (u t)) (Icc 0 T) t)
    (hp : HasDerivWithinAt p (fsm_fpField (fsm_genPath M mbar v) t (p t)) (Icc 0 T) t) :
    HasDerivWithinAt (fun s => p s ⬝ᵥ u s)
      (∑ x, p t x * (fsm_lag M x (mbar t) (v t x) (u t) - M.f x (mbar t) (v t x)
        - fsm_lag M x (mbar t) (vhat t x) (u t))) (Icc 0 T) t := by
  convert fsm_hasDerivWithinAt_dot hp hu using 1
  rw [fsm_fpField, ← Matrix.dotProduct_mulVec]
  simp only [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [fsm_lag, fsm_genPath, fsm_gen, mulVec, dotProduct, Matrix.of_apply]
  ring

/-- **Verification theorem, inequality** (finite-state (3.10), p. 12): if `u` solves the HJB
equation against the flow `m̄` with a minimising feedback `v̂`, then every feedback `v` with a
nonnegative law `p` and integrable running cost has cost at least `⟨p(0), u(0)⟩`. -/
theorem fsm_verification (M : fsm_Model X V) {T : ℝ} (hT : 0 ≤ T) {mbar u : ℝ → X → ℝ}
    {vhat : ℝ → X → V}
    (hu : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt u (fun x => -fsm_lag M x (mbar t) (vhat t x) (u t)) (Icc 0 T) t)
    (hmin : ∀ t ∈ Icc 0 T, ∀ x v,
      fsm_lag M x (mbar t) (vhat t x) (u t) ≤ fsm_lag M x (mbar t) v (u t))
    (huT : ∀ x, u T x = M.h x (mbar T)) {v : ℝ → X → V} {p : ℝ → X → ℝ}
    (hp : fsm_IsSol (fsm_fpField (fsm_genPath M mbar v)) T p)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ p t x)
    (hint : IntervalIntegrable (fsm_runCost M mbar v p) volume 0 T) :
    p 0 ⬝ᵥ u 0 ≤ fsm_cost M T mbar v p := by
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => -(p s ⬝ᵥ u s))
      (-∑ x, p t x * (fsm_lag M x (mbar t) (v t x) (u t) - M.f x (mbar t) (v t x)
        - fsm_lag M x (mbar t) (vhat t x) (u t))) (Icc 0 T) t := fun t ht =>
    (fsm_hasDerivWithinAt_pairing M (hu t ht) (hp t ht)).neg
  have hle := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (φ := fsm_runCost M mbar v p) hT
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ⟨ht.1.le, ht.2⟩))
    (by rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact hint.1)
    (fun t ht => by
      have htI := Ioo_subset_Icc_self ht
      rw [fsm_runCost, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have := mul_le_mul_of_nonneg_left (hmin t htI x (v t x)) (hpos t htI x)
      nlinarith)
  have hTsum : p T ⬝ᵥ u T = ∑ x, p T x * M.h x (mbar T) := by
    simp only [dotProduct, huT]
  rw [fsm_cost, ← hTsum]
  linarith

/-- **Verification theorem, equality** (finite-state (3.10), p. 12): for the minimising
feedback `v̂` and its law `p̂`, the cost equals `⟨p̂(0), u(0)⟩`. -/
theorem fsm_verification_eq (M : fsm_Model X V) {T : ℝ} (hT : 0 ≤ T) {mbar u : ℝ → X → ℝ}
    {vhat : ℝ → X → V}
    (hu : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt u (fun x => -fsm_lag M x (mbar t) (vhat t x) (u t)) (Icc 0 T) t)
    (huT : ∀ x, u T x = M.h x (mbar T)) {p : ℝ → X → ℝ}
    (hp : fsm_IsSol (fsm_fpField (fsm_genPath M mbar vhat)) T p)
    (hint : IntervalIntegrable (fsm_runCost M mbar vhat p) volume 0 T) :
    fsm_cost M T mbar vhat p = p 0 ⬝ᵥ u 0 := by
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => -(p s ⬝ᵥ u s))
      (fsm_runCost M mbar vhat p t) (Icc 0 T) t := fun t ht => by
    have h := (fsm_hasDerivWithinAt_pairing M (hu t ht) (hp t ht)).neg
    convert h using 1
    simp only [fsm_runCost, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have heq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ⟨ht.1.le, ht.2⟩)) hint
  have hTsum : p T ⬝ᵥ u T = ∑ x, p T x * M.h x (mbar T) := by
    simp only [dotProduct, huT]
  rw [fsm_cost, heq, ← hTsum]
  ring

/-- BFY, (3.10), p. 12 [level (a)]: finite-state form: if `u` solves the HJB equation (3.9)
against `m̄` with minimising feedback `v̂` whose law `p̂` (from `m₀`) has integrable running cost,
then `J(v̂, m̄) = ⟨m₀, u(0)⟩ ≤ J(v, m̄)` for every feedback `v` with a law from `m₀` and
integrable running cost. -/
theorem eq_3_10 (M : fsm_Model X V) {T : ℝ} (hT : 0 ≤ T) {m₀ : X → ℝ} {mbar u : ℝ → X → ℝ}
    {vhat : ℝ → X → V}
    (hu : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt u (fun x => -fsm_lag M x (mbar t) (vhat t x) (u t)) (Icc 0 T) t)
    (hmin : ∀ t ∈ Icc 0 T, ∀ x v,
      fsm_lag M x (mbar t) (vhat t x) (u t) ≤ fsm_lag M x (mbar t) v (u t))
    (huT : ∀ x, u T x = M.h x (mbar T)) {phat : ℝ → X → ℝ}
    (hphat : fsm_IsLaw M T m₀ mbar vhat phat)
    (hint : IntervalIntegrable (fsm_runCost M mbar vhat phat) volume 0 T) :
    fsm_cost M T mbar vhat phat = m₀ ⬝ᵥ u 0 ∧
      ∀ (v : ℝ → X → V) (p : ℝ → X → ℝ), fsm_IsLaw M T m₀ mbar v p →
        IntervalIntegrable (fsm_runCost M mbar v p) volume 0 T →
        fsm_cost M T mbar vhat phat ≤ fsm_cost M T mbar v p := by
  have heq := fsm_verification_eq M hT hu huT hphat.2.1 hint
  rw [hphat.1] at heq
  refine ⟨heq, fun v p hp hpint => ?_⟩
  have := fsm_verification M hT hu hmin huT hp.2.1 hp.2.2 hpint
  rw [hp.1] at this
  rw [heq]
  exact this

end BFY.FiniteStateMFG

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Mean field type control: adjoint equation, Gâteaux derivative, first-order condition

Tool project beyond the text of Bensoussan, Frehse and Yam (2013), Sections 4.1–4.2,
pp. 15–20, in the finite-state setting with a scalar action `v ∈ ℝ`. The first variations in `m`
of (4.1) are given as functions: `∂Q(x, m, v)(y)/∂m(ξ)` (`DmQ x m v y ξ`), `∂f(x, m, v)/∂m(ξ)`
(`Dmf x m v ξ`), `∂h(x, m)/∂m(ξ)` (`Dmh x m ξ`), and the control derivatives `∂Q/∂v` (`DvQ`),
`∂f/∂v` (`Dvf`).

* **The linearised Fokker–Planck equation (4.4)** (`fsm_IsLinFP`):
  `m̃̇ = m̃ (A + K) + r`, `m̃(0) = 0`, where `A = A_{v̂}(m)` is the generator, the kernel
  `K(ξ, y) = ∑_x m_x ∂Q(x, m, v̂)(y)/∂m(ξ)` carries the `∂g/∂m` term (`fsm_mKernel`) and
  `r_y = ∑_x m_x ∂Q(x, m, v̂)(y)/∂v · ṽ_x` the `∂g/∂v` term (`fsm_vForcing`).
* **The adjoint equation (4.6)**: `−u̇ = (A + K)u + c`, `u(T) = h + ∫ ∂h/∂m · m`, with
  `c_x = f(x, m, v̂) + ∑_ξ ∂f(ξ, m, v̂)/∂m(x) m_ξ` (`fsm_adjCost`, `fsm_adjTerminal`): the
  generator transposed against `K` is the `Du·∂g/∂m` term of (4.6).
* **(4.5) through the adjoint** (`eq_4_5`): the Gâteaux expression (4.5) (`fsm_gateaux`) equals
  `∫₀ᵀ ∑_x m_x (∂f/∂v + ∑_y ∂Q/∂v(y) u_y) ṽ_x dt`, by the duality identity.
* **First-order condition (4.7)** (`eq_4_7`): if that expression vanishes in every continuous
  direction `ṽ`, then `m_x(t) ∂L/∂v(x, m(t), v̂, u(t)) = 0` for all `t, x`: the fundamental lemma of
  the calculus of variations, weighted by `m`.
* **Envelope properties** (3.8), (4.10), (4.11) (`fsm_envelope`, `eq_4_10`, `fsm_envelope_q`): at
  a minimiser, directional derivatives of `H` equal those of `L` with `v̂` frozen; in `q` this is
  `D_q H = G`.
* **Cost representation (4.15)** for mean field type control (`eq_4_15`).
* **The cost-difference ("spike") identity of p. 20** (`fsm_cost_difference`), in a regrouped form
  valid for every competing feedback `v̄`: `J(v̄, m̄) − J(v̂, m)` equals
  `∫ ∑ m̄ (L(m, v̄, u) − L(m, v̂, u))` plus terms in `m̄ − m` and `L(m̄, ·) − L(m, ·)`.

The differentiability of `θ ↦ m_{v̂ + θṽ}` and of `θ ↦ J(v̂ + θṽ)` (the passage (4.3) → (4.4),
(4.5)) is taken from the book as the definition of the Gâteaux expression; see
`docs/corrections.md`.
-/

namespace BFY.FiniteStateMFG

open Set Filter Topology Metric Matrix MeasureTheory
open scoped NNReal

open SargentStachurski.ContinuousTime

variable {X : Type*} [Fintype X]

/-- The kernel `K(ξ, y) = ∑_x m_x ∂Q(x, m, v̂(x))(y)/∂m(ξ)`: the `∂g/∂m` term of (4.4) and (4.6). -/
def fsm_mKernel (DmQ : X → (X → ℝ) → ℝ → X → X → ℝ) (m : X → ℝ) (vh : X → ℝ) :
    Matrix X X ℝ :=
  Matrix.of fun ξ y => ∑ x, m x * DmQ x m (vh x) y ξ

/-- The forcing `r_y = ∑_x m_x ∂Q(x, m, v̂(x))(y)/∂v · ṽ_x`: the `∂g/∂v` term of (4.4). -/
def fsm_vForcing (DvQ : X → (X → ℝ) → ℝ → X → ℝ) (m vh vt : X → ℝ) : X → ℝ :=
  fun y => ∑ x, m x * DvQ x m (vh x) y * vt x

/-- BFY, (4.4), p. 16 [level (a)]: finite-state form: `m̃` solves the linearised
Fokker–Planck equation `m̃̇_y = ∑_x m̃_x Q(x, m, v̂)(y) + ∑_x m_x (∑_ξ ∂Q(x)(y)/∂m(ξ) m̃_ξ +
∂Q(x)(y)/∂v ṽ_x)`, `m̃(0) = 0`. -/
def fsm_IsLinFP (M : fsm_Model X ℝ) (DmQ : X → (X → ℝ) → ℝ → X → X → ℝ)
    (DvQ : X → (X → ℝ) → ℝ → X → ℝ) (T : ℝ) (m : ℝ → X → ℝ) (vh vt mt : ℝ → X → ℝ) : Prop :=
  mt 0 = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt mt
    (mt t ᵥ* (fsm_gen M (m t) (vh t) + fsm_mKernel DmQ (m t) (vh t)) +
      fsm_vForcing DvQ (m t) (vh t) (vt t)) (Icc 0 T) t

/-- Exchanging the order of a double sum: `∑_x a_x ∑_ξ D(x, ξ) b_ξ = ∑_ξ b_ξ ∑_x D(x, ξ) a_x`. -/
theorem fsm_sum_swap (a b : X → ℝ) (D : X → X → ℝ) :
    ∑ x, a x * ∑ ξ, D x ξ * b ξ = ∑ ξ, b ξ * ∑ x, D x ξ * a x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun x _ => by ring

/-- The right side of (4.4) written out: it is the book's expression. -/
theorem fsm_linFP_apply (M : fsm_Model X ℝ) (DmQ : X → (X → ℝ) → ℝ → X → X → ℝ)
    (DvQ : X → (X → ℝ) → ℝ → X → ℝ) (m vh vt mt : X → ℝ) (y : X) :
    (mt ᵥ* (fsm_gen M m vh + fsm_mKernel DmQ m vh) + fsm_vForcing DvQ m vh vt) y =
      ∑ x, mt x * M.Q x m (vh x) y +
        ∑ x, m x * (∑ ξ, DmQ x m (vh x) y ξ * mt ξ + DvQ x m (vh x) y * vt x) := by
  have hK : ∑ x, mt x * ∑ i, m i * DmQ i m (vh i) y x =
      ∑ x, m x * ∑ ξ, DmQ x m (vh x) y ξ * mt ξ := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ξ _ => by ring
  have hv : ∑ x, m x * DvQ x m (vh x) y * vt x = ∑ x, m x * (DvQ x m (vh x) y * vt x) :=
    Finset.sum_congr rfl fun x _ => by ring
  simp only [Pi.add_apply, vecMul_add, fsm_vForcing, vecMul, dotProduct, fsm_gen, fsm_mKernel,
    Matrix.of_apply]
  rw [hK, hv]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- The cost term of the adjoint equation (4.6): `f(x, m, v̂) + ∑_ξ ∂f(ξ, m, v̂)/∂m(x) m_ξ`. -/
def fsm_adjCost (M : fsm_Model X ℝ) (Dmf : X → (X → ℝ) → ℝ → X → ℝ) (m vh : X → ℝ) : X → ℝ :=
  fun x => M.f x m (vh x) + ∑ ξ, Dmf ξ m (vh ξ) x * m ξ

/-- The terminal value of the adjoint equation (4.6): `h(x, m) + ∑_ξ ∂h(ξ, m)/∂m(x) m_ξ`. -/
def fsm_adjTerminal (M : fsm_Model X ℝ) (Dmh : X → (X → ℝ) → X → ℝ) (m : X → ℝ) : X → ℝ :=
  fun x => M.h x m + ∑ ξ, Dmh ξ m x * m ξ

/-- The right side of the adjoint equation (4.6) written out: `(A + K)u + c` is
`∑_y Q(x, m, v̂)(y) u_y + ∑_ξ m_ξ ∑_y ∂Q(ξ)(y)/∂m(x) u_y + f(x, m, v̂) + ∑_ξ ∂f(ξ)/∂m(x) m_ξ`. -/
theorem fsm_adjoint_apply (M : fsm_Model X ℝ) (DmQ : X → (X → ℝ) → ℝ → X → X → ℝ)
    (Dmf : X → (X → ℝ) → ℝ → X → ℝ) (m vh u : X → ℝ) (x : X) :
    ((fsm_gen M m vh + fsm_mKernel DmQ m vh) *ᵥ u + fsm_adjCost M Dmf m vh) x =
      ∑ y, M.Q x m (vh x) y * u y + ∑ ξ, m ξ * ∑ y, DmQ ξ m (vh ξ) y x * u y +
        M.f x m (vh x) + ∑ ξ, Dmf ξ m (vh ξ) x * m ξ := by
  simp only [Pi.add_apply, add_mulVec, mulVec, dotProduct, fsm_gen, fsm_mKernel, Matrix.of_apply,
    fsm_adjCost, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun y ξ => m ξ * DmQ ξ m (vh ξ) y x * u y)]
  simp only [mul_assoc]
  ring

/-- The running integrand of the Gâteaux expression (4.5). -/
def fsm_gateauxRun (M : fsm_Model X ℝ) (Dmf : X → (X → ℝ) → ℝ → X → ℝ)
    (Dvf : X → (X → ℝ) → ℝ → ℝ) (m vh vt mt : X → ℝ) : ℝ :=
  ∑ x, (m x * ∑ ξ, Dmf x m (vh x) ξ * mt ξ + M.f x m (vh x) * mt x + Dvf x m (vh x) * vt x * m x)

/-- BFY, (4.5), p. 16 [level (a)]: finite-state form: the Gâteaux expression
`∫₀ᵀ ∑_x [m_x ∑_ξ ∂f/∂m(ξ) m̃_ξ + f m̃_x + ∂f/∂v ṽ_x m_x] dt +
∑_x [h m̃_x(T) + m_x(T) ∑_ξ ∂h/∂m(ξ) m̃_ξ(T)]`. -/
noncomputable def fsm_gateaux (M : fsm_Model X ℝ) (Dmf : X → (X → ℝ) → ℝ → X → ℝ)
    (Dvf : X → (X → ℝ) → ℝ → ℝ) (Dmh : X → (X → ℝ) → X → ℝ) (T : ℝ)
    (m vh vt mt : ℝ → X → ℝ) : ℝ :=
  (∫ t in (0)..T, fsm_gateauxRun M Dmf Dvf (m t) (vh t) (vt t) (mt t)) +
    ∑ x, (M.h x (m T) * mt T x + m T x * ∑ ξ, Dmh x (m T) ξ * mt T ξ)

/-- The integrand `∑_x m_x (∂f/∂v + ∑_y ∂Q(y)/∂v u_y) ṽ_x` of the Gâteaux derivative. -/
def fsm_focRun (DvQ : X → (X → ℝ) → ℝ → X → ℝ) (Dvf : X → (X → ℝ) → ℝ → ℝ)
    (m vh vt u : X → ℝ) : ℝ :=
  ∑ x, m x * (Dvf x m (vh x) + ∑ y, DvQ x m (vh x) y * u y) * vt x

/-- BFY, (4.5) ⇒ (4.7), pp. 16–17 [level (a)]: finite-state form: if `m̃` solves the
linearised equation (4.4) and `u` the adjoint equation (4.6), the Gâteaux expression (4.5) equals
`∫₀ᵀ ∑_x m_x (∂f/∂v + ∑_y ∂Q(x)(y)/∂v u_y) ṽ_x dt`. -/
theorem eq_4_5 (M : fsm_Model X ℝ) (DmQ : X → (X → ℝ) → ℝ → X → X → ℝ)
    (DvQ : X → (X → ℝ) → ℝ → X → ℝ) (Dmf : X → (X → ℝ) → ℝ → X → ℝ)
    (Dvf : X → (X → ℝ) → ℝ → ℝ) (Dmh : X → (X → ℝ) → X → ℝ) {T : ℝ} (hT : 0 ≤ T)
    {m vh vt mt u : ℝ → X → ℝ} (hmt : fsm_IsLinFP M DmQ DvQ T m vh vt mt)
    (hu : fsm_IsSol (fsm_bwField (fun t => fsm_gen M (m t) (vh t) + fsm_mKernel DmQ (m t) (vh t))
      (fun t => fsm_adjCost M Dmf (m t) (vh t))) T u)
    (huT : u T = fsm_adjTerminal M Dmh (m T))
    (ha : IntervalIntegrable (fun t => fsm_gateauxRun M Dmf Dvf (m t) (vh t) (vt t) (mt t))
      volume 0 T)
    (hc : IntervalIntegrable (fun t => fsm_focRun DvQ Dvf (m t) (vh t) (vt t) (u t)) volume 0 T) :
    fsm_gateaux M Dmf Dvf Dmh T m vh vt mt =
      ∫ t in (0)..T, fsm_focRun DvQ Dvf (m t) (vh t) (vt t) (u t) := by
  -- pointwise identities
  have hP1 : ∀ t, fsm_gateauxRun M Dmf Dvf (m t) (vh t) (vt t) (mt t) =
      mt t ⬝ᵥ fsm_adjCost M Dmf (m t) (vh t) + ∑ x, Dvf x (m t) (vh t x) * vt t x * m t x := by
    intro t
    have hs := fsm_sum_swap (m t) (mt t) (fun x ξ => Dmf x (m t) (vh t x) ξ)
    have hf : ∑ x, M.f x (m t) (vh t x) * mt t x = ∑ x, mt t x * M.f x (m t) (vh t x) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [fsm_gateauxRun, fsm_adjCost, dotProduct, Finset.sum_add_distrib, mul_add]
    rw [hs, hf]
    ring
  have hP2 : ∀ t, fsm_vForcing DvQ (m t) (vh t) (vt t) ⬝ᵥ u t =
      ∑ x, m t x * vt t x * ∑ y, DvQ x (m t) (vh t x) y * u t y := by
    intro t
    simp only [fsm_vForcing, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hdiff : ∀ t, fsm_vForcing DvQ (m t) (vh t) (vt t) ⬝ᵥ u t -
      mt t ⬝ᵥ fsm_adjCost M Dmf (m t) (vh t) =
      fsm_focRun DvQ Dvf (m t) (vh t) (vt t) (u t) -
        fsm_gateauxRun M Dmf Dvf (m t) (vh t) (vt t) (mt t) := by
    intro t
    rw [hP1, hP2, fsm_focRun]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    have : ∀ x, m t x * (∑ y, DvQ x (m t) (vh t x) y * u t y) * vt t x =
        m t x * vt t x * ∑ y, DvQ x (m t) (vh t x) y * u t y := fun x => by ring
    simp only [this]
    have : ∀ x, m t x * Dvf x (m t) (vh t x) * vt t x =
        Dvf x (m t) (vh t x) * vt t x * m t x := fun x => by ring
    simp only [this]
    ring
  have hdual := fsm_duality hT hmt.2 hu (by
    simp only [hdiff]
    exact hc.sub ha)
  simp only [hdiff, hmt.1, zero_dotProduct, sub_zero] at hdual
  rw [intervalIntegral.integral_sub hc ha] at hdual
  -- the terminal term is `⟨m̃(T), u(T)⟩`
  have hterm : ∑ x, (M.h x (m T) * mt T x + m T x * ∑ ξ, Dmh x (m T) ξ * mt T ξ) =
      mt T ⬝ᵥ u T := by
    rw [huT]
    have hs := fsm_sum_swap (m T) (mt T) (fun x ξ => Dmh x (m T) ξ)
    have hh : ∑ x, M.h x (m T) * mt T x = ∑ x, mt T x * M.h x (m T) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [fsm_adjTerminal, dotProduct, Finset.sum_add_distrib, mul_add]
    rw [hs, hh, add_comm]
  rw [fsm_gateaux, hterm]
  linarith

/-- BFY, (4.7), p. 17 [level (a)]: finite-state form (the fundamental lemma of the calculus of
variations, weighted by `m`): if `∫₀ᵀ ∑_x m_x G_x ṽ_x dt = 0` for every continuous direction
`ṽ`, with `m` and `G` continuous, then `m_x(t) G_x(t) = 0` on `[0, T]`. With
`G = ∂f/∂v + ∑_y ∂Q(y)/∂v u_y = ∂L/∂v(x, m, v̂, u)`, which by `eq_4_5` is the Gâteaux
derivative, this is the first-order condition (4.7) wherever `m_x(t) > 0`. -/
theorem eq_4_7 {T : ℝ} (hT : 0 < T) {m G : ℝ → X → ℝ}
    (hm : ∀ x, ContinuousOn (m · x) (Icc 0 T)) (hG : ∀ x, ContinuousOn (G · x) (Icc 0 T))
    (hstat : ∀ vt : ℝ → X → ℝ, (∀ x, ContinuousOn (vt · x) (Icc 0 T)) →
      ∫ t in (0)..T, ∑ x, m t x * G t x * vt t x = 0) :
    ∀ t ∈ Icc 0 T, ∀ x, m t x * G t x = 0 := by
  have hmG : ∀ x, ContinuousOn (fun t => m t x * G t x) (Icc 0 T) := fun x => (hm x).mul (hG x)
  have h0 := hstat (fun t x => m t x * G t x) hmG
  intro t ht x
  by_contra hne
  have hpos : 0 < ∫ s in (0)..T, ∑ y, m s y * G s y * (m s y * G s y) := by
    refine intervalIntegral.integral_pos hT (continuousOn_finsetSum _ fun y _ =>
      (hmG y).mul (hmG y)) (fun s _ => Finset.sum_nonneg fun y _ => mul_self_nonneg _)
      ⟨t, ht, ?_⟩
    calc 0 < m t x * G t x * (m t x * G t x) := mul_self_pos.2 hne
      _ ≤ ∑ y, m t y * G t y * (m t y * G t y) :=
        Finset.single_le_sum (f := fun y => m t y * G t y * (m t y * G t y))
          (fun y _ => mul_self_nonneg _) (Finset.mem_univ x)
  linarith

/-- **Envelope theorem** (finite-dimensional, along a line): if `H ≤ L` everywhere with equality
at `0`, and both are differentiable at `0`, their derivatives agree. -/
theorem fsm_envelope {Hf Lf : ℝ → ℝ} {H' L' : ℝ} (hle : ∀ θ, Hf θ ≤ Lf θ) (heq : Hf 0 = Lf 0)
    (hH : HasDerivAt Hf H' 0) (hL : HasDerivAt Lf L' 0) : H' = L' := by
  have hmin : IsLocalMin (fun θ => Lf θ - Hf θ) 0 :=
    Filter.Eventually.of_forall fun θ => by simp only [heq, sub_self]; linarith [hle θ]
  have := hmin.hasDerivAt_eq_zero (hL.sub hH)
  linarith

/-- BFY, (4.10), p. 17 [level (a)]: finite-state form (finite action set): if `v̂` minimises
`L(ξ, m, ·, q)` and both `θ ↦ H(ξ, m + θm̃, q)` and `θ ↦ L(ξ, m + θm̃, v̂, q)` are
differentiable at `0`, their derivatives agree: `∂H/∂m · m̃ = (∂f/∂m + q·∂g/∂m) · m̃` at `v̂`. -/
theorem eq_4_10 {V : Type*} [Finite V] (M : fsm_Model X V) {ξ : X} {m mt q : X → ℝ} {vhat : V}
    (hmin : ∀ v, fsm_lag M ξ m vhat q ≤ fsm_lag M ξ m v q) {H' L' : ℝ}
    (hH : HasDerivAt (fun θ : ℝ => fsm_ham M ξ (m + θ • mt) q) H' 0)
    (hL : HasDerivAt (fun θ : ℝ => fsm_lag M ξ (m + θ • mt) vhat q) L' 0) : H' = L' := by
  refine fsm_envelope (fun θ => ciInf_le (Set.finite_range _).bddBelow vhat) ?_ hH hL
  simp only [zero_smul, add_zero]
  exact fsm_ham_eq_lag M hmin

/-- BFY, (3.8) and (4.11), pp. 12, 17 [level (a)]: finite-state form (finite action set): the
envelope property `D_q H(x, m, q) = G(x, m, q)`: if `v̂` minimises `L(x, m, ·, q)` and
`θ ↦ H(x, m, q + θq̃)` is differentiable at `0`, its derivative is
`∑_y Q(x, m, v̂)(y) q̃_y`. -/
theorem fsm_envelope_q {V : Type*} [Finite V] (M : fsm_Model X V) {x : X} {m q qt : X → ℝ}
    {vhat : V} (hmin : ∀ v, fsm_lag M x m vhat q ≤ fsm_lag M x m v q) {H' : ℝ}
    (hH : HasDerivAt (fun θ : ℝ => fsm_ham M x m (q + θ • qt)) H' 0) :
    H' = ∑ y, M.Q x m vhat y * qt y := by
  have hLf : (fun θ : ℝ => fsm_lag M x m vhat (q + θ • qt)) =
      fun θ => fsm_lag M x m vhat q + θ * ∑ y, M.Q x m vhat y * qt y := by
    funext θ
    simp only [fsm_lag, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    rw [add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hL : HasDerivAt (fun θ : ℝ => fsm_lag M x m vhat (q + θ • qt))
      (∑ y, M.Q x m vhat y * qt y) 0 := by
    rw [hLf]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∑ y, M.Q x m vhat y * qt y)).const_add
      (fsm_lag M x m vhat q)
  refine fsm_envelope (fun θ => ciInf_le (Set.finite_range _).bddBelow vhat) ?_ hH hL
  simp only [zero_smul, add_zero]
  exact fsm_ham_eq_lag M hmin

/-- BFY, (4.14)–(4.15), p. 19 [level (a)]: finite-state form: for a feedback `v` with
McKean–Vlasov law `p` (from `m₀`), and `u` solving the linear equation (4.14)
`−u̇ = A_v(p) u + f(·, p, v)`, `u(T) = h(·, p(T))`, the cost is `J(v, p) = ⟨m₀, u(0)⟩`. -/
theorem eq_4_15 {V : Type*} (M : fsm_Model X V) {T : ℝ} (hT : 0 ≤ T) {m₀ : X → ℝ}
    {v : ℝ → X → V} {p u : ℝ → X → ℝ} (hp : fsm_IsLaw M T m₀ p v p)
    (hu : fsm_IsSol (fsm_bwField (fsm_genPath M p v) fun t x => M.f x (p t) (v t x)) T u)
    (huT : ∀ x, u T x = M.h x (p T))
    (hint : IntervalIntegrable (fsm_runCost M p v p) volume 0 T) :
    fsm_cost M T p v p = m₀ ⬝ᵥ u 0 := by
  have h := fsm_cost_eq_initial hT hp.2.1 hu (funext huT) hint
  rw [← hp.1, ← h]
  rfl

/-- BFY, p. 20 [level (a)]: the cost-difference (spike) identity, finite-state, regrouped:
let `m` be the McKean–Vlasov law of `v̂` and `m̄` that of any feedback `v̄` (both from `m₀`), and
let `u` solve `−u̇ = L(x, m, v̂, u) + Φ`, `u(T) = h(·, m(T)) + Ψ` (for the MFTC adjoint system
(4.12), `Φ = ∫ ∂H/∂m · m` and `Ψ = ∫ ∂h/∂m · m(T)`). Then
`J(v̄, m̄) − J(v̂, m) = ∫₀ᵀ [∑ m̄ (L(m, v̄, u) − L(m, v̂, u)) + ∑ m̄ (L(m̄, v̄, u) − L(m, v̄, u))
− ∑ (m̄ − m) Φ] dt + ∑ m̄(T) h(m̄(T)) − ∑ m(T) h(m(T)) − ⟨m̄(T) − m(T), u(T)⟩`. -/
theorem fsm_cost_difference {V : Type*} (M : fsm_Model X V) {T : ℝ} (hT : 0 ≤ T)
    {m₀ : X → ℝ} {vh vb : ℝ → X → V} {m mb u Φ : ℝ → X → ℝ}
    (hm : fsm_IsLaw M T m₀ m vh m) (hmb : fsm_IsLaw M T m₀ mb vb mb)
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u
      (fun x => -(fsm_lag M x (m t) (vh t x) (u t) + Φ t x)) (Icc 0 T) t)
    (hint : IntervalIntegrable (fsm_runCost M m vh m) volume 0 T)
    (hintb : IntervalIntegrable (fsm_runCost M mb vb mb) volume 0 T)
    (hψ : IntervalIntegrable (fun t => ∑ x, mb t x *
        (fsm_lag M x (m t) (vb t x) (u t) - fsm_lag M x (m t) (vh t x) (u t)) +
      ∑ x, mb t x * (fsm_lag M x (mb t) (vb t x) (u t) - fsm_lag M x (m t) (vb t x) (u t)) -
      ∑ x, (mb t x - m t x) * Φ t x) volume 0 T) :
    fsm_cost M T mb vb mb - fsm_cost M T m vh m =
      (∫ t in (0)..T, (∑ x, mb t x *
          (fsm_lag M x (m t) (vb t x) (u t) - fsm_lag M x (m t) (vh t x) (u t)) +
        ∑ x, mb t x * (fsm_lag M x (mb t) (vb t x) (u t) - fsm_lag M x (m t) (vb t x) (u t)) -
        ∑ x, (mb t x - m t x) * Φ t x)) +
      (∑ x, mb T x * M.h x (mb T) - ∑ x, m T x * M.h x (m T) - (mb T - m T) ⬝ᵥ u T) := by
  set ψ : ℝ → ℝ := fun t => ∑ x, mb t x *
        (fsm_lag M x (m t) (vb t x) (u t) - fsm_lag M x (m t) (vh t x) (u t)) +
      ∑ x, mb t x * (fsm_lag M x (mb t) (vb t x) (u t) - fsm_lag M x (m t) (vb t x) (u t)) -
      ∑ x, (mb t x - m t x) * Φ t x with hψdef
  -- the derivative of `⟨m̄ − m, u⟩`
  set D : ℝ → ℝ := fun t => ψ t - fsm_runCost M mb vb mb t + fsm_runCost M m vh m t with hD
  have hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => (mb s - m s) ⬝ᵥ u s) (D t)
      (Icc 0 T) t := by
    intro t ht
    have h := fsm_hasDerivWithinAt_dot ((hmb.2.1 t ht).sub (hm.2.1 t ht)) (hu t ht)
    convert h using 1
    rw [sub_dotProduct, fsm_fpField, fsm_fpField, ← dotProduct_mulVec, ← dotProduct_mulVec]
    simp only [hD, hψdef, fsm_runCost, dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [fsm_lag, mulVec, dotProduct, fsm_genPath, fsm_gen, Matrix.of_apply]
    ring
  have hDi : IntervalIntegrable D volume 0 T := (hψ.sub hintb).add hint
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
    (fun t ht => (hderiv t ht).continuousWithinAt)
    (fun t ht => (hderiv t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ⟨ht.1.le, ht.2⟩)) hDi
  rw [hD, intervalIntegral.integral_add (hψ.sub hintb) hint,
    intervalIntegral.integral_sub hψ hintb, hm.1, hmb.1, sub_self, zero_dotProduct] at hftc
  simp only [fsm_cost]
  linarith

end BFY.FiniteStateMFG

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Stationary (discounted) finite-state mean field games

Tool project beyond the text of Bensoussan, Frehse and Yam (2013), Chapter 7, pp. 59–61, in the
finite-state setting: a stationary feedback `v : X → V` has the generator `L_v`, the
`α`-discounted occupation law `p_{v,α} = α ∫₀^∞ e^{−αt} m₀ e^{tL_v} dt` (7.8) and the value
`u_v = (αI − L_v)⁻¹ f_v` (the first equation of (7.1) for fixed `v`).

* **The resolvent law** `p = α m₀ (αI − L)⁻¹` (`fsm_resolventLaw`) is the unique solution of the
  second equation of (7.1), `p (αI − L) = α m₀` (`fsm_resolventLaw_spec`,
  `fsm_resolventLaw_unique`), and is a probability vector when `m₀` is
  (`fsm_resolventLaw_isDistribution`: the remark after (7.1)). Positivity of `(αI − L)⁻¹` is
  Sargent–Stachurski's Proposition 10.2.3 (`constant_discounting`).
* **Value identities** (7.9), (7.12), (7.13) (`eq_7_13`): `α ⟨m₀, u_v⟩ = ⟨p_{v,α}, f_v⟩`.
* **Discounted verification** (`fsm_stat_verification`): a solution of the stationary HJB
  equation `αu = min_v L(x, m, v, u)` with minimising feedback `v̂` is the value of `v̂`, and
  `v̂` minimises the cost (comparison principle for the M-matrix `αI − L_v`). The stationary HJB
  equation has a solution for a finite action set (`fsm_stat_hjb_exists`), from Sargent and
  Stachurski's Theorem 10.2.4 (`CTMDP.optimality`) with rewards `−f`.
* **Stationary MFG** (7.7)–(7.8) (`fsm_IsStatMFG`); the system (7.1) gives one (`eq_7_1`), and
  at equilibrium `αJ = ⟨m, f(·, m, v̂)⟩` (`eq_7_12`).
* **Existence by Kakutani** (`fsm_statMFG_exists`): given a continuous optimal stationary
  feedback selection, the correspondence `m ↦ {p ∈ Δ : p(αI − L(m)) = αm₀}` has nonempty convex
  values and a closed graph on the simplex, so it has a fixed point.
* **Lasry–Lions uniqueness, stationary** (`fsm_statLasryLions`).
* **Invariant laws** (the ergodic setting of Lasry–Lions mentioned in Section 7.1): every
  intensity matrix has an invariant probability vector (`fsm_exists_invariant`), by Brouwer's
  theorem applied to the stochastic matrix `I + L/c`.
-/

namespace BFY.FiniteStateMFG

open Set Filter Topology Metric Matrix
open scoped NNReal

open SargentStachurski.ContinuousTime

variable {X V : Type*} [Fintype X] [DecidableEq X]

/-- BFY, (7.8), p. 60 [level (a)]: finite-state form: the `α`-discounted occupation law
`p_{L,α} = α m₀ (αI − L)⁻¹`. -/
noncomputable def fsm_resolventLaw (L : Matrix X X ℝ) (α : ℝ) (m₀ : X → ℝ) : X → ℝ :=
  α • (m₀ ᵥ* (α • (1 : Matrix X X ℝ) - L)⁻¹)

/-- `αI − L` is invertible for an intensity matrix and `α > 0`. -/
theorem fsm_isUnit_det [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ}
    (hα : 0 < α) : IsUnit (α • (1 : Matrix X X ℝ) - L).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (constant_discounting hL hα 0).2.1

/-- BFY, (7.1), second equation, p. 59 [level (a)]: finite-state form: the resolvent law
solves `p (αI − L) = α m₀`, i.e. `−pL + αp = αm₀`. -/
theorem fsm_resolventLaw_spec [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ}
    (hα : 0 < α) (m₀ : X → ℝ) :
    fsm_resolventLaw L α m₀ ᵥ* (α • (1 : Matrix X X ℝ) - L) = α • m₀ := by
  rw [fsm_resolventLaw, smul_vecMul, vecMul_vecMul, nonsing_inv_mul _ (fsm_isUnit_det hL hα),
    vecMul_one]

/-- BFY, (7.8), p. 60 [level (a)]: finite-state form: the resolvent law is the
`α`-discounted occupation law, `p_y = α ∫₀^∞ e^{−αt} (m₀ e^{tL})_y dt`. The integral is
Sargent–Stachurski's lifetime value (Proposition 10.2.3). -/
theorem eq_7_8 [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ} (hα : 0 < α)
    (m₀ : X → ℝ) (y : X) :
    fsm_resolventLaw L α m₀ y =
      α * ∫ t in Ioi (0 : ℝ), Real.exp (-(t * α)) * (m₀ ᵥ* NormedSpace.exp (t • L)) y := by
  obtain ⟨hs, -, -, hlv, -, -⟩ := constant_discounting hL hα (Pi.single y 1)
  have hsneg : spectralBound (L - α • (1 : Matrix X X ℝ)) < 0 := by rw [hs]; linarith
  have hint := integrableOn_exp_mulVec hsneg (Pi.single y 1)
  have hcomp : ∀ x t, projCLM x (NormedSpace.exp (t • (L - α • (1 : Matrix X X ℝ))) *ᵥ
      Pi.single y 1) = Real.exp (-(t * α)) * NormedSpace.exp (t • L) x y := fun x t => by
    simp [projCLM, exp_smul_sub_smul_one]
  have hentry : ∀ x, (α • (1 : Matrix X X ℝ) - L)⁻¹ x y =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(t * α)) * NormedSpace.exp (t • L) x y := by
    intro x
    have h1 : (α • (1 : Matrix X X ℝ) - L)⁻¹ x y =
        ((α • (1 : Matrix X X ℝ) - L)⁻¹ *ᵥ Pi.single y 1) x := by
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [h1, ← hlv, lifetimeValue]
    have hc := (projCLM x).integral_comp_comm hint
    refine Eq.trans ?_ (hc.symm.trans
      (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => hcomp x t))
    rfl
  have hintx : ∀ x, MeasureTheory.IntegrableOn
      (fun t => Real.exp (-(t * α)) * NormedSpace.exp (t • L) x y) (Ioi 0) := fun x =>
    MeasureTheory.IntegrableOn.congr_fun ((projCLM x).integrable_comp hint)
      (fun t _ => hcomp x t) measurableSet_Ioi
  simp only [fsm_resolventLaw, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, hentry]
  congr 1
  simp only [← MeasureTheory.integral_const_mul]
  rw [← MeasureTheory.integral_finsetSum _ (fun x _ => (hintx x).const_mul (m₀ x))]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The resolvent law is the unique solution of `p (αI − L) = α m₀`. -/
theorem fsm_resolventLaw_unique [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ}
    (hα : 0 < α) {m₀ p : X → ℝ} (hp : p ᵥ* (α • (1 : Matrix X X ℝ) - L) = α • m₀) :
    p = fsm_resolventLaw L α m₀ := by
  have h := congrArg (fun w => w ᵥ* (α • (1 : Matrix X X ℝ) - L)⁻¹) hp
  simp only [vecMul_vecMul, mul_nonsing_inv _ (fsm_isUnit_det hL hα), vecMul_one] at h
  rw [h, fsm_resolventLaw, smul_vecMul]

/-- BFY, remark after (7.1), p. 59 [level (a)]: "when `m₀` is a probability, the solution `m` is
also a probability". -/
theorem fsm_resolventLaw_isDistribution [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L)
    {α : ℝ} (hα : 0 < α) {m₀ : X → ℝ} (hm₀ : IsDistribution m₀) :
    IsDistribution (fsm_resolventLaw L α m₀) := by
  have hinv := (constant_discounting hL hα 0).2.2.1
  refine ⟨fun y => ?_, ?_⟩
  · simp only [fsm_resolventLaw, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct]
    exact mul_nonneg hα.le (Finset.sum_nonneg fun x _ => mul_nonneg (hm₀.nonneg x) (hinv x y))
  · have h := congrArg (fun w => ∑ y, w y) (fsm_resolventLaw_spec hL hα m₀)
    have hsplit : ∀ p : X → ℝ,
        ∑ y, (p ᵥ* (α • (1 : Matrix X X ℝ) - L)) y = α * ∑ y, p y := fun p => by
      simp only [vecMul_sub, vecMul_smul, vecMul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, fsm_sum_vecMul_eq_zero hL, sub_zero, Finset.mul_sum]
    simp only [hsplit, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hm₀.sum_eq_one,
      mul_one] at h
    exact (mul_eq_left₀ hα.ne').1 h

/-- The value of a stationary feedback: `u = (αI − L)⁻¹ c`, the solution of `αu − Lu = c`
(the first equation of (7.1) with the feedback fixed). -/
noncomputable def fsm_statValue (L : Matrix X X ℝ) (α : ℝ) (c : X → ℝ) : X → ℝ :=
  (α • (1 : Matrix X X ℝ) - L)⁻¹ *ᵥ c

/-- The value solves `(αI − L)u = c`. -/
theorem fsm_statValue_spec [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ}
    (hα : 0 < α) (c : X → ℝ) : (α • (1 : Matrix X X ℝ) - L) *ᵥ fsm_statValue L α c = c := by
  rw [fsm_statValue, mulVec_mulVec, mul_nonsing_inv _ (fsm_isUnit_det hL hα), one_mulVec]

/-- **Comparison principle**: if `(αI − L)w ≤ c` then `w ≤ (αI − L)⁻¹ c`, since the inverse is
nonnegative. -/
theorem fsm_le_statValue [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) {α : ℝ}
    (hα : 0 < α) {w c : X → ℝ} (hw : ∀ x, ((α • (1 : Matrix X X ℝ) - L) *ᵥ w) x ≤ c x) :
    ∀ x, w x ≤ fsm_statValue L α c x := by
  have hinv := (constant_discounting hL hα 0).2.2.1
  have hw' : w = (α • (1 : Matrix X X ℝ) - L)⁻¹ *ᵥ ((α • (1 : Matrix X X ℝ) - L) *ᵥ w) := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (fsm_isUnit_det hL hα), one_mulVec]
  intro x
  rw [hw', fsm_statValue, ← sub_nonneg, ← Pi.sub_apply, ← mulVec_sub]
  simp only [mulVec, dotProduct, Pi.sub_apply]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (hinv x y) (sub_nonneg.2 (hw y))

/-- BFY, (7.9), (7.12), (7.13), pp. 60–61 [level (a)]: finite-state form:
`α ⟨m₀, u_v⟩ = ⟨p_{v,α}, c_v⟩`: `α J(v, m) = ∫ p_{v,α} f(·, m, v)`. -/
theorem eq_7_13 (L : Matrix X X ℝ) (α : ℝ) (m₀ c : X → ℝ) :
    α * (m₀ ⬝ᵥ fsm_statValue L α c) = fsm_resolventLaw L α m₀ ⬝ᵥ c := by
  rw [fsm_statValue, dotProduct_mulVec, fsm_resolventLaw, smul_dotProduct, smul_eq_mul]

/-- The stationary generator `L_v(x, y) = Q(x, m, v(x))(y)` and running cost `f(x, m, v(x))`;
the cost (7.6) of the stationary feedback `v` against `m`, `J(v, m) = ⟨m₀, u_v⟩` (which is
`E ∫₀^∞ e^{−αt} f dt`, cf. (7.9)). -/
noncomputable def fsm_statCost (M : fsm_Model X V) (α : ℝ) (m₀ m : X → ℝ) (v : X → V) : ℝ :=
  m₀ ⬝ᵥ fsm_statValue (fsm_gen M m v) α (fun x => M.f x m (v x))

/-- BFY, (7.9)–(7.10), p. 60 [level (a)]: discounted verification. If `u` solves the
stationary HJB equation `αu(x) = L(x, m, v̂(x), u) ≤ L(x, m, v, u)` for all `v`, then
`u = u_{v̂}`, `u ≤ u_v` for every stationary feedback `v`, and `J(v̂, m) ≤ J(v, m)` for every
nonnegative `m₀`. -/
theorem fsm_stat_verification [Nonempty X] (M : fsm_Model X V) {α : ℝ} (hα : 0 < α)
    {m u : X → ℝ} {vhat : X → V} (hu : ∀ x, α * u x = fsm_lag M x m (vhat x) u)
    (hmin : ∀ x w, fsm_lag M x m (vhat x) u ≤ fsm_lag M x m w u) :
    u = fsm_statValue (fsm_gen M m vhat) α (fun x => M.f x m (vhat x)) ∧
      (∀ v : X → V, ∀ x, u x ≤ fsm_statValue (fsm_gen M m v) α (fun x => M.f x m (v x)) x) ∧
      ∀ {m₀ : X → ℝ}, (∀ x, 0 ≤ m₀ x) → ∀ v,
        fsm_statCost M α m₀ m vhat ≤ fsm_statCost M α m₀ m v := by
  have hgen : ∀ (v : X → V) (x : X), ((α • (1 : Matrix X X ℝ) - fsm_gen M m v) *ᵥ u) x =
      α * u x - ∑ y, M.Q x m (v x) y * u y := fun v x => by
    simp [fsm_gen, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply]
  have hcomp : ∀ v : X → V, ∀ x,
      u x ≤ fsm_statValue (fsm_gen M m v) α (fun x => M.f x m (v x)) x := fun v =>
    fsm_le_statValue (fsm_gen_isIntensity M m v) hα fun x => by
      rw [hgen, hu x]
      have := hmin x (v x)
      simp only [fsm_lag] at this ⊢
      linarith
  have heq : u = fsm_statValue (fsm_gen M m vhat) α (fun x => M.f x m (vhat x)) := by
    have hsolve : (α • (1 : Matrix X X ℝ) - fsm_gen M m vhat) *ᵥ u =
        fun x => M.f x m (vhat x) := funext fun x => by
      rw [hgen, hu x, fsm_lag]
      ring
    rw [← hsolve, fsm_statValue, mulVec_mulVec,
      nonsing_inv_mul _ (fsm_isUnit_det (fsm_gen_isIntensity M m vhat) hα), one_mulVec]
  refine ⟨heq, hcomp, fun {m₀} hm₀ v => ?_⟩
  simp only [fsm_statCost, ← heq, dotProduct]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcomp v x) (hm₀ x)

omit [DecidableEq X] in
/-- **Existence for the stationary HJB equation** (finite action set): `αu = min_v L(x, m, v, u)`
has a solution with a minimising feedback, from Sargent and Stachurski's Theorem 10.2.4 with
rewards `−f`. -/
theorem fsm_stat_hjb_exists [Nonempty X] [Finite V] [Nonempty V] (M : fsm_Model X V)
    {α : ℝ} (hα : 0 < α) (m : X → ℝ) :
    ∃ (u : X → ℝ) (vhat : X → V), (∀ x, α * u x = fsm_lag M x m (vhat x) u) ∧
      ∀ x w, fsm_lag M x m (vhat x) u ≤ fsm_lag M x m w u := by
  classical
  have := Fintype.ofFinite V
  let C : CTMDP X V :=
    { Γ := fun _ => Finset.univ, Γ_nonempty := fun _ => Finset.univ_nonempty, δ := α,
      δ_pos := hα, r := fun x a => -M.f x m a, Q := fun x a y => M.Q x m a y,
      Q_nonneg := fun x a _ y hxy => M.rate_nonneg x m a y hxy,
      Q_sum := fun x a _ => M.rate_sum x m a }
  obtain ⟨vstar, -, hHJB, -⟩ := C.optimality
  have hhjb : C.IsHJB vstar := (hHJB vstar).2 rfl
  obtain ⟨σ, hσ⟩ := C.exists_greedy vstar
  have hflow : ∀ x a, C.flow vstar x a = -M.f x m a + ∑ y, vstar y * M.Q x m a y :=
    fun _ _ => rfl
  have hsup : ∀ x, α * vstar x = C.flow vstar x (σ.1 x) := fun x => by
    have h := hhjb x
    refine h.trans (le_antisymm (Finset.sup'_le _ _ fun a ha => hσ x a ha)
      (Finset.le_sup' _ (σ.2 x)))
  refine ⟨-vstar, σ.1, fun x => ?_, fun x w => ?_⟩
  · have h := hsup x
    rw [hflow] at h
    simp only [fsm_lag, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    simp only [mul_comm (M.Q x m _ _)] at h ⊢
    linarith
  · have h := hσ x w (Finset.mem_univ w)
    rw [hflow, hflow] at h
    simp only [fsm_lag, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    simp only [mul_comm (M.Q x m _ _)] at h ⊢
    linarith

/-- BFY, (7.7)–(7.8), p. 60 [level (a)]: finite-state form: `(v̂, m)` is a stationary mean
field game equilibrium: `m` is the `α`-discounted occupation law of `v̂` and `v̂` minimises the
discounted cost against `m` among stationary feedbacks. -/
def fsm_IsStatMFG (M : fsm_Model X V) (α : ℝ) (m₀ : X → ℝ) (vhat : X → V) (m : X → ℝ) :
    Prop :=
  m = fsm_resolventLaw (fsm_gen M m vhat) α m₀ ∧
    ∀ v, fsm_statCost M α m₀ m vhat ≤ fsm_statCost M α m₀ m v

/-- BFY, (7.1), p. 59 [level (a)]: finite-state form: a solution `(u, m)` of the stationary
HJB–FP system `αu = min_v L(x, m, v, u)` (attained at `v̂`), `m(αI − L_{v̂}) = αm₀`, gives a
stationary MFG equilibrium (for `m₀ ≥ 0`), with cost `⟨m₀, u⟩` (7.9). -/
theorem eq_7_1 [Nonempty X] (M : fsm_Model X V) {α : ℝ} (hα : 0 < α) {m₀ m u : X → ℝ}
    (hm₀ : ∀ x, 0 ≤ m₀ x) {vhat : X → V} (hu : ∀ x, α * u x = fsm_lag M x m (vhat x) u)
    (hmin : ∀ x w, fsm_lag M x m (vhat x) u ≤ fsm_lag M x m w u)
    (hm : m ᵥ* (α • (1 : Matrix X X ℝ) - fsm_gen M m vhat) = α • m₀) :
    fsm_IsStatMFG M α m₀ vhat m ∧ fsm_statCost M α m₀ m vhat = m₀ ⬝ᵥ u := by
  obtain ⟨heq, -, hle⟩ := fsm_stat_verification M hα hu hmin
  refine ⟨⟨fsm_resolventLaw_unique (fsm_gen_isIntensity M m vhat) hα hm, hle hm₀⟩, ?_⟩
  rw [fsm_statCost, ← heq]

/-- BFY, (7.12), p. 61 [level (a)]: at a stationary equilibrium,
`α J(v̂, m) = ⟨m, f(·, m, v̂)⟩`. -/
theorem eq_7_12 (M : fsm_Model X V) {α : ℝ} {m₀ m : X → ℝ} {vhat : X → V}
    (h : fsm_IsStatMFG M α m₀ vhat m) :
    α * fsm_statCost M α m₀ m vhat = m ⬝ᵥ fun x => M.f x m (vhat x) := by
  rw [fsm_statCost, eq_7_13]
  exact congrArg (· ⬝ᵥ _) h.1.symm

/-- BFY, Section 7.2, p. 61 [level (a)]: existence of a stationary MFG equilibrium by Kakutani. If a
stationary feedback `σ(m)` optimal against `m` is selected for every probability vector `m`, with
jump rates `m ↦ Q(x, m, σ(m)(x))(y)` continuous on the simplex, then a stationary MFG equilibrium
exists. The correspondence `m ↦ {p ∈ Δ : p(αI − L_{σ(m)}(m)) = αm₀}` has nonempty convex values
in the simplex and a closed graph. -/
theorem fsm_statMFG_exists [Nonempty X] (M : fsm_Model X V) {α : ℝ} (hα : 0 < α) {m₀ : X → ℝ}
    (hm₀ : IsDistribution m₀) (σ : (X → ℝ) → X → V)
    (hopt : ∀ m ∈ fsm_simplex, ∀ v, fsm_statCost M α m₀ m (σ m) ≤ fsm_statCost M α m₀ m v)
    (hcont : ∀ x y, ContinuousOn (fun m => M.Q x m (σ m x) y) fsm_simplex) :
    ∃ m ∈ fsm_simplex, fsm_IsStatMFG M α m₀ (σ m) m := by
  set F : (X → ℝ) → Set (X → ℝ) := fun m =>
    {p | p ∈ fsm_simplex ∧ p ᵥ* (α • (1 : Matrix X X ℝ) - fsm_gen M m (σ m)) = α • m₀} with hF
  have hlaw : ∀ m, fsm_resolventLaw (fsm_gen M m (σ m)) α m₀ ∈ F m := fun m =>
    ⟨fsm_resolventLaw_isDistribution (fsm_gen_isIntensity M m (σ m)) hα hm₀,
      fsm_resolventLaw_spec (fsm_gen_isIntensity M m (σ m)) hα m₀⟩
  have hconv : ∀ m ∈ fsm_simplex, Convex ℝ (F m) := fun m _ => by
    intro p hp q hq a b ha hb hab
    refine ⟨fsm_convex_simplex hp.1 hq.1 ha hb hab, ?_⟩
    rw [add_vecMul, smul_vecMul, smul_vecMul, hp.2, hq.2, smul_smul, smul_smul, ← add_smul,
      ← add_mul, hab, one_mul]
  -- the graph is closed
  have hgraph : IsClosed (DPExtensions.SetValuedFixedPoints.graphOn fsm_simplex F) := by
    have hK : IsClosed (fsm_simplex ×ˢ fsm_simplex : Set ((X → ℝ) × (X → ℝ))) :=
      fsm_isClosed_simplex.prod fsm_isClosed_simplex
    have hφ : ContinuousOn (fun q : (X → ℝ) × (X → ℝ) =>
        q.2 ᵥ* (α • (1 : Matrix X X ℝ) - fsm_gen M q.1 (σ q.1)))
        (fsm_simplex ×ˢ fsm_simplex) := by
      refine continuousOn_pi.2 fun y => ?_
      simp only [vecMul, dotProduct]
      refine continuousOn_finsetSum _ fun x _ => ?_
      refine ((continuous_apply x).comp continuous_snd).continuousOn.mul ?_
      simp only [Matrix.sub_apply, Matrix.smul_apply, fsm_gen, Matrix.of_apply]
      exact continuousOn_const.sub ((hcont x y).comp continuous_fst.continuousOn
        fun q hq => hq.1)
    have := hφ.preimage_isClosed_of_isClosed hK (isClosed_singleton (x := α • m₀))
    convert this using 1
    ext q
    simp only [DPExtensions.SetValuedFixedPoints.graphOn, hF, mem_inter_iff,
      mem_prod, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
  obtain ⟨m, hmK, hmF⟩ := DPExtensions.SetValuedFixedPoints.kakutani fsm_isCompact_simplex
    fsm_convex_simplex fsm_simplex_nonempty (fun m _ => ⟨_, hlaw m⟩) hconv
    (fun m _ p hp => hp.1) hgraph
  exact ⟨m, hmK, fsm_resolventLaw_unique (fsm_gen_isIntensity M m (σ m)) hα hmF.2,
    hopt m hmK⟩

/-- **Lasry–Lions uniqueness, stationary** [level (a)]: if the jump rates do not depend on `m`
and `f(x, m, v) = f₁(x, v) + f₀(x, m)` with `f₀` strictly monotone on the simplex, two stationary
MFG equilibria (from a probability vector `m₀`) have the same law. -/
theorem fsm_statLasryLions [Nonempty X] (M : fsm_Model X V)
    (hQ : ∀ x m m' v y, M.Q x m v y = M.Q x m' v y) {f₁ : X → V → ℝ}
    {f₀ : X → (X → ℝ) → ℝ} (hf : ∀ x m v, M.f x m v = f₁ x v + f₀ x m)
    (hf₀ : ∀ m ∈ fsm_simplex, ∀ m' ∈ fsm_simplex, m ≠ m' →
      0 < ∑ x, (m x - m' x) * (f₀ x m - f₀ x m'))
    {α : ℝ} (hα : 0 < α) {m₀ : X → ℝ} (hm₀ : IsDistribution m₀) {v₁ v₂ : X → V}
    {m₁ m₂ : X → ℝ} (h₁ : fsm_IsStatMFG M α m₀ v₁ m₁) (h₂ : fsm_IsStatMFG M α m₀ v₂ m₂) :
    m₁ = m₂ := by
  have hgen : ∀ m m' (v : X → V), fsm_gen M m v = fsm_gen M m' v := fun m m' v => by
    ext x y
    simp only [fsm_gen, Matrix.of_apply, hQ x m m']
  -- `α J(v, m̄) = ⟨p_v, f₁(v)⟩ + ⟨p_v, f₀(m̄)⟩` with the law `p_v` independent of `m̄`
  have hJ : ∀ (mb mv : X → ℝ) (v : X → V), α * fsm_statCost M α m₀ mb v =
      fsm_resolventLaw (fsm_gen M mv v) α m₀ ⬝ᵥ (fun x => f₁ x (v x)) +
        fsm_resolventLaw (fsm_gen M mv v) α m₀ ⬝ᵥ (fun x => f₀ x mb) := fun mb mv v => by
    rw [fsm_statCost, eq_7_13, hgen mb mv, ← dotProduct_add]
    congr 1
    funext x
    simp [hf]
  have hs₁ : m₁ ∈ fsm_simplex := by
    rw [h₁.1]; exact fsm_resolventLaw_isDistribution (fsm_gen_isIntensity M _ _) hα hm₀
  have hs₂ : m₂ ∈ fsm_simplex := by
    rw [h₂.1]; exact fsm_resolventLaw_isDistribution (fsm_gen_isIntensity M _ _) hα hm₀
  have hle₁ := mul_le_mul_of_nonneg_left (h₁.2 v₂) hα.le
  have hle₂ := mul_le_mul_of_nonneg_left (h₂.2 v₁) hα.le
  rw [hJ m₁ m₁ v₁, hJ m₁ m₂ v₂, ← h₁.1, ← h₂.1] at hle₁
  rw [hJ m₂ m₂ v₂, hJ m₂ m₁ v₁, ← h₁.1, ← h₂.1] at hle₂
  by_contra hne
  have hpos := hf₀ m₁ hs₁ m₂ hs₂ hne
  have hsplit : ∑ x, (m₁ x - m₂ x) * (f₀ x m₁ - f₀ x m₂) =
      (m₁ ⬝ᵥ fun x => f₀ x m₁) - (m₂ ⬝ᵥ fun x => f₀ x m₁) +
        ((m₂ ⬝ᵥ fun x => f₀ x m₂) - (m₁ ⬝ᵥ fun x => f₀ x m₂)) := by
    simp only [dotProduct, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  linarith

omit [DecidableEq X] in
/-- BFY, Section 7.1, p. 59 [level (a)]: invariant laws (the ergodic setting). Every intensity
matrix `L` has an invariant probability vector, `pL = 0`. -/
theorem fsm_exists_invariant [Nonempty X] {L : Matrix X X ℝ} (hL : IsIntensity L) :
    ∃ p ∈ fsm_simplex, p ᵥ* L = 0 := by
  classical
  set c : ℝ := 1 + ∑ x, |L x x| with hc
  have hc0 : 0 < c := by positivity
  have hdiag : ∀ x, |L x x| ≤ c := fun x => by
    have := Finset.single_le_sum (f := fun x => |L x x|) (fun x _ => abs_nonneg _)
      (Finset.mem_univ x)
    linarith
  set P : Matrix X X ℝ := 1 + c⁻¹ • L with hP
  have hPnn : ∀ x y, 0 ≤ P x y := fun x y => by
    simp only [hP, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have h1 : |c⁻¹ * L x x| ≤ 1 := by
        rw [abs_mul, abs_inv, abs_of_pos hc0, inv_mul_le_iff₀ hc0, mul_one]
        exact hdiag x
      linarith [neg_abs_le (c⁻¹ * L x x)]
    · simp only [hxy, ↓reduceIte, zero_add]
      exact mul_nonneg (inv_nonneg.2 hc0.le) (hL.1 x y hxy)
  have hmaps : MapsTo (fun p => p ᵥ* P) fsm_simplex fsm_simplex := fun p hp => by
    refine ⟨fun y => ?_, ?_⟩
    · simp only [vecMul, dotProduct]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (hp.nonneg x) (hPnn x y)
    · change ∑ y, (p ᵥ* (1 + c⁻¹ • L)) y = 1
      rw [vecMul_add, vecMul_one, vecMul_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, fsm_sum_vecMul_eq_zero hL, mul_zero, add_zero, hp.sum_eq_one]
  have hcont : ContinuousOn (fun p : X → ℝ => p ᵥ* P) fsm_simplex :=
    (Continuous.matrix_vecMul continuous_id continuous_const).continuousOn
  obtain ⟨p, hpK, hfix⟩ := DPExtensions.SetValuedFixedPoints.brouwer fsm_isCompact_simplex
    fsm_convex_simplex fsm_simplex_nonempty hcont hmaps
  refine ⟨p, hpK, ?_⟩
  have h := hfix
  rw [hP, vecMul_add, vecMul_one, vecMul_smul] at h
  have h2 : c⁻¹ • (p ᵥ* L) = 0 := by
    have := congrArg (fun w => w - p) h
    simpa using this
  exact (smul_eq_zero.1 h2).resolve_left (inv_ne_zero hc0.ne')

end BFY.FiniteStateMFG

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Instances: equilibria exist, and a two-state model

Tool project beyond the text of Bensoussan, Frehse and Yam (2013). The hypotheses of the
library are shown to be satisfiable.

* **Existence of an MFG equilibrium with uncontrolled dynamics** (`fsm_mfg_exists_uncontrolled`):
  if the jump rates depend neither on `m` nor on the action (finite action set, running cost
  continuous in `m`), then an MFG equilibrium (2.7)–(2.8) exists for every horizon. The law is
  the forward flow `m₀ e^{tQ}`, the HJB equation against it has a solution, and the pointwise
  minimiser of `f(x, m̄(t), ·)` is an optimal feedback (`eq_3_11`).
* **A two-state model** (`fsm_twoState`): two states, two actions, switching at rate one, running
  cost `f(x, m, v) = [v = false] + m_x` (a congestion cost), no terminal cost. In it:
  an MFG equilibrium exists (`fsm_twoState_mfg_exists`) and is unique in its flow by
  Lasry–Lions (`fsm_twoState_mfg_unique`, using `fsm_twoState_strictMono`); the always-`true`
  feedback is an optimal mean field type control (`fsm_twoState_mftc`); the MFTC cost is at most
  the MFG cost (`fsm_twoState_mftc_le_mfg`); and a stationary MFG equilibrium exists by Kakutani
  (`fsm_twoState_statMFG_exists`).
-/

namespace BFY.FiniteStateMFG

open Set Filter Topology Metric Matrix MeasureTheory
open scoped NNReal

open SargentStachurski.ContinuousTime

variable {X V : Type*} [Fintype X]

/-- With jump rates independent of `m` and of the action, a law of one feedback against one
flow is a law of every feedback against every flow. -/
theorem fsm_IsLaw.of_uncontrolled (M : fsm_Model X V)
    (hQ : ∀ x m m' v v' y, M.Q x m v y = M.Q x m' v' y) {T : ℝ} {m₀ : X → ℝ}
    {mbar mbar' p : ℝ → X → ℝ} {v v' : ℝ → X → V} (hp : fsm_IsLaw M T m₀ mbar v p) :
    fsm_IsLaw M T m₀ mbar' v' p := by
  have hgen : fsm_genPath M mbar' v' = fsm_genPath M mbar v := by
    funext t
    ext x y
    simp only [fsm_genPath, fsm_gen, Matrix.of_apply, hQ x (mbar' t) (mbar t) (v' t x) (v t x)]
  exact ⟨hp.1, by rw [hgen]; exact hp.2.1, hp.2.2⟩

/-- **Existence of an MFG equilibrium with uncontrolled dynamics** [level (a)]: if the jump rates
depend neither on `m` nor on the action, the action set is finite and the running cost is
continuous in `m` on the simplex, then for every horizon `T ≥ 0` and initial law `m₀` an MFG
equilibrium (2.7)–(2.8) exists. -/
theorem fsm_mfg_exists_uncontrolled [Finite V] [Nonempty V] (M : fsm_Model X V)
    (hQ : ∀ x m m' v v' y, M.Q x m v y = M.Q x m' v' y)
    (hfc : ∀ x v, ContinuousOn (fun m => M.f x m v) fsm_simplex) {T : ℝ} (hT : 0 ≤ T)
    {m₀ : X → ℝ} (hm₀ : IsDistribution m₀) : ∃ vhat mbar, fsm_IsMFG M T m₀ vhat mbar := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hconst : ∀ (mb : ℝ → X → ℝ) (v : ℝ → X → V) x y,
      ContinuousOn (fun t => M.Q x (mb t) (v t x) y) (Icc 0 T) := fun mb v x y =>
    continuousOn_const.congr fun t _ => hQ x (mb t) 0 (v t x) v₀ y
  obtain ⟨p, hp, hpd⟩ := fsm_law_exists M hT hm₀ (mbar := fun _ => m₀)
    (v := fun _ _ => v₀) (hconst _ _)
  have hpc : ContinuousOn p (Icc 0 T) := hp.2.1.continuousOn
  have hfp : ∀ x v, ContinuousOn (fun t => M.f x (p t) v) (Icc 0 T) := fun x v =>
    (hfc x v).comp hpc fun t ht => hpd t ht
  -- the pointwise minimiser of the running cost
  set vhat : ℝ → X → V := fun t x =>
    Classical.choose (Finite.exists_min fun v => M.f x (p t) v) with hvhat
  have hvmin : ∀ t x v, M.f x (p t) (vhat t x) ≤ M.f x (p t) v := fun t x =>
    Classical.choose_spec (Finite.exists_min fun v => M.f x (p t) v)
  obtain ⟨u, huT, hu⟩ := fsm_hjb_exists M hT
    (fun x v y => continuousOn_const.congr fun t _ => hQ x (p t) 0 v v y) hfp
  have hlagmin : ∀ t x v, fsm_lag M x (p t) (vhat t x) (u t) ≤ fsm_lag M x (p t) v (u t) := by
    intro t x v
    simp only [fsm_lag]
    have : ∑ y, M.Q x (p t) (vhat t x) y * u t y = ∑ y, M.Q x (p t) v y * u t y :=
      Finset.sum_congr rfl fun y _ => by rw [hQ x (p t) (p t) (vhat t x) v y]
    rw [this]
    linarith [hvmin t x v]
  have hufb : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt u (fun x => -fsm_lag M x (p t) (vhat t x) (u t)) (Icc 0 T) t := by
    intro t ht
    have h := hu t ht
    have heq : fsm_hjbField M p t (u t) = fun x => -fsm_lag M x (p t) (vhat t x) (u t) :=
      funext fun x => by rw [fsm_hjbField, fsm_ham_eq_lag M (hlagmin t x)]
    rw [heq] at h
    exact h
  have hlaw : fsm_IsLaw M T m₀ p vhat p := fsm_IsLaw.of_uncontrolled M hQ hp
  have hrun : fsm_runCost M p vhat p =
      fun t => ∑ x, p t x * Finset.univ.inf' Finset.univ_nonempty (fun v => M.f x (p t) v) := by
    funext t
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    exact le_antisymm (Finset.le_inf' _ _ fun v _ => hvmin t x v)
      (Finset.inf'_le _ (Finset.mem_univ _))
  have hint : IntervalIntegrable (fsm_runCost M p vhat p) volume 0 T := by
    rw [hrun]
    refine ContinuousOn.intervalIntegrable_of_Icc hT (continuousOn_finsetSum _ fun x _ => ?_)
    exact ((continuous_apply x).comp_continuousOn hpc).mul
      (ContinuousOn.finset_inf'_apply _ fun v _ => hfp x v)
  exact ⟨vhat, p, (eq_3_11 M hT hufb (fun t _ => hlagmin t) huT hlaw hint).1⟩

/-- **The two-state model**: states `Fin 2`, actions `Bool`, switching at rate one whatever the
action, running cost `f(x, m, v) = [v = false] + m_x` (an effort cost and a congestion cost),
no terminal cost. -/
def fsm_twoState : fsm_Model (Fin 2) Bool where
  Q x _ _ y := if x = y then -1 else 1
  f x m v := (if v then 0 else 1) + m x
  h _ _ := 0
  rate_nonneg x _ _ y hxy := by simp [hxy]
  rate_sum x _ _ := by fin_cases x <;> simp [Fin.sum_univ_two]

/-- The two-state congestion cost `f₀(x, m) = m_x` is strictly monotone:
`∑_x (m_x − m'_x)(m_x − m'_x) > 0` for `m ≠ m'`. -/
theorem fsm_twoState_strictMono :
    ∀ m ∈ (fsm_simplex : Set (Fin 2 → ℝ)), ∀ m' ∈ (fsm_simplex : Set (Fin 2 → ℝ)), m ≠ m' →
      0 < ∑ x, (m x - m' x) * ((fun x (m : Fin 2 → ℝ) => m x) x m -
        (fun x (m : Fin 2 → ℝ) => m x) x m') := by
  intro m _ m' _ hne
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  have hx' : 0 < (m x - m' x) * (m x - m' x) := mul_self_pos.2 (sub_ne_zero.2 hx)
  calc 0 < (m x - m' x) * (m x - m' x) := hx'
    _ ≤ ∑ y, (m y - m' y) * (m y - m' y) :=
      Finset.single_le_sum (f := fun y => (m y - m' y) * (m y - m' y))
        (fun y _ => mul_self_nonneg _) (Finset.mem_univ x)

/-- The two-state model has uncontrolled, `m`-independent jump rates. -/
theorem fsm_twoState_rates (x : Fin 2) (m m' : Fin 2 → ℝ) (v v' : Bool) (y : Fin 2) :
    fsm_twoState.Q x m v y = fsm_twoState.Q x m' v' y := rfl

/-- The two-state running cost is separable, `f = f₁(v) + m_x`. -/
theorem fsm_twoState_sep (x : Fin 2) (m : Fin 2 → ℝ) (v : Bool) :
    fsm_twoState.f x m v = (fun (_ : Fin 2) (v : Bool) => if v then (0 : ℝ) else 1) x v +
      (fun x (m : Fin 2 → ℝ) => m x) x m := rfl

/-- **An MFG equilibrium exists in the two-state model**, for every horizon and initial law. -/
theorem fsm_twoState_mfg_exists {T : ℝ} (hT : 0 ≤ T) {m₀ : Fin 2 → ℝ}
    (hm₀ : IsDistribution m₀) : ∃ vhat mbar, fsm_IsMFG fsm_twoState T m₀ vhat mbar :=
  fsm_mfg_exists_uncontrolled fsm_twoState fsm_twoState_rates
    (fun x _ => (continuous_const.add (continuous_apply x)).continuousOn) hT hm₀

/-- **Lasry–Lions in the two-state model**: all MFG equilibria have the same flow. -/
theorem fsm_twoState_mfg_unique {T : ℝ} {m₀ : Fin 2 → ℝ} (hm₀ : IsDistribution m₀)
    {v₁ v₂ : ℝ → Fin 2 → Bool} {m₁ m₂ : ℝ → Fin 2 → ℝ}
    (h₁ : fsm_IsMFG fsm_twoState T m₀ v₁ m₁) (h₂ : fsm_IsMFG fsm_twoState T m₀ v₂ m₂) :
    EqOn m₁ m₂ (Icc 0 T) :=
  fsm_lasryLions fsm_twoState (fun x m m' v y => fsm_twoState_rates x m m' v v y)
    fsm_twoState_sep (fun x => (continuous_apply x).continuousOn) fsm_twoState_strictMono
    (fun _ _ _ _ => by simp [fsm_twoState]) hm₀ h₁ h₂

/-- **An optimal mean field type control in the two-state model**: the always-`true` feedback
(no effort cost) with its law. -/
theorem fsm_twoState_mftc {T : ℝ} (hT : 0 ≤ T) {m₀ : Fin 2 → ℝ} (hm₀ : IsDistribution m₀) :
    ∃ mw, fsm_IsMFTC fsm_twoState T m₀ (fun _ _ => true) mw := by
  have hconst : ∀ (mb : ℝ → Fin 2 → ℝ) (v : ℝ → Fin 2 → Bool) x y,
      ContinuousOn (fun t => fsm_twoState.Q x (mb t) (v t x) y) (Icc 0 T) := fun _ _ _ _ =>
    continuousOn_const
  obtain ⟨p, hp, hpd⟩ := fsm_law_exists fsm_twoState hT hm₀ (mbar := fun _ => m₀)
    (v := fun _ _ => true) (hconst _ _)
  have hlaw : fsm_IsLaw fsm_twoState T m₀ p (fun _ _ => true) p :=
    fsm_IsLaw.of_uncontrolled fsm_twoState fsm_twoState_rates hp
  have hpc : ContinuousOn p (Icc 0 T) := hp.2.1.continuousOn
  have hint : IntervalIntegrable (fsm_runCost fsm_twoState p (fun _ _ => true) p) volume 0 T := by
    refine ContinuousOn.intervalIntegrable_of_Icc hT (continuousOn_finsetSum _ fun x _ => ?_)
    have hx : ContinuousOn (fun t => p t x) (Icc 0 T) := (continuous_apply x).comp_continuousOn hpc
    simp only [fsm_twoState, ↓reduceIte, zero_add]
    exact hx.mul hx
  refine ⟨p, hlaw, hint, fun v p' hp' hint' => ?_⟩
  -- every feedback has the same law
  have heq : EqOn p' p (Icc 0 T) :=
    fsm_law_unique fsm_twoState (hconst _ _) hp' (fsm_IsLaw.of_uncontrolled fsm_twoState
      fsm_twoState_rates hp)
  have hle : ∫ t in (0)..T, fsm_runCost fsm_twoState p (fun _ _ => true) p t ≤
      ∫ t in (0)..T, fsm_runCost fsm_twoState p' v p' t := by
    refine intervalIntegral.integral_mono_on hT hint hint' fun t ht => ?_
    simp only [fsm_runCost, heq ht]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp.2.2 t ht x)
    simp only [fsm_twoState, ↓reduceIte, zero_add]
    cases v t x <;> simp
  simp only [fsm_cost]
  have hT' : fsm_twoState.h = fun _ _ => (0 : ℝ) := rfl
  simp only [hT', mul_zero, Finset.sum_const_zero, add_zero]
  exact hle

/-- **MFTC cost ≤ MFG cost in the two-state model** (`fsm_mftc_le_mfg` applied). -/
theorem fsm_twoState_mftc_le_mfg {T : ℝ} (hT : 0 ≤ T) {m₀ : Fin 2 → ℝ}
    (hm₀ : IsDistribution m₀) : ∃ mw vhat mbar, fsm_IsMFG fsm_twoState T m₀ vhat mbar ∧
      fsm_cost fsm_twoState T mw (fun _ _ => true) mw ≤ fsm_cost fsm_twoState T mbar vhat mbar := by
  obtain ⟨mw, hw⟩ := fsm_twoState_mftc hT hm₀
  obtain ⟨vhat, mbar, hv⟩ := fsm_twoState_mfg_exists hT hm₀
  exact ⟨mw, vhat, mbar, hv, fsm_mftc_le_mfg fsm_twoState hw hv⟩

/-- **A stationary MFG equilibrium exists in the two-state model**, by Kakutani
(`fsm_statMFG_exists`): the always-`true` feedback is optimal against every law. -/
theorem fsm_twoState_statMFG_exists {α : ℝ} (hα : 0 < α) {m₀ : Fin 2 → ℝ}
    (hm₀ : IsDistribution m₀) :
    ∃ m ∈ fsm_simplex, fsm_IsStatMFG fsm_twoState α m₀ (fun _ => true) m := by
  have hopt : ∀ m ∈ (fsm_simplex : Set (Fin 2 → ℝ)), ∀ v : Fin 2 → Bool,
      fsm_statCost fsm_twoState α m₀ m (fun _ => true) ≤ fsm_statCost fsm_twoState α m₀ m v := by
    intro m _ v
    have hgen : fsm_gen fsm_twoState m v = fsm_gen fsm_twoState m (fun _ => true) := by
      ext x y; rfl
    have hL := fsm_gen_isIntensity fsm_twoState m (fun _ => true)
    have hcmp := fsm_le_statValue hL hα (w := fsm_statValue (fsm_gen fsm_twoState m
      (fun _ => true)) α fun x => fsm_twoState.f x m true) (c := fun x => fsm_twoState.f x m (v x))
      (fun x => by
        rw [fsm_statValue_spec hL hα]
        simp only [fsm_twoState]
        cases v x <;> simp)
    simp only [fsm_statCost, hgen, dotProduct]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcmp x) (hm₀.nonneg x)
  exact fsm_statMFG_exists fsm_twoState hα hm₀ (fun _ _ => true) hopt
    (fun _ _ => continuousOn_const)

end BFY.FiniteStateMFG

set_option linter.style.longLine false
#print axioms BFY.FiniteStateMFG.fsm_IsSol
#print axioms BFY.FiniteStateMFG.fsm_clamp
#print axioms BFY.FiniteStateMFG.fsm_clamp_lipschitz
#print axioms BFY.FiniteStateMFG.fsm_norm_clamp_le
#print axioms BFY.FiniteStateMFG.fsm_norm_clamp_le_norm
#print axioms BFY.FiniteStateMFG.fsm_clamp_eq
#print axioms BFY.FiniteStateMFG.fsm_hasDerivWithinAt_Ici
#print axioms BFY.FiniteStateMFG.fsm_hasDerivWithinAt_Iic
#print axioms BFY.FiniteStateMFG.fsm_IsSol.continuousOn
#print axioms BFY.FiniteStateMFG.fsm_ode_exists
#print axioms BFY.FiniteStateMFG.fsm_ode_unique
#print axioms BFY.FiniteStateMFG.fsm_ode_unique_backward
#print axioms BFY.FiniteStateMFG.fsm_hasDerivWithinAt_reverse
#print axioms BFY.FiniteStateMFG.fsm_ode_exists_backward
#print axioms BFY.FiniteStateMFG.fsm_nonneg_of_deriv
#print axioms BFY.FiniteStateMFG.fsm_simplex
#print axioms BFY.FiniteStateMFG.fsm_convex_simplex
#print axioms BFY.FiniteStateMFG.fsm_isClosed_simplex
#print axioms BFY.FiniteStateMFG.fsm_isCompact_simplex
#print axioms BFY.FiniteStateMFG.fsm_le_one_of_mem_simplex
#print axioms BFY.FiniteStateMFG.fsm_simplex_nonempty
#print axioms BFY.FiniteStateMFG.fsm_sum_vecMul_eq_zero
#print axioms BFY.FiniteStateMFG.fsm_norm_vecMul_le
#print axioms BFY.FiniteStateMFG.fsm_norm_mulVec_le
#print axioms BFY.FiniteStateMFG.fsm_exists_entry_bound
#print axioms BFY.FiniteStateMFG.fsm_fpField
#print axioms BFY.FiniteStateMFG.fsm_fpField_lipschitz
#print axioms BFY.FiniteStateMFG.fsm_fpField_continuousOn
#print axioms BFY.FiniteStateMFG.fsm_fp_exists
#print axioms BFY.FiniteStateMFG.fsm_fp_unique
#print axioms BFY.FiniteStateMFG.fsm_hasDerivWithinAt_sum
#print axioms BFY.FiniteStateMFG.fsm_const_of_deriv_zero
#print axioms BFY.FiniteStateMFG.fsm_fp_sum
#print axioms BFY.FiniteStateMFG.fsm_pos
#print axioms BFY.FiniteStateMFG.fsm_pos_lipschitz
#print axioms BFY.FiniteStateMFG.fsm_fp_nonneg
#print axioms BFY.FiniteStateMFG.fsm_fp_isDistribution
#print axioms BFY.FiniteStateMFG.fsm_fp_const_isSol
#print axioms BFY.FiniteStateMFG.fsm_fp_const
#print axioms BFY.FiniteStateMFG.fsm_bwField
#print axioms BFY.FiniteStateMFG.fsm_bwField_lipschitz
#print axioms BFY.FiniteStateMFG.fsm_bwField_continuousOn
#print axioms BFY.FiniteStateMFG.fsm_bw_exists
#print axioms BFY.FiniteStateMFG.fsm_bw_unique
#print axioms BFY.FiniteStateMFG.fsm_hasDerivWithinAt_dot
#print axioms BFY.FiniteStateMFG.fsm_duality_deriv
#print axioms BFY.FiniteStateMFG.fsm_duality
#print axioms BFY.FiniteStateMFG.fsm_cost_eq_initial
#print axioms BFY.FiniteStateMFG.fsm_Model
#print axioms BFY.FiniteStateMFG.fsm_Model.mk
#print axioms BFY.FiniteStateMFG.fsm_Model.Q
#print axioms BFY.FiniteStateMFG.fsm_Model.f
#print axioms BFY.FiniteStateMFG.fsm_Model.h
#print axioms BFY.FiniteStateMFG.fsm_Model.rate_nonneg
#print axioms BFY.FiniteStateMFG.fsm_Model.rate_sum
#print axioms BFY.FiniteStateMFG.fsm_gen
#print axioms BFY.FiniteStateMFG.fsm_gen_isIntensity
#print axioms BFY.FiniteStateMFG.fsm_genPath
#print axioms BFY.FiniteStateMFG.fsm_lag
#print axioms BFY.FiniteStateMFG.fsm_ham
#print axioms BFY.FiniteStateMFG.fsm_ham_eq_lag
#print axioms BFY.FiniteStateMFG.fsm_lag_sub
#print axioms BFY.FiniteStateMFG.fsm_argmin
#print axioms BFY.FiniteStateMFG.fsm_argmin_spec
#print axioms BFY.FiniteStateMFG.fsm_ham_eq_lag_argmin
#print axioms BFY.FiniteStateMFG.fsm_ham_eq_inf'
#print axioms BFY.FiniteStateMFG.fsm_runCost
#print axioms BFY.FiniteStateMFG.fsm_cost
#print axioms BFY.FiniteStateMFG.fsm_IsLaw
#print axioms BFY.FiniteStateMFG.fsm_law_exists
#print axioms BFY.FiniteStateMFG.fsm_law_unique
#print axioms BFY.FiniteStateMFG.fsm_hjbField
#print axioms BFY.FiniteStateMFG.fsm_abs_sum_mul_le
#print axioms BFY.FiniteStateMFG.fsm_ham_lipschitz
#print axioms BFY.FiniteStateMFG.fsm_exists_rate_bound
#print axioms BFY.FiniteStateMFG.fsm_hjbField_lipschitz
#print axioms BFY.FiniteStateMFG.fsm_hjbField_continuousOn
#print axioms BFY.FiniteStateMFG.fsm_hjb_exists
#print axioms BFY.FiniteStateMFG.fsm_hjb_unique
#print axioms BFY.FiniteStateMFG.fsm_hjb_exists_feedback
#print axioms BFY.FiniteStateMFG.fsm_hasDerivWithinAt_pairing
#print axioms BFY.FiniteStateMFG.fsm_verification
#print axioms BFY.FiniteStateMFG.fsm_verification_eq
#print axioms BFY.FiniteStateMFG.eq_3_10
#print axioms BFY.FiniteStateMFG.fsm_IsMFG
#print axioms BFY.FiniteStateMFG.fsm_IsMFTC
#print axioms BFY.FiniteStateMFG.fsm_mftc_le_mfg
#print axioms BFY.FiniteStateMFG.eq_3_11
#print axioms BFY.FiniteStateMFG.fsm_mfgMap
#print axioms BFY.FiniteStateMFG.fsm_isMFG_iff_mem_mfgMap
#print axioms BFY.FiniteStateMFG.fsm_IsLaw.isDistribution
#print axioms BFY.FiniteStateMFG.fsm_IsLaw.of_rates_indep
#print axioms BFY.FiniteStateMFG.fsm_runCost_sep
#print axioms BFY.FiniteStateMFG.fsm_lasryLions
#print axioms BFY.FiniteStateMFG.fsm_lasryLions_value
#print axioms BFY.FiniteStateMFG.fsm_mKernel
#print axioms BFY.FiniteStateMFG.fsm_vForcing
#print axioms BFY.FiniteStateMFG.fsm_IsLinFP
#print axioms BFY.FiniteStateMFG.fsm_sum_swap
#print axioms BFY.FiniteStateMFG.fsm_linFP_apply
#print axioms BFY.FiniteStateMFG.fsm_adjCost
#print axioms BFY.FiniteStateMFG.fsm_adjTerminal
#print axioms BFY.FiniteStateMFG.fsm_adjoint_apply
#print axioms BFY.FiniteStateMFG.fsm_gateauxRun
#print axioms BFY.FiniteStateMFG.fsm_gateaux
#print axioms BFY.FiniteStateMFG.fsm_focRun
#print axioms BFY.FiniteStateMFG.eq_4_5
#print axioms BFY.FiniteStateMFG.eq_4_7
#print axioms BFY.FiniteStateMFG.fsm_envelope
#print axioms BFY.FiniteStateMFG.eq_4_10
#print axioms BFY.FiniteStateMFG.fsm_envelope_q
#print axioms BFY.FiniteStateMFG.eq_4_15
#print axioms BFY.FiniteStateMFG.fsm_cost_difference
#print axioms BFY.FiniteStateMFG.fsm_resolventLaw
#print axioms BFY.FiniteStateMFG.fsm_isUnit_det
#print axioms BFY.FiniteStateMFG.fsm_resolventLaw_spec
#print axioms BFY.FiniteStateMFG.eq_7_8
#print axioms BFY.FiniteStateMFG.fsm_resolventLaw_unique
#print axioms BFY.FiniteStateMFG.fsm_resolventLaw_isDistribution
#print axioms BFY.FiniteStateMFG.fsm_statValue
#print axioms BFY.FiniteStateMFG.fsm_statValue_spec
#print axioms BFY.FiniteStateMFG.fsm_le_statValue
#print axioms BFY.FiniteStateMFG.eq_7_13
#print axioms BFY.FiniteStateMFG.fsm_statCost
#print axioms BFY.FiniteStateMFG.fsm_stat_verification
#print axioms BFY.FiniteStateMFG.fsm_stat_hjb_exists
#print axioms BFY.FiniteStateMFG.fsm_IsStatMFG
#print axioms BFY.FiniteStateMFG.eq_7_1
#print axioms BFY.FiniteStateMFG.eq_7_12
#print axioms BFY.FiniteStateMFG.fsm_statMFG_exists
#print axioms BFY.FiniteStateMFG.fsm_statLasryLions
#print axioms BFY.FiniteStateMFG.fsm_exists_invariant
#print axioms BFY.FiniteStateMFG.fsm_IsLaw.of_uncontrolled
#print axioms BFY.FiniteStateMFG.fsm_mfg_exists_uncontrolled
#print axioms BFY.FiniteStateMFG.fsm_twoState
#print axioms BFY.FiniteStateMFG.fsm_twoState_strictMono
#print axioms BFY.FiniteStateMFG.fsm_twoState_rates
#print axioms BFY.FiniteStateMFG.fsm_twoState_sep
#print axioms BFY.FiniteStateMFG.fsm_twoState_mfg_exists
#print axioms BFY.FiniteStateMFG.fsm_twoState_mfg_unique
#print axioms BFY.FiniteStateMFG.fsm_twoState_mftc
#print axioms BFY.FiniteStateMFG.fsm_twoState_mftc_le_mfg
#print axioms BFY.FiniteStateMFG.fsm_twoState_statMFG_exists
