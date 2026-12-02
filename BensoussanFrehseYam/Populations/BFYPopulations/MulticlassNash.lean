/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYNashApproximation.EpsNash
import Mathlib.Probability.Independence.Integration

/-!
# The approximate Nash equilibrium for multiclass agents (BFY §8.2, pp. 68–72)

Bensoussan, Frehse and Yam (2013), Chapter 8, Section 8.2, (8.6)–(8.18), pp. 68–72, at level (a)
in the discrete-time setting of `BFY.NashApproximation` (departure: the diffusions (8.6), (8.9),
(8.12), (8.15)–(8.17) on `ℝⁿ` are replaced by recursions on a normed space `E`, as in Chapter 5).

**The multiclass model** (`pop_mcModel`): each class `k` has its own initial state, transition and
running cost (a `na_DTModel` per class); the terminal cost and the interaction kernel `K` (the
aggregate `(N − 1)⁻¹ Σ_{j ≠ i} K(xʲ)` through which the empirical measure of the others enters,
p. 39) are common. A player's block is `(class, own randomness)` and a policy is a class-indexed
family of class policies (each player knows his class and uses the local feedback of his class,
(8.8)). The single-agent trajectories and costs of the combined model are those of the player's
class (`pop_mc_traj`, `pop_mc_Jsingle`), and the Chapter 5 hypotheses for the classes give those
of the combined model (`pop_mcHyp`, instance `pop_exHyp_mc`).

**The ε-Nash theorem with classes drawn from `π`** (`pop_epsNash_randomClass`,
`pop_epsNash_classwise`): if each player's class is drawn with law `π`, independently across
players and of his own randomness, then (8.1) holds almost surely by the strong law of large
numbers (`BFY.Populations.pop_freq81_ae`), all players are exchangeable, and Chapter 5's
theorem applies: if every class policy `ĉ_k` is optimal for its class against a consistent
aggregate path `ā`, which is the mixture
`ā_t = Σ_k π_k E K(x̂_k(t))` of the class means, (8.5), then all using `ĉ` is a
`6BΓ/√(N − 1)`-Nash equilibrium, uniformly over the deviations, the multiclass (8.14)–(8.18). The
decomposition by class uses independence of the class and the noise (`pop_integral_class`).

For **deterministic** classes (the book's setting) the aggregate of the others has a
deterministic error `(N − 1)⁻¹ Σ_{j ≠ i} c_{αʲ} − Σ_k π_k c_k`, which is `O(1/√N)` only under a rate
in (8.1) (`BFY.Populations.pop_others_rate`, `pop_ceAlpha_not_rate` in `MulticlassLLN`).
-/

namespace BFY.Populations

open MeasureTheory ProbabilityTheory
open BFY.NashApproximation

/-- BFY, (8.6)–(8.7), pp. 68–69 [level (a)]: the discrete-time multiclass model. A block is
`(k, w)` (class `k`, own randomness `w`); a policy `c` is a class-indexed family of class policies;
class `k` moves and pays as in its own model `M k`; the terminal cost `term` and the interaction
kernel `Kf` are common. -/
def pop_mcModel {K W E Pol : Type*} (M : K → na_DTModel W E Pol) (term : E → ℝ → ℝ)
    (Kf : E → ℝ) : na_DTModel (K × W) E (K → Pol) where
  x0 p := (M p.1).x0 p.2
  step c t p x a := (M p.1).step (c p.1) t p.2 x a
  cost c t p x a := (M p.1).cost (c p.1) t p.2 x a
  term := term
  K := Kf

/-- BFY, (8.9), p. 69 [level (a)]: the single-agent trajectory in the multiclass model is the
trajectory of the agent's class under his class policy. -/
theorem pop_mc_traj {K W E Pol : Type*} (M : K → na_DTModel W E Pol) (term : E → ℝ → ℝ)
    (Kf : E → ℝ) (c : K → Pol) (abar : ℕ → ℝ) (p : K × W) (t : ℕ) :
    na_traj (pop_mcModel M term Kf) c abar p t = na_traj (M p.1) (c p.1) abar p.2 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (M p.1).step (c p.1) t p.2 (na_traj (pop_mcModel M term Kf) c abar p t) (abar t) = _
    rw [ih]
    rfl

/-- BFY, (8.10), p. 69 [level (a)]: the single-agent cost in the multiclass model is the cost of
the agent's class under his class policy. -/
theorem pop_mc_Jsingle {K W E Pol : Type*} (M : K → na_DTModel W E Pol) (term : E → ℝ → ℝ)
    (Kf : E → ℝ) (hterm : ∀ k, (M k).term = term) (c : K → Pol) (abar : ℕ → ℝ) (T : ℕ)
    (p : K × W) :
    na_Jsingle (pop_mcModel M term Kf) c abar T p = na_Jsingle (M p.1) (c p.1) abar T p.2 := by
  simp only [na_Jsingle, pop_mc_traj, hterm]
  rfl

variable {K W E Pol : Type*} [Finite K] [MeasurableSpace K] [DiscreteMeasurableSpace K]
  [MeasurableSpace W] [NormedAddCommGroup E] [MeasurableSpace E]

/-- BFY, §8.2, p. 69 [level (a)]: **the standing hypotheses pass to the multiclass model.** If
every class model satisfies the Chapter 5 hypotheses `na_DTHyp` with common constants for its
admissible policies, and the terminal costs and kernels are the common `term`, `Kf`, then the
multiclass model satisfies them for the class-indexed families of admissible policies. -/
theorem pop_mcHyp [Nonempty K] (M : K → na_DTModel W E Pol) (adm : K → Set Pol)
    (term : E → ℝ → ℝ) (Kf : E → ℝ) {Lx La Lf Lh LK B Mc : ℝ}
    (H : ∀ k, na_DTHyp (M k) (adm k) Lx La Lf Lh LK B Mc) (hterm : ∀ k, (M k).term = term)
    (hK : ∀ k, (M k).K = Kf) :
    na_DTHyp (pop_mcModel M term Kf) (Set.univ.pi adm) Lx La Lf Lh LK B Mc := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have H0 := H k₀
  have hmap : Measurable fun p : (K × W) × E × ℝ => (p.1.1, (p.1.2, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  refine ⟨H0.Lx_nonneg, H0.La_nonneg, H0.Lf_nonneg, H0.Lh_nonneg, H0.LK_nonneg, H0.B_nonneg,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc t p x x' a a'
    exact (H p.1).step_lip (c p.1) (hc p.1 (Set.mem_univ _)) t p.2 x x' a a'
  · intro c hc t p x x' a a'
    exact (H p.1).cost_lip (c p.1) (hc p.1 (Set.mem_univ _)) t p.2 x x' a a'
  · intro x x' a a'
    have h := H0.term_lip x x' a a'
    rw [hterm k₀] at h
    exact h
  · intro x x'
    have h := H0.K_lip x x'
    rw [hK k₀] at h
    exact h
  · intro x
    have h := H0.K_bdd x
    rw [hK k₀] at h
    exact h
  · intro c hc t p x a
    exact (H p.1).cost_bdd (c p.1) (hc p.1 (Set.mem_univ _)) t p.2 x a
  · intro x a
    have h := H0.term_bdd x a
    rw [hterm k₀] at h
    exact h
  · exact measurable_from_prod_countable_right fun k => (H k).x0_meas
  · intro c hc t
    have hF : Measurable fun q : K × (W × E × ℝ) =>
        (M q.1).step (c q.1) t q.2.1 q.2.2.1 q.2.2.2 :=
      measurable_from_prod_countable_right fun k =>
        (H k).step_meas (c k) (hc k (Set.mem_univ _)) t
    exact hF.comp hmap
  · intro c hc t
    have hF : Measurable fun q : K × (W × E × ℝ) =>
        (M q.1).cost (c q.1) t q.2.1 q.2.2.1 q.2.2.2 :=
      measurable_from_prod_countable_right fun k =>
        (H k).cost_meas (c k) (hc k (Set.mem_univ _)) t
    exact hF.comp hmap
  · have h := H0.term_meas
    rw [hterm k₀] at h
    exact h
  · have h := H0.K_meas
    rw [hK k₀] at h
    exact h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable [BorelSpace E] [SecondCountableTopology E]

/-- BFY, (8.14), (8.18), pp. 70–72 [level (a)]: **the multiclass approximate Nash equilibrium,
classes drawn from `π`** (combined form). If the players' blocks `(classʲ, ωʲ)` are independent,
the aggregate path `ā` is consistent for the class policies `ĉ` and `ĉ` is optimal for the single
agent (in the combined form, with his class random), then all players using `ĉ` is a
`6BΓ/√(N − 1)`-Nash equilibrium of the `N`-player multiclass game among the class-indexed families
of admissible policies, with `Γ` independent of `N` and of the deviation. -/
theorem pop_epsNash_randomClass [IsProbabilityMeasure P] [Nonempty K] (M : K → na_DTModel W E Pol)
    (adm : K → Set Pol) (term : E → ℝ → ℝ) (Kf : E → ℝ) {Lx La Lf Lh LK B Mc : ℝ}
    (H : ∀ k, na_DTHyp (M k) (adm k) Lx La Lf Lh LK B Mc) (hterm : ∀ k, (M k).term = term)
    (hK : ∀ k, (M k).K = Kf) {N : ℕ} (hN : 2 ≤ N) (chat : K → Pol) (hchat : ∀ k, chat k ∈ adm k)
    (abar : ℕ → ℝ) (Wf : Fin N → Ω → K × W) (hW : ∀ j, Measurable (Wf j))
    (hind : iIndepFun Wf P)
    (hcons : ∀ j t, ∫ ω, Kf (na_traj (M (Wf j ω).1) (chat (Wf j ω).1) abar (Wf j ω).2 t) ∂P =
      abar t) (T : ℕ)
    (hopt : ∀ i, ∀ c ∈ Set.univ.pi adm,
      ∫ ω, na_Jsingle (M (Wf i ω).1) (chat (Wf i ω).1) abar T (Wf i ω).2 ∂P ≤
        ∫ ω, na_Jsingle (M (Wf i ω).1) (c (Wf i ω).1) abar T (Wf i ω).2 ∂P) :
    na_IsEpsNash (fun prof i => ∫ ω, na_JN (pop_mcModel M term Kf) prof T i (fun j => Wf j ω) ∂P)
      (Set.univ.pi adm) (6 * B * na_Gamma Lx La Lf Lh LK 1 T / √((N : ℝ) - 1)) (fun _ => chat) := by
  refine na_epsNash_rate (pop_mcModel M term Kf) (Set.univ.pi adm)
    (pop_mcHyp M adm term Kf H hterm hK) hN chat (fun k _ => hchat k) abar Wf hW hind
    (fun j t => ?_) T (fun i c hc => ?_)
  · simp only [pop_mc_traj]
    exact hcons j t
  · simp only [pop_mc_Jsingle M term Kf hterm]
    exact hopt i c hc

/-- **Decomposition by class**: if the class `κ` (finite, discrete) and the own randomness `ξ` are
independent, then for `f` bounded and measurable in the second variable,
`E f(κ, ξ) = Σ_k P(κ = k) E f(k, ξ)`. -/
theorem pop_integral_class [IsProbabilityMeasure P] {κ : Ω → K} {ξ : Ω → W}
    (hκ : Measurable κ) (hξ : Measurable ξ) (hind : IndepFun κ ξ P) (f : K × W → ℝ)
    (hf : ∀ k, Measurable fun w => f (k, w)) {C : ℝ} (hC : ∀ k w, |f (k, w)| ≤ C) :
    ∫ ω, f (κ ω, ξ ω) ∂P = ∑ᶠ k, P.real (κ ⁻¹' {k}) * ∫ ω, f (k, ξ ω) ∂P := by
  classical
  have := Fintype.ofFinite K
  rw [finsum_eq_sum_of_fintype]
  have hpt : (fun ω => f (κ ω, ξ ω)) =
      fun ω => ∑ k, (if κ ω = k then (1 : ℝ) else 0) * f (k, ξ ω) := by
    funext ω
    simp
  have hφ : ∀ k, Measurable fun a : K => if a = k then (1 : ℝ) else 0 := fun k =>
    Measurable.of_discrete
  have hterm : ∀ k, Integrable (fun ω => (if κ ω = k then (1 : ℝ) else 0) * f (k, ξ ω)) P := by
    intro k
    refine Integrable.of_bound (((hφ k).comp hκ).mul ((hf k).comp hξ)).aestronglyMeasurable C
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases h : κ ω = k
    · simp only [h, ↓reduceIte, abs_one, one_mul]
      exact hC k _
    · simp only [h, ↓reduceIte, abs_zero, zero_mul]
      exact (abs_nonneg _).trans (hC k (ξ ω))
  rw [hpt, integral_finsetSum _ fun k _ => hterm k]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hI : IndepFun (fun ω => if κ ω = k then (1 : ℝ) else 0) (fun ω => f (k, ξ ω)) P :=
    hind.comp (hφ k) (hf k)
  rw [hI.integral_fun_mul_eq_mul_integral ((hφ k).comp hκ).aestronglyMeasurable
    ((hf k).comp hξ).aestronglyMeasurable]
  congr 1
  have hs : MeasurableSet (κ ⁻¹' {k}) := hκ (measurableSet_singleton k)
  rw [← integral_indicator_one hs]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases h : κ ω = k <;> simp [h, Set.indicator]

/-- BFY, (8.5), (8.14), (8.18), pp. 68–72 [level (a)]: **the multiclass approximate Nash
equilibrium, class by class.** Each player's block is `(κʲ, ξʲ)`: his class `κʲ`, with law `π`
and independent of his own randomness `ξʲ`; the blocks are independent across players. If the
aggregate path is the mixture of the class means, `ā_t = Σ_k π_k E K(x̂_k(t))` (the equilibrium
condition (8.5) for the aggregate), and each class policy `ĉ_k` is optimal for class `k` against
`ā` (the class value (8.10)–(8.11)), then all using `ĉ` is a `6BΓ/√(N − 1)`-Nash equilibrium. -/
theorem pop_epsNash_classwise [Fintype K] [IsProbabilityMeasure P] [Nonempty K]
    (M : K → na_DTModel W E Pol) (adm : K → Set Pol) (term : E → ℝ → ℝ) (Kf : E → ℝ)
    {Lx La Lf Lh LK B Mc : ℝ} (H : ∀ k, na_DTHyp (M k) (adm k) Lx La Lf Lh LK B Mc)
    (hterm : ∀ k, (M k).term = term) (hK : ∀ k, (M k).K = Kf) {N : ℕ} (hN : 2 ≤ N)
    (chat : K → Pol) (hchat : ∀ k, chat k ∈ adm k) (abar : ℕ → ℝ) (wt : K → ℝ)
    (kbar : K → ℕ → ℝ)
    (κ : Fin N → Ω → K) (ξ : Fin N → Ω → W) (hκ : ∀ j, Measurable (κ j))
    (hξ : ∀ j, Measurable (ξ j)) (hind : iIndepFun (fun j ω => (κ j ω, ξ j ω)) P)
    (hκξ : ∀ j, IndepFun (κ j) (ξ j) P) (hlaw : ∀ j k, P.real (κ j ⁻¹' {k}) = wt k)
    (hmean : ∀ k j t, ∫ ω, Kf (na_traj (M k) (chat k) abar (ξ j ω) t) ∂P = kbar k t)
    (hmix : ∀ t, abar t = ∑ k, wt k * kbar k t) (T : ℕ)
    (hopt : ∀ k i, ∀ c ∈ adm k, ∫ ω, na_Jsingle (M k) (chat k) abar T (ξ i ω) ∂P ≤
      ∫ ω, na_Jsingle (M k) c abar T (ξ i ω) ∂P) :
    na_IsEpsNash (fun prof i => ∫ ω, na_JN (pop_mcModel M term Kf) prof T i
        (fun j => (κ j ω, ξ j ω)) ∂P)
      (Set.univ.pi adm) (6 * B * na_Gamma Lx La Lf Lh LK 1 T / √((N : ℝ) - 1)) (fun _ => chat) := by
  -- the single-agent cost is bounded and measurable in the own randomness
  have hJm : ∀ k (c : Pol), c ∈ adm k → Measurable fun w => na_Jsingle (M k) c abar T w := by
    intro k c hc
    have hz := fun t => na_traj_measurable (M k) (adm k) (H k) hc abar t
    exact (Finset.measurable_sum _ fun t _ => ((H k).cost_meas c hc t).comp
      (measurable_id.prodMk ((hz t).prodMk measurable_const))).add
      ((H k).term_meas.comp ((hz T).prodMk measurable_const))
  have hJb : ∀ k (c : Pol), c ∈ adm k → ∀ w, |na_Jsingle (M k) c abar T w| ≤ T * Mc + Mc := by
    intro k c hc w
    rw [na_Jsingle]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((H k).term_bdd _ _))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ Finset.range T, |(M k).cost c t w _ _|
        ≤ ∑ _t ∈ Finset.range T, Mc := Finset.sum_le_sum fun t _ => (H k).cost_bdd c hc _ _ _ _
      _ = T * Mc := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine pop_epsNash_randomClass M adm term Kf H hterm hK hN chat hchat abar
    (fun j ω => (κ j ω, ξ j ω)) (fun j => (hκ j).prodMk (hξ j)) hind (fun j t => ?_) T
    (fun i c hc => ?_)
  · -- consistency: the mixture of the class means
    have h := pop_integral_class (hκ j) (hξ j) (hκξ j)
      (fun p => Kf (na_traj (M p.1) (chat p.1) abar p.2 t))
      (fun k => (show Measurable Kf by rw [← hK k]; exact (H k).K_meas).comp
        (na_traj_measurable (M k) (adm k) (H k) (hchat k) abar t))
      (C := B) (fun k w => by rw [← hK k]; exact (H k).K_bdd _)
    simp only at h
    rw [h, finsum_eq_sum_of_fintype, hmix t]
    exact Finset.sum_congr rfl fun k _ => by rw [hlaw j k, hmean k j t]
  · -- optimality: class by class
    have hc' : ∀ k, c k ∈ adm k := fun k => hc k (Set.mem_univ _)
    have h1 := pop_integral_class (hκ i) (hξ i) (hκξ i)
      (fun p => na_Jsingle (M p.1) (chat p.1) abar T p.2) (fun k => hJm k _ (hchat k))
      (fun k w => hJb k _ (hchat k) w)
    have h2 := pop_integral_class (hκ i) (hξ i) (hκξ i)
      (fun p => na_Jsingle (M p.1) (c p.1) abar T p.2) (fun k => hJm k _ (hc' k))
      (fun k w => hJb k _ (hc' k) w)
    simp only at h1 h2
    rw [h1, h2, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hopt k i (c k) (hc' k)) measureReal_nonneg

/-- The example classes: Chapter 5's example model `na_exModel` started at `x₀ = k`. -/
noncomputable def pop_exClass (k : Fin 2) : na_DTModel Unit ℝ Bool :=
  { na_exModel with x0 := fun _ => (k : ℝ) }

/-- The example classes satisfy the Chapter 5 hypotheses with the constants of
`na_dtHyp_example`. -/
theorem pop_exHyp (k : Fin 2) :
    na_DTHyp (pop_exClass k) Set.univ (1 / 2) (1 / 2) 0 0 1 1 1 :=
  ⟨na_dtHyp_example.Lx_nonneg, na_dtHyp_example.La_nonneg, na_dtHyp_example.Lf_nonneg,
    na_dtHyp_example.Lh_nonneg, na_dtHyp_example.LK_nonneg, na_dtHyp_example.B_nonneg,
    na_dtHyp_example.step_lip, na_dtHyp_example.cost_lip, na_dtHyp_example.term_lip,
    na_dtHyp_example.K_lip, na_dtHyp_example.K_bdd, na_dtHyp_example.cost_bdd,
    na_dtHyp_example.term_bdd, measurable_const, na_dtHyp_example.step_meas,
    na_dtHyp_example.cost_meas, na_dtHyp_example.term_meas, na_dtHyp_example.K_meas⟩

/-- BFY, §8.2 [level (a)]: **non-vacuity**: the two-class model built from `pop_exClass`
satisfies the standing hypotheses of the multiclass ε-Nash theorem. -/
theorem pop_exHyp_mc :
    na_DTHyp (pop_mcModel pop_exClass na_exModel.term na_exModel.K)
      (Set.univ.pi fun _ => Set.univ) (1 / 2) (1 / 2) 0 0 1 1 1 :=
  pop_mcHyp pop_exClass (fun _ => Set.univ) _ _ pop_exHyp (fun _ => rfl) (fun _ => rfl)

end BFY.Populations
