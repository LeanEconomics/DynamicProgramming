/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYNashApproximation.NMFG
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The law of large numbers step (5.26)

Bensoussan, Frehse and Yam (2013), Section 5.3, pp. 35–36, at level (a) on a finite state space
`S` (where the weak* topology on probabilities is the topology of `S → ℝ`).

Let `X¹, X², …` be independent, each with law `m`. Then:

* (5.23) = (5.26): the averaged cost `f_{0N}(x, m) = Σ_y f₀(x, empVec y) ∏_k m(yᵏ)` is the
  expectation `E f₀(x, (N − 1)⁻¹ Σ_{h<N} δ_{X^h})` (`eq_5_23_eq_5_26`), by independence
  (`iIndepFun.meas_iInter`);
* the random empirical measure converges a.s. to `m` (`na_empVec_tendsto_ae`), by the strong law of
  large numbers (`ProbabilityTheory.strong_law_ae`) applied to the indicators of the states;
* if `f₀(x, ·)` is continuous at `m` and bounded on probabilities, then
  `E f₀(x, empirical) → f₀(x, m)` (`eq_5_26`), by dominated convergence ("provided Lebesgue's
  theorem can be applied").

An i.i.d. sequence with law `m` exists (`na_iid_exists`, the coordinates of the infinite product
`Measure.infinitePi`), so the statement holds for the finite sums themselves:
`f_{0N}(x, m) → f₀(x, m)` and `h_N(x, m) → h(x, m)` (`na_fN_tendsto`, `na_hN_tendsto`), the two
limits the book requires for (5.24) → (5.25).
-/

namespace BFY.NashApproximation

open MeasureTheory ProbabilityTheory Filter Topology

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [Fintype S] in
/-- BFY, (5.26), p. 36 [level (a)]: the empirical vector of a sample is nonnegative. -/
theorem na_empVec_nonneg {n : ℕ} (y : Fin n → S) (s : S) : 0 ≤ na_empVec y s :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun k _ => by
    split_ifs <;> norm_num)

/-- BFY, (5.26), p. 36 [level (a)]: the empirical vector of a nonempty sample sums to one. -/
theorem na_empVec_sum {n : ℕ} (hn : 1 ≤ n) (y : Fin n → S) : ∑ s, na_empVec y s = 1 := by
  simp only [na_empVec, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast (show n ≠ 0 by omega))

variable [MeasurableSpace S] [MeasurableSingletonClass S]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- BFY, (5.23) and (5.26), pp. 35–36 [level (a)]: **the averaged cost is an expectation over
i.i.d. samples.** If the `Xᵏ` are independent with law `m`, then for any `F`,
`Σ_y F(empVec y) ∏_k m(yᵏ) = E F((n)⁻¹ Σ_{k<n} δ_{Xᵏ})`. -/
theorem eq_5_23_eq_5_26 [IsProbabilityMeasure P] (X : ℕ → Ω → S) (hX : ∀ k, Measurable (X k))
    (hind : iIndepFun X P) (m : S → ℝ) (hlaw : ∀ k s, P.real (X k ⁻¹' {s}) = m s)
    (F : (S → ℝ) → ℝ) (n : ℕ) :
    ∑ y : Fin n → S, F (na_empVec y) * ∏ k, m (y k) =
      ∫ ω, F (na_empVec fun k : Fin n => X k ω) ∂P := by
  set Z : Ω → (Fin n → S) := fun ω k => X k ω with hZ
  have hZm : Measurable Z := measurable_pi_iff.2 fun k => hX k
  have hmap : ∫ ω, F (na_empVec fun k : Fin n => X k ω) ∂P =
      ∫ y, F (na_empVec y) ∂(P.map Z) :=
    (integral_map (f := fun y : Fin n → S => F (na_empVec y)) hZm.aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable).symm
  rw [hmap, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 1
  have hpre : Z ⁻¹' {y} = ⋂ k : Fin n, X k ⁻¹' {y k} := by
    ext ω
    simp only [hZ, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    exact funext_iff
  have hind' : iIndepFun (fun k : Fin n => X k) P := hind.precomp Fin.val_injective
  rw [measureReal_def, Measure.map_apply hZm (measurableSet_singleton y), hpre,
    hind'.meas_iInter fun k => ⟨{y k}, measurableSet_singleton _, rfl⟩, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun k _ => (hlaw k (y k)).symm

omit [Fintype S] in
/-- BFY, (5.26), p. 36 [level (a)]: **the empirical measure of an i.i.d. sample converges a.s. to
its law** (in the weak* topology, which on a finite state space is pointwise convergence of the
mass functions), by the strong law of large numbers. -/
theorem na_empVec_tendsto_ae [Finite S] [IsProbabilityMeasure P] (X : ℕ → Ω → S)
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P) (m : S → ℝ)
    (hlaw : ∀ k s, P.real (X k ⁻¹' {s}) = m s) :
    ∀ᵐ ω ∂P, Tendsto (fun n => na_empVec fun k : Fin n => X k ω) atTop (𝓝 m) := by
  have hs : ∀ s, ∀ᵐ ω ∂P, Tendsto (fun n => na_empVec (fun k : Fin n => X k ω) s) atTop
      (𝓝 (m s)) := by
    intro s
    set Y : ℕ → Ω → ℝ := fun k => (X k ⁻¹' {s}).indicator fun _ => (1 : ℝ) with hY
    have hmeas : ∀ k, MeasurableSet (X k ⁻¹' {s}) := fun k => hX k (measurableSet_singleton s)
    have hYm : ∀ k, Measurable (Y k) := fun k => measurable_const.indicator (hmeas k)
    have hYind : Pairwise fun k l => IndepFun (Y k) (Y l) P := by
      intro k l hkl
      have hg : Measurable fun a : S => ({s} : Set S).indicator (fun _ => (1 : ℝ)) a :=
        measurable_const.indicator (measurableSet_singleton s)
      have := (hind.indepFun hkl).comp hg hg
      convert this using 1 <;> rfl
    have hident : ∀ k, IdentDistrib (Y k) (Y 0) P P := by
      intro k
      have hXk : IdentDistrib (X k) (X 0) P P := by
        refine ⟨(hX k).aemeasurable, (hX 0).aemeasurable, ?_⟩
        refine Measure.ext_of_singleton fun a => ?_
        rw [Measure.map_apply (hX k) (measurableSet_singleton a),
          Measure.map_apply (hX 0) (measurableSet_singleton a),
          ← ENNReal.ofReal_toReal (measure_ne_top P _),
          ← ENNReal.ofReal_toReal (measure_ne_top P (X 0 ⁻¹' {a}))]
        congr 1
        exact (hlaw k a).trans (hlaw 0 a).symm
      have hg : Measurable fun a : S => ({s} : Set S).indicator (fun _ => (1 : ℝ)) a :=
        measurable_const.indicator (measurableSet_singleton s)
      exact hXk.comp hg
    have hint : Integrable (Y 0) P :=
      (integrable_const (1 : ℝ)).indicator (hmeas 0)
    have hlim := strong_law_ae Y hint hYind hident
    have hmean : P[Y 0] = m s := by
      change ∫ x, (X 0 ⁻¹' {s}).indicator (1 : Ω → ℝ) x ∂P = m s
      rw [integral_indicator_one (hmeas 0), hlaw 0 s]
    filter_upwards [hlim] with ω hω
    rw [← hmean]
    refine hω.congr fun n => ?_
    simp only [na_empVec, smul_eq_mul, hY]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k => if X k ω = s then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : X k ω = s <;> simp [hk]
  rw [← ae_all_iff] at hs
  filter_upwards [hs] with ω hω
  exact tendsto_pi_nhds.2 hω

/-- BFY, (5.26), p. 36 [level (a)]: **`f_{0N}(x, m) → f₀(x, m)` by the law of large numbers and
Lebesgue's theorem.** If the `Xᵏ` are i.i.d. with law `m` and `F = f₀(x, ·)` is continuous at `m`
and bounded on probability vectors, then `E F((n)⁻¹ Σ_{k<n} δ_{Xᵏ}) → F(m)`. -/
theorem eq_5_26 [IsProbabilityMeasure P] (X : ℕ → Ω → S) (hX : ∀ k, Measurable (X k))
    (hind : iIndepFun X P) (m : S → ℝ) (hlaw : ∀ k s, P.real (X k ⁻¹' {s}) = m s)
    (F : (S → ℝ) → ℝ) (hF : ContinuousAt F m) (C : ℝ)
    (hC : ∀ μ : S → ℝ, (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 → |F μ| ≤ C) :
    Tendsto (fun n => ∫ ω, F (na_empVec fun k : Fin n => X k ω) ∂P) atTop (𝓝 (F m)) := by
  have hc : ∫ _ : Ω, F m ∂P = F m := by simp
  rw [← hc]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    (integrable_const C) ?_
  · refine Eventually.of_forall fun n => ?_
    have hZm : Measurable fun ω (k : Fin n) => X k ω := measurable_pi_iff.2 fun k => hX k
    exact ((Measurable.of_discrete (f := fun y : Fin n → S => F (na_empVec y))).comp
      hZm).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs]
    exact hC _ (na_empVec_nonneg _) (na_empVec_sum hn _)
  · filter_upwards [na_empVec_tendsto_ae X hX hind m hlaw] with ω hω
    exact hF.tendsto.comp hω

omit [DecidableEq S] in
/-- BFY, (5.26), p. 36 [level (a)]: **an i.i.d. sequence with any given law `m` exists**: the
coordinates of the infinite product of copies of `m` (`Measure.infinitePi`). -/
theorem na_iid_exists (m : S → ℝ) (hm0 : ∀ s, 0 ≤ m s) (hm1 : ∑ s, m s = 1) :
    ∃ Q : Measure (ℕ → S), IsProbabilityMeasure Q ∧ iIndepFun (fun k (ω : ℕ → S) => ω k) Q ∧
      ∀ k s, Q.real ((fun ω : ℕ → S => ω k) ⁻¹' {s}) = m s := by
  have hsum : ∑ s, ENNReal.ofReal (m s) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => hm0 s, hm1, ENNReal.ofReal_one]
  set p := PMF.ofFintype (fun s => ENNReal.ofReal (m s)) hsum
  refine ⟨Measure.infinitePi fun _ : ℕ => p.toMeasure, inferInstance,
    iIndepFun_infinitePi (X := fun _ (s : S) => s) fun _ => measurable_id, fun k s => ?_⟩
  rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton s),
    Measure.infinitePi_map_eval, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s)]
  simp only [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hm0 s)]

/-- BFY, (5.23)–(5.26), pp. 35–36 [level (a)]: **the averaged running cost converges**:
`f_{0N}(s, m) = Σ_y f₀(s, empVec y) ∏ m(yᵏ) → f₀(s, m)` as the number `n = N − 1` of others grows,
whenever `f₀(s, ·)` is continuous at the probability vector `m` and bounded on probability
vectors. -/
theorem na_fN_tendsto {V : Type*} (f : S → (S → ℝ) → V → ℝ) (s : S) (v : V) (m : S → ℝ)
    (hm0 : ∀ s, 0 ≤ m s) (hm1 : ∑ s, m s = 1) (hF : ContinuousAt (fun μ => f s μ v) m) (C : ℝ)
    (hC : ∀ μ : S → ℝ, (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 → |f s μ v| ≤ C) :
    Tendsto (fun n => na_fN f n s m v) atTop (𝓝 (f s m v)) := by
  obtain ⟨Q, hQ, hind, hlaw⟩ := na_iid_exists m hm0 hm1
  have hX : ∀ k, Measurable fun ω : ℕ → S => ω k := fun k => measurable_pi_apply k
  have h := eq_5_26 (P := Q) (fun k ω => ω k) hX hind m hlaw (fun μ => f s μ v) hF C hC
  refine h.congr fun n => ?_
  rw [na_fN]
  exact (eq_5_23_eq_5_26 (P := Q) (fun k ω => ω k) hX hind m hlaw (fun μ => f s μ v) n).symm

/-- BFY, (5.16) and (5.25), pp. 34–36 [level (a)]: **the averaged terminal cost converges**:
`h_N(s, m) → h(s, m)` when `h(s, ·)` is continuous at `m` and bounded on probability vectors. -/
theorem na_hN_tendsto (h : S → (S → ℝ) → ℝ) (s : S) (m : S → ℝ) (hm0 : ∀ s, 0 ≤ m s)
    (hm1 : ∑ s, m s = 1) (hF : ContinuousAt (h s) m) (C : ℝ)
    (hC : ∀ μ : S → ℝ, (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 → |h s μ| ≤ C) :
    Tendsto (fun n => na_hN h n s m) atTop (𝓝 (h s m)) :=
  na_fN_tendsto (fun s μ (_ : Unit) => h s μ) s () m hm0 hm1 hF C hC

end BFY.NashApproximation
