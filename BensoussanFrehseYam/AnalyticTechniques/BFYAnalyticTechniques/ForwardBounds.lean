/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYAnalyticTechniques.Discrete
import Mathlib.Analysis.MeanInequalities

/-!
# Bounds for the forward equation on a finite state space: (10.32), Corollary 16, Proposition 18

Bensoussan, Frehse and Yam (2013), Sections 10.3.2, 10.3.4 and 10.4, pp. 111, 116, 118, in the
finite-state setting of `FiniteStateMFG` (forward equation `ṁ = mA(t)`, `A(t)` an intensity
matrix), all at level (a).

* (10.31)–(10.32), p. 111. The condition (10.31) `∑ₖ ∂ₖa_{kl} − G_l = 0` makes the
  Fokker–Planck operator preserve the uniform density; on a finite state space this is a doubly
  stochastic generator (zero row and column sums). Then `∑ₓ m(t)ₓ^p ≤ ∑ₓ m₀ₓ^p` for `p ≥ 1`
  (`eq_10_32_lp`, from `mₓm_y^{p−1} ≤ (1/p)mₓ^p + (1 − 1/p)m_y^p`, `at_vecMul_rpow_le`) and
  `0 ≤ m(t) ≤ max m₀` (`eq_10_32`, directly: `max m₀ − m` solves the same equation). The text's
  intermediate step `‖m‖_{L^∞(L^p)} ≤ ‖m₀‖_{L^∞}` is false (`eq_10_32_printed_false`: two states,
  `A = 0`, `m ≡ 1`, `p = 2`); it should read `‖m₀‖_{L^p}`.
* Corollary 16, p. 116: a solution started at a probability vector stays one, which gives the
  `L^∞(L¹)` bound used in Theorem 15 (`cor_10_16_discrete`).
* Proposition 18, p. 118: the regularised forward equation `ṁ = mA(t) + β_ε⁺(m)D(t)` (the drift
  acting through `β_ε⁺`, as in (10.44)) has a solution on `[0, T]`, which is nonnegative and
  conserves mass (`prop_10_18_discrete`).
-/

namespace BFY.AnalyticTechniques

open Set Matrix BFY.FiniteStateMFG SargentStachurski.ContinuousTime
open scoped NNReal

variable {X : Type*} [Fintype X]

omit [Fintype X] in
/-- Weighted AM–GM for the `L^p` estimate:
`a b^{p−1} ≤ (1/p)a^p + (1 − 1/p)b^p` for `a, b ≥ 0`, `p ≥ 1`. -/
theorem at_young_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    a * b ^ (p - 1) ≤ p⁻¹ * a ^ p + (1 - p⁻¹) * b ^ p := by
  have hp0 : 0 < p := by linarith
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := p⁻¹) (w₂ := 1 - p⁻¹)
    (p₁ := a ^ p) (p₂ := b ^ p) (inv_nonneg.2 hp0.le)
    (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hp)
    (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _) (by ring)
  rw [Real.rpow_rpow_inv ha hp0.ne', ← Real.rpow_mul hb] at h
  have e : p * (1 - p⁻¹) = p - 1 := by field_simp
  rwa [e] at h

/-- BFY, (10.32), p. 111 [level (a)], the key inequality: for a doubly stochastic generator `A`
and `w ≥ 0`, `p ≥ 1`, `∑_y (wA)_y · p · w_y^{p−1} ≤ 0`, i.e. `d/dt ∑ m^p ≤ 0`. -/
theorem at_vecMul_rpow_le {A : Matrix X X ℝ} (hA : IsIntensity A) (hcol : ∀ y, ∑ x, A x y = 0)
    {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) {p : ℝ} (hp : 1 ≤ p) :
    ∑ y, (w ᵥ* A) y * p * w y ^ (p - 1) ≤ 0 := by
  have hp0 : 0 < p := by linarith
  have hterm : ∀ x y, A x y * (w x * w y ^ (p - 1)) ≤
      A x y * (p⁻¹ * w x ^ p + (1 - p⁻¹) * w y ^ p) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      have : w x * w x ^ (p - 1) = w x ^ p := by
        rw [← Real.rpow_one_add' (hw x) (by linarith)]
        ring_nf
      rw [this]
      apply le_of_eq
      ring
    · exact mul_le_mul_of_nonneg_left (at_young_rpow (hw x) (hw y) hp) (hA.1 x y hxy)
  have hsum : ∑ y, ∑ x, A x y * (p⁻¹ * w x ^ p + (1 - p⁻¹) * w y ^ p) = 0 := by
    have e : ∀ y x, A x y * (p⁻¹ * w x ^ p + (1 - p⁻¹) * w y ^ p) =
        p⁻¹ * w x ^ p * A x y + (1 - p⁻¹) * w y ^ p * A x y := fun y x => by ring
    simp_rw [e, Finset.sum_add_distrib]
    have h1 : ∑ y, ∑ x, p⁻¹ * w x ^ p * A x y = 0 := by
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, hA.2]
    have h2 : ∑ y, ∑ x, (1 - p⁻¹) * w y ^ p * A x y = 0 := by
      simp [← Finset.mul_sum, hcol]
    rw [h1, h2, add_zero]
  have e2 : ∑ y, (w ᵥ* A) y * p * w y ^ (p - 1) =
      p * ∑ y, ∑ x, A x y * (w x * w y ^ (p - 1)) := by
    simp only [vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  rw [e2]
  have : ∑ y, ∑ x, A x y * (w x * w y ^ (p - 1)) ≤ 0 :=
    (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => hterm x y).trans hsum.le
  nlinarith

/-- BFY, (10.32), p. 111 [level (a)]: under (10.31) (a doubly stochastic generator),
`∑ₓ m(t)ₓ^p ≤ ∑ₓ m₀ₓ^p` for every `p ≥ 1`: `‖m(t)‖_{L^p} ≤ ‖m₀‖_{L^p}`. -/
theorem eq_10_32_lp {A : ℝ → Matrix X X ℝ} {T p : ℝ} (hT : 0 ≤ T) (hp : 1 ≤ p)
    (hgen : ∀ t ∈ Icc 0 T, IsIntensity (A t)) (hcol : ∀ t ∈ Icc 0 T, ∀ y, ∑ x, A t x y = 0)
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) {m : ℝ → X → ℝ}
    (hm : fsm_IsSol (fsm_fpField A) T m) (h0 : ∀ x, 0 ≤ m 0 x) :
    ∀ t ∈ Icc 0 T, ∑ x, m t x ^ p ≤ ∑ x, m 0 x ^ p := by
  have hnn := fsm_fp_nonneg hT hgen hA hm h0
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => ∑ x, m s x ^ p)
      (∑ x, (m t ᵥ* A t) x * p * m t x ^ (p - 1)) (Icc 0 T) t := fun t ht =>
    HasDerivWithinAt.fun_sum fun x _ =>
      ((hasDerivWithinAt_pi.1 (hm t ht)) x).rpow_const (Or.inr hp)
  exact at_le_of_deriv_nonpos hd fun t ht =>
    at_vecMul_rpow_le (hgen t ht) (hcol t ht) (hnn t ht) hp

/-- BFY, (10.32), p. 111 [level (a)]: under (10.31) (a doubly stochastic generator),
`0 ≤ m(t) ≤ M` whenever `0 ≤ m₀ ≤ M`: `‖m‖_{L^∞(L^∞)} ≤ ‖m₀‖_{L^∞}`. -/
theorem eq_10_32 {A : ℝ → Matrix X X ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hgen : ∀ t ∈ Icc 0 T, IsIntensity (A t)) (hcol : ∀ t ∈ Icc 0 T, ∀ y, ∑ x, A t x y = 0)
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) {m : ℝ → X → ℝ}
    (hm : fsm_IsSol (fsm_fpField A) T m) (h0 : ∀ x, 0 ≤ m 0 x) {M : ℝ}
    (hM : ∀ x, m 0 x ≤ M) : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ m t x ∧ m t x ≤ M := by
  have hnn := fsm_fp_nonneg hT hgen hA hm h0
  have hn : fsm_IsSol (fsm_fpField A) T (fun t x => M - m t x) := by
    intro t ht
    have h := (hasDerivWithinAt_const t (Icc 0 T) (fun _ : X => M)).sub (hm t ht)
    convert h using 1
    funext y
    simp only [fsm_fpField, vecMul, dotProduct, Pi.sub_apply, zero_sub, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hcol t ht y, mul_zero, Pi.zero_apply]
  have hn0 := fsm_fp_nonneg hT hgen hA hn fun x => sub_nonneg.2 (hM x)
  intro t ht x
  exact ⟨hnn t ht x, by linarith [hn0 t ht x]⟩

/-- BFY, p. 111 [level (a)]: the printed intermediate bound `‖m‖_{L^∞(L^p)} ≤ ‖m₀‖_{L^∞}` is
false. Two states, `A = 0` (doubly stochastic), `m ≡ 1`: `‖m₀‖_{L^∞} = 1` but
`‖m(t)‖_{L²} = √2 > 1`. -/
theorem eq_10_32_printed_false :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 0
    let m : ℝ → Fin 2 → ℝ := fun _ _ => 1
    (∀ t, IsIntensity (A t)) ∧ (∀ t y, ∑ x, A t x y = 0) ∧ fsm_IsSol (fsm_fpField A) 1 m ∧
      (∀ x, |m 0 x| ≤ 1) ∧ 1 < (∑ x, m 1 x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  intro A m
  refine ⟨fun _ => ⟨fun _ _ _ => le_rfl, fun _ => by simp [A]⟩, fun _ _ => by simp [A],
    fun t _ => ?_, fun _ => by simp [m], ?_⟩
  · have h := hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (fun _ : Fin 2 => (1 : ℝ))
    convert h using 1
    funext y
    simp [fsm_fpField, A]
  · simp only [m, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_one]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)

/-- BFY, Corollary 16, p. 116 [level (a)]: a solution of the forward equation started at a
probability vector has `∑ₓ m(t)ₓ = 1` and `∑ₓ |m(t)ₓ| = 1` for all `t ∈ [0, T]` (mass
conservation, hence the `L^∞(L¹)` bound). -/
theorem cor_10_16_discrete {A : ℝ → Matrix X X ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hgen : ∀ t ∈ Icc 0 T, IsIntensity (A t))
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T)) {m : ℝ → X → ℝ}
    (hm : fsm_IsSol (fsm_fpField A) T m) (h0 : IsDistribution (m 0)) :
    ∀ t ∈ Icc 0 T, ∑ x, m t x = 1 ∧ ∑ x, |m t x| = 1 := by
  intro t ht
  have hd := fsm_fp_isDistribution hT hgen hA hm h0 t ht
  refine ⟨hd.sum_eq_one, ?_⟩
  rw [← hd.sum_eq_one]
  exact Finset.sum_congr rfl fun x _ => abs_of_nonneg (hd.nonneg x)

/-- The componentwise truncation `w ↦ β_ε⁺(w)` is `1`-Lipschitz in the sup norm (helper). -/
theorem at_betaPlusVec_lipschitz {ε : ℝ} (hε : 0 ≤ ε) :
    LipschitzWith 1 (fun w : X → ℝ => fun x => at_betaPlus ε (w x)) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun x => ?_
  rw [Real.dist_eq]
  exact (at_betaPlus_lipschitz hε _ _).trans (by rw [← Real.dist_eq]; exact dist_le_pi_dist v w x)

/-- BFY, (10.44), p. 117: the finite-state regularised forward field
`m ↦ mA(t) + β_ε⁺(m)D(t)` (diffusion `A`, drift `D` acting on `β_ε⁺(m)`). -/
noncomputable def at_regField (ε : ℝ) (A D : ℝ → Matrix X X ℝ) (t : ℝ) (w : X → ℝ) : X → ℝ :=
  w ᵥ* A t + (fun x => at_betaPlus ε (w x)) ᵥ* D t

/-- BFY, Proposition 18, p. 118 [level (a)], finite-state form: for `ε ≥ 0`, intensity matrices
`A(t)`, `D(t)` continuous on `[0, T]` and `m₀ ≥ 0`, the regularised forward equation
`ṁ = mA(t) + β_ε⁺(m)D(t)`, `m(0) = m₀` has a solution on `[0, T]`; it is nonnegative and
conserves mass (`∑ₓ m(t)ₓ = ∑ₓ m₀ₓ`). -/
theorem prop_10_18_discrete {ε T : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) {A D : ℝ → Matrix X X ℝ}
    (hgenA : ∀ t ∈ Icc 0 T, IsIntensity (A t)) (hgenD : ∀ t ∈ Icc 0 T, IsIntensity (D t))
    (hA : ∀ x y, ContinuousOn (fun t => A t x y) (Icc 0 T))
    (hD : ∀ x y, ContinuousOn (fun t => D t x y) (Icc 0 T)) (m₀ : X → ℝ)
    (h0 : ∀ x, 0 ≤ m₀ x) :
    ∃ m : ℝ → X → ℝ, m 0 = m₀ ∧ fsm_IsSol (at_regField ε A D) T m ∧
      (∀ t ∈ Icc 0 T, ∀ x, 0 ≤ m t x) ∧ ∀ t ∈ Icc 0 T, ∑ x, m t x = ∑ x, m₀ x := by
  obtain ⟨KA, hKA⟩ := fsm_fpField_lipschitz hA
  obtain ⟨KD, hKD⟩ := fsm_fpField_lipschitz hD
  have hc : ∀ w, ContinuousOn (at_regField ε A D · w) (Icc 0 T) := fun w =>
    (fsm_fpField_continuousOn hA w).add (fsm_fpField_continuousOn hD _)
  have hl : ∀ t ∈ Icc 0 T, LipschitzWith (KA + KD * 1) (at_regField ε A D t) := fun t ht =>
    (hKA t ht).add ((hKD t ht).comp (at_betaPlusVec_lipschitz hε))
  obtain ⟨m, hm0, hm⟩ := fsm_ode_exists hT hc hl m₀
  have hqp : ∀ t ∈ Icc 0 T, ∀ w : X → ℝ, (∀ y, 0 ≤ w y) → ∀ x, w x = 0 →
      0 ≤ at_regField ε A D t w x := by
    intro t ht w hw x hx
    simp only [at_regField, Pi.add_apply, vecMul, dotProduct]
    refine add_nonneg (Finset.sum_nonneg fun y _ => ?_) (Finset.sum_nonneg fun y _ => ?_)
    · by_cases hxy : y = x
      · rw [hxy, hx, zero_mul]
      · exact mul_nonneg (hw y) ((hgenA t ht).1 y x hxy)
    · by_cases hxy : y = x
      · rw [hxy, hx, at_betaPlus_of_nonpos ε le_rfl, zero_mul]
      · exact mul_nonneg (at_betaPlus_nonneg hε _) ((hgenD t ht).1 y x hxy)
  refine ⟨m, hm0, hm, at_nonneg_of_quasiPositive hT hc hl hqp hm (by rw [hm0]; exact h0),
    fun t ht => ?_⟩
  rw [← hm0]
  refine fsm_const_of_deriv_zero (g := fun s => ∑ x, m s x) (fun s hs => ?_) t ht
  have h := fsm_hasDerivWithinAt_sum (hm s hs)
  simp only [at_regField, Pi.add_apply, Finset.sum_add_distrib,
    fsm_sum_vecMul_eq_zero (hgenA s hs), fsm_sum_vecMul_eq_zero (hgenD s hs), add_zero] at h
  exact h

end BFY.AnalyticTechniques
