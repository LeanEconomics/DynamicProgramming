/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYNashApproximation.LLN
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The `O(1/√N)` rate for aggregate interactions

Bensoussan, Frehse and Yam (2013), Sections 5.3–5.4, pp. 36–42, at level (a). The book asserts
`O(1/√N)` errors in (5.36) and on p. 42 after proving only almost sure convergence. The rate holds
for the aggregate interactions the book itself proposes on p. 39, `g(x, μ) = φ(∫K dμ)` with `φ`
Lipschitz and `K` bounded (and fails in general: `BFYNashApproximation.RateCounterexample`).

* The fluctuation bound: for pairwise independent random variables with `|Yᵢ| ≤ B`,
  `E|Σᵢ (Yᵢ − EYᵢ)| ≤ B √n` (`na_integral_abs_sum_sub_le`), from
  `ProbabilityTheory.IndepFun.variance_sum` and Jensen in the form `(E|Z|)² ≤ E Z²` (the variance
  of `|Z|` is nonnegative).
* The rate: if the `Xᵏ` are pairwise independent with `E K(Xᵏ) = κ`, then
  `E|φ(n⁻¹ Σ_{k<n} K(Xᵏ)) − φ(κ)| ≤ L B/√n` (`na_rate_aggregate`) and the same bound holds for
  `|E φ(·) − φ(κ)|` (`na_rate_aggregate_mean`), on any measurable state space.
* Finite state, (5.23): `|f_{0N}(s, m) − f₀(s, m)| ≤ L B/√n` for `f₀(s, μ) = φ(Σ K μ)`
  (`na_rate_fN`).
* The finite-state step towards (5.24) → (5.25): for a fixed flow of laws `m(t)`, the values of
  the `N`-player and limiting Bellman recursions differ by at most `(T L_f + L_h) B/√n`
  (`na_value_rate`).
-/

namespace BFY.NashApproximation

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- BFY, (5.26) and p. 39 [level (a)]: **the fluctuation of a sum of pairwise independent bounded
variables**: `E|Σ_{i ∈ s} (Yᵢ − EYᵢ)| ≤ B √#s` when `|Yᵢ| ≤ B`. -/
theorem na_integral_abs_sum_sub_le [IsProbabilityMeasure P] {ι : Type*} (Y : ι → Ω → ℝ)
    (s : Finset ι) (hY : ∀ i ∈ s, Measurable (Y i)) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i ∈ s, ∀ ω, |Y i ω| ≤ B) (hind : Set.Pairwise ↑s fun i j => IndepFun (Y i) (Y j) P) :
    ∫ ω, |∑ i ∈ s, (Y i ω - ∫ ω', Y i ω' ∂P)| ∂P ≤ B * √(s.card : ℝ) := by
  have hmem : ∀ i ∈ s, MemLp (Y i) 2 P := fun i hi =>
    MemLp.of_bound (hY i hi).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hB i hi ω)
  have hvar := IndepFun.variance_sum hmem hind
  have hvi : ∀ i ∈ s, variance (Y i) P ≤ B ^ 2 := by
    intro i hi
    refine (variance_le_expectation_sq (hY i hi).aestronglyMeasurable).trans ?_
    have : ∫ ω, (Y i ^ 2) ω ∂P ≤ ∫ _ : Ω, B ^ 2 ∂P :=
      integral_mono (hmem i hi).integrable_sq (integrable_const _) fun ω => by
        simp only [Pi.pow_apply]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB i hi ω) 2
    simpa using this
  have hsum : MemLp (∑ i ∈ s, Y i) 2 P := memLp_finsetSum' s hmem
  set Z : Ω → ℝ := fun ω => ∑ i ∈ s, (Y i ω - ∫ ω', Y i ω' ∂P) with hZ
  have hZeq : ∀ ω, (∑ i ∈ s, Y i) ω - ∫ ω', (∑ i ∈ s, Y i) ω' ∂P = Z ω := by
    intro ω
    simp only [hZ, Finset.sum_apply, Finset.sum_sub_distrib]
    congr 1
    exact integral_finsetSum s fun i hi => (hmem i hi).integrable one_le_two
  have hZ2 : ∫ ω, Z ω ^ 2 ∂P ≤ s.card * B ^ 2 := by
    rw [← funext hZeq, ← variance_eq_integral hsum.aemeasurable, hvar]
    calc ∑ i ∈ s, variance (Y i) P ≤ ∑ _i ∈ s, B ^ 2 := Finset.sum_le_sum hvi
      _ = s.card * B ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hZmem : MemLp Z 2 P := by
    have : MemLp (fun ω => (∑ i ∈ s, Y i) ω - ∫ ω', (∑ i ∈ s, Y i) ω' ∂P) 2 P :=
      hsum.sub (memLp_const _)
    rwa [show (fun ω => (∑ i ∈ s, Y i) ω - ∫ ω', (∑ i ∈ s, Y i) ω' ∂P) = Z from
      funext hZeq] at this
  have habs : MemLp (fun ω => |Z ω|) 2 P := by
    simpa [Real.norm_eq_abs] using hZmem.norm
  have hjensen : (∫ ω, |Z ω| ∂P) ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂P := by
    have h0 := variance_nonneg (fun ω => |Z ω|) P
    rw [variance_eq_sub habs] at h0
    have e : ∫ ω, ((fun ω => |Z ω|) ^ 2) ω ∂P = ∫ ω, Z ω ^ 2 ∂P := by
      simp only [Pi.pow_apply, sq_abs]
    rw [e] at h0
    linarith
  have hpos : 0 ≤ ∫ ω, |Z ω| ∂P := integral_nonneg fun ω => abs_nonneg _
  calc ∫ ω, |Z ω| ∂P ≤ √(s.card * B ^ 2) :=
        (Real.le_sqrt hpos (by positivity)).2 (hjensen.trans hZ2)
    _ = B * √(s.card : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB0, mul_comm]

/-- BFY, p. 39 and (5.36), p. 40 [level (a)]: **the `O(1/√n)` rate for an aggregate interaction.**
If `X⁰, X¹, …` are pairwise independent, `K` is measurable with `|K| ≤ B`, `E K(Xᵏ) = κ` for all
`k`, and `|φ(a) − φ(b)| ≤ L|a − b|`, then `E|φ(n⁻¹ Σ_{k<n} K(Xᵏ)) − φ(κ)| ≤ L B/√n`. -/
theorem na_rate_aggregate [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E]
    (X : ℕ → Ω → E) (hX : ∀ k, Measurable (X k))
    (hind : Pairwise fun k l => IndepFun (X k) (X l) P) (K : E → ℝ) (hK : Measurable K) (B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ y, |K y| ≤ B) (κ : ℝ) (hκ : ∀ k, ∫ ω, K (X k ω) ∂P = κ)
    (φ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|) (n : ℕ)
    (hn : 1 ≤ n) :
    ∫ ω, |φ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω)) - φ κ| ∂P ≤ L * B / √(n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set Y : ℕ → Ω → ℝ := fun k ω => K (X k ω) with hYdef
  have hYm : ∀ k, Measurable (Y k) := fun k => hK.comp (hX k)
  have hfl := na_integral_abs_sum_sub_le (P := P) Y (Finset.range n) (fun k _ => hYm k) B hB0
    (fun k _ ω => hB _) (fun k _ l _ hkl => (hind hkl).comp hK hK)
  simp only [hYdef, hκ, Finset.card_range] at hfl
  have hpt : ∀ ω, |φ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω)) - φ κ| ≤
      L * (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, (K (X k ω) - κ)| := by
    intro ω
    refine (hφ _ _).trans (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc,
      ← abs_of_pos (inv_pos.2 hn0), ← abs_mul, abs_of_pos (inv_pos.2 hn0)]
    congr 2
    field_simp
  have hint : Integrable (fun ω => L * (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, (K (X k ω) - κ)|) P := by
    refine Integrable.const_mul (Integrable.abs (integrable_finsetSum _ fun k _ => ?_)) _
    exact (Integrable.of_bound (hYm k).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hB _)).sub (integrable_const κ)
  calc ∫ ω, |φ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω)) - φ κ| ∂P
      ≤ ∫ ω, L * (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, (K (X k ω) - κ)| ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) hint (ae_of_all _ hpt)
    _ = L * (n : ℝ)⁻¹ * ∫ ω, |∑ k ∈ Finset.range n, (K (X k ω) - κ)| ∂P := integral_const_mul _ _
    _ ≤ L * (n : ℝ)⁻¹ * (B * √(n : ℝ)) :=
        mul_le_mul_of_nonneg_left hfl (mul_nonneg hL (inv_nonneg.2 hn0.le))
    _ = L * B / √(n : ℝ) := by
        have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 hn0
        rw [show (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ by
          rw [← mul_inv, Real.mul_self_sqrt hn0.le]]
        field_simp

/-- BFY, (5.26) and (5.36), pp. 36–40 [level (a)]: **the averaged aggregate cost is within
`L B/√n` of the mean field cost**: `|E φ(n⁻¹ Σ_{k<n} K(Xᵏ)) − φ(κ)| ≤ L B/√n`. -/
theorem na_rate_aggregate_mean [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E]
    (X : ℕ → Ω → E) (hX : ∀ k, Measurable (X k))
    (hind : Pairwise fun k l => IndepFun (X k) (X l) P) (K : E → ℝ) (hK : Measurable K) (B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ y, |K y| ≤ B) (κ : ℝ) (hκ : ∀ k, ∫ ω, K (X k ω) ∂P = κ)
    (φ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|) (n : ℕ)
    (hn : 1 ≤ n) :
    |∫ ω, φ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω)) ∂P - φ κ| ≤ L * B / √(n : ℝ) := by
  have hφc : Continuous φ := by
    have hlip : LipschitzWith ⟨L, hL⟩ φ := LipschitzWith.of_dist_le_mul fun a b => by
      simp only [Real.dist_eq]
      exact hφ a b
    exact hlip.continuous
  have hagg : Measurable fun ω => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω) :=
    (Finset.measurable_sum _ fun k _ => hK.comp (hX k)).const_mul _
  have hint : Integrable (fun ω => φ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω))) P := by
    refine Integrable.of_bound (hφc.measurable.comp hagg).aestronglyMeasurable
      (|φ 0| + L * B) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    have hbd : |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω)| ≤ B := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [abs_mul, abs_of_pos (inv_pos.2 hn0)]
      calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, K (X k ω)|
          ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |K (X k ω)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 hn0.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, B :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hB _) (inv_nonneg.2 hn0.le)
        _ = B := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hn0.ne', one_mul]
    have h1 := hφ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω)) 0
    rw [sub_zero] at h1
    have h2 := abs_sub_abs_le_abs_sub (φ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω))) (φ 0)
    nlinarith [mul_le_mul_of_nonneg_left hbd hL]
  have e : ∫ ω, φ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω)) ∂P - φ κ =
      ∫ ω, (φ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω)) - φ κ) ∂P := by
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [e]
  exact (abs_integral_le_integral_abs).trans
    (na_rate_aggregate X hX hind K hK B hB0 hB κ hκ φ L hL hφ n hn)

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- BFY, p. 39 [level (a)]: the aggregate `Σ_s K(s) μ(s)` of an empirical vector is the average
`n⁻¹ Σ_k K(yᵏ)`. -/
theorem na_sum_mul_empVec {n : ℕ} (K : S → ℝ) (y : Fin n → S) :
    ∑ s, K s * na_empVec y s = (n : ℝ)⁻¹ * ∑ k, K (y k) := by
  simp only [na_empVec, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_ite_eq Finset.univ (y k)]
  simp only [Finset.mem_univ, ite_true]
  ring

/-- BFY, (5.23) and p. 39 [level (a)]: **the rate in finite state**: for an aggregate running cost
`f₀(μ) = φ(Σ_s K(s) μ(s))`, `|K| ≤ B`, `φ` `L`-Lipschitz and `m` a probability vector,
`|f_{0N}(m) − f₀(m)| ≤ L B/√n` with `n = N − 1` others. -/
theorem na_rate_fN (K : S → ℝ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ s, |K s| ≤ B) (φ : ℝ → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|) (m : S → ℝ) (hm0 : ∀ s, 0 ≤ m s)
    (hm1 : ∑ s, m s = 1) (n : ℕ) (hn : 1 ≤ n) :
    |∑ y : Fin n → S, φ (∑ s, K s * na_empVec y s) * ∏ k, m (y k) - φ (∑ s, K s * m s)| ≤
      L * B / √(n : ℝ) := by
  let _ : MeasurableSpace S := ⊤
  have : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  obtain ⟨Q, hQ, hind, hlaw⟩ := na_iid_exists m hm0 hm1
  have hX : ∀ k, Measurable fun ω : ℕ → S => ω k := fun k => measurable_pi_apply k
  rw [eq_5_23_eq_5_26 (P := Q) (fun k ω => ω k) hX hind m hlaw (fun μ => φ (∑ s, K s * μ s)) n]
  simp only [na_sum_mul_empVec]
  have hκ : ∀ k, ∫ ω, K ((fun k (ω : ℕ → S) => ω k) k ω) ∂Q = ∑ s, K s * m s := by
    intro k
    have h1 := eq_5_23_eq_5_26 (P := Q) (fun k ω => ω k) hX hind m hlaw
      (fun μ => ∑ s, K s * μ s) 1
    simp only [na_sum_mul_empVec, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one,
      Fin.prod_univ_one] at h1
    have e : (∑ y : Fin 1 → S, K (y 0) * m (y 0)) = ∑ s, K s * m s :=
      (Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ _ fun _ => rfl)
    have h2 : ∫ ω, K ((fun k (ω : ℕ → S) => ω k) k ω) ∂Q = ∫ ω : ℕ → S, K (ω 0) ∂Q := by
      have hl : ∀ j, Q.map (fun ω : ℕ → S => ω j) = Q.map (fun ω : ℕ → S => ω 0) := by
        intro j
        refine Measure.ext_of_singleton fun a => ?_
        rw [Measure.map_apply (hX j) (measurableSet_singleton a),
          Measure.map_apply (hX 0) (measurableSet_singleton a),
          ← ENNReal.ofReal_toReal (measure_ne_top Q _),
          ← ENNReal.ofReal_toReal (measure_ne_top Q ((fun ω : ℕ → S => ω 0) ⁻¹' {a}))]
        congr 1
        exact (hlaw j a).trans (hlaw 0 a).symm
      rw [← integral_map (hX k).aemeasurable (Measurable.of_discrete).aestronglyMeasurable,
        hl k, integral_map (hX 0).aemeasurable (Measurable.of_discrete).aestronglyMeasurable]
    rw [h2, ← e, h1]
    rfl
  have h := na_rate_aggregate_mean (P := Q) (fun k ω => ω k) hX
    (fun k l hkl => hind.indepFun hkl) K (Measurable.of_discrete) B hB0 hB _ hκ φ L hL hφ n hn
  convert h using 3
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [Fin.sum_univ_eq_sum_range (fun k => K (ω k))]

/-- BFY, (5.24) → (5.25), p. 35 [level (a), finite-state step for a fixed flow]: **the values of
the `N`-player and the limiting Bellman recursions are within `(T L_f + L_h) B/√n`.** Fix a flow
of probability vectors `m(t)` and a stochastic `Q`. Let `u` solve the Bellman recursion with the
averaged costs `f_N(s, m(t), v)`, `h_N(s, m(T))` and `u'` with `f(s, m(t), v)`, `h(s, m(T))`,
where `f(s, μ, v) = φ_f(s, v, Σ K μ)`, `h(s, μ) = φ_h(s, Σ K μ)`, `|K| ≤ B`, `φ_f, φ_h`
Lipschitz in the aggregate with constants `L_f, L_h`. Then `|u_0 − u'_0| ≤ (T L_f + L_h) B/√n`. -/
theorem na_value_rate {V : Type*} (Q : S → V → S → ℝ) (hQ : ∀ s v s', 0 ≤ Q s v s')
    (hQ1 : ∀ s v, ∑ s', Q s v s' = 1) (T n : ℕ) (hn : 1 ≤ n) (m : ℕ → S → ℝ)
    (hm0 : ∀ t s, 0 ≤ m t s) (hm1 : ∀ t, ∑ s, m t s = 1) (K : S → ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ s, |K s| ≤ B) (φf : S → V → ℝ → ℝ) (φh : S → ℝ → ℝ) (Lf Lh : ℝ) (hLf : 0 ≤ Lf)
    (hLh : 0 ≤ Lh) (hφf : ∀ s v a b, |φf s v a - φf s v b| ≤ Lf * |a - b|)
    (hφh : ∀ s a b, |φh s a - φh s b| ≤ Lh * |a - b|) (u u' : ℕ → S → ℝ) (vhat vhat' : ℕ → S → V)
    (hT : ∀ s, u T s = na_hN (fun s μ => φh s (∑ s', K s' * μ s')) n s (m T))
    (hT' : ∀ s, u' T s = φh s (∑ s', K s' * m T s'))
    (hu : ∀ t < T, ∀ s, u t s = na_fN (fun s μ v => φf s v (∑ s', K s' * μ s')) n s (m t)
      (vhat t s) + ∑ s', Q s (vhat t s) s' * u (t + 1) s')
    (hmin : ∀ t < T, ∀ s v, u t s ≤ na_fN (fun s μ v => φf s v (∑ s', K s' * μ s')) n s (m t) v +
      ∑ s', Q s v s' * u (t + 1) s')
    (hu' : ∀ t < T, ∀ s, u' t s = φf s (vhat' t s) (∑ s', K s' * m t s') +
      ∑ s', Q s (vhat' t s) s' * u' (t + 1) s')
    (hmin' : ∀ t < T, ∀ s v, u' t s ≤ φf s v (∑ s', K s' * m t s') +
      ∑ s', Q s v s' * u' (t + 1) s') (s : S) :
    |u 0 s - u' 0 s| ≤ (T * Lf + Lh) * B / √(n : ℝ) := by
  have hstab := na_hjb_stability Q hQ hQ1 T
    (fun t s v => na_fN (fun s μ v => φf s v (∑ s', K s' * μ s')) n s (m t) v)
    (fun t s v => φf s v (∑ s', K s' * m t s')) u u' vhat vhat' hu hmin hu' hmin'
    (Lf * B / √(n : ℝ)) (Lh * B / √(n : ℝ))
    (fun t _ s v => na_rate_fN K B hB0 hB (φf s v) Lf hLf (hφf s v) (m t) (hm0 t) (hm1 t) n hn)
    (fun s => by
      rw [hT s, hT' s]
      exact na_rate_fN K B hB0 hB (φh s) Lh hLh (hφh s) (m T) (hm0 T) (hm1 T) n hn)
    T le_rfl s
  rw [Nat.sub_self] at hstab
  calc |u 0 s - u' 0 s| ≤ T * (Lf * B / √(n : ℝ)) + Lh * B / √(n : ℝ) := hstab
    _ = (T * Lf + Lh) * B / √(n : ℝ) := by ring

end BFY.NashApproximation
