/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Problems of Chapter 7 (HM, pp. 405–409): the analytic parts

* **Problem 7.1** (nonnegative investment), part 1: the Karush–Kuhn–Tucker conditions of the
  maximisation in (7.15) (`problem_7_1_kkt`), the envelope conditions in the binding and the
  slack case (`problem_7_1_envelope_binding`, `problem_7_1_envelope_slack`), the derivative of
  the expected continuation value for a Markov chain (`problem_7_1_W_deriv`), and the resulting
  Euler equation `u′(C) − μ = β∑ₗ p_{jl}[u′(C′ₗ)(Z_l f′(K′) + 1 − δ) − μ′ₗ(1 − δ)]`
  (`problem_7_1_euler`).
* **Problem 7.2** (stochastic growth), part 1: lifetime utility satisfies
  `U_t = u_t + βE_tU_{t+1}` by the law of iterated expectations (`problem_7_2_recursive`);
  part 2: scaling by `A_{t−1}^{η−1}` gives `u_t = ũ(c_t, L_t) + βa_t^{1−η}E_tu_{t+1}` for the
  utility without the constant `−1` (`problem_7_2_scaling`); with the printed `−1` the scaled
  recursion is false (`problem_7_2_printed_counterexample`).
* **Problem 7.3** (Erosa–Ventura): the firm's first-order conditions and Euler's theorem
  (`problem_7_3_firm_foc`, `problem_7_3_euler_theorem`); the steady state needs
  `1 + r = 1/β`, not the hint's `r = 1/β` (`problem_7_3_steady_rate`); the credit cost
  `γ(i) = γ₀(i/(1 − i))^θ` is zero at `0`, strictly increasing and unbounded, so the cutoff
  condition has a unique interior solution `0 < s < 1` (`problem_7_3_cutoff`); Leibniz's rule of
  footnote 13 for variable limits (`problem_7_3_leibniz`); and the goods market clears,
  `Y = G + δK + C` (`problem_7_3_walras`).

The computational parts (7.1.2–3, 7.2.3, 7.3.1–3) are listed in the source map.
-/

namespace HM.ValueFunctionIteration

open Filter Topology MeasureTheory

/-! ### Problem 7.1 -/

/-- **Problem 7.1, part 1** (HM, p. 405): the Karush–Kuhn–Tucker conditions. If `x*` maximises
`F` on `[lo, hi]` with `x* < hi` and `F′(x*) = −u′(C) + W′(x*)`, then there is `μ ≥ 0` with
`u′(C) − μ = W′(x*)` and `μ(x* − lo) = 0` (`lo = (1 − δ)K`, `W` the discounted expected
continuation value). -/
theorem problem_7_1_kkt {F : ℝ → ℝ} {lo hi x uC W' : ℝ} (hx : x ∈ Set.Ico lo hi)
    (hmax : ∀ y ∈ Set.Icc lo hi, F y ≤ F x) (hF : HasDerivAt F (-uC + W') x) :
    ∃ μ, 0 ≤ μ ∧ uC - μ = W' ∧ μ * (x - lo) = 0 := by
  -- the derivative is `≤ 0` at a maximiser that is not the right end point
  have hle : -uC + W' ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have ht := (hasDerivAt_iff_tendsto_slope.1 hF).mono_left
      (nhdsWithin_mono x (fun y (hy : x < y) => ne_of_gt hy))
    have hev : ∀ᶠ y in 𝓝[>] x, 0 < slope F x y ∧ y ∈ Set.Ioo x hi :=
      (ht.eventually (lt_mem_nhds hpos)).and (Ioo_mem_nhdsGT hx.2)
    obtain ⟨y, hy1, hy2⟩ := hev.exists
    rw [slope_def_field] at hy1
    have hyx : 0 < y - x := by linarith [hy2.1]
    have : F x < F y := by
      have := (div_pos_iff_of_pos_right hyx).1 hy1
      linarith
    linarith [hmax y ⟨by linarith [hx.1, hy2.1], hy2.2.le⟩]
  rcases eq_or_lt_of_le hx.1 with heq | hlt
  · -- binding constraint: `μ = u′(C) − W′ ≥ 0`
    exact ⟨uC - W', by linarith, by ring, by rw [← heq]; ring⟩
  · -- slack constraint: interior maximum, `F′(x*) = 0`, `μ = 0`
    have hloc : IsLocalMax F x := by
      have hmem : Set.Ioo lo hi ∈ 𝓝 x := Ioo_mem_nhds hlt hx.2
      filter_upwards [hmem] with y hy
      exact hmax y ⟨hy.1.le, hy.2.le⟩
    have h0 := hloc.hasDerivAt_eq_zero hF
    exact ⟨0, le_rfl, by linarith, by ring⟩

/-- A differentiable minorant touching a differentiable function has the same derivative. -/
theorem problem_7_1_touching {v φ : ℝ → ℝ} {K dv dφ : ℝ} (hv : HasDerivAt v dv K)
    (hφ : HasDerivAt φ dφ K) (hle : ∀ᶠ y in 𝓝 K, φ y ≤ v y) (heq : φ K = v K) : dv = dφ := by
  have hmin : IsLocalMin (fun y => v y - φ y) K := by
    filter_upwards [hle] with y hy
    linarith
  have := hmin.hasDerivAt_eq_zero (hv.sub hφ)
  linarith

/-- **Problem 7.1, part 1**, envelope condition when the constraint binds (`K′ = (1 − δ)K`):
`v′(K) = u′(C)(Zf′(K) + 1 − δ) − μ(1 − δ)` with `μ = u′(C) − W′(K′)`. Here `v` is any function
that is at least the value of every feasible choice and equals it at the optimum. -/
theorem problem_7_1_envelope_binding {u f W v : ℝ → ℝ} {Z δ K uC fK W' dv : ℝ}
    (hy : ∀ x, 0 ≤ Z * f x)
    (hv : ∀ x x', (1 - δ) * x ≤ x' → x' ≤ Z * f x + (1 - δ) * x →
      u (Z * f x + (1 - δ) * x - x') + W x' ≤ v x)
    (hvK : v K = u (Z * f K) + W ((1 - δ) * K))
    (hu : HasDerivAt u uC (Z * f K)) (hf : HasDerivAt f fK K)
    (hW : HasDerivAt W W' ((1 - δ) * K)) (hdv : HasDerivAt v dv K) :
    dv = uC * (Z * fK + (1 - δ)) - (uC - W') * (1 - δ) := by
  have hφ : HasDerivAt (fun x => u (Z * f x) + W ((1 - δ) * x))
      (uC * (Z * fK) + W' * (1 - δ)) K := by
    have h1 := hu.comp K (hf.const_mul Z)
    have h2 := hW.comp K ((hasDerivAt_id K).const_mul (1 - δ))
    simp only [mul_one] at h2
    exact h1.add h2
  have h := problem_7_1_touching hdv hφ (Eventually.of_forall fun x => by
      have := hv x ((1 - δ) * x) le_rfl (by linarith [hy x])
      simp only [add_sub_cancel_right] at this
      exact this) hvK.symm
  rw [h]
  ring

/-- **Problem 7.1, part 1**, envelope condition when the constraint is slack
(`(1 − δ)K < K′ < Zf(K) + (1 − δ)K`): `v′(K) = u′(C)(Zf′(K) + 1 − δ)`, i.e. `μ = 0`. -/
theorem problem_7_1_envelope_slack {u f W v : ℝ → ℝ} {Z δ K K' uC fK dv : ℝ}
    (hv : ∀ x x', (1 - δ) * x ≤ x' → x' ≤ Z * f x + (1 - δ) * x →
      u (Z * f x + (1 - δ) * x - x') + W x' ≤ v x)
    (hlo : (1 - δ) * K < K') (hhi : K' < Z * f K + (1 - δ) * K)
    (hvK : v K = u (Z * f K + (1 - δ) * K - K') + W K')
    (hu : HasDerivAt u uC (Z * f K + (1 - δ) * K - K')) (hf : HasDerivAt f fK K)
    (hdv : HasDerivAt v dv K) :
    dv = uC * (Z * fK + (1 - δ)) := by
  have hR : HasDerivAt (fun x => Z * f x + (1 - δ) * x - K') (Z * fK + (1 - δ)) K := by
    have := ((hf.const_mul Z).add ((hasDerivAt_id K).const_mul (1 - δ))).sub_const K'
    simpa using this
  have hφ : HasDerivAt (fun x => u (Z * f x + (1 - δ) * x - K') + W K')
      (uC * (Z * fK + (1 - δ))) K := (hu.comp K hR).add_const _
  -- `K′` stays feasible near `K`
  have hc1 : ContinuousAt (fun x => (1 - δ) * x) K := by fun_prop
  have hc2 : ContinuousAt (fun x => Z * f x + (1 - δ) * x) K :=
    ((hf.continuousAt.const_mul Z).add (continuousAt_id.const_mul (1 - δ)))
  have hev1 : ∀ᶠ x in 𝓝 K, (1 - δ) * x < K' := hc1.eventually (gt_mem_nhds hlo)
  have hev2 : ∀ᶠ x in 𝓝 K, K' < Z * f x + (1 - δ) * x := hc2.eventually (lt_mem_nhds hhi)
  exact problem_7_1_touching hdv hφ (by
    filter_upwards [hev1, hev2] with x h1 h2
    exact hv x K' h1.le h2.le) hvK.symm

/-- **Problem 7.1, part 1**: with a Markov chain, the discounted expected continuation value
`W(K′) = β∑ₗ p_{jl}v(K′, Z_l)` has derivative `β∑ₗ p_{jl}v_K(K′, Z_l)`. -/
theorem problem_7_1_W_deriv {m : ℕ} (v : Fin m → ℝ → ℝ) (dv : Fin m → ℝ) (p : Fin m → ℝ)
    (β K' : ℝ) (hv : ∀ l, HasDerivAt (v l) (dv l) K') :
    HasDerivAt (fun x => β * ∑ l, p l * v l x) (β * ∑ l, p l * dv l) K' := by
  have hs : HasDerivAt (fun x => ∑ l, p l * v l x) (∑ l, p l * dv l) K' := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => (hv l).const_mul (p l))
    simpa using this
  exact hs.const_mul β

/-- **Problem 7.1, part 1**: the Euler equation of the model with nonnegative investment,
`u′(C) − μ = β∑ₗ p_{jl}[u′(C′ₗ)(Z_l f′(K′) + 1 − δ) − μ′ₗ(1 − δ)]`, from the first-order
condition `u′(C) − μ = β∑ₗ p_{jl}v_K(K′, Z_l)` and the envelope conditions of the next period. -/
theorem problem_7_1_euler {m : ℕ} {uC μ β δ fK' : ℝ} {p uC' μ' Z dvK : Fin m → ℝ}
    (hfoc : uC - μ = β * ∑ l, p l * dvK l)
    (henv : ∀ l, dvK l = uC' l * (Z l * fK' + (1 - δ)) - μ' l * (1 - δ)) :
    uC - μ = β * ∑ l, p l * (uC' l * (Z l * fK' + (1 - δ)) - μ' l * (1 - δ)) := by
  rw [hfoc]
  simp only [henv]

/-! ### Problem 7.2 -/

/-- **Problem 7.2, part 1** (HM, p. 405): lifetime utility `U_t = E_t∑ₛ βˢu_{t+s}` satisfies
`U_t = u_t + βE_tU_{t+1}` (almost surely), by the law of iterated expectations
`E_tE_{t+1} = E_t`. Period utilities are bounded and adapted to the filtration `ℱ`. -/
theorem problem_7_2_recursive {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (ℱ : ℕ → MeasurableSpace Ω) (hle : ∀ t, ℱ t ≤ m0)
    (hmono : ∀ t, ℱ t ≤ ℱ (t + 1)) (u : ℕ → Ω → ℝ)
    (hu : ∀ t, StronglyMeasurable[ℱ t] (u t)) {B β : ℝ} (hB : ∀ t ω, |u t ω| ≤ B)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ) :
    μ[fun ω => ∑' s, β ^ s * u (t + s) ω | ℱ t] =ᵐ[μ]
      u t + β • μ[μ[fun ω => ∑' s, β ^ s * u (t + 1 + s) ω | ℱ (t + 1)] | ℱ t] := by
  set S : ℕ → Ω → ℝ := fun t ω => ∑' s, β ^ s * u (t + s) ω with hS
  have hsum : ∀ t ω, Summable fun s => β ^ s * u (t + s) ω := by
    intro t ω
    refine Summable.of_norm_bounded (g := fun s => β ^ s * B)
      ((summable_geometric_of_lt_one hβ0 hβ1).mul_right B) fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 s)]
    exact mul_le_mul_of_nonneg_left (hB _ _) (pow_nonneg hβ0 s)
  -- `S_t = u_t + βS_{t+1}`
  have hrec : ∀ t, S t = u t + β • S (t + 1) := by
    intro t
    funext ω
    simp only [hS, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [(hsum t ω).tsum_eq_zero_add]
    simp only [pow_zero, one_mul, add_zero, pow_succ]
    rw [← tsum_mul_left]
    congr 1
    refine tsum_congr fun s => ?_
    rw [show t + (s + 1) = t + 1 + s by ring]
    ring
  -- measurability and integrability of `S_t`
  have hmeas : ∀ t, StronglyMeasurable[m0] (S t) := by
    intro t
    have hlim : Tendsto (fun N : ℕ => fun ω => ∑ s ∈ Finset.range N, β ^ s * u (t + s) ω)
        atTop (𝓝 (S t)) :=
      tendsto_pi_nhds.2 fun ω => (hsum t ω).hasSum.tendsto_sum_nat
    refine stronglyMeasurable_of_tendsto _ (fun N => ?_) hlim
    refine Finset.stronglyMeasurable_fun_sum _ fun s _ => ?_
    exact ((hu (t + s)).mono (hle _)).const_mul _
  have hbound : ∀ t ω, ‖S t ω‖ ≤ B / (1 - β) := by
    intro t ω
    rw [Real.norm_eq_abs]
    have hg := (summable_geometric_of_lt_one hβ0 hβ1).mul_right B
    have hgeo : ∑' s : ℕ, β ^ s * B = B / (1 - β) := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]; ring
    have hup : S t ω ≤ ∑' s : ℕ, β ^ s * B :=
      Summable.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left (le_of_abs_le (hB _ _))
        (pow_nonneg hβ0 s)) (hsum t ω) hg
    have hlo : ∑' s : ℕ, β ^ s * (-B) ≤ S t ω :=
      Summable.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hB _ _))
        (pow_nonneg hβ0 s)) ((summable_geometric_of_lt_one hβ0 hβ1).mul_right (-B)) (hsum t ω)
    have hgeo' : ∑' s : ℕ, β ^ s * (-B) = -(B / (1 - β)) := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]; ring
    rw [abs_le]
    constructor <;> linarith
  have hint : ∀ t, Integrable (S t) μ := fun t =>
    Integrable.mono' (integrable_const (B / (1 - β))) (hmeas t).aestronglyMeasurable
      (Eventually.of_forall (hbound t))
  have huint : ∀ t, Integrable (u t) μ := fun t =>
    Integrable.mono' (integrable_const B) ((hu t).mono (hle t)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB t ω)
  -- the three steps
  have h1 : μ[S t | ℱ t] =ᵐ[μ] μ[u t | ℱ t] + μ[β • S (t + 1) | ℱ t] := by
    rw [hrec t]
    exact condExp_add (huint t) ((hint (t + 1)).smul β) _
  have h2 : μ[u t | ℱ t] = u t := condExp_of_stronglyMeasurable (hle t) (hu t) (huint t)
  have h3 : μ[β • S (t + 1) | ℱ t] =ᵐ[μ] β • μ[S (t + 1) | ℱ t] := condExp_smul _ _ _
  have h4 : μ[μ[S (t + 1) | ℱ (t + 1)] | ℱ t] =ᵐ[μ] μ[S (t + 1) | ℱ t] :=
    condExp_condExp_of_le (hmono t) (hle (t + 1))
  have hS1 : (fun ω => ∑' s, β ^ s * u (t + 1 + s) ω) = S (t + 1) := rfl
  rw [hS1]
  filter_upwards [h1, h3, h4] with ω e1 e3 e4
  rw [e1, Pi.add_apply, h2, e3, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, e4]

/-- The period utility without the constant: `ũ(C, L) = C^{1−η}(1 − L)^{θ(1−η)}/(1 − η)`. -/
noncomputable def utilNoConst (θ η C L : ℝ) : ℝ := C ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (1 - η)

/-- **Problem 7.2, part 2** (HM, p. 406), corrected: with the utility `ũ` (no constant),
`U_t = ũ(C_t, L_t) + βE_tU_{t+1}` and `E_tU_{t+1} = A_t^{1−η}E_tu_{t+1}` (pulling out the known
`A_t`), the scaled utility `u_t = U_tA_{t−1}^{η−1}` satisfies
`u_t = ũ(c_t, L_t) + βa_t^{1−η}E_tu_{t+1}`, with `c_t = C_t/A_{t−1}`, `a_t = A_t/A_{t−1}`. -/
theorem problem_7_2_scaling {θ η β A₀ a c L U EU Eu : ℝ} (hA₀ : 0 < A₀) (ha : 0 < a)
    (hc : 0 ≤ c) (hU : U = utilNoConst θ η (c * A₀) L + β * EU)
    (hEU : EU = (a * A₀) ^ (1 - η) * Eu) :
    U * A₀ ^ (η - 1) = utilNoConst θ η c L + β * a ^ (1 - η) * Eu := by
  have hA : A₀ ^ (1 - η) * A₀ ^ (η - 1) = 1 := by
    rw [← Real.rpow_add hA₀]; simp
  rw [hU, hEU, Real.mul_rpow ha.le hA₀.le]
  unfold utilNoConst
  rw [Real.mul_rpow hc hA₀.le]
  have e1 : c ^ (1 - η) * A₀ ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (1 - η) * A₀ ^ (η - 1) =
      c ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (1 - η) * (A₀ ^ (1 - η) * A₀ ^ (η - 1)) := by
    ring
  have e2 : β * (a ^ (1 - η) * A₀ ^ (1 - η) * Eu) * A₀ ^ (η - 1) =
      β * a ^ (1 - η) * Eu * (A₀ ^ (1 - η) * A₀ ^ (η - 1)) := by ring
  rw [add_mul, e1, e2, hA, mul_one, mul_one]

/-- **Problem 7.2, part 2** (HM, p. 406): the printed scaled recursion, with the utility
`(C^{1−η}(1 − L)^{θ(1−η)} − 1)/(1 − η)`, is false: for `η = 2`, `L = 0`, `A_{t−1} = 2`,
`c_t = 1` and no future (`E_tU_{t+1} = E_tu_{t+1} = 0`), `U_tA_{t−1}^{η−1} = 1` but the printed
right side is `0`. -/
theorem problem_7_2_printed_counterexample :
    let uc : ℝ → ℝ := fun C => (C ^ (1 - (2 : ℝ)) * (1 - 0) ^ (0 * (1 - (2 : ℝ))) - 1) / (1 - 2)
    uc (1 * 2) * 2 ^ ((2 : ℝ) - 1) = 1 ∧ uc 1 = 0 := by
  intro uc
  simp only [uc]
  norm_num

/-! ### Problem 7.3 -/

/-- **Problem 7.3** (HM, p. 408): the firm's first-order conditions. The marginal products of
`Y = Kᵅ(L_y)^{1−α}` are `αK^{α−1}L_y^{1−α} = r + δ` and `(1 − α)KᵅL_y^{−α} = w`. -/
theorem problem_7_3_firm_foc {α K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    HasDerivAt (fun x => x ^ α * L ^ (1 - α)) (α * K ^ (α - 1) * L ^ (1 - α)) K ∧
      HasDerivAt (fun y => K ^ α * y ^ (1 - α)) ((1 - α) * K ^ α * L ^ (-α)) L := by
  refine ⟨?_, ?_⟩
  · exact (Real.hasDerivAt_rpow_const (Or.inl hK.ne')).mul_const _
  · have h := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hL.ne')).const_mul (K ^ α)
    have e : 1 - α - 1 = -α := by ring
    rw [e] at h
    convert h using 1
    ring

/-- **Problem 7.3**: Euler's theorem for the Cobb–Douglas technology, `Y = wL_y + (r + δ)K`. -/
theorem problem_7_3_euler_theorem {α K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    K ^ α * L ^ (1 - α) =
      (1 - α) * K ^ α * L ^ (-α) * L + α * K ^ (α - 1) * L ^ (1 - α) * K := by
  have e1 : L ^ (-α) * L = L ^ (1 - α) := by
    rw [show (1 : ℝ) - α = -α + 1 by ring, Real.rpow_add_one hL.ne']
  have e2 : K ^ (α - 1) * K = K ^ α := by
    rw [← Real.rpow_add_one hK.ne']; simp
  calc K ^ α * L ^ (1 - α)
        = (1 - α) * K ^ α * (L ^ (-α) * L) + α * L ^ (1 - α) * (K ^ (α - 1) * K) := by
          rw [e1, e2]; ring
    _ = _ := by ring

/-- **Problem 7.3** (HM, p. 408, hint 1): with a constant marginal utility of wealth
`λ = β(1 + r)λ`, the steady-state interest rate satisfies `1 + r = 1/β`; the hint's
"`r = 1/β`" cannot hold, since then `β(1 + r) = 1 + β > 1`. -/
theorem problem_7_3_steady_rate {β r lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (h : lam = β * (1 + r) * lam) : 1 + r = 1 / β ∧ r ≠ 1 / β := by
  have h1 : β * (1 + r) = 1 := by
    have : lam * (β * (1 + r)) = lam * 1 := by linarith
    exact mul_left_cancel₀ hlam.ne' this
  refine ⟨by field_simp; linarith, fun hr => ?_⟩
  rw [hr] at h1
  field_simp at h1
  linarith

/-- The credit cost of good `i`: `γ(i) = γ₀(i/(1 − i))^θ`. -/
noncomputable def creditCost (γ₀ θ i : ℝ) : ℝ := γ₀ * (i / (1 - i)) ^ θ

/-- **Problem 7.3** (HM, p. 407): "credit costs go to zero for `i → 0`" and "to infinity for
`i → 1`", and they increase in between; hence for every positive cost of cash `R` the cutoff
condition `wγ(s) = R` has exactly one solution, and it is interior: `0 < s < 1`. -/
theorem problem_7_3_cutoff {γ₀ θ w R : ℝ} (hγ : 0 < γ₀) (hθ : 0 < θ) (hw : 0 < w) (hR : 0 < R) :
    creditCost γ₀ θ 0 = 0 ∧ StrictMonoOn (creditCost γ₀ θ) (Set.Ico 0 1) ∧
      Tendsto (creditCost γ₀ θ) (𝓝[<] 1) atTop ∧
      ∃! s, s ∈ Set.Ioo (0 : ℝ) 1 ∧ w * creditCost γ₀ θ s = R := by
  have hzero : creditCost γ₀ θ 0 = 0 := by
    simp [creditCost, Real.zero_rpow hθ.ne']
  have hmono : StrictMonoOn (creditCost γ₀ θ) (Set.Ico 0 1) := by
    intro x hx y hy hxy
    simp only [Set.mem_Ico] at hx hy
    unfold creditCost
    apply mul_lt_mul_of_pos_left _ hγ
    apply Real.rpow_lt_rpow (div_nonneg hx.1 (by linarith)) _ hθ
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hratio : Tendsto (fun i : ℝ => i / (1 - i)) (𝓝[<] 1) atTop := by
    have h1 : Tendsto (fun i : ℝ => 1 - i) (𝓝[<] 1) (𝓝[>] 0) := by
      have hc : Tendsto (fun i : ℝ => 1 - i) (𝓝[<] 1) (𝓝 0) := by
        have : Tendsto (fun i : ℝ => 1 - i) (𝓝 1) (𝓝 (1 - 1)) :=
          (continuous_const.sub continuous_id).tendsto 1
        simpa using this.mono_left nhdsWithin_le_nhds
      exact tendsto_nhdsWithin_iff.2 ⟨hc, by
        filter_upwards [self_mem_nhdsWithin] with i hi
        simp only [Set.mem_Iio] at hi
        simp only [Set.mem_Ioi]; linarith⟩
    have h2 : Tendsto (fun i : ℝ => i) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.tendsto 1)
    exact h2.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h1) |>.congr fun i => by
      simp [div_eq_mul_inv]
  have hlim : Tendsto (creditCost γ₀ θ) (𝓝[<] 1) atTop :=
    ((tendsto_rpow_atTop hθ).comp hratio).const_mul_atTop hγ
  refine ⟨hzero, hmono, hlim, ?_⟩
  -- existence by the intermediate value theorem on `[0, s₁]`
  obtain ⟨s₁, hs₁, hbig⟩ : ∃ s₁ ∈ Set.Ioo (0 : ℝ) 1, R / w < creditCost γ₀ θ s₁ := by
    have hev := (hlim.eventually_gt_atTop (R / w)).and (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))
    obtain ⟨s, hs1, hs2⟩ := hev.exists
    exact ⟨s, hs2, hs1⟩
  have hcont : ContinuousOn (creditCost γ₀ θ) (Set.Icc 0 s₁) := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hs₁.2
    unfold creditCost
    refine ContinuousAt.continuousWithinAt ?_
    have hd : ContinuousAt (fun i : ℝ => i / (1 - i)) x :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by linarith)
    exact continuousAt_const.mul (hd.rpow_const (Or.inr hθ.le))
  obtain ⟨s, hs, hval⟩ := intermediate_value_Icc hs₁.1.le hcont
    ⟨by rw [hzero]; positivity, hbig.le⟩
  have hs0 : s ≠ 0 := by
    intro h; rw [h, hzero] at hval; exact (div_pos hR hw).ne' hval.symm
  have hsol : w * creditCost γ₀ θ s = R := by rw [hval]; field_simp
  refine ⟨s, ⟨⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_lt hs.2 hs₁.2⟩, hsol⟩,
    fun s' hs' => ?_⟩
  have e : creditCost γ₀ θ s' = creditCost γ₀ θ s := by
    have := hs'.2.trans hsol.symm
    exact mul_left_cancel₀ hw.ne' this
  exact hmono.injOn ⟨hs'.1.1.le, hs'.1.2⟩ ⟨hs.1, lt_of_le_of_lt hs.2 hs₁.2⟩ e

/-- **Problem 7.3, footnote 13** (HM, p. 408): Leibniz's rule for variable limits,
`d/dx ∫_{a(x)}^{b(x)} f = f(b(x))b′(x) − f(a(x))a′(x)`, for continuous `f`. (The term with an
`x`-dependent integrand is not formalised.) -/
theorem problem_7_3_leibniz {f a b : ℝ → ℝ} {a' b' x : ℝ} (hf : Continuous f)
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) :
    HasDerivAt (fun y => ∫ t in a y..b y, f t) (f (b x) * b' - f (a x) * a') x := by
  have hF : ∀ c, HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, f t) (f c) c := fun c =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have e : (fun y => ∫ t in a y..b y, f t) =
      fun y => (∫ t in (0 : ℝ)..b y, f t) - ∫ t in (0 : ℝ)..a y, f t := by
    funext y
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
  rw [e]
  have h1 := (hF (b x)).comp x hb
  have h2 := (hF (a x)).comp x ha
  convert h1.sub h2 using 1
  funext y
  rfl

/-- **Problem 7.3** (HM, p. 408): the goods market clears. With the steady-state budget
`c + wL_f + k + (1 + π)m = (1 + r)k + w + m` (the credit cost `w∫₀ˢγ` paid as the labour
`L_f` of the intermediaries), output `Y = wL_y + (r + δ)K`, `L_y + L_f = 1`, `G = πM` and
`M = m`, `K = k`, `C = c`: `Y = G + δK + C`. -/
theorem problem_7_3_walras {c w Lf Ly k m infl r δ Y G K M C : ℝ}
    (hbudget : c + w * Lf + k + (1 + infl) * m = (1 + r) * k + w + m)
    (hY : Y = w * Ly + (r + δ) * K) (hL : Ly + Lf = 1) (hG : G = infl * M) (hM : M = m)
    (hK : K = k) (hC : C = c) : Y = G + δ * K + C := by
  subst hM hK hC
  rw [hY, hG]
  have : Ly = 1 - Lf := by linarith
  rw [this]
  linarith

end HM.ValueFunctionIteration
