/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSEconomicGrowth.Romer1990

/-!
# Exercises of Chapter 15

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, Exercises 15.1–15.6
(pp. 654–659), all donated by Rodolfo Manuelli. The analytic parts are proved.

* **15.1** (productive government spending): the interior first-order conditions
  (`exercise_15_1_a_static`, `exercise_15_1_a_euler`, from the perturbation lemma
  `ex15_euler_of_localMax`), the steady state (`exercise_15_1_b`), comparative statics in `β` for
  Cobb–Douglas (`exercise_15_1_c`), and `I/Y = αδ/(ρ + δ)`, `G/Y = η` independent of `z`
  (`exercise_15_1_d`).
* **15.2** (leisure): the capital–labour ratio is unique and independent of `g`
  (`exercise_15_2_a`); the marginal rate of substitution (`exercise_15_2_b_mrs`) and Cobb–Douglas
  employment in closed form (`exercise_15_2_b`); without government spending employment does not
  depend on `z` and output rises with `z`, with `g > 0` employment falls with productivity, and
  higher `z` raises `k/n` (`exercise_15_2_b_z`, `exercise_15_2_b_kappa`); `g` never raises `k/n`,
  but raises employment and output per capita when `µ < 1` (`exercise_15_2_c`).
* **15.3** (vintage capital): the steady state exists and is unique (`exercise_15_3_b`); with
  strictly concave utility no period-two cycle satisfies the Euler equations
  (`exercise_15_3_c_no_cycle`); with linear utility period-two cycles are optimal
  (`exercise_15_3_c_cycle`, an instance `exercise_15_3_c_example`).
* **15.4** (excess capacity): the optimal utilisation rule (`exercise_15_4_a`); at the steady
  state capital is fully utilised (`exercise_15_4_bc`), and no steady state has idle capacity
  (`exercise_15_4_idle`); utilisation is full at every productivity level (`exercise_15_4_d`).
* **15.5** (heterogeneity): the steady-state interest rate is `β⁻¹ − 1` whatever the `uᵢ`
  (`exercise_15_5_b_i`); consumption mirrors initial wealth, `cᵢ = rkᵢ₀ + w`
  (`exercise_15_5_b_ii`); the policy experiments (`exercise_15_5_c`).
* **15.6** (taxes): the second planner's Euler equation and steady state (`exercise_15_6_a`);
  a lower tax rate raises steady-state capital, output and consumption (`exercise_15_6_b`); the
  competitive version: the after-tax return is `β⁻¹ − 1 + δ` and the pre-tax rental falls with
  the tax rate (`exercise_15_6_c`).

Not formalised: global convergence in 15.6(a) and the transition in 15.6(b) (dynamics of an
equilibrium with distorting taxes, beyond the text, deferred).
-/

namespace LS.EconomicGrowth

open Filter Topology

/-- **The two-period perturbation** (the Euler equation as a necessary condition): if
`ε ↦ u(a − ε) + βu(b + F(ε))` has a local maximum at `0`, with `F(0) = 0`, `F′(0) = R`, then
`u′(a) = βu′(b)R`. -/
theorem ex15_euler_of_localMax {u : ℝ → ℝ} {F : ℝ → ℝ} {ua ub β a b R : ℝ}
    (hua : HasDerivAt u ua a) (hub : HasDerivAt u ub b) (hF : HasDerivAt F R 0) (hF0 : F 0 = 0)
    (hmax : IsLocalMax (fun e => u (a - e) + β * u (b + F e)) 0) : ua = β * ub * R := by
  have h1 : HasDerivAt (fun e => u (a - e)) (ua * (-1)) 0 := by
    have hua' : HasDerivAt u ua (a - 0) := by rwa [sub_zero]
    exact hua'.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_sub a)
  have h2 : HasDerivAt (fun e => u (b + F e)) (ub * R) 0 := by
    have hub' : HasDerivAt u ub (b + F 0) := by rwa [hF0, add_zero]
    exact hub'.comp (0 : ℝ) (hF.const_add b)
  have h0 := hmax.hasDerivAt_eq_zero (h1.add (h2.const_mul β))
  linarith

/-- LS, Exercise 15.1(a), p. 654: **the static condition.** If `g ↦ f(k, g) − g` has a local
maximum at an interior `g` with derivative `f_g`, then `f_g(k, g) = 1`; conversely, for `f`
concave in `g`, `f_g(k, g) = 1` makes `g` a global maximiser. -/
theorem exercise_15_1_a_static {h : ℝ → ℝ} {g fg : ℝ} (hd : HasDerivAt h fg g) :
    (IsLocalMax (fun g => h g - g) g → fg = 1) ∧
      (ConcaveOn ℝ Set.univ h → fg = 1 → ∀ g', h g' - g' ≤ h g - g) := by
  refine ⟨fun hmax => ?_, fun hc h1 g' => ?_⟩
  · have := hmax.hasDerivAt_eq_zero (hd.sub (hasDerivAt_id' g))
    linarith
  · have := DPExtensions.EulerTransversality.concave_tangent hc (Set.mem_univ g)
      (Set.mem_univ g') hd
    rw [h1] at this
    linarith

/-- LS, Exercise 15.1(a), p. 654: **the Euler equation.** If moving one unit of consumption from
`t` into `k_{t+1}` (output `f(k_{t+1}, g_{t+1})`, depreciation `δ`) is not locally improving, then
`u′(c_t) = βu′(c_{t+1})[f_k(k_{t+1}, g_{t+1}) + 1 − δ]`. -/
theorem exercise_15_1_a_euler {u f : ℝ → ℝ} {ua ub β δ ct ct1 k fk : ℝ}
    (hua : HasDerivAt u ua ct) (hub : HasDerivAt u ub ct1) (hf : HasDerivAt f fk k)
    (hmax : IsLocalMax (fun e => u (ct - e) + β * u (ct1 + (f (k + e) - f k + (1 - δ) * e)))
      0) :
    ua = β * ub * (fk + 1 - δ) := by
  have hF : HasDerivAt (fun e => f (k + e) - f k + (1 - δ) * e) (fk + (1 - δ)) 0 := by
    have h1 : HasDerivAt (fun e => f (k + e)) fk 0 := by
      have hf' : HasDerivAt f fk (k + 0) := by rwa [add_zero]
      exact hf'.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add k) |>.congr_deriv (mul_one _)
    exact (h1.sub_const (f k)).add ((hasDerivAt_id' (0 : ℝ)).const_mul (1 - δ))
      |>.congr_deriv (by ring)
  have := ex15_euler_of_localMax hua hub hF (by simp) hmax
  rw [this]; ring

/-- LS, Exercise 15.1(b), p. 654: **the steady state.** With constant consumption and
`u′(c) > 0`, the Euler equation holds iff `f_k(k, g) = β⁻¹ − (1 − δ)`; together with the static
condition `f_g(k, g) = 1` this characterises the steady state. -/
theorem exercise_15_1_b {uc β δ fk : ℝ} (huc : 0 < uc) (hβ : 0 < β) :
    uc = β * uc * (fk + 1 - δ) ↔ fk = β⁻¹ - (1 - δ) := by
  constructor <;> intro h
  · have : 1 = β * (fk + 1 - δ) := by
      have := mul_right_cancel₀ huc.ne' (show 1 * uc = (β * (fk + 1 - δ)) * uc by linarith)
      exact this
    field_simp; linarith
  · rw [h]; field_simp; ring

/-- LS, Exercise 15.1(d), p. 655: **Cobb–Douglas ratios.** With `f(k, g, z) = zk^αg^η`,
`y = zk^αg^η`, the steady-state conditions `f_g = zηk^αg^{η−1} = 1` and
`f_k = zαk^{α−1}g^η = ρ + δ` (`ρ = β⁻¹ − 1`) give `G/Y = η` and
`I/Y = δk/y = αδ/(ρ + δ)`, independent of the technology level `z`. -/
theorem exercise_15_1_d {z α η ρ δ k g : ℝ} (hη : 0 < η) (hk : 0 < k) (hg : 0 < g)
    (hρδ : 0 < ρ + δ)
    (hfg : z * η * k ^ α * g ^ (η - 1) = 1) (hfk : z * α * k ^ (α - 1) * g ^ η = ρ + δ) :
    g / (z * k ^ α * g ^ η) = η ∧ δ * k / (z * k ^ α * g ^ η) = α * δ / (ρ + δ) ∧
      g = η * (z * k ^ α * g ^ η) ∧ (ρ + δ) * k = α * (z * k ^ α * g ^ η) := by
  rw [Real.rpow_sub_one hg.ne'] at hfg
  rw [Real.rpow_sub_one hk.ne'] at hfk
  have hy1 : g = η * (z * k ^ α * g ^ η) := by
    field_simp at hfg; linarith
  have hy2 : (ρ + δ) * k = α * (z * k ^ α * g ^ η) := by
    field_simp at hfk; linarith
  have hy : 0 < z * k ^ α * g ^ η := pos_of_mul_pos_right (hy1 ▸ hg) hη.le
  refine ⟨?_, ?_, hy1, hy2⟩
  · rw [div_eq_iff hy.ne']; exact hy1
  · rw [div_eq_div_iff hy.ne' hρδ.ne']; linear_combination δ * hy2

/-- LS, Exercise 15.1(c), p. 655: **steady states rise with patience** (Cobb–Douglas,
`0 < α, η`, `α + η < 1`, `z > 0`). If `(kᵢ, gᵢ)` satisfy `gᵢ = ηyᵢ` and `(ρᵢ + δ)kᵢ = αyᵢ` with
`yᵢ = zkᵢ^αgᵢ^η` and `ρ₂ < ρ₁` (`β₁ < β₂`), then `y₁ < y₂`, `g₁ < g₂` and `k₁ < k₂`. -/
theorem exercise_15_1_c {z α η δ ρ₁ ρ₂ k₁ k₂ g₁ g₂ : ℝ} (hz : 0 < z) (hα : 0 < α)
    (hη : 0 < η) (hαη : α + η < 1) (hρ : ρ₂ < ρ₁) (hρδ : 0 < ρ₂ + δ) (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (h1g : g₁ = η * (z * k₁ ^ α * g₁ ^ η)) (h1k : (ρ₁ + δ) * k₁ = α * (z * k₁ ^ α * g₁ ^ η))
    (h2g : g₂ = η * (z * k₂ ^ α * g₂ ^ η)) (h2k : (ρ₂ + δ) * k₂ = α * (z * k₂ ^ α * g₂ ^ η)) :
    z * k₁ ^ α * g₁ ^ η < z * k₂ ^ α * g₂ ^ η ∧ g₁ < g₂ ∧ k₁ < k₂ := by
  -- `y^{1−α−η} = z(α/(ρ + δ))^αη^η`
  have key : ∀ ρ k g : ℝ, 0 < ρ + δ → 0 < k → 0 < g → g = η * (z * k ^ α * g ^ η) →
      (ρ + δ) * k = α * (z * k ^ α * g ^ η) →
      (z * k ^ α * g ^ η) ^ (1 - α - η) = z * (α / (ρ + δ)) ^ α * η ^ η := by
    intro ρ k g hρ hk hg hg' hk'
    set y := z * k ^ α * g ^ η with hy
    have hyp : 0 < y := by rw [hy]; positivity
    have ek : k = α / (ρ + δ) * y := by field_simp; linarith
    have hyy : y = z * (α / (ρ + δ)) ^ α * η ^ η * y ^ (α + η) := by
      conv_lhs => rw [hy, ek, hg']
      rw [Real.mul_rpow (by positivity) hyp.le, Real.mul_rpow hη.le hyp.le,
        Real.rpow_add hyp]
      ring
    have : y ^ (1 - α - η) * y ^ (α + η) = y := by
      rw [← Real.rpow_add hyp]; ring_nf; exact Real.rpow_one y
    have hpos : 0 < y ^ (α + η) := Real.rpow_pos_of_pos hyp _
    exact mul_right_cancel₀ hpos.ne' (this.trans hyy)
  have hρδ₁ : 0 < ρ₁ + δ := by linarith
  have e1 := key ρ₁ k₁ g₁ hρδ₁ hk₁ hg₁ h1g h1k
  have e2 := key ρ₂ k₂ g₂ hρδ hk₂ hg₂ h2g h2k
  have hlt : z * (α / (ρ₁ + δ)) ^ α * η ^ η < z * (α / (ρ₂ + δ)) ^ α * η ^ η := by
    have : (α / (ρ₁ + δ)) ^ α < (α / (ρ₂ + δ)) ^ α :=
      Real.rpow_lt_rpow (by positivity) (div_lt_div_of_pos_left hα hρδ (by linarith)) hα
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left this hz) (Real.rpow_pos_of_pos hη η)
  have hy1 : 0 < z * k₁ ^ α * g₁ ^ η := by positivity
  have hy : z * k₁ ^ α * g₁ ^ η < z * k₂ ^ α * g₂ ^ η := by
    by_contra hc; push Not at hc
    have := Real.rpow_le_rpow (by positivity) hc (by linarith : 0 ≤ 1 - α - η)
    linarith
  refine ⟨hy, by rw [h1g, h2g]; exact mul_lt_mul_of_pos_left hy hη, ?_⟩
  have : (ρ₁ + δ) * k₁ < (ρ₁ + δ) * k₂ := by
    calc (ρ₁ + δ) * k₁ = α * (z * k₁ ^ α * g₁ ^ η) := h1k
      _ < α * (z * k₂ ^ α * g₂ ^ η) := mul_lt_mul_of_pos_left hy hα
      _ = (ρ₂ + δ) * k₂ := h2k.symm
      _ < (ρ₁ + δ) * k₂ := mul_lt_mul_of_pos_right (by linarith) hk₂
  exact lt_of_mul_lt_mul_left this hρδ₁.le

/-- LS, Exercise 15.2(a), p. 655: **the steady-state capital–labour ratio.** With constant
returns `f(k, n) = nf̂(k/n)` (a `Tech`), the Euler equation at a steady state is
`zf̂′(k/n) = β⁻¹ − (1 − δ)`, which has a unique solution `k/n > 0` for `z > 0`, `β ∈ (0, 1)`,
`δ ≥ 0`; it does not involve government spending `g`. -/
theorem exercise_15_2_a (T : Tech) {z β δ : ℝ} (hz : 0 < z) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 ≤ δ) : ∃! κ, 0 < κ ∧ z * T.df κ = β⁻¹ - (1 - δ) := by
  have hy : 0 < (β⁻¹ - (1 - δ)) / z := by
    have : 1 < β⁻¹ := (one_lt_inv₀ hβ).2 hβ1
    exact div_pos (by linarith) hz
  obtain ⟨κ, ⟨hκ, hκ'⟩, hu⟩ := basics_exists_unique_root (g := fun k => -T.df k)
    (T.df_cont.neg) T.df_anti.neg (y := -((β⁻¹ - (1 - δ)) / z))
    (by
      obtain ⟨a, ha, ha0⟩ := ((T.inada_zero.eventually (eventually_gt_atTop
        ((β⁻¹ - (1 - δ)) / z))).and self_mem_nhdsWithin).exists
      exact ⟨a, ha0, by linarith⟩)
    (by
      obtain ⟨b, hb, hb0⟩ := ((T.inada_top.eventually (gt_mem_nhds hy)).and
        (eventually_gt_atTop 0)).exists
      exact ⟨b, hb0, by linarith⟩)
  have hiff : ∀ k, z * T.df k = β⁻¹ - (1 - δ) ↔ -T.df k = -((β⁻¹ - (1 - δ)) / z) := fun k => by
    rw [neg_inj, eq_div_iff hz.ne', mul_comm]
  exact ⟨κ, ⟨hκ, (hiff κ).2 hκ'⟩, fun k hk => hu k ⟨hk.1, (hiff k).1 hk.2⟩⟩

/-- LS, Exercise 15.2(b), p. 655: **Cobb–Douglas employment.** With `f = k^αn^{1−α}`,
`u = [c^µ(1 − n)^{1−µ}]^{1−σ}/(1 − σ)`, let `κ = k/n` solve `zακ^α = (ρ + δ)κ`, `W = zκ^α`
(output per hour), `s = 1 − αδ/(ρ + δ)`. The resource constraint `c = n(W − δκ) − g` and the
labour condition `(1 − µ)c = µ(1 − n)(1 − α)W` (marginal rate of substitution
`(1 − µ)c/(µ(1 − n))` equal to the wage `(1 − α)W`) give
`n = [µ(1 − α)W + (1 − µ)g]/([(1 − µ)s + µ(1 − α)]W)`. -/
theorem exercise_15_2_b {z α μ ρ δ κ W c n g : ℝ} (hα : 0 < α) (hα1 : α < 1) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) (hρ : 0 ≤ ρ) (hρδ : 0 < ρ + δ) (hW : W = z * κ ^ α) (hWp : 0 < W)
    (hfoc : z * α * κ ^ α = (ρ + δ) * κ) (hres : c = n * (W - δ * κ) - g)
    (hlab : (1 - μ) * c = μ * (1 - n) * (1 - α) * W) :
    n = (μ * (1 - α) * W + (1 - μ) * g) /
      (((1 - μ) * (1 - α * δ / (ρ + δ)) + μ * (1 - α)) * W) := by
  have hdk : δ * κ = α * δ / (ρ + δ) * W := by
    rw [hW, div_mul_eq_mul_div, eq_div_iff hρδ.ne']; linear_combination (-δ) * hfoc
  have hs : 0 < (1 - μ) * (1 - α * δ / (ρ + δ)) + μ * (1 - α) := by
    have hd : 0 < 1 - α * δ / (ρ + δ) := by
      rw [sub_pos, div_lt_one hρδ]
      nlinarith [mul_pos (sub_pos.2 hα1) hρδ, mul_nonneg hα.le hρ]
    have : 0 ≤ 1 - μ := by linarith
    nlinarith [mul_pos hμ (by linarith : 0 < 1 - α)]
  rw [eq_div_iff (mul_pos hs hWp).ne']
  rw [hres, hdk] at hlab
  linear_combination hlab

/-- LS, Exercise 15.2(b), p. 655: **the marginal rate of substitution.** For
`u(c, ℓ) = [c^µℓ^{1−µ}]^{1−σ}/(1 − σ)` (`σ ≠ 1`, leisure `ℓ = 1 − n`), with `V = c^µℓ^{1−µ}`,
`u_c = µc^{µ−1}ℓ^{1−µ}V^{−σ}`, `u_ℓ = (1 − µ)c^µℓ^{−µ}V^{−σ}` and
`u_ℓ/u_c = (1 − µ)c/(µℓ)`. -/
theorem exercise_15_2_b_mrs {μ σ c l : ℝ} (hσ : σ ≠ 1) (hμ : 0 < μ) (hc : 0 < c) (hl : 0 < l) :
    HasDerivAt (fun c => (c ^ μ * l ^ (1 - μ)) ^ (1 - σ) / (1 - σ))
        (μ * c ^ (μ - 1) * l ^ (1 - μ) * (c ^ μ * l ^ (1 - μ)) ^ (-σ)) c ∧
      HasDerivAt (fun l => (c ^ μ * l ^ (1 - μ)) ^ (1 - σ) / (1 - σ))
        ((1 - μ) * c ^ μ * l ^ (-μ) * (c ^ μ * l ^ (1 - μ)) ^ (-σ)) l ∧
      ((1 - μ) * c ^ μ * l ^ (-μ) * (c ^ μ * l ^ (1 - μ)) ^ (-σ)) /
        (μ * c ^ (μ - 1) * l ^ (1 - μ) * (c ^ μ * l ^ (1 - μ)) ^ (-σ)) =
        (1 - μ) * c / (μ * l) := by
  have h1 : (1 - σ) ≠ 0 := sub_ne_zero.2 (Ne.symm hσ)
  have hV : 0 < c ^ μ * l ^ (1 - μ) := mul_pos (Real.rpow_pos_of_pos hc _)
    (Real.rpow_pos_of_pos hl _)
  have hexp : 1 - σ - 1 = -σ := by ring
  refine ⟨?_, ?_, ?_⟩
  · have := ((((Real.hasDerivAt_rpow_const (p := μ) (Or.inl hc.ne')).mul_const
      (l ^ (1 - μ))).rpow_const (p := 1 - σ) (Or.inl hV.ne')).div_const (1 - σ))
    rw [hexp] at this
    convert this using 1
    field_simp
  · have := ((((Real.hasDerivAt_rpow_const (p := 1 - μ) (Or.inl hl.ne')).const_mul
      (c ^ μ)).rpow_const (p := 1 - σ) (Or.inl hV.ne')).div_const (1 - σ))
    rw [hexp, show 1 - μ - 1 = -μ by ring] at this
    convert this using 1
    field_simp
  · have hVs : 0 < (c ^ μ * l ^ (1 - μ)) ^ (-σ) := Real.rpow_pos_of_pos hV _
    have e1 : c ^ (μ - 1) = c ^ μ / c := Real.rpow_sub_one hc.ne' μ
    have e2 : l ^ (1 - μ) = l * l ^ (-μ) := by
      rw [show 1 - μ = 1 + -μ by ring, Real.rpow_add hl, Real.rpow_one]
    have hcm : 0 < c ^ μ := Real.rpow_pos_of_pos hc _
    have hlm : 0 < l ^ (-μ) := Real.rpow_pos_of_pos hl _
    rw [e1, e2]
    field_simp

/-- LS, Exercise 15.2(b), p. 655: **effect of productivity.** With `D > 0`, employment
`n(W) = [µ(1 − α)W + (1 − µ)g]/(DW)` is independent of `W` (so of `z`) when `g = 0`, and output
per capita `Wn(W)` then rises with `W`; with `g > 0` and `µ < 1`, employment falls with `W`.
Higher `z` raises `κ = k/n` and `W` (`z₁ < z₂` with `z_iακ_i^{α−1} = ρ + δ` gives `κ₁ < κ₂`). -/
theorem exercise_15_2_b_z {α μ D g W₁ W₂ : ℝ} (hα1 : α < 1) (hμ : 0 < μ) (hμ1 : μ < 1)
    (hD : 0 < D) (hW₁ : 0 < W₁) (hW : W₁ < W₂) :
    (g = 0 → (μ * (1 - α) * W₁ + (1 - μ) * g) / (D * W₁) =
        (μ * (1 - α) * W₂ + (1 - μ) * g) / (D * W₂) ∧
      W₁ * ((μ * (1 - α) * W₁ + (1 - μ) * g) / (D * W₁)) <
        W₂ * ((μ * (1 - α) * W₂ + (1 - μ) * g) / (D * W₂))) ∧
    (0 < g → (μ * (1 - α) * W₂ + (1 - μ) * g) / (D * W₂) <
        (μ * (1 - α) * W₁ + (1 - μ) * g) / (D * W₁)) := by
  have hW₂ : 0 < W₂ := by linarith
  have hb : 0 < μ * (1 - α) := mul_pos hμ (by linarith)
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · subst hg
    refine ⟨by field_simp; ring, ?_⟩
    field_simp
    nlinarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (mul_pos (by linarith : 0 < 1 - μ) hg) (mul_pos hD (by linarith :
      0 < W₂ - W₁))]

/-- LS, Exercise 15.2(b): **higher productivity raises `k/n`.** If `z_iακ_i^{α−1} = ρ + δ > 0`
with `0 < α < 1` and `0 < z₁ < z₂`, then `κ₁ < κ₂`. -/
theorem exercise_15_2_b_kappa {z₁ z₂ α ρ δ κ₁ κ₂ : ℝ} (hz₁ : 0 < z₁) (hz : z₁ < z₂)
    (hα0 : 0 < α) (hα1 : α < 1) (hκ₂ : 0 < κ₂)
    (h₁ : z₁ * α * κ₁ ^ (α - 1) = ρ + δ) (h₂ : z₂ * α * κ₂ ^ (α - 1) = ρ + δ) : κ₁ < κ₂ := by
  by_contra hc; push Not at hc
  have h3 : κ₁ ^ (α - 1) ≤ κ₂ ^ (α - 1) := Real.rpow_le_rpow_of_nonpos hκ₂ hc (by linarith)
  have h4 : 0 < κ₂ ^ (α - 1) := Real.rpow_pos_of_pos hκ₂ _
  nlinarith [mul_lt_mul_of_pos_right hz (mul_pos hα0 h4), mul_le_mul_of_nonneg_left h3
    (mul_pos hz₁ hα0).le]

/-- LS, Exercise 15.2(c), p. 655: **government spending.** The steady-state `k/n` solves
`zf̂′(k/n) = β⁻¹ − (1 − δ)` (Exercise 15.2(a)), which does not involve `g`: two steady states
with different `g` have the same `k/n`, so no condition makes `g` raise it. With Cobb–Douglas
and `µ < 1`, employment `n(g) = [µ(1 − α)W + (1 − µ)g]/(DW)` and output per capita `Wn(g)`
strictly increase with `g` (the income effect on leisure). -/
theorem exercise_15_2_c (T : Tech) {z β δ κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (h₁ : z * T.df κ₁ = β⁻¹ - (1 - δ)) (h₂ : z * T.df κ₂ = β⁻¹ - (1 - δ)) (hz : 0 < z)
    {α μ D W g₁ g₂ : ℝ} (hμ1 : μ < 1) (hD : 0 < D) (hW : 0 < W) (hg : g₁ < g₂) :
    κ₁ = κ₂ ∧
      (μ * (1 - α) * W + (1 - μ) * g₁) / (D * W) < (μ * (1 - α) * W + (1 - μ) * g₂) / (D * W) ∧
      W * ((μ * (1 - α) * W + (1 - μ) * g₁) / (D * W)) <
        W * ((μ * (1 - α) * W + (1 - μ) * g₂) / (D * W)) := by
  have hk : κ₁ = κ₂ := by
    have : T.df κ₁ = T.df κ₂ := mul_left_cancel₀ hz.ne' (h₁.trans h₂.symm)
    exact T.df_anti.injOn hκ₁ hκ₂ this
  have hlt : (μ * (1 - α) * W + (1 - μ) * g₁) / (D * W) <
      (μ * (1 - α) * W + (1 - μ) * g₂) / (D * W) :=
    div_lt_div_of_pos_right (by nlinarith) (mul_pos hD hW)
  exact ⟨hk, hlt, mul_lt_mul_of_pos_left hlt hW⟩

/-- LS, Exercise 15.3(b), p. 656: **the vintage steady state.** With `c + k′ = zf(k + k₋₁)` the
Euler equation `u′(c_t) = βzf′(K_{t+1})u′(c_{t+1}) + β²zf′(K_{t+2})u′(c_{t+2})` at a steady
state (`K = 2k`) reads `(β + β²)zf′(2k) = 1`, which has a unique solution `k > 0`. -/
theorem exercise_15_3_b (T : Tech) {z β : ℝ} (hz : 0 < z) (hβ : 0 < β) :
    ∃! k, 0 < k ∧ (β + β ^ 2) * z * T.df (2 * k) = 1 := by
  have hc : 0 < (β + β ^ 2) * z := by positivity
  obtain ⟨K, ⟨hK, hK'⟩, hu⟩ := basics_exists_unique_root (g := fun k => -T.df k)
    (T.df_cont.neg) T.df_anti.neg (y := -(1 / ((β + β ^ 2) * z)))
    (by
      obtain ⟨a, ha, ha0⟩ := ((T.inada_zero.eventually (eventually_gt_atTop
        (1 / ((β + β ^ 2) * z)))).and self_mem_nhdsWithin).exists
      exact ⟨a, ha0, by linarith⟩)
    (by
      obtain ⟨b, hb, hb0⟩ := ((T.inada_top.eventually (gt_mem_nhds
        (by positivity : (0 : ℝ) < 1 / ((β + β ^ 2) * z)))).and (eventually_gt_atTop 0)).exists
      exact ⟨b, hb0, by linarith⟩)
  have hiff : ∀ k, (β + β ^ 2) * z * T.df k = 1 ↔ -T.df k = -(1 / ((β + β ^ 2) * z)) :=
    fun k => by rw [neg_inj, eq_div_iff hc.ne', mul_comm]
  refine ⟨K / 2, ⟨by positivity, ?_⟩, fun k hk => ?_⟩
  · rw [mul_div_cancel₀ K two_ne_zero]; exact (hiff K).2 hK'
  · have := hu (2 * k) ⟨by linarith [hk.1], (hiff _).1 hk.2⟩
    linarith

/-- LS, Exercise 15.3(c), p. 656: **no period-two cycles with strictly concave utility.** Along a
period-two path `(k^o, k^e, k^o, …)` total capital `K = k^o + k^e` is constant, so
`m = zf′(K)` is constant. If the Euler equations
`u′(c_o) = βmu′(c_e) + β²mu′(c_o)` and `u′(c_e) = βmu′(c_o) + β²mu′(c_e)` hold with `u′`
injective (`u` strictly concave), `m > 0` and `β ∈ (0, 1)`, then `c_o = c_e`,
`(β + β²)m = 1` (the steady-state condition), and by the resource constraints
`c_o + k^e = c_e + k^o` also `k^o = k^e`: the cycle is a steady state. -/
theorem exercise_15_3_c_no_cycle {u' : ℝ → ℝ} {β m co ce ko ke : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hm : 0 < m) (hinj : Set.InjOn u' (Set.Ioi 0)) (hpos : ∀ c, 0 < c → 0 < u' c)
    (hco : 0 < co) (hce : 0 < ce)
    (ho : u' co = β * m * u' ce + β ^ 2 * m * u' co)
    (he : u' ce = β * m * u' co + β ^ 2 * m * u' ce) (hres : co + ke = ce + ko) :
    co = ce ∧ (β + β ^ 2) * m = 1 ∧ ko = ke := by
  have hdiff : (u' co - u' ce) * (1 + β * m * (1 - β)) = 0 := by linear_combination ho - he
  have hne : 1 + β * m * (1 - β) ≠ 0 := by
    have : 0 < β * m * (1 - β) := by have := mul_pos hβ hm; nlinarith
    linarith
  have hu : u' co = u' ce := by
    have := (mul_eq_zero.1 hdiff).resolve_right hne
    linarith
  have hc : co = ce := hinj hco hce hu
  refine ⟨hc, ?_, by rw [hc] at hres; linarith⟩
  have h1 : u' co * (1 - (β + β ^ 2) * m) = 0 := by rw [hu] at ho ⊢; linear_combination ho
  have := (mul_eq_zero.1 h1).resolve_left (hpos co hco).ne'
  linarith

/-- The vintage-capital feasible set with linear utility, in the state `(k_t, k_{t−1})`:
`k_{t+1} > 0`, the second coordinate shifts (`x′.2 = x.1`), positive capital, and
`k_{t+1} ≤ zf(k_t + k_{t−1})`. -/
def ex153G (f : ℝ → ℝ) (z : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {x | x.2.2 = x.1.1 ∧ 0 < x.1.1 ∧ 0 < x.1.2 ∧ 0 < x.2.1 ∧ x.2.1 ≤ z * f (x.1.1 + x.1.2)}

/-- The vintage-capital return with linear utility, `c_t = zf(k_t + k_{t−1}) − k_{t+1}`. -/
noncomputable def ex153F (f : ℝ → ℝ) (z : ℝ) (x x' : ℝ × ℝ) : ℝ := z * f (x.1 + x.2) - x'.1

/-- The alternating path `(k_t, k_{t−1})`: `(k^e, k^o)` at even `t`, `(k^o, k^e)` at odd `t`. -/
def ex153Path (ko ke : ℝ) (t : ℕ) : ℝ × ℝ := if Even t then (ke, ko) else (ko, ke)

/-- LS, Exercise 15.3(c), p. 656: **with linear utility, period-two cycles are optimal.** Let
`u(c) = c`, `β ∈ (0, 1)`, `z > 0`, and `K* > 0` with `(β + β²)zf′(K*) = 1`. Any
`k^o, k^e > 0` with `k^o + k^e = K*` and `max(k^o, k^e) ≤ zf(K*)` give a catching-up optimal
period-two path `(k^e, k^o, k^e, …)`. -/
theorem exercise_15_3_c_cycle (T : Tech) {z β ko ke : ℝ} (hz : 0 < z) (hβ : 0 < β)
    (hβ1 : β < 1) (hko : 0 < ko) (hke : 0 < ke)
    (hK : (β + β ^ 2) * z * T.df (ko + ke) = 1)
    (hfo : ko ≤ z * T.f (ko + ke)) (hfe : ke ≤ z * T.f (ko + ke)) :
    (∀ t, (ex153Path ko ke t, ex153Path ko ke (t + 1)) ∈ ex153G T.f z) ∧
      DPExtensions.EulerTransversality.CatchingUp (ex153G T.f z) (ex153F T.f z) β
        (ex153Path ko ke) := by
  set m := z * T.df (ko + ke) with hm
  have hm0 : 0 < m := mul_pos hz (T.df_pos _ (by linarith))
  have hsum : ∀ t, (ex153Path ko ke t).1 + (ex153Path ko ke t).2 = ko + ke := fun t => by
    unfold ex153Path; split_ifs <;> simp only [add_comm]
  have hshift : ∀ t, (ex153Path ko ke (t + 1)).2 = (ex153Path ko ke t).1 := fun t => by
    unfold ex153Path
    rcases Nat.even_or_odd t with h | h
    · have : ¬ Even (t + 1) := Nat.not_even_iff_odd.2 (Even.add_one h)
      simp only [h, this, ↓reduceIte]
    · have : Even (t + 1) := Odd.add_one h
      have h' : ¬ Even t := Nat.not_even_iff_odd.2 h
      simp only [h', this, ↓reduceIte]
  have hpos1 : ∀ t, 0 < (ex153Path ko ke t).1 := fun t => by
    unfold ex153Path; split_ifs <;> assumption
  have hpos2 : ∀ t, 0 < (ex153Path ko ke t).2 := fun t => by
    unfold ex153Path; split_ifs <;> assumption
  have hle : ∀ t, (ex153Path ko ke t).1 ≤ z * T.f (ko + ke) := fun t => by
    unfold ex153Path; split_ifs <;> assumption
  have hfeas : ∀ t, (ex153Path ko ke t, ex153Path ko ke (t + 1)) ∈ ex153G T.f z := fun t => by
    refine ⟨hshift t, hpos1 t, hpos2 t, hpos1 (t + 1), ?_⟩
    simp only
    rw [hsum t]; exact hle (t + 1)
  refine ⟨hfeas, DPExtensions.EulerTransversality.euler_tvc_sufficient hβ.le
    (p := fun _ => (m + β * m) • LinearMap.fst ℝ ℝ ℝ + m • LinearMap.snd ℝ ℝ ℝ)
    (q := fun _ => (-1 : ℝ) • LinearMap.fst ℝ ℝ ℝ + (-(β * m)) • LinearMap.snd ℝ ℝ ℝ)
    (fun t a b hab => ?_) (fun t v => ?_) (fun x hx t => ?_) ?_ |>.1⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul, Prod.fst_sub, Prod.snd_sub, ex153F]
    obtain ⟨hb2, ha1, ha2, -, -⟩ := hab
    simp only at hb2 ha1 ha2 ⊢
    have ht := DPExtensions.EulerTransversality.concave_tangent T.concave
      (Set.mem_Ioi.2 (by linarith : (0 : ℝ) < ko + ke)) (Set.mem_Ioi.2 (by linarith :
        (0 : ℝ) < a.1 + a.2)) (T.hasDerivAt _ (by linarith))
    have ht' : z * T.f (a.1 + a.2) ≤ z * T.f (ko + ke) + m * (a.1 + a.2 - (ko + ke)) := by
      have := mul_le_mul_of_nonneg_left ht hz.le
      simp only [hm]
      linarith
    have e1 := hsum t
    have e2 := hshift t
    have e3 : m * (ex153Path ko ke t).1 + m * (ex153Path ko ke t).2 = m * (ko + ke) := by
      rw [← e1]; ring
    rw [hsum t, hb2, e2]
    linarith
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
    linear_combination v.1 * hK
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
    have hxt : 0 < (x t).1 ∧ 0 < (x t).2 := by
      rcases t with _ | t
      · rw [hx.1]; exact ⟨hpos1 0, hpos2 0⟩
      · exact ⟨(hx.2 t).2.2.2.1, by rw [(hx.2 t).1]; exact (hx.2 t).2.1⟩
    exact add_nonneg (mul_nonneg (add_nonneg hm0.le (mul_nonneg hβ.le hm0.le)) hxt.1.le)
      (mul_nonneg hm0.le hxt.2.le)
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
    have hb : ∀ t, (m + β * m) * (ex153Path ko ke t).1 + m * (ex153Path ko ke t).2 ≤
        (m + β * m + m) * (ko + ke) := fun t => by
      have h1 : (ex153Path ko ke t).1 ≤ ko + ke := by linarith [hsum t, hpos2 t]
      have h2 : (ex153Path ko ke t).2 ≤ ko + ke := by linarith [hsum t, hpos1 t]
      nlinarith [mul_le_mul_of_nonneg_left h1 (add_nonneg hm0.le (mul_nonneg hβ.le hm0.le)),
        mul_le_mul_of_nonneg_left h2 hm0.le]
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).mul_const
      ((m + β * m + m) * (ko + ke))
    rw [zero_mul] at hlim
    refine squeeze_zero (fun t => ?_) (fun t => ?_) hlim
    · exact mul_nonneg (pow_nonneg hβ.le t) (add_nonneg (mul_nonneg (add_nonneg hm0.le
        (mul_nonneg hβ.le hm0.le)) (hpos1 t).le) (mul_nonneg hm0.le (hpos2 t).le))
    · exact mul_le_mul_of_nonneg_left (hb t) (pow_nonneg hβ.le t)

/-- LS, Exercise 15.3(c): **an example of an optimal cycle**: `f(K) = K^{1/2}`, `β = 1/2`,
`z = 8/3` (so `(β + β²)zf′(1) = 1`), `k^o = 1/4`, `k^e = 3/4`. -/
theorem exercise_15_3_c_example :
    DPExtensions.EulerTransversality.CatchingUp
      (ex153G (cdTech (1 / 2) (by norm_num) (by norm_num)).f (8 / 3))
      (ex153F (cdTech (1 / 2) (by norm_num) (by norm_num)).f (8 / 3)) (1 / 2)
      (ex153Path (1 / 4) (3 / 4)) ∧ (1 / 4 : ℝ) ≠ 3 / 4 := by
  refine ⟨(exercise_15_3_c_cycle (cdTech (1 / 2) (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_).2, by norm_num⟩
  · simp only [(cdTech_f _ _ _).2]
    rw [show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.one_rpow]; norm_num
  · simp only [(cdTech_f _ _ _).1]
    rw [show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.one_rpow]; norm_num
  · simp only [(cdTech_f _ _ _).1]
    rw [show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.one_rpow]; norm_num

/-- LS, Exercise 15.4(a), p. 657: **the utilisation rule.** With `c_t + k_{t+1} =
zf(κ_t) + k_t − δκ_t` and `0 ≤ κ_t ≤ k_t`, the utilisation `κ` maximises `zf(κ) − δκ` on
`[0, k]`: if `zf′(k) ≥ δ`, full utilisation `κ = k` is optimal; if `zf′(κ̄) = δ` with
`κ̄ ≤ k`, then `κ̄` is optimal (idle capacity). -/
theorem exercise_15_4_a {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) {z δ k kb fk fkb : ℝ}
    (hz : 0 < z) (hk : 0 ≤ k) (hdk : HasDerivAt f fk k) (hdkb : HasDerivAt f fkb kb)
    (hkb : 0 ≤ kb) :
    (δ ≤ z * fk → ∀ κ, 0 ≤ κ → κ ≤ k → z * f κ - δ * κ ≤ z * f k - δ * k) ∧
      (z * fkb = δ → ∀ κ, 0 ≤ κ → z * f κ - δ * κ ≤ z * f kb - δ * kb) := by
  refine ⟨fun h κ hκ0 hκk => ?_, fun h κ hκ0 => ?_⟩
  · have ht := DPExtensions.EulerTransversality.concave_tangent hf (Set.mem_Ici.2 hk)
      (Set.mem_Ici.2 hκ0) hdk
    nlinarith [mul_le_mul_of_nonneg_left ht hz.le]
  · have ht := DPExtensions.EulerTransversality.concave_tangent hf (Set.mem_Ici.2 hkb)
      (Set.mem_Ici.2 hκ0) hdkb
    nlinarith [mul_le_mul_of_nonneg_left ht hz.le]

/-- LS, Exercise 15.4(b)–(c), p. 657: **the steady state is fully utilised.** At full
utilisation the return to capital is `zf′(k) + 1 − δ`, and a steady state requires
`zf′(k*) = β⁻¹ − (1 − δ)`; this has a unique solution, and since `β⁻¹ > 1`,
`zf′(k*) > δ`: by part (a) full utilisation `κ = k*` is optimal at the steady state. -/
theorem exercise_15_4_bc (T : Tech) {z β δ : ℝ} (hz : 0 < z) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 ≤ δ) :
    ∃! k, 0 < k ∧ z * T.df k = β⁻¹ - (1 - δ) ∧ δ < z * T.df k :=
  by
  obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := exercise_15_2_a T hz hβ hβ1 hδ
  have : 1 < β⁻¹ := (one_lt_inv₀ hβ).2 hβ1
  exact ⟨k, ⟨hk, hk', by linarith⟩, fun k' h => hu k' ⟨h.1, h.2.1⟩⟩

/-- LS, Exercise 15.4(b): **no steady state with idle capacity.** With `κ < k` an extra machine
is idle and its gross return is `1`, so the Euler equation `u′(c_t) = βu′(c_{t+1})` with
`β < 1` and `u′ > 0` strictly decreasing forces `c_{t+1} < c_t`. -/
theorem exercise_15_4_idle {u' : ℝ → ℝ} {β c c' : ℝ} (hβ1 : β < 1) (hanti : StrictAntiOn u'
    (Set.Ioi 0)) (hpos : 0 < u' c') (hc : 0 < c) (hc' : 0 < c') (heul : u' c = β * u' c') :
    c' < c := by
  have : u' c < u' c' := by nlinarith
  by_contra h; push Not at h
  rcases eq_or_lt_of_le h with e | e
  · rw [e] at this; exact lt_irrefl _ this
  · exact absurd (hanti hc hc' e) (not_lt.2 this.le)

/-- LS, Exercise 15.4(d), p. 657: **utilisation does not explain cross-country differences.**
For any two technology levels `0 < z₁ < z₂` the steady states are fully utilised
(`zᵢf′(kᵢ) > δ`) and `k₁ < k₂`: steady-state output differences come with full utilisation
everywhere. -/
theorem exercise_15_4_d (T : Tech) {z₁ z₂ β δ k₁ k₂ : ℝ} (hz₁ : 0 < z₁) (hz : z₁ < z₂)
    (hβ : 0 < β) (hβ1 : β < 1) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h₁ : z₁ * T.df k₁ = β⁻¹ - (1 - δ)) (h₂ : z₂ * T.df k₂ = β⁻¹ - (1 - δ)) :
    δ < z₁ * T.df k₁ ∧ δ < z₂ * T.df k₂ ∧ k₁ < k₂ := by
  have h1 : 1 < β⁻¹ := (one_lt_inv₀ hβ).2 hβ1
  refine ⟨by linarith, by linarith, ?_⟩
  have hd : T.df k₂ < T.df k₁ := by
    have := T.df_pos k₂ hk₂
    nlinarith [mul_lt_mul_of_pos_right hz this]
  exact (StrictAntiOn.lt_iff_gt T.df_anti hk₂ hk₁).1 hd

/-- LS, Exercise 15.5(b)(i), p. 658: **the steady-state interest rate is independent of the
`uᵢ`.** If household `i` has constant consumption `cᵢ` with `uᵢ′(cᵢ) > 0` and its Euler equation
`uᵢ′(cᵢ) = β(1 + r)uᵢ′(cᵢ)` holds, then `1 + r = β⁻¹`; the steady-state capital then solves
`f′(k) = β⁻¹ − (1 − δ)` uniquely (`eq_15_2_10`): economist A is right. -/
theorem exercise_15_5_b_i (T : Tech) {β δ r : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ)
    {ι : Type*} [Nonempty ι] {ud : ι → ℝ} (hud : ∀ i, 0 < ud i)
    (heul : ∀ i, ud i = β * (1 + r) * ud i) :
    1 + r = β⁻¹ ∧ ∃! k, 0 < k ∧ T.df k = β⁻¹ - (1 - δ) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have h : β * (1 + r) = 1 := by
    have := mul_right_cancel₀ (hud i).ne'
      (show 1 * ud i = β * (1 + r) * ud i by rw [one_mul]; exact heul i)
    linarith
  exact ⟨eq_inv_of_mul_eq_one_right h, (eq_15_2_10 T hβ hβ1 hδ).2⟩

/-- LS, Exercise 15.5(b)(ii), p. 658: **consumption mirrors initial wealth.** In the steady state
(`r > 0`, wage `w`), a household with constant consumption `c` and capital following
`k_{t+1} = (1 + r)k_t + w − c` that satisfies the transversality condition
`(1 + r)^{−t}k_t → 0` has `c = rk₀ + w`. So `cᵢ − cⱼ = r(kᵢ₀ − kⱼ₀)` (economist A is right),
and households with different initial capital never consume the same (B is wrong). -/
theorem exercise_15_5_b_ii {r w c : ℝ} {k : ℕ → ℝ} (hr : 0 < r)
    (hk : ∀ t, k (t + 1) = (1 + r) * k t + w - c)
    (htvc : Tendsto (fun t : ℕ => ((1 + r)⁻¹) ^ t * k t) atTop (𝓝 0)) :
    c = r * k 0 + w := by
  set d := k 0 - (c - w) / r with hd
  have hkt : ∀ t, k t = (1 + r) ^ t * d + (c - w) / r := fun t => by
    induction t with
    | zero => simp [hd]
    | succ t ih => rw [hk t, ih, pow_succ]; field_simp; ring
  have hq0 : 0 ≤ (1 + r)⁻¹ := by positivity
  have hq1 : (1 + r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hlim : Tendsto (fun t : ℕ => ((1 + r)⁻¹) ^ t * k t) atTop (𝓝 (d + 0 * ((c - w) / r))) := by
    refine (tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const
      ((c - w) / r))).congr fun t => ?_
    rw [hkt t, mul_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by linarith), one_pow, one_mul]
  rw [zero_mul, add_zero] at hlim
  have : d = 0 := tendsto_nhds_unique hlim htvc
  rw [hd, sub_eq_zero, eq_div_iff hr.ne'] at this
  linarith

/-- LS, Exercise 15.5(c), p. 658: **the policy experiments at the steady state.** With
`1 + r = β⁻¹` fixed and household `i` paying a lump-sum tax `Tᵢ` (negative for a transfer) or
holding redistributed capital `kᵢ`, its consumption is `cᵢ = rkᵢ + w − Tᵢ`
(`exercise_15_5_b_ii` with income `w − Tᵢ`). Summing over households, aggregate consumption is
`rK + nw − ∑Tᵢ`: (i) redistribution with `K` unchanged and (ii) balanced transfers `∑Tᵢ = 0`
leave aggregates unchanged and only reallocate consumption; (iii) taxes financing a public good
`g = ∑Tᵢ` lower aggregate consumption by exactly `g`, with capital and the interest rate
unchanged. -/
theorem exercise_15_5_c {ι : Type*} (s : Finset ι) {r w : ℝ} (kk T c : ι → ℝ)
    (hc : ∀ i ∈ s, c i = r * kk i + (w - T i)) :
    ∑ i ∈ s, c i = r * ∑ i ∈ s, kk i + s.card * w - ∑ i ∈ s, T i := by
  rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- LS, Exercise 15.6(a), p. 659: **the second planner's Euler equation and steady state.**
Taking `v_t` as given, the perturbation argument gives
`u′(c_t) = βu′(c_{t+1})[(1 − τ)f′(k_{t+1}) + 1 − δ]`; at a steady state this is
`(1 − τ)f′(k*) = β⁻¹ − (1 − δ)`, which has a unique solution for `τ < 1`. -/
theorem exercise_15_6_a (T : Tech) {u : ℝ → ℝ} {ua ub β δ τ ct ct1 k : ℝ}
    (hua : HasDerivAt u ua ct) (hub : HasDerivAt u ub ct1) (hk : 0 < k)
    (hmax : IsLocalMax (fun e => u (ct - e) + β * u (ct1 +
      ((1 - τ) * (T.f (k + e) - T.f k) + (1 - δ) * e))) 0)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτ1 : τ < 1) :
    ua = β * ub * ((1 - τ) * T.df k + 1 - δ) ∧
      ∃! k, 0 < k ∧ (1 - τ) * T.df k = β⁻¹ - (1 - δ) := by
  refine ⟨?_, exercise_15_2_a T (by linarith) hβ hβ1 hδ⟩
  have hF : HasDerivAt (fun e => (1 - τ) * (T.f (k + e) - T.f k) + (1 - δ) * e)
      ((1 - τ) * T.df k + (1 - δ)) 0 := by
    have h1 : HasDerivAt (fun e => T.f (k + e)) (T.df k) 0 := by
      have hf' : HasDerivAt T.f (T.df k) (k + 0) := by rw [add_zero]; exact T.hasDerivAt k hk
      exact hf'.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add k) |>.congr_deriv (mul_one _)
    exact ((h1.sub_const (T.f k)).const_mul (1 - τ)).add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (1 - δ)) |>.congr_deriv (by ring)
  have := ex15_euler_of_localMax hua hub hF (by simp) hmax
  rw [this]; ring

/-- LS, Exercise 15.6(b), p. 659: **a tax cut raises steady-state capital, output and
consumption.** If `(1 − τᵢ)f′(kᵢ) = β⁻¹ − (1 − δ)` with `τ′ = τ₂ < τ₁ = τ` (both in `(0, 1)`),
then `k₁ < k₂`, `f(k₁) < f(k₂)`, investment `δk` does not fall, and consumption
`c = f(k) − δk − g` rises (both steady states are below the golden rule, `f′(kᵢ) > δ`). -/
theorem exercise_15_6_b (T : Tech) {β δ g τ₁ τ₂ k₁ k₂ : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 ≤ δ) (hτ : τ₂ < τ₁) (hτ₂ : 0 < τ₂) (hτ₁ : τ₁ < 1) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h₁ : (1 - τ₁) * T.df k₁ = β⁻¹ - (1 - δ)) (h₂ : (1 - τ₂) * T.df k₂ = β⁻¹ - (1 - δ)) :
    k₁ < k₂ ∧ T.f k₁ < T.f k₂ ∧ δ * k₁ ≤ δ * k₂ ∧
      T.f k₁ - δ * k₁ - g < T.f k₂ - δ * k₂ - g := by
  have hb : 1 < β⁻¹ := (one_lt_inv₀ hβ).2 hβ1
  have hd2 := T.df_pos k₂ hk₂
  have hd1 := T.df_pos k₁ hk₁
  have hlt : T.df k₂ < T.df k₁ := by
    have : (1 - τ₁) * T.df k₂ < (1 - τ₂) * T.df k₂ := mul_lt_mul_of_pos_right (by linarith) hd2
    nlinarith
  have hk : k₁ < k₂ := (StrictAntiOn.lt_iff_gt T.df_anti hk₂ hk₁).1 hlt
  have ht := DPExtensions.EulerTransversality.concave_tangent T.concave (Set.mem_Ioi.2 hk₂)
    (Set.mem_Ioi.2 hk₁) (T.hasDerivAt k₂ hk₂)
  have hgold : δ < T.df k₂ := by
    have : δ < β⁻¹ - (1 - δ) := by linarith
    nlinarith
  refine ⟨hk, by nlinarith, mul_le_mul_of_nonneg_left hk.le hδ, by nlinarith⟩

/-- LS, Exercise 15.6(c), p. 659: **the competitive version.** With households paying the income
tax `τ` on `r_tk_t + w_tn_t` (the book prints `w_t, n_t`), the steady-state Euler equation
`1 = β[(1 − τ)r + 1 − δ]` gives the pre-tax rental `r = (β⁻¹ − 1 + δ)/(1 − τ)`; the after-tax
net return `(1 − τ)r − δ = β⁻¹ − 1` is the same at every tax rate, and a tax cut
`τ′ < τ` lowers the pre-tax rental (when `β⁻¹ − 1 + δ > 0`). -/
theorem exercise_15_6_c {β δ τ τ' : ℝ} (hβ : 0 < β) (hτ : τ < 1) (hτ' : τ' < τ)
    (hpos : 0 < β⁻¹ - 1 + δ) :
    (∀ t r, t < 1 → (1 = β * ((1 - t) * r + 1 - δ) ↔ r = (β⁻¹ - 1 + δ) / (1 - t))) ∧
      (1 - τ) * ((β⁻¹ - 1 + δ) / (1 - τ)) - δ = β⁻¹ - 1 ∧
      (β⁻¹ - 1 + δ) / (1 - τ') < (β⁻¹ - 1 + δ) / (1 - τ) := by
  have h1τ : (1 - τ) ≠ 0 := (sub_pos.2 hτ).ne'
  refine ⟨fun t r ht => ?_, by rw [mul_div_cancel₀ _ h1τ]; ring, ?_⟩
  · have h1 : (1 - t) ≠ 0 := (sub_pos.2 ht).ne'
    have hb := mul_inv_cancel₀ hβ.ne'
    rw [eq_div_iff h1]
    constructor <;> intro h
    · have e : β * (r * (1 - t)) = β * (β⁻¹ - 1 + δ) := by
        rw [show β * (β⁻¹ - 1 + δ) = β * β⁻¹ - β + β * δ by ring, hb]; linarith
      exact mul_left_cancel₀ hβ.ne' e
    · rw [show (1 - t) * r = r * (1 - t) by ring, h,
        show β⁻¹ - 1 + δ + 1 - δ = β⁻¹ by ring, hb]
  · exact div_lt_div_of_pos_left hpos (by linarith) (by linarith)

end LS.EconomicGrowth
