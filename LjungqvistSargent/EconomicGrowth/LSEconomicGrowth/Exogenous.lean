/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSEconomicGrowth.Basics

/-!
# Fixed labour and exogenous growth

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §15.2.1 (p. 635) and
§15.3 (pp. 635–636).

* **Fixed labour** (p. 635): the right side of (15.2.9) tends to `β(1 − δ) < 1` as `K̂ → ∞`, so
  capital accumulation alone cannot sustain growth (`exog_no_growth`); the no-growth steady state
  (15.2.10) exists and is unique (`eq_15_2_10`).
* **Exogenous labour-augmenting growth** `X_t = A_tL`, `A_t = (1 + μ)A_{t−1}`: the steady-state
  ratio of (15.3.1) exists and is unique (`eq_15_3_1`); it rises with `β` and falls with `σ`
  (when `μ > 0`) and with `δ` (`exog_cs_beta`, `exog_cs_sigma`, `exog_cs_delta`).
* **Factor payments** (15.3.2): the wage is `F₂A` (`eq_15_3_2`) and `rK + wL = F(K, AL)`
  (`exog_factor_exhaustion`); if `A` were a factor paid its marginal product, payments would
  exceed output (`exog_A_factor_overpay`), since the wage `F₂` is positive (`exog_wage_pos`).
* **Pareto optimality** (p. 636, "straightforward to verify"): the balanced path with `K̂*` from
  (15.3.1) is catching-up optimal for the planner when `β(1 + μ)^{1−σ} < 1`
  (`exog_bgp_optimal`), by the time-varying Euler–transversality theorem.
-/

namespace LS.EconomicGrowth

open Filter Topology

/-- LS, (15.2.5b): the wage `F₂ = f(K̂) − K̂f′(K̂)` is positive for `K̂ > 0`. -/
theorem exog_wage_pos (T : Tech) {k : ℝ} (hk : 0 < k) : 0 < T.f k - k * T.df k := by
  have hm := basics_wage_strictMono T
  have hk2 : (0 : ℝ) < k / 2 := half_pos hk
  have h0 : (0 : ℝ) ≤ T.f (k / 2) - k / 2 * T.df (k / 2) := by
    refine le_of_tendsto T.wage_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hk2] with e he
    exact (hm he.1 hk2 he.2).le
  have := hm hk2 hk (by linarith)
  simp only at this
  linarith

/-- LS, p. 635: **no sustained growth with fixed labour.** The right side of (15.2.9),
`β(f′(K̂) + 1 − δ)`, tends to `β(1 − δ)` as `K̂ → ∞`, which is below `1`; so consumption
eventually falls if `K̂` grows without bound. -/
theorem exog_no_growth (T : Tech) {β δ : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) :
    Tendsto (fun k => β * (T.df k + 1 - δ)) atTop (𝓝 (β * (1 - δ))) ∧ β * (1 - δ) < 1 := by
  refine ⟨?_, by nlinarith⟩
  have := ((T.inada_top.add_const (1 - δ)).const_mul β)
  rw [zero_add] at this
  exact this.congr fun k => by ring

/-- LS, (15.2.10), p. 635: with fixed labour, a steady state with constant consumption has
`f′(K̂*) = β⁻¹ − (1 − δ)` (by (15.2.9) with `c_{t+1} = c_t`), and such a `K̂* > 0` exists and is
unique for `β ∈ (0, 1)`, `δ ≥ 0`. -/
theorem eq_15_2_10 (T : Tech) {β δ : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) :
    (∀ k c : ℝ, 0 < c → ((c / c) ^ (1 : ℝ) = β * (T.df k + 1 - δ) ↔
      T.df k = β⁻¹ - (1 - δ))) ∧
    ∃! k, 0 < k ∧ T.df k = β⁻¹ - (1 - δ) := by
  refine ⟨fun k c hc => ?_, ?_⟩
  · rw [div_self hc.ne', Real.one_rpow]
    constructor <;> intro h
    · field_simp; linarith
    · rw [h]; field_simp; ring
  · have hy : 0 < β⁻¹ - (1 - δ) := by
      have : 1 < β⁻¹ := (one_lt_inv₀ hβ).2 hβ1
      linarith
    obtain ⟨k, ⟨hk, hk'⟩, huniq⟩ := basics_exists_unique_root (g := fun k => -T.df k)
      (T.df_cont.neg) T.df_anti.neg (y := -(β⁻¹ - (1 - δ)))
      (by
        obtain ⟨a, ha, ha0⟩ := ((T.inada_zero.eventually (eventually_gt_atTop
          (β⁻¹ - (1 - δ)))).and self_mem_nhdsWithin).exists
        exact ⟨a, ha0, by linarith⟩)
      (by
        obtain ⟨b, hb, hb0⟩ := ((T.inada_top.eventually (gt_mem_nhds hy)).and
          (eventually_gt_atTop 0)).exists
        exact ⟨b, hb0, by linarith⟩)
    refine ⟨k, ⟨hk, by linarith⟩, fun k' hk'' => ?_⟩
    exact huniq k' ⟨hk''.1, by linarith [hk''.2]⟩

/-- LS, (15.3.1), p. 636: for `μ ≥ 0`, `σ ≥ 0`, `β ∈ (0, 1)` and `δ ≥ 0` there is a unique
`K̂* > 0` with `(1 + μ)^σ = β[f′(K̂*) + 1 − δ]`. -/
theorem eq_15_3_1 (T : Tech) {β δ σ μ : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ)
    (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) :
    ∃! k, 0 < k ∧ (1 + μ) ^ σ = β * (T.df k + 1 - δ) := by
  have h1 : 1 ≤ (1 + μ) ^ σ := Real.one_le_rpow (by linarith) hσ
  have hy : 0 < (1 + μ) ^ σ / β - (1 - δ) := by
    have : 1 < (1 + μ) ^ σ / β := by rw [lt_div_iff₀ hβ]; linarith
    linarith
  have hiff : ∀ k, (1 + μ) ^ σ = β * (T.df k + 1 - δ) ↔
      -T.df k = -((1 + μ) ^ σ / β - (1 - δ)) := fun k => by
    constructor <;> intro h
    · rw [h]; field_simp; ring
    · have : T.df k = (1 + μ) ^ σ / β - (1 - δ) := by linarith
      rw [this]; field_simp; ring
  obtain ⟨k, ⟨hk, hk'⟩, huniq⟩ := basics_exists_unique_root (g := fun k => -T.df k)
    (T.df_cont.neg) T.df_anti.neg (y := -((1 + μ) ^ σ / β - (1 - δ)))
    (by
      obtain ⟨a, ha, ha0⟩ := ((T.inada_zero.eventually (eventually_gt_atTop
        ((1 + μ) ^ σ / β - (1 - δ)))).and self_mem_nhdsWithin).exists
      exact ⟨a, ha0, by linarith⟩)
    (by
      obtain ⟨b, hb, hb0⟩ := ((T.inada_top.eventually (gt_mem_nhds hy)).and
        (eventually_gt_atTop 0)).exists
      exact ⟨b, hb0, by linarith⟩)
  exact ⟨k, ⟨hk, (hiff k).2 hk'⟩, fun k' hk'' => huniq k' ⟨hk''.1, (hiff k').1 hk''.2⟩⟩

/-- LS, p. 636: **comparative statics in `β`.** A more patient economy (`β₁ < β₂`) has a higher
steady-state ratio `K̂*` in (15.3.1). -/
theorem exog_cs_beta (T : Tech) {β₁ β₂ δ σ μ k₁ k₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ < β₂)
    (hμ : 0 ≤ μ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (h₁ : (1 + μ) ^ σ = β₁ * (T.df k₁ + 1 - δ))
    (h₂ : (1 + μ) ^ σ = β₂ * (T.df k₂ + 1 - δ)) : k₁ < k₂ := by
  have hpos : 0 < (1 + μ) ^ σ := Real.rpow_pos_of_pos (by linarith) σ
  have hR1 : 0 < T.df k₁ + 1 - δ := pos_of_mul_pos_right (h₁ ▸ hpos) hβ₁.le
  have : T.df k₂ < T.df k₁ := by nlinarith
  exact (StrictAntiOn.lt_iff_gt T.df_anti hk₂ hk₁).1 this

/-- LS, p. 636: **comparative statics in `σ`.** With positive growth `μ > 0`, a higher
willingness to substitute (`σ₂ < σ₁`, lower `σ`) gives a higher `K̂*`. -/
theorem exog_cs_sigma (T : Tech) {β δ σ₁ σ₂ μ k₁ k₂ : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (hσ : σ₂ < σ₁) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (h₁ : (1 + μ) ^ σ₁ = β * (T.df k₁ + 1 - δ))
    (h₂ : (1 + μ) ^ σ₂ = β * (T.df k₂ + 1 - δ)) : k₁ < k₂ := by
  have hlt : (1 + μ) ^ σ₂ < (1 + μ) ^ σ₁ := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hσ
  have : T.df k₂ < T.df k₁ := by
    rw [h₁, h₂] at hlt
    have := (mul_lt_mul_iff_of_pos_left hβ).1 hlt
    linarith
  exact (StrictAntiOn.lt_iff_gt T.df_anti hk₂ hk₁).1 this

/-- LS, p. 636: **comparative statics in `δ`.** A more durable capital stock (`δ₂ < δ₁`) gives a
higher `K̂*`. -/
theorem exog_cs_delta (T : Tech) {β δ₁ δ₂ σ μ k₁ k₂ : ℝ} (hβ : 0 < β) (hδ : δ₂ < δ₁)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (h₁ : (1 + μ) ^ σ = β * (T.df k₁ + 1 - δ₁))
    (h₂ : (1 + μ) ^ σ = β * (T.df k₂ + 1 - δ₂)) : k₁ < k₂ := by
  have : T.df k₂ < T.df k₁ := by
    have := h₁.symm.trans h₂
    have := mul_left_cancel₀ hβ.ne' this
    linarith
  exact (StrictAntiOn.lt_iff_gt T.df_anti hk₂ hk₁).1 this

/-- LS, (15.3.2), p. 636: the marginal product of labour in `F(K, A_tL)` is
`w_t = F₂(K_t, X_t)A_t`. -/
theorem eq_15_3_2 (T : Tech) {K A L : ℝ} (hK : 0 < K) (hA : 0 < A) (hL : 0 < L) :
    HasDerivAt (fun L => crsF T.f K (A * L))
      ((T.f (K / (A * L)) - T.df (K / (A * L)) * (K / (A * L))) * A) L := by
  have h := (eq_15_2_5b T hK (mul_pos hA hL)).comp L ((hasDerivAt_id' L).const_mul A)
  rw [mul_one] at h
  exact h

/-- LS, p. 636: **factor payments exhaust output**: `r_tK_t + w_tL = F(K_t, A_tL)` with
`r_t = f′(K̂_t)` and `w_t = F₂A_t`. -/
theorem exog_factor_exhaustion (T : Tech) {K A L : ℝ} (hA : 0 < A) (hL : 0 < L) :
    T.df (K / (A * L)) * K +
      ((T.f (K / (A * L)) - T.df (K / (A * L)) * (K / (A * L))) * A) * L =
      crsF T.f K (A * L) := by
  rw [eq_15_2_3 T (mul_pos hA hL)]
  ring

/-- LS, p. 636: **`A` cannot be a paid factor.** The marginal product of `A` in `F(K, AL)` is
`F₂L`; paying `K`, `L` and `A` their marginal products costs `F + F₂AL > F`. -/
theorem exog_A_factor_overpay (T : Tech) {K A L : ℝ} (hK : 0 < K) (hA : 0 < A) (hL : 0 < L) :
    HasDerivAt (fun A => crsF T.f K (A * L))
      ((T.f (K / (A * L)) - T.df (K / (A * L)) * (K / (A * L))) * L) A ∧
    crsF T.f K (A * L) < T.df (K / (A * L)) * K +
      ((T.f (K / (A * L)) - T.df (K / (A * L)) * (K / (A * L))) * A) * L +
      ((T.f (K / (A * L)) - T.df (K / (A * L)) * (K / (A * L))) * L) * A := by
  refine ⟨?_, ?_⟩
  · have h := (eq_15_2_5b T hK (mul_pos hA hL)).comp A ((hasDerivAt_id' A).mul_const L)
    rw [one_mul] at h
    exact h
  · rw [exog_factor_exhaustion T hA hL]
    have := exog_wage_pos T (div_pos hK (mul_pos hA hL))
    have : 0 < (T.f (K / (A * L)) - T.df (K / (A * L)) * (K / (A * L))) * L * A :=
      mul_pos (mul_pos (by linarith) hL) hA
    linarith

/-- LS, p. 636: **the exogenous-growth balanced path is Pareto optimal.** With
`X_t = A₀γᵗL`, `γ = 1 + μ > 0`, finite utility `βγ^{1−σ} < 1` and `K̂* > 0` solving (15.3.1),
the path `K_t = K̂*X_t` is catching-up optimal for the planner
`max ∑βᵗu(C_t)`, `C_t = F(K_t, X_t) + (1 − δ)K_t − K_{t+1} > 0`. -/
theorem exog_bgp_optimal (T : Tech) {σ β δ γ A0 L k : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β)
    (hγ : 0 < γ) (hfin : β * γ ^ (1 - σ) < 1) (hk : 0 < k)
    (heq : γ ^ σ = β * (T.df k + 1 - δ)) (hA0 : 0 < A0) (hL : 0 < L) :
    let X : ℕ → ℝ := fun t => A0 * γ ^ t * L
    let G : ℕ → Set (ℝ × ℝ) := fun t =>
      {x | 0 < x.1 ∧ 0 < x.2 ∧ x.2 < crsF T.f x.1 (X t) + (1 - δ) * x.1}
    let F : ℕ → ℝ → ℝ → ℝ := fun t K K' => lsU σ (crsF T.f K (X t) + (1 - δ) * K - K')
    let Ks : ℕ → ℝ := fun t => k * X t
    (∀ t, (Ks t, Ks (t + 1)) ∈ G t) ∧
    ∀ x : ℕ → ℝ, x 0 = Ks 0 → (∀ t, (x t, x (t + 1)) ∈ G t) → ∀ ε > 0, ∀ᶠ N in atTop,
      ∑ t ∈ Finset.range N, β ^ t * F t (x t) (x (t + 1)) ≤
        ∑ t ∈ Finset.range N, β ^ t * F t (Ks t) (Ks (t + 1)) + ε := by
  intro X G F Ks
  have hX : ∀ t, 0 < X t := fun t => by positivity
  set R := T.df k + 1 - δ with hR
  have hγs : 0 < γ ^ σ := Real.rpow_pos_of_pos hγ σ
  have hγR : γ < R := by
    have h1 : γ ^ (1 - σ) = γ / γ ^ σ := by rw [Real.rpow_sub hγ, Real.rpow_one]
    rw [h1, heq] at hfin
    have hR0 : 0 < R := by
      by_contra hc; push Not at hc
      nlinarith
    rw [mul_div_assoc', div_lt_one (by positivity)] at hfin
    nlinarith
  have hw := exog_wage_pos T hk
  set c0 := T.f k + (1 - δ) * k - γ * k with hc0def
  have hc0 : 0 < c0 := by
    have : 0 < k * (R - γ) := mul_pos hk (by linarith)
    simp only [hc0def]
    rw [hR] at this
    nlinarith
  have hXs : ∀ t, X (t + 1) = γ * X t := fun t => by simp only [X, pow_succ]; ring
  have hcrs : ∀ t, crsF T.f (Ks t) (X t) = T.f k * X t := fun t => by
    simp only [crsF, Ks]
    rw [mul_div_cancel_right₀ k (hX t).ne']
    ring
  have hcons : ∀ t, crsF T.f (Ks t) (X t) + (1 - δ) * Ks t - Ks (t + 1) = c0 * X t :=
    fun t => by
      rw [hcrs t]
      simp only [Ks, hXs t, hc0def]
      ring
  have hcpos : ∀ t, 0 < c0 * X t := fun t => mul_pos hc0 (hX t)
  set m : ℕ → ℝ := fun t => (c0 * X t) ^ (-σ) with hm
  have hm1 : ∀ t, m (t + 1) = γ ^ (-σ) * m t := fun t => by
    simp only [hm, hXs t]
    rw [show c0 * (γ * X t) = γ * (c0 * X t) by ring, Real.mul_rpow hγ.le (hcpos t).le]
  have hgs : β * R * γ ^ (-σ) = 1 := by
    rw [Real.rpow_neg hγ.le, heq]
    have : 0 < β * R := by rw [← heq]; exact hγs
    have hR0 : 0 < R := pos_of_mul_pos_right this hβ.le
    field_simp
  refine ⟨fun t => ⟨mul_pos hk (hX t), mul_pos hk (hX (t + 1)), ?_⟩, ?_⟩
  · have := hcons t
    simp only at this ⊢
    linarith [hcpos t]
  refine basics_tv_sufficient (E := ℝ) hβ.le
    (p := fun t => (m t * R) • LinearMap.id) (q := fun t => (-m t) • LinearMap.id)
    (fun t a b hab => ?_) (fun t v => ?_) (fun x hx0 hx t => ?_) ?_
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, F]
    obtain ⟨ha, _, hab⟩ := hab
    simp only at ha hab
    have hu := basics_lsU_le hσ (hcpos t) (by linarith :
      0 < crsF T.f a (X t) + (1 - δ) * a - b)
    have hs := basics_crs_supergradient T (mul_pos hk (hX t)) (hX t) ha (hX t)
    rw [sub_self, mul_zero, add_zero] at hs
    have hkX : Ks t / X t = k := by
      have := (hX t).ne'
      simp only [Ks]; field_simp
    simp only [Ks] at hs hkX
    rw [hkX] at hs
    rw [hcons t]
    have hmpos : 0 < (c0 * X t) ^ (-σ) := Real.rpow_pos_of_pos (hcpos t) _
    have := mul_le_mul_of_nonneg_left hs hmpos.le
    have e : crsF T.f (k * X t) (X t) = c0 * X t + Ks (t + 1) - (1 - δ) * Ks t := by
      have := hcons t; simp only [Ks] at this ⊢; linarith
    simp only [Ks] at e
    rw [e] at this
    simp only [hm, Ks, hR]
    nlinarith
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    rw [hm1]
    linear_combination (m t * v) * hgs
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have hxt : 0 < x t := by
      rcases t with _ | t
      · rw [hx0]; exact mul_pos hk (hX 0)
      · exact (hx t).2.1
    have hR0 : 0 < R := by linarith
    exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (hcpos t) _).le hR0.le) hxt.le
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have hr0 : 0 ≤ β * γ ^ (-σ) * γ := by positivity
    have hr1 : β * γ ^ (-σ) * γ < 1 := by
      have : β * γ ^ (-σ) * γ = γ / R := by
        have hR0 : 0 < R := by linarith
        rw [eq_div_iff hR0.ne']; linear_combination γ * hgs
      rw [this, div_lt_one (by linarith)]; exact hγR
    have hmt : ∀ t, m t = m 0 * (γ ^ (-σ)) ^ t := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [hm1, ih, pow_succ]; ring
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
      (m 0 * R * (k * X 0))
    rw [mul_zero] at hlim
    refine hlim.congr fun t => ?_
    rw [hmt t]
    have hKt : Ks t = k * X 0 * γ ^ t := by simp only [Ks, X]; ring
    rw [hKt, mul_pow, mul_pow]
    ring

end LS.EconomicGrowth
