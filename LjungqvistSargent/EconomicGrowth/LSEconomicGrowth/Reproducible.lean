/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSEconomicGrowth.Spillover

/-!
# All factors reproducible: the one-sector model

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §15.5.1 (pp. 639–640):
human capital `X_t` is produced like physical capital, with depreciation rates `δ_X`, `δ_K`.

* **Equal returns** (15.5.3): `F₁ − δ_K = F₂ − δ_X` reads `f(K̂) − (1 + K̂)f′(K̂) = δ_X − δ_K`
  (`repro_returns_equal`). Footnote 5: the left side is strictly increasing (`repro_lhs_strictMono`,
  proved from concavity, without `f″`), tends to `−∞` at `0` and `+∞` at `∞`, so (15.5.3) has a
  unique root (`eq_15_5_3`); the alternative expression `(1 + X̂)g′(X̂) − g(X̂)` with
  `F = Kg(X/K)` is the same function (`fn_5_g`).
* **Growth** (15.5.4) (`eq_15_5_4`), and footnote 6: with `F(K, X) = F̃(2K, 2X)`, `K̂* = 1` and
  `δ_K = δ_X`, (15.5.4) equals the planner's (15.4.3) for `F̃` (`fn_6`).
* **Pareto optimality** (p. 640): the balanced path `K_t = K̂*X_t`, `X_t = X₀γᵗ` with
  `γ^σ = β(f′(K̂*) + 1 − δ_K)` and `βγ^{1−σ} < 1` is catching-up optimal for the planner
  `C_t + K_{t+1} + X_{t+1} = F(K_t, X_t) + (1 − δ_K)K_t + (1 − δ_X)X_t` (`repro_bgp_optimal`),
  from `euler_tvc_sufficient` on `ℝ × ℝ`.
-/

namespace LS.EconomicGrowth

open Filter Topology

/-- LS, p. 639: equality of the net returns `F₁ − δ_K = F₂ − δ_X`, with (15.2.5), is (15.5.3):
`f(K̂) − (1 + K̂)f′(K̂) = δ_X − δ_K`. -/
theorem repro_returns_equal (T : Tech) {k δK δX : ℝ} :
    T.df k - δK = (T.f k - T.df k * k) - δX ↔ T.f k - (1 + k) * T.df k = δX - δK := by
  constructor <;> intro h <;> linarith

/-- LS, footnote 5, p. 639: the left side of (15.5.3), `f(K̂) − (1 + K̂)f′(K̂) = F₂ − F₁`, is
strictly increasing (the wage rises and the rental falls with `K̂`). -/
theorem repro_lhs_strictMono (T : Tech) :
    StrictMonoOn (fun k => T.f k - (1 + k) * T.df k) (Set.Ioi 0) := by
  intro a ha b hb hab
  have h1 := basics_wage_strictMono T ha hb hab
  have h2 := T.df_anti ha hb hab
  simp only at h1 ⊢
  linarith

/-- LS, (15.5.3) and footnote 5, p. 639: for any depreciation rates there is a unique `K̂* > 0`
with `f(K̂*) − (1 + K̂*)f′(K̂*) = δ_X − δ_K`. -/
theorem eq_15_5_3 (T : Tech) (δK δX : ℝ) :
    ∃! k, 0 < k ∧ T.f k - (1 + k) * T.df k = δX - δK := by
  refine basics_exists_unique_root (fun k hk => ?_) (repro_lhs_strictMono T) ?_ ?_
  · exact ((basics_f_cont T k hk).sub (((continuousWithinAt_const).add
      continuousWithinAt_id).mul (T.df_cont k hk)))
  · obtain ⟨a, ha, ha1⟩ := ((T.inada_zero.eventually (eventually_gt_atTop
      (T.f 1 - 1 * T.df 1 - (δX - δK)))).and
        (Ioo_mem_nhdsGT one_pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo 0 1)).exists
    refine ⟨a, ha1.1, ?_⟩
    have := basics_wage_strictMono T ha1.1 (Set.mem_Ioi.2 one_pos) ha1.2
    simp only at this ⊢
    linarith
  · have hlim : Tendsto (fun k => (T.f k - k * T.df k) + -T.df k) atTop atTop := by
      have := T.wage_top.atTop_add T.inada_top.neg
      simpa using this
    obtain ⟨b, hb, hb0⟩ := ((hlim.eventually (eventually_gt_atTop (δX - δK))).and
      (eventually_gt_atTop 0)).exists
    refine ⟨b, hb0, ?_⟩
    linarith

/-- LS, footnote 5, p. 639: writing `F(K, X) = Kg(X̂)`, `X̂ = X/K`, so `g(y) = yf(1/y)`, the left
side of (15.5.3) is `(1 + X̂)g′(X̂) − g(X̂)` at `X̂ = 1/K̂`. -/
theorem fn_5_g (T : Tech) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => y * T.f (1 / y)) (T.f (1 / y) - T.df (1 / y) / y) y ∧
      (1 + y) * (T.f (1 / y) - T.df (1 / y) / y) - y * T.f (1 / y) =
        T.f (1 / y) - (1 + 1 / y) * T.df (1 / y) := by
  refine ⟨?_, by field_simp; ring⟩
  have hin : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / y ^ 2)) y := by
    have := hasDerivAt_inv hy.ne'
    simpa [one_div] using this
  have hc := (T.hasDerivAt (1 / y) (by positivity)).comp y hin
  have h := (hasDerivAt_id' y).mul hc
  have e : 1 * (T.f ∘ fun x : ℝ => 1 / x) y + y * (T.df (1 / y) * -(1 / y ^ 2)) =
      T.f (1 / y) - T.df (1 / y) / y := by simp only [Function.comp_apply]; field_simp; ring
  rw [e] at h
  exact h

/-- LS, (15.5.4), p. 640: substituting `f′(K̂*)` from (15.5.3) into (15.2.9),
`β[f′(K̂*) + 1 − δ_K] = β[f(K̂*)/(1 + K̂*) + 1 − (δ_X + K̂*δ_K)/(1 + K̂*)]`. -/
theorem eq_15_5_4 (T : Tech) {k δK δX β : ℝ} (hk : 0 < k)
    (h : T.f k - (1 + k) * T.df k = δX - δK) :
    β * (T.df k + 1 - δK) = β * (T.f k / (1 + k) + 1 - (δX + k * δK) / (1 + k)) := by
  have hk1 : (1 + k) ≠ 0 := by positivity
  have : T.df k = (T.f k - δX + δK) / (1 + k) := by
    rw [eq_div_iff hk1]; linarith
  rw [this]
  field_simp
  ring

/-- LS, footnote 6, p. 640: if `F(K, X) = F̃(2K, 2X)` (both constant-returns, `F = Xf(K/X)`,
`F̃ = Xf̃(K/X)`) then `f = 2f̃`; and with `K̂* = 1` and `δ_K = δ_X = δ` the one-sector growth
rate (15.5.4) equals the spillover planner's (15.4.3) for `f̃`. -/
theorem fn_6 {f ft : ℝ → ℝ} (hF : ∀ K X, 0 < X → crsF f K X = crsF ft (2 * K) (2 * X))
    {δ β : ℝ} :
    (∀ k, f k = 2 * ft k) ∧
      β * (f 1 / (1 + 1) + 1 - (δ + 1 * δ) / (1 + 1)) = β * (ft 1 + 1 - δ) := by
  have hf : ∀ k, f k = 2 * ft k := fun k => by
    have := hF k 1 one_pos
    simp only [crsF] at this
    rw [div_one, one_mul, mul_div_mul_left _ _ (two_ne_zero), div_one] at this
    linarith
  refine ⟨hf, ?_⟩
  rw [hf 1]
  ring

/-- LS, p. 640: **the one-sector balanced path is Pareto optimal.** With `K̂* = k > 0` solving
(15.5.3), `γ > 0` with `γ^σ = β(f′(k) + 1 − δ_K)` and `βγ^{1−σ} < 1`, the path
`(K_t, X_t) = (kX₀γᵗ, X₀γᵗ)` is feasible and catching-up optimal for
`max ∑βᵗu(C_t)`, `C_t = F(K_t, X_t) + (1 − δ_K)K_t + (1 − δ_X)X_t − K_{t+1} − X_{t+1} > 0`. -/
theorem repro_bgp_optimal (T : Tech) {σ β δK δX γ k X0 : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β)
    (hγ : 0 < γ) (hfin : β * γ ^ (1 - σ) < 1) (hk : 0 < k)
    (h553 : T.f k - (1 + k) * T.df k = δX - δK) (heq : γ ^ σ = β * (T.df k + 1 - δK))
    (hX0 : 0 < X0) :
    let G : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {x | 0 < x.1.1 ∧ 0 < x.1.2 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
      x.2.1 + x.2.2 < crsF T.f x.1.1 x.1.2 + (1 - δK) * x.1.1 + (1 - δX) * x.1.2}
    let F : ℝ × ℝ → ℝ × ℝ → ℝ := fun x x' =>
      lsU σ (crsF T.f x.1 x.2 + (1 - δK) * x.1 + (1 - δX) * x.2 - x'.1 - x'.2)
    let xs : ℕ → ℝ × ℝ := fun t => (k * (X0 * γ ^ t), X0 * γ ^ t)
    (∀ t, (xs t, xs (t + 1)) ∈ G) ∧ DPExtensions.EulerTransversality.CatchingUp G F β xs := by
  intro G F xs
  set R := T.df k + 1 - δK with hR
  obtain ⟨hγR, hR0, hgs⟩ := basics_gamma_lt hβ hγ hfin heq
  have hRX : T.f k - T.df k * k + 1 - δX = R := by simp only [hR]; linarith
  set X : ℕ → ℝ := fun t => X0 * γ ^ t with hXdef
  have hX : ∀ t, 0 < X t := fun t => by positivity
  have hXs : ∀ t, X (t + 1) = γ * X t := fun t => by simp only [X, pow_succ]; ring
  set cb := (1 + k) * (R - γ) with hcb
  have hcb0 : 0 < cb := mul_pos (by linarith) (by linarith)
  have hcons : ∀ t, crsF T.f (k * X t) (X t) + (1 - δK) * (k * X t) + (1 - δX) * X t -
      k * X (t + 1) - X (t + 1) = cb * X t := fun t => by
    simp only [crsF]
    rw [mul_div_cancel_right₀ k (hX t).ne', hXs t]
    simp only [hcb, hR]
    linear_combination X t * h553
  have hcpos : ∀ t, 0 < cb * X t := fun t => mul_pos hcb0 (hX t)
  set m : ℕ → ℝ := fun t => (cb * X t) ^ (-σ) with hm
  have hm1 : ∀ t, m (t + 1) = γ ^ (-σ) * m t := fun t => by
    simp only [hm, hXs t]
    rw [show cb * (γ * X t) = γ * (cb * X t) by ring, Real.mul_rpow hγ.le (hcpos t).le]
  have hmpos : ∀ t, 0 < m t := fun t => Real.rpow_pos_of_pos (hcpos t) _
  refine ⟨fun t => ⟨mul_pos hk (hX t), hX t, mul_pos hk (hX (t + 1)), hX (t + 1), ?_⟩, ?_⟩
  · have := hcons t
    simp only [xs] at this ⊢
    linarith [hcpos t]
  refine DPExtensions.EulerTransversality.euler_tvc_sufficient hβ.le
    (p := fun t => (m t * R) • LinearMap.fst ℝ ℝ ℝ +
      (m t * (T.f k - T.df k * k + 1 - δX)) • LinearMap.snd ℝ ℝ ℝ)
    (q := fun t => (-m t) • (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ))
    (fun t a b hab => ?_) (fun t v => ?_) (fun x hx t => ?_) ?_ |>.1
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul, Prod.fst_sub, Prod.snd_sub, F, xs]
    obtain ⟨ha1, ha2, -, -, hab⟩ := hab
    simp only at ha1 ha2 hab
    have hu := basics_lsU_le hσ (hcpos t) (by linarith :
      0 < crsF T.f a.1 a.2 + (1 - δK) * a.1 + (1 - δX) * a.2 - b.1 - b.2)
    have hs := basics_crs_supergradient T (mul_pos hk (hX t)) (hX t) ha1 ha2
    rw [mul_div_cancel_right₀ k (hX t).ne'] at hs
    have := mul_le_mul_of_nonneg_left hs (hmpos t).le
    have hmt : m t = (cb * X t) ^ (-σ) := rfl
    rw [← hmt] at hu
    rw [show X0 * γ ^ (t + 1) = X (t + 1) from rfl, show X0 * γ ^ t = X t from rfl, hcons t]
    have e2 := congrArg (fun y => m t * y) (hcons t)
    simp only [hR]
    linarith
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
    rw [hm1, hRX]
    linear_combination (m t * (v.1 + v.2)) * hgs
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
    have hxt : 0 < (x t).1 ∧ 0 < (x t).2 := by
      rcases t with _ | t
      · rw [hx.1]; exact ⟨mul_pos hk (hX 0), hX 0⟩
      · exact ⟨(hx.2 t).2.2.1, (hx.2 t).2.2.2.1⟩
    rw [hRX]
    exact add_nonneg (mul_nonneg (mul_nonneg (hmpos t).le hR0.le) hxt.1.le)
      (mul_nonneg (mul_nonneg (hmpos t).le hR0.le) hxt.2.le)
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
    have hmt : ∀ t, m t = m 0 * (γ ^ (-σ)) ^ t := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [hm1, ih, pow_succ]; ring
    refine (basics_tvc_geometric hβ hγ hR0 hgs hγR (m 0 * R * ((k + 1) * X0))).congr
      fun t => ?_
    rw [hmt t, hRX]
    simp only [xs, mul_pow]
    ring

end LS.EconomicGrowth
