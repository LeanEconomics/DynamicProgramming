/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSEconomicGrowth.Reproducible

/-!
# All factors reproducible: the Uzawa–Lucas two-sector model

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §15.5.2 (pp. 641–643):
`C_t + K_{t+1} = K_t^α(φ_tX_t)^{1−α} + (1 − δ)K_t` (15.5.5a) and
`X_{t+1} − X_t = A(1 − φ_t)X_t` (15.5.5b).

* **Balanced growth**: the Euler equation (15.5.6) (`eq_15_5_6`); (15.5.7) (`eq_15_5_7`), so `C`
  and `K` grow at the same rate (`ul_consumption_capital_same_rate`); human capital grows at the
  same rate too (`ul_human_capital_growth`); (15.5.8) (`eq_15_5_8`); the price of human capital
  is constant (`ul_price_constant`); and (15.5.9), `1 + µ = [β(1 + A)]^{1/σ}` (`eq_15_5_9`).
* **Growth and feasibility** (p. 642): growth is positive iff `β(1 + A) > 1`
  (`ul_growth_pos_iff`; the book's `≥ 1` gives only nonnegative growth), and the feasibility
  restriction `[β(1 + A)]^{1/σ} < 1 + A` is *equivalent* to finite utility
  `β(1 + µ)^{1−σ} < 1` (`ul_feasible_iff_finite`; the book says it "also ensures" it).
* **Pareto optimality** (p. 642): for the general two-sector technology
  `C = BK^αH^{1−α} + (1 − δ)K − K′`, `H = ((1 + A)X − X′)/A = φX`, the balanced path with
  `αB(K/H)^{α−1} = A + δ`, `γ^σ = β(1 + A)`, `1 ≤ γ` and `βγ^{1−σ} < 1` is catching-up optimal
  (`ul_bgp_optimal`), from `euler_tvc_sufficient` with the Cobb–Douglas supergradient. The same
  theorem gives the Romer (1990) planner (module `Romer1990`).
-/

namespace LS.EconomicGrowth

open Filter Topology

/-- LS, (15.5.6), p. 641: the marginal product of capital in `K^α(φX)^{1−α}` is
`αK^{α−1}(φX)^{1−α}`, and the Euler equation (15.2.8) along `c_{t+1} = (1 + µ)c_t` reads
`(1 + µ)^σ = β[αK^{α−1}(φX)^{1−α} + 1 − δ]`. -/
theorem eq_15_5_6 {α σ β δ K H γ c : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hc : 0 < c) :
    HasDerivAt (fun K => K ^ α * H ^ (1 - α)) (α * K ^ (α - 1) * H ^ (1 - α)) K ∧
      (c ^ (-σ) = β * (γ * c) ^ (-σ) * (α * K ^ (α - 1) * H ^ (1 - α) + 1 - δ) ↔
        γ ^ σ = β * (α * K ^ (α - 1) * H ^ (1 - α) + 1 - δ)) := by
  refine ⟨(Real.hasDerivAt_rpow_const (Or.inl hK.ne')).mul_const _, ?_⟩
  rw [eq_15_2_9 hc (mul_pos hγ hc), mul_div_cancel_right₀ γ hc.ne']

/-- LS, (15.5.7), p. 641: dividing (15.5.5a) by `K_t` and using (15.5.6),
`C_t/K_t + K_{t+1}/K_t = [(1 + µ)^σβ⁻¹ − (1 − α)(1 − δ)]/α`. -/
theorem eq_15_5_7 {α σ β δ K H γ C K' : ℝ} (hα : 0 < α) (hβ : 0 < β) (hK : 0 < K)
    (hres : C + K' = K ^ α * H ^ (1 - α) + (1 - δ) * K)
    (h56 : γ ^ σ = β * (α * K ^ (α - 1) * H ^ (1 - α) + 1 - δ)) :
    C / K + K' / K = (γ ^ σ * β⁻¹ - (1 - α) * (1 - δ)) / α := by
  rw [Real.rpow_sub_one hK.ne'] at h56
  rw [h56]
  field_simp
  have : C + K' = K ^ α * H ^ (1 - α) + (1 - δ) * K := hres
  field_simp at this ⊢
  linear_combination α * this

/-- LS, p. 641: with `K_{t+1}/K_t = g` constant and (15.5.7) holding with the same right side in
two periods, `C_t/K_t` is constant, so consumption grows at the rate of capital. -/
theorem ul_consumption_capital_same_rate {C K : ℕ → ℝ} {g r : ℝ} (hK : ∀ t, 0 < K t)
    (hg : ∀ t, K (t + 1) = g * K t) (h57 : ∀ t, C t / K t + K (t + 1) / K t = r) :
    ∀ t, C (t + 1) = g * C t := by
  intro t
  have h1 := h57 t
  have h2 := h57 (t + 1)
  rw [hg t, mul_div_cancel_right₀ g (hK t).ne'] at h1
  rw [hg (t + 1), mul_div_cancel_right₀ g (hK (t + 1)).ne'] at h2
  have : C (t + 1) / K (t + 1) = C t / K t := by linarith
  rw [hg t, div_eq_div_iff (mul_pos (by
    have := hg t; have := hK (t + 1); have := hK t
    nlinarith [this]) (hK t)).ne' (hK t).ne'] at this
  have hg0 : 0 < g := by
    have := hg t; have h1 := hK (t + 1); have h2 := hK t
    rw [this] at h1
    exact pos_of_mul_pos_left h1 h2.le
  field_simp at this
  nlinarith [hK t]

/-- `K^{α−1}H^{1−α} = (H/K)^{1−α}`. -/
theorem ul_mpk_ratio {α K H : ℝ} (hK : 0 < K) (hH : 0 < H) :
    K ^ (α - 1) * H ^ (1 - α) = (H / K) ^ (1 - α) := by
  rw [Real.div_rpow hH.le hK.le, show α - 1 = -(1 - α) by ring, Real.rpow_neg hK.le]
  ring

/-- LS, p. 641: **human capital grows at the rate of physical capital.** If `K′ = (1 + µ)K` and
the marginal product of capital is the same in both periods with constant `φ`,
`K′^{α−1}(φX′)^{1−α} = K^{α−1}(φX)^{1−α}`, then `X′ = (1 + µ)X` (`α < 1`). -/
theorem ul_human_capital_growth {α γ φ K X K' X' : ℝ} (hα : α < 1) (hφ : 0 < φ) (hK : 0 < K)
    (hX : 0 < X) (hX' : 0 < X') (hγ : 0 < γ) (hK' : K' = γ * K)
    (hmpk : K' ^ (α - 1) * (φ * X') ^ (1 - α) = K ^ (α - 1) * (φ * X) ^ (1 - α)) :
    X' = γ * X := by
  have hK'0 : 0 < K' := hK' ▸ mul_pos hγ hK
  rw [ul_mpk_ratio hK'0 (mul_pos hφ hX'), ul_mpk_ratio hK (mul_pos hφ hX)] at hmpk
  have he : (1 - α) ≠ 0 := by linarith
  have h1 := congrArg (fun y => y ^ (1 - α)⁻¹) hmpk
  rw [Real.rpow_rpow_inv (by positivity) he, Real.rpow_rpow_inv (by positivity) he, hK'] at h1
  field_simp at h1
  linarith

/-- LS, (15.5.8), p. 642: with `X_{t+1} − X_t = A(1 − φ)X_t` and `X_{t+1} = (1 + µ)X_t`,
`1 + µ = 1 + A(1 − φ)`. -/
theorem eq_15_5_8 {A φ γ X X' : ℝ} (hX : 0 < X) (h55b : X' - X = A * (1 - φ) * X)
    (hg : X' = γ * X) : γ = 1 + A * (1 - φ) := by
  rw [hg] at h55b
  have := mul_right_cancel₀ hX.ne' (show γ * X = (1 + A * (1 - φ)) * X by linarith)
  exact this

/-- LS, p. 642: equal marginal products of human capital, `p_tA = (1 − α)K_t^α(φX_t)^{−α}`;
along a balanced path (`K` and `X` both grow by `γ > 0`, `φ` constant) the price `p_t` is
constant. -/
theorem ul_price_constant {α A φ γ K X p p' : ℝ} (hA : 0 < A) (hφ : 0 < φ) (hK : 0 < K)
    (hX : 0 < X) (hγ : 0 < γ) (hp : p * A = (1 - α) * K ^ α * (φ * X) ^ (-α))
    (hp' : p' * A = (1 - α) * (γ * K) ^ α * (φ * (γ * X)) ^ (-α)) : p' = p := by
  have e : (γ * K) ^ α * (φ * (γ * X)) ^ (-α) = K ^ α * (φ * X) ^ (-α) := by
    rw [Real.mul_rpow hγ.le hK.le, show φ * (γ * X) = γ * (φ * X) by ring,
      Real.mul_rpow hγ.le (by positivity), Real.rpow_neg hγ.le]
    have : 0 < γ ^ α := Real.rpow_pos_of_pos hγ α
    field_simp
  rw [mul_assoc, e, ← mul_assoc, ← hp] at hp'
  exact mul_right_cancel₀ hA.ne' hp'

/-- LS, (15.5.9), p. 642: with a constant price of human capital, equal returns
`p(1 + A)/p = MPK + 1 − δ` and (15.5.6) give `(1 + µ)^σ = β(1 + A)`, so for `σ > 0`,
`1 + µ = [β(1 + A)]^{1/σ}`. -/
theorem eq_15_5_9 {β σ A p mpk δ γ : ℝ} (hσ : 0 < σ) (hp : 0 < p) (hγ : 0 < γ)
    (hret : p * (1 + A) / p = mpk + 1 - δ) (h56 : γ ^ σ = β * (mpk + 1 - δ)) :
    γ ^ σ = β * (1 + A) ∧ γ = (β * (1 + A)) ^ (1 / σ) := by
  rw [mul_div_cancel_left₀ _ hp.ne'] at hret
  rw [← hret] at h56
  refine ⟨h56, ?_⟩
  rw [← h56, one_div, Real.rpow_rpow_inv hγ.le hσ.ne']

/-- LS, p. 642: the growth rate (15.5.9) is positive iff `β(1 + A) > 1`, nonnegative iff
`β(1 + A) ≥ 1` (the book: "positive as long as `β(1 + A) ≥ 1`"). -/
theorem ul_growth_pos_iff {β σ A : ℝ} (hpos : 0 < β * (1 + A)) (hσ : 0 < σ) :
    (1 < (β * (1 + A)) ^ (1 / σ) ↔ 1 < β * (1 + A)) ∧
      (1 ≤ (β * (1 + A)) ^ (1 / σ) ↔ 1 ≤ β * (1 + A)) :=
  spill_growth_pos_iff hpos hσ

/-- LS, p. 642: with `1 + µ = [β(1 + A)]^{1/σ}`, the feasibility restriction `1 + µ < 1 + A` is
equivalent to finite utility, `β(1 + µ)^{1−σ} < 1`. -/
theorem ul_feasible_iff_finite {β σ A : ℝ} (hβ : 0 < β) (hA : 0 < 1 + A) (hσ : 0 < σ) :
    (β * (1 + A)) ^ (1 / σ) < 1 + A ↔ β * ((β * (1 + A)) ^ (1 / σ)) ^ (1 - σ) < 1 := by
  set γ := (β * (1 + A)) ^ (1 / σ) with hγdef
  have hγ : 0 < γ := Real.rpow_pos_of_pos (by positivity) _
  have hγσ : γ ^ σ = β * (1 + A) := by
    rw [hγdef, one_div, Real.rpow_inv_rpow (by positivity) hσ.ne']
  have h1 : β * γ ^ (1 - σ) = γ / (1 + A) := by
    rw [Real.rpow_sub hγ, Real.rpow_one, hγσ]
    field_simp
  rw [h1, div_lt_one hA]

/-- Effective human capital in goods production, `φX = ((1 + A)X − X′)/A` by (15.5.5b). -/
noncomputable def ulH (A X X' : ℝ) : ℝ := ((1 + A) * X - X') / A

/-- The two-sector feasible set: `K, X, K′ > 0`, `X ≤ X′ ≤ (1 + A)X` (`φ ∈ [0, 1]`) and
positive consumption. -/
def ulG (B α δ A : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {x | 0 < x.1.1 ∧ 0 < x.1.2 ∧ 0 < x.2.1 ∧ x.1.2 ≤ x.2.2 ∧ x.2.2 ≤ (1 + A) * x.1.2 ∧
    x.2.1 < B * x.1.1 ^ α * (ulH A x.1.2 x.2.2) ^ (1 - α) + (1 - δ) * x.1.1}

/-- The two-sector return `u(BK^α(φX)^{1−α} + (1 − δ)K − K′)`. -/
noncomputable def ulF (σ B α δ A : ℝ) (x x' : ℝ × ℝ) : ℝ :=
  lsU σ (B * x.1 ^ α * (ulH A x.2 x'.2) ^ (1 - α) + (1 - δ) * x.1 - x'.1)

/-- `(κH)^αH^{1−α} = κ^αH`. -/
theorem ul_cd_scale {α κ H : ℝ} (hκ : 0 < κ) (hH : 0 < H) :
    (κ * H) ^ α * H ^ (1 - α) = κ ^ α * H := by
  rw [Real.mul_rpow hκ.le hH.le, mul_assoc, ← Real.rpow_add hH, show α + (1 - α) = 1 by ring,
    Real.rpow_one]

/-- LS, p. 642: **the two-sector balanced path is Pareto optimal.** Let `B > 0`, `0 < α < 1`,
`A > 0`, `A + δ > 0`, `κ > 0` with `αBκ^{α−1} = A + δ` (written `αBκ^α = (A + δ)κ`), and
`γ ≥ 1` with `γ^σ = β(1 + A)` and `βγ^{1−σ} < 1`. With `φ = (1 + A − γ)/A`,
`X_t = X₀γᵗ` and `K_t = κφX_t`, the path is feasible and catching-up optimal for
`max ∑βᵗu(C_t)`, `C_t = BK_t^α(φ_tX_t)^{1−α} + (1 − δ)K_t − K_{t+1}`. -/
theorem ul_bgp_optimal {σ β B α δ A κ γ X0 : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β) (hB : 0 < B)
    (hα0 : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hAδ : 0 < A + δ) (hκ : 0 < κ)
    (hκeq : α * B * κ ^ α = (A + δ) * κ) (hγ1 : 1 ≤ γ) (hγσ : γ ^ σ = β * (1 + A))
    (hfin : β * γ ^ (1 - σ) < 1) (hX0 : 0 < X0) :
    let xs : ℕ → ℝ × ℝ := fun t =>
      (κ * ((1 + A - γ) / A * (X0 * γ ^ t)), X0 * γ ^ t)
    (∀ t, (xs t, xs (t + 1)) ∈ ulG B α δ A) ∧
      DPExtensions.EulerTransversality.CatchingUp (ulG B α δ A) (ulF σ B α δ A) β xs := by
  intro xs
  have hγ : 0 < γ := by linarith
  obtain ⟨hγR, hR0, hgs⟩ := basics_gamma_lt hβ hγ hfin hγσ
  set φ := (1 + A - γ) / A with hφ
  have hφ0 : 0 < φ := div_pos (by linarith) hA
  set X : ℕ → ℝ := fun t => X0 * γ ^ t with hXdef
  have hX : ∀ t, 0 < X t := fun t => by positivity
  have hXs : ∀ t, X (t + 1) = γ * X t := fun t => by simp only [X, pow_succ]; ring
  have hHt : ∀ t, ulH A (X t) (X (t + 1)) = φ * X t := fun t => by
    simp only [ulH, hXs t, hφ]; field_simp
  have hH : ∀ t, 0 < φ * X t := fun t => mul_pos hφ0 (hX t)
  set w := (1 - α) * B * κ ^ α with hw
  have hκα : 0 < κ ^ α := Real.rpow_pos_of_pos hκ α
  have hw0 : 0 < w := by positivity
  set cb := B * κ ^ α + (1 - δ) * κ - γ * κ with hcb
  have hcb0 : 0 < cb := by
    have h1 : B * κ ^ α = (A + δ) * κ / α := by rw [eq_div_iff hα0.ne', ← hκeq]; ring
    have h2 : (A + δ) * κ < (A + δ) * κ / α := by
      rw [lt_div_iff₀ hα0]; nlinarith [mul_pos hAδ hκ]
    simp only [hcb]
    nlinarith
  have hY : ∀ t, B * (κ * (φ * X t)) ^ α * (φ * X t) ^ (1 - α) = B * κ ^ α * (φ * X t) :=
    fun t => by rw [mul_assoc, ul_cd_scale hκ (hH t), mul_assoc]
  have hcons : ∀ t, B * (κ * (φ * X t)) ^ α * (ulH A (X t) (X (t + 1))) ^ (1 - α) +
      (1 - δ) * (κ * (φ * X t)) - κ * (φ * X (t + 1)) = cb * (φ * X t) := fun t => by
    rw [hHt t, hY t, hXs t]
    simp only [hcb]
    ring
  have hcpos : ∀ t, 0 < cb * (φ * X t) := fun t => mul_pos hcb0 (hH t)
  set m : ℕ → ℝ := fun t => (cb * (φ * X t)) ^ (-σ) with hm
  have hm1 : ∀ t, m (t + 1) = γ ^ (-σ) * m t := fun t => by
    simp only [hm, hXs t]
    rw [show cb * (φ * (γ * X t)) = γ * (cb * (φ * X t)) by ring,
      Real.mul_rpow hγ.le (hcpos t).le]
  have hmpos : ∀ t, 0 < m t := fun t => Real.rpow_pos_of_pos (hcpos t) _
  set Lm : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + (w / A) • LinearMap.snd ℝ ℝ ℝ with hLm
  have hLapp : ∀ v : ℝ × ℝ, Lm v = v.1 + w / A * v.2 := fun v => by
    simp only [hLm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
  refine ⟨fun t => ⟨mul_pos hκ (hH t), hX t, mul_pos hκ (hH (t + 1)), ?_, ?_, ?_⟩, ?_⟩
  · simp only [xs]; rw [show X0 * γ ^ (t + 1) = X (t + 1) from rfl, hXs t]; nlinarith [hX t]
  · simp only [xs]; rw [show X0 * γ ^ (t + 1) = X (t + 1) from rfl, hXs t]; nlinarith [hX t]
  · have := hcons t
    simp only [xs]
    rw [show X0 * γ ^ (t + 1) = X (t + 1) from rfl, show X0 * γ ^ t = X t from rfl]
    linarith [hcpos t]
  refine DPExtensions.EulerTransversality.euler_tvc_sufficient hβ.le
    (p := fun t => (m t * (1 + A)) • Lm) (q := fun t => (-m t) • Lm)
    (fun t a b hab => ?_) (fun t v => ?_) (fun x hx t => ?_) ?_ |>.1
  · simp only [LinearMap.smul_apply, smul_eq_mul, hLapp, Prod.fst_sub, Prod.snd_sub, ulF, xs]
    rw [show X0 * γ ^ (t + 1) = X (t + 1) from rfl, show X0 * γ ^ t = X t from rfl, hcons t]
    obtain ⟨ha1, ha2, -, hb1, hb2, hab⟩ := hab
    set h := ulH A a.2 b.2 with hhdef
    have hh0 : 0 ≤ h := div_nonneg (by linarith) hA.le
    have hu := basics_lsU_le hσ (hcpos t) (by linarith :
      0 < B * a.1 ^ α * h ^ (1 - α) + (1 - δ) * a.1 - b.1)
    have hcd := basics_cd_supergradient hα0.le hα1.le ha1.le hh0 (mul_pos hκ (hH t)) (hH t)
    rw [ul_cd_scale hκ (hH t)] at hcd
    have hYa : B * a.1 ^ α * h ^ (1 - α) ≤ (A + δ) * a.1 + w * h := by
      have := mul_le_mul_of_nonneg_left hcd hB.le
      have e : ∀ H : ℝ, 0 < H → B * (κ ^ α * H * (α * (a.1 / (κ * H)) +
          (1 - α) * (h / H))) = (A + δ) * a.1 + w * h := by
        intro H hH0
        have hk' : α * B * κ ^ α / κ = A + δ := by rw [hκeq]; field_simp
        calc _ = (α * B * κ ^ α / κ) * a.1 + (1 - α) * B * κ ^ α * h := by
              field_simp
          _ = _ := by rw [hk']
      rw [mul_assoc, ← e _ (hH t)]
      exact this
    have hCt : cb * (φ * X t) = (1 + A) * (κ * (φ * X t)) + w * (φ * X t) -
        κ * (φ * X (t + 1)) := by
      rw [hXs t]; simp only [hcb, hw]; linear_combination (φ * X t) * hκeq
    have hhd : h - φ * X t = ((1 + A) * (a.2 - X t) - (b.2 - X (t + 1))) / A := by
      rw [← hHt t]; simp only [hhdef, ulH]; field_simp; ring
    have hmt : m t = (cb * (φ * X t)) ^ (-σ) := rfl
    rw [← hmt] at hu
    have key : m t * (B * a.1 ^ α * h ^ (1 - α) + (1 - δ) * a.1 - b.1 - cb * (φ * X t)) ≤
        m t * ((1 + A) * (a.1 - κ * (φ * X t)) + w * (h - φ * X t) -
          (b.1 - κ * (φ * X (t + 1)))) := by
      apply mul_le_mul_of_nonneg_left _ (hmpos t).le
      rw [hCt]; linarith
    rw [hhd] at key
    have e3 : m t * ((1 + A) * (a.1 - κ * (φ * X t)) +
        w * (((1 + A) * (a.2 - X t) - (b.2 - X (t + 1))) / A) - (b.1 - κ * (φ * X (t + 1)))) =
        m t * (1 + A) * (a.1 - κ * (φ * X t) + w / A * (a.2 - X t)) +
          -m t * (b.1 - κ * (φ * X (t + 1)) + w / A * (b.2 - X (t + 1))) := by
      field_simp; ring
    linarith
  · simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [hm1]
    linear_combination (m t * Lm v) * hgs
  · simp only [LinearMap.smul_apply, smul_eq_mul, hLapp]
    have hxt : 0 < (x t).1 ∧ 0 < (x t).2 := by
      rcases t with _ | t
      · rw [hx.1]; exact ⟨mul_pos hκ (hH 0), hX 0⟩
      · refine ⟨(hx.2 t).2.2.1, ?_⟩
        have h1 := (hx.2 t).2.1
        have h2 := (hx.2 t).2.2.2.1
        linarith
    have : 0 ≤ (x t).1 + w / A * (x t).2 := by
      have := div_pos hw0 hA
      nlinarith
    exact mul_nonneg (mul_nonneg (hmpos t).le hR0.le) this
  · simp only [LinearMap.smul_apply, smul_eq_mul, hLapp]
    have hmt : ∀ t, m t = m 0 * (γ ^ (-σ)) ^ t := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [hm1, ih, pow_succ]; ring
    refine (basics_tvc_geometric hβ hγ hR0 hgs hγR
      (m 0 * (1 + A) * (κ * φ * X0 + w / A * X0))).congr fun t => ?_
    rw [hmt t]
    simp only [xs, mul_pow]
    ring

end LS.EconomicGrowth
