/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOptimalTaxation.Primal

/-!
# Nonzero capital tax due to incomplete taxation (LS §16.7, pp. 676–677)

Ljungqvist and Sargent (LS), §16.7, following Correia (1996): a third factor `z_t = Z` in fixed
supply, paid its marginal product `p_t^z = F_z(t)`, cannot be taxed.

* The implementability condition (16.7.1),
  `∑ βᵗ{u_c(t)[c_t − F_z(t)Z] − u_ℓ(t)n_t} = A`, from the present-value budget with the extra
  income `∑ q_t⁰p_t^zZ` (`eq_16_7_1`).
* `V` of (16.7.2) now depends on `k` through `F_z`, with `V_k = −Φu_cZF_{zk}` (`eq_16_7_2`).
* The first-order condition (16.7.3) for `k_{t+1}` (`eq_16_7_3`), its steady state (16.7.4)
  (`eq_16_7_4`) and the limiting capital tax
  `τ^k = −V_k/(θF_k) = Φu_cZF_{zk}/(θF_k)` (`cr_capital_tax`), whose sign is that of `F_{zk}`
  (`cr_capital_tax_sign`): positive when `k` and `Z` are complements, zero only if `F_{zk} = 0`.
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- **(16.7.1)** (LS, p. 676): with the untaxed factor income `p_t^zZ = F_z(t)Z` added to the
household's budget, the first-order conditions `q_t⁰ = βᵗu_c(t)/u_c(0)` (via `u_c(t) =
βu_c(t+1)R_t`) and `(1 − τ_tⁿ)w_t = u_ℓ(t)/u_c(t)`, no-arbitrage and the transversality
conditions give the implementability condition
`∑ βᵗ{u_c(t)[c_t − F_z(t)Z] − u_ℓ(t)n_t} = A` (as the limit of partial sums). -/
theorem eq_16_7_1 {β δ Z : ℝ} {c n k b R τn w τk r uc ul Fz : ℕ → ℝ} (hβ : β ≠ 0)
    (huc : ∀ t, uc t ≠ 0) (hR : ∀ t, R t ≠ 0) (hfoc : ∀ t, uc t = β * uc (t + 1) * R t)
    (hul : ∀ t, ul t = uc t * (1 - τn t) * w t)
    (hbud : ∀ t, c t + k (t + 1) + b (t + 1) / R t =
      ((1 - τn t) * w t * n t + Fz t * Z) + ((1 - τk t) * r t + 1 - δ) * k t + b t)
    (hna : ∀ t, R t = (1 - τk (t + 1)) * r (t + 1) + 1 - δ)
    (htk : Tendsto (fun T => hhQ R T * k (T + 1)) atTop (𝓝 0))
    (htb : Tendsto (fun T => hhQ R T * (b (T + 1) / R T)) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ t ∈ Finset.range T,
        β ^ t * (uc t * (c t - Fz t * Z) - ul t * n t)) atTop
      (𝓝 (uc 0 * (((1 - τk 0) * r 0 + 1 - δ) * k 0 + b 0))) := by
  have h := hh_pv_partial hR hbud hna htk htb
  have hq := eq_16_5_3a hβ huc hfoc
  have e : ∀ t, β ^ t * (uc t * (c t - Fz t * Z) - ul t * n t) =
      uc 0 * (hhQ R t * (c t - ((1 - τn t) * w t * n t + Fz t * Z))) := by
    intro t
    rw [hq t, hul t]
    field_simp [huc 0]
    ring
  simp_rw [e, ← Finset.mul_sum]
  exact h.const_mul (uc 0)

/-- LS, (16.7.2), p. 676: `V(c, n, k, Φ) = u(c, 1 − n) + Φ{u_c[c − F_z(k, n)Z] − u_ℓ n}`. -/
noncomputable def crV (u uc ul : ℝ → ℝ → ℝ) (Fz : ℝ → ℝ → ℝ) (Φ Z x m kk : ℝ) : ℝ :=
  u x (1 - m) + Φ * (uc x (1 - m) * (x - Fz kk m * Z) - ul x (1 - m) * m)

/-- **(16.7.2)** (LS, p. 677): `k` enters `V` through the marginal product of `Z`, with
`V_k = −Φu_cZF_{zk}`. -/
theorem eq_16_7_2 {u uc ul Fz : ℝ → ℝ → ℝ} {Φ Z x m kk Fzk : ℝ}
    (hF : HasDerivAt (fun y => Fz y m) Fzk kk) :
    HasDerivAt (fun y => crV u uc ul Fz Φ Z x m y) (-(Φ * uc x (1 - m) * Z * Fzk)) kk := by
  have h := ((((hF.mul_const Z).const_sub x).const_mul (uc x (1 - m))).sub_const
    (ul x (1 - m) * m)).const_mul Φ |>.const_add (u x (1 - m))
  exact h.congr_deriv (by ring)

/-- **(16.7.3)** (LS, p. 677): the terms of the Lagrangian involving `k_{t+1}`,
`−βᵗθ_t k_{t+1} + β^{t+1}{V(c_{t+1}, n_{t+1}, k_{t+1}, Φ) + θ_{t+1}[F(k_{t+1}, n_{t+1}) +
(1 − δ)k_{t+1}]}`, have a zero derivative iff `θ_t = βV_k(t+1) + βθ_{t+1}[F_k(t+1) + 1 − δ]`. -/
theorem eq_16_7_3 {β δ θ θ1 Vk1 Fk1 k1 : ℝ} {W G : ℝ → ℝ} (hβ : 0 < β) (t : ℕ)
    (hW : HasDerivAt W Vk1 k1) (hG : HasDerivAt G Fk1 k1) :
    HasDerivAt (fun x => β ^ t * θ * (-x) + β ^ (t + 1) * (W x + θ1 * (G x + (1 - δ) * x)))
        (β ^ t * (-θ + β * Vk1 + β * θ1 * (Fk1 + 1 - δ))) k1 ∧
      (β ^ t * (-θ + β * Vk1 + β * θ1 * (Fk1 + 1 - δ)) = 0 ↔
        θ = β * Vk1 + β * θ1 * (Fk1 + 1 - δ)) := by
  constructor
  · have h1 : HasDerivAt (fun x => β ^ t * θ * (-x)) (β ^ t * θ * (-1)) k1 :=
      ((hasDerivAt_id' k1).neg).const_mul _
    have h3 : HasDerivAt (fun x => G x + (1 - δ) * x) (Fk1 + (1 - δ) * 1) k1 :=
      hG.add ((hasDerivAt_id' k1).const_mul (1 - δ))
    have h4 := h1.add ((hW.add (h3.const_mul θ1)).const_mul (β ^ (t + 1)))
    convert h4 using 1
    ring
  · have hb : β ^ t ≠ 0 := pow_ne_zero _ hβ.ne'
    constructor
    · intro h
      have := (mul_eq_zero.1 h).resolve_left hb
      linarith
    · intro h
      rw [h]
      ring

/-- **(16.7.4)** (LS, p. 677): in a steady state (16.7.3) reads
`1 = β(F_k + 1 − δ) + βV_k/θ`. -/
theorem eq_16_7_4 {β δ θ Vk Fk : ℝ} (hθ : θ ≠ 0) (h : θ = β * Vk + β * θ * (Fk + 1 - δ)) :
    1 = β * (Fk + 1 - δ) + β * (Vk / θ) := by
  field_simp
  linarith

/-- LS, p. 677: (16.7.4) and the no-arbitrage condition (16.5.12) give the limiting capital tax
`τ^k = −V_k/(θF_k)`, and with `V_k = −Φu_cZF_{zk}` (16.7.2), `τ^k = Φu_cZF_{zk}/(θF_k)`. -/
theorem cr_capital_tax {β δ θ Vk Fk τk Φ uc Z Fzk : ℝ} (hβ : β ≠ 0) (hθ : θ ≠ 0)
    (hF : Fk ≠ 0) (h74 : 1 = β * (Fk + 1 - δ) + β * (Vk / θ))
    (h512 : 1 = β * ((1 - τk) * Fk + 1 - δ)) :
    τk = -Vk / (θ * Fk) ∧ (Vk = -(Φ * uc * Z * Fzk) → τk = Φ * uc * Z * Fzk / (θ * Fk)) := by
  have hτ : τk = -Vk / (θ * Fk) := by
    have : β * (τk * Fk + Vk / θ) = 0 := by linear_combination h512 - h74
    have h2 := (mul_eq_zero.1 this).resolve_left hβ
    field_simp at h2 ⊢
    linarith
  refine ⟨hτ, fun hV => ?_⟩
  rw [hτ, hV]
  ring

/-- LS, p. 677: with `Φ > 0` (distorting taxes), `u_c > 0`, `Z > 0`, `θ > 0` and `F_k > 0`, the
limiting capital tax `Φu_cZF_{zk}/(θF_k)` has the sign of `F_{zk}`: positive iff `k` and `Z` are
complements, zero iff `F_{zk} = 0`, negative iff they are substitutes. -/
theorem cr_capital_tax_sign {θ Fk Φ uc Z Fzk : ℝ} (hΦ : 0 < Φ) (huc : 0 < uc) (hZ : 0 < Z)
    (hθ : 0 < θ) (hF : 0 < Fk) :
    (0 < Φ * uc * Z * Fzk / (θ * Fk) ↔ 0 < Fzk) ∧
      (Φ * uc * Z * Fzk / (θ * Fk) = 0 ↔ Fzk = 0) ∧
      (Φ * uc * Z * Fzk / (θ * Fk) < 0 ↔ Fzk < 0) := by
  have hc : 0 < Φ * uc * Z / (θ * Fk) := by positivity
  have e : Φ * uc * Z * Fzk / (θ * Fk) = Φ * uc * Z / (θ * Fk) * Fzk := by ring
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨fun h => pos_of_mul_pos_right h hc.le, fun h => mul_pos hc h⟩
  · rw [mul_eq_zero]
    exact ⟨fun h => h.resolve_left hc.ne', Or.inr⟩
  · exact ⟨fun h => neg_of_mul_neg_right h hc.le, fun h => mul_neg_of_pos_of_neg hc h⟩

end LS.OptimalTaxation
