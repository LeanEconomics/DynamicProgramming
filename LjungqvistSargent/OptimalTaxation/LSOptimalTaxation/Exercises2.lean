/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOptimalTaxation.ExAnte

/-!
# Exercises 16.3 and 16.4: Chamley's utility function and two labour inputs (LS, pp. 742–743)

Ljungqvist and Sargent (LS), end-of-chapter exercises of Chapter 16.

* **Exercise 16.3** (Chamley, 1986): for `u = c^{1−σ}/(1 − σ) + v(ℓ)` the function `V` of
  (16.5.7) has `V_c = Λu_c` with `Λ = 1 + Φ(1 − σ)` (`ea_crra_H`; for `σ = 1`, `u = log c + v(ℓ)`,
  `Λ = 1`, `exercise_16_3_log`). Comparing (16.5.9a) with the household's arbitrage condition
  (16.5.4) then gives `τ_t^k = 0` for all `t ≥ 2` (`exercise_16_3_a`); `τ_1^k` is not pinned to
  zero because (16.5.9c) contains `ΦA_c`. Under uncertainty, `V_c/u_c = Λ` at every node of date
  `t ≥ 1`, so the ex ante capital tax (16.11.1) is zero from `t = 2` on (`exercise_16_3_b`).
* **Exercise 16.4** (Jones, Manuelli and Rossi, 1997): with two labour inputs and
  `ℓ = 1 − n_1 − n_2`, the Ramsey conditions for `n_1, n_2` at `t ≥ 1` give `F_{n1} = F_{n2}` and
  equal labour taxes (`exercise_16_4_a`); at `t = 0` the derivatives `A_{n_i}` of the initial
  wealth term differ, and when `k` and `n_1` are complements while `k` and `n_2` are substitutes,
  labour `1` is taxed more heavily (`exercise_16_4_a_zero`). With separate leisures, equal taxes
  are equivalent to `u_{ℓ1}F_{n2} = u_{ℓ2}F_{n1}` (`exercise_16_4_b`); in a steady state where
  this constraint binds the limiting capital tax is `τ^k = −μG_k/(θF_k)`, zero if and only if
  `F_{n1}F_{n2k} = F_{n2}F_{n1k}` (`exercise_16_4_c_foc`, `exercise_16_4_c`).
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- LS, Exercise 16.3, p. 742: for `u(c, ℓ) = log c + v(ℓ)` (`u_c = 1/c`, `u_ℓ = v'(ℓ)`) the
function `V` of (16.5.7) has `V_c = 1/c = u_c`, so `V_c/u_c = 1` (the case `σ = 1`). -/
theorem exercise_16_3_log {Φ x m : ℝ} {v v' : ℝ → ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => prV (fun c l => Real.log c + v l) (fun c _ => c⁻¹) (fun _ l => v' l)
      Φ y m) x⁻¹ x := by
  have h1 := Real.hasDerivAt_log hx.ne'
  have h2 := (hasDerivAt_inv hx.ne').mul (hasDerivAt_id' x)
  have h3 := (h1.add_const (v (1 - m))).add ((h2.sub_const (v' (1 - m) * m)).const_mul Φ)
  unfold prV
  convert h3 using 1
  field_simp
  ring

/-- LS, Exercise 16.3(a), p. 742: if `V_c(t) = Λu_c(t)` for `t ≥ 1` with `Λ ≠ 0` (as for
`u = c^{1−σ}/(1 − σ) + v(ℓ)`, `ea_crra_H`), the Ramsey condition (16.5.9a)
`V_c(t) = βV_c(t+1)[F_k(t+1) + 1 − δ]` for `t ≥ 1`, the household's Euler equation
`u_c(t) = βu_c(t+1)R_t` and the arbitrage condition (16.5.4)
`R_t = (1 − τ_{t+1}^k)F_k(t+1) + 1 − δ` give `τ_t^k = 0` for all `t ≥ 2`. -/
theorem exercise_16_3_a {β δ Λ : ℝ} {uc Vc Fk R τk : ℕ → ℝ} (hβ : β ≠ 0) (hΛ : Λ ≠ 0)
    (huc : ∀ t, uc t ≠ 0) (hF : ∀ t, Fk t ≠ 0) (hH : ∀ t, 1 ≤ t → Vc t = Λ * uc t)
    (h9a : ∀ t, 1 ≤ t → Vc t = β * Vc (t + 1) * (Fk (t + 1) + 1 - δ))
    (hfoc : ∀ t, uc t = β * uc (t + 1) * R t)
    (hna : ∀ t, R t = (1 - τk (t + 1)) * Fk (t + 1) + 1 - δ) :
    ∀ t, 2 ≤ t → τk t = 0 := by
  intro t ht
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hs : 1 ≤ s := by omega
  have e1 := h9a s hs
  rw [hH s hs, hH (s + 1) (by omega)] at e1
  have e1' : uc s = β * uc (s + 1) * (Fk (s + 1) + 1 - δ) := by
    have : Λ * (uc s - β * uc (s + 1) * (Fk (s + 1) + 1 - δ)) = 0 := by
      linear_combination e1
    linarith [(mul_eq_zero.1 this).resolve_left hΛ]
  have e2 := hfoc s
  rw [hna s] at e2
  have : (β * uc (s + 1)) * (τk (s + 1) * Fk (s + 1)) = 0 := by linear_combination e2 - e1'
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero hβ (huc _))
  · exact (mul_eq_zero.1 h).resolve_right (hF _)

/-- LS, Exercise 16.3(b), p. 742: under uncertainty, with `V_c/u_c = Λ > 0` at a node of date
`t ≥ 1` and at all its successors, (16.11.4) reads `u_cΛ = βE_t{u_c Λ[F_k + 1 − δ]}`; with the
prices (16.8.5b) and the no-arbitrage condition (16.8.6) the ex ante capital tax (16.11.1) at
`t + 1 ≥ 2` is zero. -/
theorem exercise_16_3_b {S : Type*} [Fintype S] {β δ uc Λ : ℝ} {pc ucs Fk τ p : S → ℝ}
    (hβ : 0 < β) (huc : 0 < uc) (hΛ : 0 < Λ) (hp : ∀ s, p s = β * pc s * ucs s / uc)
    (hpr : 0 < ∑ s, p s * Fk s) (hna : 1 = ∑ s, p s * ((1 - τ s) * Fk s + 1 - δ))
    (hω : 0 < ∑ s, pc s * (ucs s * (Fk s + 1 - δ)))
    (h114 : uc * Λ = β * ∑ s, pc s * ucs s * Λ * (Fk s + 1 - δ)) :
    (∑ s, p s * τ s * Fk s) / ∑ s, p s * Fk s = 0 := by
  have h := eq_16_11_6 (Hs := fun _ => Λ) hβ huc hΛ hp hpr hna hω h114
  have e : (∑ s, pc s * (ucs s * (Fk s + 1 - δ)) * Λ) / ∑ s, pc s * (ucs s * (Fk s + 1 - δ)) =
      Λ := by
    rw [← Finset.sum_mul, mul_div_right_comm, div_self hω.ne', one_mul]
  rw [e] at h
  exact le_antisymm (h.2.2 le_rfl) (h.1.2 le_rfl)

/-- LS, Exercise 16.4(a), p. 743: with `ℓ = 1 − n_1 − n_2`, `V` depends on `n_1 + n_2`, so for
`t ≥ 1` the Ramsey conditions are `V_n = −θF_{n1}` and `V_n = −θF_{n2}`; with `θ ≠ 0` they give
`F_{n1} = F_{n2}`, and the household's conditions `u_ℓ = u_c(1 − τ_iⁿ)F_{ni}` then give
`τ_1ⁿ = τ_2ⁿ`. -/
theorem exercise_16_4_a {θ Vn Fn1 Fn2 uc ul τ1 τ2 : ℝ} (hθ : θ ≠ 0) (huc : uc ≠ 0)
    (hF : Fn1 ≠ 0) (h1 : Vn = -θ * Fn1) (h2 : Vn = -θ * Fn2) (hh1 : ul = uc * (1 - τ1) * Fn1)
    (hh2 : ul = uc * (1 - τ2) * Fn2) : Fn1 = Fn2 ∧ τ1 = τ2 := by
  have hF12 : Fn1 = Fn2 := by
    have : θ * (Fn2 - Fn1) = 0 := by linear_combination h2 - h1
    linarith [(mul_eq_zero.1 this).resolve_left hθ]
  refine ⟨hF12, ?_⟩
  rw [← hF12] at hh2
  have : (uc * Fn1) * (τ2 - τ1) = 0 := by linear_combination hh2 - hh1
  linarith [(mul_eq_zero.1 this).resolve_left (mul_ne_zero huc hF)]

/-- LS, Exercise 16.4(a), p. 743, period `0`: the Ramsey conditions for `n_{i0}` are
`V_n(0) = −θ_0F_{ni}(0) + ΦA_{ni}` with `A_{ni} = u_c(0)(1 − τ_0^k)F_{kni}(0)k_0`. If `k` and
`n_1` are complements (`F_{kn1} > 0`) while `k` and `n_2` are substitutes (`F_{kn2} < 0`), and
`Φ, θ_0, u_c, u_ℓ, F_{n2}, (1 − τ_0^k)k_0 > 0`, then `F_{n1}(0) > F_{n2}(0)` and
`τ_{10}ⁿ > τ_{20}ⁿ`. -/
theorem exercise_16_4_a_zero {θ Φ Vn Fn1 Fn2 uc ul τ1 τ2 uc0 τk0 k0 Fkn1 Fkn2 : ℝ}
    (hθ : 0 < θ) (hΦ : 0 < Φ) (huc0 : 0 < uc0) (hk : 0 < (1 - τk0) * k0) (h1c : 0 < Fkn1)
    (h2c : Fkn2 < 0) (huc : 0 < uc) (hul : 0 < ul) (hF2 : 0 < Fn2)
    (h1 : Vn = -θ * Fn1 + Φ * (uc0 * (1 - τk0) * Fkn1 * k0))
    (h2 : Vn = -θ * Fn2 + Φ * (uc0 * (1 - τk0) * Fkn2 * k0))
    (hh1 : ul = uc * (1 - τ1) * Fn1) (hh2 : ul = uc * (1 - τ2) * Fn2) :
    Fn2 < Fn1 ∧ τ2 < τ1 := by
  have e : θ * (Fn1 - Fn2) = Φ * (uc0 * ((1 - τk0) * k0) * (Fkn1 - Fkn2)) := by
    linear_combination h1 - h2
  have hpos : 0 < Φ * (uc0 * ((1 - τk0) * k0) * (Fkn1 - Fkn2)) := by
    have : 0 < Fkn1 - Fkn2 := by linarith
    positivity
  have hF : Fn2 < Fn1 := by
    rw [← e] at hpos
    have := (pos_iff_pos_of_mul_pos hpos).1 hθ
    linarith
  refine ⟨hF, ?_⟩
  have hF1 : 0 < Fn1 := by linarith
  have ha : 0 < 1 - τ2 := by
    by_contra hc
    push Not at hc
    have : uc * (1 - τ2) * Fn2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos huc.le hc) hF2.le
    linarith
  by_contra hc
  push Not at hc
  have i1 : 0 < uc * (1 - τ2) * (Fn1 - Fn2) := mul_pos (mul_pos huc ha) (by linarith)
  have i2 : 0 ≤ uc * (τ2 - τ1) * Fn1 := mul_nonneg (mul_nonneg huc.le (by linarith)) hF1.le
  nlinarith

/-- LS, Exercise 16.4(b), p. 743: with leisures `ℓ_i = 1 − n_i` and the household's conditions
`u_{ℓi} = u_c(1 − τ_iⁿ)F_{ni}`, equal labour taxes `τ_1ⁿ = τ_2ⁿ` are equivalent to the
constraint `u_{ℓ1}F_{n2} = u_{ℓ2}F_{n1}` of the hint (`u_c, F_{n1}, F_{n2} ≠ 0`). -/
theorem exercise_16_4_b {uc ul1 ul2 Fn1 Fn2 τ1 τ2 : ℝ} (huc : uc ≠ 0) (hF1 : Fn1 ≠ 0)
    (hF2 : Fn2 ≠ 0) (hh1 : ul1 = uc * (1 - τ1) * Fn1) (hh2 : ul2 = uc * (1 - τ2) * Fn2) :
    τ1 = τ2 ↔ ul1 * Fn2 = ul2 * Fn1 := by
  have e : ul1 * Fn2 - ul2 * Fn1 = uc * Fn1 * Fn2 * (τ2 - τ1) := by
    rw [hh1, hh2]; ring
  have hne : uc * Fn1 * Fn2 ≠ 0 := mul_ne_zero (mul_ne_zero huc hF1) hF2
  constructor
  · intro h; rw [h, sub_self, mul_zero, sub_eq_zero] at e; exact e
  · intro h
    rw [h, sub_self] at e
    linarith [(mul_eq_zero.1 e.symm).resolve_left hne]

/-- LS, Exercise 16.4(c), p. 743: the terms of the Ramsey Lagrangian involving `k_{t+1}`,
`−θ_t x + β{θ_{t+1}[F(x) + (1 − δ)x] + μ_{t+1}[u_{ℓ1}F_{n2}(x) − u_{ℓ2}F_{n1}(x)]}` (`μ` the
multiplier on the equal-tax constraint, `u_ℓ` independent of `k`), have the derivative
`−θ_t + β{θ_{t+1}[F_k + 1 − δ] + μ_{t+1}G_k}` with `G_k = u_{ℓ1}F_{n2k} − u_{ℓ2}F_{n1k}`. -/
theorem exercise_16_4_c_foc {β δ θ θ1 μ1 ul1 ul2 Fk Fn1k Fn2k x : ℝ} {F G1 G2 : ℝ → ℝ}
    (hF : HasDerivAt F Fk x) (h1 : HasDerivAt G1 Fn1k x) (h2 : HasDerivAt G2 Fn2k x) :
    HasDerivAt (fun y => -θ * y + β * (θ1 * (F y + (1 - δ) * y) +
        μ1 * (ul1 * G2 y - ul2 * G1 y)))
      (-θ + β * (θ1 * (Fk + 1 - δ) + μ1 * (ul1 * Fn2k - ul2 * Fn1k))) x := by
  have := ((hasDerivAt_id' x).const_mul (-θ)).add
    (((hF.add ((hasDerivAt_id' x).const_mul (1 - δ))).const_mul θ1 |>.add
      (((h2.const_mul ul1).sub (h1.const_mul ul2)).const_mul μ1)).const_mul β)
  convert this using 1
  ring

/-- LS, Exercise 16.4(c), p. 743: in a steady state where the equal-tax constraint binds
(`μ ≠ 0`), the Ramsey condition `θ = β{θ[F_k + 1 − δ] + μG_k}` and the household's
`1 = β[(1 − τ^k)F_k + 1 − δ]` give `τ^k = −μG_k/(θF_k)`; with the constraint
`u_{ℓ1}F_{n2} = u_{ℓ2}F_{n1}` and `u_{ℓ2}, F_{n2} ≠ 0`, the limiting capital tax is zero iff
`F_{n1}F_{n2k} = F_{n2}F_{n1k}`. -/
theorem exercise_16_4_c {β δ θ μ ul1 ul2 Fk Fn1 Fn2 Fn1k Fn2k τk : ℝ} (hβ : β ≠ 0)
    (hθ : θ ≠ 0) (hμ : μ ≠ 0) (hFk : Fk ≠ 0) (hul2 : ul2 ≠ 0) (hF2 : Fn2 ≠ 0)
    (hk : θ = β * (θ * (Fk + 1 - δ) + μ * (ul1 * Fn2k - ul2 * Fn1k)))
    (hhh : 1 = β * ((1 - τk) * Fk + 1 - δ)) (hcon : ul1 * Fn2 = ul2 * Fn1) :
    τk = -(μ * (ul1 * Fn2k - ul2 * Fn1k)) / (θ * Fk) ∧
      (τk = 0 ↔ Fn1 * Fn2k = Fn2 * Fn1k) := by
  have e : β * (θ * Fk * τk + μ * (ul1 * Fn2k - ul2 * Fn1k)) = 0 := by
    linear_combination θ * hhh - hk
  have e2 := (mul_eq_zero.1 e).resolve_left hβ
  have hτ : τk = -(μ * (ul1 * Fn2k - ul2 * Fn1k)) / (θ * Fk) := by
    rw [eq_div_iff (mul_ne_zero hθ hFk)]; linarith
  refine ⟨hτ, ?_⟩
  have eG : (ul1 * Fn2k - ul2 * Fn1k) * Fn2 = ul2 * (Fn1 * Fn2k - Fn2 * Fn1k) := by
    linear_combination Fn2k * hcon
  rw [hτ, div_eq_zero_iff, neg_eq_zero]
  constructor
  · rintro (h | h)
    · have hG := (mul_eq_zero.1 h).resolve_left hμ
      rw [hG, zero_mul] at eG
      linarith [(mul_eq_zero.1 eG.symm).resolve_left hul2]
    · exact absurd h (mul_ne_zero hθ hFk)
  · intro h
    left
    have : (ul1 * Fn2k - ul2 * Fn1k) * Fn2 = 0 := by rw [eG, sub_eq_zero.2 h, mul_zero]
    rw [(mul_eq_zero.1 this).resolve_right hF2, mul_zero]

end LS.OptimalTaxation
