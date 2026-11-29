/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFiscalPoliciesGrowth.Equilibrium
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The linearised Euler equation at the steady state (LS §11.10, pp. 418–422)

Steps 1–3 of the linear approximation (LS, p. 419) for the inelastic-labour economy: at a
steady state `k̄` with constant policy `(g, τ_k, τ_c)`, we compute the three partial derivatives
of `H(k_t, k_{t+1}, k_{t+2}; z, z)` of (11.6.4), i.e. the coefficients `φ₀ = H_{k_{t+2}}`,
`φ₁ = H_{k_{t+1}}`, `φ₂ = H_{k_t}` of (11.10.1)–(11.10.2) (`lin_phi0`, `lin_phi1`, `lin_phi2`).

* At the steady state `φ₂ = (f'(k̄) + 1 − δ)φ₀` (`lin_phi_ratio`), so whenever `φ` factors as in
  (11.10.4), `λ₁λ₂ = f'(k̄) + 1 − δ = 1 + ρ/(1 − τ_k)` (`lin_lambda_prod`).
* **§11.10.1** (LS, p. 421): without distorting taxes — the case in which the equilibrium solves
  the planning problem — `λ₁λ₂ = 1/β` (`lin_lambda_prod_planner`).
* **§11.10.2** (LS, p. 422): with a capital tax `τ_k ≠ 0` (and `ρ > 0`), `λ₁λ₂ ≠ 1/β`
  (`lin_lambda_prod_distorted`).
* With CRRA `u'(c) = c^{−γ}` and no taxes, `λ₁ + λ₂ = 1 + 1/β + K/γ` with `K = −βc̄f''(k̄)`
  (`lin_crra_sum`), the input of the closed form (11.10.16).
-/

namespace LS.FiscalPoliciesGrowth

/-- LS, (11.10.1), p. 419: `φ₂ = H_{k_t}` at the steady state:
`u''(c̄)(f'(k̄) + 1 − δ)/(1 + τ_c)`. -/
theorem lin_phi2 {β δ kb g τc τk d2u : ℝ} {f f' du : ℝ → ℝ} (hf : HasDerivAt f (f' kb) kb)
    (hu : HasDerivAt du d2u (eqCons f δ kb g kb)) :
    HasDerivAt (fun x => eqH β δ f f' du x kb kb g τc g τk τc)
      (d2u * (f' kb + 1 - δ) / (1 + τc)) kb := by
  unfold eqH
  have hc : HasDerivAt (fun x => eqCons f δ x g kb) (f' kb + 1 - δ) kb := by
    unfold eqCons
    have := ((hf.add ((hasDerivAt_id kb).const_mul (1 - δ))).sub_const g).sub_const kb
    exact this.congr_deriv (by simp; ring)
  have := ((hu.comp (h := fun x => eqCons f δ x g kb) kb hc).div_const (1 + τc)).sub_const
    (β * (du (eqCons f δ kb g kb) / (1 + τc)) * eqGrossCap f' δ τk kb)
  exact this.congr_deriv (by ring)

/-- LS, (11.10.1), p. 419: `φ₀ = H_{k_{t+2}}` at the steady state:
`βu''(c̄)[(1 − τ_k)(f'(k̄) − δ) + 1]/(1 + τ_c)`. -/
theorem lin_phi0 {β δ kb g τc τk d2u : ℝ} {f f' du : ℝ → ℝ}
    (hu : HasDerivAt du d2u (eqCons f δ kb g kb)) :
    HasDerivAt (fun x => eqH β δ f f' du kb kb x g τc g τk τc)
      (β * d2u * eqGrossCap f' δ τk kb / (1 + τc)) kb := by
  unfold eqH
  have hc : HasDerivAt (fun x => eqCons f δ kb g x) (-1) kb := by
    unfold eqCons
    exact (hasDerivAt_id kb).const_sub _ |>.congr_deriv (by simp)
  have hcomp := hu.comp (h := fun x => eqCons f δ kb g x) kb hc
  have := ((hcomp.div_const (1 + τc)).const_mul β).mul_const
    (eqGrossCap f' δ τk kb) |>.const_sub (du (eqCons f δ kb g kb) / (1 + τc))
  exact this.congr_deriv (by simp; ring)

/-- LS, (11.10.1), p. 419: `φ₁ = H_{k_{t+1}}` at the steady state:
`−u''(c̄)/(1 + τ_c) − β[u''(c̄)(f'(k̄) + 1 − δ)G(k̄) + u'(c̄)(1 − τ_k)f''(k̄)]/(1 + τ_c)` with
`G(k) = (1 − τ_k)(f'(k) − δ) + 1`. -/
theorem lin_phi1 {β δ kb g τc τk d2u d2f : ℝ} {f f' du : ℝ → ℝ} (hf : HasDerivAt f (f' kb) kb)
    (hf' : HasDerivAt f' d2f kb) (hu : HasDerivAt du d2u (eqCons f δ kb g kb)) :
    HasDerivAt (fun x => eqH β δ f f' du kb x kb g τc g τk τc)
      (-d2u / (1 + τc) - β * (d2u * (f' kb + 1 - δ) * eqGrossCap f' δ τk kb
        + du (eqCons f δ kb g kb) * ((1 - τk) * d2f)) / (1 + τc)) kb := by
  unfold eqH
  have hc1 : HasDerivAt (fun x => eqCons f δ kb g x) (-1) kb := by
    unfold eqCons
    exact (hasDerivAt_id kb).const_sub _ |>.congr_deriv (by simp)
  have hc2 : HasDerivAt (fun x => eqCons f δ x g kb) (f' kb + 1 - δ) kb := by
    unfold eqCons
    have := ((hf.add ((hasDerivAt_id kb).const_mul (1 - δ))).sub_const g).sub_const kb
    exact this.congr_deriv (by simp; ring)
  have hG : HasDerivAt (fun x => eqGrossCap f' δ τk x) ((1 - τk) * d2f) kb := by
    unfold eqGrossCap
    have := ((hf'.sub_const δ).const_mul (1 - τk)).add_const 1
    exact this
  have h1 := (hu.comp (h := fun x => eqCons f δ kb g x) kb hc1).div_const (1 + τc)
  have hcomp := hu.comp (h := fun x => eqCons f δ x g kb) kb hc2
  have h2 := ((hcomp.div_const (1 + τc)).const_mul β).mul hG
  have := h1.sub h2
  refine this.congr_deriv ?_
  simp only [Function.comp_apply]
  ring

/-- LS, p. 421: at a steady state (`βG(k̄) = 1`), `φ₀ = u''(c̄)/(1 + τ_c)` and
`φ₂ = (f'(k̄) + 1 − δ)φ₀`. -/
theorem lin_phi_ratio {β δ kb τc τk d2u : ℝ} {f' : ℝ → ℝ}
    (hss : 1 = β * eqGrossCap f' δ τk kb) :
    β * d2u * eqGrossCap f' δ τk kb / (1 + τc) = d2u / (1 + τc) ∧
      d2u * (f' kb + 1 - δ) / (1 + τc) = (f' kb + 1 - δ) * (d2u / (1 + τc)) := by
  constructor
  · rw [mul_comm β, mul_assoc, ← hss, mul_one]
  · ring

/-- LS, p. 421: if `φ₂ = Rφ₀` with `φ₀ ≠ 0` and `φ` factors as `φ₀(1 − λ₁L)(1 − λ₂L)`, then
`λ₁λ₂ = R`; at the steady state `R = f'(k̄) + 1 − δ = 1 + ρ/(1 − τ_k)`. -/
theorem lin_lambda_prod {φ0 φ2 l1 l2 R : ℝ} (hφ0 : φ0 ≠ 0) (hφ2 : φ2 = φ0 * l1 * l2)
    (hR : φ2 = R * φ0) : l1 * l2 = R := by
  have : φ0 * (l1 * l2 - R) = 0 := by linear_combination hφ2.symm.trans hR
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hφ0
  · linarith

/-- **§11.10.1** (LS, p. 421): with no distorting taxes, at the steady state
`f'(k̄) + 1 − δ = 1/β`, so `λ₁λ₂ = 1/β`. -/
theorem lin_lambda_prod_planner {β δ kb l1 l2 φ0 : ℝ} {f' : ℝ → ℝ} (hβ : β ≠ 0)
    (hφ0 : φ0 ≠ 0) (hss : 1 = β * eqGrossCap f' δ 0 kb)
    (hφ2 : (f' kb + 1 - δ) * φ0 = φ0 * l1 * l2) : l1 * l2 = 1 / β := by
  have hR : f' kb + 1 - δ = 1 / β := by
    unfold eqGrossCap at hss
    field_simp
    linarith
  rw [← hR]
  exact lin_lambda_prod hφ0 hφ2 rfl

/-- **§11.10.2** (LS, p. 422): with a capital tax `τ_k ≠ 0`, `τ_k < 1`, and `β = 1/(1 + ρ)`,
`ρ > 0`, the steady state gives `λ₁λ₂ = 1 + ρ/(1 − τ_k) ≠ 1/β`: the equilibrium does not solve a
planning problem. -/
theorem lin_lambda_prod_distorted {ρ δ τk kb l1 l2 φ0 : ℝ} {f' : ℝ → ℝ} (hρ : 0 < ρ)
    (hτ : τk ≠ 0) (hτ1 : τk < 1) (hφ0 : φ0 ≠ 0)
    (hss : 1 = 1 / (1 + ρ) * eqGrossCap f' δ τk kb)
    (hφ2 : (f' kb + 1 - δ) * φ0 = φ0 * l1 * l2) :
    l1 * l2 = 1 + ρ / (1 - τk) ∧ l1 * l2 ≠ 1 / (1 / (1 + ρ)) := by
  have h1 : 1 - τk ≠ 0 := by linarith [show (0 : ℝ) < 1 - τk by linarith]
  have hfk : δ + ρ / (1 - τk) = f' kb :=
    (eq_11_6_7 (by linarith) (by linarith : τk ≠ 1)).mp hss
  have hprod := lin_lambda_prod hφ0 hφ2 rfl
  refine ⟨by rw [hprod, ← hfk]; ring, ?_⟩
  rw [hprod, ← hfk, one_div_one_div]
  intro h
  have : ρ / (1 - τk) = ρ := by linarith
  rw [div_eq_iff h1] at this
  have : ρ * τk = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · linarith
  · exact hτ h0

/-- LS, (11.10.16), p. 424 (input): with CRRA `u'(c) = c^{−γ}`, `u''(c) = −γc^{−γ−1}`, no taxes,
and the steady state `f'(k̄) + 1 − δ = G(k̄) = 1/β`, the coefficients of `lin_phi0`–`lin_phi1`
satisfy `−φ₁/φ₀ = 1 + 1/β + K/γ` with `K = −βc̄f''(k̄)`. -/
theorem lin_crra_sum {β γ c d2f : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hc : 0 < c) :
    -(-(-γ * c ^ (-γ - 1)) / (1 + 0) - β * ((-γ * c ^ (-γ - 1)) * (1 / β) * (1 / β)
        + c ^ (-γ) * ((1 - 0) * d2f)) / (1 + 0)) / ((-γ * c ^ (-γ - 1)) / (1 + 0))
      = 1 + 1 / β + (-β * c * d2f) / γ := by
  have hcp : c ^ (-γ) = c * c ^ (-γ - 1) := by
    rw [show -γ = 1 + (-γ - 1) by ring, Real.rpow_add hc, Real.rpow_one]
    ring_nf
  have hpos : 0 < c ^ (-γ - 1) := Real.rpow_pos_of_pos hc _
  rw [hcp]
  field_simp
  ring

end LS.FiscalPoliciesGrowth
