/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFiscalPoliciesGrowth.LagOperator
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Log-linear approximations (LS Appendix 11.A, pp. 448–449)

With `k_t = exp k̃_t`, the steady state is unchanged (`loglin_steady`), and by the chain rule each
coefficient of the log-linear system (11.A.1)–(11.A.2) is the corresponding linear coefficient
times `k̄` (`eq_11_A_1`): `H_{k̃} = H_k·k̄`. Hence the characteristic polynomial (11.A.3) is a
multiple of that of (11.10.3) and has the same roots `λ₁, λ₂` (`eq_11_A_3`), so the
log-linear solution is computed "exactly as before", with the same feedback and feedforward
decay rates. The same scaling `H_{g̃} = H_g·ḡ` applies to `g` (`eq_11_A_1`).
-/

namespace LS.FiscalPoliciesGrowth

/-- LS, p. 448, step 1: `H(exp k̃, …) = 0` at `k̃∞ = log k̄` exactly when `H(k̄, …) = 0`
(`k̄ > 0`): the steady state of the original variables is unchanged. -/
theorem loglin_steady {H : ℝ → ℝ} {kb : ℝ} (hk : 0 < kb) :
    H (Real.exp (Real.log kb)) = 0 ↔ H kb = 0 := by
  rw [Real.exp_log hk]

/-- **(11.A.1)** (LS, p. 448): if `H` has partial derivative `H_k` at `k̄ = exp k̃∞`, then
`k̃ ↦ H(exp k̃)` has derivative `H_k·k̄` at `k̃∞`. -/
theorem eq_11_A_1 {H : ℝ → ℝ} {Hk x : ℝ} (hd : HasDerivAt H Hk (Real.exp x)) :
    HasDerivAt (fun y => H (Real.exp y)) (Hk * Real.exp x) x :=
  hd.comp x (Real.hasDerivAt_exp x)

/-- **(11.A.2)–(11.A.3)** (LS, pp. 448–449): if `φ₀, φ₁, φ₂` factor as
`φ₀(1 − λ₁L)(1 − λ₂L)`, the log-linear coefficients `k̄φᵢ` factor with the same `λ₁, λ₂`. -/
theorem eq_11_A_3 {φ0 φ1 φ2 l1 l2 kb : ℝ} (hφ1 : φ1 = -φ0 * (l1 + l2))
    (hφ2 : φ2 = φ0 * l1 * l2) :
    φ1 * kb = -(φ0 * kb) * (l1 + l2) ∧ φ2 * kb = (φ0 * kb) * l1 * l2 := by
  constructor <;> [rw [hφ1]; rw [hφ2]] <;> ring

/-- LS, p. 449, step 3: for `k̄ ≠ 0`, `k̃` solves the log-linear difference equation with
coefficients `k̄φᵢ` and forcing `b` iff it solves (11.10.2) with coefficients `φᵢ` and forcing
`b/k̄`; so the lag-operator solution (11.10.8) applies unchanged. -/
theorem loglin_solves_iff {φ0 φ1 φ2 kb : ℝ} (hk : kb ≠ 0) (b x : ℕ → ℝ) :
    LaSolves (φ0 * kb) (φ1 * kb) (φ2 * kb) b x ↔ LaSolves φ0 φ1 φ2 (fun t => b t / kb) x := by
  unfold LaSolves
  constructor
  · intro h t
    change _ = b t / kb
    rw [← h t]
    field_simp
  · intro h t
    have : φ0 * x (t + 2) + φ1 * x (t + 1) + φ2 * x t = b t / kb := h t
    rw [eq_div_iff hk] at this
    rw [← this]
    ring

end LS.FiscalPoliciesGrowth
