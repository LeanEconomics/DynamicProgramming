/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The firm (LS §11.5.5, p. 403, and §11.6.1, p. 404)

For a linearly homogeneous production function `F(k, n)`, differentiable at `(k, n)` with
derivative `L` (so `F_k = L(1, 0)`, `F_n = L(0, 1)`):

* Euler's theorem `F(k, n) = F_k k + F_n n` (`firm_euler`), hence the firm's present value is
  `∑ q_t[(F_{kt} − η_t)k_t + (F_{nt} − w_t)n_t]` (`firm_value`);
* the firm's first-order and zero-profit conditions (11.5.7): at a profit maximum `η = F_k`,
  `w = F_n`, and profits are zero (`eq_11_5_7`, `firm_zero_profit`);
* with `f(k) = F(k, 1)`: `F_k(k, 1) = f'(k)` and `F_n(k, 1) = f(k) − f'(k)k` (`firm_intensive`);
* the intensive form `F(k, n) = nf(k/n)` and its partials `F_k = f'(k/n)`,
  `F_n = f(k/n) − (k/n)f'(k/n)` (`firm_intensive_form`, `firm_partial_k`, `firm_partial_n`),
  used in §11.11 and §11.12.
-/

namespace LS.FiscalPoliciesGrowth

open Filter Topology

/-- Linear homogeneity of `F` (LS, p. 392): `F(λk, λn) = λF(k, n)` for `λ > 0`. -/
def FirmHomogeneous (F : ℝ × ℝ → ℝ) : Prop := ∀ (lam : ℝ) (x : ℝ × ℝ), 0 < lam →
  F (lam • x) = lam * F x

/-- **Euler's theorem** (LS, p. 403): a linearly homogeneous `F` differentiable at `x = (k, n)`
satisfies `F(k, n) = F_k k + F_n n`. -/
theorem firm_euler {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {L : ℝ × ℝ →L[ℝ] ℝ}
    {x : ℝ × ℝ} (hd : HasFDerivAt F L x) : F x = L (1, 0) * x.1 + L (0, 1) * x.2 := by
  have h1 : HasDerivAt (fun lam : ℝ => F (lam • x)) (L x) 1 := by
    have hl : HasDerivAt (fun lam : ℝ => lam • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have hd' : HasFDerivAt F L ((1 : ℝ) • x) := by simpa using hd
    exact hd'.comp_hasDerivAt (1 : ℝ) hl
  have h2 : HasDerivAt (fun lam : ℝ => F (lam • x)) (F x) 1 := by
    have h3 : HasDerivAt (fun lam : ℝ => lam * F x) (F x) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (F x)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with lam hlam
    exact hF lam x hlam
  have hx : L x = L (1, 0) * x.1 + L (0, 1) * x.2 := by
    have : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [← hx]
  exact h2.unique h1

/-- LS, p. 403: by Euler's theorem the firm's period-`t` profit is
`(F_{kt} − η_t)k_t + (F_{nt} − w_t)n_t`. -/
theorem firm_value {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {L : ℝ × ℝ →L[ℝ] ℝ}
    {x : ℝ × ℝ} (hd : HasFDerivAt F L x) (η w : ℝ) :
    F x - w * x.2 - η * x.1 = (L (1, 0) - η) * x.1 + (L (0, 1) - w) * x.2 := by
  rw [firm_euler hF hd]
  ring

/-- **(11.5.7)** (LS, p. 403): at an (unconstrained local) profit maximum, `η = F_k` and
`w = F_n`. -/
theorem eq_11_5_7 {F : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ} (hd : HasFDerivAt F L x)
    {η w : ℝ} (hmax : IsLocalMax (fun y : ℝ × ℝ => F y - η * y.1 - w * y.2) x) :
    η = L (1, 0) ∧ w = L (0, 1) := by
  have hπ : HasFDerivAt (fun y : ℝ × ℝ => F y - η * y.1 - w * y.2)
      (L - η • ContinuousLinearMap.fst ℝ ℝ ℝ - w • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_smul η
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_smul w
    exact (hd.sub h1).sub h2
  have h0 := hmax.hasFDerivAt_eq_zero hπ
  have e1 := congrArg (fun l => l ((1 : ℝ), (0 : ℝ))) h0
  have e2 := congrArg (fun l => l ((0 : ℝ), (1 : ℝ))) h0
  simp at e1 e2
  constructor <;> linarith

/-- LS, p. 403: with `η = F_k`, `w = F_n` and constant returns, the firm earns zero profit. -/
theorem firm_zero_profit {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {L : ℝ × ℝ →L[ℝ] ℝ}
    {x : ℝ × ℝ} (hd : HasFDerivAt F L x) : F x - L (0, 1) * x.2 - L (1, 0) * x.1 = 0 := by
  rw [firm_value hF hd]
  ring

/-- LS, p. 404: with `f(k) = F(k, 1)`, `F_k(k, 1) = f'(k)` and `F_n(k, 1) = f(k) − f'(k)k`. -/
theorem firm_intensive {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {L : ℝ × ℝ →L[ℝ] ℝ} {k : ℝ}
    (hd : HasFDerivAt F L (k, 1)) :
    HasDerivAt (fun k' => F (k', 1)) (L (1, 0)) k ∧ L (0, 1) = F (k, 1) - L (1, 0) * k := by
  constructor
  · have hl : HasDerivAt (fun k' : ℝ => (k', (1 : ℝ))) ((1 : ℝ), (0 : ℝ)) k :=
      (hasDerivAt_id k).prodMk (hasDerivAt_const k 1)
    exact hd.comp_hasDerivAt k hl
  · have := firm_euler hF hd
    simp only [mul_one] at this
    linarith

/-- LS, p. 431: the intensive form `F(k, n) = n f(k/n)` for `n > 0`, `f(k) = F(k, 1)`. -/
theorem firm_intensive_form {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {k n : ℝ} (hn : 0 < n) :
    F (k, n) = n * F (k / n, 1) := by
  rw [← hF n (k / n, 1) hn]
  simp only [Prod.smul_mk, smul_eq_mul, mul_one]
  rw [mul_div_cancel₀ k hn.ne']

/-- LS, p. 431: `F_k(k, n) = f'(k/n)` for `n > 0`, where `f(k) = F(k, 1)` has derivative
`f'(k/n)` at `k/n`. -/
theorem firm_partial_k {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {f' : ℝ} {k n : ℝ} (hn : 0 < n)
    (hf : HasDerivAt (fun x => F (x, 1)) f' (k / n)) :
    HasDerivAt (fun x => F (x, n)) f' k := by
  have h1 : HasDerivAt (fun x => n * F (x / n, 1)) f' k := by
    have hd : HasDerivAt (fun x : ℝ => x / n) (1 / n) k := by
      simpa using (hasDerivAt_id k).div_const n
    have := (hf.comp k hd).const_mul n
    exact this.congr_deriv (by field_simp)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  exact firm_intensive_form hF hn

/-- LS, p. 431: `F_n(k, n) = f(k/n) − (k/n)f'(k/n)` for `n > 0`. -/
theorem firm_partial_n {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {f' : ℝ} {k n : ℝ} (hn : 0 < n)
    (hf : HasDerivAt (fun x => F (x, 1)) f' (k / n)) :
    HasDerivAt (fun m => F (k, m)) (F (k / n, 1) - k / n * f') n := by
  have hd : HasDerivAt (fun m : ℝ => k / m) (-(k / n ^ 2)) n := by
    have := (hasDerivAt_inv hn.ne').const_mul k
    convert this using 1
    · funext m
      rw [div_eq_mul_inv]
    · ring
  have h1 : HasDerivAt (fun m => m * F (k / m, 1)) (F (k / n, 1) - k / n * f') n := by
    have := (hasDerivAt_id n).mul (hf.comp n hd)
    exact this.congr_deriv (by simp only [id, Function.comp_apply]; field_simp; ring)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hn] with m hm
  exact firm_intensive_form hF hm

end LS.FiscalPoliciesGrowth
