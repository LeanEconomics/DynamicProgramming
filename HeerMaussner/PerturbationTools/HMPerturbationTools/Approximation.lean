/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecificLimits.Basic
import HMFunctionApproximation.Taylor

/-!
# The order of an approximation and the basic perturbation tools

HM, §2.2–§2.3.1, pp. 80–82.

* **(2.1)** (p. 81): `g` is a `k`-th order approximation of `f` at `x̄` if
  `‖f(x̄ + h) − g(x̄ + h)‖/‖h‖ᵏ → 0` as `h → 0`, `h ≠ 0` (`IsApproxOrder`).
* p. 80: `f` is differentiable at `x̄` with derivative `c` iff the tangent
  `g(x̄ + h) = f(x̄) + ch` is a first-order approximation (`approx_tangent_iff`); for `C²`
  functions the error is `½f''(ξ)h²` with `ξ` between `x̄` and `x̄ + h` (`approx_error_lagrange`);
  the Taylor polynomial of degree `k` is a `k`-th order approximation
  (`approx_taylor_order`). The book assumes `f` is `k + 1` times continuously differentiable;
  `k` times suffices (Mathlib's `taylor_isLittleO`).
* §2.3.1 (p. 81): differentiating `f(x, h(x)) = 0` gives `h'(x̄) = −f_x/f_y` when `f_y ≠ 0`
  (`slope_implicit`); the linearised difference equation `x̄_{t+1} = h'(x̄)x̄_t` converges to `0`
  when `|h'(x̄)| < 1` (`linear_deviation_tendsto`, p. 82), and the levels `x_t` to the
  stationary point `x̄` (`linear_level_tendsto`).

The existence of the implicit function is Theorem 13.4.1
(`HM.FunctionApproximation.theorem_13_4_1`).
-/

namespace HM.PerturbationTools

open Filter Topology Finset

/-- **HM, (2.1)**, p. 81: `g` is a `k`-th order approximation of `f` at `x̄`:
`lim_{h → 0, h ≠ 0} ‖f(x̄ + h) − g(x̄ + h)‖/‖h‖ᵏ = 0`. -/
def IsApproxOrder {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (f g : E → F)
    (x : E) (k : ℕ) : Prop :=
  Tendsto (fun h => ‖f (x + h) - g (x + h)‖ / ‖h‖ ^ k) (𝓝[≠] 0) (𝓝 0)

/-- HM, p. 80: `f` is differentiable at `x̄` with derivative `c`
(`f(x̄ + h) = f(x̄) + ch + o(h)`) iff the tangent `g(x̄ + h) = f(x̄) + ch` is a first-order
approximation of `f` at `x̄` in the sense of (2.1). -/
theorem approx_tangent_iff {f : ℝ → ℝ} {c x : ℝ} :
    HasDerivAt f c x ↔ IsApproxOrder f (fun y => f x + c * (y - x)) x 1 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero, IsApproxOrder]
  refine tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : h ≠ 0 := hh
  rw [pow_one, add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    ← abs_div, smul_eq_mul]
  congr 1
  field_simp
  ring

/-- HM, p. 80: if `f` is twice continuously differentiable on an open set containing the
segment from `x̄` to `x̄ + h` (`h ≠ 0`), the error of the tangent approximation is
`o(h) = ½f''(ξ)h²` for some `ξ` strictly between `x̄` and `x̄ + h`. -/
theorem approx_error_lagrange {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {x h : ℝ} (hh : h ≠ 0) (hseg : Set.uIcc x (x + h) ⊆ U) :
    ∃ ξ ∈ Set.uIoo x (x + h),
      f (x + h) - (f x + deriv f x * h) = 1 / 2 * iteratedDeriv 2 f ξ * h ^ 2 := by
  obtain ⟨ξ, hξ, hT⟩ := HM.FunctionApproximation.theorem_13_3_1 (k := 1) hU
    (by exact_mod_cast hf) hh hseg
  refine ⟨ξ, hξ, ?_⟩
  rw [hT]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, iteratedDeriv_one,
    Nat.factorial]
  push_cast
  ring

/-- HM, p. 80: if `f` is `k` times continuously differentiable on the open interval `(a, b)`
and `x̄ ∈ (a, b)`, the Taylor polynomial
`g(x̄ + h) = f(x̄) + f'(x̄)h + ½f''(x̄)h² + ⋯ + (1/k!)f⁽ᵏ⁾(x̄)hᵏ` is a `k`-th order approximation
of `f` at `x̄`: `(f(x̄ + h) − g(x̄ + h))/hᵏ → 0`. (The book assumes `k + 1` derivatives.) -/
theorem approx_taylor_order {f : ℝ → ℝ} {a b x : ℝ} {k : ℕ}
    (hf : ContDiffOn ℝ k f (Set.Ioo a b)) (hx : x ∈ Set.Ioo a b) :
    IsApproxOrder f
      (fun y => ∑ i ∈ range (k + 1), iteratedDeriv i f x / (i.factorial : ℝ) * (y - x) ^ i)
      x k := by
  have hopen : IsOpen (Set.Ioo a b) := isOpen_Ioo
  have hT := taylor_isLittleO (convex_Ioo a b) hx hf
  rw [nhdsWithin_eq_nhds.2 (hopen.mem_nhds hx)] at hT
  have heq : ∀ y, taylorWithinEval f k (Set.Ioo a b) x y =
      ∑ i ∈ range (k + 1), iteratedDeriv i f x / (i.factorial : ℝ) * (y - x) ^ i := by
    intro y
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDerivWithin_of_isOpen hopen hx, smul_eq_mul]
    ring
  simp only [heq] at hT
  have hlim : Tendsto (fun h : ℝ => x + h) (𝓝[≠] 0) (𝓝 x) := by
    have : Tendsto (fun h : ℝ => x + h) (𝓝 0) (𝓝 (x + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := (hT.comp_tendsto hlim).norm_norm.tendsto_div_nhds_zero
  refine h2.congr' ?_
  filter_upwards with h
  simp only [Function.comp_apply, add_sub_cancel_left, norm_pow]

/-- HM, §2.3.1, p. 81: if `f(x, h(x)) = 0` near `x̄`, `h(x̄) = ȳ`, `f` is differentiable at
`(x̄, ȳ)` with partial derivatives `f_x`, `f_y`, and `h` is differentiable at `x̄`, then the
chain rule gives `f_x + f_y h'(x̄) = 0`, hence `h'(x̄) = −f_x/f_y` when `f_y ≠ 0`. -/
theorem slope_implicit {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} {h : ℝ → ℝ} {x h1 : ℝ}
    (hf : HasFDerivAt f f' (x, h x)) (hh : HasDerivAt h h1 x)
    (hzero : ∀ᶠ t in 𝓝 x, f (t, h t) = 0) :
    f' (1, 0) + f' (0, 1) * h1 = 0 ∧ (f' (0, 1) ≠ 0 → h1 = -f' (1, 0) / f' (0, 1)) := by
  have hc : HasDerivAt (fun t => f (t, h t)) (f' (1, h1)) x :=
    hf.comp_hasDerivAt x ((hasDerivAt_id x).prodMk hh)
  have h0 : HasDerivAt (fun t => f (t, h t)) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hzero
  have hval : f' (1, h1) = 0 := hc.unique h0
  have hsplit : f' (1, h1) = f' (1, 0) + f' (0, 1) * h1 := by
    have e : ((1 : ℝ), h1) = ((1 : ℝ), (0 : ℝ)) + h1 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, smul_eq_mul, mul_comm]
  have hsum : f' (1, 0) + f' (0, 1) * h1 = 0 := hsplit ▸ hval
  refine ⟨hsum, fun hy => ?_⟩
  field_simp
  linarith

/-- HM, §2.3.1, p. 82: the deviations `x̄_t = x_t − x̄` of the linearised difference equation
`x̄_{t+1} = h'(x̄)x̄_t` converge to `0` when `|h'(x̄)| < 1`. -/
theorem linear_deviation_tendsto {a : ℝ} (ha : |a| < 1) {xd : ℕ → ℝ}
    (hrec : ∀ t, xd (t + 1) = a * xd t) : Tendsto xd atTop (𝓝 0) := by
  have hform : ∀ t, xd t = a ^ t * xd 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [hrec, ih, pow_succ]; ring
  have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha).mul_const (xd 0)
  rw [zero_mul] at this
  exact this.congr fun t => (hform t).symm

/-- HM, §2.3.1, p. 82: the linear approximation `x_{t+1} = x̄ + h'(x̄)(x_t − x̄)` converges to
the stationary point `x̄` from every starting value when `|h'(x̄)| < 1`. -/
theorem linear_level_tendsto {a xbar : ℝ} (ha : |a| < 1) {x : ℕ → ℝ}
    (hrec : ∀ t, x (t + 1) = xbar + a * (x t - xbar)) : Tendsto x atTop (𝓝 xbar) := by
  have hd := linear_deviation_tendsto ha (xd := fun t => x t - xbar) fun t => by
    simp only [hrec]; ring
  have := hd.add_const xbar
  simp only [sub_add_cancel, zero_add] at this
  exact this

end HM.PerturbationTools
