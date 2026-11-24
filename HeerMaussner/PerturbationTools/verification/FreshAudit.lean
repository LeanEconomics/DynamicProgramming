import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecificLimits.Basic
import HMFunctionApproximation.Taylor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import LinearQuadratic.LSInfiniteHorizon
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Notation
import HMBasicModels.Benchmark
import RationalExpectations.VARMoments
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.Integration
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Perturbation of the deterministic Ramsey model

HM, §2.3.2, pp. 82–88. The equilibrium conditions (2.3)
`g¹ = K_{t+1} − f(K_t) + C_t = 0`, `g² = u'(C_t) − βu'(C_{t+1})f'(K_{t+1}) = 0`, the stationary
solution (2.4) `K = f(K) − C`, `1 = βf'(K)`, and the two ways of solving the model near it.

**The saddle path via the Jacobian.**
* The partial derivatives of `g¹`, `g²` at `(K, C, K, C)` (`eq_2_6_partials`), and the Jacobian
  (2.6) `J = −(D_{t+1}g)⁻¹D_tg = [[1/β, −1], [−u'f''/u'', 1 + βu'f''/u'']]` (`eq_2_6`).
* `det J = 1/β`, `tr J = Δ = 1 + 1/β + βu'f''/u''` (`ramsey_det`, `ramsey_trace`), the
  characteristic polynomial `λ² − Δλ + 1/β` (`ramsey_charpoly`); with `u' > 0`, `u'' < 0`,
  `f'' < 0`: `Δ > 1 + 1/β` (`ramsey_delta_gt`).
* Figure 2.1: `φ(λ) = λ + (1/β)/λ = Δ` iff `λ` is an eigenvalue (`ramsey_phi_iff`); `φ` has its
  minimum at `λ_min = 1/√β > 1` (`ramsey_phi_min`, `ramsey_lammin_gt_one`), `φ(1) = 1 + 1/β`;
  hence the eigenvalues are real with `0 < λ₁ < 1 < λ₂` (`ramsey_eigenvalues`), and every root
  of the characteristic polynomial is `λ₁` or `λ₂` (`ramsey_root_cases`).
* Eigenvectors `(1, 1/β − λ)` (`ramsey_eigenvector`) and the explicit Schur factorisation
  `J = TST⁻¹`, `S = [[λ₁, −1], [0, λ₂]]` (`ramsey_schur`).
* (2.7)–(2.9) for any `2 × 2` Schur factorisation: `y_{t+1} = Sy_t` (`eq_2_7`),
  `y_{2t} = λ₂ᵗy_{20}` diverges unless `y_{20} = 0` (`schur_unstable_diverges`); on the stable
  eigenspace (2.8a), the consumption rule (2.9a) and the savings rule (2.9b) (`eq_2_8a`,
  `eq_2_9a`, `eq_2_9b`); for the Ramsey model `C_t − C = (1/β − λ₁)(K_t − K)`
  (`ramsey_policy_linear`).

**The implicit function theorem route.**
* Differentiating the two identities `h(K) − f(K) + g(K) = 0`,
  `u'(g(K)) − βu'(g(h(K)))f'(h(K)) = 0` at `K` gives the first-order system of Problem 2.2
  (`ramsey_first_order_system`), hence the quadratic (2.11) in `h'(K)` (`eq_2_11`); its roots are
  the eigenvalues (Vieta), and `h'(K) = λ₁` exactly when `h'(K) < 1` (`eq_2_11_stable_root`).

**Corrections.** The text (p. 87) says the IFT policy "coincides with equation (2.9a)" and
speaks of "the approximate savings function (2.9a)"; `h'(K) = λ₁` is the savings rule (2.9b).
The quadratic (2.11) has two roots; the text's "the solution is, thus, `h'(K) = λ₁`" needs the
selection of the stable root (`eq_2_11_stable_root`).
-/

namespace HM.PerturbationTools

open Matrix Filter Topology

/-- HM, (2.6), p. 83: the Jacobian of the Ramsey model at the stationary solution,
`J = [[1/β, −1], [−u'f''/u'', 1 + βu'f''/u'']]`, with `u1 = u'(C)`, `u2 = u''(C)`,
`f2 = f''(K)`. -/
noncomputable def ramseyJac (β u1 u2 f2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / β, -1; -(u1 * f2 / u2), 1 + β * u1 * f2 / u2]

/-- HM, p. 84: `Δ = 1 + 1/β + βu'f''/u''`, the trace of `J`. -/
noncomputable def ramseyDelta (β u1 u2 f2 : ℝ) : ℝ := 1 + 1 / β + β * u1 * f2 / u2

/-- HM, (2.6), p. 83: the matrix of partial derivatives of `(g¹, g²)` with respect to
`(K_{t+1}, C_{t+1})` at the stationary point, `[[1, 0], [−βu'f'', −u'']]`. -/
def ramseyDnext (β u1 u2 f2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -(β * u1 * f2), -u2]

/-- HM, (2.6), p. 83: the matrix of partial derivatives of `(g¹, g²)` with respect to
`(K_t, C_t)` at the stationary point, `[[−1/β, 1], [0, u'']]`. -/
noncomputable def ramseyDnow (β u2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-(1 / β), 1; 0, u2]

/-- HM, (2.3) and (2.6), p. 83: the partial derivatives of
`g¹ = K_{t+1} − f(K_t) + C_t` and `g² = u'(C_t) − βu'(C_{t+1})f'(K_{t+1})` at `(K, C, K, C)`
with `βf'(K) = 1`: `g¹_{K_{t+1}} = 1`, `g¹_{C_{t+1}} = 0`, `g¹_{K_t} = −1/β`, `g¹_{C_t} = 1`,
`g²_{K_{t+1}} = −βu'f''`, `g²_{C_{t+1}} = −u''`, `g²_{K_t} = 0`, `g²_{C_t} = u''` (the entries of
`ramseyDnext` and `ramseyDnow`). Here `fp = f'`, `up = u'`. -/
theorem eq_2_6_partials {f fp up : ℝ → ℝ} {β K C f2 u2 : ℝ} (hβ : β * fp K = 1)
    (hf : HasDerivAt f (fp K) K) (hfp : HasDerivAt fp f2 K) (hup : HasDerivAt up u2 C) :
    HasDerivAt (fun k' => k' - f K + C) 1 K ∧ HasDerivAt (fun _ : ℝ => K - f K + C) 0 C ∧
    HasDerivAt (fun k => K - f k + C) (-(1 / β)) K ∧ HasDerivAt (fun c => K - f K + c) 1 C ∧
    HasDerivAt (fun k' => up C - β * up C * fp k') (-(β * up C * f2)) K ∧
    HasDerivAt (fun c' => up C - β * up c' * fp K) (-u2) C ∧
    HasDerivAt (fun _ : ℝ => up C - β * up C * fp K) 0 K ∧
    HasDerivAt (fun c => up c - β * up C * fp K) u2 C := by
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ
  have hfpK : fp K = 1 / β := by field_simp; linarith
  refine ⟨?_, hasDerivAt_const _ _, ?_, ?_, ?_, ?_, hasDerivAt_const _ _, ?_⟩
  · exact HasDerivAt.congr_deriv (HasDerivAt.fun_add (HasDerivAt.fun_sub (hasDerivAt_id' K)
      (hasDerivAt_const K (f K))) (hasDerivAt_const K C)) (by ring)
  · exact HasDerivAt.congr_deriv (HasDerivAt.fun_add (HasDerivAt.fun_sub (hasDerivAt_const K K)
      hf) (hasDerivAt_const K C)) (by rw [hfpK]; ring)
  · exact HasDerivAt.congr_deriv (HasDerivAt.fun_add (hasDerivAt_const C (K - f K))
      (hasDerivAt_id' C)) (by ring)
  · exact HasDerivAt.congr_deriv (HasDerivAt.fun_sub (hasDerivAt_const K (up C))
      (HasDerivAt.const_mul (β * up C) hfp)) (by ring)
  · exact HasDerivAt.congr_deriv (HasDerivAt.fun_sub (hasDerivAt_const C (up C))
      (HasDerivAt.mul_const (HasDerivAt.const_mul β hup) (fp K))) (by
        rw [mul_comm β u2, mul_assoc, hβ]; ring)
  · exact HasDerivAt.congr_deriv (HasDerivAt.fun_sub hup
      (hasDerivAt_const C (β * up C * fp K))) (by ring)

/-- **HM, (2.6)**, p. 83: `J = −(D_{t+1}g)⁻¹(D_tg)` equals the printed matrix
`[[1/β, −1], [−u'f''/u'', 1 + βu'f''/u'']]` (for `β ≠ 0`, `u'' ≠ 0`). -/
theorem eq_2_6 {β u1 u2 f2 : ℝ} (hβ : β ≠ 0) (hu2 : u2 ≠ 0) :
    ramseyJac β u1 u2 f2 = -((ramseyDnext β u1 u2 f2)⁻¹ * ramseyDnow β u2) := by
  have hdet : IsUnit (ramseyDnext β u1 u2 f2).det := by
    rw [isUnit_iff_ne_zero, ramseyDnext, det_fin_two_of]
    simpa using hu2
  have hmul : ramseyDnext β u1 u2 f2 * ramseyJac β u1 u2 f2 = -ramseyDnow β u2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ramseyDnext, ramseyJac, ramseyDnow, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  rw [← Matrix.mul_neg, ← hmul, Matrix.nonsing_inv_mul_cancel_left _ _ hdet]

/-- HM, p. 84: `det J = 1/β = λ₁λ₂`. -/
theorem ramsey_det {β u1 u2 f2 : ℝ} (hβ : β ≠ 0) (hu2 : u2 ≠ 0) :
    (ramseyJac β u1 u2 f2).det = 1 / β := by
  rw [ramseyJac, det_fin_two_of]
  field_simp
  ring

/-- HM, p. 84: `tr J = Δ = 1 + 1/β + βu'f''/u'' = λ₁ + λ₂`. -/
theorem ramsey_trace (β u1 u2 f2 : ℝ) :
    (ramseyJac β u1 u2 f2).trace = ramseyDelta β u1 u2 f2 := by
  rw [ramseyJac, trace_fin_two_of, ramseyDelta]
  ring

/-- HM, p. 84 (via (12.29)): the characteristic polynomial of `J` is `λ² − Δλ + 1/β`. -/
theorem ramsey_charpoly {β u1 u2 f2 : ℝ} (hβ : β ≠ 0) (hu2 : u2 ≠ 0) (lam : ℝ) :
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - ramseyJac β u1 u2 f2).det =
      lam ^ 2 - ramseyDelta β u1 u2 f2 * lam + 1 / β := by
  rw [ramseyJac, ramseyDelta, det_fin_two]
  simp
  field_simp
  ring

/-- HM, p. 84: with `β > 0`, `u' > 0`, `u'' < 0` and `f'' < 0`, `βu'f''/u'' > 0`, so
`Δ > 1 + 1/β = φ(1)`. -/
theorem ramsey_delta_gt {β u1 u2 f2 : ℝ} (hβ : 0 < β) (hu1 : 0 < u1) (hu2 : u2 < 0)
    (hf2 : f2 < 0) : 1 + 1 / β < ramseyDelta β u1 u2 f2 := by
  have : 0 < β * u1 * f2 / u2 := div_pos_of_neg_of_neg (by nlinarith [mul_pos hβ hu1]) hu2
  rw [ramseyDelta]
  linarith

/-- HM, p. 84: `φ(λ) = λ + (1/β)/λ`. -/
noncomputable def ramseyPhi (β lam : ℝ) : ℝ := lam + 1 / β / lam

/-- HM, p. 84: for `λ ≠ 0`, `φ(λ) = Δ` iff `λ² − Δλ + 1/β = 0`, i.e. iff `λ` is an eigenvalue
of `J` (the intersections in Figure 2.1). -/
theorem ramsey_phi_iff {β D lam : ℝ} (hlam : lam ≠ 0) :
    ramseyPhi β lam = D ↔ lam ^ 2 - D * lam + 1 / β = 0 := by
  rw [ramseyPhi]
  constructor
  · intro h
    rw [← h]
    field_simp
    ring
  · intro h
    field_simp
    linear_combination h

/-- HM, p. 84: `φ'(λ) = 1 − (1/β)λ⁻²` (for `λ ≠ 0`), which vanishes at `λ_min = 1/√β`. -/
theorem ramsey_phi_min {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) :
    HasDerivAt (ramseyPhi β) (1 - 1 / β * (lam ^ 2)⁻¹) lam ∧
      (1 - 1 / β * ((1 / Real.sqrt β) ^ 2)⁻¹ = 0) := by
  constructor
  · have h := HasDerivAt.fun_add (hasDerivAt_id' lam) (HasDerivAt.const_mul (1 / β)
      (hasDerivAt_inv hlam))
    have e : ramseyPhi β = fun x => x + 1 / β * x⁻¹ := by
      funext x; simp [ramseyPhi, div_eq_mul_inv]
    rw [e]
    exact HasDerivAt.congr_deriv h (by ring)
  · rw [div_pow, Real.sq_sqrt hβ.le]
    field_simp
    simp

/-- HM, p. 84: `λ_min = 1/√β > 1` when `0 < β < 1`. -/
theorem ramsey_lammin_gt_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : 1 < 1 / Real.sqrt β := by
  have hs : Real.sqrt β < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hβ1
  rw [lt_div_iff₀ (Real.sqrt_pos.2 hβ0)]
  simpa using hs

/-- The smaller root `λ₁ = (Δ − √(Δ² − 4/β))/2` of `λ² − Δλ + 1/β`. -/
noncomputable def ramseyLam1 (β D : ℝ) : ℝ := (D - Real.sqrt (D ^ 2 - 4 / β)) / 2

/-- The larger root `λ₂ = (Δ + √(Δ² − 4/β))/2` of `λ² − Δλ + 1/β`. -/
noncomputable def ramseyLam2 (β D : ℝ) : ℝ := (D + Real.sqrt (D ^ 2 - 4 / β)) / 2

/-- HM, p. 84, the saddle-point property: if `0 < β < 1` and `Δ > 1 + 1/β` then the
characteristic polynomial `λ² − Δλ + 1/β` has the two real roots `λ₁`, `λ₂` with
`0 < λ₁ < 1 < λ₂`, `λ₁ + λ₂ = Δ` and `λ₁λ₂ = 1/β`. -/
theorem ramsey_eigenvalues {β D : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hD : 1 + 1 / β < D) :
    0 < ramseyLam1 β D ∧ ramseyLam1 β D < 1 ∧ 1 < ramseyLam2 β D ∧
      ramseyLam1 β D + ramseyLam2 β D = D ∧ ramseyLam1 β D * ramseyLam2 β D = 1 / β ∧
      ramseyLam1 β D ^ 2 - D * ramseyLam1 β D + 1 / β = 0 ∧
      ramseyLam2 β D ^ 2 - D * ramseyLam2 β D + 1 / β = 0 := by
  have hib : 1 < 1 / β := by rw [lt_div_iff₀ hβ0]; linarith
  have hD2 : 2 < D := by linarith
  have hq : 0 < 1 / β := by positivity
  have hdisc : 0 < D ^ 2 - 4 / β := by
    have : 4 / β = 4 * (1 / β) := by ring
    nlinarith [sq_nonneg (1 - 1 / β)]
  set s := Real.sqrt (D ^ 2 - 4 / β) with hs
  have hss : s ^ 2 = D ^ 2 - 4 / β := Real.sq_sqrt hdisc.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsD : s < D := by
    rw [hs, Real.sqrt_lt' (by linarith)]
    have : 0 < 4 / β := by positivity
    linarith
  have hsD2 : D - 2 < s := by
    rw [hs, Real.lt_sqrt (by linarith)]
    have : 4 / β = 4 * (1 / β) := by ring
    nlinarith
  unfold ramseyLam1 ramseyLam2
  rw [← hs]
  refine ⟨by linarith, by linarith, by linarith, by ring, ?_, ?_, ?_⟩
  · have : 4 / β = 4 * (1 / β) := by ring
    nlinarith
  · have : 4 / β = 4 * (1 / β) := by ring
    nlinarith
  · have : 4 / β = 4 * (1 / β) := by ring
    nlinarith

/-- HM, p. 84: every root of `λ² − Δλ + 1/β` is `λ₁` or `λ₂` (so `J` has exactly the two
eigenvalues `λ₁ < 1 < λ₂`). -/
theorem ramsey_root_cases {β D lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hD : 1 + 1 / β < D)
    (hlam : lam ^ 2 - D * lam + 1 / β = 0) : lam = ramseyLam1 β D ∨ lam = ramseyLam2 β D := by
  obtain ⟨-, -, -, hsum, hprod, -, -⟩ := ramsey_eigenvalues hβ0 hβ1 hD
  have : (lam - ramseyLam1 β D) * (lam - ramseyLam2 β D) = 0 := by
    have e : (lam - ramseyLam1 β D) * (lam - ramseyLam2 β D) =
        lam ^ 2 - (ramseyLam1 β D + ramseyLam2 β D) * lam +
          ramseyLam1 β D * ramseyLam2 β D := by ring
    rw [e, hsum, hprod, hlam]
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- HM, p. 84: for every root `λ` of `λ² − Δλ + 1/β`, `(1, 1/β − λ)` is an eigenvector of `J`
with eigenvalue `λ`. -/
theorem ramsey_eigenvector {β u1 u2 f2 lam : ℝ} (hβ : β ≠ 0)
    (hlam : lam ^ 2 - ramseyDelta β u1 u2 f2 * lam + 1 / β = 0) :
    ramseyJac β u1 u2 f2 *ᵥ ![1, 1 / β - lam] = lam • ![1, 1 / β - lam] := by
  rw [ramseyDelta] at hlam
  ext i
  fin_cases i
  · simp [ramseyJac, mulVec, dotProduct, Fin.sum_univ_two]
  · have hb : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ
    simp [ramseyJac, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination hlam + (u1 * f2 * u2⁻¹) * hb

/-- HM, p. 85 (footnote 7, (12.33)): an explicit real Schur factorisation of the Ramsey
Jacobian. With `T = [[1, 0], [1/β − λ₁, 1]]` (first column the `λ₁`-eigenvector, `det T = 1`),
`T⁻¹ = [[1, 0], [−(1/β − λ₁), 1]]` and `S = [[λ₁, −1], [0, λ₂]]` where `λ₂ = Δ − λ₁`:
`TT⁻¹ = I`, `T⁻¹T = I` and `J = TST⁻¹`. -/
theorem ramsey_schur {β u1 u2 f2 lam1 : ℝ} (hβ : β ≠ 0)
    (hlam : lam1 ^ 2 - ramseyDelta β u1 u2 f2 * lam1 + 1 / β = 0) :
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1 / β - lam1, 1]
    let Ti : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -(1 / β - lam1), 1]
    T * Ti = 1 ∧ Ti * T = 1 ∧
      ramseyJac β u1 u2 f2 = T * !![lam1, -1; 0, ramseyDelta β u1 u2 f2 - lam1] * Ti := by
  intro T Ti
  have hb : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ
  rw [ramseyDelta] at hlam
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [T, Ti, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [T, Ti, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [ramseyJac, one_div, Fin.zero_eta, Fin.isValue, Fin.mk_one, of_apply, cons_val',
        cons_val_zero, cons_val_one, cons_val_fin_one, ramseyDelta, cons_mul,
        Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons, one_smul, tail_cons, zero_smul,
        empty_vecMul, add_zero, smul_cons, smul_eq_mul, mul_neg, mul_one, neg_sub, smul_empty,
        add_cons, sub_add_sub_cancel', empty_add_empty, empty_mul, Equiv.symm_apply_apply,
        Matrix.mul_apply, Fin.sum_univ_two, neg_mul, one_mul, add_sub_cancel, mul_zero, zero_add, T,
        Ti] <;>
      first
        | ring1
        | linear_combination hlam + (u1 * f2 * u2⁻¹) * hb

/-- The entries of `Mv` for a `2 × 2` matrix `M`. -/
theorem mulVec2_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (i : Fin 2) :
    (M *ᵥ v) i = M i 0 * v 0 + M i 1 * v 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The first entry of `[[a, b], [c, d]]v`. -/
theorem mat2_mulVec_zero (a b c d : ℝ) (v : Fin 2 → ℝ) :
    (!![a, b; c, d] *ᵥ v) 0 = a * v 0 + b * v 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The second entry of `[[a, b], [c, d]]v`. -/
theorem mat2_mulVec_one (a b c d : ℝ) (v : Fin 2 → ℝ) :
    (!![a, b; c, d] *ᵥ v) 1 = c * v 0 + d * v 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- **HM, (2.7)**, p. 85: if `J = TST⁻¹` (with `TT⁻¹ = T⁻¹T = I`) and `x̄_{t+1} = Jx̄_t`, the
new variables `y_t = T⁻¹x̄_t` satisfy `y_{t+1} = Sy_t`. -/
theorem eq_2_7 {J T Ti S : Matrix (Fin 2) (Fin 2) ℝ} (hT : Ti * T = 1) (hJ : J = T * S * Ti)
    {xd : ℕ → Fin 2 → ℝ} (hrec : ∀ t, xd (t + 1) = J *ᵥ xd t) (t : ℕ) :
    Ti *ᵥ xd (t + 1) = S *ᵥ (Ti *ᵥ xd t) := by
  rw [hrec, hJ, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT,
    Matrix.one_mul]

/-- HM, p. 85: with `S = [[λ₁, s₁₂], [0, λ₂]]` the second line of `y_{t+1} = Sy_t` is
`y_{2,t+1} = λ₂y_{2t}`, so `y_{2t} = λ₂ᵗy_{20}`; if `|λ₂| > 1` and `y_{20} ≠ 0` then `|y_{2t}|`
diverges. -/
theorem schur_unstable_diverges {J T Ti : Matrix (Fin 2) (Fin 2) ℝ} {lam1 lam2 s12 : ℝ}
    (hT : Ti * T = 1) (hJ : J = T * !![lam1, s12; 0, lam2] * Ti)
    {xd : ℕ → Fin 2 → ℝ} (hrec : ∀ t, xd (t + 1) = J *ᵥ xd t) :
    (∀ t, (Ti *ᵥ xd t) 1 = lam2 ^ t * (Ti *ᵥ xd 0) 1) ∧
      (1 < |lam2| → (Ti *ᵥ xd 0) 1 ≠ 0 →
        Tendsto (fun t => |(Ti *ᵥ xd t) 1|) atTop atTop) := by
  have hstep : ∀ t, (Ti *ᵥ xd (t + 1)) 1 = lam2 * (Ti *ᵥ xd t) 1 := by
    intro t
    rw [eq_2_7 hT hJ hrec t, mat2_mulVec_one]
    ring
  have hform : ∀ t, (Ti *ᵥ xd t) 1 = lam2 ^ t * (Ti *ᵥ xd 0) 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [hstep, ih, pow_succ]; ring
  refine ⟨hform, fun hl hy => ?_⟩
  have e : (fun t => |(Ti *ᵥ xd t) 1|) = fun t => |lam2| ^ t * |(Ti *ᵥ xd 0) 1| :=
    funext fun t => by rw [hform t, abs_mul, abs_pow]
  rw [e]
  exact (tendsto_pow_atTop_atTop_of_one_lt hl).atTop_mul_const (abs_pos.2 hy)

/-- **HM, (2.8a)**, p. 85: on the stable eigenspace (`y_{20} = 0`) every period has
`y_{2t} = 0`, i.e. `t²¹x̄_{1t} + t²²x̄_{2t} = 0` (`T⁻¹ = (tⁱʲ)`). -/
theorem eq_2_8a {J T Ti : Matrix (Fin 2) (Fin 2) ℝ} {lam1 lam2 s12 : ℝ}
    (hT : Ti * T = 1) (hJ : J = T * !![lam1, s12; 0, lam2] * Ti)
    {xd : ℕ → Fin 2 → ℝ} (hrec : ∀ t, xd (t + 1) = J *ᵥ xd t) (h0 : (Ti *ᵥ xd 0) 1 = 0)
    (t : ℕ) : Ti 1 0 * xd t 0 + Ti 1 1 * xd t 1 = 0 := by
  have := (schur_unstable_diverges hT hJ hrec).1 t
  rw [h0, mul_zero, mulVec2_apply] at this
  exact this

/-- **HM, (2.9a)**, p. 85: the linearised consumption rule on the stable eigenspace,
`C_t − C = −(t²¹/t²²)(K_t − K)` (`x̄ = (K_t − K, C_t − C)`, `t²² ≠ 0`). -/
theorem eq_2_9a {J T Ti : Matrix (Fin 2) (Fin 2) ℝ} {lam1 lam2 s12 : ℝ}
    (hT : Ti * T = 1) (hJ : J = T * !![lam1, s12; 0, lam2] * Ti)
    {xd : ℕ → Fin 2 → ℝ} (hrec : ∀ t, xd (t + 1) = J *ᵥ xd t) (h0 : (Ti *ᵥ xd 0) 1 = 0)
    (h22 : Ti 1 1 ≠ 0) (t : ℕ) : xd t 1 = -(Ti 1 0 / Ti 1 1) * xd t 0 := by
  have := eq_2_8a hT hJ hrec h0 t
  field_simp
  linarith

/-- **HM, (2.8b) and (2.9b)**, p. 85: on the stable eigenspace
`y_{1t} = (t¹¹ − t¹²t²¹/t²²)x̄_{1t}` and, via `y_{1,t+1} = λ₁y_{1t}`, the linearised savings rule
`K_{t+1} − K = λ₁(K_t − K)`. -/
theorem eq_2_9b {J T Ti : Matrix (Fin 2) (Fin 2) ℝ} {lam1 lam2 s12 : ℝ}
    (hT : Ti * T = 1) (hJ : J = T * !![lam1, s12; 0, lam2] * Ti)
    {xd : ℕ → Fin 2 → ℝ} (hrec : ∀ t, xd (t + 1) = J *ᵥ xd t) (h0 : (Ti *ᵥ xd 0) 1 = 0)
    (h22 : Ti 1 1 ≠ 0) (t : ℕ) :
    (Ti *ᵥ xd t) 0 = (Ti 0 0 - Ti 0 1 * (Ti 1 0 / Ti 1 1)) * xd t 0 ∧
      xd (t + 1) 0 = lam1 * xd t 0 := by
  have hdet : Ti.det ≠ 0 := by
    intro h
    have := congrArg det hT
    rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  have hc : Ti 0 0 - Ti 0 1 * (Ti 1 0 / Ti 1 1) ≠ 0 := by
    rw [det_fin_two] at hdet
    intro h
    apply hdet
    field_simp at h
    linarith
  have hy1 : ∀ s, (Ti *ᵥ xd s) 0 = (Ti 0 0 - Ti 0 1 * (Ti 1 0 / Ti 1 1)) * xd s 0 := by
    intro s
    have := eq_2_9a hT hJ hrec h0 h22 s
    simp only [mulVec, dotProduct, Fin.sum_univ_two]
    rw [this]
    ring
  refine ⟨hy1 t, ?_⟩
  have hstep := congrFun (eq_2_7 hT hJ hrec t) 0
  have h2 := (schur_unstable_diverges hT hJ hrec).1 t
  rw [h0, mul_zero] at h2
  have : (!![lam1, s12; 0, lam2] *ᵥ (Ti *ᵥ xd t)) 0 = lam1 * (Ti *ᵥ xd t) 0 := by
    rw [mat2_mulVec_zero, h2]
    ring
  rw [this, hy1, hy1] at hstep
  exact mul_left_cancel₀ hc (by rw [hstep]; ring)

/-- HM, (2.9a), p. 85, for the Ramsey model with the Schur factorisation of `ramsey_schur`:
on the saddle path `C_t − C = (1/β − λ₁)(K_t − K)` and `K_{t+1} − K = λ₁(K_t − K)`. -/
theorem ramsey_policy_linear {β u1 u2 f2 lam1 : ℝ} (hβ : β ≠ 0)
    (hlam : lam1 ^ 2 - ramseyDelta β u1 u2 f2 * lam1 + 1 / β = 0)
    {xd : ℕ → Fin 2 → ℝ} (hrec : ∀ t, xd (t + 1) = ramseyJac β u1 u2 f2 *ᵥ xd t)
    (h0 : xd 0 1 = (1 / β - lam1) * xd 0 0) (t : ℕ) :
    xd t 1 = (1 / β - lam1) * xd t 0 ∧ xd (t + 1) 0 = lam1 * xd t 0 := by
  obtain ⟨-, hT, hJ⟩ := ramsey_schur hβ hlam
  have hy0 : (!![1, 0; -(1 / β - lam1), 1] *ᵥ xd 0) 1 = 0 := by
    simp [mulVec, dotProduct, Fin.sum_univ_two, h0]
    ring
  have ha := eq_2_9a hT hJ hrec hy0 (by simp) t
  have hb := (eq_2_9b hT hJ hrec hy0 (by simp) t).2
  refine ⟨?_, hb⟩
  rw [ha]
  simp

/-- HM, p. 87 and Problem 2.2, p. 116: differentiating the identities
`h(K) − f(K) + g(K) = 0` and `u'(g(K)) − βu'(g(h(K)))f'(h(K)) = 0` (valid near the stationary
`K`, `h(K) = K`, `g(K) = C`) at `K` gives
`h' − f' + g' = 0` and `u''g' − βu'f''h' − βu''f'h'g' = 0`. Here `fp = f'`, `up = u'`, and the
derivatives `h' = h1`, `g' = g1`, `f' = fp K`, `f'' = f2`, `u' = up C`, `u'' = u2`. -/
theorem ramsey_first_order_system {h g f fp up : ℝ → ℝ} {β K C h1 g1 f2 u2 : ℝ}
    (hhK : h K = K) (hgK : g K = C) (hh : HasDerivAt h h1 K) (hg : HasDerivAt g g1 K)
    (hf : HasDerivAt f (fp K) K) (hfp : HasDerivAt fp f2 K) (hup : HasDerivAt up u2 C)
    (hE1 : ∀ᶠ k in 𝓝 K, h k - f k + g k = 0)
    (hE2 : ∀ᶠ k in 𝓝 K, up (g k) - β * up (g (h k)) * fp (h k) = 0) :
    h1 - fp K + g1 = 0 ∧
      u2 * g1 - β * up C * f2 * h1 - β * u2 * fp K * h1 * g1 = 0 := by
  constructor
  · have hd := (hh.sub hf).add hg
    exact hd.unique ((hasDerivAt_const K (0 : ℝ)).congr_of_eventuallyEq hE1)
  · have hgh : HasDerivAt (fun k => g (h k)) (g1 * h1) K := by
      have h1' : HasDerivAt g g1 (h K) := by rw [hhK]; exact hg
      exact h1'.comp K hh
    have hupg : HasDerivAt (fun k => up (g k)) (u2 * g1) K :=
      (by rw [hgK]; exact hup : HasDerivAt up u2 (g K)).comp K hg
    have hupgh : HasDerivAt (fun k => up (g (h k))) (u2 * (g1 * h1)) K := by
      have h1' : HasDerivAt up u2 (g (h K)) := by rw [hhK, hgK]; exact hup
      exact h1'.comp K hgh
    have hfph : HasDerivAt (fun k => fp (h k)) (f2 * h1) K := by
      have h1' : HasDerivAt fp f2 (h K) := by rw [hhK]; exact hfp
      exact h1'.comp K hh
    have hd := hupg.sub ((hupgh.const_mul β).mul hfph)
    have h0 := hd.unique ((hasDerivAt_const K (0 : ℝ)).congr_of_eventuallyEq hE2)
    simp only [hhK, hgK] at h0
    linear_combination h0

/-- **HM, (2.11)**, p. 87: from the first-order system at the stationary point (`βf' = 1`,
`u'' ≠ 0`), `h'` solves `(h')² − (1 + 1/β + βu'f''/u'')h' + 1/β = 0`. -/
theorem eq_2_11 {β u1 u2 f1 f2 h1 g1 : ℝ} (hβ : β * f1 = 1) (hu2 : u2 ≠ 0)
    (e1 : h1 - f1 + g1 = 0) (e2 : u2 * g1 - β * u1 * f2 * h1 - β * u2 * f1 * h1 * g1 = 0) :
    h1 ^ 2 - ramseyDelta β u1 u2 f2 * h1 + 1 / β = 0 := by
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ
  have hf1 : f1 = 1 / β := by field_simp; linarith
  have hg1 : g1 = 1 / β - h1 := by linarith
  rw [ramseyDelta]
  rw [hg1, hf1] at e2
  field_simp at e2 ⊢
  linear_combination e2

/-- HM, p. 87: by Vieta the roots of (2.11) are the eigenvalues `λ₁ < 1 < λ₂` of `J`; the
policy slope is `h'(K) = λ₁` exactly when the stable root is selected (`h'(K) < 1`). The
text's "the solution is, thus, given by `h'(K) = λ₁`" presupposes this selection. -/
theorem eq_2_11_stable_root {β D h1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hD : 1 + 1 / β < D)
    (h : h1 ^ 2 - D * h1 + 1 / β = 0) : h1 = ramseyLam1 β D ↔ h1 < 1 := by
  obtain ⟨-, h1lt, h2gt, -, -, -, -⟩ := ramsey_eigenvalues hβ0 hβ1 hD
  constructor
  · rintro rfl; exact h1lt
  · intro hlt
    rcases ramsey_root_cases hβ0 hβ1 hD h with e | e
    · exact e
    · exact absurd (e ▸ hlt) (not_lt.2 h2gt.le)

end HM.PerturbationTools

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The stochastic linear-quadratic model

HM, §2.4 and Appendix A.3, pp. 88–91 and 111–112. The law of motion (2.12)
`x_{t+1} = Ax_t + Bu_t + ε_{t+1}` with `E ε = 0`, `E εεᵀ = Σ`, and the return (2.14)
`g(x, u) = xᵀQx + 2uᵀSx + uᵀRu` (`S` is `m × n`), discount factor `β`. The book's problem is
Miao's `LSProblem` with `S ↦ Sᵀ` (`LQModel.toLS`); its Riccati operator, gain and
completing-the-square identity are reused (`Miao.LinearQuadratic.LSProblem.loss_add_cont`).

* (2.14): `g(x, u) = [xᵀ, uᵀ][[Q, Sᵀ], [S, R]][x; u]` (`eq_2_14`); concavity requires `Q ≤ 0`
  and `R ≤ 0` (`lq_concave_needs`) but these do not suffice (`lq_concave_not_sufficient`).
* Appendix A.3: `E[(y + ε)ᵀP(y + ε)] = yᵀPy + tr(PΣ)` (`eq_A_3_trace`); hence the expectation
  in (2.16) is (2.17) (`eq_2_17`), with the expansion
  `(Ax + Bu)ᵀP(Ax + Bu) = xᵀAᵀPAx + 2βxᵀAᵀPBu + uᵀBᵀPBu` (`eq_A_3_2`).
* The first-order condition: the right side of (2.17) along `u + tv` is
  `rhs(u) + 2t v·((R + βBᵀPB)u + (S + βBᵀPA)x) + t² vᵀ(R + βBᵀPB)v` (`lq_rhs_line`), its
  derivative at `t = 0` (`lq_rhs_deriv`), and it vanishes iff `u = −Fx` (2.18) (`eq_2_18`).
* (A.3.4) and the DARE (2.19): at `u = −Fx` the right side is
  `xᵀ(Q + βAᵀPA − DᵀC D)x + β tr(PΣ) + βd` with `C = (R + βBᵀPB)⁻¹`, `D = S + βBᵀPA`
  (`eq_A_3_4`); if `P` solves (2.19), `d = β tr(PΣ)/(1 − β)` and `R + βBᵀPB` is negative
  definite, then `v(x) = xᵀPx + d` solves the Bellman equation (2.15)/(2.16) with the unique
  maximiser (2.18) (`eq_2_18_2_19`, `eq_2_15`); the constant `d` is forced (`eq_2_19_d`).
* The Riccati iteration (p. 91): a fixed point is a DARE solution (`lq_riccati_iter_fixed`);
  with `S = 0`, `Q, R` negative definite and `(√βA, √βB)` controllable or stabilisable, the DARE
  has a unique negative semidefinite solution and the iteration converges to it from every
  negative semidefinite `P₀`, e.g. `P₀ = −0.01I` (`lq_riccati_iteration_converges`; the book
  states no conditions).
* The closed loop `x_{t+1} = (A − BF)x_t + ε_{t+1}` (`lq_closed_loop`).
* Certainty equivalence (§2.4.3): `F`, the DARE and the maximiser do not involve `Σ`
  (`lq_certainty_equivalence`).

**Corrections.** (2.17) prints `2uSx` for `2uᵀSx`. Appendix A.3 (p. 112) prints
`P = Q + βAᵀPA + DᵀCᵀD`; the sign is wrong: (A.3.4) gives `P = Q + βAᵀPA − DᵀCᵀD`, which is (2.19)
(`eq_A_3_printed_false`: a scalar model where `P = −2` solves (2.19), and the Bellman equation,
but not the printed equation). The same page writes `xᵀDᵀCᵀ(R + βBᵀPB)CDx = xᵀDᵀCᵀD`, dropping
the trailing `x`.
-/

namespace HM.PerturbationTools

open Matrix Filter Topology MeasureTheory

open scoped MatrixOrder

/-- HM, §2.4.1, p. 89: the stochastic LQ model: law of motion `x' = Ax + Bu + ε` (2.12), return
`xᵀQx + 2uᵀSx + uᵀRu` (2.14) with `S : m × n`, discount factor `β`. -/
structure LQModel (X U : Type*) where
  /-- the state transition matrix -/
  A : Matrix X X ℝ
  /-- the control matrix -/
  B : Matrix X U ℝ
  /-- the state weight -/
  Q : Matrix X X ℝ
  /-- the control weight -/
  R : Matrix U U ℝ
  /-- the cross weight (`m × n`) -/
  S : Matrix U X ℝ
  /-- the discount factor -/
  β : ℝ

namespace LQModel

variable {X U : Type*} [Fintype X] [Fintype U] (M : LQModel X U)

/-- **HM, (2.14)**, p. 89: the current-period return `g(x, u) = xᵀQx + 2uᵀSx + uᵀRu`. -/
def lqReturn (x : X → ℝ) (u : U → ℝ) : ℝ :=
  x ⬝ᵥ (M.Q *ᵥ x) + 2 * (u ⬝ᵥ (M.S *ᵥ x)) + u ⬝ᵥ (M.R *ᵥ u)

/-- The book's problem as Miao's `LSProblem` (`S ↦ Sᵀ`; the shock loading is not used). -/
def toLS : Miao.LinearQuadratic.LSProblem X U X := ⟨M.A, M.B, 0, M.Q, M.R, M.Sᵀ, M.β⟩

/-- HM, (2.18): `R + βBᵀPB` (the inverse of `C` in Appendix A.3). -/
def lqG (P : Matrix X X ℝ) : Matrix U U ℝ := M.R + M.β • (M.Bᵀ * P * M.B)

/-- HM, (2.18): `D = S + βBᵀPA`. -/
def lqD (P : Matrix X X ℝ) : Matrix U X ℝ := M.S + M.β • (M.Bᵀ * P * M.A)

variable [DecidableEq U]

/-- **HM, (2.18)**, p. 90: the feedback matrix `F = (R + βBᵀPB)⁻¹(S + βBᵀPA)`. -/
noncomputable def lqF (P : Matrix X X ℝ) : Matrix U X ℝ := (M.lqG P)⁻¹ * M.lqD P

/-- **HM, (2.19)**, p. 90: the right side of the DARE,
`Q + βAᵀPA − (S + βBᵀPA)ᵀ(R + βBᵀPB)⁻¹(S + βBᵀPA)`. -/
noncomputable def lqRiccati (P : Matrix X X ℝ) : Matrix X X ℝ :=
  M.Q + M.β • (M.Aᵀ * P * M.A) - (M.lqD P)ᵀ * (M.lqG P)⁻¹ * M.lqD P

/-- HM, p. 91: the constant `d = β tr(PΣ)/(1 − β)`. -/
noncomputable def lqConst (P Sig : Matrix X X ℝ) : ℝ := M.β / (1 - M.β) * (P * Sig).trace

/-- **HM, (2.17)**, p. 90: the right side of the Bellman equation after taking expectations,
`g(x, u) + β[(Ax + Bu)ᵀP(Ax + Bu) + tr(PΣ) + d]`. -/
def lqRHS (P Sig : Matrix X X ℝ) (d : ℝ) (x : X → ℝ) (u : U → ℝ) : ℝ :=
  M.lqReturn x u +
    M.β * ((M.A *ᵥ x + M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x + M.B *ᵥ u)) + (P * Sig).trace + d)

omit [DecidableEq U] in
/-- **HM, (2.14)**, p. 89: `g(x, u) = [xᵀ, uᵀ] [[Q, Sᵀ], [S, R]] [x; u]`. -/
theorem eq_2_14 (x : X → ℝ) (u : U → ℝ) :
    Sum.elim x u ⬝ᵥ (fromBlocks M.Q M.Sᵀ M.S M.R *ᵥ Sum.elim x u) = M.lqReturn x u := by
  have h := M.toLS.quad_joint x u
  simp only [toLS, transpose_transpose] at h
  rw [h, Miao.LinearQuadratic.LSProblem.loss, lqReturn]
  simp only
  rw [Miao.LinearQuadratic.LSProblem.dot_S_comm M.Sᵀ x u, transpose_transpose]
  ring

omit [DecidableEq U] in
/-- HM, p. 89: concavity of `g` "requires" `Q` and `R` negative semidefinite: if `g ≤ 0`
everywhere then `xᵀQx ≤ 0` and `uᵀRu ≤ 0`. -/
theorem lq_concave_needs (h : ∀ x u, M.lqReturn x u ≤ 0) :
    (∀ x, x ⬝ᵥ (M.Q *ᵥ x) ≤ 0) ∧ ∀ u, u ⬝ᵥ (M.R *ᵥ u) ≤ 0 := by
  constructor
  · intro x
    simpa [lqReturn] using h x 0
  · intro u
    simpa [lqReturn] using h 0 u

/-- HM, p. 89: negative semidefinite `Q` and `R` do not make `g` concave: with `n = m = 1`,
`Q = R = 0` and `S = 1`, `g(x, u) = 2ux` takes the value `2` at `x = u = 1` and `−2` at
`x = −u = 1`, so the quadratic form is indefinite. -/
theorem lq_concave_not_sufficient :
    let M : LQModel (Fin 1) (Fin 1) := ⟨0, 0, 0, 0, 1, 1⟩
    M.lqReturn 1 1 = 2 ∧ M.lqReturn 1 (-1) = -2 := by
  intro M
  constructor <;> simp [M, lqReturn, dotProduct]

end LQModel

variable {X U : Type*} [Fintype X] [Fintype U]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ε : Ω → X → ℝ) (Sig : Matrix X X ℝ) in
/-- HM, §2.4.1, p. 89: the shock `ε` of (2.12) under the probability measure `μ`: integrable
components and products, `E ε = 0` and `E εεᵀ = Σ`. -/
structure LQShock : Prop where
  prob : IsProbabilityMeasure μ
  int1 : ∀ i, Integrable (fun ω => ε ω i) μ
  int2 : ∀ i j, Integrable (fun ω => ε ω i * ε ω j) μ
  mean : ∀ i, ∫ ω, ε ω i ∂μ = 0
  cov : ∀ i j, ∫ ω, ε ω i * ε ω j ∂μ = Sig i j

omit [Fintype X] in
/-- A concrete `LQShock`: the degenerate shock `ε = 0` (the deterministic problem of
Problem 2.3), with `Σ = 0`. -/
theorem lqShock_zero {Ω : Type*} [MeasurableSpace Ω] (ω₀ : Ω) :
    LQShock (Measure.dirac ω₀) (fun _ => (0 : X → ℝ)) 0 where
  prob := inferInstance
  int1 _ := integrable_const _
  int2 _ _ := by simp
  mean _ := by simp
  cov _ _ := by simp

/-- Pointwise expansion of `(y + e)ᵀP(y + e)`. -/
theorem lq_quad_expand (P : Matrix X X ℝ) (y e : X → ℝ) :
    (y + e) ⬝ᵥ (P *ᵥ (y + e)) = ∑ i, ∑ j, (P i j * (y i * y j) + P i j * y i * e j +
      P i j * y j * e i + P i j * (e i * e j)) := by
  simp only [dotProduct, mulVec, Pi.add_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **HM, Appendix A.3**, p. 111: `E[(y + ε)ᵀP(y + ε)] = yᵀPy + tr(PΣ)`: the linear forms in `ε`
have expectation zero and `E εᵀPε = ∑ᵢⱼ pᵢⱼσᵢⱼ = tr(PΣ)`. Also the integrand is integrable. -/
theorem eq_A_3_trace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε : Ω → X → ℝ}
    {Sig : Matrix X X ℝ} (h : LQShock μ ε Sig) (P : Matrix X X ℝ) (y : X → ℝ) :
    Integrable (fun ω => (y + ε ω) ⬝ᵥ (P *ᵥ (y + ε ω))) μ ∧
      ∫ ω, (y + ε ω) ⬝ᵥ (P *ᵥ (y + ε ω)) ∂μ = y ⬝ᵥ (P *ᵥ y) + (P * Sig).trace := by
  have := h.prob
  have hint : ∀ i j, Integrable (fun ω => P i j * (y i * y j) + P i j * y i * ε ω j +
      P i j * y j * ε ω i + P i j * (ε ω i * ε ω j)) μ := fun i j =>
    (((integrable_const _).add ((h.int1 j).const_mul _)).add ((h.int1 i).const_mul _)).add
      ((h.int2 i j).const_mul _)
  have hval : ∀ i j, ∫ ω, (P i j * (y i * y j) + P i j * y i * ε ω j +
      P i j * y j * ε ω i + P i j * (ε ω i * ε ω j)) ∂μ =
      P i j * (y i * y j) + P i j * Sig i j := by
    intro i j
    have i1 : Integrable (fun ω => P i j * (y i * y j) + P i j * y i * ε ω j) μ :=
      (integrable_const _).add ((h.int1 j).const_mul _)
    have i2 : Integrable (fun ω => P i j * (y i * y j) + P i j * y i * ε ω j +
        P i j * y j * ε ω i) μ := i1.add ((h.int1 i).const_mul _)
    have e1 : ∫ ω, (P i j * (y i * y j) + P i j * y i * ε ω j + P i j * y j * ε ω i +
        P i j * (ε ω i * ε ω j)) ∂μ = ∫ ω, (P i j * (y i * y j) + P i j * y i * ε ω j +
        P i j * y j * ε ω i) ∂μ + ∫ ω, P i j * (ε ω i * ε ω j) ∂μ :=
      integral_add i2 ((h.int2 i j).const_mul _)
    have e2 : ∫ ω, (P i j * (y i * y j) + P i j * y i * ε ω j + P i j * y j * ε ω i) ∂μ =
        ∫ ω, (P i j * (y i * y j) + P i j * y i * ε ω j) ∂μ + ∫ ω, P i j * y j * ε ω i ∂μ :=
      integral_add i1 ((h.int1 i).const_mul _)
    have e3 : ∫ ω, (P i j * (y i * y j) + P i j * y i * ε ω j) ∂μ =
        ∫ _ω, P i j * (y i * y j) ∂μ + ∫ ω, P i j * y i * ε ω j ∂μ :=
      integral_add (integrable_const _) ((h.int1 j).const_mul _)
    rw [e1, e2, e3, integral_const, integral_const_mul, integral_const_mul, integral_const_mul,
      h.mean, h.mean, h.cov]
    simp
  have hsym : ∀ i j, Sig i j = Sig j i := fun i j => by
    rw [← h.cov, ← h.cov]
    simp only [mul_comm]
  simp only [lq_quad_expand]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp only [fun i => integral_finsetSum (μ := μ) Finset.univ fun j _ => hint i j, hval]
  rw [trace, dotProduct]
  simp only [diag, mul_apply, mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsym i j]
  ring

namespace LQModel

variable (M : LQModel X U)

/-- The book's guess `v(x) = xᵀPx + d` (p. 90). -/
def lqValue (P : Matrix X X ℝ) (d : ℝ) (x : X → ℝ) : ℝ := x ⬝ᵥ (P *ᵥ x) + d

/-- **HM, (2.16)–(2.17)**, p. 90: `g(x, u) + βE[v(Ax + Bu + ε)]` with `v(x) = xᵀPx + d` equals
the right side of (2.17). -/
theorem eq_2_17 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε : Ω → X → ℝ}
    {Sig : Matrix X X ℝ} (h : LQShock μ ε Sig) (P : Matrix X X ℝ) (d : ℝ) (x : X → ℝ)
    (u : U → ℝ) :
    M.lqReturn x u + M.β * ∫ ω, lqValue P d (M.A *ᵥ x + M.B *ᵥ u + ε ω) ∂μ =
      M.lqRHS P Sig d x u := by
  have := h.prob
  obtain ⟨hi, hv⟩ := eq_A_3_trace h P (M.A *ᵥ x + M.B *ᵥ u)
  rw [lqRHS]
  congr 2
  simp only [lqValue]
  rw [integral_add hi (integrable_const d), hv, integral_const]
  simp

/-- **HM, (A.3.2)**, p. 111: for symmetric `P`,
`(Ax + Bu)ᵀP(Ax + Bu) = xᵀAᵀPAx + 2xᵀAᵀPBu + uᵀBᵀPBu`. -/
theorem eq_A_3_2 {P : Matrix X X ℝ} (hP : Pᵀ = P) (x : X → ℝ) (u : U → ℝ) :
    (M.A *ᵥ x + M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x + M.B *ᵥ u)) =
      x ⬝ᵥ ((M.Aᵀ * P * M.A) *ᵥ x) + 2 * (x ⬝ᵥ ((M.Aᵀ * P * M.B) *ᵥ u)) +
        u ⬝ᵥ ((M.Bᵀ * P * M.B) *ᵥ u) := by
  have e1 := Miao.LinearQuadratic.SS.LQProblem.dotProduct_transpose_mul_mul M.A P x
  have e2 := Miao.LinearQuadratic.SS.LQProblem.dotProduct_transpose_mul_mul M.B P u
  have e3 : (M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x)) = x ⬝ᵥ ((M.Aᵀ * P * M.B) *ᵥ u) := by
    rw [Miao.LinearQuadratic.SS.LQProblem.dotProduct_mulVec_comm_of_symm hP,
      Miao.LinearQuadratic.SS.LQProblem.mulVec_dotProduct, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [Miao.LinearQuadratic.SS.LQProblem.quad_add hP, e1, e2, e3]

/-- HM, Appendix A.3, p. 111: the right side of (2.17) is the quadratic
`xᵀQx + βxᵀAᵀPAx + β tr(PΣ) + βd + 2uᵀDx + uᵀGu` in `u`, with `G = R + βBᵀPB`,
`D = S + βBᵀPA` (`P` symmetric). -/
theorem lq_rhs_quadratic {P : Matrix X X ℝ} (hP : Pᵀ = P) (Sig : Matrix X X ℝ) (d : ℝ)
    (x : X → ℝ) (u : U → ℝ) :
    M.lqRHS P Sig d x u = x ⬝ᵥ (M.Q *ᵥ x) + M.β * (x ⬝ᵥ ((M.Aᵀ * P * M.A) *ᵥ x)) +
      M.β * (P * Sig).trace + M.β * d + 2 * (u ⬝ᵥ (M.lqD P *ᵥ x)) +
        u ⬝ᵥ (M.lqG P *ᵥ u) := by
  have hD : u ⬝ᵥ (M.lqD P *ᵥ x) = u ⬝ᵥ (M.S *ᵥ x) +
      M.β * (u ⬝ᵥ ((M.Bᵀ * P * M.A) *ᵥ x)) := by
    rw [lqD, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hG : u ⬝ᵥ (M.lqG P *ᵥ u) = u ⬝ᵥ (M.R *ᵥ u) +
      M.β * (u ⬝ᵥ ((M.Bᵀ * P * M.B) *ᵥ u)) := by
    rw [lqG, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hc : x ⬝ᵥ ((M.Aᵀ * P * M.B) *ᵥ u) = u ⬝ᵥ ((M.Bᵀ * P * M.A) *ᵥ x) := by
    rw [Miao.LinearQuadratic.LSProblem.dot_S_comm]
    simp [transpose_mul, hP, Matrix.mul_assoc]
  rw [lqRHS, lqReturn, M.eq_A_3_2 hP, hD, hG, hc]
  ring

/-- HM, Appendix A.3, p. 111: along `u + tv` the right side of (2.17) is the quadratic
`rhs(u) + 2t v·(Gu + Dx) + t² vᵀGv`, `G = R + βBᵀPB`, `D = S + βBᵀPA` (`R`, `P` symmetric). -/
theorem lq_rhs_line {P : Matrix X X ℝ} (hP : Pᵀ = P) (hR : M.Rᵀ = M.R) (Sig : Matrix X X ℝ)
    (d : ℝ) (x : X → ℝ) (u v : U → ℝ) (t : ℝ) :
    M.lqRHS P Sig d x (u + t • v) = M.lqRHS P Sig d x u +
      2 * t * (v ⬝ᵥ (M.lqG P *ᵥ u + M.lqD P *ᵥ x)) + t ^ 2 * (v ⬝ᵥ (M.lqG P *ᵥ v)) := by
  have hBP : (M.Bᵀ * P * M.B)ᵀ = M.Bᵀ * P * M.B := by
    simp [transpose_mul, hP, Matrix.mul_assoc]
  have hGs : (M.lqG P)ᵀ = M.lqG P := by simp [lqG, hR, hBP]
  rw [M.lq_rhs_quadratic hP, M.lq_rhs_quadratic hP,
    Miao.LinearQuadratic.SS.LQProblem.quad_add hGs]
  simp only [add_dotProduct, smul_dotProduct, mulVec_smul, dotProduct_smul, dotProduct_add,
    smul_eq_mul]
  ring

/-- HM, Appendix A.3, p. 111: the derivative of the right side of (2.17) in the direction `v`
is `2v·((R + βBᵀPB)u + (S + βBᵀPA)x)` (the book's `2Sx + 2Ru + 2β(xᵀAᵀPB)ᵀ + 2βBᵀPBu`). -/
theorem lq_rhs_deriv {P : Matrix X X ℝ} (hP : Pᵀ = P) (hR : M.Rᵀ = M.R) (Sig : Matrix X X ℝ)
    (d : ℝ) (x : X → ℝ) (u v : U → ℝ) :
    HasDerivAt (fun t : ℝ => M.lqRHS P Sig d x (u + t • v))
      (2 * (v ⬝ᵥ (M.lqG P *ᵥ u + M.lqD P *ᵥ x))) 0 := by
  have e : (fun t : ℝ => M.lqRHS P Sig d x (u + t • v)) = fun t => M.lqRHS P Sig d x u +
      2 * t * (v ⬝ᵥ (M.lqG P *ᵥ u + M.lqD P *ᵥ x)) + t ^ 2 * (v ⬝ᵥ (M.lqG P *ᵥ v)) :=
    funext fun t => M.lq_rhs_line hP hR Sig d x u v t
  rw [e]
  set c1 := v ⬝ᵥ (M.lqG P *ᵥ u + M.lqD P *ᵥ x)
  set c2 := v ⬝ᵥ (M.lqG P *ᵥ v)
  have h1 : HasDerivAt (fun t : ℝ => 2 * t * c1) (2 * c1) 0 :=
    HasDerivAt.congr_deriv (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const c1) (by ring)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * c2) 0 0 :=
    HasDerivAt.congr_deriv ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c2) (by simp)
  exact HasDerivAt.congr_deriv (HasDerivAt.fun_add (HasDerivAt.fun_add
    (hasDerivAt_const (0 : ℝ) (M.lqRHS P Sig d x u)) h1) h2) (by ring)

variable [DecidableEq U]

/-- **HM, (2.18)**, p. 90: with `R + βBᵀPB` invertible, the first-order condition
`(R + βBᵀPB)u + (S + βBᵀPA)x = 0` holds iff `u = −Fx`. -/
theorem eq_2_18 {P : Matrix X X ℝ} (hG : IsUnit (M.lqG P).det) (x : X → ℝ) (u : U → ℝ) :
    M.lqG P *ᵥ u + M.lqD P *ᵥ x = 0 ↔ u = -(M.lqF P *ᵥ x) := by
  constructor
  · intro h
    have h' : M.lqG P *ᵥ u = -(M.lqD P *ᵥ x) := eq_neg_of_add_eq_zero_left h
    have := congrArg (fun w => (M.lqG P)⁻¹ *ᵥ w) h'
    simp only [mulVec_mulVec, nonsing_inv_mul _ hG, one_mulVec, mulVec_neg] at this
    rw [this, lqF]
  · rintro rfl
    rw [mulVec_neg, lqF, ← mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hG, one_mulVec,
      neg_add_cancel]

/-- The book's Riccati map is Miao's `T` for `toLS` (for symmetric `P`). -/
theorem lq_riccati_eq_T {P : Matrix X X ℝ} (hP : Pᵀ = P) : M.lqRiccati P = M.toLS.T P := by
  simp only [lqRiccati, Miao.LinearQuadratic.LSProblem.T, Miao.LinearQuadratic.LSProblem.G,
    Miao.LinearQuadratic.LSProblem.N, toLS, lqG, lqD, transpose_transpose, transpose_add,
    transpose_smul, transpose_mul, hP, Matrix.mul_assoc]

/-- The book's `F` is Miao's gain `F` for `toLS`. -/
theorem lq_F_eq (P : Matrix X X ℝ) : M.lqF P = M.toLS.F P := by
  simp only [lqF, Miao.LinearQuadratic.LSProblem.F, Miao.LinearQuadratic.LSProblem.G,
    Miao.LinearQuadratic.LSProblem.N, toLS, lqG, lqD, transpose_transpose]

/-- Completing the square for (2.17): `g(x, u) + β(Ax + Bu)ᵀP(Ax + Bu) =
xᵀ(Q + βAᵀPA − DᵀG⁻¹D)x + (u + Fx)ᵀG(u + Fx)` (Miao's `loss_add_cont`). -/
theorem lq_complete_square {P : Matrix X X ℝ} (hP : Pᵀ = P) (hR : M.Rᵀ = M.R)
    (hG : IsUnit (M.lqG P).det) (x : X → ℝ) (u : U → ℝ) :
    M.lqReturn x u + M.β * ((M.A *ᵥ x + M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x + M.B *ᵥ u))) =
      x ⬝ᵥ (M.lqRiccati P *ᵥ x) +
        (u + M.lqF P *ᵥ x) ⬝ᵥ (M.lqG P *ᵥ (u + M.lqF P *ᵥ x)) := by
  have h := M.toLS.loss_add_cont hR hP hG x u
  have hl : M.toLS.loss x u = M.lqReturn x u := by
    rw [Miao.LinearQuadratic.LSProblem.loss, lqReturn]
    simp only [toLS]
    rw [Miao.LinearQuadratic.LSProblem.dot_S_comm M.Sᵀ x u, transpose_transpose]
    ring
  rw [hl] at h
  rw [M.lq_riccati_eq_T hP, M.lq_F_eq]
  exact h

/-- **HM, (A.3.4)**, p. 112: at `u = −Fx` the right side of (2.17) is
`xᵀQx + βxᵀAᵀPAx − xᵀDᵀCᵀDx + β tr(PΣ) + βd`, `C = (R + βBᵀPB)⁻¹` (symmetric, so `Cᵀ = C`). -/
theorem eq_A_3_4 {P : Matrix X X ℝ} (hP : Pᵀ = P) (hR : M.Rᵀ = M.R)
    (hG : IsUnit (M.lqG P).det) (Sig : Matrix X X ℝ) (d : ℝ) (x : X → ℝ) :
    M.lqRHS P Sig d x (-(M.lqF P *ᵥ x)) =
      x ⬝ᵥ (M.Q *ᵥ x) + M.β * (x ⬝ᵥ ((M.Aᵀ * P * M.A) *ᵥ x)) -
        x ⬝ᵥ (((M.lqD P)ᵀ * (M.lqG P)⁻¹ᵀ * M.lqD P) *ᵥ x) + M.β * (P * Sig).trace +
          M.β * d := by
  have hBP : (M.Bᵀ * P * M.B)ᵀ = M.Bᵀ * P * M.B := by
    simp [transpose_mul, hP, Matrix.mul_assoc]
  have hGs : (M.lqG P)ᵀ = M.lqG P := by simp [lqG, hR, hBP]
  have hsq := M.lq_complete_square hP hR hG x (-(M.lqF P *ᵥ x))
  rw [neg_add_cancel, mulVec_zero, dotProduct_zero, add_zero] at hsq
  have : M.lqRHS P Sig d x (-(M.lqF P *ᵥ x)) = (M.lqReturn x (-(M.lqF P *ᵥ x)) +
      M.β * ((M.A *ᵥ x + M.B *ᵥ -(M.lqF P *ᵥ x)) ⬝ᵥ
        (P *ᵥ (M.A *ᵥ x + M.B *ᵥ -(M.lqF P *ᵥ x))))) + M.β * (P * Sig).trace + M.β * d := by
    rw [lqRHS]; ring
  rw [this, hsq, transpose_nonsing_inv, hGs, lqRiccati, sub_mulVec, add_mulVec, smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- **HM, (2.18)–(2.19)**, p. 90: if `R` and `P` are symmetric, `R + βBᵀPB` is negative
definite, `P` solves the DARE (2.19) and `d = β tr(PΣ)/(1 − β)` (`β ≠ 1`), then at every `x`
the right side of (2.17) is maximised by `u = −Fx` (2.18), uniquely, with maximum value
`xᵀPx + d`. -/
theorem eq_2_18_2_19 {P : Matrix X X ℝ} (hP : Pᵀ = P) (hR : M.Rᵀ = M.R)
    (hG : (-(M.lqG P)).PosDef) (hric : M.lqRiccati P = P) (hβ : M.β ≠ 1) (Sig : Matrix X X ℝ)
    (x : X → ℝ) :
    M.lqRHS P Sig (M.lqConst P Sig) x (-(M.lqF P *ᵥ x)) = lqValue P (M.lqConst P Sig) x ∧
      ∀ u, M.lqRHS P Sig (M.lqConst P Sig) x u ≤
          M.lqRHS P Sig (M.lqConst P Sig) x (-(M.lqF P *ᵥ x)) ∧
        (M.lqRHS P Sig (M.lqConst P Sig) x u =
          M.lqRHS P Sig (M.lqConst P Sig) x (-(M.lqF P *ᵥ x)) → u = -(M.lqF P *ᵥ x)) := by
  have hGu : IsUnit (M.lqG P).det := by
    have := (hG.isUnit).neg
    rw [neg_neg] at this
    exact (isUnit_iff_isUnit_det _).1 this
  have hneg : ∀ w : U → ℝ, w ⬝ᵥ (M.lqG P *ᵥ w) ≤ 0 ∧ (w ⬝ᵥ (M.lqG P *ᵥ w) = 0 → w = 0) := by
    intro w
    have hpd := (Miao.LinearQuadratic.SS.LQProblem.posDef_iff_real.1 hG).2
    by_cases hw : w = 0
    · subst hw; simp
    · have := hpd hw
      rw [neg_mulVec, dotProduct_neg] at this
      exact ⟨by linarith, fun h => absurd h (by linarith)⟩
  have hd : M.β * (P * Sig).trace + M.β * M.lqConst P Sig = M.lqConst P Sig := by
    have h1 : (1 : ℝ) - M.β ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
    rw [lqConst]
    field_simp
    ring
  have hform : ∀ u, M.lqRHS P Sig (M.lqConst P Sig) x u = lqValue P (M.lqConst P Sig) x +
      (u + M.lqF P *ᵥ x) ⬝ᵥ (M.lqG P *ᵥ (u + M.lqF P *ᵥ x)) := by
    intro u
    have hsq := M.lq_complete_square hP hR hGu x u
    rw [hric] at hsq
    have e : M.lqRHS P Sig (M.lqConst P Sig) x u = (M.lqReturn x u +
        M.β * ((M.A *ᵥ x + M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x + M.B *ᵥ u)))) +
        (M.β * (P * Sig).trace + M.β * M.lqConst P Sig) := by
      rw [lqRHS]; ring
    rw [e, hsq, hd, lqValue]
    ring
  have hstar : M.lqRHS P Sig (M.lqConst P Sig) x (-(M.lqF P *ᵥ x)) =
      lqValue P (M.lqConst P Sig) x := by
    rw [hform, neg_add_cancel, mulVec_zero, dotProduct_zero, add_zero]
  refine ⟨hstar, fun u => ⟨?_, fun heq => ?_⟩⟩
  · rw [hstar, hform]
    linarith [(hneg (u + M.lqF P *ᵥ x)).1]
  · rw [hstar, hform] at heq
    have := (hneg (u + M.lqF P *ᵥ x)).2 (by linarith)
    exact eq_neg_of_add_eq_zero_left this

/-- **HM, (2.15)**, p. 89: under the hypotheses of `eq_2_18_2_19`, `v(x) = xᵀPx + d` solves the
Bellman equation `v(x) = max_u {g(x, u) + βE v(Ax + Bu + ε)}`, the maximum attained exactly at
`u = −Fx`. -/
theorem eq_2_15 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε : Ω → X → ℝ}
    {Sig : Matrix X X ℝ} (hε : LQShock μ ε Sig) {P : Matrix X X ℝ} (hP : Pᵀ = P)
    (hR : M.Rᵀ = M.R) (hG : (-(M.lqG P)).PosDef) (hric : M.lqRiccati P = P) (hβ : M.β ≠ 1)
    (x : X → ℝ) :
    IsGreatest (Set.range fun u => M.lqReturn x u +
        M.β * ∫ ω, lqValue P (M.lqConst P Sig) (M.A *ᵥ x + M.B *ᵥ u + ε ω) ∂μ)
      (lqValue P (M.lqConst P Sig) x) ∧
    ∀ u, M.lqReturn x u +
        M.β * ∫ ω, lqValue P (M.lqConst P Sig) (M.A *ᵥ x + M.B *ᵥ u + ε ω) ∂μ =
          lqValue P (M.lqConst P Sig) x → u = -(M.lqF P *ᵥ x) := by
  obtain ⟨hstar, hmax⟩ := M.eq_2_18_2_19 hP hR hG hric hβ Sig x
  simp only [M.eq_2_17 hε]
  refine ⟨⟨⟨-(M.lqF P *ᵥ x), hstar⟩, ?_⟩, fun u hu => (hmax u).2 (hu.trans hstar.symm)⟩
  rintro _ ⟨u, rfl⟩
  exact hstar ▸ (hmax u).1

/-- HM, p. 91: comparing constants in (2.17), `d = β tr(PΣ) + βd`, so `d = β tr(PΣ)/(1 − β)`
(`β ≠ 1`). -/
theorem eq_2_19_d {β d t : ℝ} (hβ : β ≠ 1) : d = β * t + β * d ↔ d = β / (1 - β) * t := by
  have h1 : (1 : ℝ) - β ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- HM, p. 91: the closed loop under `u = −Fx` is `x_{t+1} = (A − BF)x_t + ε_{t+1}`. -/
theorem lq_closed_loop (P : Matrix X X ℝ) (x e : X → ℝ) :
    M.A *ᵥ x + M.B *ᵥ (-(M.lqF P *ᵥ x)) + e = (M.A - M.B * M.lqF P) *ᵥ x + e := by
  rw [sub_mulVec, mulVec_neg, mulVec_mulVec, sub_eq_add_neg]

/-- HM, p. 91: the matrix Riccati difference equation `P_{s+1} = T(P_s)` (`T` the right side
of (2.19)): its fixed points are exactly the solutions of the DARE. -/
theorem lq_riccati_iter_fixed (P : Matrix X X ℝ) :
    M.lqRiccati P = P ↔ (M.lqRiccati)^[1] P = P := by
  simp

/-- `(−G)⁻¹ = −G⁻¹` for square matrices. -/
theorem lq_inv_neg (G : Matrix U U ℝ) : (-G)⁻¹ = -G⁻¹ := by
  by_cases h : IsUnit G.det
  · refine inv_eq_left_inv ?_
    rw [neg_mul_neg, nonsing_inv_mul _ h]
  · have h' : ¬IsUnit (-G).det := by
      rw [det_neg, isUnit_iff_ne_zero]
      rw [isUnit_iff_ne_zero, not_not] at h
      simp [h]
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', neg_zero]

/-- The maximisation problem with `S = 0` as Miao's minimisation problem `(−Q, −R)`. -/
def toLSneg : Miao.LinearQuadratic.LSProblem X U X := ⟨M.A, M.B, 0, -M.Q, -M.R, 0, M.β⟩

/-- With `S = 0` and symmetric `P`, the book's Riccati map is `P ↦ −T(−P)` for Miao's
operator `T` of the problem `(−Q, −R)`. -/
theorem lq_riccati_eq_neg (hS : M.S = 0) {P : Matrix X X ℝ} (hP : Pᵀ = P) :
    M.lqRiccati P = -(M.toLSneg.T (-P)) := by
  have hG : M.toLSneg.G (-P) = -(M.lqG P) := by
    simp only [Miao.LinearQuadratic.LSProblem.G, toLSneg, lqG, Matrix.mul_neg, Matrix.neg_mul,
      smul_neg, neg_add]
  have hN : M.toLSneg.N (-P) = -(M.lqD P) := by
    simp only [Miao.LinearQuadratic.LSProblem.N, toLSneg, lqD, hS, transpose_zero,
      Matrix.mul_neg, Matrix.neg_mul, smul_neg, zero_add]
  have hDt : (M.lqD P)ᵀ = M.β • (M.Aᵀ * P * M.B) := by
    simp [lqD, hS, transpose_mul, hP, Matrix.mul_assoc]
  rw [Miao.LinearQuadratic.LSProblem.T, hG, hN, lq_inv_neg, lqRiccati, hDt]
  simp only [toLSneg, Matrix.mul_neg, Matrix.neg_mul, smul_neg, zero_add, neg_neg, neg_sub]
  abel

/-- The Riccati map preserves symmetry (for symmetric `Q`, `R`). -/
theorem lq_riccati_symm (hQ : M.Qᵀ = M.Q) (hR : M.Rᵀ = M.R) {P : Matrix X X ℝ} (hP : Pᵀ = P) :
    (M.lqRiccati P)ᵀ = M.lqRiccati P := by
  have hBP : (M.Bᵀ * P * M.B)ᵀ = M.Bᵀ * P * M.B := by
    simp [transpose_mul, hP, Matrix.mul_assoc]
  have hGs : (M.lqG P)ᵀ = M.lqG P := by simp [lqG, hR, hBP]
  simp only [lqRiccati, transpose_sub, transpose_add, transpose_smul, hQ, transpose_mul,
    transpose_transpose, transpose_nonsing_inv, hGs, Matrix.mul_assoc, hP]

/-- HM, p. 91: **convergence of the Riccati iteration** `P_{s+1} = T(P_s)`. The book states no
conditions; with `S = 0`, `Q` and `R` negative definite, `β ≥ 0` and `(√βA, √βB)`
controllable or stabilisable, the DARE (2.19) has a unique negative semidefinite solution `P`,
and the iteration converges to `P` from every negative semidefinite `P₀` (in particular from
`P₀ = −0.01I`, footnote 11). Proof: Miao's Proposition 9.3.1 for `(−Q, −R)`. -/
theorem lq_riccati_iteration_converges [Nonempty X] [DecidableEq X] (hS : M.S = 0)
    (hQ : (-M.Q).PosDef) (hR : (-M.R).PosDef) (hβ : 0 ≤ M.β)
    (hstab : Miao.LinearQuadratic.ls_Controllable (Real.sqrt M.β • M.A) (Real.sqrt M.β • M.B) ∨
      Miao.LinearQuadratic.ls_Stabilizable (Real.sqrt M.β • M.A) (Real.sqrt M.β • M.B)) :
    ∃ P : Matrix X X ℝ, ((-P).PosSemidef ∧ M.lqRiccati P = P) ∧
      (∀ P' : Matrix X X ℝ, (-P').PosSemidef → M.lqRiccati P' = P' → P' = P) ∧
      ∀ P₀ : Matrix X X ℝ, (-P₀).PosSemidef →
        Tendsto (fun s => (M.lqRiccati)^[s] P₀) atTop (𝓝 P) := by
  have hQs : M.Qᵀ = M.Q := by
    have := (Miao.LinearQuadratic.SS.LQProblem.posDef_iff_real.1 hQ).1
    rw [transpose_neg] at this; exact neg_injective this
  have hRs : M.Rᵀ = M.R := by
    have := (Miao.LinearQuadratic.SS.LQProblem.posDef_iff_real.1 hR).1
    rw [transpose_neg] at this; exact neg_injective this
  have symm_of : ∀ P : Matrix X X ℝ, (-P).PosSemidef → Pᵀ = P := fun P h => by
    have := (Miao.LinearQuadratic.SS.LQProblem.posSemidef_iff_real.1 h).1
    rw [transpose_neg] at this; exact neg_injective this
  obtain ⟨P', ⟨hP'psd, hP'fix⟩, huniq, hconv⟩ :=
    M.toLSneg.proposition_9_3_1 rfl hQ hR hβ hstab
  have hP's : P'ᵀ = P' := (Miao.LinearQuadratic.SS.LQProblem.posSemidef_iff_real.1 hP'psd).1
  have hiter : ∀ P₀ : Matrix X X ℝ, P₀ᵀ = P₀ → ∀ s,
      ((M.lqRiccati)^[s] P₀)ᵀ = (M.lqRiccati)^[s] P₀ ∧
        (M.lqRiccati)^[s] P₀ = -((M.toLSneg.T)^[s] (-P₀)) := by
    intro P₀ hP₀ s
    induction s with
    | zero => simp [hP₀]
    | succ s ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨M.lq_riccati_symm hQs hRs ih.1, ?_⟩
      rw [M.lq_riccati_eq_neg hS ih.1, ih.2, neg_neg]
  refine ⟨-P', ⟨by rwa [neg_neg], ?_⟩, fun P'' hP'' hfix => ?_, fun P₀ hP₀ => ?_⟩
  · rw [M.lq_riccati_eq_neg hS (by rw [transpose_neg, hP's]), neg_neg, hP'fix]
  · have hs := symm_of P'' hP''
    have : M.toLSneg.T (-P'') = -P'' := by
      have := M.lq_riccati_eq_neg hS hs
      rw [hfix] at this
      rw [← neg_neg (M.toLSneg.T (-P'')), ← this]
    rw [← neg_neg P'', huniq (-P'') hP'' this]
  · have h := (hconv (-P₀) hP₀).neg
    refine h.congr fun s => ?_
    exact ((hiter P₀ (symm_of P₀ hP₀) s).2).symm

omit [DecidableEq U] in
/-- HM, §2.4.3, p. 91 (certainty equivalence): the feedback `F`, the DARE and the maximiser
of (2.17) are the same for every shock covariance `Σ`, in particular for the deterministic
problem `Σ = 0`: the right sides of (2.17) for `Σ` and for `0` differ by the constant
`β tr(PΣ)`. -/
theorem lq_certainty_equivalence (P Sig : Matrix X X ℝ) (d : ℝ) (x : X → ℝ) (u : U → ℝ) :
    M.lqRHS P Sig d x u = M.lqRHS P 0 d x u + M.β * (P * Sig).trace := by
  simp only [lqRHS, Matrix.mul_zero, trace_zero]
  ring

/-- **HM, Appendix A.3, p. 112: the printed `P = Q + βAᵀPA + DᵀCᵀD` is false.** Scalar model
`A = B = 1`, `Q = −3/2`, `R = −1`, `S = 0`, `β = 1/2`: `P = −2` is symmetric with
`R + βBᵀPB = −2` negative definite and solves the DARE (2.19) (so `xᵀPx + d` solves the
Bellman equation by `eq_2_15`), but `Q + βAᵀPA + DᵀCᵀD = −3 ≠ −2`. -/
theorem eq_A_3_printed_false :
    let M : LQModel (Fin 1) (Fin 1) := ⟨1, 1, !![-3 / 2], !![-1], 0, 1 / 2⟩
    let P : Matrix (Fin 1) (Fin 1) ℝ := !![-2]
    M.lqG P = !![-2] ∧ (-(M.lqG P)).PosDef ∧ M.lqRiccati P = P ∧
      M.Q + M.β • (M.Aᵀ * P * M.A) + (M.lqD P)ᵀ * (M.lqG P)⁻¹ᵀ * M.lqD P ≠ P := by
  intro M P
  have hG : M.lqG P = !![-2] := by
    ext i j
    fin_cases i; fin_cases j
    simp [M, P, lqG]
    norm_num
  have hinv : (!![-2] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![-1 / 2] := by
    refine inv_eq_left_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp
  have hD : M.lqD P = !![-1] := by
    ext i j
    fin_cases i; fin_cases j
    simp [M, P, lqD]
  refine ⟨hG, ?_, ?_, ?_⟩
  · rw [hG, Miao.LinearQuadratic.SS.LQProblem.posDef_iff_real]
    refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun v hv => ?_⟩
    have hv0 : v 0 ≠ 0 := by
      intro h; apply hv; ext i; fin_cases i; simpa using h
    simp [dotProduct, mulVec]
    nlinarith [mul_self_pos.2 hv0]
  · rw [lqRiccati, hG, hD, hinv]
    ext i j
    fin_cases i; fin_cases j
    simp [M, P, Matrix.mul_apply]
    norm_num
  · rw [hG, hD, hinv]
    intro h
    have := congrFun (congrFun h 0) 0
    simp [M, P, Matrix.mul_apply] at this
    norm_num at this

end LQModel

end HM.PerturbationTools

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The canonical DSGE model

HM, §2.5–§2.6.1, pp. 92–97.

**The example (2.20).** The benchmark model of Example 1.6.1 written as eight residual equations
in `(k', z', u', k, z, u)`, `u = (y, c, i, L, w, r, λ)`, `z = ln Z` (`bmResid`); it is a
canonical model with `n(x) = 1`, `n(y) = 7`, `n(z) = 1` (`bmCanonical`), and its deterministic
stationary solution (2.24) is the stationary solution (1.65) (`eq_2_20_stationary`, via
`HM.BasicModels.eq_1_65`).

**The canonical model (2.21).** `0 = E_t g(x_{t+1}, y_{t+1}, z_{t+1}, x_t, y_t, z_t)` (2.21a),
`z_{t+1} = Rz_t + σΩε_{t+1}` (2.21b)–(2.21c) (`CanonicalModel`, `canonNext`); the composite
system (2.25) under the policies (2.23) `x_{t+1} = hˣ(x_t, z_t, σ)`, `y_t = hʸ(x_t, z_t, σ)`
(`canonComposite`, `canonResidual`, `IsCanonSolution`); expectations are over a finitely
supported shock with `E ε = 0`, `E εεᵀ = I` (2.21d) (`IsCanonShock`; the book's normal shocks are
not finitely supported, see the departure below).

* (2.24): a solution with `hˣ(x̄, 0, 0) = x̄`, `hʸ(x̄, 0, 0) = ȳ` has `g(x̄, ȳ, 0, x̄, ȳ, 0) = 0`
  (`eq_2_24`).
* p. 94: `Σ_η = E ηηᵀ = ΩΩᵀ` (`eq_2_21_cov`); a positive semidefinite `Σ_η` has the factorisation
  `Σ_η = CΛCᵀ`, `CCᵀ = I`, `Λ ≥ 0` diagonal (`omega_spectral`), and `Ω = CΛ^{1/2}Cᵀ` is a symmetric
  square root, `ΩΩᵀ = Σ_η` (`omega_sqrt`).
* (2.21e), (2.22a)–(2.22b): the entries of `η(ηᵀ ⊗ ηᵀ)` are `ηᵢηⱼηₖ` in the layout (2.22a)
  (`eq_2_21e`), and `sᵢⱼₖ = ∑ₛᵣₗ ΩᵢₛΩⱼᵣΩₖₗ E(εₛεᵣεₗ)` (`eq_2_22b`), so `S = 0` when all third
  moments of `ε` vanish (`eq_2_22_S_zero`); independent components with symmetric laws have all
  third moments zero (`eq_2_22_third_moments_zero`).
* p. 95: `z_{t+1} = Rz_t` converges to `0` from every start iff every eigenvalue of `R` is inside
  the unit circle (`canon_var_stable_iff`, footnote 12, from Miao), and then the second-moment
  (Lyapunov) equation `C = RCRᵀ + σ²ΩΩᵀ` of (2.21b) has exactly one solution
  (`canon_var_lyapunov`).

**Corrections.** p. 95: "Independence implies `σ_{srl} = E(εₛ)E(εᵣ)E(εₗ)`" is false when indices
coincide (`eq_2_22_product_false`: a mean-zero, unit-variance shock with `E ε³ = 3/2`); the
conclusion `σ_{srl} = 0` survives by the case split of `eq_2_22_third_moments_zero`, which uses
`E(εₛ²εₗ) = E(εₛ²)E(εₗ)` for `s ≠ l`. (2.20i) prints `+ε_{t+1}` for `−ε_{t+1}` (harmless for the
symmetric normal shock). Footnote 12 ends mid-sentence.

**Departure.** Expectations in (2.25) are finite sums over a finitely supported shock (as in
Miao's `IsFiniteShock`), so that differentiation commutes with `E` (used in
`HMPerturbationTools.CertaintyEquivalence`); the moment results (`eq_2_21_cov`, `eq_2_22b`,
`eq_2_22_third_moments_zero`) are for general probability measures.
-/

namespace HM.PerturbationTools

open Matrix MeasureTheory ProbabilityTheory Filter Topology

open scoped Kronecker

/-! ### The example (2.20) -/

/-- **HM, (2.20a)–(2.20h)**, p. 92 (deterministic part; (2.20i) is the exogenous process): the
eight residuals at `(k', z', u', k, z, u)` with `u = (y, c, i, L, w, r, λ)`, `Z = eᶻ`,
`a` the growth factor. -/
noncomputable def bmResid (α β δ η θ a : ℝ) (k1 _z1 : ℝ) (u1 : Fin 7 → ℝ) (k z : ℝ)
    (u : Fin 7 → ℝ) : Fin 8 → ℝ :=
  ![u 1 ^ (-η) * (1 - u 3) ^ (θ * (1 - η)) - u 6,
    θ * u 1 - u 4 * (1 - u 3),
    u 0 - Real.exp z * k ^ α * u 3 ^ (1 - α),
    u 4 - (1 - α) * u 0 / u 3,
    u 5 - α * u 0 / k,
    u 0 - u 1 - u 2,
    a * k1 - (1 - δ) * k - u 2,
    u 6 - β * a ^ (-η) * (u1 6 * (1 - δ + u1 5))]

/-- The state of the canonical model, `s = (x', y', z', x, y, z)` (HM, p. 98). -/
abbrev CanonState (nx ny nz : ℕ) : Type :=
  (Fin nx → ℝ) × (Fin ny → ℝ) × (Fin nz → ℝ) × (Fin nx → ℝ) × (Fin ny → ℝ) × (Fin nz → ℝ)

/-- The argument `w = (x, z, σ)` of the policy functions (2.23). -/
abbrev CanonArg (nx nz : ℕ) : Type := (Fin nx → ℝ) × (Fin nz → ℝ) × ℝ

/-- **HM, (2.21)**, p. 94: the canonical DSGE model: the equations (2.21a)
`0 = E_t g(x_{t+1}, y_{t+1}, z_{t+1}, x_t, y_t, z_t)` (`n(x) + n(y)` equations) and the exogenous
VAR(1) (2.21b)–(2.21c) `z_{t+1} = Rz_t + σΩε_{t+1}`. -/
structure CanonicalModel (nx ny nz : ℕ) where
  /-- the equilibrium conditions -/
  g : CanonState nx ny nz → Fin (nx + ny) → ℝ
  /-- the VAR(1) matrix of the exogenous states -/
  R : Matrix (Fin nz) (Fin nz) ℝ
  /-- the loading `Ω` of the innovations -/
  Om : Matrix (Fin nz) (Fin nz) ℝ

/-- HM, (2.20), p. 92: the benchmark model as a canonical model with `x = k`, `z = ln Z`,
`y = u = (y, c, i, L, w, r, λ)`, `R = ρ`, `Ω = σ_ε`. -/
noncomputable def bmCanonical (α β δ η θ a ρ σε : ℝ) : CanonicalModel 1 7 1 where
  g s := bmResid α β δ η θ a (s.1 0) (s.2.2.1 0) s.2.1 (s.2.2.2.1 0) (s.2.2.2.2.2 0) s.2.2.2.2.1
  R := !![ρ]
  Om := !![σε]

/-- **HM, (2.20) and (2.24)**, pp. 92 and 96: at a deterministic stationary point
`s = (k, 0, u, k, 0, u)` of (2.20) (`k, L, c, λ > 0`, `L < 1`, `α ∈ (0, 1)`), the residuals
vanish only if the stationary solution (1.65a)–(1.65d) holds. -/
theorem eq_2_20_stationary {α β δ η θ a : ℝ} {k : ℝ} {u : Fin 7 → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (ha : 0 < a) (hθ : 0 < θ) (hk : 0 < k) (hL0 : 0 < u 3)
    (hL1 : u 3 < 1) (hc : 0 < u 1) (hl : u 6 ≠ 0)
    (h0 : bmResid α β δ η θ a k 0 u k 0 u = 0) :
    u 0 / k = (a ^ η - β * (1 - δ)) / (α * β) ∧ u 1 / k = u 0 / k - (a - 1 + δ) ∧
      u 3 / (1 - u 3) = (1 - α) / θ * ((u 0 / k) / (u 1 / k)) ∧
      k / u 3 = (u 0 / k) ^ (1 / (α - 1)) := by
  have e : ∀ i, bmResid α β δ η θ a k 0 u k 0 u i = 0 := fun i => congrFun h0 i
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  have e5 := e 5
  have e6 := e 6
  have e7 := e 7
  simp only [bmResid, Fin.isValue, Real.exp_zero, one_mul, cons_val_one, cons_val_zero,
    cons_val] at e1 e2 e3 e4 e5 e6 e7
  refine HM.BasicModels.eq_1_65 (i := u 2) (w := u 4) (r := u 5) hα0 hα1 hβ ha hθ hk hL0 hL1 hc
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  have : u 6 * (1 - β * a ^ (-η) * (1 - δ + u 5)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hl
  · linarith

/-! ### The canonical model (2.21)–(2.25) -/

/-- **HM, (2.21d)**, p. 94: a finitely supported shock `ε` (value `e k` with probability `p k`)
with `E ε = 0` and `E εεᵀ = I`. -/
structure IsCanonShock {nz K : ℕ} (p : Fin K → ℝ) (e : Fin K → Fin nz → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ p k
  sum_one : ∑ k, p k = 1
  mean_zero : ∑ k, p k • e k = 0
  cov_id : ∀ i j, ∑ k, p k * (e k i * e k j) = if i = j then 1 else 0

/-- A concrete shock for (2.21d): `ε = ±1` with probability `1/2` each (`n(z) = 1`). -/
theorem isCanonShock_pm :
    IsCanonShock (nz := 1) (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![fun _ => 1, fun _ => -1] where
  nonneg k := by fin_cases k <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_two]
  mean_zero := by ext i; simp [Fin.sum_univ_two]
  cov_id i j := by
    fin_cases i; fin_cases j
    norm_num [Fin.sum_univ_two]

namespace CanonicalModel

variable {nx ny nz : ℕ} (M : CanonicalModel nx ny nz)

/-- **HM, (2.21b)–(2.21c)**, p. 94: `z_{t+1} = Rz_t + σΩε_{t+1}` at `w = (x, z, σ)`, `ε = e`. -/
def canonNext (w : CanonArg nx nz) (e : Fin nz → ℝ) : Fin nz → ℝ :=
  M.R *ᵥ w.2.1 + w.2.2 • (M.Om *ᵥ e)

/-- **HM, (2.25)**, p. 97: the vector `s_t` under the policies (2.23):
`(hˣ(w), hʸ(hˣ(w), Rz + σΩε, σ), Rz + σΩε, x, hʸ(w), z)`. -/
def canonComposite (hx : CanonArg nx nz → Fin nx → ℝ) (hy : CanonArg nx nz → Fin ny → ℝ)
    (w : CanonArg nx nz) (e : Fin nz → ℝ) : CanonState nx ny nz :=
  (hx w, hy (hx w, M.canonNext w e, w.2.2), M.canonNext w e, w.1, hy w, w.2.1)

/-- **HM, (2.25)**, p. 97: `E_t g(s_t)` under the policies, for the shock `(p, e)`. -/
def canonResidual (hx : CanonArg nx nz → Fin nx → ℝ) (hy : CanonArg nx nz → Fin ny → ℝ)
    {K : ℕ} (p : Fin K → ℝ) (e : Fin K → Fin nz → ℝ) (w : CanonArg nx nz) : Fin (nx + ny) → ℝ :=
  ∑ k, p k • M.g (M.canonComposite hx hy w (e k))

/-- HM, p. 97: the policies `hˣ`, `hʸ` solve the model: (2.25) holds for all `x`, `z`, `σ`. -/
def IsCanonSolution (hx : CanonArg nx nz → Fin nx → ℝ) (hy : CanonArg nx nz → Fin ny → ℝ)
    {K : ℕ} (p : Fin K → ℝ) (e : Fin K → Fin nz → ℝ) : Prop :=
  ∀ w, M.canonResidual hx hy p e w = 0

/-- **HM, (2.24)**, p. 96: at `σ = 0` the shock drops out, and a solution with
`hˣ(x̄, 0, 0) = x̄`, `hʸ(x̄, 0, 0) = ȳ` satisfies `g(x̄, ȳ, 0, x̄, ȳ, 0) = 0`. -/
theorem eq_2_24 {hx : CanonArg nx nz → Fin nx → ℝ} {hy : CanonArg nx nz → Fin ny → ℝ} {K : ℕ}
    {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ} (hp : ∑ k, p k = 1)
    (hsol : M.IsCanonSolution hx hy p e) {xb : Fin nx → ℝ} {yb : Fin ny → ℝ}
    (hxb : hx (xb, 0, 0) = xb) (hyb : hy (xb, 0, 0) = yb) :
    M.g (xb, yb, 0, xb, yb, 0) = 0 := by
  have h := hsol (xb, 0, 0)
  have hc : ∀ k, M.canonComposite hx hy (xb, 0, 0) (e k) = (xb, yb, 0, xb, yb, 0) := by
    intro k
    simp [canonComposite, canonNext, hxb, hyb]
  simp only [canonResidual, hc, ← Finset.sum_smul, hp, one_smul] at h
  exact h

/-- A concrete solved canonical model (non-vacuity of `IsCanonSolution`): `n(x) = n(y) = n(z) = 1`,
`g(s) = (x' − x, y)`, `hˣ(x, z, σ) = x`, `hʸ = 0`, any shock. -/
theorem canon_solution_example {K : ℕ} (p : Fin K → ℝ) (e : Fin K → Fin 1 → ℝ) :
    let M : CanonicalModel 1 1 1 := ⟨fun s => ![s.1 0 - s.2.2.2.1 0, s.2.1 0], 0, 0⟩
    M.IsCanonSolution (fun w => w.1) (fun _ => 0) p e := by
  intro M w
  ext i
  fin_cases i <;> simp [M, canonResidual, canonComposite]

end CanonicalModel

/-! ### Moments of the innovations -/

/-- Pointwise: `(Ωε)ᵢ(Ωε)ⱼ = ∑ₛ∑ᵣ ΩᵢₛΩⱼᵣ εₛεᵣ`. -/
theorem canon_prod2 {n : Type*} [Fintype n] (Om : Matrix n n ℝ) (v : n → ℝ) (i j : n) :
    (Om *ᵥ v) i * (Om *ᵥ v) j = ∑ s, ∑ r, Om i s * Om j r * (v s * v r) := by
  simp only [mulVec, dotProduct, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  ring

/-- Pointwise: `(Ωε)ᵢ(Ωε)ⱼ(Ωε)ₖ = ∑ₛ∑ᵣ∑ₗ ΩᵢₛΩⱼᵣΩₖₗ εₛεᵣεₗ`. -/
theorem canon_prod3 {n : Type*} [Fintype n] (Om : Matrix n n ℝ) (v : n → ℝ) (i j k : n) :
    (Om *ᵥ v) i * (Om *ᵥ v) j * (Om *ᵥ v) k =
      ∑ s, ∑ r, ∑ l, Om i s * Om j r * Om k l * (v s * v r * v l) := by
  rw [canon_prod2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [mulVec, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **HM, p. 94**: `Σ_η = E ηηᵀ = E Ωεεᵀ Ωᵀ = ΩIΩᵀ = ΩΩᵀ` for `η = Ωε` with `E εεᵀ = I` (and
integrable products). -/
theorem eq_2_21_cov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : Type*} [Fintype n]
    [DecidableEq n] {ε : Ω → n → ℝ} (hint : ∀ s r, Integrable (fun ω => ε ω s * ε ω r) μ)
    (hcov : ∀ s r, ∫ ω, ε ω s * ε ω r ∂μ = (1 : Matrix n n ℝ) s r) (Om : Matrix n n ℝ)
    (i j : n) : ∫ ω, (Om *ᵥ ε ω) i * (Om *ᵥ ε ω) j ∂μ = (Om * Omᵀ) i j := by
  simp only [canon_prod2]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun r _ => (hint s r).const_mul _]
  simp only [fun s => integral_finsetSum (μ := μ) Finset.univ
    fun r _ => (hint s r).const_mul (Om i s * Om j r), integral_const_mul, hcov]
  simp [mul_apply, Matrix.one_apply]

/-- HM, p. 94: if `Σ_η = CΛCᵀ` with `CCᵀ = CᵀC = I` and `Λ = diag(λ)`, `λ ≥ 0`, then
`Ω = CΛ^{1/2}Cᵀ` is symmetric and `ΩΩᵀ = Σ_η` (Greene's square root). -/
theorem omega_sqrt {n : Type*} [Fintype n] [DecidableEq n] {C : Matrix n n ℝ} {lam : n → ℝ}
    (hC : Cᵀ * C = 1) (hlam : ∀ i, 0 ≤ lam i) :
    let Om := C * diagonal (fun i => Real.sqrt (lam i)) * Cᵀ
    Omᵀ = Om ∧ Om * Omᵀ = C * diagonal lam * Cᵀ := by
  intro Om
  have hT : Omᵀ = Om := by
    simp [Om, transpose_mul, Matrix.mul_assoc]
  refine ⟨hT, ?_⟩
  rw [hT]
  simp only [Om]
  have hd : diagonal (fun i => Real.sqrt (lam i)) * diagonal (fun i => Real.sqrt (lam i)) =
      diagonal lam := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hlam i)
  calc C * diagonal (fun i => Real.sqrt (lam i)) * Cᵀ *
        (C * diagonal (fun i => Real.sqrt (lam i)) * Cᵀ)
      = C * diagonal (fun i => Real.sqrt (lam i)) * (Cᵀ * C) *
          diagonal (fun i => Real.sqrt (lam i)) * Cᵀ := by simp only [Matrix.mul_assoc]
    _ = C * diagonal lam * Cᵀ := by rw [hC, Matrix.mul_one, Matrix.mul_assoc C, hd]

/-- HM, p. 94: every positive semidefinite `Σ_η` is `CΛCᵀ` with `C` orthogonal (`CCᵀ = CᵀC = I`)
and `Λ` diagonal with the (nonnegative) eigenvalues (the spectral theorem). -/
theorem omega_spectral {n : Type*} [Fintype n] [DecidableEq n] {Sg : Matrix n n ℝ}
    (hS : Sg.PosSemidef) :
    ∃ C : Matrix n n ℝ, ∃ lam : n → ℝ, C * Cᵀ = 1 ∧ Cᵀ * C = 1 ∧ (∀ i, 0 ≤ lam i) ∧
      Sg = C * diagonal lam * Cᵀ := by
  refine ⟨(hS.1.eigenvectorUnitary : Matrix n n ℝ), hS.1.eigenvalues, ?_, ?_,
    hS.eigenvalues_nonneg, ?_⟩
  · have := Unitary.coe_mul_star_self hS.1.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  · have := Unitary.coe_star_mul_self hS.1.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  · conv_lhs => rw [hS.1.spectral_theorem]
    simp [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

/-- **HM, (2.21e) and (2.22a)**, p. 94: the matrix `η(ηᵀ ⊗ ηᵀ)` (`n(z) × n(z)²`) has entry
`ηᵢηⱼηₖ` in row `i` and column `(j, k)`, the column order of (2.22a). -/
theorem eq_2_21e {n : Type*} (η : n → ℝ) (i j k : n) :
    (replicateCol (Unit × Unit) η * (replicateRow Unit η ⊗ₖ replicateRow Unit η)) i (j, k) =
      η i * η j * η k := by
  simp [mul_apply, mul_assoc]

/-- **HM, (2.22b)**, p. 94: `sᵢⱼₖ = E(ηᵢηⱼηₖ) = ∑ₛ∑ᵣ∑ₗ ΩᵢₛΩⱼᵣΩₖₗ E(εₛεᵣεₗ)` for `η = Ωε`. -/
theorem eq_2_22b {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : Type*} [Fintype n]
    {ε : Ω → n → ℝ} (hint : ∀ s r l, Integrable (fun ω => ε ω s * ε ω r * ε ω l) μ)
    (Om : Matrix n n ℝ) (i j k : n) :
    ∫ ω, (Om *ᵥ ε ω) i * (Om *ᵥ ε ω) j * (Om *ᵥ ε ω) k ∂μ =
      ∑ s, ∑ r, ∑ l, Om i s * Om j r * Om k l * ∫ ω, ε ω s * ε ω r * ε ω l ∂μ := by
  simp only [canon_prod3]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun r _ =>
    integrable_finsetSum _ fun l _ => (hint s r l).const_mul _]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun l _ =>
    (hint s r l).const_mul _]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ fun l _ => (hint s r l).const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]

/-- HM, p. 95: `S` is the zero matrix if `E(εₛεᵣεₗ) = 0` for all `s, r, l`. -/
theorem eq_2_22_S_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : Type*} [Fintype n]
    {ε : Ω → n → ℝ} (hint : ∀ s r l, Integrable (fun ω => ε ω s * ε ω r * ε ω l) μ)
    (h0 : ∀ s r l, ∫ ω, ε ω s * ε ω r * ε ω l ∂μ = 0) (Om : Matrix n n ℝ) (i j k : n) :
    ∫ ω, (Om *ᵥ ε ω) i * (Om *ᵥ ε ω) j * (Om *ᵥ ε ω) k ∂μ = 0 := by
  rw [eq_2_22b hint]
  simp [h0]

/-- A symmetric law has zero third moment: if `X` and `−X` have the same distribution then
`E X³ = 0`. -/
theorem canon_third_moment_symm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hX : Measurable X) (hsym : μ.map X = μ.map (fun ω => -X ω)) : ∫ ω, X ω ^ 3 ∂μ = 0 := by
  have h1 : ∫ ω, X ω ^ 3 ∂μ = ∫ x, x ^ 3 ∂(μ.map X) := by
    rw [integral_map hX.aemeasurable (continuous_pow 3).aestronglyMeasurable]
  have h2 : ∫ ω, (-X ω) ^ 3 ∂μ = ∫ x, x ^ 3 ∂(μ.map (fun ω => -X ω)) := by
    rw [integral_map (φ := fun ω => -X ω) (by fun_prop : Measurable fun ω => -X ω).aemeasurable
      (continuous_pow 3).aestronglyMeasurable]
  have h3 : ∫ ω, (-X ω) ^ 3 ∂μ = -∫ ω, X ω ^ 3 ∂μ := by
    rw [← integral_neg]; congr 1; funext ω; ring
  rw [← hsym, ← h1] at h2
  linarith

/-- **HM, p. 95**: if the components of `ε` are independent, have mean zero and symmetric
laws, then `σ_{srl} = E(εₛεᵣεₗ) = 0` for all `s, r, l`, hence `S = 0`. Cases: all indices
distinct (`E εₛ · E(εᵣεₗ)`), exactly two equal (`E εₛ² · E εₗ`), all equal (symmetry). -/
theorem eq_2_22_third_moments_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : Type*} {ε : Ω → n → ℝ} (hmeas : ∀ s, Measurable fun ω => ε ω s)
    (hind : iIndepFun (fun s ω => ε ω s) μ) (hmean : ∀ s, ∫ ω, ε ω s ∂μ = 0)
    (hsym : ∀ s, μ.map (fun ω => ε ω s) = μ.map (fun ω => -ε ω s)) (s r l : n) :
    ∫ ω, ε ω s * ε ω r * ε ω l ∂μ = 0 := by
  have am : ∀ s, AEStronglyMeasurable (fun ω => ε ω s) μ := fun s =>
    (hmeas s).aestronglyMeasurable
  have am2 : ∀ s r, AEStronglyMeasurable (fun ω => ε ω s * ε ω r) μ := fun s r =>
    ((hmeas s).mul (hmeas r)).aestronglyMeasurable
  -- `E[(ε_a ε_b) ε_c] = 0` when `c ∉ {a, b}`
  have left : ∀ a b c, a ≠ c → b ≠ c → ∫ ω, ε ω a * ε ω b * ε ω c ∂μ = 0 := by
    intro a b c hac hbc
    have hi := hind.indepFun_mul_left hmeas a b c hac hbc
    have := hi.integral_fun_mul_eq_mul_integral (am2 a b) (am c)
    simp only [Pi.mul_apply] at this
    rw [this, hmean c, mul_zero]
  -- `E[ε_a (ε_b ε_c)] = 0` when `a ∉ {b, c}`
  have right : ∀ a b c, a ≠ b → a ≠ c → ∫ ω, ε ω a * ε ω b * ε ω c ∂μ = 0 := by
    intro a b c hab hac
    have hi := hind.indepFun_mul_right hmeas a b c hab hac
    have := hi.integral_fun_mul_eq_mul_integral (am a) (am2 b c)
    simp only [Pi.mul_apply] at this
    simp only [mul_assoc]
    rw [this, hmean a, zero_mul]
  by_cases hsl : s = l
  · subst hsl
    by_cases hsr : s = r
    · subst hsr
      have := canon_third_moment_symm (hmeas s) (hsym s)
      simpa [pow_three, mul_assoc] using this
    · have e : ∀ ω, ε ω s * ε ω r * ε ω s = ε ω s * ε ω s * ε ω r := fun ω => by ring
      simp only [e]
      exact left s s r hsr hsr
  · by_cases hrl : r = l
    · subst hrl
      by_cases hsr : s = r
      · exact absurd hsr hsl
      · exact right s r r hsr hsr
    · exact left s r l hsl hrl

/-- **HM, p. 95: "independence implies `σ_{srl} = E(εₛ)E(εᵣ)E(εₗ)`" is false for coinciding
indices**: the shock `ε = 2` with probability `1/5`, `ε = −1/2` with probability `4/5` has
`E ε = 0`, `E ε² = 1` (as in (2.21d)) but `E ε³ = 3/2 ≠ 0 = (E ε)³`. -/
theorem eq_2_22_product_false :
    let p : Fin 2 → ℝ := ![1 / 5, 4 / 5]
    let e : Fin 2 → ℝ := ![2, -1 / 2]
    ∑ k, p k * e k = 0 ∧ ∑ k, p k * e k ^ 2 = 1 ∧ ∑ k, p k * e k ^ 3 = 3 / 2 ∧
      ∑ k, p k * e k ^ 3 ≠ (∑ k, p k * e k) ^ 3 := by
  intro p e
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [p, e, Fin.sum_univ_two]

/-! ### The exogenous VAR -/

/-- HM, p. 95: the solution of `z_{t+1} = Rz_t` is `z_t = Rᵗz₀`. -/
theorem canon_var_orbit {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℝ)
    {z : ℕ → n → ℝ} (hz : ∀ t, z (t + 1) = R *ᵥ z t) (t : ℕ) : z t = (R ^ t) *ᵥ z 0 := by
  induction t with
  | zero => simp
  | succ t ih => rw [hz, ih, mulVec_mulVec, pow_succ']

/-- HM, p. 95 and footnote 12: `z_{t+1} = Rz_t` approaches the zero vector from every start iff
all eigenvalues of `R` lie inside the unit circle (Miao's `isStableMatrix_iff_tendsto`). -/
theorem canon_var_stable_iff {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℝ) :
    Miao.RationalExpectations.IsStableMatrix (R.map Complex.ofRealHom) ↔
      ∀ z : ℕ → n → ℝ, (∀ t, z (t + 1) = R *ᵥ z t) → Tendsto z atTop (𝓝 0) := by
  rw [Miao.RationalExpectations.isStableMatrix_iff_tendsto]
  constructor
  · intro h z hz
    exact (h (z 0)).congr fun t => (canon_var_orbit R hz t).symm
  · intro h v
    exact h (fun t => (R ^ t) *ᵥ v) fun t => by rw [pow_succ', ← mulVec_mulVec]

/-- HM, p. 95 (covariance stationarity of (2.21b), Lütkepohl): for `R` with all eigenvalues
inside the unit circle, the second-moment equation `C = RCRᵀ + σ²ΩΩᵀ` has exactly one
solution, `∑ⱼ Rʲσ²ΩΩᵀRᵀʲ` (Miao's `lyap_fixed`, `lyap_unique`). -/
theorem canon_var_lyapunov {n : Type*} [Fintype n] [DecidableEq n] (R Om : Matrix n n ℝ)
    (σ : ℝ) (hR : Miao.RationalExpectations.IsStableMatrix (R.map Complex.ofRealHom)) :
    ∃ C : Matrix n n ℝ, C = R * C * Rᵀ + σ ^ 2 • (Om * Omᵀ) ∧
      ∀ C' : Matrix n n ℝ, C' = R * C' * Rᵀ + σ ^ 2 • (Om * Omᵀ) → C' = C := by
  refine ⟨Miao.RationalExpectations.var_lyapSol R (σ ^ 2 • (Om * Omᵀ)),
    (Miao.RationalExpectations.lyap_fixed R hR _).symm, fun C' hC' => ?_⟩
  exact Miao.RationalExpectations.lyap_unique R hR _ C' hC'.symm

end HM.PerturbationTools

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Derivatives of composite functions: tensor notation and matrix chain rules

HM, §2.6.2–§2.6.3, pp. 98–106. For `f : ℝ^{n(w)} → ℝ^{n(f)}` and `g : ℝ^{n(f)} → ℝ^{n(g)}`, the
composite `p = g ∘ f` of (2.26). Variables are indexed by arbitrary finite types (`ι` for `w`,
`κ` for `s`, `ν` for the equations), so the blocks `(x, z, σ)` of Chapter 3 can be index types
`Fin n(x) ⊕ Fin n(z) ⊕ Unit`. `crPd j F w = ∂F/∂w_j(w)` (`crPd`); second and third partials are
iterated: `∂²F/∂w_j∂w_k = crPd k (crPd j F)`, `∂³F/∂w_j∂w_k∂w_l = crPd l (crPd k (crPd j F))`.
All functions are `Cⁿ` on the whole space.

**Tensor chain rules.**
* (2.27) `pⁱ_j = ∑ᵣ gⁱ_{s_r} f^r_{w_j}` (`eq_2_27`);
* (2.28) `pⁱ_{jk} = ∑ᵣ gⁱ_r f^r_{jk} + ∑ᵣ₁ᵣ₂ gⁱ_{r₁r₂} f^{r₂}_k f^{r₁}_j` (`eq_2_28`);
* (2.29a) the third-order rule with its five terms (`eq_2_29a`);
* Young's theorem (p. 100): `p_{jk} = p_{kj}`, `p_{jkl} = p_{jlk} = p_{lkj}` (`young_two`,
  `young_three`).

**Matrix layouts (2.33), (2.36), (2.37)** (`crJac`, `crHess`, `crThird`, `crHessTilde`,
`crJacTilde`), with rows and columns indexed by pairs in the book's lexicographic order (Mathlib's
Kronecker product `⊗ₖ` uses the same order; `eq_2_36`).

**Matrix chain rules.**
* (2.34), Magnus–Neudecker: `p_ww = (I ⊗ f_wᵀ)g_ss f_w + (g_s ⊗ I)f_ww` (`eq_2_34`);
* (2.35), Binning's Theorem 1: the five-term third-order rule (`eq_2_35`), with the
  re-association of index pairs made explicit by `Matrix.submatrix (Equiv.prodAssoc …)`;
* (2.38): `p_σσw` with `w = (w', σ)` (`eq_2_38`), from its entrywise form (`eq_2_38_entry`).

**Correction.** Footnote 17 (p. 105) says the third and fourth sums of (2.29a) coincide for
`w_j = w_k = σ` "since we can always interchange the order of summation". Interchanging the
summation turns `g_{r₁r₂}` into `g_{r₂r₁}`; the equality also needs the symmetry of `g_ss`
(Young's theorem for `g`). The same symmetry is used for the fourth term of (2.35) and for (2.38)
(`eq_2_35`, `eq_2_38` assume `g` is `C³`, as the text does).
-/

namespace HM.PerturbationTools

open Matrix

open scoped Kronecker

variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- HM, p. 98: the partial derivative `∂F/∂w_j` at `w`. -/
noncomputable def crPd (j : ι) (F : (ι → ℝ) → ℝ) (w : ι → ℝ) : ℝ :=
  fderiv ℝ F w (Pi.single j 1)

omit [DecidableEq ι] in
/-- A linear map on `ℝ^ι` is determined by its values on the unit vectors. -/
theorem cr_clm_apply (L : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) [DecidableEq ι] :
    L v = ∑ j, v j * L (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show Pi.single j (v j) = v j • (Pi.single j 1 : ι → ℝ) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The component `r` of the derivative of `f : ℝ^ι → ℝ^κ` is the derivative of `fʳ`. -/
theorem cr_fderiv_component [Finite ι] {f : (ι → ℝ) → κ → ℝ} {w : ι → ℝ}
    (hf : DifferentiableAt ℝ f w)
    (v : ι → ℝ) (r : κ) : fderiv ℝ f w v r = fderiv ℝ (fun w => f w r) w v := by
  have := Fintype.ofFinite ι
  have h := (hasFDerivAt_pi'.1 hf.hasFDerivAt) r
  rw [h.fderiv]
  rfl

omit [Fintype ι] in
/-- **HM, (2.27)**, p. 98: the first-order chain rule `pⁱ_{w_j} = ∑ᵣ gⁱ_{s_r} f^r_{w_j}` for
`p = g ∘ f` (here for one component `G = gⁱ`). -/
theorem eq_2_27 [Finite ι] {G : (κ → ℝ) → ℝ} {f : (ι → ℝ) → κ → ℝ} {w : ι → ℝ}
    (hG : DifferentiableAt ℝ G (f w)) (hf : DifferentiableAt ℝ f w) (j : ι) :
    crPd j (fun w => G (f w)) w = ∑ r, crPd r G (f w) * crPd j (fun w => f w r) w := by
  have := Fintype.ofFinite ι
  have hc : fderiv ℝ (fun w => G (f w)) w = (fderiv ℝ G (f w)).comp (fderiv ℝ f w) :=
    fderiv_comp w hG hf
  rw [crPd, hc, ContinuousLinearMap.comp_apply, cr_clm_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [cr_fderiv_component hf, mul_comm]
  rfl

/-- Smoothness of partial derivatives: if `F` is `C^{n+1}` then `∂F/∂w_j` is `Cⁿ`. -/
theorem cr_contDiff_pd {n : ℕ} {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ (n + 1) F) (j : ι) :
    ContDiff ℝ n (crPd j F) :=
  (hF.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

omit [Fintype ι] in
/-- The product rule for a finite sum of products. -/
theorem cr_pd_sum_mul [Finite ι] {σ : Type*} [Fintype σ] {A B : σ → (ι → ℝ) → ℝ} {w : ι → ℝ}
    (hA : ∀ r, DifferentiableAt ℝ (A r) w) (hB : ∀ r, DifferentiableAt ℝ (B r) w) (k : ι) :
    crPd k (fun w => ∑ r, A r w * B r w) w =
      ∑ r, (crPd k (A r) w * B r w + A r w * crPd k (B r) w) := by
  have := Fintype.ofFinite ι
  have h : HasFDerivAt (fun w => ∑ r, A r w * B r w)
      (∑ r, (A r w • fderiv ℝ (B r) w + B r w • fderiv ℝ (A r) w)) w :=
    HasFDerivAt.fun_sum fun r _ => (hA r).hasFDerivAt.fun_mul (hB r).hasFDerivAt
  rw [crPd, h.fderiv, _root_.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, crPd]
  ring

omit [Fintype ι] in
/-- The product rule for a finite double sum of triple products. -/
theorem cr_pd_sum2_mul3 [Finite ι] {σ τ : Type*} [Fintype σ] [Fintype τ] {A : σ → τ → (ι → ℝ) → ℝ}
    {B : τ → (ι → ℝ) → ℝ} {C : σ → (ι → ℝ) → ℝ} {w : ι → ℝ}
    (hA : ∀ r s, DifferentiableAt ℝ (A r s) w) (hB : ∀ s, DifferentiableAt ℝ (B s) w)
    (hC : ∀ r, DifferentiableAt ℝ (C r) w) (k : ι) :
    crPd k (fun w => ∑ r, ∑ s, A r s w * B s w * C r w) w =
      ∑ r, ∑ s, (crPd k (A r s) w * B s w * C r w + A r s w * crPd k (B s) w * C r w +
        A r s w * B s w * crPd k (C r) w) := by
  have := Fintype.ofFinite ι
  have h : HasFDerivAt (fun w => ∑ r, ∑ s, A r s w * B s w * C r w)
      (∑ r, ∑ s, ((A r s w * B s w) • fderiv ℝ (C r) w + C r w • (A r s w • fderiv ℝ (B s) w +
        B s w • fderiv ℝ (A r s) w))) w :=
    HasFDerivAt.fun_sum fun r _ => HasFDerivAt.fun_sum fun s _ =>
      ((hA r s).hasFDerivAt.fun_mul (hB s).hasFDerivAt).fun_mul (hC r).hasFDerivAt
  rw [crPd, h.fderiv, _root_.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, crPd]
  ring

omit [Fintype ι] in
/-- (2.27) as an identity of functions (for everywhere differentiable `g`, `f`). -/
theorem eq_2_27_fun [Finite ι] {G : (κ → ℝ) → ℝ} {f : (ι → ℝ) → κ → ℝ} (hG : Differentiable ℝ G)
    (hf : Differentiable ℝ f) (j : ι) :
    crPd j (fun w => G (f w)) = fun w => ∑ r, crPd r G (f w) * crPd j (fun w => f w r) w := by
  have := Fintype.ofFinite ι
  exact funext fun w => eq_2_27 (hG (f w)) (hf w) j

/-- **HM, (2.28)**, p. 99: the second-order chain rule
`pⁱ_{jk} = ∑ᵣ gⁱ_{s_r} f^r_{w_jw_k} + ∑ᵣ₁∑ᵣ₂ gⁱ_{s_{r₁}s_{r₂}} f^{r₂}_{w_k} f^{r₁}_{w_j}`
(for `C²` maps `g`, `f`; `gⁱ_{s_{r₁}s_{r₂}} = crPd r₂ (crPd r₁ G)`). -/
theorem eq_2_28 {G : (κ → ℝ) → ℝ} {f : (ι → ℝ) → κ → ℝ} (hG : ContDiff ℝ 2 G)
    (hf : ContDiff ℝ 2 f) (j k : ι) (w : ι → ℝ) :
    crPd k (crPd j (fun w => G (f w))) w =
      ∑ r, crPd r G (f w) * crPd k (crPd j (fun w => f w r)) w +
        ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd k (fun w => f w r2) w *
          crPd j (fun w => f w r1) w := by
  have hG1 : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfr : ∀ r, ContDiff ℝ 2 fun w => f w r := fun r => contDiff_pi.1 hf r
  have hGr : ∀ r, ContDiff ℝ 1 (crPd r G) := fun r => cr_contDiff_pd (n := 1) hG r
  have hfrj : ∀ r, ContDiff ℝ 1 (crPd j fun w => f w r) := fun r =>
    cr_contDiff_pd (n := 1) (hfr r) j
  rw [eq_2_27_fun hG1 hf1 j]
  rw [cr_pd_sum_mul (A := fun r w => crPd r G (f w)) (B := fun r => crPd j fun w => f w r)
    (fun r => ((hGr r).differentiable one_ne_zero (f w)).comp w (hf1 w))
    (fun r => (hfrj r).differentiable one_ne_zero w)]
  rw [Finset.sum_add_distrib, add_comm]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [eq_2_27 (((hGr r).differentiable one_ne_zero) (f w)) (hf1 w), Finset.sum_mul]

omit [Fintype ι] in
/-- The partial derivative of a sum. -/
theorem cr_pd_add [Finite ι] {A B : (ι → ℝ) → ℝ} {w : ι → ℝ} (hA : DifferentiableAt ℝ A w)
    (hB : DifferentiableAt ℝ B w) (k : ι) :
    crPd k (fun w => A w + B w) w = crPd k A w + crPd k B w := by
  have := Fintype.ofFinite ι
  rw [crPd, (hA.hasFDerivAt.fun_add hB.hasFDerivAt).fderiv]
  rfl

/-- **HM, (2.29a)**, p. 99: the third-order chain rule (for `C³` maps `g`, `f`):
`pⁱ_{jkl} = ∑ᵣ gⁱ_r f^r_{jkl} + ∑ᵣ₁ᵣ₂ gⁱ_{r₁r₂} f^{r₁}_{jk} f^{r₂}_l
+ ∑ᵣ₁ᵣ₂ gⁱ_{r₁r₂} f^{r₂}_k f^{r₁}_{jl} + ∑ᵣ₁ᵣ₂ gⁱ_{r₁r₂} f^{r₂}_{kl} f^{r₁}_j
+ ∑ᵣ₁ᵣ₂ᵣ₃ gⁱ_{r₁r₂r₃} f^{r₃}_l f^{r₂}_k f^{r₁}_j`. -/
theorem eq_2_29a {G : (κ → ℝ) → ℝ} {f : (ι → ℝ) → κ → ℝ} (hG : ContDiff ℝ 3 G)
    (hf : ContDiff ℝ 3 f) (j k l : ι) (w : ι → ℝ) :
    crPd l (crPd k (crPd j (fun w => G (f w)))) w =
      ∑ r, crPd r G (f w) * crPd l (crPd k (crPd j (fun w => f w r))) w +
      ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd k (crPd j (fun w => f w r1)) w *
        crPd l (fun w => f w r2) w +
      ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd k (fun w => f w r2) w *
        crPd l (crPd j (fun w => f w r1)) w +
      ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd l (crPd k (fun w => f w r2)) w *
        crPd j (fun w => f w r1) w +
      ∑ r1, ∑ r2, ∑ r3, crPd r3 (crPd r2 (crPd r1 G)) (f w) * crPd l (fun w => f w r3) w *
        crPd k (fun w => f w r2) w * crPd j (fun w => f w r1) w := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfr : ∀ r, ContDiff ℝ 3 fun w => f w r := fun r => contDiff_pi.1 hf r
  have hGr : ∀ r, ContDiff ℝ 2 (crPd r G) := fun r => cr_contDiff_pd (n := 2) hG r
  have hGrr : ∀ r1 r2, ContDiff ℝ 1 (crPd r2 (crPd r1 G)) := fun r1 r2 =>
    cr_contDiff_pd (n := 1) (hGr r1) r2
  have hfj : ∀ (i : ι) r, ContDiff ℝ 2 (crPd i fun w => f w r) := fun i r =>
    cr_contDiff_pd (n := 2) (hfr r) i
  have hfjk : ∀ r, ContDiff ℝ 1 (crPd k (crPd j fun w => f w r)) := fun r =>
    cr_contDiff_pd (n := 1) (hfj j r) k
  have dA : ∀ r, Differentiable ℝ fun w => crPd r G (f w) := fun r =>
    ((hGr r).differentiable (by norm_num)).comp hf1
  have dAA : ∀ r1 r2, Differentiable ℝ fun w => crPd r2 (crPd r1 G) (f w) := fun r1 r2 =>
    ((hGrr r1 r2).differentiable one_ne_zero).comp hf1
  have dB : ∀ r, Differentiable ℝ (crPd k (crPd j fun w => f w r)) := fun r =>
    (hfjk r).differentiable one_ne_zero
  have dk : ∀ (i : ι) r, Differentiable ℝ (crPd i fun w => f w r) := fun i r =>
    (hfj i r).differentiable (by norm_num)
  have h28 : crPd k (crPd j (fun w => G (f w))) = fun w =>
      (∑ r, crPd r G (f w) * crPd k (crPd j (fun w => f w r)) w) +
        ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd k (fun w => f w r2) w *
          crPd j (fun w => f w r1) w :=
    funext fun w => eq_2_28 (hG.of_le (by norm_num)) (hf.of_le (by norm_num)) j k w
  rw [h28, cr_pd_add (DifferentiableAt.fun_sum fun r _ => (dA r w).fun_mul (dB r w))
    (DifferentiableAt.fun_sum fun r1 _ => DifferentiableAt.fun_sum fun r2 _ =>
      ((dAA r1 r2 w).fun_mul (dk k r2 w)).fun_mul (dk j r1 w)),
    cr_pd_sum_mul (A := fun r w => crPd r G (f w))
      (B := fun r => crPd k (crPd j fun w => f w r)) (fun r => dA r w) (fun r => dB r w),
    cr_pd_sum2_mul3 (A := fun r1 r2 w => crPd r2 (crPd r1 G) (f w))
      (B := fun r2 => crPd k fun w => f w r2) (C := fun r1 => crPd j fun w => f w r1)
      (fun r1 r2 => dAA r1 r2 w) (fun r2 => dk k r2 w) (fun r1 => dk j r1 w)]
  simp only [Finset.sum_add_distrib]
  have eX : ∑ r, crPd l (fun w => crPd r G (f w)) w * crPd k (crPd j (fun w => f w r)) w =
      ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd k (crPd j (fun w => f w r1)) w *
        crPd l (fun w => f w r2) w := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [eq_2_27 ((hGr r).differentiable (by norm_num) (f w)) (hf1 w), Finset.sum_mul]
    refine Finset.sum_congr rfl fun r2 _ => ?_
    ring
  have eP : ∑ r1, ∑ r2, crPd l (fun w => crPd r2 (crPd r1 G) (f w)) w *
      crPd k (fun w => f w r2) w * crPd j (fun w => f w r1) w =
      ∑ r1, ∑ r2, ∑ r3, crPd r3 (crPd r2 (crPd r1 G)) (f w) * crPd l (fun w => f w r3) w *
        crPd k (fun w => f w r2) w * crPd j (fun w => f w r1) w := by
    refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
    rw [eq_2_27 ((hGrr r1 r2).differentiable one_ne_zero (f w)) (hf1 w), Finset.sum_mul,
      Finset.sum_mul]
  rw [eX, eP]
  ring

/-- The second partial `∂²F/∂w_j∂w_k` is the second Fréchet derivative applied to `(e_k, e_j)`. -/
theorem cr_pd2_eq {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (j k : ι) (w : ι → ℝ) :
    crPd k (crPd j F) w = fderiv ℝ (fderiv ℝ F) w (Pi.single k 1) (Pi.single j 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) w :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero w
  have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ)) w)
  rw [crPd]
  change fderiv ℝ (fun y => fderiv ℝ F y (Pi.single j 1)) w (Pi.single k 1) = _
  rw [h.fderiv]
  simp

/-- **Young's theorem** (HM, p. 100) for `C²` functions: `∂²F/∂w_j∂w_k = ∂²F/∂w_k∂w_j`. -/
theorem young_two {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (j k : ι) (w : ι → ℝ) :
    crPd k (crPd j F) w = crPd j (crPd k F) w := by
  rw [cr_pd2_eq hF, cr_pd2_eq hF]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- **Young's theorem** (HM, p. 100) for `C³` functions: the third partials are symmetric,
`p_{jkl} = p_{jlk} = p_{lkj}` (and hence invariant under all six permutations of `j, k, l`). -/
theorem young_three {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (j k l : ι) (w : ι → ℝ) :
    crPd l (crPd k (crPd j F)) w = crPd k (crPd l (crPd j F)) w ∧
      crPd l (crPd k (crPd j F)) w = crPd j (crPd k (crPd l F)) w := by
  have h2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hswap : ∀ a b : ι, crPd b (crPd a F) = crPd a (crPd b F) := fun a b =>
    funext fun w => young_two h2 a b w
  have hj : ContDiff ℝ 2 (crPd j F) := cr_contDiff_pd (n := 2) hF j
  have hl : ContDiff ℝ 2 (crPd l F) := cr_contDiff_pd (n := 2) hF l
  have hk : ContDiff ℝ 2 (crPd k F) := cr_contDiff_pd (n := 2) hF k
  have e1 : crPd l (crPd k (crPd j F)) w = crPd k (crPd l (crPd j F)) w := young_two hj k l w
  refine ⟨e1, ?_⟩
  -- jkl → kjl → klj → lkj
  calc crPd l (crPd k (crPd j F)) w = crPd l (crPd j (crPd k F)) w := by rw [hswap j k]
    _ = crPd j (crPd l (crPd k F)) w := young_two hk j l w
    _ = crPd j (crPd k (crPd l F)) w := by rw [hswap k l]

/-! ### Matrix layouts (2.33), (2.36), (2.37) -/

/-- **HM, (2.33a)**, p. 104: the Jacobian `f_w`, `n(f) × n(w)`, entry `(r, j)` = `∂fʳ/∂w_j`. -/
noncomputable def crJac (F : (ι → ℝ) → κ → ℝ) (w : ι → ℝ) : Matrix κ ι ℝ :=
  fun r j => crPd j (fun w => F w r) w

/-- **HM, (2.33b)**, p. 104: the Hessian matrix `f_ww`, the Hessians `fʳ_ww` stacked
vertically: row `(r, j)`, column `k` holds `∂²fʳ/∂w_j∂w_k`. -/
noncomputable def crHess (F : (ι → ℝ) → κ → ℝ) (w : ι → ℝ) : Matrix (κ × ι) ι ℝ :=
  fun p k => crPd k (crPd p.2 (fun w => F w p.1)) w

/-- **HM, (2.33c)**, p. 104: the third-order matrix `f_www`: row `((r, j), k)`, column `l` holds
`∂³fʳ/∂w_j∂w_k∂w_l`. -/
noncomputable def crThird (F : (ι → ℝ) → κ → ℝ) (w : ι → ℝ) : Matrix ((κ × ι) × ι) ι ℝ :=
  fun p l => crPd l (crPd p.2 (crPd p.1.2 (fun w => F w p.1.1))) w

/-- **HM, (2.37)**, p. 105: `f̃_ww`, each Hessian `fʳ_ww` arranged in one row (column `(j, k)`). -/
noncomputable def crHessTilde (F : (ι → ℝ) → κ → ℝ) (w : ι → ℝ) : Matrix κ (ι × ι) ℝ :=
  fun r q => crPd q.2 (crPd q.1 (fun w => F w r)) w

/-- The block pattern of (2.36): row `(r, k')`, column `(j, k'')` holds `δ_{k'j} A_{rk''}`. -/
def crTildeOf {α : Type*} [DecidableEq α] (A : Matrix κ α ℝ) : Matrix (κ × α) (α × α) ℝ :=
  fun p q => if p.2 = q.1 then A p.1 q.2 else 0

/-- **HM, (2.36)**, p. 105: `f̃_w`, the blocks `I_{n(w)} ⊗ [fʳ_{w_1} … fʳ_{w_{n(w)}}]` stacked. -/
noncomputable def crJacTilde (F : (ι → ℝ) → κ → ℝ) (w : ι → ℝ) : Matrix (κ × ι) (ι × ι) ℝ :=
  crTildeOf (crJac F w)

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- **HM, (2.36)**, p. 105: block `r` of `f̃_w` is the Kronecker product
`I_{n(w)} ⊗ [fʳ_{w_1} … fʳ_{w_{n(w)}}]`. -/
theorem eq_2_36 (F : (ι → ℝ) → κ → ℝ) (w : ι → ℝ) (r : κ) :
    (crJacTilde F w).submatrix (fun k => (r, k)) id =
      ((1 : Matrix ι ι ℝ) ⊗ₖ replicateRow Unit (crJac F w r)).submatrix (fun k => (k, ())) id := by
  ext k q
  simp [crJacTilde, crTildeOf, one_apply]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- HM, (2.37), p. 105: row `r` of `f̃_ww` lists block `r` of `f_ww` row by row. -/
theorem eq_2_37 (F : (ι → ℝ) → κ → ℝ) (w : ι → ℝ) (r : κ) (j k : ι) :
    crHessTilde F w r (j, k) = crHess F w (r, j) k := rfl

/-! ### Entries of the Kronecker terms -/

variable [Fintype ν] [DecidableEq ν]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- `((I ⊗ Aᵀ)HC)_{(i,j),k} = ∑ᵣ₁ᵣ₂ H_{(i,r₁),r₂} C_{r₂k} A_{r₁j}`. -/
theorem cr_entry_IAH {α γ : Type*} (A : Matrix κ α ℝ) (H : Matrix (ν × κ) κ ℝ)
    (C : Matrix κ γ ℝ) (i : ν) (j : α) (k : γ) :
    (((1 : Matrix ν ν ℝ) ⊗ₖ Aᵀ) * H * C) (i, j) k =
      ∑ r1, ∑ r2, H (i, r1) r2 * C r2 k * A r1 j := by
  simp only [mul_apply, kroneckerMap_apply, one_apply, transpose_apply, ite_mul, one_mul, zero_mul,
    Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
  ring

omit [DecidableEq κ] [Fintype ν] [DecidableEq ν] in
/-- `((B ⊗ I)H)_{(i,j),k} = ∑ᵣ B_{ir} H_{(r,j),k}`. -/
theorem cr_entry_BI {γ : Type*} (B : Matrix ν κ ℝ) (H : Matrix (κ × ι) γ ℝ) (i : ν) (j : ι)
    (k : γ) : ((B ⊗ₖ (1 : Matrix ι ι ℝ)) * H) (i, j) k = ∑ r, B i r * H (r, j) k := by
  simp [mul_apply, one_apply, Fintype.sum_prod_type]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- `((I ⊗ Aᵀ ⊗ Bᵀ)H₃C)_{((i,j),k),l} = ∑ᵣ₁ᵣ₂ᵣ₃ H₃_{((i,r₁),r₂),r₃} C_{r₃l} B_{r₂k} A_{r₁j}`. -/
theorem cr_entry_IAB {α β γ : Type*} (A : Matrix κ α ℝ) (B : Matrix κ β ℝ)
    (H : Matrix ((ν × κ) × κ) κ ℝ) (C : Matrix κ γ ℝ) (i : ν) (j : α) (k : β) (l : γ) :
    (((1 : Matrix ν ν ℝ) ⊗ₖ Aᵀ ⊗ₖ Bᵀ) * H * C) ((i, j), k) l =
      ∑ r1, ∑ r2, ∑ r3, H ((i, r1), r2) r3 * C r3 l * B r2 k * A r1 j := by
  simp only [mul_apply, kroneckerMap_apply, one_apply, transpose_apply, ite_mul, one_mul, zero_mul,
    Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r3 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r1 _ => ?_
  refine Finset.sum_congr rfl fun r2 _ => ?_
  ring

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- The second term of (2.35): `((I ⊗ Tᵀ)HC)` with rows re-associated,
`= ∑ᵣ₁ᵣ₂ H_{(i,r₁),r₂} T_{r₁,(j,k)} C_{r₂l}`. -/
theorem cr_entry_ITH {γ : Type*} (T : Matrix κ (ι × ι) ℝ) (H : Matrix (ν × κ) κ ℝ)
    (C : Matrix κ γ ℝ) (i : ν) (j k : ι) (l : γ) :
    (((1 : Matrix ν ν ℝ) ⊗ₖ Tᵀ).submatrix (Equiv.prodAssoc ν ι ι) id * H * C) ((i, j), k) l =
      ∑ r1, ∑ r2, H (i, r1) r2 * T r1 (j, k) * C r2 l := by
  simp only [mul_apply, submatrix_apply, Equiv.prodAssoc_apply, id_eq, kroneckerMap_apply,
    one_apply, transpose_apply, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
  ring

omit [DecidableEq κ] in
/-- The third term of (2.35): `((I ⊗ Aᵀ) ⊗ I)(H ⊗ I)H₂`, entry
`∑ᵣ₁ᵣ₂ H_{(i,r₁),r₂} (H₂)_{(r₂,k),l} A_{r₁j}`. -/
theorem cr_entry_IAI {α γ : Type*} (A : Matrix κ α ℝ) (H : Matrix (ν × κ) κ ℝ)
    (H2 : Matrix (κ × ι) γ ℝ) (i : ν) (j : α) (k : ι) (l : γ) :
    ((((1 : Matrix ν ν ℝ) ⊗ₖ Aᵀ) ⊗ₖ (1 : Matrix ι ι ℝ)) * (H ⊗ₖ (1 : Matrix ι ι ℝ)) * H2)
        ((i, j), k) l = ∑ r1, ∑ r2, H (i, r1) r2 * H2 (r2, k) l * A r1 j := by
  simp only [mul_apply, kroneckerMap_apply, one_apply, transpose_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
  ring

omit [DecidableEq κ] in
/-- The fourth term of (2.35): `(I ⊗ f̃_wᵀ)(H ⊗ I)H₂` with re-associated indices, entry
`∑ᵣ₁ᵣ₂ H_{(i,r₁),r₂} A_{r₁k} (H₂)_{(r₂,j),l}`. -/
theorem cr_entry_ITI {γ : Type*} (A : Matrix κ ι ℝ) (H : Matrix (ν × κ) κ ℝ)
    (H2 : Matrix (κ × ι) γ ℝ) (i : ν) (j k : ι) (l : γ) :
    (((1 : Matrix ν ν ℝ) ⊗ₖ (crTildeOf A)ᵀ).submatrix (Equiv.prodAssoc ν ι ι)
        (Equiv.prodAssoc ν κ ι) * (H ⊗ₖ (1 : Matrix ι ι ℝ)) * H2) ((i, j), k) l =
      ∑ r1, ∑ r2, H (i, r1) r2 * A r1 k * H2 (r2, j) l := by
  simp only [mul_apply, submatrix_apply, Equiv.prodAssoc_apply, kroneckerMap_apply, one_apply,
    transpose_apply, crTildeOf, mul_ite, ite_mul, one_mul, zero_mul, mul_zero, mul_one,
    Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
  ring

omit [DecidableEq κ] [Fintype ν] [DecidableEq ν] in
/-- The fifth term of (2.35): `(g_s ⊗ I_{n(w)²})f_www` with re-associated indices, entry
`∑ᵣ B_{ir} (H₃)_{((r,j),k),l}`. -/
theorem cr_entry_BII {γ : Type*} (B : Matrix ν κ ℝ) (H : Matrix ((κ × ι) × ι) γ ℝ) (i : ν)
    (j k : ι) (l : γ) :
    ((B ⊗ₖ (1 : Matrix (ι × ι) (ι × ι) ℝ)).submatrix (Equiv.prodAssoc ν ι ι)
        (Equiv.prodAssoc κ ι ι) * H) ((i, j), k) l = ∑ r, B i r * H ((r, j), k) l := by
  simp [mul_apply, one_apply, Fintype.sum_prod_type, ite_and]

/-! ### Matrix chain rules (2.34), (2.35), (2.38) -/

/-- **HM, (2.34)**, p. 104 (Magnus and Neudecker, Theorem 9): the Hessian of `p = g ∘ f`,
`p_ww = (I_{n(g)} ⊗ f_wᵀ) g_ss f_w + (g_s ⊗ I_{n(w)}) f_ww` (for `C²` maps). -/
theorem eq_2_34 {G : (κ → ℝ) → ν → ℝ} {f : (ι → ℝ) → κ → ℝ} (hG : ContDiff ℝ 2 G)
    (hf : ContDiff ℝ 2 f) (w : ι → ℝ) :
    crHess (fun w => G (f w)) w =
      ((1 : Matrix ν ν ℝ) ⊗ₖ (crJac f w)ᵀ) * crHess G (f w) * crJac f w +
        (crJac G (f w) ⊗ₖ (1 : Matrix ι ι ℝ)) * crHess f w := by
  ext ⟨i, j⟩ k
  rw [Matrix.add_apply, cr_entry_IAH, cr_entry_BI]
  have h := eq_2_28 (G := fun s => G s i) (contDiff_pi.1 hG i) hf j k w
  simp only [crHess, crJac]
  rw [h, add_comm]

/-- **HM, (2.35)**, p. 104 (Binning 2013, Theorem 1): the third-order matrix of `p = g ∘ f`,
`p_www = (I ⊗ f_wᵀ ⊗ f_wᵀ) g_sss f_w + (I ⊗ f̃_wwᵀ) g_ss f_w + ((I ⊗ f_wᵀ) ⊗ I) (g_ss ⊗ I) f_ww
+ (I ⊗ f̃_wᵀ) (g_ss ⊗ I) f_ww + (g_s ⊗ I_{n(w)²}) f_www` (for `C³` maps), with the
`(i, (j, k))` index pairs of the second, fourth and fifth terms re-associated to `((i, j), k)`. -/
theorem eq_2_35 {G : (κ → ℝ) → ν → ℝ} {f : (ι → ℝ) → κ → ℝ} (hG : ContDiff ℝ 3 G)
    (hf : ContDiff ℝ 3 f) (w : ι → ℝ) :
    crThird (fun w => G (f w)) w =
      ((1 : Matrix ν ν ℝ) ⊗ₖ (crJac f w)ᵀ ⊗ₖ (crJac f w)ᵀ) * crThird G (f w) * crJac f w +
      ((1 : Matrix ν ν ℝ) ⊗ₖ (crHessTilde f w)ᵀ).submatrix (Equiv.prodAssoc ν ι ι) id *
        crHess G (f w) * crJac f w +
      (((1 : Matrix ν ν ℝ) ⊗ₖ (crJac f w)ᵀ) ⊗ₖ (1 : Matrix ι ι ℝ)) *
        (crHess G (f w) ⊗ₖ (1 : Matrix ι ι ℝ)) * crHess f w +
      ((1 : Matrix ν ν ℝ) ⊗ₖ (crJacTilde f w)ᵀ).submatrix (Equiv.prodAssoc ν ι ι)
        (Equiv.prodAssoc ν κ ι) * (crHess G (f w) ⊗ₖ (1 : Matrix ι ι ℝ)) * crHess f w +
      (crJac G (f w) ⊗ₖ (1 : Matrix (ι × ι) (ι × ι) ℝ)).submatrix (Equiv.prodAssoc ν ι ι)
        (Equiv.prodAssoc κ ι ι) * crThird f w := by
  ext ⟨⟨i, j⟩, k⟩ l
  have hGi : ContDiff ℝ 3 (fun s => G s i) := contDiff_pi.1 hG i
  have hsym : ∀ r1 r2, crPd r2 (crPd r1 (fun s => G s i)) (f w) =
      crPd r1 (crPd r2 (fun s => G s i)) (f w) := fun r1 r2 =>
    young_two (hGi.of_le (by norm_num)) r1 r2 (f w)
  simp only [Matrix.add_apply, crJacTilde]
  rw [cr_entry_IAB, cr_entry_ITH, cr_entry_IAI, cr_entry_ITI, cr_entry_BII]
  have h := eq_2_29a hGi hf j k l w
  simp only [crThird, crHess, crJac, crHessTilde]
  rw [h]
  have e3 : ∑ r1, ∑ r2, crPd r2 (crPd r1 (fun s => G s i)) (f w) *
      crPd k (fun w => f w r2) w * crPd l (crPd j fun w => f w r1) w =
      ∑ r1, ∑ r2, crPd r2 (crPd r1 (fun s => G s i)) (f w) * crPd k (fun w => f w r1) w *
        crPd l (crPd j fun w => f w r2) w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
    rw [hsym]
  rw [e3]
  ring

/-! ### The `σσw` rule (2.38) -/

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Fintype ν] [DecidableEq ν] in
/-- Reversing the order of a triple sum. -/
theorem cr_sum3_rev (X : κ → κ → κ → ℝ) :
    ∑ a, ∑ b, ∑ c, X a b c = ∑ c, ∑ b, ∑ a, X a b c := by
  calc ∑ a, ∑ b, ∑ c, X a b c = ∑ a, ∑ c, ∑ b, X a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, X a b c := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, X a b c := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- **HM, p. 105**, (2.38) entrywise: putting `w_j = w_k = σ` (any coordinate `a`) in (2.29a),
`pⁱ_{σσl} = ∑ᵣ gⁱ_r f^r_{σσl} + ∑ᵣ₁ᵣ₂ gⁱ_{r₁r₂} f^{r₂}_{σσ} f^{r₁}_l
+ 2∑ᵣ₁ᵣ₂ gⁱ_{r₁r₂} f^{r₂}_σ f^{r₁}_{σl} + ∑ᵣ₁ᵣ₂ᵣ₃ gⁱ_{r₁r₂r₃} f^{r₃}_σ f^{r₂}_σ f^{r₁}_l`
(the third and fourth sums of (2.29a) coincide by the symmetry of `g_ss`, footnote 17). -/
theorem eq_2_38_entry {G : (κ → ℝ) → ℝ} {f : (ι → ℝ) → κ → ℝ} (hG : ContDiff ℝ 3 G)
    (hf : ContDiff ℝ 3 f) (a l : ι) (w : ι → ℝ) :
    crPd l (crPd a (crPd a (fun w => G (f w)))) w =
      ∑ r, crPd r G (f w) * crPd l (crPd a (crPd a (fun w => f w r))) w +
      ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd a (crPd a (fun w => f w r2)) w *
        crPd l (fun w => f w r1) w +
      2 * ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd a (fun w => f w r2) w *
        crPd l (crPd a (fun w => f w r1)) w +
      ∑ r1, ∑ r2, ∑ r3, crPd r3 (crPd r2 (crPd r1 G)) (f w) * crPd a (fun w => f w r3) w *
        crPd a (fun w => f w r2) w * crPd l (fun w => f w r1) w := by
  have hsym : ∀ r1 r2, crPd r2 (crPd r1 G) (f w) = crPd r1 (crPd r2 G) (f w) := fun r1 r2 =>
    young_two (hG.of_le (by norm_num)) r1 r2 (f w)
  have hsym3 : ∀ r1 r2 r3, crPd r3 (crPd r2 (crPd r1 G)) (f w) =
      crPd r1 (crPd r2 (crPd r3 G)) (f w) := fun r1 r2 r3 => (young_three hG r1 r2 r3 (f w)).2
  rw [eq_2_29a hG hf a a l w]
  have e2 : ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd a (crPd a fun w => f w r1) w *
      crPd l (fun w => f w r2) w = ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) *
        crPd a (crPd a (fun w => f w r2)) w * crPd l (fun w => f w r1) w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
    rw [hsym]
  have e4 : ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd l (crPd a fun w => f w r2) w *
      crPd a (fun w => f w r1) w = ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) *
        crPd a (fun w => f w r2) w * crPd l (crPd a (fun w => f w r1)) w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
    rw [hsym]
    ring
  have e5 : ∑ r1, ∑ r2, ∑ r3, crPd r3 (crPd r2 (crPd r1 G)) (f w) *
      crPd l (fun w => f w r3) w * crPd a (fun w => f w r2) w * crPd a (fun w => f w r1) w =
      ∑ r1, ∑ r2, ∑ r3, crPd r3 (crPd r2 (crPd r1 G)) (f w) * crPd a (fun w => f w r3) w *
        crPd a (fun w => f w r2) w * crPd l (fun w => f w r1) w := by
    rw [cr_sum3_rev]
    refine Finset.sum_congr rfl fun r3 _ => Finset.sum_congr rfl fun r2 _ =>
      Finset.sum_congr rfl fun r1 _ => ?_
    rw [hsym3 r1 r2 r3]
    ring
  rw [e2, e4, e5]
  ring

variable {ι' : Type*} [Fintype ι'] [DecidableEq ι']

/-- HM, p. 106: `f_w` with respect to `w' = (x, z)` only (`w = (w', σ)`, `σ` the last
coordinate). -/
noncomputable def crJacW (F : (ι' ⊕ Unit → ℝ) → κ → ℝ) (w : ι' ⊕ Unit → ℝ) : Matrix κ ι' ℝ :=
  fun r l => crPd (Sum.inl l) (fun w => F w r) w

/-- HM, p. 105: `f_σ`, the column of derivatives with respect to `σ`. -/
noncomputable def crSig (F : (ι' ⊕ Unit → ℝ) → κ → ℝ) (w : ι' ⊕ Unit → ℝ) : Matrix κ Unit ℝ :=
  fun r _ => crPd (Sum.inr ()) (fun w => F w r) w

/-- HM, p. 105: `f_σσ`. -/
noncomputable def crSigSig (F : (ι' ⊕ Unit → ℝ) → κ → ℝ) (w : ι' ⊕ Unit → ℝ) :
    Matrix κ Unit ℝ :=
  fun r _ => crPd (Sum.inr ()) (crPd (Sum.inr ()) (fun w => F w r)) w

/-- HM, p. 106: `f_σw` (`n(f) × (n(w) − 1)`), entry `(r, l)` = `∂²fʳ/∂σ∂w_l`. -/
noncomputable def crSigW (F : (ι' ⊕ Unit → ℝ) → κ → ℝ) (w : ι' ⊕ Unit → ℝ) : Matrix κ ι' ℝ :=
  fun r l => crPd (Sum.inl l) (crPd (Sum.inr ()) (fun w => F w r)) w

/-- HM, p. 106: `f_σσw`, the column with entries `∂³fʳ/∂σ∂σ∂w_l` in the order `(r, l)`. -/
noncomputable def crSigSigW (F : (ι' ⊕ Unit → ℝ) → κ → ℝ) (w : ι' ⊕ Unit → ℝ) :
    Matrix (κ × ι') Unit ℝ :=
  fun p _ => crPd (Sum.inl p.2) (crPd (Sum.inr ()) (crPd (Sum.inr ()) (fun w => F w p.1))) w

omit [Fintype ι] [DecidableEq ι] in
/-- **HM, (2.38)**, p. 105: with `w = (w', σ)`,
`p_σσw = (g_s ⊗ I_{n(w)−1}) f_σσw + (I ⊗ f_wᵀ) g_ss f_σσ + 2(I ⊗ f_σwᵀ) g_ss f_σ
+ (I ⊗ f_wᵀ ⊗ f_σᵀ) g_sss f_σ` (for `C³` maps; the trailing singleton index of the last term
is dropped). -/
theorem eq_2_38 {G : (κ → ℝ) → ν → ℝ} {f : (ι' ⊕ Unit → ℝ) → κ → ℝ} (hG : ContDiff ℝ 3 G)
    (hf : ContDiff ℝ 3 f) (w : ι' ⊕ Unit → ℝ) :
    crSigSigW (fun w => G (f w)) w =
      (crJac G (f w) ⊗ₖ (1 : Matrix ι' ι' ℝ)) * crSigSigW f w +
      ((1 : Matrix ν ν ℝ) ⊗ₖ (crJacW f w)ᵀ) * crHess G (f w) * crSigSig f w +
      (2 : ℝ) • (((1 : Matrix ν ν ℝ) ⊗ₖ (crSigW f w)ᵀ) * crHess G (f w) * crSig f w) +
      (((1 : Matrix ν ν ℝ) ⊗ₖ (crJacW f w)ᵀ ⊗ₖ (crSig f w)ᵀ) * crThird G (f w) *
        crSig f w).submatrix (fun p => (p, ())) id := by
  ext ⟨i, l⟩ u
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, submatrix_apply, id]
  rw [cr_entry_BI, cr_entry_IAH, cr_entry_IAH, cr_entry_IAB]
  have h := eq_2_38_entry (G := fun s => G s i) (contDiff_pi.1 hG i) hf (Sum.inr ())
    (Sum.inl l) w
  simp only [crSigSigW, crHess, crJac, crJacW, crSig, crSigSig, crSigW, crThird]
  rw [h]

end HM.PerturbationTools

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Certainty equivalence of the first-order perturbation solution

HM, §2.6.2, pp. 100–102, footnote 14 and Appendix A.4, pp. 113–114, for the canonical model
(2.21) with the policies (2.23) and the composite system (2.25) (`CanonicalModel`).

* (2.30a)–(2.30b): the linear approximation of the policies at the deterministic steady state
  (`ceLinear`, `ce_linear_at_zero`).
* The `σ`-derivative of (2.25) at the steady state: the printed first line with the shock terms
  `g_{y'}h^y_zΩε` and `g_{z'}Ωε` (`ce_sigma_system_E`), and, since `E ε = 0`, the second line, the
  linear homogeneous system
  `g_{x'}h^x_σ + g_{y'}h^y_xh^x_σ + g_{y'}h^y_σ + g_yh^y_σ = 0` (`ce_sigma_system`).
* **(2.32a)**: if its coefficient matrix `[a | b]` (footnote 14) is nonsingular then
  `h^x_σ = 0` and `h^y_σ = 0` (`eq_2_32a`); `a`, `b` are `g_{x'} + g_{y'}h^y_x` and
  `g_{y'} + g_y` (`ce_footnote14_split`).
* The `σ`-direction averages (`ce_sigma_dir_avg`), the derivative of (2.25) along any line
  (`ceDirDeriv`, `ce_hasDerivAt_line`, `ce_dir_zero`).
* **(2.32b)**: differentiating (2.31a)–(2.31b) with respect to `σ` at the steady state, taking
  expectations and using `h_σ = 0`, gives the linear homogeneous system of p. 102 in
  `(h^x_{wσ}, h^y_{wσ})` (`ce_sigma_w_system`, with the averaging step `ce_avg_second`); given
  that it has only the trivial solution, `h^x_{wσ} = 0` and `h^y_{wσ} = 0` (`eq_2_32b`).
* **(2.32c), Appendix A.4**: the third-order systems printed in the text are linear and
  homogeneous in `h_{wwσ}`; given uniqueness their solution is zero (`eq_2_32c_of_system`).

**Corrections (footnote 14, p. 101).** The text argues that rank deficiency "would, e.g., require
`b_{ik} = 0` for some `k`", so that `y_k` would not occur in (2.21a). Both steps fail:
(i) a singular `[a | b]` need not have a zero column (`ce_footnote14_singular`);
(ii) `b_{·k} = g_{y'_k} + g_{y_k} = 0` does not mean that `y_k` is absent (it occurs at `t` and
`t + 1` with opposite signs); and nonsingularity is not automatic: a model with every variable
present whose solution has `h^x_σ = 1 ≠ 0` (`ce_sigma_not_forced`), so (2.32a) needs its rank
hypothesis.

**Departures.** Expectations are over a finitely supported shock (`IsCanonShock`) so that the
derivative of `E_t g` is the expectation of the derivative; the book does not discuss the
interchange. `h_{wσ}` is the `σ`-derivative of `h_w`, `fderiv (fderiv h) (x̄, 0, 0) (0, 0, 1)`;
`eq_2_32b` also gives the other order by Young's theorem. The derivation of the third-order
systems of (2.32c), A.4 and Problem 2.4 by differentiating (2.25) three times is not formalised;
their linear-algebra conclusion is.
-/

namespace HM.PerturbationTools

open Matrix

namespace CanonicalModel

variable {nx ny nz : ℕ} (M : CanonicalModel nx ny nz)

/-- **HM, (2.30a)–(2.30b)**, p. 100: the linear approximation of a policy `h` at the steady
state `(x̄, 0, 0)`: `h(x̄, 0, 0) + h_x(x − x̄) + h_z z + h_σσ`. -/
noncomputable def ceLinear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : CanonArg nx nz → F) (xb : Fin nx → ℝ) (w : CanonArg nx nz) : F :=
  h (xb, 0, 0) + fderiv ℝ h (xb, 0, 0) (w.1 - xb, w.2.1, w.2.2)

omit M in
/-- HM, (2.30), p. 100: at the steady state the linear approximation reproduces `h(x̄, 0, 0)`,
and it depends on `σ` only through `h_σσ`. -/
theorem ce_linear_at_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : CanonArg nx nz → F) (xb : Fin nx → ℝ) (x : Fin nx → ℝ) (z : Fin nz → ℝ) (σ : ℝ) :
    ceLinear h xb (xb, 0, 0) = h (xb, 0, 0) ∧
      ceLinear h xb (x, z, σ) = ceLinear h xb (x, z, 0) + σ • fderiv ℝ h (xb, 0, 0) (0, 0, 1) := by
  constructor
  · simp only [ceLinear, sub_self]
    rw [show ((0, 0, 0) : CanonArg nx nz) = 0 from rfl, map_zero, add_zero]
  · simp only [ceLinear]
    have e : ((x - xb, z, σ) : CanonArg nx nz) =
        (x - xb, z, 0) + σ • ((0, 0, 1) : CanonArg nx nz) := by
      ext <;> simp
    rw [e, map_add, map_smul, add_assoc]

/-- The derivative in `σ` of `s_t` of (2.25) at the steady state for the shock value `ε = e`:
`(h^x_σ, h^y_xh^x_σ + h^y_zΩe + h^y_σ, Ωe, 0, h^y_σ, 0)`, written with the Fréchet derivatives
`Dhx`, `Dhy` of the policies at `(x̄, 0, 0)`. -/
noncomputable def ceSigmaDir (Dhx : CanonArg nx nz →L[ℝ] Fin nx → ℝ)
    (Dhy : CanonArg nx nz →L[ℝ] Fin ny → ℝ) (e : Fin nz → ℝ) : CanonState nx ny nz :=
  (Dhx (0, 0, 1), Dhy (Dhx (0, 0, 1), M.Om *ᵥ e, 1), M.Om *ᵥ e, 0, Dhy (0, 0, 1), 0)

/-- The curve `σ ↦ s_t(x̄, 0, σ)` of (2.25) has derivative `ceSigmaDir` at `σ = 0`. -/
theorem ce_hasDerivAt_curve {hx : CanonArg nx nz → Fin nx → ℝ}
    {hy : CanonArg nx nz → Fin ny → ℝ} {xb : Fin nx → ℝ} (hxb : hx (xb, 0, 0) = xb)
    {Dhx : CanonArg nx nz →L[ℝ] Fin nx → ℝ} {Dhy : CanonArg nx nz →L[ℝ] Fin ny → ℝ}
    (hhx : HasFDerivAt hx Dhx (xb, 0, 0)) (hhy : HasFDerivAt hy Dhy (xb, 0, 0))
    (e : Fin nz → ℝ) :
    HasDerivAt (fun σ : ℝ => M.canonComposite hx hy (xb, 0, σ) e)
      (M.ceSigmaDir Dhx Dhy e) 0 := by
  have hc : HasDerivAt (fun σ : ℝ => ((xb, 0, σ) : CanonArg nx nz)) (0, 0, 1) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have hX : HasDerivAt (fun σ : ℝ => hx (xb, 0, σ)) (Dhx (0, 0, 1)) 0 :=
    hhx.comp_hasDerivAt (0 : ℝ) hc
  have hN : HasDerivAt (fun σ : ℝ => M.canonNext (xb, 0, σ) e) (M.Om *ᵥ e) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (M.Om *ᵥ e)
    have h2 := HasDerivAt.fun_add (hasDerivAt_const (0 : ℝ) (M.R *ᵥ (0 : Fin nz → ℝ))) h1
    exact HasDerivAt.congr_deriv h2 (by simp)
  have hq : HasDerivAt (fun σ : ℝ => ((hx (xb, 0, σ), M.canonNext (xb, 0, σ) e, σ) :
      CanonArg nx nz)) (Dhx (0, 0, 1), M.Om *ᵥ e, 1) 0 :=
    hX.prodMk (hN.prodMk (hasDerivAt_id _))
  have hq0 : ((hx (xb, 0, (0 : ℝ)), M.canonNext (xb, 0, (0 : ℝ)) e, (0 : ℝ)) :
      CanonArg nx nz) = (xb, 0, 0) := by
    simp [canonNext, hxb]
  have hhy' : HasFDerivAt hy Dhy ((hx (xb, 0, (0 : ℝ)), M.canonNext (xb, 0, (0 : ℝ)) e,
      (0 : ℝ)) : CanonArg nx nz) := by rw [hq0]; exact hhy
  have hY' : HasDerivAt (fun σ : ℝ => hy (hx (xb, 0, σ), M.canonNext (xb, 0, σ) e, σ))
      (Dhy (Dhx (0, 0, 1), M.Om *ᵥ e, 1)) 0 := hhy'.comp_hasDerivAt (0 : ℝ) hq
  have hY : HasDerivAt (fun σ : ℝ => hy (xb, 0, σ)) (Dhy (0, 0, 1)) 0 :=
    hhy.comp_hasDerivAt (0 : ℝ) hc
  exact hX.prodMk (hY'.prodMk (hN.prodMk ((hasDerivAt_const _ _).prodMk
    (hY.prodMk (hasDerivAt_const _ _)))))

/-- HM, p. 100, first line of the display: differentiating (2.25) with respect to `σ` at the
steady state gives `E_t[g_{x'}h^x_σ + g_{y'}(h^y_xh^x_σ + h^y_zΩε + h^y_σ) + g_{z'}Ωε +
g_yh^y_σ] = 0`, i.e. `∑ₖ pₖ Dg(s_σ(εₖ)) = 0`. -/
theorem ce_sigma_system_E {hx : CanonArg nx nz → Fin nx → ℝ}
    {hy : CanonArg nx nz → Fin ny → ℝ} {K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ}
    (hsol : M.IsCanonSolution hx hy p e) {xb : Fin nx → ℝ} {yb : Fin ny → ℝ}
    (hxb : hx (xb, 0, 0) = xb) (hyb : hy (xb, 0, 0) = yb)
    {Dg : CanonState nx ny nz →L[ℝ] Fin (nx + ny) → ℝ} {Dhx : CanonArg nx nz →L[ℝ] Fin nx → ℝ}
    {Dhy : CanonArg nx nz →L[ℝ] Fin ny → ℝ} (hg : HasFDerivAt M.g Dg (xb, yb, 0, xb, yb, 0))
    (hhx : HasFDerivAt hx Dhx (xb, 0, 0)) (hhy : HasFDerivAt hy Dhy (xb, 0, 0)) :
    ∑ k, p k • Dg (M.ceSigmaDir Dhx Dhy (e k)) = 0 := by
  have hs0 : ∀ k, M.canonComposite hx hy (xb, 0, (0 : ℝ)) (e k) = (xb, yb, 0, xb, yb, 0) := by
    intro k
    simp [canonComposite, canonNext, hxb, hyb]
  have hd : ∀ k, HasDerivAt (fun σ : ℝ => M.g (M.canonComposite hx hy (xb, 0, σ) (e k)))
      (Dg (M.ceSigmaDir Dhx Dhy (e k))) 0 := by
    intro k
    have hg' : HasFDerivAt M.g Dg (M.canonComposite hx hy (xb, 0, (0 : ℝ)) (e k)) := by
      rw [hs0]; exact hg
    exact hg'.comp_hasDerivAt (0 : ℝ) (M.ce_hasDerivAt_curve hxb hhx hhy (e k))
  have hsum : HasDerivAt (fun σ : ℝ => M.canonResidual hx hy p e (xb, 0, σ))
      (∑ k, p k • Dg (M.ceSigmaDir Dhx Dhy (e k))) 0 := by
    unfold canonResidual
    exact HasDerivAt.fun_sum fun k _ => (hd k).const_smul (p k)
  have h0 : HasDerivAt (fun σ : ℝ => M.canonResidual hx hy p e (xb, 0, σ)) 0 0 := by
    have : (fun σ : ℝ => M.canonResidual hx hy p e (xb, 0, σ)) = fun _ => 0 :=
      funext fun σ => hsol (xb, 0, σ)
    rw [this]
    exact hasDerivAt_const _ _
  exact hsum.unique h0

/-- HM, p. 100: averaging the `σ`-directions over the shock: with `∑ pₖ = 1` and `E ε = 0`,
`∑ₖ pₖ s_σ(εₖ) = (h^x_σ, h^y_xh^x_σ + h^y_σ, 0, 0, h^y_σ, 0)`. -/
theorem ce_sigma_dir_avg {K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ} (hp1 : ∑ k, p k = 1)
    (hp0 : ∑ k, p k • e k = 0) (Dhx : CanonArg nx nz →L[ℝ] Fin nx → ℝ)
    (Dhy : CanonArg nx nz →L[ℝ] Fin ny → ℝ) :
    ∑ k, p k • M.ceSigmaDir Dhx Dhy (e k) =
      (Dhx (0, 0, 1), Dhy (Dhx (0, 0, 1), 0, 0) + Dhy (0, 0, 1), 0, 0, Dhy (0, 0, 1), 0) := by
  let L : (Fin nz → ℝ) →ₗ[ℝ] CanonState nx ny nz :=
    { toFun := fun v => (0, Dhy (0, M.Om *ᵥ v, 0), M.Om *ᵥ v, 0, 0, 0)
      map_add' := fun a b => by
        simp only [mulVec_add]
        rw [show ((0 : Fin nx → ℝ), M.Om *ᵥ a + M.Om *ᵥ b, (0 : ℝ)) =
          ((0 : Fin nx → ℝ), M.Om *ᵥ a, (0 : ℝ)) + (0, M.Om *ᵥ b, 0) by ext <;> simp, map_add]
        ext <;> simp
      map_smul' := fun c a => by
        simp only [mulVec_smul, RingHom.id_apply]
        rw [show ((0 : Fin nx → ℝ), c • M.Om *ᵥ a, (0 : ℝ)) =
          c • ((0 : Fin nx → ℝ), M.Om *ᵥ a, (0 : ℝ)) by ext <;> simp, map_smul]
        ext <;> simp }
  have hsplit : ∀ k, M.ceSigmaDir Dhx Dhy (e k) =
      (Dhx (0, 0, 1), Dhy (Dhx (0, 0, 1), 0, 0) + Dhy (0, 0, 1), 0, 0, Dhy (0, 0, 1), 0) +
        L (e k) := by
    intro k
    simp only [ceSigmaDir, L, LinearMap.coe_mk, AddHom.coe_mk]
    have e1 : ((Dhx (0, 0, 1), M.Om *ᵥ e k, (1 : ℝ)) : CanonArg nx nz) =
        (Dhx (0, 0, 1), 0, 0) + (0, 0, 1) + (0, M.Om *ᵥ e k, 0) := by ext <;> simp
    rw [e1, map_add, map_add]
    ext <;> simp
  simp only [hsplit, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hp1, one_smul]
  have hL : ∑ k, p k • L (e k) = L (∑ k, p k • e k) := by
    rw [map_sum]
    simp only [map_smul]
  rw [hL, hp0, map_zero, add_zero]

/-- **HM, p. 100**, second line of the display: with `E ε = 0` (2.21d) the shock terms drop out
and the `σ`-derivative of (2.25) is the linear homogeneous system
`g_{x'}h^x_σ + g_{y'}(h^y_xh^x_σ + h^y_σ) + g_yh^y_σ = 0`. -/
theorem ce_sigma_system {hx : CanonArg nx nz → Fin nx → ℝ} {hy : CanonArg nx nz → Fin ny → ℝ}
    {K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ} (hp1 : ∑ k, p k = 1)
    (hp0 : ∑ k, p k • e k = 0) (hsol : M.IsCanonSolution hx hy p e) {xb : Fin nx → ℝ}
    {yb : Fin ny → ℝ} (hxb : hx (xb, 0, 0) = xb) (hyb : hy (xb, 0, 0) = yb)
    {Dg : CanonState nx ny nz →L[ℝ] Fin (nx + ny) → ℝ} {Dhx : CanonArg nx nz →L[ℝ] Fin nx → ℝ}
    {Dhy : CanonArg nx nz →L[ℝ] Fin ny → ℝ} (hg : HasFDerivAt M.g Dg (xb, yb, 0, xb, yb, 0))
    (hhx : HasFDerivAt hx Dhx (xb, 0, 0)) (hhy : HasFDerivAt hy Dhy (xb, 0, 0)) :
    Dg (Dhx (0, 0, 1), Dhy (Dhx (0, 0, 1), 0, 0) + Dhy (0, 0, 1), 0, 0, Dhy (0, 0, 1), 0) = 0 := by
  have hE := M.ce_sigma_system_E hsol hxb hyb hg hhx hhy
  rw [← M.ce_sigma_dir_avg hp1 hp0 Dhx Dhy, map_sum]
  simpa only [map_smul] using hE

/-- **HM, (2.32a)**, p. 102: if the linear homogeneous system of `ce_sigma_system` has only the
trivial solution (its `[n(x) + n(y)] × [n(x) + n(y)]` coefficient matrix has full rank,
footnote 14), then `h^x_σ = 0` and `h^y_σ = 0`: the linear approximation (2.30) does not depend
on `σ` (certainty equivalence). -/
theorem eq_2_32a {hx : CanonArg nx nz → Fin nx → ℝ} {hy : CanonArg nx nz → Fin ny → ℝ}
    {K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ} (hp1 : ∑ k, p k = 1)
    (hp0 : ∑ k, p k • e k = 0) (hsol : M.IsCanonSolution hx hy p e) {xb : Fin nx → ℝ}
    {yb : Fin ny → ℝ} (hxb : hx (xb, 0, 0) = xb) (hyb : hy (xb, 0, 0) = yb)
    {Dg : CanonState nx ny nz →L[ℝ] Fin (nx + ny) → ℝ} {Dhx : CanonArg nx nz →L[ℝ] Fin nx → ℝ}
    {Dhy : CanonArg nx nz →L[ℝ] Fin ny → ℝ} (hg : HasFDerivAt M.g Dg (xb, yb, 0, xb, yb, 0))
    (hhx : HasFDerivAt hx Dhx (xb, 0, 0)) (hhy : HasFDerivAt hy Dhy (xb, 0, 0))
    (hrank : ∀ a b, Dg (a, Dhy (a, 0, 0) + b, 0, 0, b, 0) = 0 → a = 0 ∧ b = 0) :
    Dhx (0, 0, 1) = 0 ∧ Dhy (0, 0, 1) = 0 :=
  hrank _ _ (M.ce_sigma_system hp1 hp0 hsol hxb hyb hg hhx hhy)

omit M in
/-- HM, footnote 14, p. 101: the coefficient map of the system splits as
`[a | b](h^x_σ, h^y_σ) = (g_{x'} + g_{y'}h^y_x)h^x_σ + (g_{y'} + g_y)h^y_σ`, where
`g_{x'}`, `g_{y'}`, `g_y` are `Dg` restricted to the `x'`, `y'`, `y` blocks. -/
theorem ce_footnote14_split (Dg : CanonState nx ny nz →L[ℝ] Fin (nx + ny) → ℝ)
    (Dhy : CanonArg nx nz →L[ℝ] Fin ny → ℝ) (a : Fin nx → ℝ) (b : Fin ny → ℝ) :
    Dg (a, Dhy (a, 0, 0) + b, 0, 0, b, 0) =
      (Dg (a, 0, 0, 0, 0, 0) + Dg (0, Dhy (a, 0, 0), 0, 0, 0, 0)) +
        (Dg (0, b, 0, 0, 0, 0) + Dg (0, 0, 0, 0, b, 0)) := by
  rw [← map_add, ← map_add, ← map_add]
  congr 1
  ext <;> simp

/-- **HM, footnote 14, p. 101: rank deficiency does not require a zero column `b_{·k}`.** For
`n(x) = n(y) = 1` the coefficient matrix `[a | b] = [[1, 1], [1, 1]]` (from
`g = (x' + y', x' + y')`, `h^y_x = 0`) is singular although its `b` column is `(1, 1) ≠ 0`. -/
theorem ce_footnote14_singular :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    A.det = 0 ∧ (∀ i, A i 1 ≠ 0) ∧ A *ᵥ ![1, -1] = 0 := by
  intro A
  refine ⟨by simp [A, Matrix.det_fin_two], fun i => by fin_cases i <;> simp [A], ?_⟩
  ext i
  fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]

/-- **HM, (2.32a) needs its rank condition** (footnote 14). In the model `n(x) = n(y) = n(z) = 1`,
`g = (x' + y' − x − y, x' + y' − x − y)` (every variable occurs), the policies
`hˣ(x, z, σ) = x + σ`, `hʸ(x, z, σ) = −x` solve (2.25) for every shock, yet `h^x_σ = 1 ≠ 0`. -/
theorem ce_sigma_not_forced {K : ℕ} (p : Fin K → ℝ) (e : Fin K → Fin 1 → ℝ) :
    let M : CanonicalModel 1 1 1 :=
      ⟨fun s => ![s.1 0 + s.2.1 0 - s.2.2.2.1 0 - s.2.2.2.2.1 0,
        s.1 0 + s.2.1 0 - s.2.2.2.1 0 - s.2.2.2.2.1 0], 0, 1⟩
    M.IsCanonSolution (fun w => fun _ => w.1 0 + w.2.2) (fun w => fun _ => -w.1 0) p e ∧
      ∀ x : Fin 1 → ℝ, ∀ σ : ℝ,
        (fun w : CanonArg 1 1 => fun _ : Fin 1 => w.1 0 + w.2.2) (x, 0, σ) 0 = x 0 + σ := by
  intro M
  refine ⟨fun w => ?_, fun x σ => rfl⟩
  ext i
  fin_cases i <;> simp [M, canonResidual, canonComposite]

/-! ### The second step: `h_{wσ} = 0` -/

/-- The derivative of `s_t` of (2.25) at `w` in the direction `d = (dx, dz, dσ)` for the shock
value `e`: `(h^x_w d, h^y_w(h^x_w d, R dz + dσΩe, dσ), R dz + dσΩe, dx, h^y_w d, dz)` (the
derivatives of `hʸ` in the second entry at `(hˣ(w), Rz + σΩe, σ)`). -/
noncomputable def ceDirDeriv (hx : CanonArg nx nz → Fin nx → ℝ)
    (hy : CanonArg nx nz → Fin ny → ℝ) (e : Fin nz → ℝ) (w d : CanonArg nx nz) :
    CanonState nx ny nz :=
  (fderiv ℝ hx w d, fderiv ℝ hy (hx w, M.canonNext w e, w.2.2)
      (fderiv ℝ hx w d, M.R *ᵥ d.2.1 + d.2.2 • (M.Om *ᵥ e), d.2.2),
    M.R *ᵥ d.2.1 + d.2.2 • (M.Om *ᵥ e), d.1, fderiv ℝ hy w d, d.2.1)

/-- The chain rule for (2.25) along a line: `t ↦ s_t(w + td)` has derivative `ceDirDeriv` at
`t = 0`. -/
theorem ce_hasDerivAt_line {hx : CanonArg nx nz → Fin nx → ℝ}
    {hy : CanonArg nx nz → Fin ny → ℝ} (hxd : Differentiable ℝ hx) (hyd : Differentiable ℝ hy)
    (e : Fin nz → ℝ) (w d : CanonArg nx nz) :
    HasDerivAt (fun t : ℝ => M.canonComposite hx hy (w + t • d) e)
      (M.ceDirDeriv hx hy e w d) 0 := by
  have hc : HasDerivAt (fun t : ℝ => w + t • d) d 0 :=
    HasDerivAt.congr_deriv (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add w) (by simp)
  have hX : HasDerivAt (fun t : ℝ => hx (w + t • d)) (fderiv ℝ hx w d) 0 :=
    (hxd w).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
  have hNe : ∀ t : ℝ, M.canonNext (w + t • d) e =
      M.canonNext w e + t • (M.R *ᵥ d.2.1 + d.2.2 • (M.Om *ᵥ e)) := by
    intro t
    simp only [canonNext, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, mulVec_add,
      mulVec_smul, add_smul, smul_add, smul_smul, smul_eq_mul]
    abel
  have hN : HasDerivAt (fun t : ℝ => M.canonNext (w + t • d) e)
      (M.R *ᵥ d.2.1 + d.2.2 • (M.Om *ᵥ e)) 0 := by
    simp only [hNe]
    exact HasDerivAt.congr_deriv (((hasDerivAt_id (0 : ℝ)).smul_const
      (M.R *ᵥ d.2.1 + d.2.2 • (M.Om *ᵥ e))).const_add (M.canonNext w e)) (by simp)
  have hS : HasDerivAt (fun t : ℝ => (w + t • d).2.2) d.2.2 0 := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    exact HasDerivAt.congr_deriv (((hasDerivAt_id (0 : ℝ)).mul_const d.2.2).const_add w.2.2)
      (by simp)
  have hZ : HasDerivAt (fun t : ℝ => (w + t • d).2.1) d.2.1 0 := by
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst]
    exact HasDerivAt.congr_deriv (((hasDerivAt_id (0 : ℝ)).smul_const d.2.1).const_add w.2.1)
      (by simp)
  have hXc : HasDerivAt (fun t : ℝ => (w + t • d).1) d.1 0 := by
    simp only [Prod.fst_add, Prod.smul_fst]
    exact HasDerivAt.congr_deriv (((hasDerivAt_id (0 : ℝ)).smul_const d.1).const_add w.1)
      (by simp)
  have hq : HasDerivAt (fun t : ℝ => ((hx (w + t • d), M.canonNext (w + t • d) e,
      (w + t • d).2.2) : CanonArg nx nz))
      (fderiv ℝ hx w d, M.R *ᵥ d.2.1 + d.2.2 • (M.Om *ᵥ e), d.2.2) 0 :=
    hX.prodMk (hN.prodMk hS)
  have hY' := (hyd (hx w, M.canonNext w e, w.2.2)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hq
    (by simp)
  have hY : HasDerivAt (fun t : ℝ => hy (w + t • d)) (fderiv ℝ hy w d) 0 :=
    (hyd w).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
  exact hX.prodMk (hY'.prodMk (hN.prodMk (hXc.prodMk (hY.prodMk hZ))))

/-- Differentiating (2.25) along any line: at every `w` and in every direction `d`,
`∑ₖ pₖ g_s(s_t(w, εₖ)) Ds_t(w, εₖ)d = 0`. -/
theorem ce_dir_zero {hx : CanonArg nx nz → Fin nx → ℝ} {hy : CanonArg nx nz → Fin ny → ℝ}
    {K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ} (hsol : M.IsCanonSolution hx hy p e)
    (hgd : Differentiable ℝ M.g) (hxd : Differentiable ℝ hx) (hyd : Differentiable ℝ hy)
    (w d : CanonArg nx nz) :
    ∑ k, p k • fderiv ℝ M.g (M.canonComposite hx hy w (e k)) (M.ceDirDeriv hx hy (e k) w d) =
      0 := by
  have hd : HasDerivAt (fun t : ℝ => M.canonResidual hx hy p e (w + t • d))
      (∑ k, p k • fderiv ℝ M.g (M.canonComposite hx hy w (e k))
        (M.ceDirDeriv hx hy (e k) w d)) 0 := by
    unfold canonResidual
    exact HasDerivAt.fun_sum fun k _ => (((hgd _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (M.ce_hasDerivAt_line hxd hyd (e k) w d) (by simp))).const_smul (p k)
  have h0 : (fun t : ℝ => M.canonResidual hx hy p e (w + t • d)) = fun _ => 0 :=
    funext fun t => hsol _
  rw [h0] at hd
  exact hd.unique (hasDerivAt_const _ _)

/-- The averaging step of p. 102: with `h_σ = 0`, the terms of the `σ`-derivative that carry the
shock (`g_ss s_σ(ε) ·` and `h^y_{wz}Ωε`) have expectation zero. -/
theorem ce_avg_second {K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ} (hp1 : ∑ k, p k = 1)
    (hp0 : ∑ k, p k • e k = 0) {Dhx : CanonArg nx nz →L[ℝ] Fin nx → ℝ}
    {Dhy : CanonArg nx nz →L[ℝ] Fin ny → ℝ} (hxs : Dhx (0, 0, 1) = 0) (hys : Dhy (0, 0, 1) = 0)
    (Dg : CanonState nx ny nz →L[ℝ] Fin (nx + ny) → ℝ)
    (D2g : CanonState nx ny nz →L[ℝ] CanonState nx ny nz →L[ℝ] Fin (nx + ny) → ℝ)
    (D2y : CanonArg nx nz →L[ℝ] CanonArg nx nz →L[ℝ] Fin ny → ℝ) (T0 : CanonState nx ny nz)
    (A : Fin nx → ℝ) (b : CanonArg nx nz) (c C : Fin ny → ℝ)
    (h0 : ∑ k, p k • D2g (M.ceSigmaDir Dhx Dhy (e k)) T0 +
      ∑ k, p k • Dg (A, D2y (Dhx (0, 0, 1), M.Om *ᵥ e k, 1) b + c, 0, 0, C, 0) = 0) :
    Dg (A, D2y (0, 0, 1) b + c, 0, 0, C, 0) = 0 := by
  have e1 : ∑ k, p k • D2g (M.ceSigmaDir Dhx Dhy (e k)) T0 = 0 := by
    have h := M.ce_sigma_dir_avg hp1 hp0 Dhx Dhy
    rw [hxs, hys, show ((0, 0, 0) : CanonArg nx nz) = 0 from rfl, map_zero, zero_add] at h
    have : ∑ k, p k • D2g (M.ceSigmaDir Dhx Dhy (e k)) T0 =
        D2g (∑ k, p k • M.ceSigmaDir Dhx Dhy (e k)) T0 := by
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply]
    rw [this, h, show ((0, 0, 0, 0, 0, 0) : CanonState nx ny nz) = 0 from rfl, map_zero]
    rfl
  let L : (Fin nz → ℝ) →ₗ[ℝ] CanonState nx ny nz :=
    { toFun := fun v => (0, D2y (0, M.Om *ᵥ v, 0) b, 0, 0, 0, 0)
      map_add' := fun a a' => by
        simp only [mulVec_add]
        rw [show ((0 : Fin nx → ℝ), M.Om *ᵥ a + M.Om *ᵥ a', (0 : ℝ)) =
          ((0 : Fin nx → ℝ), M.Om *ᵥ a, (0 : ℝ)) + (0, M.Om *ᵥ a', 0) by ext <;> simp, map_add]
        ext <;> simp
      map_smul' := fun r a => by
        simp only [mulVec_smul, RingHom.id_apply]
        rw [show ((0 : Fin nx → ℝ), r • M.Om *ᵥ a, (0 : ℝ)) =
          r • ((0 : Fin nx → ℝ), M.Om *ᵥ a, (0 : ℝ)) by ext <;> simp, map_smul]
        ext <;> simp }
  have hsplit : ∀ k, ((A, D2y (Dhx (0, 0, 1), M.Om *ᵥ e k, 1) b + c, 0, 0, C, 0) :
      CanonState nx ny nz) = (A, D2y (0, 0, 1) b + c, 0, 0, C, 0) + L (e k) := by
    intro k
    rw [hxs]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show ((0 : Fin nx → ℝ), M.Om *ᵥ e k, (1 : ℝ)) =
      ((0 : Fin nx → ℝ), M.Om *ᵥ e k, (0 : ℝ)) + (0, 0, 1) by ext <;> simp, map_add]
    ext <;> simp
    abel
  have e2 : ∑ k, p k • Dg (A, D2y (Dhx (0, 0, 1), M.Om *ᵥ e k, 1) b + c, 0, 0, C, 0) =
      Dg (A, D2y (0, 0, 1) b + c, 0, 0, C, 0) := by
    simp only [hsplit, map_add, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hp1,
      one_smul]
    have : ∑ k, p k • Dg (L (e k)) = Dg (L (∑ k, p k • e k)) := by
      simp only [map_sum, map_smul]
    rw [this, hp0, map_zero, map_zero, add_zero]
  rw [e1, zero_add, e2] at h0
  exact h0

set_option maxHeartbeats 2000000 in
-- the proof unifies many `HasDerivAt` statements on six-fold product spaces
/-- **HM, p. 102**, the system for `h_{wσ}`: differentiating (2.31a)–(2.31b) (the derivative of
(2.25) in the direction `d = (v, u, 0)` of `(x, z)`) with respect to `σ` at the steady state,
taking expectations and using `h_σ = 0`, gives for all `v`, `u`
`g_{x'}Xd + g_{y'}(Y(h^x_w d, Ru, 0) + h^y_x Xd) + g_y Yd = 0`, where `X = h^x_{wσ}`,
`Y = h^y_{wσ}` are the `σ`-derivatives of `h^x_w`, `h^y_w` (`fderiv (fderiv h) (x̄, 0, 0) eσ`);
with `u = 0` and with `v = 0` these are the book's two displays on p. 102 (the terms with `h_σ`
and with `Ωε` vanish). Here `g`, `hˣ`, `hʸ` are `C²`. -/
theorem ce_sigma_w_system {hx : CanonArg nx nz → Fin nx → ℝ}
    {hy : CanonArg nx nz → Fin ny → ℝ} {K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ}
    (hp1 : ∑ k, p k = 1) (hp0 : ∑ k, p k • e k = 0) (hsol : M.IsCanonSolution hx hy p e)
    {xb : Fin nx → ℝ} {yb : Fin ny → ℝ} (hxb : hx (xb, 0, 0) = xb) (hyb : hy (xb, 0, 0) = yb)
    (hg : ContDiff ℝ 2 M.g) (hhx : ContDiff ℝ 2 hx) (hhy : ContDiff ℝ 2 hy)
    (hxs : fderiv ℝ hx (xb, 0, 0) (0, 0, 1) = 0) (hys : fderiv ℝ hy (xb, 0, 0) (0, 0, 1) = 0)
    (v : Fin nx → ℝ) (u : Fin nz → ℝ) :
    fderiv ℝ M.g (xb, yb, 0, xb, yb, 0)
      (fderiv ℝ (fderiv ℝ hx) (xb, 0, 0) (0, 0, 1) (v, u, 0),
        fderiv ℝ (fderiv ℝ hy) (xb, 0, 0) (0, 0, 1) (fderiv ℝ hx (xb, 0, 0) (v, u, 0),
          M.R *ᵥ u, 0) +
          fderiv ℝ hy (xb, 0, 0) (fderiv ℝ (fderiv ℝ hx) (xb, 0, 0) (0, 0, 1) (v, u, 0), 0, 0),
        0, 0, fderiv ℝ (fderiv ℝ hy) (xb, 0, 0) (0, 0, 1) (v, u, 0), 0) = 0 := by
  have hgd : Differentiable ℝ M.g := hg.differentiable (by norm_num)
  have hxd : Differentiable ℝ hx := hhx.differentiable (by norm_num)
  have hyd : Differentiable ℝ hy := hhy.differentiable (by norm_num)
  have hD2g : HasFDerivAt (fderiv ℝ M.g) (fderiv ℝ (fderiv ℝ M.g) (xb, yb, 0, xb, yb, 0))
      ((xb, yb, 0, xb, yb, 0) : CanonState nx ny nz) :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _).hasFDerivAt
  have hD2x : HasFDerivAt (fderiv ℝ hx) (fderiv ℝ (fderiv ℝ hx) (xb, 0, 0))
      ((xb, 0, 0) : CanonArg nx nz) :=
    ((hhx.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _).hasFDerivAt
  have hD2y : HasFDerivAt (fderiv ℝ hy) (fderiv ℝ (fderiv ℝ hy) (xb, 0, 0))
      ((xb, 0, 0) : CanonArg nx nz) :=
    ((hhy.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _).hasFDerivAt
  have hc : HasDerivAt (fun σ : ℝ => ((xb, 0, σ) : CanonArg nx nz)) (0, 0, 1) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have hq0 : ∀ k, ((hx (xb, 0, (0 : ℝ)), M.canonNext (xb, 0, (0 : ℝ)) (e k), (0 : ℝ)) :
      CanonArg nx nz) = (xb, 0, 0) := fun k => by simp [canonNext, hxb]
  have hs0 : ∀ k, M.canonComposite hx hy (xb, 0, (0 : ℝ)) (e k) = (xb, yb, 0, xb, yb, 0) :=
    fun k => by simp [canonComposite, canonNext, hxb, hyb]
  have hq : ∀ k, HasDerivAt (fun σ : ℝ => ((hx (xb, 0, σ), M.canonNext (xb, 0, σ) (e k), σ) :
      CanonArg nx nz)) (fderiv ℝ hx (xb, 0, 0) (0, 0, 1), M.Om *ᵥ e k, 1) 0 := by
    intro k
    have hXc : HasDerivAt (fun σ : ℝ => hx (xb, 0, σ)) (fderiv ℝ hx (xb, 0, 0) (0, 0, 1)) 0 :=
      (hxd _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
    have hN : HasDerivAt (fun σ : ℝ => M.canonNext (xb, 0, σ) (e k)) (M.Om *ᵥ e k) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (M.Om *ᵥ e k)
      have h2 := HasDerivAt.fun_add (hasDerivAt_const (0 : ℝ) (M.R *ᵥ (0 : Fin nz → ℝ))) h1
      exact HasDerivAt.congr_deriv h2 (by simp)
    exact hXc.prodMk (hN.prodMk (hasDerivAt_id _))
  have hA : HasDerivAt (fun σ : ℝ => fderiv ℝ hx (xb, 0, σ) (v, u, 0))
      (fderiv ℝ (fderiv ℝ hx) (xb, 0, 0) (0, 0, 1) (v, u, 0)) 0 := by
    have := (hD2x.comp_hasDerivAt (0 : ℝ) hc).clm_apply (hasDerivAt_const (0 : ℝ)
      ((v, u, 0) : CanonArg nx nz))
    exact HasDerivAt.congr_deriv this (by simp only [map_zero, add_zero])
  have hC : HasDerivAt (fun σ : ℝ => fderiv ℝ hy (xb, 0, σ) (v, u, 0))
      (fderiv ℝ (fderiv ℝ hy) (xb, 0, 0) (0, 0, 1) (v, u, 0)) 0 := by
    have := (hD2y.comp_hasDerivAt (0 : ℝ) hc).clm_apply (hasDerivAt_const (0 : ℝ)
      ((v, u, 0) : CanonArg nx nz))
    exact HasDerivAt.congr_deriv this (by simp only [map_zero, add_zero])
  have hB : ∀ k, HasDerivAt (fun σ : ℝ => fderiv ℝ hy (hx (xb, 0, σ),
      M.canonNext (xb, 0, σ) (e k), σ) (fderiv ℝ hx (xb, 0, σ) (v, u, 0),
        M.R *ᵥ u + (0 : ℝ) • (M.Om *ᵥ e k), 0))
      (fderiv ℝ (fderiv ℝ hy) (xb, 0, 0) (fderiv ℝ hx (xb, 0, 0) (0, 0, 1), M.Om *ᵥ e k, 1)
          (fderiv ℝ hx (xb, 0, 0) (v, u, 0), M.R *ᵥ u + (0 : ℝ) • (M.Om *ᵥ e k), 0) +
        fderiv ℝ hy (xb, 0, 0) (fderiv ℝ (fderiv ℝ hx) (xb, 0, 0) (0, 0, 1) (v, u, 0), 0, 0))
      0 := by
    intro k
    have hQ := hD2y.comp_hasDerivAt_of_eq (0 : ℝ) (hq k) (hq0 k).symm
    have hU : HasDerivAt (fun σ : ℝ => ((fderiv ℝ hx (xb, 0, σ) (v, u, 0),
        M.R *ᵥ u + (0 : ℝ) • (M.Om *ᵥ e k), (0 : ℝ)) : CanonArg nx nz))
        (fderiv ℝ (fderiv ℝ hx) (xb, 0, 0) (0, 0, 1) (v, u, 0), 0, 0) 0 :=
      hA.prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
    have := hQ.clm_apply hU
    refine HasDerivAt.congr_deriv this ?_
    simp only [Function.comp_apply, hq0]
  have hT : ∀ k, HasDerivAt (fun σ : ℝ => M.ceDirDeriv hx hy (e k) (xb, 0, σ) (v, u, 0))
      (fderiv ℝ (fderiv ℝ hx) (xb, 0, 0) (0, 0, 1) (v, u, 0),
        fderiv ℝ (fderiv ℝ hy) (xb, 0, 0) (fderiv ℝ hx (xb, 0, 0) (0, 0, 1), M.Om *ᵥ e k, 1)
          (fderiv ℝ hx (xb, 0, 0) (v, u, 0), M.R *ᵥ u + (0 : ℝ) • (M.Om *ᵥ e k), 0) +
        fderiv ℝ hy (xb, 0, 0) (fderiv ℝ (fderiv ℝ hx) (xb, 0, 0) (0, 0, 1) (v, u, 0), 0, 0),
        0, 0, fderiv ℝ (fderiv ℝ hy) (xb, 0, 0) (0, 0, 1) (v, u, 0), 0) 0 := fun k =>
    hA.prodMk ((hB k).prodMk ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      (hC.prodMk (hasDerivAt_const _ _)))))
  have hG : ∀ k, HasDerivAt (fun σ : ℝ =>
      fderiv ℝ M.g (M.canonComposite hx hy (xb, 0, σ) (e k)))
      (fderiv ℝ (fderiv ℝ M.g) (xb, yb, 0, xb, yb, 0)
        (M.ceSigmaDir (fderiv ℝ hx (xb, 0, 0)) (fderiv ℝ hy (xb, 0, 0)) (e k))) 0 := fun k =>
    hD2g.comp_hasDerivAt_of_eq (0 : ℝ) (M.ce_hasDerivAt_curve hxb (hxd _).hasFDerivAt
      (hyd _).hasFDerivAt (e k)) (hs0 k).symm
  have hPsi := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    ((hG k).clm_apply (hT k)).const_smul (p k)
  have hzero : ∀ σ : ℝ, ∑ k, p k • fderiv ℝ M.g (M.canonComposite hx hy (xb, 0, σ) (e k))
      (M.ceDirDeriv hx hy (e k) (xb, 0, σ) (v, u, 0)) = 0 := fun σ =>
    M.ce_dir_zero hsol hgd hxd hyd (xb, 0, σ) (v, u, 0)
  have h0 := hPsi.unique ((hasDerivAt_const (0 : ℝ) (0 : Fin (nx + ny) → ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun σ => by simpa only [Pi.smul_apply] using hzero σ))
  have hT0 : ∀ k, M.ceDirDeriv hx hy (e k) (xb, 0, 0) (v, u, 0) =
      (fderiv ℝ hx (xb, 0, 0) (v, u, 0),
        fderiv ℝ hy (xb, 0, 0) (fderiv ℝ hx (xb, 0, 0) (v, u, 0), M.R *ᵥ u, 0), M.R *ᵥ u, v,
        fderiv ℝ hy (xb, 0, 0) (v, u, 0), u) := fun k => by
    simp [ceDirDeriv, canonNext, hxb]
  simp only [smul_add, Finset.sum_add_distrib, hs0, hT0, zero_smul, add_zero] at h0
  exact M.ce_avg_second hp1 hp0 hxs hys _ _ _ _ _ _ _ _ h0

/-- **HM, (2.32b)**, p. 102: `h^x_{wσ} = 0`, `h^y_{wσ} = 0`. Assume `g`, `hˣ`, `hʸ` are `C²`, the
rank condition of (2.32a) (so `h_σ = 0`), and that the linear homogeneous system of
`ce_sigma_w_system` has only the trivial solution ("given that a unique solution exists").
Then the `σ`-derivatives of `h^x_w`, `h^y_w` vanish in every direction `(v, u, 0)` of `(x, z)`,
and by Young's theorem so do the `w`-derivatives of `h^x_σ`, `h^y_σ`. -/
theorem eq_2_32b {hx : CanonArg nx nz → Fin nx → ℝ} {hy : CanonArg nx nz → Fin ny → ℝ}
    {K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ} (hp1 : ∑ k, p k = 1)
    (hp0 : ∑ k, p k • e k = 0) (hsol : M.IsCanonSolution hx hy p e) {xb : Fin nx → ℝ}
    {yb : Fin ny → ℝ} (hxb : hx (xb, 0, 0) = xb) (hyb : hy (xb, 0, 0) = yb)
    (hg : ContDiff ℝ 2 M.g) (hhx : ContDiff ℝ 2 hx) (hhy : ContDiff ℝ 2 hy)
    (hrank : ∀ a b, fderiv ℝ M.g (xb, yb, 0, xb, yb, 0)
      (a, fderiv ℝ hy (xb, 0, 0) (a, 0, 0) + b, 0, 0, b, 0) = 0 → a = 0 ∧ b = 0)
    (huniq : ∀ (X' : CanonArg nx nz →L[ℝ] Fin nx → ℝ) (Y' : CanonArg nx nz →L[ℝ] Fin ny → ℝ),
      (∀ v u, fderiv ℝ M.g (xb, yb, 0, xb, yb, 0) (X' (v, u, 0),
        Y' (fderiv ℝ hx (xb, 0, 0) (v, u, 0), M.R *ᵥ u, 0) +
          fderiv ℝ hy (xb, 0, 0) (X' (v, u, 0), 0, 0), 0, 0, Y' (v, u, 0), 0) = 0) →
      ∀ v u, X' (v, u, 0) = 0 ∧ Y' (v, u, 0) = 0)
    (v : Fin nx → ℝ) (u : Fin nz → ℝ) :
    fderiv ℝ (fderiv ℝ hx) (xb, 0, 0) (0, 0, 1) (v, u, 0) = 0 ∧
      fderiv ℝ (fderiv ℝ hy) (xb, 0, 0) (0, 0, 1) (v, u, 0) = 0 ∧
      fderiv ℝ (fderiv ℝ hx) (xb, 0, 0) (v, u, 0) (0, 0, 1) = 0 ∧
      fderiv ℝ (fderiv ℝ hy) (xb, 0, 0) (v, u, 0) (0, 0, 1) = 0 := by
  have hgd : Differentiable ℝ M.g := hg.differentiable (by norm_num)
  have hxd : Differentiable ℝ hx := hhx.differentiable (by norm_num)
  have hyd : Differentiable ℝ hy := hhy.differentiable (by norm_num)
  obtain ⟨hxs, hys⟩ := M.eq_2_32a hp1 hp0 hsol hxb hyb (hgd _).hasFDerivAt (hxd _).hasFDerivAt
    (hyd _).hasFDerivAt hrank
  have h := huniq _ _ (fun v u => M.ce_sigma_w_system hp1 hp0 hsol hxb hyb hg hhx hhy hxs hys v u)
    v u
  have sx := (hhx.contDiffAt : ContDiffAt ℝ 2 hx ((xb, 0, 0) : CanonArg nx nz)).isSymmSndFDerivAt
    (by simp)
  have sy := (hhy.contDiffAt : ContDiffAt ℝ 2 hy ((xb, 0, 0) : CanonArg nx nz)).isSymmSndFDerivAt
    (by simp)
  refine ⟨h.1, h.2, ?_, ?_⟩
  · rw [sx]; exact h.1
  · rw [sy]; exact h.2

omit M in
/-- **HM, (2.32c) and Appendix A.4**, pp. 102 and 113–114: the third-order systems (A.4.1)
differentiated with respect to `σ`, (A.4.2) and (A.4.3) are linear and homogeneous in
`(h^x_{wwσ}, h^y_{wwσ})` once `h_σ = 0` and `h_{wσ} = 0` are used; given uniqueness,
`h^x_{wwσ} = 0` and `h^y_{wwσ} = 0`. -/
theorem eq_2_32c_of_system {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] {X : Type*} [AddCommGroup X] [Module ℝ X] (L : V × W →ₗ[ℝ] X)
    (huniq : Function.Injective L) {hxs : V} {hys : W} (h : L (hxs, hys) = 0) :
    hxs = 0 ∧ hys = 0 := by
  have := huniq (h.trans (map_zero L).symm)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

end CanonicalModel

end HM.PerturbationTools

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Computation of partial derivatives

HM, §2.6.4, pp. 106–110, for the first-order condition (2.40)
`f(λ, c, L) = λ − c^{−η}(1 − L)^{θ(1−η)}` (`f2_40`, written on `ℝ³` as `w = (λ, c, L)`).

* Numerical differentiation (p. 107): the central difference
  `(f(x + h) − f(x − h))/2h` (`centralDiff`) uses two function values; for `C³` functions its
  error is `(f'''(ξ₁) + f'''(ξ₂))h²/12` (`central_diff_error`), hence at most `Mh²/6` when
  `|f'''| ≤ M` (`central_diff_bound`) — the precision depends on `h` (§14.2).
* Symbolic differentiation (p. 107): `f_λ = 1`, `f_c = ηc^{−η−1}(1 − L)^{θ(1−η)}`,
  `f_L = θ(1 − η)c^{−η}(1 − L)^{θ(1−η)−1}` (`eq_2_40_partials`).
* Automatic differentiation (pp. 108–109): forward-mode values `x̃ = [x, x']` carrying the
  gradient (`ADVal`) with the overloaded `+`, `−`, `*` and power (`adAdd`, `adSub`, `adMul`,
  `adPow`); each operation maps exact pairs `[F(w), ∇F(w)]` (`adOf`) to exact pairs
  (`ad_add`, `ad_sub`, `ad_mul`, `ad_pow`, `ad_var`, `ad_const`), so the code list of Table 2.1
  returns in `t̃₈` the value and the exact gradient of (2.40) (`table_2_1`, `table_2_1_exact`).

**Corrections.** p. 107: the symbolic display labels the derivatives `∂f(C, L, Y)/∂λ`,
`∂f(C, L, Y)/∂L` (for `f_c`) and `∂f(C, L, Y)/∂Y` (for `f_L`); the function is `f(λ, c, L)` and the
formulas themselves are right (`eq_2_40_partials`). p. 109: the power rule is printed
`x̃^a = [x^a, a x^{a−1}]`; the derivative component must be `a x^{a−1}x'` (chain rule), as
Table 2.1 itself uses (`ad_pow`); the printed rule fails whenever `x' ≠ 1`
(`ad_pow_printed_false`).
-/

namespace HM.PerturbationTools

open Finset

/-! ### Central differences -/

/-- HM, p. 107: the central difference `(f(x + h) − f(x − h))/(2h)`. -/
noncomputable def centralDiff (f : ℝ → ℝ) (x h : ℝ) : ℝ := (f (x + h) - f (x - h)) / (2 * h)

/-- HM, p. 107 (§14.2): for `C³` `f` and `h ≠ 0`, `(f(x + h) − f(x − h))/(2h) − f'(x) =
(f'''(ξ₁) + f'''(ξ₂))h²/12` for some `ξ₁`, `ξ₂` within `h` of `x`. -/
theorem central_diff_error {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {x h : ℝ} (hh : h ≠ 0) :
    ∃ ξ₁ ∈ Set.uIoo x (x + h), ∃ ξ₂ ∈ Set.uIoo x (x + -h),
      centralDiff f x h - deriv f x =
        (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) * h ^ 2 / 12 := by
  have hU : ContDiffOn ℝ (2 + 1) f Set.univ := by exact_mod_cast hf.contDiffOn
  obtain ⟨ξ₁, h1, e1⟩ := HM.FunctionApproximation.theorem_13_3_1 (k := 2) isOpen_univ hU hh
    (Set.subset_univ _)
  obtain ⟨ξ₂, h2, e2⟩ := HM.FunctionApproximation.theorem_13_3_1 (k := 2) isOpen_univ hU
    (neg_ne_zero.2 hh) (Set.subset_univ _)
  refine ⟨ξ₁, h1, ξ₂, h2, ?_⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
    iteratedDeriv_one, Nat.factorial] at e1 e2
  rw [centralDiff, sub_eq_add_neg x h, e1, e2]
  field_simp
  push_cast
  ring

/-- HM, p. 107: if `|f'''| ≤ M` then the central-difference error is at most `Mh²/6`. -/
theorem central_diff_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {M : ℝ}
    (hM : ∀ y, |iteratedDeriv 3 f y| ≤ M) {x h : ℝ} (hh : h ≠ 0) :
    |centralDiff f x h - deriv f x| ≤ M * h ^ 2 / 6 := by
  obtain ⟨ξ₁, -, ξ₂, -, e⟩ := central_diff_error hf (x := x) hh
  rw [e, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < h ^ 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  have := abs_add_le (iteratedDeriv 3 f ξ₁) (iteratedDeriv 3 f ξ₂)
  have h1 := hM ξ₁
  have h2 := hM ξ₂
  have hh2 : 0 < h ^ 2 := by positivity
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith

/-! ### The example (2.40) -/

/-- **HM, (2.40)**, p. 106: `f(λ, c, L) = λ − c^{−η}(1 − L)^{θ(1−η)}` as a function of
`w = (λ, c, L) ∈ ℝ³`, with `ϑ = θ(1 − η)`. -/
noncomputable def f2_40 (η ϑ : ℝ) (w : Fin 3 → ℝ) : ℝ := w 0 - w 1 ^ (-η) * (1 - w 2) ^ ϑ

/-- A forward-mode AD value `x̃ = [x, x']` (HM, p. 109) with the gradient in `ℝⁿ`. -/
abbrev ADVal (n : ℕ) : Type := ℝ × (Fin n → ℝ)

/-- HM, p. 109: `x̃ + ỹ = [x + y, x' + y']`. -/
def adAdd {n : ℕ} (a b : ADVal n) : ADVal n := (a.1 + b.1, a.2 + b.2)

/-- HM, p. 109: `x̃ − ỹ = [x − y, x' − y']`. -/
def adSub {n : ℕ} (a b : ADVal n) : ADVal n := (a.1 - b.1, a.2 - b.2)

/-- HM, p. 109: `x̃ ∗ ỹ = [xy, x'y + xy']`. -/
def adMul {n : ℕ} (a b : ADVal n) : ADVal n := (a.1 * b.1, b.1 • a.2 + a.1 • b.2)

/-- HM, p. 109 (corrected): `x̃^r = [x^r, r x^{r−1}x']`. -/
noncomputable def adPow {n : ℕ} (a : ADVal n) (r : ℝ) : ADVal n :=
  (a.1 ^ r, (r * a.1 ^ (r - 1)) • a.2)

/-- The exact pair `[F(w), ∇F(w)]` of a function at `w`. -/
noncomputable def adOf {n : ℕ} (F : (Fin n → ℝ) → ℝ) (w : Fin n → ℝ) : ADVal n :=
  (F w, fun j => crPd j F w)

/-- HM, p. 109: a variable is initialised as `[x, eⱼ]` ("its first derivative is equal to
one"). -/
theorem ad_var {n : ℕ} (j : Fin n) (w : Fin n → ℝ) :
    adOf (fun w => w j) w = (w j, Pi.single j 1) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [adOf, crPd]
  have h : HasFDerivAt (fun w : Fin n → ℝ => w j)
      (ContinuousLinearMap.proj (R := ℝ) j) w :=
    hasFDerivAt_apply j w
  rw [h.fderiv]
  simp [Pi.single_apply, eq_comm]

/-- HM, p. 109: a constant is initialised as `[c, 0]`. -/
theorem ad_const {n : ℕ} (c : ℝ) (w : Fin n → ℝ) : adOf (fun _ => c) w = (c, 0) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [adOf, crPd, fderiv_const_apply, _root_.zero_apply, Pi.zero_apply]

/-- HM, p. 109: the overloaded `+` maps exact pairs to the exact pair of the sum. -/
theorem ad_add {n : ℕ} {F G : (Fin n → ℝ) → ℝ} {w : Fin n → ℝ} (hF : DifferentiableAt ℝ F w)
    (hG : DifferentiableAt ℝ G w) :
    adOf (fun w => F w + G w) w = adAdd (adOf F w) (adOf G w) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [adOf, adAdd, Pi.add_apply]
  exact cr_pd_add hF hG i

/-- HM, p. 109: the overloaded `−` maps exact pairs to the exact pair of the difference. -/
theorem ad_sub {n : ℕ} {F G : (Fin n → ℝ) → ℝ} {w : Fin n → ℝ} (hF : DifferentiableAt ℝ F w)
    (hG : DifferentiableAt ℝ G w) :
    adOf (fun w => F w - G w) w = adSub (adOf F w) (adOf G w) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [adOf, adSub, Pi.sub_apply, crPd]
  rw [(hF.hasFDerivAt.fun_sub hG.hasFDerivAt).fderiv]
  rfl

/-- HM, p. 109: the overloaded `∗` (the product rule `[xy, x'y + xy']`) maps exact pairs to the
exact pair of the product. -/
theorem ad_mul {n : ℕ} {F G : (Fin n → ℝ) → ℝ} {w : Fin n → ℝ} (hF : DifferentiableAt ℝ F w)
    (hG : DifferentiableAt ℝ G w) :
    adOf (fun w => F w * G w) w = adMul (adOf F w) (adOf G w) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [adOf, adMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, crPd]
  rw [(hF.hasFDerivAt.fun_mul hG.hasFDerivAt).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- HM, p. 109: the (corrected) power rule `[x^r, r x^{r−1}x']` maps exact pairs to the exact
pair of `F^r` (for `F(w) > 0`). -/
theorem ad_pow {n : ℕ} {F : (Fin n → ℝ) → ℝ} {w : Fin n → ℝ} (hF : DifferentiableAt ℝ F w)
    (hpos : 0 < F w) (r : ℝ) : adOf (fun w => F w ^ r) w = adPow (adOf F w) r := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [adOf, adPow, Pi.smul_apply, smul_eq_mul, crPd]
  rw [(hF.hasFDerivAt.rpow_const (Or.inl hpos.ne')).fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]

/-- **HM, p. 109: the printed power rule `x̃^a = [x^a, a x^{a−1}]` is wrong** unless `x' = 1`:
for `u(t) = 1 + 2t` (`ũ = [1, 2]` at `t = 0`) and `a = 2` the printed derivative is `2`, but
`(u²)'(0) = 4`, which the corrected rule gives. -/
theorem ad_pow_printed_false :
    let a : ADVal 1 := (1, fun _ => 2)
    (2 : ℝ) * a.1 ^ ((2 : ℝ) - 1) = 2 ∧ (adPow a 2).2 0 = 4 ∧
      HasDerivAt (fun t : ℝ => (1 + 2 * t) ^ 2) 4 0 := by
  intro a
  refine ⟨by norm_num [a], by norm_num [a, adPow], ?_⟩
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add 1 |>.pow 2
  convert h using 1
  · funext t; simp
  · norm_num

/-- **HM, (2.40) and the symbolic derivatives**, p. 107: for `c > 0`, `L < 1`,
`f_λ = 1`, `f_c = ηc^{−η−1}(1 − L)^ϑ`, `f_L = ϑc^{−η}(1 − L)^{ϑ−1}` (`ϑ = θ(1 − η)`). -/
theorem eq_2_40_partials (η ϑ : ℝ) (w : Fin 3 → ℝ) (hc : 0 < w 1) (hL : w 2 < 1) :
    adOf (f2_40 η ϑ) w = (f2_40 η ϑ w,
      ![1, η * w 1 ^ (-η - 1) * (1 - w 2) ^ ϑ, ϑ * w 1 ^ (-η) * (1 - w 2) ^ (ϑ - 1)]) := by
  have hL' : 0 < 1 - w 2 := by linarith
  have d0 : ∀ j : Fin 3, DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w j) w := fun j =>
    (hasFDerivAt_apply j w).differentiableAt
  have d1 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => 1 - w 2) w :=
    (differentiableAt_const _).sub (d0 2)
  have d4 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w 1 ^ (-η)) w :=
    (d0 1).rpow_const (Or.inl hc.ne')
  have d6 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => (1 - w 2) ^ ϑ) w :=
    d1.rpow_const (Or.inl hL'.ne')
  have e : f2_40 η ϑ = fun w => w 0 - (w 1 ^ (-η) * (1 - w 2) ^ ϑ) := rfl
  rw [e, ad_sub (d0 0) (d4.fun_mul d6), ad_mul d4 d6, ad_pow (d0 1) hc,
    ad_pow (F := fun w : Fin 3 → ℝ => 1 - w 2) d1 hL', ad_sub (differentiableAt_const _) (d0 2),
    ad_var, ad_var, ad_var, ad_const]
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;>
    simp [adSub, adMul, adPow, Real.rpow_sub_one hc.ne',
      Real.rpow_sub_one hL'.ne'] <;> ring

/-- **HM, Table 2.1**, p. 108: the code list for (2.40) run with the overloaded operations,
`t̃₁ = [λ, e₁]`, `t̃₂ = [c, e₂]`, `t̃₃ = [L, e₃]`, `t̃₄ = t̃₂^{−η}`, `t̃₅ = 1 − t̃₃`, `t̃₆ = t̃₅^ϑ`,
`t̃₇ = t̃₄t̃₆`, `t̃₈ = t̃₁ − t̃₇`, returns in `t̃₈` the value `f` and the gradient
`(1, −ηt₂^{−η−1}t₆·(−1), ϑt₅^{ϑ−1}t₄)` of the table. -/
theorem table_2_1 (η ϑ : ℝ) (w : Fin 3 → ℝ) :
    let t1 : ADVal 3 := (w 0, Pi.single 0 1)
    let t2 : ADVal 3 := (w 1, Pi.single 1 1)
    let t3 : ADVal 3 := (w 2, Pi.single 2 1)
    let t4 := adPow t2 (-η)
    let t5 := adSub (1, 0) t3
    let t6 := adPow t5 ϑ
    let t7 := adMul t4 t6
    let t8 := adSub t1 t7
    t8 = (f2_40 η ϑ w, ![1, η * w 1 ^ (-η - 1) * t6.1, ϑ * t5.1 ^ (ϑ - 1) * t4.1]) := by
  intro t1 t2 t3 t4 t5 t6 t7 t8
  refine Prod.ext (by simp [t8, t7, t6, t5, t4, t3, t2, t1, adSub, adMul, adPow, f2_40]) ?_
  funext i
  fin_cases i <;> simp [t8, t7, t6, t5, t4, t3, t2, t1, adSub, adMul, adPow] <;>
    ring

/-- HM, p. 108: "the algorithm delivers the partial derivatives at the same precision as it
computes the function value": the AD result of Table 2.1 is the exact pair `[f(w), ∇f(w)]`. -/
theorem table_2_1_exact (η ϑ : ℝ) (w : Fin 3 → ℝ) (hc : 0 < w 1) (hL : w 2 < 1) :
    adSub (w 0, Pi.single 0 1) (adMul (adPow (w 1, Pi.single 1 1) (-η))
      (adPow (adSub (1, 0) (w 2, Pi.single 2 1)) ϑ)) = adOf (f2_40 η ϑ) w := by
  have hL' : 0 < 1 - w 2 := by linarith
  have d0 : ∀ j : Fin 3, DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w j) w := fun j =>
    (hasFDerivAt_apply j w).differentiableAt
  have d1 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => 1 - w 2) w :=
    (differentiableAt_const _).sub (d0 2)
  have d4 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w 1 ^ (-η)) w :=
    (d0 1).rpow_const (Or.inl hc.ne')
  have d6 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => (1 - w 2) ^ ϑ) w :=
    d1.rpow_const (Or.inl hL'.ne')
  have e : f2_40 η ϑ = fun w => w 0 - (w 1 ^ (-η) * (1 - w 2) ^ ϑ) := rfl
  rw [e, ad_sub (d0 0) (d4.fun_mul d6), ad_mul d4 d6, ad_pow (d0 1) hc,
    ad_pow (F := fun w : Fin 3 → ℝ => 1 - w 2) d1 hL', ad_sub (differentiableAt_const _) (d0 2),
    ad_var, ad_var, ad_var, ad_const]

end HM.PerturbationTools

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Problems of Chapter 2

HM, pp. 115–117.

* **Problem 2.1** (the saddle path by shooting): the analytic parts. The stationary solution of
  (P.2.1.1) for `u(C) = (C^{1−η} − 1)/(1 − η)`, `f(K) = K^α + (1 − δ)K`
  (`problem_2_1_steady_state`); the Jacobian (2.6) at that point, with `Δ > 1 + 1/β`
  (`problem_2_1_jacobian`); `K̄ = δ^{1/(α−1)}` is the capital stock with `f(K̄) = K̄`
  (`problem_2_1_Kbar`); and why the forward iteration cannot start at `(K, C)`: (P.2.1.1) maps
  the stationary point to itself (`problem_2_1_fixed`), so the iterates never leave it
  (`problem_2_1_stuck`). Items 2–3 (Schur factorisation, `g'(K)` from (2.9a)) are
  `ramsey_schur` and `ramsey_policy_linear`; the numerical wings (items 4–5) are computational.
* **Problem 2.2**: differentiating the policy identities twice gives the linear system
  `h'' + g'' = f''`, `a₂₁h'' + a₂₂g'' = b₂` with the printed `a₂₁`, `a₂₂`, `b₂`
  (`problem_2_2`).
* **Problem 2.3** (certainty equivalence, deterministic LQ): with `v(x) = xᵀPx`, `P` solving
  (2.19) and `R + βBᵀPB` negative definite, `u = −Fx` (2.18) attains
  `max_u {g(x, u) + βv(Ax + Bu)} = v(x)` uniquely (`problem_2_3_sufficient`); conversely, if
  `xᵀPx` solves the deterministic Bellman equation then `P` solves (2.19)
  (`problem_2_3_necessary`, by polarisation `lq_quad_ext`).
* **Problem 2.4** (derive (A.4.3)): the derivation by repeated differentiation of (2.31b) is
  not formalised (see `HMPerturbationTools.CertaintyEquivalence`); its step 3, "evaluate the
  expectational terms using (2.21d)", is `problem_2_4_expectation`: every term linear in
  `ε_{t+1}` has expectation zero.

**Correction (Problem 2.2).** The intermediate first-derivative system prints
`βu''(g(h(K)))f'(h(K))h'(K)g'(K)`; the last factor is `g'(h(K))` (the chain rule), which agrees
with `g'(K)` only at the stationary point. Differentiating the printed identity again would give
`a₂₂ = u''(1 − βf'h')`; the printed `a₂₂ = u''(1 − βf'(h')²)` is the correct one, and
`problem_2_2` proves the printed `a₂₁`, `a₂₂`, `b₂` from the correct identity.
-/

namespace HM.PerturbationTools

open Filter Topology Matrix

/-! ### Problem 2.1 -/

/-- **Problem 2.1**, item 1 (HM, p. 115): for `f(K) = K^α + (1 − δ)K` with `0 < α < 1`,
`0 ≤ δ ≤ 1`, `0 < β < 1`, the stationary solution of (P.2.1.1) is
`K = ((1/β − 1 + δ)/α)^{1/(α−1)}`, `C = K^α − δK`: it satisfies `1 = β(1 − δ + αK^{α−1})` (2.4b)
and `K = K^α + (1 − δ)K − C` (2.4a). -/
theorem problem_2_1_steady_state {α β δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hδ : 0 ≤ δ) :
    let K := ((1 / β - 1 + δ) / α) ^ (1 / (α - 1))
    0 < K ∧ 1 = β * (1 - δ + α * K ^ (α - 1)) ∧ K = K ^ α + (1 - δ) * K - (K ^ α - δ * K) := by
  intro K
  have hx : 0 < (1 / β - 1 + δ) / α := by
    have : 1 < 1 / β := by rw [lt_div_iff₀ hβ0]; linarith
    positivity
  have hK : 0 < K := Real.rpow_pos_of_pos hx _
  have hKa : K ^ (α - 1) = (1 / β - 1 + δ) / α := by
    simp only [K]
    rw [← Real.rpow_mul hx.le, one_div_mul_cancel (by linarith : α - 1 ≠ 0), Real.rpow_one]
  refine ⟨hK, ?_, by ring⟩
  rw [hKa]
  field_simp
  ring

/-- **Problem 2.1**, item 1 (HM, p. 115): the Jacobian (2.6) at the stationary point for
`u'(C) = C^{−η}`, `u''(C) = −ηC^{−η−1}`, `f''(K) = α(α − 1)K^{α−2}`:
`βu'f''/u'' = βα(1 − α)K^{α−2}C/η`, so `Δ = 1 + 1/β + βα(1 − α)K^{α−2}C/η > 1 + 1/β`. -/
theorem problem_2_1_jacobian {α β η K C : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hη : 0 < η) (hK : 0 < K) (hC : 0 < C) :
    ramseyDelta β (C ^ (-η)) (-η * C ^ (-η - 1)) (α * (α - 1) * K ^ (α - 2)) =
      1 + 1 / β + β * α * (1 - α) * K ^ (α - 2) * C / η ∧
      1 + 1 / β < ramseyDelta β (C ^ (-η)) (-η * C ^ (-η - 1)) (α * (α - 1) * K ^ (α - 2)) := by
  have hCe : C ^ (-η - 1) = C ^ (-η) / C := Real.rpow_sub_one hC.ne' _
  have hCp : 0 < C ^ (-η) := Real.rpow_pos_of_pos hC _
  have hKp : 0 < K ^ (α - 2) := Real.rpow_pos_of_pos hK _
  constructor
  · rw [ramseyDelta, hCe]
    field_simp
    ring
  · apply ramsey_delta_gt hβ hCp
    · rw [hCe]
      have : 0 < C ^ (-η) / C := div_pos hCp hC
      nlinarith
    · have : α * (α - 1) < 0 := mul_neg_of_pos_of_neg hα0 (by linarith)
      nlinarith

/-- **Problem 2.1**, item 4 (HM, p. 115): `K̄ = δ^{1/(α−1)}` (`0 < δ`, `α ≠ 1`) is the capital stock
at which zero consumption keeps capital constant: `K̄^α + (1 − δ)K̄ = K̄`. -/
theorem problem_2_1_Kbar {α δ : ℝ} (hα : α ≠ 1) (hδ : 0 < δ) :
    let Kb := δ ^ (1 / (α - 1))
    Kb ^ α + (1 - δ) * Kb = Kb := by
  intro Kb
  have hKb : 0 < Kb := Real.rpow_pos_of_pos hδ _
  have h1 : Kb ^ (α - 1) = δ := by
    simp only [Kb]
    rw [← Real.rpow_mul hδ.le, one_div_mul_cancel (sub_ne_zero.2 hα), Real.rpow_one]
  have h2 : Kb ^ α = δ * Kb := by
    rw [← h1, ← Real.rpow_add_one hKb.ne', sub_add_cancel]
  rw [h2]
  ring

/-- **Problem 2.1**, item 4 (HM, p. 115): "the iterations cannot start at `(K, C)`": if
`(K_t, C_t) = (K, C)` is the stationary point (`1 = β(1 − δ + αK^{α−1})`, `C = K^α − δK`) and
`(K_{t+1}, C_{t+1})` (with `C_{t+1} > 0`) satisfies (P.2.1.1), then
`(K_{t+1}, C_{t+1}) = (K, C)`. -/
theorem problem_2_1_fixed {α β δ η K C K1 C1 : ℝ} (hη : η ≠ 0) (hC : 0 < C) (hC1 : 0 < C1)
    (hss : 1 = β * (1 - δ + α * K ^ (α - 1))) (hCss : C = K ^ α - δ * K)
    (h1 : K1 = K ^ α + (1 - δ) * K - C)
    (h2 : 1 = β * (C1 / C) ^ (-η) * (1 - δ + α * K1 ^ (α - 1))) :
    K1 = K ∧ C1 = C := by
  have hK1 : K1 = K := by rw [h1, hCss]; ring
  refine ⟨hK1, ?_⟩
  rw [hK1] at h2
  have hq : (C1 / C) ^ (-η) = 1 := by
    rw [show β * (C1 / C) ^ (-η) * (1 - δ + α * K ^ (α - 1)) =
      (C1 / C) ^ (-η) * (β * (1 - δ + α * K ^ (α - 1))) by ring, ← hss, mul_one] at h2
    exact h2.symm
  have hr : 0 < C1 / C := div_pos hC1 hC
  have : C1 / C = 1 := by
    have h := congrArg (fun y => y ^ (-η)⁻¹) hq
    simp only [Real.one_rpow] at h
    rwa [← Real.rpow_mul hr.le, mul_inv_cancel₀ (neg_ne_zero.2 hη), Real.rpow_one] at h
  field_simp at this
  linarith

/-- **Problem 2.1**, item 4 (HM, p. 115): starting the forward iteration of (P.2.1.1) at the
stationary point keeps every iterate there, so it never traces the saddle path. -/
theorem problem_2_1_stuck {α β δ η K C : ℝ} (hη : η ≠ 0) (hC : 0 < C)
    (hss : 1 = β * (1 - δ + α * K ^ (α - 1))) (hCss : C = K ^ α - δ * K) {Kt Ct : ℕ → ℝ}
    (hpos : ∀ t, 0 < Ct t) (h0 : Kt 0 = K ∧ Ct 0 = C)
    (hK : ∀ t, Kt (t + 1) = Kt t ^ α + (1 - δ) * Kt t - Ct t)
    (hEu : ∀ t, 1 = β * (Ct (t + 1) / Ct t) ^ (-η) * (1 - δ + α * Kt (t + 1) ^ (α - 1)))
    (t : ℕ) : Kt t = K ∧ Ct t = C := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    obtain ⟨hk, hc⟩ := ih
    have h1 := hK t
    have h2 := hEu t
    rw [hk, hc] at h1
    rw [hc] at h2
    exact problem_2_1_fixed hη hC (hpos _) hss hCss h1 h2

/-! ### Problem 2.2 -/

/-- **Problem 2.2** (HM, pp. 115–116): let `h` and `g` (the policies `K_{t+1} = h(K_t)`,
`C_t = g(K_t)`) satisfy `h(K) − f(K) + g(K) = 0` and `u'(g(K)) − βu'(g(h(K)))f'(h(K)) = 0` near
the stationary `K` (`h(K) = K`, `g(K) = C`). Differentiating twice at `K`:
`h'' + g'' = f''` and `a₂₁h'' + a₂₂g'' = b₂` with `a₂₁ = −β(u'f'' + u''f'g')`,
`a₂₂ = u''(1 − βf'(h')²)`, `b₂ = −u'''(g')²(1 − βf'(h')²) + β(h')²(u'f''' + 2u''f''g')`.
Here `fp, fpp = f', f''`, `up, upp = u', u''`, `h1f, g1f = h', g'`. -/
theorem problem_2_2 {h g f fp fpp up upp h1f g1f : ℝ → ℝ} {β K C h2 g2 f3 u3 : ℝ}
    (hhK : h K = K) (hgK : g K = C)
    (hh : ∀ k, HasDerivAt h (h1f k) k) (hg : ∀ k, HasDerivAt g (g1f k) k)
    (hf : ∀ k, HasDerivAt f (fp k) k) (hfp : ∀ k, HasDerivAt fp (fpp k) k)
    (hup : ∀ c, HasDerivAt up (upp c) c)
    (hh1 : HasDerivAt h1f h2 K) (hg1 : HasDerivAt g1f g2 K) (hfpp : HasDerivAt fpp f3 K)
    (hupp : HasDerivAt upp u3 C)
    (hE1 : ∀ᶠ k in 𝓝 K, h k - f k + g k = 0)
    (hE2 : ∀ᶠ k in 𝓝 K, up (g k) - β * up (g (h k)) * fp (h k) = 0) :
    h2 + g2 = fpp K ∧
      -β * (up C * fpp K + upp C * fp K * g1f K) * h2 +
          upp C * (1 - β * fp K * h1f K ^ 2) * g2 =
        -u3 * g1f K ^ 2 * (1 - β * fp K * h1f K ^ 2) +
          β * h1f K ^ 2 * (up C * f3 + 2 * upp C * fpp K * g1f K) := by
  -- first derivatives of the identities vanish near `K`
  have hE1' : ∀ᶠ k in 𝓝 K, h1f k - fp k + g1f k = 0 := by
    filter_upwards [hE1.eventually_nhds] with k hk
    exact (((hh k).sub (hf k)).add (hg k)).unique
      ((hasDerivAt_const k (0 : ℝ)).congr_of_eventuallyEq hk)
  have hD2 : ∀ k, HasDerivAt (fun k => up (g k) - β * up (g (h k)) * fp (h k))
      (upp (g k) * g1f k - β * (upp (g (h k)) * (g1f (h k) * h1f k) * fp (h k) +
        up (g (h k)) * (fpp (h k) * h1f k))) k := by
    intro k
    have a1 : HasDerivAt (fun k => up (g k)) (upp (g k) * g1f k) k := (hup (g k)).comp k (hg k)
    have a2 : HasDerivAt (fun k => g (h k)) (g1f (h k) * h1f k) k := (hg (h k)).comp k (hh k)
    have a3 : HasDerivAt (fun k => up (g (h k))) (upp (g (h k)) * (g1f (h k) * h1f k)) k :=
      (hup (g (h k))).comp k a2
    have a4 : HasDerivAt (fun k => fp (h k)) (fpp (h k) * h1f k) k := (hfp (h k)).comp k (hh k)
    exact HasDerivAt.congr_deriv (a1.sub ((a3.const_mul β).mul a4)) (by ring)
  have hE2' : ∀ᶠ k in 𝓝 K, upp (g k) * g1f k - β * (upp (g (h k)) * (g1f (h k) * h1f k) *
      fp (h k) + up (g (h k)) * (fpp (h k) * h1f k)) = 0 := by
    filter_upwards [hE2.eventually_nhds] with k hk
    exact (hD2 k).unique ((hasDerivAt_const k (0 : ℝ)).congr_of_eventuallyEq hk)
  constructor
  · have hd := (hh1.sub (hfp K)).add hg1
    have := hd.unique ((hasDerivAt_const K (0 : ℝ)).congr_of_eventuallyEq hE1')
    linarith
  · -- second derivative of the second identity at `K`
    have b1 : HasDerivAt (fun k => upp (g k)) (u3 * g1f K) K := by
      have : HasDerivAt upp u3 (g K) := by rw [hgK]; exact hupp
      exact this.comp K (hg K)
    have b2 : HasDerivAt (fun k => g (h k)) (g1f K * h1f K) K := by
      have : HasDerivAt g (g1f K) (h K) := by rw [hhK]; exact hg K
      exact this.comp K (hh K)
    have b3 : HasDerivAt (fun k => upp (g (h k))) (u3 * (g1f K * h1f K)) K := by
      have : HasDerivAt upp u3 (g (h K)) := by rw [hhK, hgK]; exact hupp
      exact this.comp K b2
    have b4 : HasDerivAt (fun k => g1f (h k)) (g2 * h1f K) K := by
      have : HasDerivAt g1f g2 (h K) := by rw [hhK]; exact hg1
      exact this.comp K (hh K)
    have b5 : HasDerivAt (fun k => fp (h k)) (fpp K * h1f K) K := by
      have : HasDerivAt fp (fpp K) (h K) := by rw [hhK]; exact hfp K
      exact this.comp K (hh K)
    have b6 : HasDerivAt (fun k => up (g (h k))) (upp C * (g1f K * h1f K)) K := by
      have : HasDerivAt up (upp C) (g (h K)) := by rw [hhK, hgK]; exact hup C
      exact this.comp K b2
    have b7 : HasDerivAt (fun k => fpp (h k)) (f3 * h1f K) K := by
      have : HasDerivAt fpp f3 (h K) := by rw [hhK]; exact hfpp
      exact this.comp K (hh K)
    have hd := (b1.mul hg1).sub ((((b3.mul (b4.mul hh1)).mul b5).add
      (b6.mul (b7.mul hh1))).const_mul β)
    have h0 := hd.unique ((hasDerivAt_const K (0 : ℝ)).congr_of_eventuallyEq hE2')
    simp only [hhK, hgK, Pi.mul_apply] at h0
    linear_combination h0

/-! ### Problem 2.3 -/

/-- Polarisation: symmetric matrices with the same quadratic form are equal. -/
theorem lq_quad_ext {X : Type*} [Fintype X] {M N : Matrix X X ℝ}
    (hM : Mᵀ = M) (hN : Nᵀ = N) (h : ∀ x, x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (N *ᵥ x)) : M = N := by
  classical
  have hq : ∀ x, x ⬝ᵥ ((M - N) *ᵥ x) = 0 := fun x => by
    rw [sub_mulVec, dotProduct_sub, h, sub_self]
  have hD : (M - N)ᵀ = M - N := by rw [transpose_sub, hM, hN]
  have hB : ∀ x y, y ⬝ᵥ ((M - N) *ᵥ x) = 0 := by
    intro x y
    have h1 := Miao.LinearQuadratic.SS.LQProblem.quad_add hD x y
    rw [hq, hq x, hq y] at h1
    linarith
  rw [← sub_eq_zero]
  ext i j
  have := hB (Pi.single j 1) (Pi.single i 1)
  simpa [dotProduct, mulVec, Pi.single_apply] using this

namespace LQModel

variable {X U : Type*} [Fintype X] [Fintype U] [DecidableEq U] (M : LQModel X U)

/-- **Problem 2.3** (HM, p. 116), sufficiency: for the deterministic LQ problem, if `P` and `R`
are symmetric, `R + βBᵀPB` is negative definite and `P` solves (2.19), then
`v(x) = xᵀPx = max_u {g(x, u) + βv(Ax + Bu)}`, attained exactly at `u = −Fx` (2.18): the same
`F` and `P` as in the stochastic problem. -/
theorem problem_2_3_sufficient {P : Matrix X X ℝ} (hP : Pᵀ = P) (hR : M.Rᵀ = M.R)
    (hG : (-(M.lqG P)).PosDef) (hric : M.lqRiccati P = P) (hβ : M.β ≠ 1) (x : X → ℝ) :
    IsGreatest (Set.range fun u => M.lqReturn x u +
        M.β * ((M.A *ᵥ x + M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x + M.B *ᵥ u)))) (x ⬝ᵥ (P *ᵥ x)) ∧
      ∀ u, M.lqReturn x u + M.β * ((M.A *ᵥ x + M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x + M.B *ᵥ u))) =
        x ⬝ᵥ (P *ᵥ x) → u = -(M.lqF P *ᵥ x) := by
  obtain ⟨hstar, hmax⟩ := M.eq_2_18_2_19 hP hR hG hric hβ 0 x
  have hd : M.lqConst P 0 = 0 := by simp [lqConst]
  have hrhs : ∀ u, M.lqRHS P 0 (M.lqConst P 0) x u = M.lqReturn x u +
      M.β * ((M.A *ᵥ x + M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x + M.B *ᵥ u))) := fun u => by
    simp [lqRHS, hd]
  have hv : lqValue P (M.lqConst P 0) x = x ⬝ᵥ (P *ᵥ x) := by simp [lqValue, hd]
  simp only [hrhs, hv] at hstar hmax
  refine ⟨⟨⟨_, hstar⟩, ?_⟩, fun u hu => (hmax u).2 (hu.trans hstar.symm)⟩
  rintro _ ⟨u, rfl⟩
  exact hstar ▸ (hmax u).1

/-- **Problem 2.3** (HM, p. 116), necessity: if `Q`, `R`, `P` are symmetric, `R + βBᵀPB` is
negative definite and `v(x) = xᵀPx` solves the deterministic Bellman equation
`v(x) = max_u {g(x, u) + βv(Ax + Bu)}` for every `x`, then `P` solves the DARE (2.19). -/
theorem problem_2_3_necessary {P : Matrix X X ℝ} (hP : Pᵀ = P)
    (hQ : M.Qᵀ = M.Q) (hR : M.Rᵀ = M.R) (hG : (-(M.lqG P)).PosDef)
    (hbell : ∀ x, IsGreatest (Set.range fun u => M.lqReturn x u +
        M.β * ((M.A *ᵥ x + M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x + M.B *ᵥ u)))) (x ⬝ᵥ (P *ᵥ x))) :
    M.lqRiccati P = P := by
  have hGu : IsUnit (M.lqG P).det := by
    have := (hG.isUnit).neg
    rw [neg_neg] at this
    exact (isUnit_iff_isUnit_det _).1 this
  have hneg : ∀ w : U → ℝ, w ⬝ᵥ (M.lqG P *ᵥ w) ≤ 0 := by
    intro w
    have hpd := (Miao.LinearQuadratic.SS.LQProblem.posDef_iff_real.1 hG).2
    by_cases hw : w = 0
    · subst hw; simp
    · have := hpd hw
      rw [neg_mulVec, dotProduct_neg] at this
      linarith
  refine lq_quad_ext (M.lq_riccati_symm hQ hR hP) hP fun x => ?_
  have hsq := fun u => M.lq_complete_square hP hR hGu x u
  have hval : IsGreatest (Set.range fun u => M.lqReturn x u +
      M.β * ((M.A *ᵥ x + M.B *ᵥ u) ⬝ᵥ (P *ᵥ (M.A *ᵥ x + M.B *ᵥ u))))
      (x ⬝ᵥ (M.lqRiccati P *ᵥ x)) := by
    refine ⟨⟨-(M.lqF P *ᵥ x), ?_⟩, ?_⟩
    · simp only
      rw [hsq, neg_add_cancel, mulVec_zero, dotProduct_zero, add_zero]
    · rintro _ ⟨u, rfl⟩
      simp only
      rw [hsq]
      linarith [hneg (u + M.lqF P *ᵥ x)]
  exact (hval.unique (hbell x))

end LQModel

/-! ### Problem 2.4 -/

/-- **Problem 2.4**, step 3 (HM, p. 117): evaluating the expectational terms with (2.21d): for a
finitely supported shock with `E ε = 0`, every term `L(ε_{t+1})` linear in the shock has
expectation zero, `∑ₖ pₖ L(εₖ) = 0` (the terms carrying `Ω_r ε_{t+1}` in (A.4.1)–(A.4.3)). -/
theorem problem_2_4_expectation {nz K : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ} (hp0 : ∑ k, p k • e k = 0)
    (L : (Fin nz → ℝ) →ₗ[ℝ] V) : ∑ k, p k • L (e k) = 0 := by
  rw [show ∑ k, p k • L (e k) = L (∑ k, p k • e k) by rw [map_sum]; simp only [map_smul], hp0,
    map_zero]

end HM.PerturbationTools

set_option linter.style.longLine false
#print axioms HM.PerturbationTools.IsApproxOrder
#print axioms HM.PerturbationTools.approx_tangent_iff
#print axioms HM.PerturbationTools.approx_error_lagrange
#print axioms HM.PerturbationTools.approx_taylor_order
#print axioms HM.PerturbationTools.slope_implicit
#print axioms HM.PerturbationTools.linear_deviation_tendsto
#print axioms HM.PerturbationTools.linear_level_tendsto
#print axioms HM.PerturbationTools.ramseyJac
#print axioms HM.PerturbationTools.ramseyDelta
#print axioms HM.PerturbationTools.ramseyDnext
#print axioms HM.PerturbationTools.ramseyDnow
#print axioms HM.PerturbationTools.eq_2_6_partials
#print axioms HM.PerturbationTools.eq_2_6
#print axioms HM.PerturbationTools.ramsey_det
#print axioms HM.PerturbationTools.ramsey_trace
#print axioms HM.PerturbationTools.ramsey_charpoly
#print axioms HM.PerturbationTools.ramsey_delta_gt
#print axioms HM.PerturbationTools.ramseyPhi
#print axioms HM.PerturbationTools.ramsey_phi_iff
#print axioms HM.PerturbationTools.ramsey_phi_min
#print axioms HM.PerturbationTools.ramsey_lammin_gt_one
#print axioms HM.PerturbationTools.ramseyLam1
#print axioms HM.PerturbationTools.ramseyLam2
#print axioms HM.PerturbationTools.ramsey_eigenvalues
#print axioms HM.PerturbationTools.ramsey_root_cases
#print axioms HM.PerturbationTools.ramsey_eigenvector
#print axioms HM.PerturbationTools.ramsey_schur
#print axioms HM.PerturbationTools.mulVec2_apply
#print axioms HM.PerturbationTools.mat2_mulVec_zero
#print axioms HM.PerturbationTools.mat2_mulVec_one
#print axioms HM.PerturbationTools.eq_2_7
#print axioms HM.PerturbationTools.schur_unstable_diverges
#print axioms HM.PerturbationTools.eq_2_8a
#print axioms HM.PerturbationTools.eq_2_9a
#print axioms HM.PerturbationTools.eq_2_9b
#print axioms HM.PerturbationTools.ramsey_policy_linear
#print axioms HM.PerturbationTools.ramsey_first_order_system
#print axioms HM.PerturbationTools.eq_2_11
#print axioms HM.PerturbationTools.eq_2_11_stable_root
#print axioms HM.PerturbationTools.LQModel
#print axioms HM.PerturbationTools.LQModel.mk
#print axioms HM.PerturbationTools.LQModel.A
#print axioms HM.PerturbationTools.LQModel.B
#print axioms HM.PerturbationTools.LQModel.Q
#print axioms HM.PerturbationTools.LQModel.R
#print axioms HM.PerturbationTools.LQModel.S
#print axioms HM.PerturbationTools.LQModel.β
#print axioms HM.PerturbationTools.LQModel.lqReturn
#print axioms HM.PerturbationTools.LQModel.toLS
#print axioms HM.PerturbationTools.LQModel.lqG
#print axioms HM.PerturbationTools.LQModel.lqD
#print axioms HM.PerturbationTools.LQModel.lqF
#print axioms HM.PerturbationTools.LQModel.lqRiccati
#print axioms HM.PerturbationTools.LQModel.lqConst
#print axioms HM.PerturbationTools.LQModel.lqRHS
#print axioms HM.PerturbationTools.LQModel.eq_2_14
#print axioms HM.PerturbationTools.LQModel.lq_concave_needs
#print axioms HM.PerturbationTools.LQModel.lq_concave_not_sufficient
#print axioms HM.PerturbationTools.LQShock
#print axioms HM.PerturbationTools.LQShock.mk
#print axioms HM.PerturbationTools.LQShock.prob
#print axioms HM.PerturbationTools.LQShock.int1
#print axioms HM.PerturbationTools.LQShock.int2
#print axioms HM.PerturbationTools.LQShock.mean
#print axioms HM.PerturbationTools.LQShock.cov
#print axioms HM.PerturbationTools.lqShock_zero
#print axioms HM.PerturbationTools.lq_quad_expand
#print axioms HM.PerturbationTools.eq_A_3_trace
#print axioms HM.PerturbationTools.LQModel.lqValue
#print axioms HM.PerturbationTools.LQModel.eq_2_17
#print axioms HM.PerturbationTools.LQModel.eq_A_3_2
#print axioms HM.PerturbationTools.LQModel.lq_rhs_quadratic
#print axioms HM.PerturbationTools.LQModel.lq_rhs_line
#print axioms HM.PerturbationTools.LQModel.lq_rhs_deriv
#print axioms HM.PerturbationTools.LQModel.eq_2_18
#print axioms HM.PerturbationTools.LQModel.lq_riccati_eq_T
#print axioms HM.PerturbationTools.LQModel.lq_F_eq
#print axioms HM.PerturbationTools.LQModel.lq_complete_square
#print axioms HM.PerturbationTools.LQModel.eq_A_3_4
#print axioms HM.PerturbationTools.LQModel.eq_2_18_2_19
#print axioms HM.PerturbationTools.LQModel.eq_2_15
#print axioms HM.PerturbationTools.LQModel.eq_2_19_d
#print axioms HM.PerturbationTools.LQModel.lq_closed_loop
#print axioms HM.PerturbationTools.LQModel.lq_riccati_iter_fixed
#print axioms HM.PerturbationTools.LQModel.lq_inv_neg
#print axioms HM.PerturbationTools.LQModel.toLSneg
#print axioms HM.PerturbationTools.LQModel.lq_riccati_eq_neg
#print axioms HM.PerturbationTools.LQModel.lq_riccati_symm
#print axioms HM.PerturbationTools.LQModel.lq_riccati_iteration_converges
#print axioms HM.PerturbationTools.LQModel.lq_certainty_equivalence
#print axioms HM.PerturbationTools.LQModel.eq_A_3_printed_false
#print axioms HM.PerturbationTools.bmResid
#print axioms HM.PerturbationTools.CanonState
#print axioms HM.PerturbationTools.CanonArg
#print axioms HM.PerturbationTools.CanonicalModel
#print axioms HM.PerturbationTools.CanonicalModel.mk
#print axioms HM.PerturbationTools.CanonicalModel.g
#print axioms HM.PerturbationTools.CanonicalModel.R
#print axioms HM.PerturbationTools.CanonicalModel.Om
#print axioms HM.PerturbationTools.bmCanonical
#print axioms HM.PerturbationTools.eq_2_20_stationary
#print axioms HM.PerturbationTools.IsCanonShock
#print axioms HM.PerturbationTools.IsCanonShock.mk
#print axioms HM.PerturbationTools.IsCanonShock.nonneg
#print axioms HM.PerturbationTools.IsCanonShock.sum_one
#print axioms HM.PerturbationTools.IsCanonShock.mean_zero
#print axioms HM.PerturbationTools.IsCanonShock.cov_id
#print axioms HM.PerturbationTools.isCanonShock_pm
#print axioms HM.PerturbationTools.CanonicalModel.canonNext
#print axioms HM.PerturbationTools.CanonicalModel.canonComposite
#print axioms HM.PerturbationTools.CanonicalModel.canonResidual
#print axioms HM.PerturbationTools.CanonicalModel.IsCanonSolution
#print axioms HM.PerturbationTools.CanonicalModel.eq_2_24
#print axioms HM.PerturbationTools.CanonicalModel.canon_solution_example
#print axioms HM.PerturbationTools.canon_prod2
#print axioms HM.PerturbationTools.canon_prod3
#print axioms HM.PerturbationTools.eq_2_21_cov
#print axioms HM.PerturbationTools.omega_sqrt
#print axioms HM.PerturbationTools.omega_spectral
#print axioms HM.PerturbationTools.eq_2_21e
#print axioms HM.PerturbationTools.eq_2_22b
#print axioms HM.PerturbationTools.eq_2_22_S_zero
#print axioms HM.PerturbationTools.canon_third_moment_symm
#print axioms HM.PerturbationTools.eq_2_22_third_moments_zero
#print axioms HM.PerturbationTools.eq_2_22_product_false
#print axioms HM.PerturbationTools.canon_var_orbit
#print axioms HM.PerturbationTools.canon_var_stable_iff
#print axioms HM.PerturbationTools.canon_var_lyapunov
#print axioms HM.PerturbationTools.crPd
#print axioms HM.PerturbationTools.cr_clm_apply
#print axioms HM.PerturbationTools.cr_fderiv_component
#print axioms HM.PerturbationTools.eq_2_27
#print axioms HM.PerturbationTools.cr_contDiff_pd
#print axioms HM.PerturbationTools.cr_pd_sum_mul
#print axioms HM.PerturbationTools.cr_pd_sum2_mul3
#print axioms HM.PerturbationTools.eq_2_27_fun
#print axioms HM.PerturbationTools.eq_2_28
#print axioms HM.PerturbationTools.cr_pd_add
#print axioms HM.PerturbationTools.eq_2_29a
#print axioms HM.PerturbationTools.cr_pd2_eq
#print axioms HM.PerturbationTools.young_two
#print axioms HM.PerturbationTools.young_three
#print axioms HM.PerturbationTools.crJac
#print axioms HM.PerturbationTools.crHess
#print axioms HM.PerturbationTools.crThird
#print axioms HM.PerturbationTools.crHessTilde
#print axioms HM.PerturbationTools.crTildeOf
#print axioms HM.PerturbationTools.crJacTilde
#print axioms HM.PerturbationTools.eq_2_36
#print axioms HM.PerturbationTools.eq_2_37
#print axioms HM.PerturbationTools.cr_entry_IAH
#print axioms HM.PerturbationTools.cr_entry_BI
#print axioms HM.PerturbationTools.cr_entry_IAB
#print axioms HM.PerturbationTools.cr_entry_ITH
#print axioms HM.PerturbationTools.cr_entry_IAI
#print axioms HM.PerturbationTools.cr_entry_ITI
#print axioms HM.PerturbationTools.cr_entry_BII
#print axioms HM.PerturbationTools.eq_2_34
#print axioms HM.PerturbationTools.eq_2_35
#print axioms HM.PerturbationTools.cr_sum3_rev
#print axioms HM.PerturbationTools.eq_2_38_entry
#print axioms HM.PerturbationTools.crJacW
#print axioms HM.PerturbationTools.crSig
#print axioms HM.PerturbationTools.crSigSig
#print axioms HM.PerturbationTools.crSigW
#print axioms HM.PerturbationTools.crSigSigW
#print axioms HM.PerturbationTools.eq_2_38
#print axioms HM.PerturbationTools.CanonicalModel.ceLinear
#print axioms HM.PerturbationTools.CanonicalModel.ce_linear_at_zero
#print axioms HM.PerturbationTools.CanonicalModel.ceSigmaDir
#print axioms HM.PerturbationTools.CanonicalModel.ce_hasDerivAt_curve
#print axioms HM.PerturbationTools.CanonicalModel.ce_sigma_system_E
#print axioms HM.PerturbationTools.CanonicalModel.ce_sigma_dir_avg
#print axioms HM.PerturbationTools.CanonicalModel.ce_sigma_system
#print axioms HM.PerturbationTools.CanonicalModel.eq_2_32a
#print axioms HM.PerturbationTools.CanonicalModel.ce_footnote14_split
#print axioms HM.PerturbationTools.CanonicalModel.ce_footnote14_singular
#print axioms HM.PerturbationTools.CanonicalModel.ce_sigma_not_forced
#print axioms HM.PerturbationTools.CanonicalModel.ceDirDeriv
#print axioms HM.PerturbationTools.CanonicalModel.ce_hasDerivAt_line
#print axioms HM.PerturbationTools.CanonicalModel.ce_dir_zero
#print axioms HM.PerturbationTools.CanonicalModel.ce_avg_second
#print axioms HM.PerturbationTools.CanonicalModel.ce_sigma_w_system
#print axioms HM.PerturbationTools.CanonicalModel.eq_2_32b
#print axioms HM.PerturbationTools.CanonicalModel.eq_2_32c_of_system
#print axioms HM.PerturbationTools.centralDiff
#print axioms HM.PerturbationTools.central_diff_error
#print axioms HM.PerturbationTools.central_diff_bound
#print axioms HM.PerturbationTools.f2_40
#print axioms HM.PerturbationTools.ADVal
#print axioms HM.PerturbationTools.adAdd
#print axioms HM.PerturbationTools.adSub
#print axioms HM.PerturbationTools.adMul
#print axioms HM.PerturbationTools.adPow
#print axioms HM.PerturbationTools.adOf
#print axioms HM.PerturbationTools.ad_var
#print axioms HM.PerturbationTools.ad_const
#print axioms HM.PerturbationTools.ad_add
#print axioms HM.PerturbationTools.ad_sub
#print axioms HM.PerturbationTools.ad_mul
#print axioms HM.PerturbationTools.ad_pow
#print axioms HM.PerturbationTools.ad_pow_printed_false
#print axioms HM.PerturbationTools.eq_2_40_partials
#print axioms HM.PerturbationTools.table_2_1
#print axioms HM.PerturbationTools.table_2_1_exact
#print axioms HM.PerturbationTools.problem_2_1_steady_state
#print axioms HM.PerturbationTools.problem_2_1_jacobian
#print axioms HM.PerturbationTools.problem_2_1_Kbar
#print axioms HM.PerturbationTools.problem_2_1_fixed
#print axioms HM.PerturbationTools.problem_2_1_stuck
#print axioms HM.PerturbationTools.problem_2_2
#print axioms HM.PerturbationTools.lq_quad_ext
#print axioms HM.PerturbationTools.LQModel.problem_2_3_sufficient
#print axioms HM.PerturbationTools.LQModel.problem_2_3_necessary
#print axioms HM.PerturbationTools.problem_2_4_expectation
