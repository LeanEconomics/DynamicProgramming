import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Mul
import LinearQuadratic.SSSpectralRadius
import LinearQuadratic.LSFiniteHorizon
import LinearQuadratic.LSHall
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Quadratic adjustment costs: Euler equation and transversality with unbounded returns

Ljungqvist and Sargent (LS), §7.2, pp. 226–230: the firm's problem (7.2.1)–(7.2.8), the
planning problem (7.2.11)–(7.2.16) and the monopoly of Exercise 7.4 all choose a real path
`y_0, y_1, …` (with `y_0` given) to maximise `∑ βᵗ R_t`, where

`R_t = f_t(y_t) − (d/2)(y_{t+1} − y_t)²`

for concave period functions `f_t` (linear for the price-taking firm, `A₀Y − A₁Y²/2` for the
planner, `A₀Y − A₁Y²` for the monopolist). The returns are unbounded, so the bounded-returns
theory of LS Chapter 3 does not apply. This module proves the Euler-equation route the text
takes ("solving the Bellman equation … automatically incorporates both (7.2.7) and (7.2.8)").

* `qa_step`, `qa_bound`: with a supergradient `p_t` of `f_t` at `y*_t` and the **Euler
  equation** `−d(y*_{t+1} − y*_t) + β g_{t+1} = 0`, where `g_t = p_t + d(y*_{t+1} − y*_t)` is the
  shadow value `v_y` of the Benveniste–Scheinkman formula, every path from the same `y_0`
  satisfies the finite-horizon bound
  `∑_{t<T} βᵗR_t(y) + βᵀg_Ty_T ≤ ∑_{t<T} βᵗR_t(y*) + βᵀg_Ty*_T`.
* `qa_tvc`: if `βᵗg_t² → 0` and `βᵗy_t² → 0` then `βᵗy_tg_t → 0` (the transversality condition
  (7.2.8)).
* `qa_sufficient`: Euler equation plus these growth conditions make `y*` optimal, in the
  catching-up sense and in value, against every path with `βᵗy_t² → 0` (the admissible class,
  as in LS Chapter 5, where paths satisfy `∑βᵗx_t'x_t < ∞`).
* `qa_euler_necessary`: conversely, an optimal admissible path satisfies the Euler equation
  (perturbing one date).
* Polynomially bounded sequences (`PolyBounded`) are closed under the operations the examples
  need, are discounted-summable and satisfy `βᵗz_t² → 0` (`qa_pb_summable`,
  `qa_pb_sq_tendsto`, `qa_pb_rec`).
* `qa_bellman`: for a Markov policy whose paths are optimal from every state, the value of the
  policy satisfies the **Bellman equation** and the policy attains its maximum. The exogenous
  state (the aggregate `Y` of the price-taking firm) follows `z' = Γ(z)`.
-/

namespace LS.RecursiveEquilibriumI

open Filter Topology

/-- The period-`t` return `R_t = f_t(y_t) − (d/2)(y_{t+1} − y_t)²` along a path `y`. -/
noncomputable def qaR (f : ℕ → ℝ → ℝ) (d : ℝ) (y : ℕ → ℝ) (t : ℕ) : ℝ :=
  f t (y t) - d / 2 * (y (t + 1) - y t) ^ 2

/-- The discounted value of the first `T` periods, `∑_{t<T} βᵗR_t`. -/
noncomputable def qaPartial (f : ℕ → ℝ → ℝ) (d β : ℝ) (y : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, β ^ t * qaR f d y t

/-- The shadow value `g_t = p_t + d(y_{t+1} − y_t)` along `y` (the Benveniste–Scheinkman
derivative `v_y` of LS p. 227, with `p_t` the marginal value of `y_t` in `f_t`). -/
noncomputable def qaShadow (p : ℕ → ℝ) (d : ℝ) (y : ℕ → ℝ) (t : ℕ) : ℝ :=
  p t + d * (y (t + 1) - y t)

/-- The Euler equation (7.2.6)/(7.2.7): `−d(y_{t+1} − y_t) + βg_{t+1} = 0` for every `t`. -/
def qaEuler (p : ℕ → ℝ) (d β : ℝ) (y : ℕ → ℝ) : Prop :=
  ∀ t, -d * (y (t + 1) - y t) + β * qaShadow p d y (t + 1) = 0

/-- An admissible path from `y₀`: it starts at `y₀` and `βᵗy_t² → 0`. -/
def qaAdmissible (β y0 : ℝ) (y : ℕ → ℝ) : Prop :=
  y 0 = y0 ∧ Tendsto (fun t => β ^ t * y t ^ 2) atTop (𝓝 0)

/-- Optimality of `y*`: every admissible path from `y*_0` with summable discounted returns has
value at most that of `y*`. -/
def qaOptimal (f : ℕ → ℝ → ℝ) (d β : ℝ) (ys : ℕ → ℝ) : Prop :=
  ∀ y, qaAdmissible β (ys 0) y → Summable (fun t => β ^ t * qaR f d y t) →
    ∑' t, β ^ t * qaR f d y t ≤ ∑' t, β ^ t * qaR f d ys t

/-- One period of the comparison: with a supergradient `p_t` of `f_t` at `y*_t` and `d ≥ 0`,
`R_t(y) ≤ R_t(y*) + g_t(y_t − y*_t) − d(y*_{t+1} − y*_t)(y_{t+1} − y*_{t+1})`. -/
theorem qa_step {f : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {d : ℝ} (hd : 0 ≤ d) {ys : ℕ → ℝ} (t : ℕ)
    (hsup : ∀ a, f t a ≤ f t (ys t) + p t * (a - ys t)) (y : ℕ → ℝ) :
    qaR f d y t ≤ qaR f d ys t + qaShadow p d ys t * (y t - ys t) -
      d * (ys (t + 1) - ys t) * (y (t + 1) - ys (t + 1)) := by
  have h1 := hsup (y t)
  have h2 := mul_nonneg hd (sq_nonneg ((y (t + 1) - y t) - (ys (t + 1) - ys t)))
  simp only [qaR, qaShadow]
  nlinarith

/-- The finite-horizon bound from supergradients and the Euler equation: for every path `y`
with `y_0 = y*_0`,
`∑_{t<T} βᵗR_t(y) + βᵀg_Ty_T ≤ ∑_{t<T} βᵗR_t(y*) + βᵀg_Ty*_T`. -/
theorem qa_bound {f : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {d β : ℝ} (hd : 0 ≤ d) (hβ : 0 ≤ β)
    {ys : ℕ → ℝ} (hsup : ∀ t a, f t a ≤ f t (ys t) + p t * (a - ys t))
    (heuler : qaEuler p d β ys) {y : ℕ → ℝ} (h0 : y 0 = ys 0) (T : ℕ) :
    qaPartial f d β y T + β ^ T * qaShadow p d ys T * y T ≤
      qaPartial f d β ys T + β ^ T * qaShadow p d ys T * ys T := by
  induction T with
  | zero => simp [qaPartial, h0]
  | succ T ih =>
    have hs := mul_le_mul_of_nonneg_left (qa_step hd T (hsup T) y) (pow_nonneg hβ T)
    have he : d * (ys (T + 1) - ys T) = β * qaShadow p d ys (T + 1) := by
      have := heuler T
      linarith
    have e2 : β ^ T * (d * (ys (T + 1) - ys T) * (y (T + 1) - ys (T + 1))) =
        β ^ (T + 1) * qaShadow p d ys (T + 1) * (y (T + 1) - ys (T + 1)) := by
      rw [he, pow_succ]; ring
    simp only [qaPartial, Finset.sum_range_succ] at ih ⊢
    have e3 : β ^ T * (qaR f d ys T + qaShadow p d ys T * (y T - ys T) -
        d * (ys (T + 1) - ys T) * (y (T + 1) - ys (T + 1))) = β ^ T * qaR f d ys T +
        β ^ T * qaShadow p d ys T * y T - β ^ T * qaShadow p d ys T * ys T -
        β ^ (T + 1) * qaShadow p d ys (T + 1) * (y (T + 1) - ys (T + 1)) := by
      rw [← e2]; ring
    rw [e3] at hs
    nlinarith

/-- LS, (7.2.8), p. 227: the transversality condition. If `βᵗg_t² → 0` and `βᵗy_t² → 0`
(`β ≥ 0`), then `βᵗy_tg_t → 0`. -/
theorem qa_tvc {β : ℝ} (hβ : 0 ≤ β) {g y : ℕ → ℝ}
    (hg : Tendsto (fun t => β ^ t * g t ^ 2) atTop (𝓝 0))
    (hy : Tendsto (fun t => β ^ t * y t ^ 2) atTop (𝓝 0)) :
    Tendsto (fun t => β ^ t * g t * y t) atTop (𝓝 0) := by
  have hsum : Tendsto (fun t => (β ^ t * g t ^ 2 + β ^ t * y t ^ 2) / 2) atTop (𝓝 0) := by
    simpa using (hg.add hy).div_const 2
  refine squeeze_zero_norm (fun t => ?_) hsum
  rw [Real.norm_eq_abs, abs_le]
  have hb := pow_nonneg hβ t
  constructor
  · nlinarith [mul_nonneg hb (sq_nonneg (g t + y t))]
  · nlinarith [mul_nonneg hb (sq_nonneg (g t - y t))]

/-- **Euler equation and transversality are sufficient** (LS pp. 227–230, for unbounded
quadratic returns): with supergradients `p_t`, the Euler equation, `βᵗg_t² → 0` and
`βᵗy*_t² → 0`, the transversality condition `βᵗg_ty*_t → 0` holds, `y*` is catching-up optimal
against every admissible path, and it is optimal in value when its returns are summable. -/
theorem qa_sufficient {f : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {d β : ℝ} (hd : 0 ≤ d) (hβ : 0 ≤ β)
    {ys : ℕ → ℝ} (hsup : ∀ t a, f t a ≤ f t (ys t) + p t * (a - ys t))
    (heuler : qaEuler p d β ys)
    (hg : Tendsto (fun t => β ^ t * qaShadow p d ys t ^ 2) atTop (𝓝 0))
    (hys : Tendsto (fun t => β ^ t * ys t ^ 2) atTop (𝓝 0)) :
    Tendsto (fun t => β ^ t * qaShadow p d ys t * ys t) atTop (𝓝 0) ∧
      (∀ y, qaAdmissible β (ys 0) y → ∀ ε > 0, ∀ᶠ T in atTop,
        qaPartial f d β y T ≤ qaPartial f d β ys T + ε) ∧
      (Summable (fun t => β ^ t * qaR f d ys t) → qaOptimal f d β ys) := by
  have htvc := qa_tvc hβ hg hys
  have hdiff : ∀ y, qaAdmissible β (ys 0) y → Tendsto (fun T => β ^ T * qaShadow p d ys T * ys T -
      β ^ T * qaShadow p d ys T * y T) atTop (𝓝 0) := fun y hy => by
    simpa using htvc.sub (qa_tvc hβ hg hy.2)
  have hb : ∀ y, qaAdmissible β (ys 0) y → ∀ T, qaPartial f d β y T ≤ qaPartial f d β ys T +
      (β ^ T * qaShadow p d ys T * ys T - β ^ T * qaShadow p d ys T * y T) := fun y hy T => by
    have := qa_bound hd hβ hsup heuler hy.1 T
    linarith
  refine ⟨htvc, fun y hy ε hε => ?_, fun hS y hy hSy => ?_⟩
  · filter_upwards [(tendsto_order.1 (hdiff y hy)).2 ε hε] with T hT
    linarith [hb y hy T]
  · have h1 : Tendsto (qaPartial f d β y) atTop (𝓝 (∑' t, β ^ t * qaR f d y t)) :=
      hSy.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun T => qaPartial f d β ys T + (β ^ T * qaShadow p d ys T * ys T -
        β ^ T * qaShadow p d ys T * y T)) atTop (𝓝 (∑' t, β ^ t * qaR f d ys t + 0)) :=
      hS.hasSum.tendsto_sum_nat.add (hdiff y hy)
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 (hb y hy)

/-- **The Euler equation is necessary** (LS (7.2.6), p. 227): if `f_t` has derivative `p_t` at
`y*_t`, `β > 0`, and the admissible path `y*` with summable returns is optimal, then it
satisfies the Euler equation. -/
theorem qa_euler_necessary {f : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {d β : ℝ} (hβ : 0 < β) {ys : ℕ → ℝ}
    (hderiv : ∀ t, HasDerivAt (f t) (p t) (ys t))
    (hys : Tendsto (fun t => β ^ t * ys t ^ 2) atTop (𝓝 0))
    (hS : Summable (fun t => β ^ t * qaR f d ys t)) (hopt : qaOptimal f d β ys) :
    qaEuler p d β ys := by
  intro t
  set b0 := ys (t + 1) - ys t
  set b1 := ys (t + 2) - ys (t + 1)
  let φ : ℝ → ℝ := fun ε => β ^ t * (-(d / 2) * (b0 + ε) ^ 2 + d / 2 * b0 ^ 2) +
    β ^ (t + 1) * (f (t + 1) (ys (t + 1) + ε) - f (t + 1) (ys (t + 1)) -
      d / 2 * (b1 - ε) ^ 2 + d / 2 * b1 ^ 2)
  have hle : ∀ ε, φ ε ≤ 0 := by
    intro ε
    set u := Function.update ys (t + 1) (ys (t + 1) + ε)
    let D : ℕ → ℝ := fun s => β ^ s * qaR f d u s - β ^ s * qaR f d ys s
    have hu1 : u (t + 1) = ys (t + 1) + ε := Function.update_self _ _ _
    have hune : ∀ s, s ≠ t + 1 → u s = ys s := fun s hs => Function.update_of_ne hs _ _
    have hD0 : ∀ s ∉ ({t, t + 1} : Finset ℕ), D s = 0 := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      simp only [D, qaR, hune s hs.2, hune (s + 1) (by omega), sub_self]
    have hDs : Summable D := summable_of_ne_finset_zero hD0
    have hDsum : ∑' s, D s = φ ε := by
      rw [tsum_eq_sum hD0, Finset.sum_pair (by omega)]
      simp only [D, qaR, hu1, hune t (by omega), hune (t + 2) (by omega), φ, b0, b1]
      ring
    have hSu : Summable (fun s => β ^ s * qaR f d u s) := by
      convert hS.add hDs using 1
      funext s; simp [D]
    have hadm : qaAdmissible β (ys 0) u := by
      refine ⟨hune 0 (by omega), hys.congr' ?_⟩
      filter_upwards [eventually_gt_atTop (t + 1)] with s hs
      rw [hune s (by omega)]
    have h := hopt u hadm hSu
    have htot : ∑' s, β ^ s * qaR f d u s = ∑' s, β ^ s * qaR f d ys s + ∑' s, D s := by
      rw [← hS.tsum_add hDs]
      congr 1; funext s; simp [D]
    linarith
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hmax : IsLocalMax φ 0 := Filter.Eventually.of_forall fun ε => by rw [hφ0]; exact hle ε
  have hd1 : HasDerivAt (fun ε : ℝ => (b0 + ε) ^ 2) (2 * b0) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_add b0).fun_pow 2 using 1
    norm_num
  have hd2 : HasDerivAt (fun ε : ℝ => (b1 - ε) ^ 2) (-(2 * b1)) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_sub b1).fun_pow 2 using 1
    norm_num
  have hd3 : HasDerivAt (fun ε : ℝ => f (t + 1) (ys (t + 1) + ε)) (p (t + 1)) 0 := by
    have h1 : HasDerivAt (f (t + 1)) (p (t + 1)) (ys (t + 1) + 0) := by
      rw [add_zero]; exact hderiv (t + 1)
    exact h1.comp_const_add (ys (t + 1)) 0
  have hφd : HasDerivAt φ (β ^ t * (-(d / 2) * (2 * b0)) +
      β ^ (t + 1) * (p (t + 1) - d / 2 * (-(2 * b1)))) 0 :=
    ((((hd1.const_mul (-(d / 2))).add_const _).const_mul _).add
      (((((hd3.sub_const _).sub (hd2.const_mul (d / 2))).add_const _)).const_mul _))
  have h0 := hmax.hasDerivAt_eq_zero hφd
  have hbt : 0 < β ^ t := pow_pos hβ t
  have key : β ^ t * (-d * b0 + β * qaShadow p d ys (t + 1)) = 0 := by
    have : qaShadow p d ys (t + 1) = p (t + 1) + d * b1 := by
      simp only [qaShadow, b1]
    rw [this, pow_succ] at *
    linarith
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h hbt.ne'
  · exact h

/-- A sequence is polynomially bounded: `|z_t| ≤ C(t + 1)^m` for some `C`, `m`. -/
def PolyBounded (z : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ m : ℕ, ∀ t, |z t| ≤ C * ((t : ℝ) + 1) ^ m

theorem qa_pb_C_nonneg {z : ℕ → ℝ} {C : ℝ} {m : ℕ} (h : ∀ t, |z t| ≤ C * ((t : ℝ) + 1) ^ m) :
    0 ≤ C := by
  have := h 0
  simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at this
  exact (abs_nonneg _).trans this

theorem qa_one_le_pow (t m : ℕ) : 1 ≤ ((t : ℝ) + 1) ^ m :=
  one_le_pow₀ (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])

theorem qa_pow_le_pow (t : ℕ) {m n : ℕ} (h : m ≤ n) : ((t : ℝ) + 1) ^ m ≤ ((t : ℝ) + 1) ^ n :=
  pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]) h

theorem qa_pb_const (c : ℝ) : PolyBounded fun _ => c :=
  ⟨|c|, 0, fun t => by simp⟩

theorem qa_pb_add {z w : ℕ → ℝ} (hz : PolyBounded z) (hw : PolyBounded w) :
    PolyBounded fun t => z t + w t := by
  obtain ⟨C, m, hC⟩ := hz
  obtain ⟨D, n, hD⟩ := hw
  refine ⟨C + D, m + n, fun t => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (qa_pow_le_pow t (Nat.le_add_right m n))
    (qa_pb_C_nonneg hC)
  have h2 := mul_le_mul_of_nonneg_left (qa_pow_le_pow t (Nat.le_add_left n m))
    (qa_pb_C_nonneg hD)
  calc |z t + w t| ≤ |z t| + |w t| := abs_add_le _ _
    _ ≤ _ := by nlinarith [hC t, hD t]

theorem qa_pb_neg {z : ℕ → ℝ} (hz : PolyBounded z) : PolyBounded fun t => -z t := by
  obtain ⟨C, m, hC⟩ := hz
  exact ⟨C, m, fun t => by rw [abs_neg]; exact hC t⟩

theorem qa_pb_sub {z w : ℕ → ℝ} (hz : PolyBounded z) (hw : PolyBounded w) :
    PolyBounded fun t => z t - w t := by
  simpa [sub_eq_add_neg] using qa_pb_add hz (qa_pb_neg hw)

theorem qa_pb_mul {z w : ℕ → ℝ} (hz : PolyBounded z) (hw : PolyBounded w) :
    PolyBounded fun t => z t * w t := by
  obtain ⟨C, m, hC⟩ := hz
  obtain ⟨D, n, hD⟩ := hw
  refine ⟨C * D, m + n, fun t => ?_⟩
  rw [abs_mul, pow_add]
  have := mul_le_mul (hC t) (hD t) (abs_nonneg _)
    (mul_nonneg (qa_pb_C_nonneg hC) (pow_nonneg (by positivity) _))
  linarith

/-- A sequence with `|z_{t+1}| ≤ |z_t| + |w_t|` and `w` polynomially bounded is polynomially
bounded. -/
theorem qa_pb_rec {z w : ℕ → ℝ} (hw : PolyBounded w) (hz : ∀ t, |z (t + 1)| ≤ |z t| + |w t|) :
    PolyBounded z := by
  obtain ⟨D, m, hD⟩ := hw
  have hD0 := qa_pb_C_nonneg hD
  refine ⟨|z 0| + D, m + 1, fun t => ?_⟩
  induction t with
  | zero => simpa using hD0
  | succ t ih =>
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hp := pow_nonneg (by linarith : (0 : ℝ) ≤ (t : ℝ) + 1) m
    have hgrow : ((t : ℝ) + 1) ^ (m + 1) + ((t : ℝ) + 1) ^ m ≤
        (((t + 1 : ℕ) : ℝ) + 1) ^ (m + 1) := by
      push_cast
      have : ((t : ℝ) + 1) ^ m ≤ ((t : ℝ) + 1 + 1) ^ m :=
        pow_le_pow_left₀ (by linarith) (by linarith) m
      rw [pow_succ, pow_succ]
      nlinarith
    have h1 := hz t
    have h2 := hD t
    have hA : 0 ≤ |z 0| + D := add_nonneg (abs_nonneg _) hD0
    calc |z (t + 1)| ≤ (|z 0| + D) * ((t : ℝ) + 1) ^ (m + 1) + D * ((t : ℝ) + 1) ^ m := by
          linarith
      _ ≤ (|z 0| + D) * (((t : ℝ) + 1) ^ (m + 1) + ((t : ℝ) + 1) ^ m) := by
          nlinarith [abs_nonneg (z 0)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hgrow hA

/-- `(t + 1)^m ≤ 2^m(t^m + 1)`. -/
theorem qa_succ_pow_le (t m : ℕ) : ((t : ℝ) + 1) ^ m ≤ 2 ^ m * ((t : ℝ) ^ m + 1) := by
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rcases le_total (1 : ℝ) t with h | h
  · calc ((t : ℝ) + 1) ^ m ≤ (2 * (t : ℝ)) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = 2 ^ m * (t : ℝ) ^ m := mul_pow _ _ _
      _ ≤ _ := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m]
  · calc ((t : ℝ) + 1) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ _ := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m, pow_nonneg ht m]

/-- The weights `βᵗ(t + 1)^m` are summable for `0 ≤ β < 1`. -/
theorem qa_weight_summable {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (m : ℕ) :
    Summable fun t : ℕ => β ^ t * ((t : ℝ) + 1) ^ m := by
  have hn : ‖β‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hβ0]
  have hs : Summable fun t : ℕ => 2 ^ m * ((t : ℝ) ^ m * β ^ t + β ^ t) :=
    ((summable_pow_mul_geometric_of_norm_lt_one m hn).add
      (summable_geometric_of_lt_one hβ0 hβ1)).mul_left _
  refine Summable.of_nonneg_of_le (fun t => by positivity) (fun t => ?_) hs
  have := mul_le_mul_of_nonneg_left (qa_succ_pow_le t m) (pow_nonneg hβ0 t)
  nlinarith [pow_nonneg hβ0 t]

/-- Discounted sums of polynomially bounded sequences converge for `0 ≤ β < 1`. -/
theorem qa_pb_summable {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {z : ℕ → ℝ} (hz : PolyBounded z) :
    Summable fun t => β ^ t * z t := by
  obtain ⟨C, m, hC⟩ := hz
  refine Summable.of_norm_bounded ((qa_weight_summable hβ0 hβ1 m).mul_left C) (fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
  have := mul_le_mul_of_nonneg_left (hC t) (pow_nonneg hβ0 t)
  linarith

/-- For a polynomially bounded sequence and `0 ≤ β < 1`, `βᵗz_t² → 0`. -/
theorem qa_pb_sq_tendsto {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {z : ℕ → ℝ} (hz : PolyBounded z) :
    Tendsto (fun t => β ^ t * z t ^ 2) atTop (𝓝 0) := by
  have := (qa_pb_summable hβ0 hβ1 (qa_pb_mul hz hz)).tendsto_atTop_zero
  simpa [sq] using this

/-- Shifting a polynomially bounded sequence keeps it polynomially bounded. -/
theorem qa_pb_shift {z : ℕ → ℝ} (hz : PolyBounded z) : PolyBounded fun t => z (t + 1) := by
  obtain ⟨C, m, hC⟩ := hz
  refine ⟨C * 2 ^ m, m, fun t => ?_⟩
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h1 : (((t + 1 : ℕ) : ℝ) + 1) ^ m ≤ 2 ^ m * ((t : ℝ) + 1) ^ m := by
    rw [← mul_pow]; push_cast
    exact pow_le_pow_left₀ (by linarith) (by linarith) m
  have := hC (t + 1)
  have := mul_le_mul_of_nonneg_left h1 (qa_pb_C_nonneg hC)
  nlinarith

/-- The returns of a polynomially bounded path with polynomially bounded `f_t(y_t)` are
polynomially bounded. -/
theorem qa_pb_qaR {f : ℕ → ℝ → ℝ} {d : ℝ} {y : ℕ → ℝ} (hf : PolyBounded fun t => f t (y t))
    (hy : PolyBounded y) : PolyBounded (qaR f d y) := by
  have h := qa_pb_sub (qa_pb_shift hy) hy
  exact qa_pb_sub hf (qa_pb_mul (qa_pb_const (d / 2)) (by simpa [sq] using qa_pb_mul h h))

variable {Z : Type*}

/-- The path of a Markov policy `y_{t+1} = φ(z_t, y_t)` with exogenous state `z_t = Γᵗ(z₀)`. -/
noncomputable def qaPath (Γ : Z → Z) (φ : Z → ℝ → ℝ) (z0 : Z) (y0 : ℝ) : ℕ → ℝ
  | 0 => y0
  | t + 1 => φ (Γ^[t] z0) (qaPath Γ φ z0 y0 t)

/-- The period functions `f_t = F(z_t, ·)` along the exogenous path. -/
def qaF (F : Z → ℝ → ℝ) (Γ : Z → Z) (z0 : Z) : ℕ → ℝ → ℝ := fun t => F (Γ^[t] z0)

/-- The value of the policy `φ` from `(z₀, y₀)`: `∑ βᵗR_t` along its path. -/
noncomputable def qaValue (F : Z → ℝ → ℝ) (Γ : Z → Z) (φ : Z → ℝ → ℝ) (d β : ℝ) (z0 : Z)
    (y0 : ℝ) : ℝ :=
  ∑' t, β ^ t * qaR (qaF F Γ z0) d (qaPath Γ φ z0 y0) t

theorem qaPath_succ (Γ : Z → Z) (φ : Z → ℝ → ℝ) (z0 : Z) (y0 : ℝ) (t : ℕ) :
    qaPath Γ φ z0 y0 (t + 1) = qaPath Γ φ (Γ z0) (φ z0 y0) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change φ (Γ^[t + 1] z0) (qaPath Γ φ z0 y0 (t + 1)) = φ (Γ^[t] (Γ z0)) _
    rw [ih, Function.iterate_succ_apply]

/-- The return at date `t + 1` from `(z₀, y₀)` equals the date-`t` return of a path started one
period later at `(Γz₀, y₁)`. -/
theorem qaR_shift (F : Z → ℝ → ℝ) (Γ : Z → Z) (d : ℝ) (z0 : Z) (y : ℕ → ℝ) (t : ℕ) :
    qaR (qaF F Γ z0) d y (t + 1) = qaR (qaF F Γ (Γ z0)) d (fun s => y (s + 1)) t := by
  simp only [qaR, qaF, Function.iterate_succ_apply]

/-- **The Bellman equation of a Markov policy** (LS (7.2.5), (7.2.13), (7.3.1)): if from every
state `(z, y)` the path of `φ` is admissible, has summable returns and is optimal, then its value
`v` satisfies `v(z, y) = F(z, y) − (d/2)(φ(z, y) − y)² + βv(Γz, φ(z, y))`, and this is the
maximum over `y'` of `F(z, y) − (d/2)(y' − y)² + βv(Γz, y')`. -/
theorem qa_bellman {F : Z → ℝ → ℝ} {Γ : Z → Z} {φ : Z → ℝ → ℝ} {d β : ℝ}
    (hsum : ∀ z y, Summable fun t => β ^ t * qaR (qaF F Γ z) d (qaPath Γ φ z y) t)
    (hadm : ∀ z y, Tendsto (fun t => β ^ t * qaPath Γ φ z y t ^ 2) atTop (𝓝 0))
    (hopt : ∀ z y, qaOptimal (qaF F Γ z) d β (qaPath Γ φ z y)) (z : Z) (y : ℝ) :
    qaValue F Γ φ d β z y = F z y - d / 2 * (φ z y - y) ^ 2 + β * qaValue F Γ φ d β (Γ z) (φ z y) ∧
      IsGreatest (Set.range fun y' => F z y - d / 2 * (y' - y) ^ 2 + β * qaValue F Γ φ d β (Γ z) y')
        (qaValue F Γ φ d β z y) := by
  -- the value of following `y'` today and then `φ`
  have hdev : ∀ y', ∃ w : ℕ → ℝ, qaAdmissible β y w ∧
      Summable (fun t => β ^ t * qaR (qaF F Γ z) d w t) ∧
      ∑' t, β ^ t * qaR (qaF F Γ z) d w t =
        F z y - d / 2 * (y' - y) ^ 2 + β * qaValue F Γ φ d β (Γ z) y' := by
    intro y'
    let w : ℕ → ℝ := fun t => Nat.casesOn t y fun s => qaPath Γ φ (Γ z) y' s
    have hw0 : w 0 = y := rfl
    have hws : (fun s => w (s + 1)) = qaPath Γ φ (Γ z) y' := rfl
    have hshift : (fun t => β ^ (t + 1) * qaR (qaF F Γ z) d w (t + 1)) =
        fun t => β * (β ^ t * qaR (qaF F Γ (Γ z)) d (qaPath Γ φ (Γ z) y') t) := by
      funext t; rw [qaR_shift, hws, pow_succ]; ring
    have hS : Summable (fun t => β ^ t * qaR (qaF F Γ z) d w t) := by
      refine (summable_nat_add_iff 1).1 ?_
      rw [hshift]; exact (hsum (Γ z) y').mul_left β
    refine ⟨w, ⟨hw0, ?_⟩, hS, ?_⟩
    · refine (tendsto_add_atTop_iff_nat 1).1 ?_
      have : (fun t => β ^ (t + 1) * w (t + 1) ^ 2) =
          fun t => β * (β ^ t * qaPath Γ φ (Γ z) y' t ^ 2) := by
        funext t; rw [pow_succ]; ring
      rw [this]; simpa using (hadm (Γ z) y').const_mul β
    · rw [hS.tsum_eq_zero_add, hshift, tsum_mul_left]
      have hw1 : w 1 = y' := rfl
      simp [qaR, qaF, qaValue, hw0, hw1]
  have hval : qaValue F Γ φ d β z y =
      F z y - d / 2 * (φ z y - y) ^ 2 + β * qaValue F Γ φ d β (Γ z) (φ z y) := by
    have hp : (fun s => qaPath Γ φ z y (s + 1)) = qaPath Γ φ (Γ z) (φ z y) :=
      funext (qaPath_succ Γ φ z y)
    have hshift : (fun t => β ^ (t + 1) * qaR (qaF F Γ z) d (qaPath Γ φ z y) (t + 1)) =
        fun t => β * (β ^ t * qaR (qaF F Γ (Γ z)) d (qaPath Γ φ (Γ z) (φ z y)) t) := by
      funext t; rw [qaR_shift, hp, pow_succ]; ring
    unfold qaValue
    rw [(hsum z y).tsum_eq_zero_add, hshift, tsum_mul_left]
    simp [qaR, qaF, qaPath]
  refine ⟨hval, ⟨φ z y, hval.symm⟩, ?_⟩
  rintro _ ⟨y', rfl⟩
  obtain ⟨w, hw, hS, hv⟩ := hdev y'
  change F z y - d / 2 * (y' - y) ^ 2 + β * qaValue F Γ φ d β (Γ z) y' ≤ _
  rw [← hv]
  exact hopt z y w hw hS

end LS.RecursiveEquilibriumI

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The competitive firm with adjustment costs

Ljungqvist and Sargent (LS), §7.2, pp. 226–228, equations (7.2.1)–(7.2.9).

A price-taking firm chooses output `y_{t+1}` to maximise `∑ βᵗR_t`,
`R_t = p_ty_t − .5d(y_{t+1} − y_t)²` (7.2.1)–(7.2.2), with `p_t = A₀ − A₁Y_t` (7.2.3) and the
perceived law `Y_{t+1} = H₀ + H₁Y_t` (7.2.4) (`lawH`). We solve the firm's problem in closed
form. With `κ₂ = A₁βH₁/(d(1 − βH₁))` and
`κ₀ = β(A₀(1 − βH₁) − A₁H₀)/(d(1 − β)(1 − βH₁))`, the policy (7.2.9) is

`h(y, Y) = y + κ₀ − κ₂Y`

(`firmH`): output has a unit root in the firm's own state. For `0 < β < 1`, `d > 0`,
`|H₁| ≤ 1` we prove:

* the Euler equation (7.2.7) along the policy path (`eq_7_2_7`) and the transversality
  condition (7.2.8) (`eq_7_2_8`);
* optimality against every admissible path (`firm_optimal`, by `qa_sufficient`);
* the Bellman equation (7.2.5): the value `v` of the policy satisfies it and `h` attains the
  maximum (`eq_7_2_5`);
* the Benveniste–Scheinkman formula `v_y(y, Y) = A₀ − A₁Y + d(y' − y)` (p. 227) (`firm_envelope`)
  and the Euler equation (7.2.6) in functional form (`eq_7_2_6`).

**Departure.** The text appeals to Benveniste–Scheinkman (Chapter 3), which assumes bounded
returns. The returns here are unbounded; the results are proved directly, against the admissible
class `βᵗy_t² → 0`.
-/

namespace LS.RecursiveEquilibriumI

open Filter Topology

/-- The perceived law of motion (7.2.4), `H(Y) = H₀ + H₁Y`. -/
noncomputable def lawH (H0 H1 : ℝ) : ℝ → ℝ := fun Y => H0 + H1 * Y

/-- The firm's period revenue from output `y` at aggregate output `Y`: `(A₀ − A₁Y)y` ((7.2.3) in
(7.2.2)). -/
noncomputable def firmF (A0 A1 : ℝ) : ℝ → ℝ → ℝ := fun Y y => (A0 - A1 * Y) * y

/-- `κ₂ = A₁βH₁/(d(1 − βH₁))`. -/
noncomputable def firmK2 (β d A1 H1 : ℝ) : ℝ := A1 * β * H1 / (d * (1 - β * H1))

/-- `κ₀ = β(A₀(1 − βH₁) − A₁H₀)/(d(1 − β)(1 − βH₁))`. -/
noncomputable def firmK0 (β d A0 A1 H0 H1 : ℝ) : ℝ :=
  β * (A0 * (1 - β * H1) - A1 * H0) / (d * (1 - β) * (1 - β * H1))

/-- LS, (7.2.9), p. 228: the firm's policy `h(y, Y) = y + κ₀ − κ₂Y`. -/
noncomputable def firmH (β d A0 A1 H0 H1 y Y : ℝ) : ℝ :=
  y + firmK0 β d A0 A1 H0 H1 - firmK2 β d A1 H1 * Y

/-- The policy as a Markov rule `(Y, y) ↦ h(y, Y)`. -/
noncomputable def firmPol (β d A0 A1 H0 H1 : ℝ) : ℝ → ℝ → ℝ :=
  fun Y y => firmH β d A0 A1 H0 H1 y Y

/-- The firm's output path from `(y₀, Y₀)` under the policy. -/
noncomputable def firmPath (β d A0 A1 H0 H1 y0 Y0 : ℝ) : ℕ → ℝ :=
  qaPath (lawH H0 H1) (firmPol β d A0 A1 H0 H1) Y0 y0

/-- The value `v(y, Y)` of the policy: `∑ βᵗR_t` along its path. -/
noncomputable def firmV (β d A0 A1 H0 H1 y Y : ℝ) : ℝ :=
  qaValue (firmF A0 A1) (lawH H0 H1) (firmPol β d A0 A1 H0 H1) d β Y y

/-- The firm's return `A₀y − A₁yY − .5d(y' − y)²` of (7.2.5). -/
noncomputable def firmReturn (d A0 A1 y Y y' : ℝ) : ℝ := A0 * y - A1 * y * Y - d / 2 * (y' - y) ^ 2

theorem firm_one_sub_ne {β H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hH : |H1| ≤ 1) :
    0 < 1 - β * H1 := by
  have := (abs_le.1 hH).2
  nlinarith

/-- The algebraic core of the Euler equation: for every `Y`,
`−d(κ₀ − κ₂Y) + β(A₀ − A₁H(Y) + d(κ₀ − κ₂H(Y))) = 0`. -/
theorem firm_euler_alg {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (Y : ℝ) :
    -d * (firmK0 β d A0 A1 H0 H1 - firmK2 β d A1 H1 * Y) +
      β * (A0 - A1 * lawH H0 H1 Y + d * (firmK0 β d A0 A1 H0 H1 -
        firmK2 β d A1 H1 * lawH H0 H1 Y)) = 0 := by
  have h1 := firm_one_sub_ne hβ0 hβ1 hH
  have h2 : (1 - β) ≠ 0 := by linarith
  simp only [firmK0, firmK2, lawH]
  field_simp
  ring

/-- The aggregate path `Y_t = Hᵗ(Y₀)` is polynomially bounded when `|H₁| ≤ 1`. -/
theorem firm_Y_pb (H0 : ℝ) {H1 : ℝ} (hH : |H1| ≤ 1) (Y0 : ℝ) :
    PolyBounded fun t => (lawH H0 H1)^[t] Y0 := by
  refine qa_pb_rec (w := fun _ => H0) (qa_pb_const H0) fun t => ?_
  rw [Function.iterate_succ_apply']
  simp only [lawH]
  calc |H0 + H1 * (lawH H0 H1)^[t] Y0| ≤ |H0| + |H1| * |(lawH H0 H1)^[t] Y0| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ |H0| + 1 * |(lawH H0 H1)^[t] Y0| := by gcongr
    _ = _ := by ring

theorem firmPath_succ (β d A0 A1 H0 H1 y0 Y0 : ℝ) (t : ℕ) :
    firmPath β d A0 A1 H0 H1 y0 Y0 (t + 1) = firmPath β d A0 A1 H0 H1 y0 Y0 t +
      firmK0 β d A0 A1 H0 H1 - firmK2 β d A1 H1 * (lawH H0 H1)^[t] Y0 := rfl

/-- The output path is polynomially bounded. -/
theorem firm_path_pb (β d A0 A1 H0 : ℝ) {H1 : ℝ} (hH : |H1| ≤ 1) (y0 Y0 : ℝ) :
    PolyBounded (firmPath β d A0 A1 H0 H1 y0 Y0) := by
  refine qa_pb_rec (qa_pb_sub (qa_pb_const (firmK0 β d A0 A1 H0 H1))
    (qa_pb_mul (qa_pb_const (firmK2 β d A1 H1)) (firm_Y_pb H0 hH Y0))) fun t => ?_
  rw [firmPath_succ]
  calc _ = |firmPath β d A0 A1 H0 H1 y0 Y0 t + (firmK0 β d A0 A1 H0 H1 -
        firmK2 β d A1 H1 * (lawH H0 H1)^[t] Y0)| := by ring_nf
    _ ≤ _ := abs_add_le _ _

/-- The prices `p_t = A₀ − A₁Y_t` along the aggregate path. -/
noncomputable def firmPrice (A0 A1 H0 H1 Y0 : ℝ) : ℕ → ℝ := fun t => A0 - A1 * (lawH H0 H1)^[t] Y0

theorem firm_price_pb (A0 A1 H0 : ℝ) {H1 : ℝ} (hH : |H1| ≤ 1) (Y0 : ℝ) :
    PolyBounded (firmPrice A0 A1 H0 H1 Y0) :=
  qa_pb_sub (qa_pb_const A0) (qa_pb_mul (qa_pb_const A1) (firm_Y_pb H0 hH Y0))

theorem firm_qaF (A0 A1 H0 H1 Y0 : ℝ) (t : ℕ) (a : ℝ) :
    qaF (firmF A0 A1) (lawH H0 H1) Y0 t a = firmPrice A0 A1 H0 H1 Y0 t * a := rfl

/-- The returns along the policy path are polynomially bounded, hence summable. -/
theorem firm_R_pb (β d A0 A1 H0 : ℝ) {H1 : ℝ} (hH : |H1| ≤ 1) (y0 Y0 : ℝ) :
    PolyBounded (qaR (qaF (firmF A0 A1) (lawH H0 H1) Y0) d (firmPath β d A0 A1 H0 H1 y0 Y0)) := by
  have h := qa_pb_mul (firm_price_pb A0 A1 H0 hH Y0) (firm_path_pb β d A0 A1 H0 hH y0 Y0)
  exact qa_pb_qaR (by simpa only [firm_qaF] using h) (firm_path_pb β d A0 A1 H0 hH y0 Y0)

/-- The Euler equation along the policy path, in the form of `qaEuler`. -/
theorem firm_qaEuler {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (y0 Y0 : ℝ) :
    qaEuler (firmPrice A0 A1 H0 H1 Y0) d β (firmPath β d A0 A1 H0 H1 y0 Y0) := by
  intro t
  have h := firm_euler_alg (A0 := A0) (A1 := A1) (H0 := H0) hβ0 hβ1 hd hH ((lawH H0 H1)^[t] Y0)
  simp only [qaShadow, firmPath_succ, firmPrice, Function.iterate_succ_apply']
  linear_combination h

/-- LS, (7.2.7), p. 227: along the policy path,
`−d(y_{t+1} − y_t) + β[A₀ − A₁Y_{t+1} + d(y_{t+2} − y_{t+1})] = 0`. -/
theorem eq_7_2_7 {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (y0 Y0 : ℝ) (t : ℕ) :
    -d * (firmPath β d A0 A1 H0 H1 y0 Y0 (t + 1) - firmPath β d A0 A1 H0 H1 y0 Y0 t) +
      β * (A0 - A1 * (lawH H0 H1)^[t + 1] Y0 + d * (firmPath β d A0 A1 H0 H1 y0 Y0 (t + 2) -
        firmPath β d A0 A1 H0 H1 y0 Y0 (t + 1))) = 0 :=
  firm_qaEuler hβ0 hβ1 hd hH y0 Y0 t

/-- The growth conditions of `qa_sufficient` along the policy path. -/
theorem firm_growth {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hH : |H1| ≤ 1)
    (y0 Y0 : ℝ) :
    Tendsto (fun t => β ^ t * qaShadow (firmPrice A0 A1 H0 H1 Y0) d
      (firmPath β d A0 A1 H0 H1 y0 Y0) t ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun t => β ^ t * firmPath β d A0 A1 H0 H1 y0 Y0 t ^ 2) atTop (𝓝 0) := by
  have hy := firm_path_pb β d A0 A1 H0 hH y0 Y0
  refine ⟨qa_pb_sq_tendsto hβ0.le hβ1 ?_, qa_pb_sq_tendsto hβ0.le hβ1 hy⟩
  exact qa_pb_add (firm_price_pb A0 A1 H0 hH Y0) (qa_pb_mul (qa_pb_const d)
    (qa_pb_sub (qa_pb_shift hy) hy))

/-- LS, (7.2.8), p. 227: the transversality condition
`lim βᵗy_tv_y(y_t, Y_t) = 0`, with `v_y = A₀ − A₁Y_t + d(y_{t+1} − y_t)`, holds along the
policy path. -/
theorem eq_7_2_8 {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (y0 Y0 : ℝ) :
    Tendsto (fun t => β ^ t * firmPath β d A0 A1 H0 H1 y0 Y0 t *
      (A0 - A1 * (lawH H0 H1)^[t] Y0 + d * (firmPath β d A0 A1 H0 H1 y0 Y0 (t + 1) -
        firmPath β d A0 A1 H0 H1 y0 Y0 t))) atTop (𝓝 0) := by
  obtain ⟨hg, hy⟩ := firm_growth (A0 := A0) (A1 := A1) (d := d) hβ0 hβ1 hH y0 Y0
  have := (qa_sufficient (f := qaF (firmF A0 A1) (lawH H0 H1) Y0) hd.le hβ0.le
    (fun t a => le_of_eq (by simp only [firm_qaF]; ring))
    (firm_qaEuler hβ0 hβ1 hd hH y0 Y0) hg hy).1
  refine this.congr fun t => ?_
  simp only [qaShadow, firmPrice]
  ring

/-- Optimality of the policy path (LS pp. 227–228): it is catching-up optimal against every
admissible path from `y₀`, and has the largest value among admissible paths with summable
returns. -/
theorem firm_optimal {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (y0 Y0 : ℝ) :
    (∀ y, qaAdmissible β y0 y → ∀ ε > 0, ∀ᶠ T in atTop,
        qaPartial (qaF (firmF A0 A1) (lawH H0 H1) Y0) d β y T ≤
        qaPartial (qaF (firmF A0 A1) (lawH H0 H1) Y0) d β (firmPath β d A0 A1 H0 H1 y0 Y0) T + ε)
      ∧ qaOptimal (qaF (firmF A0 A1) (lawH H0 H1) Y0) d β (firmPath β d A0 A1 H0 H1 y0 Y0) := by
  obtain ⟨hg, hy⟩ := firm_growth (A0 := A0) (A1 := A1) (d := d) hβ0 hβ1 hH y0 Y0
  have h := qa_sufficient (f := qaF (firmF A0 A1) (lawH H0 H1) Y0) hd.le hβ0.le
    (fun t a => le_of_eq (by simp only [firm_qaF]; ring))
    (firm_qaEuler hβ0 hβ1 hd hH y0 Y0) hg hy
  exact ⟨h.2.1, h.2.2 (qa_pb_summable hβ0.le hβ1 (firm_R_pb β d A0 A1 H0 hH y0 Y0))⟩

/-- LS, (7.2.5), p. 227: the value `v` of the policy satisfies the firm's Bellman equation
`v(y, Y) = max_{y'} {A₀y − A₁yY − .5d(y' − y)² + βv(y', H(Y))}`, and `h(y, Y)` attains the
maximum. -/
theorem eq_7_2_5 {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (y Y : ℝ) :
    IsGreatest (Set.range fun y' => firmReturn d A0 A1 y Y y' +
        β * firmV β d A0 A1 H0 H1 y' (lawH H0 H1 Y)) (firmV β d A0 A1 H0 H1 y Y) ∧
      firmV β d A0 A1 H0 H1 y Y = firmReturn d A0 A1 y Y (firmH β d A0 A1 H0 H1 y Y) +
        β * firmV β d A0 A1 H0 H1 (firmH β d A0 A1 H0 H1 y Y) (lawH H0 H1 Y) := by
  have h := qa_bellman (F := firmF A0 A1) (Γ := lawH H0 H1) (φ := firmPol β d A0 A1 H0 H1)
    (d := d) (β := β) (fun z y => qa_pb_summable hβ0.le hβ1 (firm_R_pb β d A0 A1 H0 hH y z))
    (fun z y => (firm_growth (A0 := A0) (A1 := A1) (d := d) hβ0 hβ1 hH y z).2)
    (fun z y => (firm_optimal hβ0 hβ1 hd hH y z).2) Y y
  have hr : ∀ y', firmF A0 A1 Y y - d / 2 * (y' - y) ^ 2 = firmReturn d A0 A1 y Y y' :=
    fun y' => by simp only [firmF, firmReturn]; ring
  simp only [hr] at h
  exact ⟨h.2, h.1⟩

theorem firmPath_add (β d A0 A1 H0 H1 y0 Y0 c : ℝ) (t : ℕ) :
    firmPath β d A0 A1 H0 H1 (y0 + c) Y0 t = firmPath β d A0 A1 H0 H1 y0 Y0 t + c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [firmPath_succ, firmPath_succ, ih]; ring

/-- The value is affine in own output: `v(y, Y) = v(0, Y) + y∑βᵗp_t`. -/
theorem firmV_affine {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hH : |H1| ≤ 1)
    (y Y : ℝ) :
    firmV β d A0 A1 H0 H1 y Y = firmV β d A0 A1 H0 H1 0 Y +
      y * ∑' t, β ^ t * firmPrice A0 A1 H0 H1 Y t := by
  have hS0 := qa_pb_summable hβ0.le hβ1 (firm_R_pb β d A0 A1 H0 hH 0 Y)
  have hSp := qa_pb_summable hβ0.le hβ1 (firm_price_pb A0 A1 H0 hH Y)
  have hterm : ∀ t, β ^ t * qaR (qaF (firmF A0 A1) (lawH H0 H1) Y) d
      (qaPath (lawH H0 H1) (firmPol β d A0 A1 H0 H1) Y y) t =
      β ^ t * qaR (qaF (firmF A0 A1) (lawH H0 H1) Y) d
        (qaPath (lawH H0 H1) (firmPol β d A0 A1 H0 H1) Y 0) t + y * (β ^ t *
          firmPrice A0 A1 H0 H1 Y t) := by
    intro t
    have e1 := firmPath_add β d A0 A1 H0 H1 0 Y y t
    have e2 := firmPath_add β d A0 A1 H0 H1 0 Y y (t + 1)
    simp only [firmPath, zero_add] at e1 e2
    simp only [qaR, firm_qaF, e1, e2]
    ring
  unfold firmPath at hS0
  unfold firmV qaValue
  rw [tsum_congr hterm, hS0.tsum_add (hSp.mul_left y), tsum_mul_left]

/-- `∑ βᵗY_t = (Y₀ + βH₀/(1 − β))/(1 − βH₁)`. -/
theorem firm_tsum_Y {β H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hH : |H1| ≤ 1) (Y0 : ℝ) :
    ∑' t, β ^ t * (lawH H0 H1)^[t] Y0 = (Y0 + β * H0 / (1 - β)) / (1 - β * H1) := by
  have hS := qa_pb_summable hβ0.le hβ1 (firm_Y_pb H0 hH Y0)
  have hG := summable_geometric_of_lt_one hβ0.le hβ1
  have h1 := firm_one_sub_ne hβ0 hβ1 hH
  have hrec : ∑' t, β ^ t * (lawH H0 H1)^[t] Y0 =
      Y0 + β * (H0 / (1 - β) + H1 * ∑' t, β ^ t * (lawH H0 H1)^[t] Y0) := by
    have hsh : (fun t => β ^ (t + 1) * (lawH H0 H1)^[t + 1] Y0) =
        fun t => β * (H0 * β ^ t + H1 * (β ^ t * (lawH H0 H1)^[t] Y0)) := by
      funext t; rw [Function.iterate_succ_apply', pow_succ]; simp only [lawH]; ring
    conv_lhs => rw [hS.tsum_eq_zero_add, hsh, tsum_mul_left,
      (hG.mul_left H0).tsum_add (hS.mul_left H1), tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one hβ0.le hβ1]
    simp only [pow_zero, one_mul, Function.iterate_zero, id_eq, div_eq_mul_inv]
  rw [eq_div_iff h1.ne']
  linear_combination hrec

/-- LS, p. 227 (the Benveniste–Scheinkman formula): `v_y(y, Y) = A₀ − A₁Y + d(h(y, Y) − y)`. -/
theorem firm_envelope {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (y Y : ℝ) :
    HasDerivAt (fun y' => firmV β d A0 A1 H0 H1 y' Y)
      (A0 - A1 * Y + d * (firmH β d A0 A1 H0 H1 y Y - y)) y := by
  have hslope : ∑' t, β ^ t * firmPrice A0 A1 H0 H1 Y t =
      A0 - A1 * Y + d * (firmH β d A0 A1 H0 H1 y Y - y) := by
    have hG := summable_geometric_of_lt_one hβ0.le hβ1
    have hSY := qa_pb_summable hβ0.le hβ1 (firm_Y_pb H0 hH Y)
    have e : (fun t => β ^ t * firmPrice A0 A1 H0 H1 Y t) =
        fun t => A0 * β ^ t - A1 * (β ^ t * (lawH H0 H1)^[t] Y) := by
      funext t; simp only [firmPrice]; ring
    rw [e, (hG.mul_left A0).tsum_sub (hSY.mul_left A1), tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one hβ0.le hβ1, firm_tsum_Y hβ0 hβ1 hH]
    have h1 := firm_one_sub_ne hβ0 hβ1 hH
    have h2 : (1 - β) ≠ 0 := by linarith
    simp only [firmH, firmK0, firmK2]
    field_simp
    ring
  have hf : (fun y' => firmV β d A0 A1 H0 H1 y' Y) = fun y' => firmV β d A0 A1 H0 H1 0 Y +
      y' * ∑' t, β ^ t * firmPrice A0 A1 H0 H1 Y t :=
    funext fun y' => firmV_affine hβ0 hβ1 hH y' Y
  rw [hf, ← hslope]
  simpa using ((hasDerivAt_id' y).mul_const (∑' t, β ^ t * firmPrice A0 A1 H0 H1 Y t)).const_add
    (firmV β d A0 A1 H0 H1 0 Y)

/-- LS, (7.2.6), p. 227: the Euler equation `−d(y' − y) + βv_y(y', Y') = 0` at `y' = h(y, Y)`,
`Y' = H(Y)`, where `v_y` is the derivative of the value function. -/
theorem eq_7_2_6 {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (y Y : ℝ) :
    -d * (firmH β d A0 A1 H0 H1 y Y - y) +
      β * deriv (fun y' => firmV β d A0 A1 H0 H1 y' (lawH H0 H1 Y))
        (firmH β d A0 A1 H0 H1 y Y) = 0 := by
  rw [(firm_envelope hβ0 hβ1 hd hH _ _).deriv]
  have h := firm_euler_alg (A0 := A0) (A1 := A1) (H0 := H0) hβ0 hβ1 hd hH Y
  simp only [firmH]
  linear_combination h

end LS.RecursiveEquilibriumI

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Recursive competitive equilibrium of the adjustment-cost industry

Ljungqvist and Sargent (LS), §7.2, pp. 228–229: the actual law of motion (7.2.10), the
definition of a recursive competitive (rational expectations) equilibrium, the operator `M`, and
the claim that `M` is not a contraction and that iterations on `M` can diverge.

With `n` identical firms, each using the policy `h(y, Y) = y + κ₀ − κ₂Y` of `FirmProblem`, the
actual law is `Y' = nh(Y/n, Y) = nκ₀ + (1 − nκ₂)Y` (`eq_7_2_10`). So `M` maps the perceived
`(H₀, H₁)` to `(nκ₀(H), 1 − nκ₂(H))` (`mapM`). We prove:

* the book's definition (`IsRCE`) holds for the policy and value of `FirmProblem` whenever `H` is
  a fixed point of `M` with `|H₁| ≤ 1` (`rce_of_fixed`), and conversely the `H` of an RCE with
  that policy is a fixed point of `M` (`rce_fixed_point`);
* `M(H) = H` iff `H₁` solves `dβH₁² − (d(1 + β) + nA₁β)H₁ + d = 0` and `H₀ = (1 − H₁)A₀/A₁`
  (`ree_iff`); among `|H₁| ≤ 1` there is exactly one equilibrium, with `0 < H₁ < 1`
  (`ree_exists_unique`); its steady state is the competitive output `A₀/A₁`, where the price is
  zero (`ree_steady_state`); an RCE exists (`rce_exists`);
* **`M` is not a contraction and iterations diverge** (p. 228): for `β = 1/2`, `d = A₁ = n = 1`,
  `M` swaps `H₁ = 0` and `H₁ = 1`, so iterating `M` from `H₁ = 0` never converges
  (`ree_iteration_diverges`, `ree_not_contraction`), although the equilibrium exists;
* footnote 5: the relaxed map `γM + (1 − γ)I` has the same fixed points as `M` for `γ ≠ 0`
  (`footnote_7_5`).
-/

namespace LS.RecursiveEquilibriumI

open Filter Topology

/-- LS, p. 228: the operator `M`, mapping a perceived law `(H₀, H₁)` to the actual law
`(nκ₀(H), 1 − nκ₂(H))`. -/
noncomputable def mapM (n β d A0 A1 : ℝ) (H : ℝ × ℝ) : ℝ × ℝ :=
  (n * firmK0 β d A0 A1 H.1 H.2, 1 - n * firmK2 β d A1 H.2)

/-- LS, (7.2.10), p. 228: with `n` firms, `Y_t = ny_t` turns the policy into the actual law
`Y_{t+1} = nh(Y_t/n, Y_t) = M(H)₀ + M(H)₁Y_t`. -/
theorem eq_7_2_10 {n : ℝ} (hn : n ≠ 0) (β d A0 A1 H0 H1 Y : ℝ) :
    n * firmH β d A0 A1 H0 H1 (Y / n) Y =
      (mapM n β d A0 A1 (H0, H1)).1 + (mapM n β d A0 A1 (H0, H1)).2 * Y := by
  simp only [firmH, mapM]
  field_simp
  ring

/-- LS, p. 228: a recursive competitive equilibrium of the model with adjustment costs: a value
function `v(y, Y)`, a policy `h(y, Y)` and a law `H(Y)` such that (a) given `H`, `v` satisfies
the Bellman equation (7.2.5) and `h` attains it, and (b) `H(Y) = nh(Y/n, Y)`. -/
def IsRCE (n β d A0 A1 : ℝ) (v h : ℝ → ℝ → ℝ) (H : ℝ → ℝ) : Prop :=
  (∀ y Y, IsGreatest (Set.range fun y' => firmReturn d A0 A1 y Y y' + β * v y' (H Y)) (v y Y) ∧
      v y Y = firmReturn d A0 A1 y Y (h y Y) + β * v (h y Y) (H Y)) ∧
    ∀ Y, H Y = n * h (Y / n) Y

/-- LS, p. 228: a fixed point `H` of `M` with `|H₁| ≤ 1` gives a recursive competitive
equilibrium, with the value and policy of the firm's problem. -/
theorem rce_of_fixed {n β d A0 A1 H0 H1 : ℝ} (hn : n ≠ 0) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hd : 0 < d) (hH : |H1| ≤ 1) (hfix : mapM n β d A0 A1 (H0, H1) = (H0, H1)) :
    IsRCE n β d A0 A1 (firmV β d A0 A1 H0 H1) (firmH β d A0 A1 H0 H1) (lawH H0 H1) := by
  refine ⟨fun y Y => eq_7_2_5 hβ0 hβ1 hd hH y Y, fun Y => ?_⟩
  rw [eq_7_2_10 hn, hfix]
  rfl

/-- LS, p. 228: "the `H` component of a rational expectations equilibrium is a fixed point of
the operator `M`": if `(v, h, H)` is an RCE with the firm's policy `h` and a linear `H`, then
`M(H) = H`. -/
theorem rce_fixed_point {n β d A0 A1 H0 H1 : ℝ} (hn : n ≠ 0) {v : ℝ → ℝ → ℝ}
    (hR : IsRCE n β d A0 A1 v (firmH β d A0 A1 H0 H1) (lawH H0 H1)) :
    mapM n β d A0 A1 (H0, H1) = (H0, H1) := by
  have h0 := hR.2 0
  have h1 := hR.2 1
  rw [eq_7_2_10 hn] at h0 h1
  simp only [lawH, mul_zero, add_zero, mul_one] at h0 h1
  ext
  · exact h0.symm
  · simp only; linarith

/-- The equilibrium quadratic `dβx² − (d(1 + β) + nA₁β)x + d`. -/
def reeQuad (n β d A1 x : ℝ) : ℝ := d * β * x ^ 2 - (d * (1 + β) + n * A1 * β) * x + d

/-- The fixed-point condition on `H₁` is the equilibrium quadratic. -/
theorem ree_H1_iff {n β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) :
    (mapM n β d A0 A1 (H0, H1)).2 = H1 ↔ reeQuad n β d A1 H1 = 0 := by
  have h1 := firm_one_sub_ne hβ0 hβ1 hH
  have key : (mapM n β d A0 A1 (H0, H1)).2 - H1 = reeQuad n β d A1 H1 / (d * (1 - β * H1)) := by
    simp only [mapM, firmK2, reeQuad]
    field_simp
    ring
  rw [← sub_eq_zero, key, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (by positivity)
  · exact Or.inl

/-- LS, p. 228: `M(H) = H` (with `|H₁| ≤ 1`) iff `H₁` solves the equilibrium quadratic and
`H₀ = (1 − H₁)A₀/A₁`. -/
theorem ree_iff {n β d A0 A1 H0 H1 : ℝ} (hn : 0 < n) (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hA1 : 0 < A1) (hH : |H1| ≤ 1) :
    mapM n β d A0 A1 (H0, H1) = (H0, H1) ↔
      reeQuad n β d A1 H1 = 0 ∧ H0 = (1 - H1) * A0 / A1 := by
  have h1 := firm_one_sub_ne hβ0 hβ1 hH
  have h2 : 0 < 1 - β := by linarith
  have hK : 0 < d * (1 - β) * (1 - β * H1) + n * β * A1 := by positivity
  have key : (mapM n β d A0 A1 (H0, H1)).1 - H0 = (n * β * (A0 * (1 - β * H1) - A1 * H0) -
      H0 * (d * (1 - β) * (1 - β * H1))) / (d * (1 - β) * (1 - β * H1)) := by
    simp only [mapM, firmK0]
    field_simp
  have hden : d * (1 - β) * (1 - β * H1) ≠ 0 := by positivity
  rw [Prod.ext_iff, ← ree_H1_iff (A0 := A0) (H0 := H0) hβ0 hβ1 hd hH]
  constructor
  · rintro ⟨e1, e2⟩
    refine ⟨e2, ?_⟩
    have hq := (ree_H1_iff (A0 := A0) (H0 := H0) hβ0 hβ1 hd hH).1 e2
    have hnum : n * β * (A0 * (1 - β * H1) - A1 * H0) -
        H0 * (d * (1 - β) * (1 - β * H1)) = 0 := by
      have := sub_eq_zero.2 e1
      rw [key, div_eq_zero_iff] at this
      exact this.resolve_right hden
    rw [eq_div_iff hA1.ne']
    have e3 : (H0 * A1 - (1 - H1) * A0) * (d * (1 - β) * (1 - β * H1) + n * β * A1) = 0 := by
      simp only [reeQuad] at hq
      linear_combination (-A1) * hnum - A0 * (1 - β) * hq
    rcases mul_eq_zero.1 e3 with h | h
    · linarith
    · linarith
  · rintro ⟨e2, e1⟩
    refine ⟨?_, e2⟩
    have hq := (ree_H1_iff (A0 := A0) (H0 := H0) hβ0 hβ1 hd hH).1 e2
    rw [← sub_eq_zero, key, div_eq_zero_iff]
    left
    rw [e1]
    simp only [reeQuad] at hq
    field_simp
    linear_combination (-(A0 * (1 - β))) * hq

/-- The equilibrium quadratic has at most one root in `[−1, 1]`. -/
theorem ree_quad_unique {n β d A1 x y : ℝ} (hn : 0 ≤ n) (hβ1 : β < 1) (hd : 0 < d)
    (hβ0 : 0 < β) (hA1 : 0 ≤ A1) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (hqx : reeQuad n β d A1 x = 0) (hqy : reeQuad n β d A1 y = 0) : x = y := by
  have e : (x - y) * (d * β * (x + y) - (d * (1 + β) + n * A1 * β)) = 0 := by
    simp only [reeQuad] at hqx hqy
    linear_combination hqx - hqy
  have hneg : d * β * (x + y) - (d * (1 + β) + n * A1 * β) < 0 := by
    have hxy : x + y ≤ 2 := by linarith [hx.2, hy.2]
    have : d * β * (x + y) ≤ d * β * 2 := mul_le_mul_of_nonneg_left hxy (by positivity)
    have : 0 ≤ n * A1 * β := by positivity
    nlinarith
  rcases mul_eq_zero.1 e with h | h
  · linarith
  · linarith

theorem ree_quad_continuous (n β d A1 : ℝ) : Continuous (reeQuad n β d A1) := by
  unfold reeQuad; fun_prop

/-- If the quadratic changes sign on `[a, b] ⊆ [−1, 1]`, from positive to negative, then its
root in `[−1, 1]` lies in `(a, b)`. -/
theorem ree_root_bracket {n β d A1 a b x : ℝ} (hn : 0 ≤ n) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hd : 0 < d) (hA1 : 0 ≤ A1) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hqa : 0 < reeQuad n β d A1 a) (hqb : reeQuad n β d A1 b < 0)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hqx : reeQuad n β d A1 x = 0) : a < x ∧ x < b := by
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' hab (ree_quad_continuous n β d A1).continuousOn
    ⟨hqb, hqa⟩
  have := ree_quad_unique hn hβ1 hd hβ0 hA1 ⟨by linarith [hr.1], by linarith [hr.2]⟩ hx hr0 hqx
  subst this
  exact hr

/-- LS, p. 228: the equilibrium exists and is unique among laws with `|H₁| ≤ 1`, and
`0 < H₁ < 1`. -/
theorem ree_exists_unique {n β d A0 A1 : ℝ} (hn : 0 < n) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hd : 0 < d) (hA1 : 0 < A1) :
    ∃! H : ℝ × ℝ, |H.2| ≤ 1 ∧ mapM n β d A0 A1 H = H ∧ 0 < H.2 ∧ H.2 < 1 := by
  have hq0 : 0 < reeQuad n β d A1 0 := by simp [reeQuad, hd]
  have hq1 : reeQuad n β d A1 1 < 0 := by
    simp only [reeQuad]; nlinarith [mul_pos (mul_pos hn hA1) hβ0]
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' zero_le_one
    (ree_quad_continuous n β d A1).continuousOn ⟨hq1, hq0⟩
  have hrabs : |r| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], hr.2.le⟩
  refine ⟨((1 - r) * A0 / A1, r), ⟨hrabs, (ree_iff hn hβ0 hβ1 hd hA1 hrabs).2 ⟨hr0, rfl⟩,
    hr.1, hr.2⟩, ?_⟩
  rintro ⟨H0, H1⟩ ⟨hH, hfix, -, -⟩
  obtain ⟨hq, e⟩ := (ree_iff hn hβ0 hβ1 hd hA1 hH).1 hfix
  have := ree_quad_unique hn.le hβ1 hd hβ0 hA1.le (abs_le.1 hH) (abs_le.1 hrabs) hq hr0
  subst this
  rw [e]

/-- LS, p. 228: a recursive competitive equilibrium exists. -/
theorem rce_exists {n β d A0 A1 : ℝ} (hn : 0 < n) (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hA1 : 0 < A1) : ∃ v h : ℝ → ℝ → ℝ, ∃ H : ℝ → ℝ, IsRCE n β d A0 A1 v h H := by
  obtain ⟨⟨H0, H1⟩, ⟨hH, hfix, -⟩, -⟩ := ree_exists_unique (A0 := A0) hn hβ0 hβ1 hd hA1
  exact ⟨_, _, _, rce_of_fixed hn.ne' hβ0 hβ1 hd hH hfix⟩

/-- The steady state of the equilibrium law is the competitive output `A₀/A₁`, at which the
price `A₀ − A₁Y` is zero. -/
theorem ree_steady_state {A0 A1 H0 H1 : ℝ} (hA1 : A1 ≠ 0) (e : H0 = (1 - H1) * A0 / A1) :
    lawH H0 H1 (A0 / A1) = A0 / A1 ∧ A0 - A1 * (A0 / A1) = 0 := by
  constructor
  · simp only [lawH, e]; field_simp; ring
  · field_simp; ring

theorem ree_example_M (A0 a : ℝ) :
    (mapM 1 (1 / 2) 1 A0 1 (a, 0)).2 = 1 ∧ (mapM 1 (1 / 2) 1 A0 1 (a, 1)).2 = 0 := by
  constructor <;> norm_num [mapM, firmK2]

/-- The `H₁` component of `M` depends only on `H₁`. -/
theorem mapM_snd (n β d A0 A1 : ℝ) (H : ℝ × ℝ) :
    (mapM n β d A0 A1 H).2 = 1 - n * firmK2 β d A1 H.2 := rfl

theorem ree_example_iterate (A0 H0 : ℝ) (k : ℕ) :
    ((mapM 1 (1 / 2) 1 A0 1)^[k] (H0, 0)).2 = if k % 2 = 0 then 0 else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', mapM_snd, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have : (k + 1) % 2 = 1 := by omega
      simp only [h, this, ↓reduceIte, one_ne_zero]
      norm_num [firmK2]
    · have : (k + 1) % 2 = 0 := by omega
      simp only [h, this, ↓reduceIte, one_ne_zero]
      norm_num [firmK2]

/-- LS, p. 228: **direct iterations on `M` can diverge.** With `β = 1/2`, `d = A₁ = n = 1`,
iterating `M` from any `(H₀, 0)` never converges, although an equilibrium exists. -/
theorem ree_iteration_diverges (A0 H0 : ℝ) :
    (∃ H : ℝ × ℝ, |H.2| ≤ 1 ∧ mapM 1 (1 / 2) 1 A0 1 H = H) ∧
      ¬ ∃ L : ℝ × ℝ, Tendsto (fun k => (mapM 1 (1 / 2) 1 A0 1)^[k] (H0, 0)) atTop (𝓝 L) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨H, ⟨h1, h2, -⟩, -⟩ := ree_exists_unique (A0 := A0) one_pos
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) one_pos one_pos
    exact ⟨H, h1, h2⟩
  · rintro ⟨L, hL⟩
    set s : ℕ → ℝ := fun k => ((mapM 1 (1 / 2) 1 A0 1)^[k] (H0, 0)).2
    have hs : Tendsto s atTop (𝓝 L.2) := (continuous_snd.tendsto L).comp hL
    have hd : Tendsto (fun k => s (k + 1) - s k) atTop (𝓝 0) := by
      simpa using ((tendsto_add_atTop_iff_nat 1).2 hs).sub hs
    have habs : Tendsto (fun k => |s (k + 1) - s k|) atTop (𝓝 0) := by
      simpa using hd.abs
    have hone : (fun k => |s (k + 1) - s k|) = fun _ => (1 : ℝ) := by
      funext k
      simp only [s, ree_example_iterate]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · have : (k + 1) % 2 = 1 := by omega
        simp [h, this]
      · have : (k + 1) % 2 = 0 := by omega
        simp [h, this]
    rw [hone] at habs
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds habs)

/-- LS, p. 228: **`M` is not a contraction**: for `β = 1/2`, `d = A₁ = n = 1` there is no
`q < 1` with `|M(H)₁ − M(H')₁| ≤ q|H₁ − H₁'|` on `|H₁| ≤ 1`. -/
theorem ree_not_contraction (A0 : ℝ) :
    ¬ ∃ q < 1, ∀ H H' : ℝ × ℝ, |H.2| ≤ 1 → |H'.2| ≤ 1 →
      |(mapM 1 (1 / 2) 1 A0 1 H).2 - (mapM 1 (1 / 2) 1 A0 1 H').2| ≤ q * |H.2 - H'.2| := by
  rintro ⟨q, hq, h⟩
  have := h (0, 0) (0, 1) (by simp) (by simp)
  rw [(ree_example_M A0 0).1, (ree_example_M A0 0).2] at this
  norm_num at this
  linarith

/-- LS, p. 228, footnote 5: the relaxed operator `γM + (1 − γ)I` (`γ ≠ 0`) has the same fixed
points as `M`. -/
theorem footnote_7_5 {γ : ℝ} (hγ : γ ≠ 0) (M : ℝ × ℝ → ℝ × ℝ) (H : ℝ × ℝ) :
    γ • M H + (1 - γ) • H = H ↔ M H = H := by
  constructor
  · intro h
    have : γ • (M H - H) = 0 := by
      rw [smul_sub]
      calc γ • M H - γ • H = γ • M H + (1 - γ) • H - H := by rw [sub_smul, one_smul]; abel
        _ = 0 := by rw [h, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hγ)
  · intro h
    rw [h, ← add_smul]
    simp

end LS.RecursiveEquilibriumI

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The planning problem that supports the equilibrium

Ljungqvist and Sargent (LS), §7.2.1, pp. 229–230, equations (7.2.11)–(7.2.16).

The planner maximises `∑ βᵗS(Y_t, Y_{t+1})`, where consumer plus producer surplus is
`S(Y, Y') = ∫₀^Y (A₀ − A₁x)dx − .5d(Y' − Y)² = A₀Y − A₁Y²/2 − .5d(Y' − Y)²` (`eq_7_2_11`).
We treat the period function `A₀Y − (a/2)Y²` for a general curvature `a > 0`: `a = A₁` is the
planner, and `a = 2A₁` is the monopolist of Exercise 7.4 (`A₀Y − A₁Y²`).

* For a linear law `Y' = H₀ + H₁Y` with `|H₁| ≤ 1`, solving the equilibrium quadratic
  `dβH₁² − (d(1 + β) + aβ)H₁ + d = 0` with `aH₀ = (1 − H₁)A₀`: the law satisfies the planner's
  Euler equation (7.2.16) (`eq_7_2_16`), is optimal from every `Y₀` (`planner_optimal`), and its
  value satisfies the Bellman equation (7.2.13) (`eq_7_2_13`).
* The value is `V(Y) = A₀²/(2a(1 − β)) − K(Y − Y*)²/2`, `Y* = A₀/a`,
  `K = (a + d(1 − H₁)²)/(1 − βH₁²)` (`planner_value`), whose derivative is the
  Benveniste–Scheinkman formula (7.2.15) `V'(Y) = A₀ − aY + d(Y' − Y)` (`eq_7_2_15`), and the
  Euler equation (7.2.14) holds (`eq_7_2_14`).
* With `y_t = Y_t` the firm's Euler equation (7.2.7) and the planner's (7.2.16) coincide
  (`planner_firm_euler`).
* **The planner's optimal law is the equilibrium law** (p. 230): a linear law with `|H₁| ≤ 1`
  is optimal for the planner from every initial `Y₀` iff it is a fixed point of `M` (with
  `n = 1`) (`planner_iff_ree`).
-/

namespace LS.RecursiveEquilibriumI

open Filter Topology

/-- LS, (7.2.11), p. 229: the area under the demand curve, `∫₀^Y (A₀ − A₁x)dx = A₀Y − A₁Y²/2`. -/
theorem eq_7_2_11 (A0 A1 Y : ℝ) : ∫ x in (0 : ℝ)..Y, (A0 - A1 * x) = A0 * Y - A1 / 2 * Y ^ 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_id.const_mul A1)]
  rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul, sub_zero]
  ring

/-- The period function `A₀Y − (a/2)Y²` (the planner's for `a = A₁`, the monopolist's for
`a = 2A₁`). -/
noncomputable def plannerF (A0 a : ℝ) : Unit → ℝ → ℝ := fun _ Y => A0 * Y - a / 2 * Y ^ 2

/-- A linear law used as the planner's policy. -/
noncomputable def plannerPol (H0 H1 : ℝ) : Unit → ℝ → ℝ := fun _ Y => lawH H0 H1 Y

/-- The planner's value of following the law `H` from `Y`. -/
noncomputable def plannerV (β d A0 a H0 H1 Y : ℝ) : ℝ :=
  qaValue (plannerF A0 a) (fun _ => ()) (plannerPol H0 H1) d β () Y

theorem planner_path (H0 H1 Y0 : ℝ) (t : ℕ) :
    qaPath (fun _ : Unit => ()) (plannerPol H0 H1) () Y0 t = (lawH H0 H1)^[t] Y0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change lawH H0 H1 (qaPath (fun _ : Unit => ()) (plannerPol H0 H1) () Y0 t) = _
    rw [ih, Function.iterate_succ_apply']

theorem planner_qaF (A0 a : ℝ) (t : ℕ) (Y : ℝ) :
    qaF (plannerF A0 a) (fun _ : Unit => ()) () t Y = A0 * Y - a / 2 * Y ^ 2 := rfl

/-- With `aH₀ = (1 − H₁)A₀`, the law is `Y_t = Y* + H₁ᵗ(Y₀ − Y*)`, `Y* = A₀/a`. -/
theorem planner_iterate {A0 a H0 H1 : ℝ} (ha : a ≠ 0) (e : a * H0 = (1 - H1) * A0) (Y0 : ℝ)
    (t : ℕ) : (lawH H0 H1)^[t] Y0 = A0 / a + H1 ^ t * (Y0 - A0 / a) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [lawH]
    have : H0 = (1 - H1) * A0 / a := by rw [eq_div_iff ha]; linarith
    rw [this]
    field_simp
    ring

/-- The algebraic core of the planner's Euler equation along a linear law. -/
theorem planner_euler_alg {β d A0 a H0 H1 : ℝ} (hq : reeQuad 1 β d a H1 = 0)
    (e : a * H0 = (1 - H1) * A0) (ha : a ≠ 0) (Y : ℝ) :
    -d * (lawH H0 H1 Y - Y) + β * (A0 - a * lawH H0 H1 Y +
      d * (lawH H0 H1 (lawH H0 H1 Y) - lawH H0 H1 Y)) = 0 := by
  have h : a * (-d * (lawH H0 H1 Y - Y) + β * (A0 - a * lawH H0 H1 Y +
      d * (lawH H0 H1 (lawH H0 H1 Y) - lawH H0 H1 Y))) = 0 := by
    simp only [reeQuad, lawH] at hq ⊢
    linear_combination (a * Y - A0) * hq - (d + β * a - d * β * H1) * e
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h ha
  · exact h

/-- LS, (7.2.16), p. 230: along the law, `βA₀ + dY_t − [βa + d(1 + β)]Y_{t+1} + dβY_{t+2} = 0`
(`a = A₁`). -/
theorem eq_7_2_16 {β d A0 a H0 H1 : ℝ} (hq : reeQuad 1 β d a H1 = 0)
    (e : a * H0 = (1 - H1) * A0) (ha : a ≠ 0) (Y0 : ℝ) (t : ℕ) :
    β * A0 + d * (lawH H0 H1)^[t] Y0 - (β * a + d * (1 + β)) * (lawH H0 H1)^[t + 1] Y0 +
      d * β * (lawH H0 H1)^[t + 2] Y0 = 0 := by
  have h := planner_euler_alg hq e ha ((lawH H0 H1)^[t] Y0)
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ (t + 1),
    Function.iterate_succ_apply']
  linear_combination h

/-- LS, p. 230: with `y_t = Y_t` (and `n = 1`) the firm's Euler expression (7.2.7) equals the
planner's (7.2.16), for every sequence. -/
theorem planner_firm_euler (β d A0 A1 : ℝ) (Y : ℕ → ℝ) (t : ℕ) :
    -d * (Y (t + 1) - Y t) + β * (A0 - A1 * Y (t + 1) + d * (Y (t + 2) - Y (t + 1))) =
      β * A0 + d * Y t - (β * A1 + d * (1 + β)) * Y (t + 1) + d * β * Y (t + 2) := by
  ring

theorem planner_pb {H0 H1 : ℝ} (hH : |H1| ≤ 1) (Y0 : ℝ) :
    PolyBounded (qaPath (fun _ : Unit => ()) (plannerPol H0 H1) () Y0) := by
  simpa only [← planner_path] using firm_Y_pb H0 hH Y0

theorem planner_R_pb {A0 a d H0 H1 : ℝ} (hH : |H1| ≤ 1) (Y0 : ℝ) :
    PolyBounded (qaR (qaF (plannerF A0 a) (fun _ : Unit => ()) ()) d
      (qaPath (fun _ : Unit => ()) (plannerPol H0 H1) () Y0)) := by
  have hy := planner_pb (H0 := H0) hH Y0
  refine qa_pb_qaR ?_ hy
  simp only [planner_qaF]
  exact qa_pb_sub (qa_pb_mul (qa_pb_const A0) hy)
    (qa_pb_mul (qa_pb_const (a / 2)) (by simpa [sq] using qa_pb_mul hy hy))

/-- The hypotheses of `qa_sufficient` for the planner along a linear law. -/
theorem planner_sufficient {β d A0 a H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (ha : 0 < a) (hH : |H1| ≤ 1) (hq : reeQuad 1 β d a H1 = 0) (e : a * H0 = (1 - H1) * A0)
    (Y0 : ℝ) :
    (∀ y, qaAdmissible β Y0 y → ∀ ε > 0, ∀ᶠ T in atTop,
        qaPartial (qaF (plannerF A0 a) (fun _ : Unit => ()) ()) d β y T ≤
        qaPartial (qaF (plannerF A0 a) (fun _ : Unit => ()) ()) d β
          (qaPath (fun _ : Unit => ()) (plannerPol H0 H1) () Y0) T + ε) ∧
      qaOptimal (qaF (plannerF A0 a) (fun _ : Unit => ()) ()) d β
        (qaPath (fun _ : Unit => ()) (plannerPol H0 H1) () Y0) := by
  set Y := qaPath (fun _ : Unit => ()) (plannerPol H0 H1) () Y0 with hY
  have hy : PolyBounded Y := planner_pb hH Y0
  have hsup : ∀ t b, qaF (plannerF A0 a) (fun _ : Unit => ()) () t b ≤
      qaF (plannerF A0 a) (fun _ : Unit => ()) () t (Y t) + (A0 - a * Y t) * (b - Y t) := by
    intro t b
    simp only [planner_qaF]
    nlinarith [mul_nonneg ha.le (sq_nonneg (b - Y t))]
  have heuler : qaEuler (fun t => A0 - a * Y t) d β Y := by
    intro t
    have h := planner_euler_alg hq e ha.ne' (Y t)
    have h1 : Y (t + 1) = lawH H0 H1 (Y t) := rfl
    have h2 : Y (t + 2) = lawH H0 H1 (lawH H0 H1 (Y t)) := rfl
    simp only [qaShadow, h2, h1]
    linear_combination h
  have hg : Tendsto (fun t => β ^ t * qaShadow (fun t => A0 - a * Y t) d Y t ^ 2) atTop
      (𝓝 0) := by
    refine qa_pb_sq_tendsto hβ0.le hβ1 ?_
    exact qa_pb_add (qa_pb_sub (qa_pb_const A0) (qa_pb_mul (qa_pb_const a) hy))
      (qa_pb_mul (qa_pb_const d) (qa_pb_sub (qa_pb_shift hy) hy))
  have h := qa_sufficient hd.le hβ0.le hsup heuler hg (qa_pb_sq_tendsto hβ0.le hβ1 hy)
  exact ⟨h.2.1, h.2.2 (qa_pb_summable hβ0.le hβ1 (planner_R_pb hH Y0))⟩

/-- LS, p. 230: along a law solving the equilibrium quadratic with `aH₀ = (1 − H₁)A₀`
(`|H₁| ≤ 1`) the planner's path is optimal from every `Y₀`. -/
theorem planner_optimal {β d A0 a H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (ha : 0 < a) (hH : |H1| ≤ 1) (hq : reeQuad 1 β d a H1 = 0) (e : a * H0 = (1 - H1) * A0)
    (Y0 : ℝ) :
    qaOptimal (qaF (plannerF A0 a) (fun _ : Unit => ()) ()) d β
      (qaPath (fun _ : Unit => ()) (plannerPol H0 H1) () Y0) :=
  (planner_sufficient hβ0 hβ1 hd ha hH hq e Y0).2

/-- LS, (7.2.13), p. 229: the planner's value satisfies the Bellman equation
`V(Y) = max_{Y'} {A₀Y − (a/2)Y² − .5d(Y' − Y)² + βV(Y')}`, attained at `Y' = H(Y)`. -/
theorem eq_7_2_13 {β d A0 a H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (ha : 0 < a) (hH : |H1| ≤ 1) (hq : reeQuad 1 β d a H1 = 0) (e : a * H0 = (1 - H1) * A0)
    (Y : ℝ) :
    IsGreatest (Set.range fun Y' => A0 * Y - a / 2 * Y ^ 2 - d / 2 * (Y' - Y) ^ 2 +
        β * plannerV β d A0 a H0 H1 Y') (plannerV β d A0 a H0 H1 Y) ∧
      plannerV β d A0 a H0 H1 Y = A0 * Y - a / 2 * Y ^ 2 - d / 2 * (lawH H0 H1 Y - Y) ^ 2 +
        β * plannerV β d A0 a H0 H1 (lawH H0 H1 Y) := by
  have h := qa_bellman (F := plannerF A0 a) (Γ := fun _ : Unit => ())
    (φ := plannerPol H0 H1) (d := d) (β := β)
    (fun _ y => qa_pb_summable hβ0.le hβ1 (planner_R_pb hH y))
    (fun _ y => qa_pb_sq_tendsto hβ0.le hβ1 (planner_pb hH y))
    (fun _ y => planner_optimal hβ0 hβ1 hd ha hH hq e y) () Y
  exact ⟨h.2, h.1⟩

/-- The planner's value in closed form: `V(Y) = A₀²/(2a(1 − β)) − K(Y − Y*)²/2`, with
`Y* = A₀/a` and `K = (a + d(1 − H₁)²)/(1 − βH₁²)`. -/
theorem planner_value {β d A0 a H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a)
    (hH : |H1| ≤ 1) (e : a * H0 = (1 - H1) * A0) (Y : ℝ) :
    plannerV β d A0 a H0 H1 Y = A0 ^ 2 / (2 * a * (1 - β)) -
      (a + d * (1 - H1) ^ 2) / (1 - β * H1 ^ 2) * (Y - A0 / a) ^ 2 / 2 := by
  have hH2 : H1 ^ 2 ≤ 1 := by nlinarith [abs_le.1 hH]
  have hr0 : 0 ≤ β * H1 ^ 2 := by positivity
  have hr1 : β * H1 ^ 2 < 1 := by nlinarith
  have hG := summable_geometric_of_lt_one hβ0.le hβ1
  have hG2 := summable_geometric_of_lt_one hr0 hr1
  have hterm : ∀ t, β ^ t * qaR (qaF (plannerF A0 a) (fun _ : Unit => ()) ()) d
      (qaPath (fun _ : Unit => ()) (plannerPol H0 H1) () Y) t =
      A0 ^ 2 / (2 * a) * β ^ t -
        ((a + d * (1 - H1) ^ 2) * (Y - A0 / a) ^ 2 / 2) * (β * H1 ^ 2) ^ t := by
    intro t
    simp only [qaR, planner_qaF, planner_path, planner_iterate ha.ne' e]
    field_simp
    ring
  unfold plannerV qaValue
  rw [tsum_congr hterm, (hG.mul_left _).tsum_sub (hG2.mul_left _), tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one hβ0.le hβ1, tsum_geometric_of_lt_one hr0 hr1]
  have h1 : (1 - β) ≠ 0 := by linarith
  have h2 : (1 - β * H1 ^ 2) ≠ 0 := by linarith
  field_simp

/-- LS, (7.2.15), p. 230 (Benveniste–Scheinkman for the planner):
`V'(Y) = A₀ − aY + d(Y' − Y)` with `Y' = H(Y)`. -/
theorem eq_7_2_15 {β d A0 a H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a)
    (hH : |H1| ≤ 1) (hq : reeQuad 1 β d a H1 = 0) (e : a * H0 = (1 - H1) * A0) (Y : ℝ) :
    HasDerivAt (plannerV β d A0 a H0 H1) (A0 - a * Y + d * (lawH H0 H1 Y - Y)) Y := by
  have hH2 : H1 ^ 2 ≤ 1 := by nlinarith [abs_le.1 hH]
  have h2 : 0 < 1 - β * H1 ^ 2 := by nlinarith
  set K := (a + d * (1 - H1) ^ 2) / (1 - β * H1 ^ 2)
  have hf : plannerV β d A0 a H0 H1 = fun Y => A0 ^ 2 / (2 * a * (1 - β)) -
      K * (Y - A0 / a) ^ 2 / 2 := funext (planner_value hβ0 hβ1 ha hH e)
  have hd : HasDerivAt (fun Y => A0 ^ 2 / (2 * a * (1 - β)) - K * (Y - A0 / a) ^ 2 / 2)
      (-(K * (2 * (Y - A0 / a)) / 2)) Y := by
    have h1 : HasDerivAt (fun Y : ℝ => (Y - A0 / a) ^ 2) (2 * (Y - A0 / a)) Y := by
      convert ((hasDerivAt_id' Y).sub_const (A0 / a)).fun_pow 2 using 1
      norm_num
    exact ((h1.const_mul K).div_const 2).const_sub _
  rw [hf]
  convert hd using 1
  have hK : K = a + d * (1 - H1) := by
    simp only [K]
    rw [div_eq_iff h2.ne']
    simp only [reeQuad] at hq
    linear_combination (-H1) * hq
  have hH0 : H0 = (1 - H1) * A0 / a := by rw [eq_div_iff ha.ne']; linarith
  rw [hK]
  simp only [lawH, hH0]
  field_simp
  ring

/-- LS, (7.2.14), p. 229: the planner's Euler equation `−d(Y' − Y) + βV'(Y') = 0` at
`Y' = H(Y)`. -/
theorem eq_7_2_14 {β d A0 a H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a)
    (hH : |H1| ≤ 1) (hq : reeQuad 1 β d a H1 = 0) (e : a * H0 = (1 - H1) * A0) (Y : ℝ) :
    -d * (lawH H0 H1 Y - Y) + β * deriv (plannerV β d A0 a H0 H1) (lawH H0 H1 Y) = 0 := by
  rw [(eq_7_2_15 hβ0 hβ1 ha hH hq e _).deriv]
  exact planner_euler_alg hq e ha.ne' Y

/-- LS, p. 230: **the planner's optimal law is the equilibrium law.** A linear law
`Y' = H₀ + H₁Y` with `|H₁| ≤ 1` is optimal for the planner (`a = A₁`) from every `Y₀` iff it is
a fixed point of `M` with `n = 1`, i.e. a rational expectations equilibrium. -/
theorem planner_iff_ree {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hA1 : 0 < A1) (hH : |H1| ≤ 1) :
    (∀ Y0, qaOptimal (qaF (plannerF A0 A1) (fun _ : Unit => ()) ()) d β
      (qaPath (fun _ : Unit => ()) (plannerPol H0 H1) () Y0)) ↔
      mapM 1 β d A0 A1 (H0, H1) = (H0, H1) := by
  rw [ree_iff one_pos hβ0 hβ1 hd hA1 hH]
  constructor
  · intro hopt
    have heul : ∀ Y0, -d * (lawH H0 H1 Y0 - Y0) + β * (A0 - A1 * lawH H0 H1 Y0 +
        d * (lawH H0 H1 (lawH H0 H1 Y0) - lawH H0 H1 Y0)) = 0 := by
      intro Y0
      have hy := planner_pb (H0 := H0) hH Y0
      have h := qa_euler_necessary (p := fun t => A0 - A1 *
        qaPath (fun _ : Unit => ()) (plannerPol H0 H1) () Y0 t) hβ0 (fun t => by
          change HasDerivAt (fun Y => A0 * Y - A1 / 2 * Y ^ 2) _ _
          have h1 : HasDerivAt (fun x : ℝ => x ^ 2)
              (2 * qaPath (fun _ : Unit => ()) (plannerPol H0 H1) () Y0 t)
              (qaPath (fun _ : Unit => ()) (plannerPol H0 H1) () Y0 t) := by
            simpa using hasDerivAt_pow 2 _
          convert ((hasDerivAt_id' _).const_mul A0).sub (h1.const_mul (A1 / 2)) using 1
          ring)
        (qa_pb_sq_tendsto hβ0.le hβ1 hy) (qa_pb_summable hβ0.le hβ1 (planner_R_pb hH Y0))
        (hopt Y0) 0
      simp only [qaShadow, zero_add] at h
      have e1 : qaPath (fun _ : Unit => ()) (plannerPol H0 H1) () Y0 1 = lawH H0 H1 Y0 := rfl
      have e2 : qaPath (fun _ : Unit => ()) (plannerPol H0 H1) () Y0 2 =
        lawH H0 H1 (lawH H0 H1 Y0) := rfl
      have e0 : qaPath (fun _ : Unit => ()) (plannerPol H0 H1) () Y0 0 = Y0 := rfl
      rw [e0, e1, e2] at h
      linarith
    have h0 := heul 0
    have h1 := heul 1
    simp only [lawH] at h0 h1
    have hq : reeQuad 1 β d A1 H1 = 0 := by
      simp only [reeQuad]; linear_combination h1 - h0
    refine ⟨hq, ?_⟩
    have hK : 0 < d * (1 - β * H1) + β * A1 := by
      have := firm_one_sub_ne hβ0 hβ1 hH; positivity
    rw [eq_div_iff hA1.ne']
    have e3 : (H0 * A1 - (1 - H1) * A0) * (d * (1 - β * H1) + β * A1) = 0 := by
      simp only [reeQuad] at hq
      linear_combination (-A1) * h0 - A0 * hq
    rcases mul_eq_zero.1 e3 with h | h
    · linarith
    · linarith
  · rintro ⟨hq, e⟩
    have e' : A1 * H0 = (1 - H1) * A0 := by rw [e]; field_simp
    exact fun Y0 => planner_optimal hβ0 hβ1 hd hA1 hH hq e' Y0

end LS.RecursiveEquilibriumI

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Recursive competitive equilibrium in general

Ljungqvist and Sargent (LS), §7.3, pp. 231–232, equations (7.3.1)–(7.3.6), following Prescott
and Mehra (1980).

A representative agent with individual state `x`, facing the market state `X` (the same
variables chosen by "the market", so of the same type) and nature's state `Z`, chooses `u` to
solve the Bellman equation (7.3.1) subject to `x' = g(x, X, Z, u)` (7.3.2), the perceived
aggregate law `X' = G(X, Z)` (7.3.3) and `Z' = ζ(Z)` (7.3.4); its decision rule is
`u = h(x, X, Z)` (7.3.5). Imposing `x = X` after optimisation gives the actual law
`G_A(X, Z) = g(X, X, Z, h(X, X, Z))` (7.3.6).

* `RCEModel`, `RCEModel.SolvesBellman` (7.3.1)–(7.3.5), `RCEModel.actualLaw` (7.3.6) and the
  definition of a recursive competitive equilibrium, `RCEModel.IsRCE`: `h` solves the agent's
  problem given `G`, and `G_A = G`.
* The equilibrium makes `G` an outcome: `G` is determined by `h` (`rce_G_outcome`).
* The adjustment-cost industry of §7.2 is an instance (`firmModel`): for a fixed point of `M`
  (with `n = 1`) the firm's policy is an RCE in the general sense (`firmModel_isRCE`), and one
  exists (`firmModel_rce_exists`).
-/

namespace LS.RecursiveEquilibriumI

/-- The environment of LS §7.3: return `R(x, X, Z, u)`, individual law `g(x, X, Z, u)`, nature's
law `ζ`, discount factor `β`. The individual and market states share the type `S`. -/
structure RCEModel (S Z U : Type*) where
  /-- the one-period return `R(x, X, Z, u)` -/
  R : S → S → Z → U → ℝ
  /-- the individual law `x' = g(x, X, Z, u)` (7.3.2) -/
  g : S → S → Z → U → S
  /-- nature's law `Z' = ζ(Z)` (7.3.4) -/
  ζ : Z → Z
  /-- the discount factor -/
  β : ℝ

variable {S Z U : Type*}

/-- LS, (7.3.1)–(7.3.5), p. 231: given the perceived law `G` (7.3.3), `v` satisfies the
Bellman equation `v(x, X, Z) = max_u {R(x, X, Z, u) + βv(g(x, X, Z, u), G(X, Z), ζ(Z))}` and the
decision rule `h` attains the maximum. -/
def RCEModel.SolvesBellman (M : RCEModel S Z U) (G : S → Z → S) (v : S → S → Z → ℝ)
    (h : S → S → Z → U) : Prop :=
  ∀ x X z, IsGreatest (Set.range fun u => M.R x X z u + M.β * v (M.g x X z u) (G X z) (M.ζ z))
      (v x X z) ∧
    v x X z = M.R x X z (h x X z) + M.β * v (M.g x X z (h x X z)) (G X z) (M.ζ z)

/-- LS, (7.3.6), p. 231: the actual law `G_A(X, Z) = g(X, X, Z, h(X, X, Z))`. -/
def RCEModel.actualLaw (M : RCEModel S Z U) (h : S → S → Z → U) : S → Z → S :=
  fun X z => M.g X X z (h X X z)

/-- LS, p. 231: a recursive competitive equilibrium is a policy `h`, an actual law `G_A` and a
perceived law `G` such that (a) given `G`, `h` solves the agent's problem, and (b) `G_A = G`. -/
def RCEModel.IsRCE (M : RCEModel S Z U) (G : S → Z → S) (h : S → S → Z → U) : Prop :=
  (∃ v, M.SolvesBellman G v h) ∧ M.actualLaw h = G

/-- LS, p. 232: "the equilibrium concept makes `G` an outcome": in an RCE the perceived law is
the actual law implied by the policy, so it contributes no free parameters. -/
theorem rce_G_outcome {M : RCEModel S Z U} {G G' : S → Z → S} {h : S → S → Z → U}
    (hG : M.IsRCE G h) (hG' : M.IsRCE G' h) : G = G' :=
  hG.2.symm.trans hG'.2

/-- The adjustment-cost industry of §7.2 as an RCE model: `x = y`, `X = Y`, no exogenous state,
`u = y'`, `R = A₀y − A₁yY − .5d(y' − y)²`, `g(x, X, Z, u) = u`. -/
noncomputable def firmModel (β d A0 A1 : ℝ) : RCEModel ℝ Unit ℝ where
  R := fun x X _ u => firmReturn d A0 A1 x X u
  g := fun _ _ _ u => u
  ζ := fun _ => ()
  β := β

/-- LS, pp. 228 and 231: the §7.2 equilibrium is a recursive competitive equilibrium in the sense
of §7.3: with `(H₀, H₁)` a fixed point of `M` (`n = 1`, `|H₁| ≤ 1`), the perceived law
`G(X) = H₀ + H₁X` and the firm's policy form an RCE. -/
theorem firmModel_isRCE {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (hfix : mapM 1 β d A0 A1 (H0, H1) = (H0, H1)) :
    (firmModel β d A0 A1).IsRCE (fun X _ => lawH H0 H1 X)
      (fun x X _ => firmH β d A0 A1 H0 H1 x X) := by
  refine ⟨⟨fun x X _ => firmV β d A0 A1 H0 H1 x X, fun x X _ => ?_⟩, ?_⟩
  · exact eq_7_2_5 hβ0 hβ1 hd hH x X
  · funext X z
    have h := eq_7_2_10 one_ne_zero β d A0 A1 H0 H1 X
    rw [hfix, div_one, one_mul] at h
    exact h

/-- An RCE of the §7.2 model exists in the sense of §7.3. -/
theorem firmModel_rce_exists {β d A0 A1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hA1 : 0 < A1) : ∃ G h, (firmModel β d A0 A1).IsRCE G h := by
  obtain ⟨⟨H0, H1⟩, ⟨hH, hfix, -⟩, -⟩ := ree_exists_unique (A0 := A0) one_pos hβ0 hβ1 hd hA1
  exact ⟨_, _, firmModel_isRCE hβ0 hβ1 hd hH hfix⟩

end LS.RecursiveEquilibriumI

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Equilibrium human capital accumulation: time to build

Ljungqvist and Sargent (LS), §7.4, pp. 232–234, equations (7.4.1)–(7.4.6).

A stock `K` depreciates at rate `1 − δ` and receives an inflow `q_s` (`stock`):
`K_{s+1} = δK_s + q_s`. With a time-to-build lag `L`, the inflow at `s ≥ L` is the decision
`n_{s−L}` and the first `L` inflows are given (`inflow`, `ttbStock`). For the schooling model
(7.4.1), `N_{t+1} = δN_t + n_{t−3}`, so `L = 3`; §7.5 uses `L = 0` and `L = 2`.

* (7.4.1) and the planner's state `X_t = [θ_t, N_{t+3}]`: `N_{t+4} = δN_{t+3} + n_t`
  (`eq_7_4_1`), and the AR(1) forecast `θ_{t+j} = ρʲθ_t + σ∑ρ^{j−1−i}ε_{t+1+i}`
  (`eq_7_4_1_theta`).
* **(7.4.5), corrected**: for `j ≥ 3`,
  `N_{t+j} = δ^{j−3}N_{t+3} + ∑_{i=0}^{j−4} δ^{j−4−i}n_{t+i}` (`eq_7_4_5`). The book prints
  `N_{t+1}` for `N_{t+3}` and `δ^{j−3}` for the coefficient `δ^{j−5}` of `n_{t+1}`; both are false
  (`eq_7_4_5_printed_false`, `eq_7_4_5_coeff`).
* The marginal value of an entrant: raising `n_t` by `ε` raises `∑βˢw_sN_s` by
  `εβᵗ·β⁴∑_j(βδ)ʲw_{t+j+4}` (`ttb_pv_perturb`, `eq_7_4_5_deriv`); this is the book's formula
  for the date-`t` value, discounted to date 0.
* The firm's first-order condition (7.4.3) `w_t = f₁ − f₂N_t + θ_t` characterises its optimum
  (`eq_7_4_3`); the household's (7.4.6) `n_t = d⁻¹β⁴∑(βδ)ʲw_{t+j+4}` is necessary for its optimum
  (`eq_7_4_6`), with a proved instance (`hh_optimal_zero_wage`).
* The shadow wage `w̃_t = f₁ − f₂N_t + θ_t` is affine, not linear, in
  `X̃_t = [θ_t, N_t, n_{t−1}, n_{t−2}, n_{t−3}]`: `w̃_t = S_wX̃_t` needs a constant in the state
  when `f₁ ≠ 0` (`eq_7_4_2_shadow_affine`).

**Departure.** The text's problems are stochastic, with `E_t`. We work with a given (perfect
foresight) wage sequence; by certainty equivalence (LS §5.3) the linear first-order conditions
hold with `w_{t+j}` replaced by `E_tw_{t+j}`.
-/

namespace LS.RecursiveEquilibriumI

open Filter Topology

/-- A stock with inflows: `K_0 = K₀`, `K_{s+1} = δK_s + q_s`. -/
noncomputable def stock (δ K0 : ℝ) (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => K0
  | s + 1 => δ * stock δ K0 q s + q s

/-- The inflow with time-to-build lag `L`: the given `pre_s` for `s < L`, the decision `n_{s−L}`
for `s ≥ L`. -/
def inflow (L : ℕ) (pre n : ℕ → ℝ) (s : ℕ) : ℝ := if s < L then pre s else n (s - L)

/-- The stock with lag `L`: `K_{s+1} = δK_s + n_{s−L}`. -/
noncomputable def ttbStock (δ K0 : ℝ) (L : ℕ) (pre n : ℕ → ℝ) : ℕ → ℝ :=
  stock δ K0 (inflow L pre n)

/-- `K_{a+k} = δᵏK_a + ∑_{i<k} δ^{k−1−i}q_{a+i}`. -/
theorem stock_shift (δ K0 : ℝ) (q : ℕ → ℝ) (a k : ℕ) :
    stock δ K0 q (a + k) = δ ^ k * stock δ K0 q a +
      ∑ i ∈ Finset.range k, δ ^ (k - 1 - i) * q (a + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc]
    change δ * stock δ K0 q (a + k) + q (a + k) = _
    rw [ih, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have : ∀ i ∈ Finset.range k, δ * (δ ^ (k - 1 - i) * q (a + i)) =
        δ ^ (k + 1 - 1 - i) * q (a + i) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [← mul_assoc, ← pow_succ']
      congr 2
      omega
    rw [Finset.sum_congr rfl this]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, pow_succ]
    ring

/-- LS, (7.4.1), p. 232: the law `N_{t+4} = δN_{t+3} + n_t` (`L = 3`): the second component of
the planner's state `X_t = [θ_t, N_{t+3}]` moves linearly with the control `n_t`. -/
theorem eq_7_4_1 (δ N0 : ℝ) (pre n : ℕ → ℝ) (t : ℕ) :
    ttbStock δ N0 3 pre n (t + 4) = δ * ttbStock δ N0 3 pre n (t + 3) + n t := by
  change δ * ttbStock δ N0 3 pre n (t + 3) + inflow 3 pre n (t + 3) = _
  simp [inflow]

/-- LS, (7.4.1), p. 232: the shock `θ_{t+1} = ρθ_t + σε_{t+1}` satisfies
`θ_{t+j} = ρʲθ_t + σ∑_{i<j} ρ^{j−1−i}ε_{t+1+i}`, so its forecast from `t` is `ρʲθ_t` when the
shocks have mean zero. -/
theorem eq_7_4_1_theta (ρ σ : ℝ) (θ ε : ℕ → ℝ) (hθ : ∀ t, θ (t + 1) = ρ * θ t + σ * ε (t + 1))
    (t j : ℕ) :
    θ (t + j) = ρ ^ j * θ t + σ * ∑ i ∈ Finset.range j, ρ ^ (j - 1 - i) * ε (t + 1 + i) := by
  have hst : ∀ s, θ s = stock ρ (θ 0) (fun s => σ * ε (s + 1)) s := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => rw [hθ, ih]; rfl
  rw [hst, hst t, stock_shift, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show t + i + 1 = t + 1 + i by ring]
  ring

/-- LS, (7.4.5), p. 233, **corrected**: for `j = k + 3 ≥ 3`,
`N_{t+j} = δ^{j−3}N_{t+3} + ∑_{i=0}^{j−4} δ^{j−4−i}n_{t+i}`. -/
theorem eq_7_4_5 (δ N0 : ℝ) (pre n : ℕ → ℝ) (t k : ℕ) :
    ttbStock δ N0 3 pre n (t + 3 + k) = δ ^ k * ttbStock δ N0 3 pre n (t + 3) +
      ∑ i ∈ Finset.range k, δ ^ (k - 1 - i) * n (t + i) := by
  rw [ttbStock, stock_shift]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inflow, show ¬ (t + 3 + i < 3) by omega, ↓reduceIte,
    show t + 3 + i - 3 = t + i by omega]

/-- LS, (7.4.5), p. 233, **as printed, false**: the printed leading term `δ^{j−3}N_{t+1}` is
wrong. With `δ = 1/2`, `N₀ = 1` and no entrants, `N₄ = 1/16` while the printed formula gives
`δN₁ = 1/4` (`t = 0`, `j = 4`). -/
theorem eq_7_4_5_printed_false :
    ttbStock (1 / 2) 1 3 0 0 (0 + 4) ≠ (1 / 2) ^ (4 - 3) * ttbStock (1 / 2) 1 3 0 0 (0 + 1) +
      ∑ i ∈ Finset.range (4 - 3), (1 / 2 : ℝ) ^ (4 - 4 - i) * (0 : ℕ → ℝ) (0 + i) := by
  norm_num [ttbStock, stock, inflow]

/-- Perturbing the inflow at `i₀` by `ε` raises `K_s` by `εδ^{s−1−i₀}` for `s > i₀`. -/
theorem stock_perturb (δ K0 : ℝ) (q : ℕ → ℝ) (i0 : ℕ) (ε : ℝ) (s : ℕ) :
    stock δ K0 (Function.update q i0 (q i0 + ε)) s =
      stock δ K0 q s + ε * (if i0 < s then δ ^ (s - 1 - i0) else 0) := by
  induction s with
  | zero => simp [stock]
  | succ s ih =>
    change δ * stock δ K0 (Function.update q i0 (q i0 + ε)) s +
      Function.update q i0 (q i0 + ε) s = δ * stock δ K0 q s + q s + _
    rw [ih]
    rcases lt_trichotomy s i0 with h | h | h
    · rw [Function.update_of_ne h.ne]
      simp only [show ¬ i0 < s by omega, show ¬ i0 < s + 1 by omega, ↓reduceIte]
      ring
    · subst h
      simp only [Function.update_self, lt_irrefl, ↓reduceIte, lt_add_iff_pos_right,
        Nat.lt_one_iff, pos_of_gt, show s + 1 - 1 - s = 0 by omega, pow_zero]
      ring
    · rw [Function.update_of_ne h.ne']
      simp only [h, show i0 < s + 1 by omega, ↓reduceIte]
      rw [show s + 1 - 1 - i0 = s - 1 - i0 + 1 by omega, pow_succ]
      ring

/-- Perturbing the decision `n_t` by `ε` perturbs the lagged inflow at `t + L`. -/
theorem inflow_update (L : ℕ) (pre n : ℕ → ℝ) (t : ℕ) (ε : ℝ) :
    inflow L pre (Function.update n t (n t + ε)) =
      Function.update (inflow L pre n) (t + L) (inflow L pre n (t + L) + ε) := by
  funext s
  by_cases hs : s = t + L
  · subst hs
    simp [inflow]
  · rw [Function.update_of_ne hs]
    simp only [inflow]
    split_ifs with h
    · rfl
    · rw [Function.update_of_ne (by omega)]

/-- With lag `L`, raising `n_t` by `ε` raises `K_s` by `εδ^{s−1−t−L}` for `s > t + L`. -/
theorem ttb_perturb (δ K0 : ℝ) (L : ℕ) (pre n : ℕ → ℝ) (t : ℕ) (ε : ℝ) (s : ℕ) :
    ttbStock δ K0 L pre (Function.update n t (n t + ε)) s = ttbStock δ K0 L pre n s +
      ε * (if t + L < s then δ ^ (s - 1 - (t + L)) else 0) := by
  rw [ttbStock, inflow_update, stock_perturb]
  rfl

/-- LS, (7.4.5), p. 233: the coefficient of `n_{t+1}` in `N_{t+j}` is `δ^{j−5}`, not the printed
`δ^{j−3}`: raising `n_1` by one raises `N_5` by `δ⁰ = 1` (`t = 0`, `j = 5`), while the printed
coefficient is `δ²`, which differs from `1` for `δ ∈ (0, 1)`. -/
theorem eq_7_4_5_coeff (δ N0 : ℝ) (pre n : ℕ → ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ttbStock δ N0 3 pre (Function.update n 1 (n 1 + 1)) 5 - ttbStock δ N0 3 pre n 5 = δ ^ (5 - 5)
      ∧ δ ^ (5 - 3) ≠ δ ^ (5 - 5) := by
  refine ⟨?_, ?_⟩
  · rw [ttb_perturb]; norm_num
  · rw [show 5 - 3 = 2 from rfl, show 5 - 5 = 0 from rfl, pow_zero]
    exact ne_of_lt (by nlinarith)

/-- The marginal value of a decision (LS p. 233): raising `n_t` by `ε` raises `∑ βˢw_sK_s` by
`εβ^{t+L+1}∑_k (βδ)ᵏw_{t+L+1+k}`, given the summability of both series. -/
theorem ttb_pv_perturb {β δ K0 : ℝ} {L : ℕ} {pre n w : ℕ → ℝ} (t : ℕ) (ε : ℝ)
    (hS : Summable fun s => β ^ s * w s * ttbStock δ K0 L pre n s)
    (hD : Summable fun k => (β * δ) ^ k * w (t + L + 1 + k)) :
    Summable (fun s => β ^ s * w s * ttbStock δ K0 L pre (Function.update n t (n t + ε)) s) ∧
    ∑' s, β ^ s * w s * ttbStock δ K0 L pre (Function.update n t (n t + ε)) s =
      ∑' s, β ^ s * w s * ttbStock δ K0 L pre n s +
        ε * (β ^ (t + L + 1) * ∑' k, (β * δ) ^ k * w (t + L + 1 + k)) := by
  set c : ℕ → ℝ := fun s => β ^ s * w s * (if t + L < s then δ ^ (s - 1 - (t + L)) else 0)
  have hshift : (fun k => c (k + (t + L + 1))) =
      fun k => β ^ (t + L + 1) * ((β * δ) ^ k * w (t + L + 1 + k)) := by
    funext k
    simp only [c, show t + L < k + (t + L + 1) by omega, ↓reduceIte]
    rw [show k + (t + L + 1) - 1 - (t + L) = k by omega,
      show k + (t + L + 1) = t + L + 1 + k by ring, pow_add, mul_pow]
    ring
  have hc : Summable c := by
    refine (summable_nat_add_iff (t + L + 1)).1 ?_
    rw [hshift]; exact hD.mul_left _
  have hc0 : ∑ i ∈ Finset.range (t + L + 1), c i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [c, show ¬ (t + L < i) by have := Finset.mem_range.1 hi; omega, ↓reduceIte,
        mul_zero]
  have htc : ∑' s, c s = β ^ (t + L + 1) * ∑' k, (β * δ) ^ k * w (t + L + 1 + k) := by
    rw [← hc.sum_add_tsum_nat_add (t + L + 1), hc0, zero_add, hshift, tsum_mul_left]
  have hterm : (fun s => β ^ s * w s * ttbStock δ K0 L pre (Function.update n t (n t + ε)) s) =
      fun s => β ^ s * w s * ttbStock δ K0 L pre n s + ε * c s := by
    funext s; rw [ttb_perturb]; simp only [c]; ring
  rw [hterm]
  refine ⟨hS.add (hc.mul_left ε), ?_⟩
  rw [hS.tsum_add (hc.mul_left ε), tsum_mul_left, htc]

/-- LS, p. 233: `∂(∑ βʲw_{t+j}N_{t+j})/∂n_t = β⁴∑_j (βδ)ʲw_{t+j+4}`, stated for the date-0 value
`∑ βˢw_sN_s`, whose derivative in `n_t` is `βᵗ` times the book's expression. -/
theorem eq_7_4_5_deriv {β δ N0 : ℝ} {pre n w : ℕ → ℝ} (t : ℕ)
    (hS : Summable fun s => β ^ s * w s * ttbStock δ N0 3 pre n s)
    (hD : Summable fun k => (β * δ) ^ k * w (t + 3 + 1 + k)) :
    HasDerivAt (fun ε => ∑' s, β ^ s * w s * ttbStock δ N0 3 pre (Function.update n t (n t + ε)) s)
      (β ^ t * (β ^ 4 * ∑' k, (β * δ) ^ k * w (t + k + 4))) 0 := by
  have hf : (fun ε => ∑' s, β ^ s * w s * ttbStock δ N0 3 pre (Function.update n t (n t + ε)) s) =
      fun ε => ∑' s, β ^ s * w s * ttbStock δ N0 3 pre n s +
        ε * (β ^ (t + 3 + 1) * ∑' k, (β * δ) ^ k * w (t + 3 + 1 + k)) :=
    funext fun ε => (ttb_pv_perturb t ε hS hD).2
  rw [hf]
  have e : β ^ (t + 3 + 1) * ∑' k, (β * δ) ^ k * w (t + 3 + 1 + k) =
      β ^ t * (β ^ 4 * ∑' k, (β * δ) ^ k * w (t + k + 4)) := by
    rw [show t + 3 + 1 = t + 4 by ring, pow_add]
    simp only [show ∀ k, t + 4 + k = t + k + 4 from fun k => by ring]
    ring
  rw [← e]
  set C := β ^ (t + 3 + 1) * ∑' k, (β * δ) ^ k * w (t + 3 + 1 + k)
  have h := ((hasDerivAt_id' (0 : ℝ)).mul_const C).const_add
    (∑' s, β ^ s * w s * ttbStock δ N0 3 pre n s)
  rw [one_mul] at h
  exact h

/-- LS, (7.4.3), p. 233: the firm's period problem `max_N (f₁ + θ)N − (f₂/2)N² − wN` (`f₂ > 0`) is
solved by `N` iff `w = f₁ − f₂N + θ`, the inverse demand for labor. -/
theorem eq_7_4_3 {f1 f2 θ w N : ℝ} (hf2 : 0 < f2) :
    (∀ N', (f1 + θ) * N' - f2 / 2 * N' ^ 2 - w * N' ≤ (f1 + θ) * N - f2 / 2 * N ^ 2 - w * N) ↔
      w = f1 - f2 * N + θ := by
  constructor
  · intro h
    have h1 := h (N + (f1 - f2 * N + θ - w) / f2)
    have h2 : (f1 + θ) * (N + (f1 - f2 * N + θ - w) / f2) -
        f2 / 2 * (N + (f1 - f2 * N + θ - w) / f2) ^ 2 - w * (N + (f1 - f2 * N + θ - w) / f2) =
        (f1 + θ) * N - f2 / 2 * N ^ 2 - w * N + (f1 - f2 * N + θ - w) ^ 2 / (2 * f2) := by
      field_simp; ring
    rw [h2] at h1
    have h3 : (f1 - f2 * N + θ - w) ^ 2 / (2 * f2) ≤ 0 := by linarith
    have h5 : 0 ≤ (f1 - f2 * N + θ - w) ^ 2 / (2 * f2) := by positivity
    have h4 := le_antisymm h3 h5
    rw [div_eq_zero_iff] at h4
    rcases h4 with h4 | h4
    · have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h4
      linarith
    · linarith
  · intro hw N'
    subst hw
    nlinarith [mul_nonneg hf2.le (sq_nonneg (N' - N))]

/-- The household's objective (7.4.4) (perfect foresight): `∑ βˢ(w_sN_s − (d/2)n_s²)`, with
`N` the stock (7.4.1) built from the entrants `n` (lag 3, pre-sample inflows `pre`). -/
noncomputable def hhObj (β δ d N0 : ℝ) (pre w n : ℕ → ℝ) : ℝ :=
  ∑' s, β ^ s * (w s * ttbStock δ N0 3 pre n s - d / 2 * n s ^ 2)

/-- The entrants `n*` are optimal for the household: no entrant plan with summable objective
does better. -/
def HHOptimal (β δ d N0 : ℝ) (pre w ns : ℕ → ℝ) : Prop :=
  ∀ n : ℕ → ℝ, Summable (fun s => β ^ s * (w s * ttbStock δ N0 3 pre n s - d / 2 * n s ^ 2)) →
    hhObj β δ d N0 pre w n ≤ hhObj β δ d N0 pre w ns

/-- LS, (7.4.6), p. 234: the household's first-order condition
`n_t = d⁻¹β⁴∑_j (βδ)ʲw_{t+j+4}` is necessary for an optimum with summable objective. -/
theorem eq_7_4_6 {β δ d N0 : ℝ} {pre w ns : ℕ → ℝ} (hβ : 0 < β) (hd : 0 < d)
    (hopt : HHOptimal β δ d N0 pre w ns)
    (hS : Summable fun s => β ^ s * w s * ttbStock δ N0 3 pre ns s)
    (hn : Summable fun s => β ^ s * ns s ^ 2)
    (hD : ∀ t, Summable fun k => (β * δ) ^ k * w (t + 3 + 1 + k)) (t : ℕ) :
    ns t = d⁻¹ * (β ^ 4 * ∑' k, (β * δ) ^ k * w (t + 3 + 1 + k)) := by
  set D := β ^ 4 * ∑' k, (β * δ) ^ k * w (t + 3 + 1 + k)
  set ε := (D - d * ns t) / d
  set n := Function.update ns t (ns t + ε)
  obtain ⟨hS', hpv⟩ := ttb_pv_perturb (pre := pre) t ε hS (hD t)
  have hsq : ∀ s, β ^ s * n s ^ 2 = β ^ s * ns s ^ 2 +
      (if s = t then β ^ t * ((ns t + ε) ^ 2 - ns t ^ 2) else 0) := by
    intro s
    by_cases h : s = t
    · subst h; simp [n]; ring
    · simp [n, h]
  have hfin : Summable fun s => (if s = t then β ^ t * ((ns t + ε) ^ 2 - ns t ^ 2) else 0) :=
    summable_of_ne_finset_zero (s := {t}) fun s hs => by simp at hs; simp [hs]
  have hn' : Summable fun s => β ^ s * n s ^ 2 := by
    simp only [hsq]; exact hn.add hfin
  have hobj : ∀ m : ℕ → ℝ, Summable (fun s => β ^ s * w s * ttbStock δ N0 3 pre m s) →
      Summable (fun s => β ^ s * m s ^ 2) →
      Summable (fun s => β ^ s * (w s * ttbStock δ N0 3 pre m s - d / 2 * m s ^ 2)) ∧
      hhObj β δ d N0 pre w m = ∑' s, β ^ s * w s * ttbStock δ N0 3 pre m s -
        d / 2 * ∑' s, β ^ s * m s ^ 2 := by
    intro m h1 h2
    have e : (fun s => β ^ s * (w s * ttbStock δ N0 3 pre m s - d / 2 * m s ^ 2)) =
        fun s => β ^ s * w s * ttbStock δ N0 3 pre m s - d / 2 * (β ^ s * m s ^ 2) := by
      funext s; ring
    refine ⟨by rw [e]; exact h1.sub (h2.mul_left _), ?_⟩
    rw [hhObj, e, h1.tsum_sub (h2.mul_left _), tsum_mul_left]
  obtain ⟨hs1, ho1⟩ := hobj n hS' hn'
  obtain ⟨-, ho2⟩ := hobj ns hS hn
  have hle := hopt n hs1
  rw [ho1, ho2, hpv] at hle
  have htsq : ∑' s, β ^ s * n s ^ 2 = ∑' s, β ^ s * ns s ^ 2 +
      β ^ t * ((ns t + ε) ^ 2 - ns t ^ 2) := by
    rw [tsum_congr hsq, hn.tsum_add hfin, tsum_ite_eq]
  rw [htsq] at hle
  -- the gain is `βᵗ(D − dn_t)²/(2d) ≤ 0`
  have hbt : 0 < β ^ t := pow_pos hβ t
  have hgain : ε * (β ^ (t + 3 + 1) * ∑' k, (β * δ) ^ k * w (t + 3 + 1 + k)) -
      d / 2 * (β ^ t * ((ns t + ε) ^ 2 - ns t ^ 2)) = β ^ t * (D - d * ns t) ^ 2 / (2 * d) := by
    simp only [ε, D, pow_add]
    field_simp
    ring
  have h0 : β ^ t * (D - d * ns t) ^ 2 / (2 * d) ≤ 0 := by linarith
  have h0' : 0 ≤ β ^ t * (D - d * ns t) ^ 2 / (2 * d) := by positivity
  have h1 := le_antisymm h0 h0'
  rw [div_eq_zero_iff, mul_eq_zero] at h1
  have h2 : D = d * ns t := by
    rcases h1 with (h | h) | h
    · exact absurd h hbt.ne'
    · have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h
      linarith
    · linarith
  field_simp
  linarith

/-- A proved instance of household optimality: with zero wages, no entrants is optimal (and
(7.4.6) gives `n_t = 0`). -/
theorem hh_optimal_zero_wage {β δ d N0 : ℝ} (hβ : 0 ≤ β) (hd : 0 ≤ d) (pre : ℕ → ℝ) :
    HHOptimal β δ d N0 pre 0 0 := by
  intro n hn
  simp only [hhObj, Pi.zero_apply, zero_mul, zero_sub, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, sub_zero, tsum_zero]
  refine tsum_nonpos fun s => ?_
  have := mul_nonneg (pow_nonneg hβ s) (mul_nonneg hd (sq_nonneg (n s)))
  nlinarith

/-- LS, p. 233: the shadow wage `w̃ = f₁ − f₂N_t + θ_t` is affine in
`X̃_t = [θ_t, N_t, n_{t−1}, n_{t−2}, n_{t−3}]`; when `f₁ ≠ 0` no selector `S_w` gives
`w̃_t = S_wX̃_t` without a constant in the state. -/
theorem eq_7_4_2_shadow_affine {f1 f2 : ℝ} (hf1 : f1 ≠ 0) :
    ¬ ∃ Sw : Fin 5 → ℝ, ∀ X : Fin 5 → ℝ, Sw ⬝ᵥ X = f1 - f2 * X 1 + X 0 := by
  rintro ⟨Sw, h⟩
  have := h 0
  simp at this
  exact hf1 this.symm

end LS.RecursiveEquilibriumI

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Equilibrium occupational choice

Ljungqvist and Sargent (LS), §7.5, pp. 234–238, equations (7.5.1)–(7.5.11).

Unskilled labor `U` takes one period of training and skilled labor `S` three (the book's
sentence on p. 235 swaps the two labels; see below):
`U_{t+1} = δ_UU_t + n_{Ut}` and `S_{t+1} = δ_SS_t + n_{S,t−2}` (7.5.2), with
`n_{Ut} + n_{St} = n_t` (7.5.3). In the notation of `TimeToBuild`, `U` has lag `L = 0` and `S`
has lag `L = 2`.

* **Present values (p. 236).** If the state follows `X_{t+1} = MX_t` (`M = A − BF`, forecasts
  of the stochastic system) and wages are `w̃_{t+j} = S_wM^jX_t`, then for
  `ρ(βδM) < 1`: `β∑_{j≥1}(βδ_U)^{j−1}S_UM^jX = βS_U(I − βδ_UM)⁻¹MX` (`eq_7_5_pv_unskilled`) and
  `β³∑_{j≥3}(βδ_S)^{j−3}S_SM^jX = β³S_S(I − βδ_SM)⁻¹M³X` (`eq_7_5_pv_skilled`), by the Neumann
  series.
* The firm's static problem (7.5.8) is solved iff wages equal marginal products
  `w = f₁ − f₂[U; S]` (the shadow wages (7.5.7)) for symmetric positive semidefinite `f₂`
  (`eq_7_5_8`).
* **The family's first-order condition** (p. 237): at an optimum of (7.5.9),
  `β³∑_k(βδ_S)ᵏw_{S,t+3+k} − β∑_k(βδ_U)ᵏw_{U,t+1+k} = e·n_{St}` (`eq_7_5_foc`); with `e = 0` this is
  the present-value equalisation (7.5.11), **corrected**:
  `β∑_{j≥1}(βδ_U)^{j−1}w_{U,t+j} = β³∑_{j≥3}(βδ_S)^{j−3}w_{S,t+j}` (`eq_7_5_11`). The printed
  left side `β∑_{j≥1}(βδ_U)ʲw_{U,t+j}` has an extra factor `βδ_U` and is inconsistent with the
  present value on p. 236 (`eq_7_5_11_printed_false`).

**Departures.** As in `TimeToBuild`, the family's problem is treated with a given wage sequence
(certainty equivalence). Printed slips: the labels "skilled"/"unskilled" on p. 235 are swapped
relative to (7.5.2) and the rest of the section, and (7.5.1) lacks the factor `.5` that (7.5.5)
and (7.5.8) carry.
-/

namespace LS.RecursiveEquilibriumI

open Filter Topology Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The Neumann series for a matrix with `ρ(cM) < 1`, mapped by `Z ↦ s·(Z(Mᵐv))`:
`∑ₖ cᵏ s·M^{k+m}v = s·(I − cM)⁻¹Mᵐv`. -/
theorem occ_neumann_hasSum [Nonempty X] (c : ℝ) (M : Matrix X X ℝ)
    (hρ : Miao.LinearQuadratic.SS.specRad (c • M) < 1) (s v : X → ℝ) (m : ℕ) :
    HasSum (fun k : ℕ => c ^ k * (s ⬝ᵥ ((M ^ (k + m)) *ᵥ v)))
      (s ⬝ᵥ ((1 - c • M)⁻¹ *ᵥ ((M ^ m) *ᵥ v))) := by
  obtain ⟨-, hinv⟩ := Miao.LinearQuadratic.SS.neumann_series (c • M) hρ
  have hs := Miao.LinearQuadratic.SS.summable_pow (c • M) hρ
  let Φ : Matrix X X ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun Z => s ⬝ᵥ (Z *ᵥ ((M ^ m) *ᵥ v))
      map_add' := fun Z W => by simp only [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r Z => by
        simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply] }
  have hΦ : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have h := (hs.hasSum).map Φ hΦ
  rw [hinv]
  convert h using 1
  funext k
  simp only [Function.comp_apply, Φ, LinearMap.coe_mk, AddHom.coe_mk]
  rw [smul_pow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mulVec_mulVec, pow_add]

/-- LS, p. 236: the present value of entering school to become an unskilled worker,
`β∑_{j≥1}(βδ_U)^{j−1}w̃_{U,t+j} = βS_U(I − (A − BF)βδ_U)⁻¹(A − BF)X_t`, where
`w̃_{U,t+j} = S_U(A − BF)ʲX_t` (written with `j = k + 1`). -/
theorem eq_7_5_pv_unskilled [Nonempty X] {β δU : ℝ} (M : Matrix X X ℝ)
    (hρ : Miao.LinearQuadratic.SS.specRad ((β * δU) • M) < 1) (SU x : X → ℝ) :
    HasSum (fun k : ℕ => β * (β * δU) ^ k * (SU ⬝ᵥ ((M ^ (k + 1)) *ᵥ x)))
      (β * (SU ⬝ᵥ ((1 - (β * δU) • M)⁻¹ *ᵥ (M *ᵥ x)))) := by
  have h := (occ_neumann_hasSum (β * δU) M hρ SU x 1).mul_left β
  simp only [pow_one] at h
  convert h using 2
  ring

/-- LS, p. 236: the present value of entering school at `t` to become a skilled worker,
`β³∑_{j≥3}(βδ_S)^{j−3}w̃_{S,t+j} = β³S_S(I − (A − BF)βδ_S)⁻¹(A − BF)³X_t` (with `j = k + 3`). -/
theorem eq_7_5_pv_skilled [Nonempty X] {β δS : ℝ} (M : Matrix X X ℝ)
    (hρ : Miao.LinearQuadratic.SS.specRad ((β * δS) • M) < 1) (SS x : X → ℝ) :
    HasSum (fun k : ℕ => β ^ 3 * (β * δS) ^ k * (SS ⬝ᵥ ((M ^ (k + 3)) *ᵥ x)))
      (β ^ 3 * (SS ⬝ᵥ ((1 - (β * δS) • M)⁻¹ *ᵥ ((M ^ 3) *ᵥ x)))) := by
  have h := (occ_neumann_hasSum (β * δS) M hρ SS x 3).mul_left (β ^ 3)
  convert h using 2
  ring

omit [DecidableEq X] in
/-- LS, (7.5.7)–(7.5.8), p. 237: the firm's static problem
`max_x f₀ + f₁·x − .5x'f₂x − w·x` (`x = [U; S]`, `f₂` symmetric positive semidefinite) is solved
by `x` iff each wage equals the marginal product, `w = f₁ − f₂x`. -/
theorem eq_7_5_8 {f0 : ℝ} {f1 w x : X → ℝ} {f2 : Matrix X X ℝ} (hsym : f2ᵀ = f2)
    (hpsd : ∀ h, 0 ≤ h ⬝ᵥ (f2 *ᵥ h)) :
    (∀ x', f0 + f1 ⬝ᵥ x' - x' ⬝ᵥ (f2 *ᵥ x') / 2 - w ⬝ᵥ x' ≤
        f0 + f1 ⬝ᵥ x - x ⬝ᵥ (f2 *ᵥ x) / 2 - w ⬝ᵥ x) ↔ w = f1 - f2 *ᵥ x := by
  have key : ∀ h, f0 + f1 ⬝ᵥ (x + h) - (x + h) ⬝ᵥ (f2 *ᵥ (x + h)) / 2 - w ⬝ᵥ (x + h) =
      f0 + f1 ⬝ᵥ x - x ⬝ᵥ (f2 *ᵥ x) / 2 - w ⬝ᵥ x + (f1 - f2 *ᵥ x - w) ⬝ᵥ h -
        h ⬝ᵥ (f2 *ᵥ h) / 2 := by
    intro h
    have hc : h ⬝ᵥ (f2 *ᵥ x) = x ⬝ᵥ (f2 *ᵥ h) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
    simp only [mulVec_add, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_comm h]
    rw [dotProduct_comm (f2 *ᵥ x) h, hc]
    ring
  constructor
  · intro hopt
    set g := f1 - f2 *ᵥ x - w
    set q := g ⬝ᵥ (f2 *ᵥ g)
    have hq : 0 ≤ q := hpsd g
    set τ := (g ⬝ᵥ g) / (q + 1)
    have h1 := hopt (x + τ • g)
    rw [key] at h1
    simp only [dotProduct_smul, mulVec_smul, smul_dotProduct, smul_eq_mul] at h1
    have hgg : 0 ≤ g ⬝ᵥ g := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (g i)
    have h2 : τ * (g ⬝ᵥ g) - τ * (τ * q) / 2 ≤ 0 := by linarith
    have h3 : τ * (g ⬝ᵥ g) - τ * (τ * q) / 2 = (g ⬝ᵥ g) ^ 2 * (q + 2) / (2 * (q + 1) ^ 2) := by
      simp only [τ]; field_simp; ring
    rw [h3] at h2
    have h4 : (g ⬝ᵥ g) ^ 2 * (q + 2) / (2 * (q + 1) ^ 2) = 0 :=
      le_antisymm h2 (by positivity)
    have h5 : g ⬝ᵥ g = 0 := by
      rw [div_eq_zero_iff, mul_eq_zero] at h4
      rcases h4 with (h | h) | h
      · exact pow_eq_zero_iff two_ne_zero |>.1 h
      · linarith
      · nlinarith
    have hg : g = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (g j)).1 h5 i
        (Finset.mem_univ i)
      simpa using this
    have : w = f1 - f2 *ᵥ x - g := by simp [g]
    rw [this, hg, sub_zero]
  · intro hw x'
    have h1 := key (x' - x)
    rw [add_sub_cancel] at h1
    rw [h1, hw, sub_self, zero_dotProduct, add_zero]
    linarith [hpsd (x' - x)]

/-- The family's objective (7.5.9) (perfect foresight): with total entrants `n`, the skilled
allocation `n_S`, `n_U = n − n_S`, `U` with lag 0 and `S` with lag 2,
`∑ βˢ(w_{Us}U_s + w_{Ss}S_s − (e/2)n_{Ss}²)`. -/
noncomputable def famObj (β δU δS e U0 S0 : ℝ) (preU preS n wU wS nS : ℕ → ℝ) : ℝ :=
  ∑' s, β ^ s * (wU s * ttbStock δU U0 0 preU (fun r => n r - nS r) s +
    wS s * ttbStock δS S0 2 preS nS s - e / 2 * nS s ^ 2)

/-- The skilled allocation `n_S` is optimal for the family. -/
def FamOptimal (β δU δS e U0 S0 : ℝ) (preU preS n wU wS nSs : ℕ → ℝ) : Prop :=
  ∀ nS : ℕ → ℝ, Summable (fun s => β ^ s * (wU s * ttbStock δU U0 0 preU (fun r => n r - nS r) s +
    wS s * ttbStock δS S0 2 preS nS s - e / 2 * nS s ^ 2)) →
    famObj β δU δS e U0 S0 preU preS n wU wS nS ≤ famObj β δU δS e U0 S0 preU preS n wU wS nSs

/-- LS, p. 237: **the family's first-order condition**: at an optimum (with summable present
values), `β³∑_k(βδ_S)ᵏw_{S,t+3+k} − β∑_k(βδ_U)ᵏw_{U,t+1+k} = e·n_{St}`. -/
theorem eq_7_5_foc {β δU δS e U0 S0 : ℝ} {preU preS n wU wS nSs : ℕ → ℝ} (hβ : 0 < β)
    (he : 0 ≤ e) (hopt : FamOptimal β δU δS e U0 S0 preU preS n wU wS nSs)
    (hU : Summable fun s => β ^ s * wU s * ttbStock δU U0 0 preU (fun r => n r - nSs r) s)
    (hS : Summable fun s => β ^ s * wS s * ttbStock δS S0 2 preS nSs s)
    (hn : Summable fun s => β ^ s * nSs s ^ 2)
    (hDU : ∀ t, Summable fun k => (β * δU) ^ k * wU (t + 0 + 1 + k))
    (hDS : ∀ t, Summable fun k => (β * δS) ^ k * wS (t + 2 + 1 + k)) (t : ℕ) :
    β ^ 3 * ∑' k, (β * δS) ^ k * wS (t + 2 + 1 + k) -
      β * ∑' k, (β * δU) ^ k * wU (t + 0 + 1 + k) = e * nSs t := by
  set PS := β ^ 3 * ∑' k, (β * δS) ^ k * wS (t + 2 + 1 + k)
  set PU := β * ∑' k, (β * δU) ^ k * wU (t + 0 + 1 + k)
  set ε := (PS - PU - e * nSs t) / (1 + e)
  set nS := Function.update nSs t (nSs t + ε)
  have hnU : (fun r => n r - nS r) = Function.update (fun r => n r - nSs r) t
      ((n t - nSs t) + -ε) := by
    funext r
    by_cases h : r = t
    · subst h; simp [nS]; ring
    · simp [nS, h]
  obtain ⟨hS', hpvS⟩ := ttb_pv_perturb (pre := preS) t ε hS (hDS t)
  obtain ⟨hU', hpvU⟩ := ttb_pv_perturb (pre := preU) t (-ε) hU (hDU t)
  rw [← hnU] at hU' hpvU
  have hsq : ∀ s, β ^ s * nS s ^ 2 = β ^ s * nSs s ^ 2 +
      (if s = t then β ^ t * ((nSs t + ε) ^ 2 - nSs t ^ 2) else 0) := by
    intro s
    by_cases h : s = t
    · subst h; simp [nS]; ring
    · simp [nS, h]
  have hfin : Summable fun s => (if s = t then β ^ t * ((nSs t + ε) ^ 2 - nSs t ^ 2) else 0) :=
    summable_of_ne_finset_zero (s := {t}) fun s hs => by simp at hs; simp [hs]
  have hn' : Summable fun s => β ^ s * nS s ^ 2 := by
    simp only [hsq]; exact hn.add hfin
  have hobj : ∀ m : ℕ → ℝ,
      Summable (fun s => β ^ s * wU s * ttbStock δU U0 0 preU (fun r => n r - m r) s) →
      Summable (fun s => β ^ s * wS s * ttbStock δS S0 2 preS m s) →
      Summable (fun s => β ^ s * m s ^ 2) →
      Summable (fun s => β ^ s * (wU s * ttbStock δU U0 0 preU (fun r => n r - m r) s +
        wS s * ttbStock δS S0 2 preS m s - e / 2 * m s ^ 2)) ∧
      famObj β δU δS e U0 S0 preU preS n wU wS m =
        ∑' s, β ^ s * wU s * ttbStock δU U0 0 preU (fun r => n r - m r) s +
        ∑' s, β ^ s * wS s * ttbStock δS S0 2 preS m s - e / 2 * ∑' s, β ^ s * m s ^ 2 := by
    intro m h1 h2 h3
    have eq : (fun s => β ^ s * (wU s * ttbStock δU U0 0 preU (fun r => n r - m r) s +
        wS s * ttbStock δS S0 2 preS m s - e / 2 * m s ^ 2)) =
        fun s => β ^ s * wU s * ttbStock δU U0 0 preU (fun r => n r - m r) s +
          β ^ s * wS s * ttbStock δS S0 2 preS m s - e / 2 * (β ^ s * m s ^ 2) := by
      funext s; ring
    refine ⟨by rw [eq]; exact (h1.add h2).sub (h3.mul_left _), ?_⟩
    rw [famObj, eq, (h1.add h2).tsum_sub (h3.mul_left _), h1.tsum_add h2, tsum_mul_left]
  obtain ⟨hs1, ho1⟩ := hobj nS hU' hS' hn'
  obtain ⟨-, ho2⟩ := hobj nSs hU hS hn
  have hle := hopt nS hs1
  rw [ho1, ho2, hpvS, hpvU] at hle
  have htsq : ∑' s, β ^ s * nS s ^ 2 = ∑' s, β ^ s * nSs s ^ 2 +
      β ^ t * ((nSs t + ε) ^ 2 - nSs t ^ 2) := by
    rw [tsum_congr hsq, hn.tsum_add hfin, tsum_ite_eq]
  rw [htsq] at hle
  have hbt : 0 < β ^ t := pow_pos hβ t
  have hgain : ε * (β ^ (t + 2 + 1) * ∑' k, (β * δS) ^ k * wS (t + 2 + 1 + k)) +
      -ε * (β ^ (t + 0 + 1) * ∑' k, (β * δU) ^ k * wU (t + 0 + 1 + k)) -
      e / 2 * (β ^ t * ((nSs t + ε) ^ 2 - nSs t ^ 2)) =
      β ^ t * (ε ^ 2 * (1 + e / 2)) := by
    have hε : ε * (1 + e) = PS - PU - e * nSs t := by
      simp only [ε]; field_simp
    have e1 : β ^ (t + 2 + 1) = β ^ t * β ^ 3 := by rw [← pow_add]
    have e2 : β ^ (t + 0 + 1) = β ^ t * β := by rw [add_zero, pow_succ]
    rw [e1, e2]
    simp only [PS, PU] at hε
    linear_combination (-(β ^ t * ε)) * hε
  have h0 : β ^ t * (ε ^ 2 * (1 + e / 2)) ≤ 0 := by linarith
  have h1 : ε = 0 := by
    have h0' : 0 ≤ β ^ t * (ε ^ 2 * (1 + e / 2)) := by positivity
    have := le_antisymm h0 h0'
    rw [mul_eq_zero, mul_eq_zero] at this
    rcases this with h | h | h
    · exact absurd h hbt.ne'
    · exact pow_eq_zero_iff two_ne_zero |>.1 h
    · linarith
  have : PS - PU - e * nSs t = 0 := by
    have hε : ε * (1 + e) = PS - PU - e * nSs t := by
      simp only [ε]; field_simp
    rw [← hε, h1, zero_mul]
  linarith

/-- LS, (7.5.11), p. 237, **corrected**: with `e = 0` the family equates present values,
`β∑_{j≥1}(βδ_U)^{j−1}w_{U,t+j} = β³∑_{j≥3}(βδ_S)^{j−3}w_{S,t+j}` (written with `k = j − 1`,
`k = j − 3`). -/
theorem eq_7_5_11 {β δU δS U0 S0 : ℝ} {preU preS n wU wS nSs : ℕ → ℝ} (hβ : 0 < β)
    (hopt : FamOptimal β δU δS 0 U0 S0 preU preS n wU wS nSs)
    (hU : Summable fun s => β ^ s * wU s * ttbStock δU U0 0 preU (fun r => n r - nSs r) s)
    (hS : Summable fun s => β ^ s * wS s * ttbStock δS S0 2 preS nSs s)
    (hn : Summable fun s => β ^ s * nSs s ^ 2)
    (hDU : ∀ t, Summable fun k => (β * δU) ^ k * wU (t + 0 + 1 + k))
    (hDS : ∀ t, Summable fun k => (β * δS) ^ k * wS (t + 2 + 1 + k)) (t : ℕ) :
    β * ∑' k, (β * δU) ^ k * wU (t + 1 + k) = β ^ 3 * ∑' k, (β * δS) ^ k * wS (t + 3 + k) := by
  have h := eq_7_5_foc hβ le_rfl hopt hU hS hn hDU hDS t
  simp only [zero_mul, add_zero] at h
  linarith

/-- A proved instance of family optimality: with zero wages and `e = 0` every allocation is
optimal. -/
theorem fam_optimal_zero_wage (β δU δS U0 S0 : ℝ) (preU preS n nSs : ℕ → ℝ) :
    FamOptimal β δU δS 0 U0 S0 preU preS n 0 0 nSs := by
  intro nS _
  simp [famObj]

/-- LS, (7.5.11), p. 237, **as printed, false**: with `β = δ_U = δ_S = 1/2` and constant wages
`w_U = 1`, `w_S = 4`, the corrected condition holds (both sides `2/3`), while the printed left
side `β∑_{j≥1}(βδ_U)ʲw_U = 1/6`. -/
theorem eq_7_5_11_printed_false :
    (1 / 2 : ℝ) * ∑' k : ℕ, ((1 / 2) * (1 / 2) : ℝ) ^ k * 1 =
        (1 / 2) ^ 3 * ∑' k : ℕ, ((1 / 2) * (1 / 2) : ℝ) ^ k * 4 ∧
      (1 / 2 : ℝ) * ∑' j : ℕ, ((1 / 2) * (1 / 2) : ℝ) ^ (j + 1) * 1 ≠
        (1 / 2) ^ 3 * ∑' k : ℕ, ((1 / 2) * (1 / 2) : ℝ) ^ k * 4 := by
  have hg : ∑' k : ℕ, ((1 / 2) * (1 / 2) : ℝ) ^ k = 4 / 3 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hg' : ∑' j : ℕ, ((1 / 2) * (1 / 2) : ℝ) ^ (j + 1) = 1 / 3 := by
    simp only [pow_succ, tsum_mul_right, hg]; norm_num
  simp only [mul_one, tsum_mul_right, hg, hg']
  norm_num

end LS.RecursiveEquilibriumI

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Markov perfect equilibrium of a duopoly

Ljungqvist and Sargent (LS), §7.6, pp. 238–239, equations (7.6.1)–(7.6.7).

Firm `i` has return `R_i(y_i, y_{−i}, y_i')`; for the duopoly (7.6.1)–(7.6.3),
`R_{it} = A₀y_{it} − A₁y_{it}² − A₁y_{it}y_{−i,t} − .5d(y_{i,t+1} − y_{it})²` (`duoR`, `eq_7_6_3`).
Given the other firm's rule `y_{−i,t+1} = f_{−i}(y_{−i,t}, y_{it})` (7.6.5), firm `i`'s Bellman
equation is (7.6.4).

* `MPEBellman`, `IsMPE`: the definition of p. 239 (a)–(b): each `v_i` satisfies (7.6.4) given
  `f_{−i}`, and `f_i` attains its right side.
* `mpe_euler`: with differentiable values, an MPE satisfies the Euler equation
  `−d(y_i' − y_i) + β∂₁v_i(y_i', y_{−i}') = 0` at `y_i' = f_i(y_i, y_{−i})`.
* `MPEStep`, `mpe_iff_fixed`: the iteration (7.6.6)–(7.6.7) and the fact that its fixed points
  are exactly the Markov perfect equilibria ("if it exists, an MPE can be computed by iterating
  to convergence", p. 239).
* `mpe_instance`: a proved instance (zero demand intercept and slope: firms keep output
  constant, `v_i = 0`).
-/

namespace LS.RecursiveEquilibriumI

/-- LS, (7.6.3), p. 238: the duopolist's return
`A₀y − A₁y² − A₁y·y_o − .5d(y' − y)²` at own output `y`, rival output `y_o`, next output `y'`. -/
noncomputable def duoR (d A0 A1 : ℝ) (y yo y' : ℝ) : ℝ :=
  A0 * y - A1 * y ^ 2 - A1 * y * yo - d / 2 * (y' - y) ^ 2

/-- LS, (7.6.1)–(7.6.3), p. 238: substituting the demand curve `p = A₀ − A₁(y₁ + y₂)` (7.6.2) into
`R_i = py_i − .5d(y_i' − y_i)²` (7.6.1) gives (7.6.3). -/
theorem eq_7_6_3 (d A0 A1 y yo y' : ℝ) :
    (A0 - A1 * (y + yo)) * y - d / 2 * (y' - y) ^ 2 = duoR d A0 A1 y yo y' := by
  unfold duoR; ring

/-- LS, (7.6.4)–(7.6.5), p. 238: given the rival's rule `fo`, `v` satisfies firm `i`'s Bellman
equation `v(y, y_o) = max_{y'} {R(y, y_o, y') + βv(y', fo(y_o, y))}` and `f` attains it. -/
def MPEBellman (R : ℝ → ℝ → ℝ → ℝ) (β : ℝ) (v : ℝ → ℝ → ℝ) (f fo : ℝ → ℝ → ℝ) : Prop :=
  ∀ y yo, IsGreatest (Set.range fun y' => R y yo y' + β * v y' (fo yo y)) (v y yo) ∧
    v y yo = R y yo (f y yo) + β * v (f y yo) (fo yo y)

/-- LS, p. 239: a Markov perfect equilibrium is a pair of value functions `v_i` and policies
`f_i` such that, for `i = 1, 2`, given `f_{−i}`, `v_i` satisfies (7.6.4) and `f_i` attains its
right side. -/
def IsMPE (R1 R2 : ℝ → ℝ → ℝ → ℝ) (β : ℝ) (v1 v2 f1 f2 : ℝ → ℝ → ℝ) : Prop :=
  MPEBellman R1 β v1 f1 f2 ∧ MPEBellman R2 β v2 f2 f1

/-- The Euler equation of an MPE (cf. (7.2.6)): if `(v, f)` solves firm `i`'s Bellman equation
for the duopoly return and `v(·, y_o')` has derivative `D` at `y' = f(y, y_o)`, where
`y_o' = fo(y_o, y)`, then `−d(y' − y) + βD = 0`. -/
theorem mpe_euler {d A0 A1 β : ℝ} {v f fo : ℝ → ℝ → ℝ}
    (hB : MPEBellman (duoR d A0 A1) β v f fo) (y yo D : ℝ)
    (hD : HasDerivAt (fun y' => v y' (fo yo y)) D (f y yo)) :
    -d * (f y yo - y) + β * D = 0 := by
  obtain ⟨hmax, heq⟩ := hB y yo
  have hloc : IsLocalMax (fun y' => duoR d A0 A1 y yo y' + β * v y' (fo yo y)) (f y yo) :=
    Filter.Eventually.of_forall fun y' => by
      change _ ≤ duoR d A0 A1 y yo (f y yo) + β * v (f y yo) (fo yo y)
      rw [← heq]; exact hmax.2 ⟨y', rfl⟩
  have h1 : HasDerivAt (fun y' : ℝ => (y' - y) ^ 2) (2 * (f y yo - y)) (f y yo) := by
    convert ((hasDerivAt_id' (f y yo)).sub_const y).fun_pow 2 using 1
    norm_num
  have h2 : HasDerivAt (fun y' => duoR d A0 A1 y yo y' + β * v y' (fo yo y))
      (-(d / 2 * (2 * (f y yo - y))) + β * D) (f y yo) := by
    have := ((HasDerivAt.const_mul (d / 2) h1).const_sub
      (A0 * y - A1 * y ^ 2 - A1 * y * yo)).add (HasDerivAt.const_mul β hD)
    convert this using 1
    funext y'; simp only [duoR, Pi.add_apply]
  have := hloc.hasDerivAt_eq_zero h2
  linarith

/-- LS, (7.6.6)–(7.6.7), p. 239: one step of the iteration: `v_{j+1}` is the maximised right side
of (7.6.4) with continuation `v_j` and the rival's rule `f_{−i}^j`, attained by `f_{j+1}`. -/
def MPEStep (R : ℝ → ℝ → ℝ → ℝ) (β : ℝ) (vj : ℝ → ℝ → ℝ) (foj : ℝ → ℝ → ℝ)
    (vnext fnext : ℝ → ℝ → ℝ) : Prop :=
  ∀ y yo, IsGreatest (Set.range fun y' => R y yo y' + β * vj y' (foj yo y)) (vnext y yo) ∧
    vnext y yo = R y yo (fnext y yo) + β * vj (fnext y yo) (foj yo y)

/-- LS, p. 239: a Markov perfect equilibrium is exactly a fixed point of the iteration
(7.6.6)–(7.6.7): `(v_i, f_i)` reproduces itself for both firms. -/
theorem mpe_iff_fixed (R1 R2 : ℝ → ℝ → ℝ → ℝ) (β : ℝ) (v1 v2 f1 f2 : ℝ → ℝ → ℝ) :
    IsMPE R1 R2 β v1 v2 f1 f2 ↔ MPEStep R1 β v1 f2 v1 f1 ∧ MPEStep R2 β v2 f1 v2 f2 :=
  Iff.rfl

/-- A proved instance of the definition: with `A₀ = A₁ = 0` (any `d ≥ 0`, any `β`), keeping
output constant with `v_i = 0` is a Markov perfect equilibrium. -/
theorem mpe_instance {d : ℝ} (hd : 0 ≤ d) (β : ℝ) :
    IsMPE (duoR d 0 0) (duoR d 0 0) β (fun _ _ => 0) (fun _ _ => 0) (fun y _ => y)
      (fun y _ => y) := by
  have h : MPEBellman (duoR d 0 0) β (fun _ _ => 0) (fun y _ => y) (fun y _ => y) := by
    intro y yo
    refine ⟨⟨⟨y, by simp [duoR]⟩, ?_⟩, by simp [duoR]⟩
    rintro _ ⟨y', rfl⟩
    simp only [duoR, mul_zero, zero_mul, sub_zero, zero_sub, add_zero]
    nlinarith [mul_nonneg hd (sq_nonneg (y' - y))]
  exact ⟨h, h⟩

end LS.RecursiveEquilibriumI

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Linear Markov perfect equilibria: stacked Riccati equations

Ljungqvist and Sargent (LS), §7.7, pp. 240–242, equations (7.7.1)–(7.7.7).

Two players move a state by `x_{t+1} = A_tx_t + B_{1t}u_{1t} + B_{2t}u_{2t}` (7.7.1) over the
horizon `t = 0, …, T − 1` (the book's `t₀ = 0`, `t₁ = T`). Player 1 minimises
`∑ βᵗ(x_t'R₁x_t + u_{1t}'Q₁u_{1t} + u_{2t}'S₁u_{2t})` (7.7.2) and player 2 the analogue (7.7.3);
the book's game is undiscounted, `β = 1`. Players use linear rules `u_{jt} = −F_{jt}x_t`.

* `LQGame.Best1`, `LQGame.Best2`, `LQGame.IsMPE`: the definition of p. 241: each player's rule
  is optimal among all control sequences, given the other's rule.
* **Each best response is an optimal linear regulator** (p. 241): given `F₂`, player 1 faces the
  regulator with transition `A_t − B_{2t}F_{2t}` and state cost `R₁ + F₂'S₁F₂` (`prob1`,
  `lq_loss1`, `lq_path1`), solved by Miao's finite-horizon Proposition 9.2.1
  (`ls_finite_seq_optimal`): the Riccati gain is a best response (`lq_best1`, `lq_best2`).
* The recursions (7.7.4)–(7.7.7) with `P_{jT} = 0`, for `β = 1` (`eq_7_7_4`, `eq_7_7_5`,
  `eq_7_7_6`, `eq_7_7_7`); a solution of the coupled recursions is a Markov perfect equilibrium
  (`lq_mpe`).
* p. 242: given `P_{1,t+1}`, `P_{2,t+1}`, (7.7.4) and (7.7.6) are the linear system
  `(B₁'P₁B₁ + Q₁)F₁ + B₁'P₁B₂F₂ = B₁'P₁A`, `B₂'P₂B₁F₁ + (B₂'P₂B₂ + Q₂)F₂ = B₂'P₂A`
  (`eq_7_7_linear`).
* A proved instance: when player 2's controls do not move the state (`B₂ = 0`), player 1's
  regulator rule with `F₂ = 0` is a Markov perfect equilibrium (`lq_mpe_exists_B2_zero`).
-/

namespace LS.RecursiveEquilibriumI

open Matrix

/-- The two-player linear quadratic game of LS §7.7. -/
structure LQGame (X U1 U2 : Type*) where
  /-- `A_t` -/
  A : ℕ → Matrix X X ℝ
  /-- `B_{1t}` -/
  B1 : ℕ → Matrix X U1 ℝ
  /-- `B_{2t}` -/
  B2 : ℕ → Matrix X U2 ℝ
  /-- player 1's state cost `R₁` -/
  R1 : Matrix X X ℝ
  /-- player 1's own-control cost `Q₁` -/
  Q1 : Matrix U1 U1 ℝ
  /-- player 1's cost of player 2's control `S₁` -/
  S1 : Matrix U2 U2 ℝ
  /-- player 2's state cost `R₂` -/
  R2 : Matrix X X ℝ
  /-- player 2's own-control cost `Q₂` -/
  Q2 : Matrix U2 U2 ℝ
  /-- player 2's cost of player 1's control `S₂` -/
  S2 : Matrix U1 U1 ℝ
  /-- the discount factor (`1` in the book) -/
  β : ℝ
  /-- the horizon `T = t₁ − t₀` -/
  hor : ℕ

namespace LQGame

variable {X U1 U2 : Type*} [Fintype X] [Fintype U1] [Fintype U2] (G : LQGame X U1 U2)

/-- LS, (7.7.2), p. 240: player 1's loss `∑_{t<T} βᵗ(x'R₁x + u₁'Q₁u₁ + u₂'S₁u₂)`. -/
noncomputable def loss1 (x : ℕ → X → ℝ) (u1 : ℕ → U1 → ℝ) (u2 : ℕ → U2 → ℝ) : ℝ :=
  ∑ t ∈ Finset.range G.hor, G.β ^ t * (x t ⬝ᵥ (G.R1 *ᵥ x t) + u1 t ⬝ᵥ (G.Q1 *ᵥ u1 t) +
    u2 t ⬝ᵥ (G.S1 *ᵥ u2 t))

/-- LS, (7.7.3), p. 240: player 2's loss `∑_{t<T} βᵗ(x'R₂x + u₂'Q₂u₂ + u₁'S₂u₁)`. -/
noncomputable def loss2 (x : ℕ → X → ℝ) (u1 : ℕ → U1 → ℝ) (u2 : ℕ → U2 → ℝ) : ℝ :=
  ∑ t ∈ Finset.range G.hor, G.β ^ t * (x t ⬝ᵥ (G.R2 *ᵥ x t) + u2 t ⬝ᵥ (G.Q2 *ᵥ u2 t) +
    u1 t ⬝ᵥ (G.S2 *ᵥ u1 t))

/-- LS, (7.7.1), p. 240: `x_{t+1} = A_tx_t + B_{1t}u_{1t} + B_{2t}u_{2t}` for `t < T`. -/
def IsPath (x : ℕ → X → ℝ) (u1 : ℕ → U1 → ℝ) (u2 : ℕ → U2 → ℝ) : Prop :=
  ∀ t < G.hor, x (t + 1) = G.A t *ᵥ x t + G.B1 t *ᵥ u1 t + G.B2 t *ᵥ u2 t

/-- Player 1's rule `F₁` is a best response to `F₂`: along (7.7.1) with `u₂ = −F₂x`, no control
sequence `u₁` gives player 1 a lower loss than `u₁ = −F₁x` from the same `x₀`. -/
def Best1 (F1 : ℕ → Matrix U1 X ℝ) (F2 : ℕ → Matrix U2 X ℝ) : Prop :=
  ∀ (x : ℕ → X → ℝ) (u1 : ℕ → U1 → ℝ) (xs : ℕ → X → ℝ),
    G.IsPath x u1 (fun t => -(F2 t *ᵥ x t)) →
    G.IsPath xs (fun t => -(F1 t *ᵥ xs t)) (fun t => -(F2 t *ᵥ xs t)) → xs 0 = x 0 →
    G.loss1 xs (fun t => -(F1 t *ᵥ xs t)) (fun t => -(F2 t *ᵥ xs t)) ≤
      G.loss1 x u1 (fun t => -(F2 t *ᵥ x t))

/-- Player 2's rule `F₂` is a best response to `F₁`. -/
def Best2 (F1 : ℕ → Matrix U1 X ℝ) (F2 : ℕ → Matrix U2 X ℝ) : Prop :=
  ∀ (x : ℕ → X → ℝ) (u2 : ℕ → U2 → ℝ) (xs : ℕ → X → ℝ),
    G.IsPath x (fun t => -(F1 t *ᵥ x t)) u2 →
    G.IsPath xs (fun t => -(F1 t *ᵥ xs t)) (fun t => -(F2 t *ᵥ xs t)) → xs 0 = x 0 →
    G.loss2 xs (fun t => -(F1 t *ᵥ xs t)) (fun t => -(F2 t *ᵥ xs t)) ≤
      G.loss2 x (fun t => -(F1 t *ᵥ x t)) u2

/-- LS, p. 241: a Markov perfect equilibrium is a pair of sequences `{F₁ₜ, F₂ₜ}` such that each
solves its player's problem given the other. -/
def IsMPE (F1 : ℕ → Matrix U1 X ℝ) (F2 : ℕ → Matrix U2 X ℝ) : Prop :=
  G.Best1 F1 F2 ∧ G.Best2 F1 F2

/-- LS, p. 241: player 1's problem given `F₂` as a finite-horizon regulator (Miao's
`LSFinProblem`): transition `A_t − B_{2t}F_{2t}`, control matrix `B_{1t}`, state cost
`R₁ + F₂'S₁F₂`, control cost `Q₁`, terminal `P_{1T} = 0`. -/
noncomputable def prob1 (F2 : ℕ → Matrix U2 X ℝ) : Miao.LinearQuadratic.LSFinProblem X U1 Unit where
  A := fun t => G.A t - G.B2 t * F2 t
  B := G.B1
  C := fun _ => 0
  Q := fun t => G.R1 + (F2 t)ᵀ * G.S1 * F2 t
  R := fun _ => G.Q1
  S := fun _ => 0
  β := G.β
  hor := G.hor
  PT := 0

/-- Player 2's problem given `F₁`. -/
noncomputable def prob2 (F1 : ℕ → Matrix U1 X ℝ) : Miao.LinearQuadratic.LSFinProblem X U2 Unit where
  A := fun t => G.A t - G.B1 t * F1 t
  B := G.B2
  C := fun _ => 0
  Q := fun t => G.R2 + (F1 t)ᵀ * G.S2 * F1 t
  R := fun _ => G.Q2
  S := fun _ => 0
  β := G.β
  hor := G.hor
  PT := 0

/-- `(−Fx)'S(−Fx) = x'(F'SF)x`. -/
theorem lq_quad_neg {U : Type*} [Fintype U] (F : Matrix U X ℝ) (S : Matrix U U ℝ) (x : X → ℝ) :
    (-(F *ᵥ x)) ⬝ᵥ (S *ᵥ -(F *ᵥ x)) = x ⬝ᵥ ((Fᵀ * S * F) *ᵥ x) := by
  rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Fᵀ, vecMul_transpose]

/-- LS, p. 241: with `u₂ = −F₂x`, player 1's loss is the regulator loss of `prob1 F₂`. -/
theorem lq_loss1 (F2 : ℕ → Matrix U2 X ℝ) (x : ℕ → X → ℝ) (u1 : ℕ → U1 → ℝ) :
    G.loss1 x u1 (fun t => -(F2 t *ᵥ x t)) = ∑ t ∈ Finset.range (G.prob1 F2).hor,
      (G.prob1 F2).β ^ t * ((G.prob1 F2).stage t).loss (x t) (u1 t) := by
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Miao.LinearQuadratic.LSProblem.loss, Miao.LinearQuadratic.LSFinProblem.stage, prob1,
    zero_mulVec, dotProduct_zero, mul_zero, add_zero, add_mulVec, dotProduct_add, lq_quad_neg]
  ring

/-- LS, p. 241: with `u₁ = −F₁x`, player 2's loss is the regulator loss of `prob2 F₁`. -/
theorem lq_loss2 (F1 : ℕ → Matrix U1 X ℝ) (x : ℕ → X → ℝ) (u2 : ℕ → U2 → ℝ) :
    G.loss2 x (fun t => -(F1 t *ᵥ x t)) u2 = ∑ t ∈ Finset.range (G.prob2 F1).hor,
      (G.prob2 F1).β ^ t * ((G.prob2 F1).stage t).loss (x t) (u2 t) := by
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Miao.LinearQuadratic.LSProblem.loss, Miao.LinearQuadratic.LSFinProblem.stage, prob2,
    zero_mulVec, dotProduct_zero, mul_zero, add_zero, add_mulVec, dotProduct_add, lq_quad_neg]
  ring

/-- LS, p. 241: with `u₂ = −F₂x`, (7.7.1) is `x_{t+1} = (A_t − B_{2t}F_{2t})x_t + B_{1t}u_{1t}`. -/
theorem lq_path1 (F2 : ℕ → Matrix U2 X ℝ) {x : ℕ → X → ℝ} {u1 : ℕ → U1 → ℝ}
    (h : G.IsPath x u1 (fun t => -(F2 t *ᵥ x t))) :
    ∀ t < (G.prob1 F2).hor,
      x (t + 1) = (G.prob1 F2).A t *ᵥ x t + (G.prob1 F2).B t *ᵥ u1 t := by
  intro t ht
  rw [h t ht]
  simp only [prob1, sub_mulVec, mulVec_neg, mulVec_mulVec]
  abel

/-- With `u₁ = −F₁x`, (7.7.1) is `x_{t+1} = (A_t − B_{1t}F_{1t})x_t + B_{2t}u_{2t}`. -/
theorem lq_path2 (F1 : ℕ → Matrix U1 X ℝ) {x : ℕ → X → ℝ} {u2 : ℕ → U2 → ℝ}
    (h : G.IsPath x (fun t => -(F1 t *ᵥ x t)) u2) :
    ∀ t < (G.prob2 F1).hor,
      x (t + 1) = (G.prob2 F1).A t *ᵥ x t + (G.prob2 F1).B t *ᵥ u2 t := by
  intro t ht
  rw [h t ht]
  simp only [prob2, sub_mulVec, mulVec_neg, mulVec_mulVec]
  abel

variable [DecidableEq U1] [DecidableEq U2]

omit [DecidableEq U2] in
/-- LS, p. 241: **player 1's Riccati rule is a best response.** If `F₁ₜ` is the gain of
player 1's regulator given `F₂` for `t < T`, then `F₁` is a best response to `F₂`. -/
theorem lq_best1 (hR1 : G.R1.PosSemidef) (hS1 : G.S1.PosSemidef) (hQ1 : G.Q1.PosDef)
    (hβ : 0 < G.β) {F1 : ℕ → Matrix U1 X ℝ} {F2 : ℕ → Matrix U2 X ℝ}
    (hF : ∀ t < G.hor, F1 t = (G.prob1 F2).Fg t) : G.Best1 F1 F2 := by
  intro x u1 xs hx hxs h0
  have hxs' : G.IsPath xs (fun t => -(F1 t *ᵥ xs t)) (fun t => -(F2 t *ᵥ xs t)) := hxs
  have hJ : ∀ t < (G.prob1 F2).hor, ((G.prob1 F2).stage t).JointPSD := by
    intro t _
    have hQ := Miao.LinearQuadratic.SS.LQProblem.posSemidef_iff_real.1
      (hR1.add (Miao.LinearQuadratic.SS.LQProblem.posSemidef_transpose_mul_mul hS1 (F2 t)))
    have hR := Miao.LinearQuadratic.SS.LQProblem.posSemidef_iff_real.1 hQ1.posSemidef
    refine Miao.LinearQuadratic.ls_jointPSD_of_loss _ hQ.1 hR.1 fun x u => ?_
    simp only [Miao.LinearQuadratic.LSProblem.loss, Miao.LinearQuadratic.LSFinProblem.stage,
      prob1, zero_mulVec, dotProduct_zero, mul_zero, add_zero]
    exact add_nonneg (hQ.2 x) (hR.2 u)
  have hR : ∀ t < (G.prob1 F2).hor, ((G.prob1 F2).R t).PosDef := fun _ _ => hQ1
  have hPT : (G.prob1 F2).PT.PosSemidef := PosSemidef.zero
  have o1 := (G.prob1 F2).ls_finite_seq_optimal hJ hR hPT hβ x u1 (G.lq_path1 F2 hx)
  have o2 := (G.prob1 F2).ls_finite_seq_optimal hJ hR hPT hβ xs _ (G.lq_path1 F2 hxs')
  have heq := o2.2.2 fun t ht => by rw [hF t ht]
  have hz : ∀ y : X → ℝ, y ⬝ᵥ ((G.prob1 F2).PT *ᵥ y) = 0 := fun y => by
    simp [prob1]
  rw [hz, mul_zero, add_zero] at heq o1
  rw [lq_loss1, lq_loss1]
  rw [h0] at heq
  have := o1.1
  linarith

omit [DecidableEq U1] in
/-- Player 2's Riccati rule is a best response to `F₁`. -/
theorem lq_best2 (hR2 : G.R2.PosSemidef) (hS2 : G.S2.PosSemidef) (hQ2 : G.Q2.PosDef)
    (hβ : 0 < G.β) {F1 : ℕ → Matrix U1 X ℝ} {F2 : ℕ → Matrix U2 X ℝ}
    (hF : ∀ t < G.hor, F2 t = (G.prob2 F1).Fg t) : G.Best2 F1 F2 := by
  intro x u2 xs hx hxs h0
  have hxs' : G.IsPath xs (fun t => -(F1 t *ᵥ xs t)) (fun t => -(F2 t *ᵥ xs t)) := hxs
  have hJ : ∀ t < (G.prob2 F1).hor, ((G.prob2 F1).stage t).JointPSD := by
    intro t _
    have hQ := Miao.LinearQuadratic.SS.LQProblem.posSemidef_iff_real.1
      (hR2.add (Miao.LinearQuadratic.SS.LQProblem.posSemidef_transpose_mul_mul hS2 (F1 t)))
    have hR := Miao.LinearQuadratic.SS.LQProblem.posSemidef_iff_real.1 hQ2.posSemidef
    refine Miao.LinearQuadratic.ls_jointPSD_of_loss _ hQ.1 hR.1 fun x u => ?_
    simp only [Miao.LinearQuadratic.LSProblem.loss, Miao.LinearQuadratic.LSFinProblem.stage,
      prob2, zero_mulVec, dotProduct_zero, mul_zero, add_zero]
    exact add_nonneg (hQ.2 x) (hR.2 u)
  have hR : ∀ t < (G.prob2 F1).hor, ((G.prob2 F1).R t).PosDef := fun _ _ => hQ2
  have hPT : (G.prob2 F1).PT.PosSemidef := PosSemidef.zero
  have o1 := (G.prob2 F1).ls_finite_seq_optimal hJ hR hPT hβ x u2 (G.lq_path2 F1 hx)
  have o2 := (G.prob2 F1).ls_finite_seq_optimal hJ hR hPT hβ xs _ (G.lq_path2 F1 hxs')
  have heq := o2.2.2 fun t ht => by rw [hF t ht]
  have hz : ∀ y : X → ℝ, y ⬝ᵥ ((G.prob2 F1).PT *ᵥ y) = 0 := fun y => by
    simp [prob2]
  rw [hz, mul_zero, add_zero] at heq o1
  rw [lq_loss2, lq_loss2]
  rw [h0] at heq
  have := o1.1
  linarith

/-- LS, p. 242: **a solution of the coupled Riccati recursions (7.7.4)–(7.7.7) is a Markov
perfect equilibrium.** -/
theorem lq_mpe (hR1 : G.R1.PosSemidef) (hS1 : G.S1.PosSemidef) (hQ1 : G.Q1.PosDef)
    (hR2 : G.R2.PosSemidef) (hS2 : G.S2.PosSemidef) (hQ2 : G.Q2.PosDef) (hβ : 0 < G.β)
    {F1 : ℕ → Matrix U1 X ℝ} {F2 : ℕ → Matrix U2 X ℝ}
    (hF1 : ∀ t < G.hor, F1 t = (G.prob1 F2).Fg t) (hF2 : ∀ t < G.hor, F2 t = (G.prob2 F1).Fg t) :
    G.IsMPE F1 F2 :=
  ⟨G.lq_best1 hR1 hS1 hQ1 hβ hF1, G.lq_best2 hR2 hS2 hQ2 hβ hF2⟩

omit [DecidableEq U2] in
/-- LS, (7.7.4), p. 241 (`β = 1`): player 1's gain
`F₁ₜ = (B₁'P₁,ₜ₊₁B₁ + Q₁)⁻¹B₁'P₁,ₜ₊₁(A − B₂F₂)`. -/
theorem eq_7_7_4 (hβ : G.β = 1) (F2 : ℕ → Matrix U2 X ℝ) (t : ℕ) :
    (G.prob1 F2).Fg t = ((G.B1 t)ᵀ * (G.prob1 F2).P (t + 1) * G.B1 t + G.Q1)⁻¹ *
      ((G.B1 t)ᵀ * (G.prob1 F2).P (t + 1) * (G.A t - G.B2 t * F2 t)) := by
  simp only [Miao.LinearQuadratic.LSFinProblem.Fg, Miao.LinearQuadratic.LSProblem.F,
    Miao.LinearQuadratic.LSProblem.G, Miao.LinearQuadratic.LSProblem.N,
    Miao.LinearQuadratic.LSFinProblem.stage]
  simp only [prob1, hβ, one_smul, transpose_zero, zero_add]
  rw [add_comm G.Q1]

omit [DecidableEq U2] in
/-- LS, (7.7.5), p. 241 (`β = 1`): `P₁ₜ = (A − B₂F₂)'P₁,ₜ₊₁(A − B₂F₂) + R₁ + F₂'S₁F₂ −
(A − B₂F₂)'P₁,ₜ₊₁B₁(B₁'P₁,ₜ₊₁B₁ + Q₁)⁻¹B₁'P₁,ₜ₊₁(A − B₂F₂)` for `t < T`, and `P₁_T = 0`. -/
theorem eq_7_7_5 (hβ : G.β = 1) (F2 : ℕ → Matrix U2 X ℝ) :
    (G.prob1 F2).P G.hor = 0 ∧ ∀ t < G.hor, (G.prob1 F2).P t =
      (G.A t - G.B2 t * F2 t)ᵀ * (G.prob1 F2).P (t + 1) * (G.A t - G.B2 t * F2 t) +
        (G.R1 + (F2 t)ᵀ * G.S1 * F2 t) -
      (G.A t - G.B2 t * F2 t)ᵀ * (G.prob1 F2).P (t + 1) * G.B1 t *
        ((G.B1 t)ᵀ * (G.prob1 F2).P (t + 1) * G.B1 t + G.Q1)⁻¹ *
        ((G.B1 t)ᵀ * (G.prob1 F2).P (t + 1) * (G.A t - G.B2 t * F2 t)) := by
  refine ⟨(G.prob1 F2).P_hor, fun t ht => ?_⟩
  rw [(G.prob1 F2).P_succ ht]
  simp only [Miao.LinearQuadratic.LSProblem.T, Miao.LinearQuadratic.LSProblem.G,
    Miao.LinearQuadratic.LSProblem.N, Miao.LinearQuadratic.LSFinProblem.stage]
  simp only [prob1, hβ, one_smul, transpose_zero, zero_add]
  rw [add_comm G.Q1]
  simp only [Matrix.mul_assoc]
  abel

omit [DecidableEq U1] in
/-- LS, (7.7.6), p. 241 (`β = 1`): player 2's gain
`F₂ₜ = (B₂'P₂,ₜ₊₁B₂ + Q₂)⁻¹B₂'P₂,ₜ₊₁(A − B₁F₁)`. -/
theorem eq_7_7_6 (hβ : G.β = 1) (F1 : ℕ → Matrix U1 X ℝ) (t : ℕ) :
    (G.prob2 F1).Fg t = ((G.B2 t)ᵀ * (G.prob2 F1).P (t + 1) * G.B2 t + G.Q2)⁻¹ *
      ((G.B2 t)ᵀ * (G.prob2 F1).P (t + 1) * (G.A t - G.B1 t * F1 t)) := by
  simp only [Miao.LinearQuadratic.LSFinProblem.Fg, Miao.LinearQuadratic.LSProblem.F,
    Miao.LinearQuadratic.LSProblem.G, Miao.LinearQuadratic.LSProblem.N,
    Miao.LinearQuadratic.LSFinProblem.stage]
  simp only [prob2, hβ, one_smul, transpose_zero, zero_add]
  rw [add_comm G.Q2]

omit [DecidableEq U1] in
/-- LS, (7.7.7), p. 241 (`β = 1`): player 2's Riccati recursion, with `P₂_T = 0`. -/
theorem eq_7_7_7 (hβ : G.β = 1) (F1 : ℕ → Matrix U1 X ℝ) :
    (G.prob2 F1).P G.hor = 0 ∧ ∀ t < G.hor, (G.prob2 F1).P t =
      (G.A t - G.B1 t * F1 t)ᵀ * (G.prob2 F1).P (t + 1) * (G.A t - G.B1 t * F1 t) +
        (G.R2 + (F1 t)ᵀ * G.S2 * F1 t) -
      (G.A t - G.B1 t * F1 t)ᵀ * (G.prob2 F1).P (t + 1) * G.B2 t *
        ((G.B2 t)ᵀ * (G.prob2 F1).P (t + 1) * G.B2 t + G.Q2)⁻¹ *
        ((G.B2 t)ᵀ * (G.prob2 F1).P (t + 1) * (G.A t - G.B1 t * F1 t)) := by
  refine ⟨(G.prob2 F1).P_hor, fun t ht => ?_⟩
  rw [(G.prob2 F1).P_succ ht]
  simp only [Miao.LinearQuadratic.LSProblem.T, Miao.LinearQuadratic.LSProblem.G,
    Miao.LinearQuadratic.LSProblem.N, Miao.LinearQuadratic.LSFinProblem.stage]
  simp only [prob2, hβ, one_smul, transpose_zero, zero_add]
  rw [add_comm G.Q2]
  simp only [Matrix.mul_assoc]
  abel

omit [DecidableEq U2] in
/-- A proved instance (`B₂ = 0`): player 2 cannot move the state, so `F₂ = 0` and player 1's
regulator rule form a Markov perfect equilibrium. -/
theorem lq_mpe_exists_B2_zero (hR1 : G.R1.PosSemidef) (hS1 : G.S1.PosSemidef)
    (hQ1 : G.Q1.PosDef) (hR2 : G.R2.PosSemidef) (hS2 : G.S2.PosSemidef) (hQ2 : G.Q2.PosDef)
    (hβ : 0 < G.β) (hB2 : ∀ t, G.B2 t = 0) :
    G.IsMPE (fun t => (G.prob1 fun _ => 0).Fg t) fun _ => 0 := by
  classical
  refine G.lq_mpe hR1 hS1 hQ1 hR2 hS2 hQ2 hβ (fun t _ => rfl) fun t _ => ?_
  simp only [Miao.LinearQuadratic.LSFinProblem.Fg, Miao.LinearQuadratic.LSProblem.F,
    Miao.LinearQuadratic.LSProblem.N, Miao.LinearQuadratic.LSFinProblem.stage]
  simp [prob2, hB2]

end LQGame

/-- `F = M⁻¹N ↔ MF = N` for invertible `M`. -/
theorem lq_inv_mul_iff {U V : Type*} [Fintype U] [DecidableEq U] (M : Matrix U U ℝ)
    (hM : IsUnit M.det) (F N : Matrix U V ℝ) : F = M⁻¹ * N ↔ M * F = N :=
  ⟨fun h => by rw [h, mul_nonsing_inv_cancel_left _ _ hM],
    fun h => by rw [← h, nonsing_inv_mul_cancel_left _ _ hM]⟩

/-- LS, p. 242: given `P₁`, `P₂` (and invertible `B₁'P₁B₁ + Q₁`, `B₂'P₂B₂ + Q₂`), the gains
(7.7.4) and (7.7.6) are the solutions of the linear system
`(B₁'P₁B₁ + Q₁)F₁ + B₁'P₁B₂F₂ = B₁'P₁A`, `B₂'P₂B₁F₁ + (B₂'P₂B₂ + Q₂)F₂ = B₂'P₂A`. -/
theorem eq_7_7_linear {X U1 U2 : Type*} [Fintype X] [Fintype U1] [Fintype U2]
    [DecidableEq U1] [DecidableEq U2] {A : Matrix X X ℝ}
    {B1 : Matrix X U1 ℝ} {B2 : Matrix X U2 ℝ} {P1 P2 : Matrix X X ℝ} {Q1 : Matrix U1 U1 ℝ}
    {Q2 : Matrix U2 U2 ℝ} (h1 : IsUnit (B1ᵀ * P1 * B1 + Q1).det)
    (h2 : IsUnit (B2ᵀ * P2 * B2 + Q2).det) (F1 : Matrix U1 X ℝ) (F2 : Matrix U2 X ℝ) :
    (F1 = (B1ᵀ * P1 * B1 + Q1)⁻¹ * (B1ᵀ * P1 * (A - B2 * F2)) ∧
        F2 = (B2ᵀ * P2 * B2 + Q2)⁻¹ * (B2ᵀ * P2 * (A - B1 * F1))) ↔
      ((B1ᵀ * P1 * B1 + Q1) * F1 + B1ᵀ * P1 * B2 * F2 = B1ᵀ * P1 * A ∧
        B2ᵀ * P2 * B1 * F1 + (B2ᵀ * P2 * B2 + Q2) * F2 = B2ᵀ * P2 * A) := by
  rw [lq_inv_mul_iff _ h1, lq_inv_mul_iff _ h2, Matrix.mul_sub, Matrix.mul_sub]
  constructor
  · rintro ⟨e1, e2⟩
    refine ⟨?_, ?_⟩
    · rw [e1, Matrix.mul_assoc (B1ᵀ * P1)]; abel
    · rw [e2, Matrix.mul_assoc (B2ᵀ * P2)]; abel
  · rintro ⟨e1, e2⟩
    refine ⟨?_, ?_⟩
    · rw [← Matrix.mul_assoc (B1ᵀ * P1), ← e1]; abel
    · rw [← Matrix.mul_assoc (B2ᵀ * P2), ← e2]; abel

end LS.RecursiveEquilibriumI

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises of Chapter 7

Ljungqvist and Sargent (LS), Exercises 7.1–7.7, pp. 244–248: the analytic parts.

* **7.1** (competitive firm): the Bellman equation (`exercise_7_1_a`), the regulator form with
  state `[y, Y, 1]` and control `y' − y` (`exercise_7_1_b`), the exact solution at the printed
  parameters, `h₀ = 3781/39`, `h₁ = 1`, `h₂ = −361/7800` (`exercise_7_1_c`), the actual law with
  `n` firms `Y' = nh₀ + (h₁ + nh₂)Y` (`exercise_7_1_d`), the Euler equation (`exercise_7_1_e`).
* **7.2** (rational expectations): `y_t = Y_t` for all `t` iff `H` is a fixed point of `M`
  (`exercise_7_2_def`); of the printed candidates, (i) and (ii) are not equilibria and (iii) agrees
  with the exact equilibrium to the printed digits (`exercise_7_2_a`); the iterative algorithm:
  a convergent iteration of a continuous `M` stops at an equilibrium (`exercise_7_2_b`), but need
  not converge (`ree_iteration_diverges`).
* **7.3** (welfare): the planner's Bellman equation (`exercise_7_3_a`), its regulator form
  (`exercise_7_3_b`) and the comparison with 7.2: the planner's law is the equilibrium law
  (`exercise_7_3_c`).
* **7.4** (monopoly): the monopolist is the planner with curvature `2A₁`; Bellman and Euler
  equations and optimality (`exercise_7_4_a`); its law adjusts faster and its steady state
  `A₀/(2A₁)` is half the competitive one (`exercise_7_4_c`).
* **7.5** (duopoly): the definition of MPE and the Bellman and Euler equations
  (`exercise_7_5_a`, `exercise_7_5_b`).
* **7.6** (self-control): the Markov perfect equilibrium of the personalities and the recursion
  for `V_j`, `W_j` (`SCIsMPE`, `exercise_7_6_b`); `W_j` is the value of
  `u(c_{T−j}) + βu(c_{T−j+1}) + … + βʲu(c_T)` (`exercise_7_6_b_sum`): the printed last weight
  `β^{T−j}` is wrong (`exercise_7_6_b_printed_false`); with `δ = 1` the recursion is ordinary
  dynamic programming (`exercise_7_6_delta_one`); the closed-form equilibrium with log utility and
  `f(k) = k` (`exercise_7_6_log`); the commitment problem and its Bellman equations
  (`exercise_7_6_c`).
* **7.7** (equilibrium search): the Bellman equations (`SearchBellman`), the reservation-wage
  form of the decision rule (`exercise_7_7_b`), the acceptance rate (`exercise_7_7_c`), the
  recursive competitive equilibrium (`SearchRCE`) with a proved instance (`exercise_7_7_d`),
  and the law of motion keeps `U` in `[0, 1]` (`exercise_7_7_law`).

Not formalised: the Matlab computations of 7.1(c), 7.3(b), 7.4(b), 7.5(c) (the exact values of
7.1(c) are given instead).
-/

namespace LS.RecursiveEquilibriumI

open Filter Topology MeasureTheory Matrix

/-! ## Exercise 7.1 -/

/-- LS, Exercise 7.1(a), p. 245: the firm's Bellman equation, solved by the value and policy of
`FirmProblem`. -/
theorem exercise_7_1_a {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (y Y : ℝ) :
    IsGreatest (Set.range fun y' => firmReturn d A0 A1 y Y y' +
        β * firmV β d A0 A1 H0 H1 y' (lawH H0 H1 Y)) (firmV β d A0 A1 H0 H1 y Y) :=
  (eq_7_2_5 hβ0 hβ1 hd hH y Y).1

/-- The state cost of Exercise 7.1(b): `x'Rx = −(A₀y − A₁yY)` for `x = [y, Y, 1]`. -/
noncomputable def ex71R (A0 A1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, A1 / 2, -A0 / 2; A1 / 2, 0, 0; -A0 / 2, 0, 0]

/-- The transition matrix of Exercise 7.1(b). -/
noncomputable def ex71A (H0 H1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, H1, H0; 0, 0, 1]

/-- The state `x = [y, Y, 1]` of Exercise 7.1(b). -/
def ex71x (y Y : ℝ) : Fin 3 → ℝ := ![y, Y, 1]

/-- LS, Exercise 7.1(b), p. 245: the firm's problem as a discounted optimal linear regulator with
state `x = [y, Y, 1]` and control `u = y' − y`: the return is `−(x'Rx + (d/2)u²)` and the
transition is `x' = Ax + Bu`, `B = [1, 0, 0]'`. -/
theorem exercise_7_1_b (d A0 A1 H0 H1 y Y u : ℝ) :
    -(ex71x y Y ⬝ᵥ (ex71R A0 A1 *ᵥ ex71x y Y) + d / 2 * u ^ 2) =
        firmReturn d A0 A1 y Y (y + u) ∧
      ex71A H0 H1 *ᵥ ex71x y Y + u • ex71x 1 0 - u • ex71x 0 0 = ex71x (y + u) (lawH H0 H1 Y) := by
  constructor
  · simp [ex71x, ex71R, firmReturn, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  · funext i
    fin_cases i <;> simp [ex71x, ex71A, lawH, Matrix.vecHead, Matrix.vecTail, add_comm, mul_comm]

/-- LS, Exercise 7.1(c), p. 245: at `A₀ = 100`, `A₁ = .05`, `β = .95`, `d = 10`, `H₀ = 95.5`,
`H₁ = .95` the solution `y_{t+1} = h₀ + h₁y_t + h₂Y_t` has, exactly, `h₀ = 3781/39`, `h₁ = 1`,
`h₂ = −361/7800`. -/
theorem exercise_7_1_c (y Y : ℝ) :
    firmH 0.95 10 100 0.05 95.5 0.95 y Y = 3781 / 39 + 1 * y + (-361 / 7800) * Y := by
  simp only [firmH, firmK0, firmK2]
  norm_num
  ring

/-- LS, Exercise 7.1(d), p. 245: if `n` identical firms follow `y' = h₀ + h₁y + h₂Y`, then with
`Y = ny` the market follows `Y' = nh₀ + (h₁ + nh₂)Y`. -/
theorem exercise_7_1_d {n : ℝ} (hn : n ≠ 0) (h0 h1 h2 Y : ℝ) :
    n * (h0 + h1 * (Y / n) + h2 * Y) = n * h0 + (h1 + n * h2) * Y := by
  field_simp
  ring

/-- LS, Exercise 7.1(e), p. 245: the firm's Euler equation along its optimal path. -/
theorem exercise_7_1_e {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (y0 Y0 : ℝ) (t : ℕ) :
    -d * (firmPath β d A0 A1 H0 H1 y0 Y0 (t + 1) - firmPath β d A0 A1 H0 H1 y0 Y0 t) +
      β * (A0 - A1 * (lawH H0 H1)^[t + 1] Y0 + d * (firmPath β d A0 A1 H0 H1 y0 Y0 (t + 2) -
        firmPath β d A0 A1 H0 H1 y0 Y0 (t + 1))) = 0 :=
  eq_7_2_7 hβ0 hβ1 hd hH y0 Y0 t

/-! ## Exercise 7.2 -/

/-- LS, Exercise 7.2, p. 245: the definition of a rational expectations equilibrium. With
`n = 1`, the firm's optimal behaviour implies `y_t = Y_t` for all `t ≥ 0` (from every
`y₀ = Y₀`) iff `H` is a fixed point of `M`. -/
theorem exercise_7_2_def (β d A0 A1 H0 H1 : ℝ) :
    (∀ Y0 : ℝ, ∀ t, firmPath β d A0 A1 H0 H1 Y0 Y0 t = (lawH H0 H1)^[t] Y0) ↔
      mapM 1 β d A0 A1 (H0, H1) = (H0, H1) := by
  have hstep : ∀ Y, Y + firmK0 β d A0 A1 H0 H1 - firmK2 β d A1 H1 * Y =
      (mapM 1 β d A0 A1 (H0, H1)).1 + (mapM 1 β d A0 A1 (H0, H1)).2 * Y := by
    intro Y; simp only [mapM]; ring
  constructor
  · intro h
    have e : ∀ Y, (mapM 1 β d A0 A1 (H0, H1)).1 + (mapM 1 β d A0 A1 (H0, H1)).2 * Y =
        H0 + H1 * Y := by
      intro Y
      have := h Y 1
      rw [firmPath_succ] at this
      simp only [firmPath, qaPath, Function.iterate_zero, id_eq, Function.iterate_one] at this
      rw [← hstep]; exact this
    have e0 := e 0
    have e1 := e 1
    simp only [mul_zero, add_zero, mul_one] at e0 e1
    ext
    · exact e0
    · simp only; linarith
  · intro hfix Y0 t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [firmPath_succ, ih, hstep, hfix, Function.iterate_succ_apply']
      rfl

/-- LS, Exercise 7.2(a), p. 245: at `A₀ = 100`, `A₁ = .05`, `β = .95`, `d = 10`, the candidates
(i) `(94.0888, .9211)` and (ii) `(93.22, .9433)` are not rational expectations equilibria, while
the equilibrium `(H₀, H₁)` (unique with `|H₁| ≤ 1`) satisfies
`.95245906270392 < H₁ < .952459062703925` and `95.08187459215 < H₀ < 95.08187459216`, in
agreement with (iii) `(95.08187459215024, .95245906270392)` to the printed precision (the
printed `H₀` is off in its last three digits). -/
theorem exercise_7_2_a :
    mapM 1 0.95 10 100 0.05 (94.0888, 0.9211) ≠ (94.0888, 0.9211) ∧
      mapM 1 0.95 10 100 0.05 (93.22, 0.9433) ≠ (93.22, 0.9433) ∧
      ∀ H : ℝ × ℝ, |H.2| ≤ 1 → mapM 1 0.95 10 100 0.05 H = H →
        (0.95245906270392 < H.2 ∧ H.2 < 0.952459062703925) ∧
          (95.08187459215 < H.1 ∧ H.1 < 95.08187459216) := by
  have hb0 : (0 : ℝ) < 0.95 := by norm_num
  have hb1 : (0.95 : ℝ) < 1 := by norm_num
  have hd : (0 : ℝ) < 10 := by norm_num
  have hA : (0 : ℝ) < 0.05 := by norm_num
  refine ⟨fun h => ?_, fun h => ?_, fun H hH hfix => ?_⟩
  · have := (ree_iff one_pos hb0 hb1 hd hA (by norm_num [abs_le])).1 h
    norm_num [reeQuad] at this
  · have := (ree_iff one_pos hb0 hb1 hd hA (by norm_num [abs_le])).1 h
    norm_num [reeQuad] at this
  · obtain ⟨H0, H1⟩ := H
    obtain ⟨hq, e⟩ := (ree_iff one_pos hb0 hb1 hd hA hH).1 hfix
    have hb := ree_root_bracket (a := 0.95245906270392) (b := 0.952459062703925) zero_le_one hb0
      hb1 hd hA.le (by norm_num) (by norm_num) (by norm_num) (by norm_num [reeQuad])
      (by norm_num [reeQuad]) (abs_le.1 hH) hq
    simp only at hb ⊢
    refine ⟨hb, ?_⟩
    simp only at e
    rw [e]
    constructor <;> norm_num <;> linarith [hb.1, hb.2]

/-- LS, Exercise 7.2(b), p. 245: the iterative algorithm (iterate `M` from a guess) can only
stop at an equilibrium: if the iterates converge to `L` and `M` is continuous at `L`, then
`M(L) = L`. (It need not converge: `ree_iteration_diverges`.) -/
theorem exercise_7_2_b (M : ℝ × ℝ → ℝ × ℝ) (H L : ℝ × ℝ) (hM : ContinuousAt M L)
    (hconv : Tendsto (fun k => M^[k] H) atTop (𝓝 L)) : M L = L := by
  have h1 : Tendsto (fun k => M^[k + 1] H) atTop (𝓝 (M L)) := by
    have := hM.tendsto.comp hconv
    refine this.congr fun k => ?_
    simp [Function.iterate_succ_apply']
  exact tendsto_nhds_unique h1 ((tendsto_add_atTop_iff_nat 1).2 hconv)

/-! ## Exercise 7.3 -/

/-- LS, Exercise 7.3(a), p. 246: the planner's Bellman equation, solved by the value of the
equilibrium law. -/
theorem exercise_7_3_a {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hA1 : 0 < A1) (hH : |H1| ≤ 1) (hfix : mapM 1 β d A0 A1 (H0, H1) = (H0, H1)) (Y : ℝ) :
    IsGreatest (Set.range fun Y' => A0 * Y - A1 / 2 * Y ^ 2 - d / 2 * (Y' - Y) ^ 2 +
        β * plannerV β d A0 A1 H0 H1 Y') (plannerV β d A0 A1 H0 H1 Y) := by
  obtain ⟨hq, e⟩ := (ree_iff one_pos hβ0 hβ1 hd hA1 hH).1 hfix
  have e' : A1 * H0 = (1 - H1) * A0 := by rw [e]; field_simp
  exact (eq_7_2_13 hβ0 hβ1 hd hA1 hH hq e' Y).1

/-- The state cost of Exercise 7.3(b): `x'Rx = −(A₀Y − A₁Y²/2)` for `x = [Y, 1]`. -/
noncomputable def ex73R (A0 A1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![A1 / 2, -A0 / 2; -A0 / 2, 0]

/-- The state `x = [Y, 1]` of Exercise 7.3(b). -/
def ex73x (Y : ℝ) : Fin 2 → ℝ := ![Y, 1]

/-- LS, Exercise 7.3(b), p. 246: the planner's problem as a regulator with state `x = [Y, 1]`
and control `u = Y' − Y`: the surplus is `−(x'Rx + (d/2)u²)` and `x' = x + Bu`,
`B = [1, 0]'`. -/
theorem exercise_7_3_b (d A0 A1 Y u : ℝ) :
    -(ex73x Y ⬝ᵥ (ex73R A0 A1 *ᵥ ex73x Y) + d / 2 * u ^ 2) =
        A0 * Y - A1 / 2 * Y ^ 2 - d / 2 * ((Y + u) - Y) ^ 2 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ex73x Y + u • ex73x 1 - u • ex73x 0 = ex73x (Y + u) := by
  constructor
  · simp [ex73x, ex73R, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  · funext i
    fin_cases i <;> simp [ex73x]

/-- LS, Exercise 7.3(c), p. 246: the planner's optimal law `Y_{t+1} = s₀ + s₁Y_t` is the
rational expectations equilibrium of Exercise 7.2: a linear law with `|s₁| ≤ 1` is optimal for
the planner from every `Y₀` iff it is a fixed point of `M`. -/
theorem exercise_7_3_c {β d A0 A1 s0 s1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hA1 : 0 < A1) (hs : |s1| ≤ 1) :
    (∀ Y0, qaOptimal (qaF (plannerF A0 A1) (fun _ : Unit => ()) ()) d β
      (qaPath (fun _ : Unit => ()) (plannerPol s0 s1) () Y0)) ↔
      mapM 1 β d A0 A1 (s0, s1) = (s0, s1) :=
  planner_iff_ree hβ0 hβ1 hd hA1 hs

/-! ## Exercise 7.4 -/

/-- The monopolist's period return `(A₀ − A₁Y)Y` is the planner's with curvature `a = 2A₁`. -/
theorem exercise_7_4_return (A0 A1 Y : ℝ) : (A0 - A1 * Y) * Y = plannerF A0 (2 * A1) () Y := by
  simp only [plannerF]; ring

/-- The monopoly law exists: a root `H₁ ∈ (0, 1)` of `dβx² − (d(1 + β) + 2A₁β)x + d` with
`H₀ = (1 − H₁)A₀/(2A₁)`. -/
theorem monopoly_law_exists {β d A0 A1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hA1 : 0 < A1) : ∃ H1 : ℝ, 0 < H1 ∧ H1 < 1 ∧ reeQuad 1 β d (2 * A1) H1 = 0 ∧
      2 * A1 * ((1 - H1) * A0 / (2 * A1)) = (1 - H1) * A0 := by
  obtain ⟨⟨H0, H1⟩, ⟨hH, hfix, h0, h1⟩, -⟩ :=
    ree_exists_unique (A0 := A0) (n := 2) two_pos hβ0 hβ1 hd hA1
  obtain ⟨hq, -⟩ := (ree_iff two_pos hβ0 hβ1 hd hA1 hH).1 hfix
  refine ⟨H1, h0, h1, ?_, by field_simp⟩
  simp only [reeQuad] at hq ⊢
  linear_combination hq

/-- LS, Exercise 7.4(a), p. 246: the monopolist's Bellman equation
`V(Y) = max_{Y'} {(A₀ − A₁Y)Y − .5d(Y' − Y)² + βV(Y')}` holds for the value of the law
`Y' = H₀ + H₁Y` (`H₁` the root in `(0, 1)` of `dβx² − (d(1 + β) + 2A₁β)x + d`,
`H₀ = (1 − H₁)A₀/(2A₁)`), whose paths are optimal and satisfy the Euler equation
`−d(Y' − Y) + β(A₀ − 2A₁Y' + d(Y'' − Y')) = 0`. -/
theorem exercise_7_4_a {β d A0 A1 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hA1 : 0 < A1) (hH1 : 0 < H1 ∧ H1 < 1) (hq : reeQuad 1 β d (2 * A1) H1 = 0) (Y : ℝ) :
    let H0 := (1 - H1) * A0 / (2 * A1)
    IsGreatest (Set.range fun Y' => (A0 - A1 * Y) * Y - d / 2 * (Y' - Y) ^ 2 +
        β * plannerV β d A0 (2 * A1) H0 H1 Y') (plannerV β d A0 (2 * A1) H0 H1 Y) ∧
      (∀ Y0, qaOptimal (qaF (plannerF A0 (2 * A1)) (fun _ : Unit => ()) ()) d β
        (qaPath (fun _ : Unit => ()) (plannerPol H0 H1) () Y0)) ∧
      -d * (lawH H0 H1 Y - Y) + β * (A0 - 2 * A1 * lawH H0 H1 Y +
        d * (lawH H0 H1 (lawH H0 H1 Y) - lawH H0 H1 Y)) = 0 := by
  intro H0
  have ha : 0 < 2 * A1 := by positivity
  have hH : |H1| ≤ 1 := abs_le.2 ⟨by linarith, hH1.2.le⟩
  have e : 2 * A1 * H0 = (1 - H1) * A0 := by simp only [H0]; field_simp
  refine ⟨?_, fun Y0 => planner_optimal hβ0 hβ1 hd ha hH hq e Y0,
    planner_euler_alg hq e ha.ne' Y⟩
  have h := (eq_7_2_13 hβ0 hβ1 hd ha hH hq e Y).1
  have hr : ∀ Y', A0 * Y - 2 * A1 / 2 * Y ^ 2 - d / 2 * (Y' - Y) ^ 2 +
      β * plannerV β d A0 (2 * A1) H0 H1 Y' = (A0 - A1 * Y) * Y - d / 2 * (Y' - Y) ^ 2 +
      β * plannerV β d A0 (2 * A1) H0 H1 Y' := fun Y' => by ring
  simp only [hr] at h
  exact h

/-- LS, Exercise 7.4(c), p. 246 (comparison with 7.3): the monopolist's law adjusts faster than
the competitive one (`0 < H₁ᵐ < H₁ᶜ`), and its steady state `A₀/(2A₁)` is below the competitive
steady state `A₀/A₁` (for `A₀ > 0`): the monopolist restricts output. -/
theorem exercise_7_4_c {β d A0 A1 Hm Hc : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hA0 : 0 < A0) (hA1 : 0 < A1) (hm : |Hm| ≤ 1) (hqm : reeQuad 1 β d (2 * A1) Hm = 0)
    (hc : 0 < Hc ∧ Hc < 1) (hqc : reeQuad 1 β d A1 Hc = 0) :
    0 < Hm ∧ Hm < Hc ∧ A0 / (2 * A1) < A0 / A1 := by
  have hq0 : 0 < reeQuad 1 β d (2 * A1) 0 := by simp [reeQuad, hd]
  have hqHc : reeQuad 1 β d (2 * A1) Hc < 0 := by
    have : reeQuad 1 β d (2 * A1) Hc = reeQuad 1 β d A1 Hc - A1 * β * Hc := by
      simp only [reeQuad]; ring
    rw [this, hqc]
    have := mul_pos (mul_pos hA1 hβ0) hc.1
    linarith
  have hb := ree_root_bracket zero_le_one hβ0 hβ1 hd (by positivity : (0 : ℝ) ≤ 2 * A1)
    (by norm_num) hc.1.le hc.2.le hq0 hqHc (abs_le.1 hm) hqm
  refine ⟨hb.1, hb.2, ?_⟩
  rw [div_lt_div_iff_of_pos_left hA0 (by positivity) hA1]
  linarith

/-! ## Exercise 7.5 -/

/-- LS, Exercise 7.5(a), p. 246: firm `i`'s return `p_ty_{it} − .5d(y_{i,t+1} − y_{it})²` with
`p_t = A₀ − A₁(y₁ₜ + y₂ₜ)` is `duoR`, and a Markov perfect equilibrium of the industry is
`IsMPE (duoR d A₀ A₁) (duoR d A₀ A₁) β v₁ v₂ f₁ f₂`; the definition is satisfiable
(`mpe_instance`). -/
theorem exercise_7_5_a (d A0 A1 y1 y2 y1' y2' : ℝ) :
    (A0 - A1 * (y1 + y2)) * y1 - d / 2 * (y1' - y1) ^ 2 = duoR d A0 A1 y1 y2 y1' ∧
      (A0 - A1 * (y1 + y2)) * y2 - d / 2 * (y2' - y2) ^ 2 = duoR d A0 A1 y2 y1 y2' := by
  constructor
  · exact eq_7_6_3 d A0 A1 y1 y2 y1'
  · rw [add_comm y1 y2]; exact eq_7_6_3 d A0 A1 y2 y1 y2'

/-- LS, Exercise 7.5(b), p. 247: in a Markov perfect equilibrium each firm's value satisfies its
Bellman equation `v_i(y_i, y_{−i}) = max_{y'} {R_i + βv_i(y', f_{−i}(y_{−i}, y_i))}`, attained at
`f_i`, and, where `v_i` is differentiable, its Euler equation. -/
theorem exercise_7_5_b {d A0 A1 β : ℝ} {v1 v2 f1 f2 : ℝ → ℝ → ℝ}
    (h : IsMPE (duoR d A0 A1) (duoR d A0 A1) β v1 v2 f1 f2) (y1 y2 D : ℝ)
    (hD : HasDerivAt (fun y' => v1 y' (f2 y2 y1)) D (f1 y1 y2)) :
    IsGreatest (Set.range fun y' => duoR d A0 A1 y1 y2 y' + β * v1 y' (f2 y2 y1)) (v1 y1 y2) ∧
      IsGreatest (Set.range fun y' => duoR d A0 A1 y2 y1 y' + β * v2 y' (f1 y1 y2))
        (v2 y2 y1) ∧
      -d * (f1 y1 y2 - y1) + β * D = 0 :=
  ⟨(h.1 y1 y2).1, (h.2 y2 y1).1, mpe_euler h.1 y1 y2 D hD⟩

/-! ## Exercise 7.6 -/

/-- LS, Exercise 7.6(b), p. 247: the continuation values `W_j` given the decision rules
`σ_h` (`σ h` is the rule of the personality with `h` periods to go, personality `T − h`):
`W₀(k) = u(f(k))`, `W_{j+1}(k) = u(c_{j+1}(k)) + βW_j(f(k) − c_{j+1}(k))`. -/
noncomputable def scW (u f : ℝ → ℝ) (β : ℝ) (σ : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun k => u (f k)
  | j + 1 => fun k => u (σ (j + 1) k) + β * scW u f β σ j (f k - σ (j + 1) k)

/-- `V_{j+1}(k) = u(c_{j+1}(k)) + βδW_j(f(k) − c_{j+1}(k))`. -/
noncomputable def scV (u f : ℝ → ℝ) (β δ : ℝ) (σ : ℕ → ℝ → ℝ) (j : ℕ) (k : ℝ) : ℝ :=
  u (σ (j + 1) k) + β * δ * scW u f β σ j (f k - σ (j + 1) k)

/-- LS, Exercise 7.6(a), p. 247: a Markov perfect equilibrium of the `T + 1` personalities, on
the states `D` with choice sets `Γ(k)`: for every personality `t = T − (j + 1) < T` and state `k`,
its rule `σ_{j+1}` chooses a feasible `c` maximising `u(c) + βδW_j(f(k) − c)`, where `W_j` is the
continuation utility (weights `1, β, β², …`) under the later personalities' rules; personality
`T` consumes `f(k)`. -/
def SCIsMPE (u f : ℝ → ℝ) (β δ : ℝ) (T : ℕ) (D : ℝ → Prop) (Γ : ℝ → Set ℝ)
    (σ : ℕ → ℝ → ℝ) : Prop :=
  ∀ j < T, ∀ k, D k → σ (j + 1) k ∈ Γ k ∧
    ∀ c ∈ Γ k, u c + β * δ * scW u f β σ j (f k - c) ≤ scV u f β δ σ j k

/-- LS, Exercise 7.6(b), p. 247: the Markov perfect equilibrium is computed by the recursion
`V_{j+1}(k) = max_c {u(c) + βδW_j(k')}`, `W_{j+1}(k) = u(c_{j+1}(k)) + βW_j(f(k) − c_{j+1}(k))`:
`σ` is an MPE iff each `σ_{j+1}` is a maximiser defining `V_{j+1}`. -/
theorem exercise_7_6_b (u f : ℝ → ℝ) (β δ : ℝ) (T : ℕ) (D : ℝ → Prop) (Γ : ℝ → Set ℝ)
    (σ : ℕ → ℝ → ℝ) :
    SCIsMPE u f β δ T D Γ σ ↔ ∀ j < T, ∀ k, D k → σ (j + 1) k ∈ Γ k ∧
      IsGreatest ((fun c => u c + β * δ * scW u f β σ j (f k - c)) '' Γ k)
        (scV u f β δ σ j k) := by
  constructor
  · intro h j hj k hk
    obtain ⟨hmem, hmax⟩ := h j hj k hk
    exact ⟨hmem, ⟨σ (j + 1) k, hmem, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; exact hmax c hc⟩
  · intro h j hj k hk
    obtain ⟨hmem, -, hub⟩ := h j hj k hk
    exact ⟨hmem, fun c hc => hub ⟨c, hc, rfl⟩⟩

/-- The capital path from `k` when `j` periods remain: `k_{i+1} = f(k_i) − σ_{j−i}(k_i)`. -/
noncomputable def scPath (f : ℝ → ℝ) (σ : ℕ → ℝ → ℝ) (j : ℕ) (k : ℝ) : ℕ → ℝ
  | 0 => k
  | i + 1 => f (scPath f σ j k i) - σ (j - i) (scPath f σ j k i)

/-- The consumption path: `c_i = σ_{j−i}(k_i)` for `i < j`, and the last personality consumes
`c_j = f(k_j)`. -/
noncomputable def scCons (f : ℝ → ℝ) (σ : ℕ → ℝ → ℝ) (j : ℕ) (k : ℝ) (i : ℕ) : ℝ :=
  if i < j then σ (j - i) (scPath f σ j k i) else f (scPath f σ j k i)

theorem scPath_succ (f : ℝ → ℝ) (σ : ℕ → ℝ → ℝ) (j : ℕ) (k : ℝ) (i : ℕ) :
    scPath f σ (j + 1) k (i + 1) = scPath f σ j (f k - σ (j + 1) k) i := by
  induction i with
  | zero => simp [scPath]
  | succ i ih =>
    change f (scPath f σ (j + 1) k (i + 1)) - σ (j + 1 - (i + 1)) (scPath f σ (j + 1) k (i + 1)) =
      f (scPath f σ j (f k - σ (j + 1) k) i) - σ (j - i) (scPath f σ j (f k - σ (j + 1) k) i)
    rw [ih, show j + 1 - (i + 1) = j - i by omega]

/-- LS, Exercise 7.6(b), p. 247, **corrected**: `W_j(k)` is the value of
`u(c_{T−j}) + βu(c_{T−j+1}) + … + βʲu(c_T)` along the path generated by the rules: the weights
are `βⁱ`, `i = 0, …, j`, so the last is `βʲ`, not the printed `β^{T−j}`. -/
theorem exercise_7_6_b_sum (u f : ℝ → ℝ) (β : ℝ) (σ : ℕ → ℝ → ℝ) (j : ℕ) (k : ℝ) :
    scW u f β σ j k = ∑ i ∈ Finset.range (j + 1), β ^ i * u (scCons f σ j k i) := by
  induction j generalizing k with
  | zero => simp [scW, scCons, scPath]
  | succ j ih =>
    rw [Finset.sum_range_succ']
    change u (σ (j + 1) k) + β * scW u f β σ j (f k - σ (j + 1) k) = _
    rw [ih, Finset.mul_sum]
    simp only [pow_zero, one_mul]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hc : scCons f σ (j + 1) k (i + 1) = scCons f σ j (f k - σ (j + 1) k) i := by
        simp only [scCons, scPath_succ, show (i + 1 < j + 1) = (i < j) by simp,
          show j + 1 - (i + 1) = j - i by omega]
      rw [hc, pow_succ]; ring

/-- LS, Exercise 7.6(b), p. 247, **the printed weight is false**: with `u(c) = log(1 + c)`,
`f(k) = k`, `β = 1/2`, `T = 3`, the rule `σ₁ ≡ 0` and `k = e − 1`, `W₁(k) = u(0) + βu(k) = 1/2`,
while the printed `u(c_{T−1}) + β^{T−1}u(c_T)` is `1/4`. -/
theorem exercise_7_6_b_printed_false :
    scW (fun c => Real.log (1 + c)) id (1 / 2) (fun _ _ => 0) 1 (Real.exp 1 - 1) = 1 / 2 ∧
      Real.log (1 + 0) + (1 / 2 : ℝ) ^ (3 - 1) * Real.log (1 + (Real.exp 1 - 1)) = 1 / 4 := by
  exact ⟨by simp [scW], by simp; norm_num⟩

/-- LS, Exercise 7.6, p. 247: with `δ = 1` the recursion is ordinary dynamic programming:
`V_{j+1} = W_{j+1}` (preferences are time consistent). -/
theorem exercise_7_6_delta_one (u f : ℝ → ℝ) (β : ℝ) (σ : ℕ → ℝ → ℝ) (j : ℕ) (k : ℝ) :
    scV u f β 1 σ j k = scW u f β σ (j + 1) k := by
  simp [scV, scW]

/-- `log c + K log(k − c) ≤ log c* + K log(k − c*)` for `c* = k/(1 + K)`, `0 < c < k`, `K > 0`. -/
theorem sc_log_max {K k c : ℝ} (hK : 0 < K) (hc0 : 0 < c) (hck : c < k) :
    Real.log c + K * Real.log (k - c) ≤
      Real.log (k / (1 + K)) + K * Real.log (k - k / (1 + K)) := by
  have hk : 0 < k := hc0.trans hck
  set cs := k / (1 + K)
  have hcs : 0 < cs := by positivity
  have hkcs : k - cs = K * cs := by simp only [cs]; field_simp; ring
  have hkcs0 : 0 < k - cs := by rw [hkcs]; positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hc0 hcs)
  have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < k - c) hkcs0)
  rw [Real.log_div hc0.ne' hcs.ne'] at h1
  rw [Real.log_div (by linarith) hkcs0.ne'] at h2
  have e1 : c / cs - 1 = (c - cs) / cs := by field_simp
  have e2 : (k - c) / (k - cs) - 1 = (cs - c) / (K * cs) := by rw [← hkcs]; field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  have h3 : K * ((cs - c) / (K * cs)) = (cs - c) / cs := by field_simp
  have h4 := mul_le_mul_of_nonneg_left h2 hK.le
  rw [h3] at h4
  have h5 : (c - cs) / cs + (cs - c) / cs = 0 := by field_simp; ring
  linarith

/-- `b_j = 1 + β + … + βʲ`. -/
noncomputable def scB (β : ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1), β ^ i

/-- The log-utility rules: `σ_{j+1}(k) = k/(1 + βδb_j)`, and the last personality consumes all. -/
noncomputable def scLogRule (β δ : ℝ) (h : ℕ) (k : ℝ) : ℝ :=
  if h = 0 then k else k / (1 + β * δ * scB β (h - 1))

theorem scB_pos {β : ℝ} (hβ : 0 ≤ β) (j : ℕ) : 0 < scB β j := by
  rw [scB, Finset.sum_range_succ']
  have : 0 ≤ ∑ i ∈ Finset.range j, β ^ (i + 1) :=
    Finset.sum_nonneg fun i _ => pow_nonneg hβ _
  simp only [pow_zero]
  linarith

theorem scB_succ (β : ℝ) (j : ℕ) : scB β (j + 1) = 1 + β * scB β j := by
  rw [scB, Finset.sum_range_succ', scB, Finset.mul_sum]
  simp only [pow_zero, pow_succ]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Under the log-utility rules, `W_j(k) = a_j + b_j log k` for `k > 0`. -/
theorem sc_log_W {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (j : ℕ) :
    ∃ a : ℝ, ∀ k > 0, scW Real.log id β (scLogRule β δ) j k = a + scB β j * Real.log k := by
  induction j with
  | zero => exact ⟨0, fun k _ => by simp [scW, scB]⟩
  | succ j ih =>
    obtain ⟨a, ha⟩ := ih
    set K := β * δ * scB β j
    have hK : 0 < K := by have := scB_pos hβ.le j; positivity
    refine ⟨-Real.log (1 + K) + β * (a + scB β j * (Real.log K - Real.log (1 + K))),
      fun k hk => ?_⟩
    have hr : scLogRule β δ (j + 1) k = k / (1 + K) := by simp [scLogRule, K]
    have hkc : k - k / (1 + K) = k * K / (1 + K) := by field_simp; ring
    have hpos : 0 < k * K / (1 + K) := by positivity
    simp only [scW, id, hr]
    rw [hkc, ha _ hpos, Real.log_div hk.ne' (by positivity), Real.log_div (by positivity)
      (by positivity), Real.log_mul hk.ne' hK.ne', scB_succ]
    ring

/-- LS, Exercise 7.6, p. 247: **a closed-form Markov perfect equilibrium.** With `u = log`,
`f(k) = k` (cake eating), states `k > 0` and choices `c ∈ (0, k)`, the rules
`σ_{j+1}(k) = k/(1 + βδ(1 + β + … + βʲ))` form a Markov perfect equilibrium for every `T`,
`β > 0`, `δ > 0`. -/
theorem exercise_7_6_log {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (T : ℕ) :
    SCIsMPE Real.log id β δ T (fun k => 0 < k) (fun k => Set.Ioo 0 k) (scLogRule β δ) := by
  intro j _ k hk
  obtain ⟨a, ha⟩ := sc_log_W hβ hδ j
  set K := β * δ * scB β j
  have hK : 0 < K := by have := scB_pos hβ.le j; positivity
  have hr : scLogRule β δ (j + 1) k = k / (1 + K) := by simp [scLogRule, K]
  have hlt : k / (1 + K) < k := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  refine ⟨by rw [hr]; exact ⟨by positivity, hlt⟩, fun c hc => ?_⟩
  simp only [scV, id, hr]
  rw [ha _ (by linarith [hc.2]), ha _ (by linarith)]
  have := sc_log_max hK hc.1 hc.2
  have e : ∀ x, Real.log x + β * δ * (a + scB β j * Real.log (k - x)) =
      Real.log x + K * Real.log (k - x) + β * δ * a := fun x => by simp only [K]; ring
  rw [e, e]
  linarith

/-- The value `∑_{i<n} βⁱu(c_i) + βⁿu(f(k_n))` of a plan `c` of length `n` from `k`
(`k_{i+1} = f(k_i) − c_i`, the last period consuming `f(k_n)`). -/
noncomputable def planVal (u f : ℝ → ℝ) (β : ℝ) : ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0, _, k => u (f k)
  | n + 1, c, k => u (c 0) + β * planVal u f β n (fun i => c (i + 1)) (f k - c 0)

/-- A plan of length `n` from `k` is feasible: `c_i ∈ Γ(k_i)` for `i < n`. -/
def PlanFeasible (f : ℝ → ℝ) (Γ : ℝ → Set ℝ) : ℕ → (ℕ → ℝ) → ℝ → Prop
  | 0, _, _ => True
  | n + 1, c, k => c 0 ∈ Γ k ∧ PlanFeasible f Γ n (fun i => c (i + 1)) (f k - c 0)

/-- LS, Exercise 7.6(c), p. 248: **the commitment problem.** The time-0 person chooses a whole
plan to maximise `u(c₀) + δ∑_{j=1}^T βʲu(c_j) = u(c₀) + δβ·planVal_{T−1}`. If `J` solves the
Bellman equations `J₀(k) = u(f(k))`, `J_{n+1}(k) = max_{c ∈ Γ(k)} {u(c) + βJ_n(f(k) − c)}` and
`J⁰(k) = max_{c ∈ Γ(k)} {u(c) + βδJ_{T−1}(f(k) − c)}`, then every feasible plan's continuation
value is at most `J_n` and its commitment value at most `J⁰`. -/
theorem exercise_7_6_c {u f : ℝ → ℝ} {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {Γ : ℝ → Set ℝ}
    {J : ℕ → ℝ → ℝ} {J0 : ℝ → ℝ} {T : ℕ} (hJ0 : ∀ k, J 0 k = u (f k))
    (hJ : ∀ n k, IsGreatest ((fun c => u c + β * J n (f k - c)) '' Γ k) (J (n + 1) k))
    (hJT : ∀ k, IsGreatest ((fun c => u c + β * δ * J T (f k - c)) '' Γ k) (J0 k)) :
    (∀ n c k, PlanFeasible f Γ n c k → planVal u f β n c k ≤ J n k) ∧
      ∀ c k, PlanFeasible f Γ (T + 1) c k →
        u (c 0) + β * δ * planVal u f β T (fun i => c (i + 1)) (f k - c 0) ≤ J0 k := by
  have hcont : ∀ n c k, PlanFeasible f Γ n c k → planVal u f β n c k ≤ J n k := by
    intro n
    induction n with
    | zero => intro c k _; simp [planVal, hJ0]
    | succ n ih =>
      intro c k hc
      have hc' : c 0 ∈ Γ k ∧ PlanFeasible f Γ n (fun i => c (i + 1)) (f k - c 0) := hc
      have h1 := ih _ _ hc'.2
      have h2 := (hJ n k).2 ⟨c 0, hc'.1, rfl⟩
      simp only [planVal]
      nlinarith
  refine ⟨hcont, fun c k hc => ?_⟩
  have hc' : c 0 ∈ Γ k ∧ PlanFeasible f Γ T (fun i => c (i + 1)) (f k - c 0) := hc
  have h1 := hcont _ _ _ hc'.2
  have h2 : u (c 0) + β * δ * J T (f k - c 0) ≤ J0 k :=
    (hJT k).2 (Set.mem_image_of_mem (fun c => u c + β * δ * J T (f k - c)) hc'.1)
  have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hβ hδ)
  linarith

/-- The greedy plan from the Bellman maximisers `g`: `c₀ = g_n(k)`, then the plan for `n − 1`
periods from `f(k) − c₀`. -/
noncomputable def greedyPlan (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) : ℕ → ℝ → ℕ → ℝ
  | 0, _, _ => 0
  | n + 1, k, 0 => g n k
  | n + 1, k, i + 1 => greedyPlan f g n (f k - g n k) i

/-- LS, Exercise 7.6(c): the plan built from the maximisers `g_n` of the Bellman equations is
feasible and attains `J_n`. -/
theorem exercise_7_6_c_attain {u f : ℝ → ℝ} {β : ℝ} {Γ : ℝ → Set ℝ} {J : ℕ → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ} (hJ0 : ∀ k, J 0 k = u (f k)) (hg : ∀ n k, g n k ∈ Γ k)
    (hJ : ∀ n k, J (n + 1) k = u (g n k) + β * J n (f k - g n k)) (n : ℕ) (k : ℝ) :
    PlanFeasible f Γ n (greedyPlan f g n k) k ∧
      planVal u f β n (greedyPlan f g n k) k = J n k := by
  induction n generalizing k with
  | zero => exact ⟨trivial, by simp [planVal, hJ0]⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (f k - g n k)
    have e1 : greedyPlan f g (n + 1) k 0 = g n k := rfl
    have e2 : (fun i => greedyPlan f g (n + 1) k (i + 1)) = greedyPlan f g n (f k - g n k) := rfl
    refine ⟨⟨hg n k, ?_⟩, ?_⟩
    · rw [e1, e2]; exact h1
    · change u (greedyPlan f g (n + 1) k 0) + β * planVal u f β n
        (fun i => greedyPlan f g (n + 1) k (i + 1)) (f k - greedyPlan f g (n + 1) k 0) = _
      rw [e1, e2, h2, hJ]

/-! ## Exercise 7.7 -/

/-- LS, Exercise 7.7, p. 248: unemployment compensation `c(U) = c(1/(1 + e^{−6U}) − .5)`. -/
noncomputable def cU (c U : ℝ) : ℝ := c * (1 / (1 + Real.exp (-6 * U)) - 0.5)

/-- LS, Exercise 7.7, p. 248: the law `U* = λ(1 − U) + (1 − φ(U))U`. -/
def searchLaw (lam : ℝ) (φ : ℝ → ℝ) (U : ℝ) : ℝ := lam * (1 - U) + (1 - φ U) * U

/-- LS, Exercise 7.7(a), p. 248: the Bellman equations given a perceived law `U' = Ψ(U)` and an
offer distribution `μ`: an employed worker at wage `w` has
`e(w, U) = w + β[(1 − λ)e(w, U') + λQ(U')]`, and an unemployed worker drawing `w` has
`v(w, U) = max{e(w, U), c(U) + βQ(U')}` with `Q(U) = ∫ v(w, U) dF(w)`. -/
def SearchBellman (β lam c : ℝ) (μ : Measure ℝ) (Ψ : ℝ → ℝ) (e : ℝ → ℝ → ℝ) (Q : ℝ → ℝ) :
    Prop :=
  (∀ w U, e w U = w + β * ((1 - lam) * e w (Ψ U) + lam * Q (Ψ U))) ∧
    ∀ U, Q U = ∫ w, max (e w U) (cU c U + β * Q (Ψ U)) ∂μ

/-- LS, Exercise 7.7(a)–(b): the employed worker's value is affine in the wage with slope
`1/(1 − β(1 − λ))`, the same at every `U`: `e(w, U) = e(0, U) + w/(1 − β(1 − λ))`, for any
solution of the employed Bellman equation bounded across `U`. -/
theorem exercise_7_7_a {β lam c : ℝ} {μ : Measure ℝ} {Ψ : ℝ → ℝ} {e : ℝ → ℝ → ℝ} {Q : ℝ → ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hB : SearchBellman β lam c μ Ψ e Q) (hbd : ∀ w, ∃ B, ∀ U, |e w U - e 0 U| ≤ B)
    (w U : ℝ) : e w U = e 0 U + w / (1 - β * (1 - lam)) := by
  set q := β * (1 - lam)
  have hq0 : 0 ≤ q := mul_nonneg hβ0 (by linarith)
  have hq1 : q < 1 := by
    have : q ≤ β := by simp only [q]; nlinarith
    linarith
  set D : ℝ → ℝ := fun U => e w U - e 0 U - w / (1 - q)
  have hq' : 1 - β * (1 - lam) ≠ 0 := by simp only [q] at hq1; linarith
  have hD : ∀ U, D U = q * D (Ψ U) := by
    intro U
    simp only [D, q]
    rw [hB.1 w U, hB.1 0 U]
    field_simp
    ring
  have hDn : ∀ n U, D U = q ^ n * D (Ψ^[n] U) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro U
      rw [ih, hD, Function.iterate_succ_apply', pow_succ]
      ring
  obtain ⟨B, hBd⟩ := hbd w
  have hDb : ∀ V, |D V| ≤ B + |w / (1 - q)| := fun V => by
    simp only [D]
    calc |e w V - e 0 V - w / (1 - q)| ≤ |e w V - e 0 V| + |w / (1 - q)| := abs_sub _ _
      _ ≤ _ := by linarith [hBd V]
  have hlim : Tendsto (fun n => q ^ n * (B + |w / (1 - q)|)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (B + |w / (1 - q)|)
  have hle : ∀ n, |D U| ≤ q ^ n * (B + |w / (1 - q)|) := fun n => by
    rw [hDn n U, abs_mul, abs_of_nonneg (pow_nonneg hq0 n)]
    exact mul_le_mul_of_nonneg_left (hDb _) (pow_nonneg hq0 n)
  have h0 : |D U| ≤ 0 := ge_of_tendsto' hlim hle
  have : D U = 0 := abs_nonpos_iff.1 h0
  simp only [D] at this
  linarith

/-- LS, Exercise 7.7(b), p. 248: **the unemployed worker's rule is a reservation wage**: there is
`w̄(U)` with "accept `w`" (`e(w, U) ≥ c(U) + βQ(U')`) iff `w ≥ w̄(U)`. -/
theorem exercise_7_7_b {β lam c : ℝ} {μ : Measure ℝ} {Ψ : ℝ → ℝ} {e : ℝ → ℝ → ℝ} {Q : ℝ → ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hB : SearchBellman β lam c μ Ψ e Q) (hbd : ∀ w, ∃ B, ∀ U, |e w U - e 0 U| ≤ B) :
    ∃ wbar : ℝ → ℝ, ∀ w U, cU c U + β * Q (Ψ U) ≤ e w U ↔ wbar U ≤ w := by
  have hq : 0 < 1 - β * (1 - lam) := by nlinarith
  refine ⟨fun U => (1 - β * (1 - lam)) * (cU c U + β * Q (Ψ U) - e 0 U), fun w U => ?_⟩
  rw [exercise_7_7_a hβ0 hβ1 hl0 hl1 hB hbd w U]
  constructor
  · intro h
    have : cU c U + β * Q (Ψ U) - e 0 U ≤ w / (1 - β * (1 - lam)) := by linarith
    rwa [le_div_iff₀ hq, mul_comm] at this
  · intro h
    have : cU c U + β * Q (Ψ U) - e 0 U ≤ w / (1 - β * (1 - lam)) := by
      rw [le_div_iff₀ hq, mul_comm]; exact h
    linarith

/-- LS, Exercise 7.7(c), p. 248: the fraction of unemployed workers accepting an offer is
`φ(U) = μ{w ≥ w̄(U)}`, which is `1 − F(w̄(U))` when the offer distribution has no atom at
`w̄(U)`. -/
theorem exercise_7_7_c (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) (hx : μ {x} = 0) :
    (μ (Set.Ici x)).toReal = 1 - (μ (Set.Iic x)).toReal := by
  have h1 : μ (Set.Ici x) = μ (Set.Ioi x) := by
    have e : Set.Ioi x = Set.Ici x \ {x} := by
      ext y
      simp only [Set.mem_Ioi, Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨h.le, h.ne'⟩, fun h => lt_of_le_of_ne h.1 (Ne.symm h.2)⟩
    rw [e, measure_sdiff_null hx]
  rw [h1, ← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

/-- LS, Exercise 7.7(d), p. 248: a recursive competitive equilibrium: value functions `e`, `Q`, a
reservation wage `w̄` and a perceived law `Ψ` such that (i) given `Ψ`, `e` and `Q` solve the
Bellman equations, (ii) `w̄` is the worker's decision rule, and (iii) the actual law
`U* = λ(1 − U) + (1 − φ(U))U` with `φ(U) = μ{w ≥ w̄(U)}` equals `Ψ`. -/
def SearchRCE (β lam c : ℝ) (μ : Measure ℝ) (Ψ : ℝ → ℝ) (e : ℝ → ℝ → ℝ) (Q : ℝ → ℝ)
    (wbar : ℝ → ℝ) : Prop :=
  SearchBellman β lam c μ Ψ e Q ∧ (∀ w U, cU c U + β * Q (Ψ U) ≤ e w U ↔ wbar U ≤ w) ∧
    ∀ U, Ψ U = searchLaw lam (fun U => (μ (Set.Ici (wbar U))).toReal) U

theorem cU_le {c : ℝ} (hc : 0 ≤ c) (U : ℝ) : cU c U ≤ c / 2 := by
  have h : 1 / (1 + Real.exp (-6 * U)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.exp_pos (-6 * U)]
  simp only [cU]
  nlinarith

/-- LS, Exercise 7.7(d): **a proved instance.** If every offer is `w₀ ≥ c/2` (`c ≥ 0`), every
unemployed worker accepts, `φ ≡ 1`, `U' = λ(1 − U)`, and with `Q = w₀/(1 − β)`,
`e(w, U) = (w + βλw₀/(1 − β))/(1 − β(1 − λ))` this is a recursive competitive equilibrium. -/
theorem exercise_7_7_d {β lam c w0 : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hl0 : 0 ≤ lam)
    (hc : 0 ≤ c) (hw : c / 2 ≤ w0) :
    SearchRCE β lam c (Measure.dirac w0) (fun U => lam * (1 - U))
      (fun w _ => (w + β * lam * w0 / (1 - β)) / (1 - β * (1 - lam))) (fun _ => w0 / (1 - β))
      (fun U => (1 - β * (1 - lam)) * (cU c U + β * (w0 / (1 - β))) -
        β * lam * w0 / (1 - β)) := by
  have h1 : 0 < 1 - β := by linarith
  have hq : 0 < 1 - β * (1 - lam) := by nlinarith
  have he0 : (w0 + β * lam * w0 / (1 - β)) / (1 - β * (1 - lam)) = w0 / (1 - β) := by
    field_simp; ring
  have hacc : ∀ w U, cU c U + β * (w0 / (1 - β)) ≤
      (w + β * lam * w0 / (1 - β)) / (1 - β * (1 - lam)) ↔
      (1 - β * (1 - lam)) * (cU c U + β * (w0 / (1 - β))) - β * lam * w0 / (1 - β) ≤ w := by
    intro w U
    rw [le_div_iff₀ hq]
    constructor <;> intro h <;> linarith
  have hw0 : ∀ U, cU c U + β * (w0 / (1 - β)) ≤ w0 / (1 - β) := by
    intro U
    have := cU_le hc U
    have : cU c U ≤ w0 := by linarith
    have e : w0 / (1 - β) = w0 + β * (w0 / (1 - β)) := by field_simp; ring
    linarith
  refine ⟨⟨fun w U => ?_, fun U => ?_⟩, hacc, fun U => ?_⟩
  · field_simp; ring
  · simp only [integral_dirac]
    rw [he0, max_eq_left (hw0 U)]
  · have hmem : w0 ∈ Set.Ici ((1 - β * (1 - lam)) * (cU c U + β * (w0 / (1 - β))) -
        β * lam * w0 / (1 - β)) := by
      have := (hacc w0 U).1 (by rw [he0]; exact hw0 U)
      exact this
    rw [searchLaw, Measure.dirac_apply_of_mem hmem]
    simp

/-- LS, Exercise 7.7, p. 248: the law of motion maps `[0, 1]` into itself when `λ ∈ [0, 1]` and
`φ(U) ∈ [0, 1]`. -/
theorem exercise_7_7_law {lam : ℝ} {φ : ℝ → ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) {U : ℝ}
    (hU : U ∈ Set.Icc (0 : ℝ) 1) (hφ : φ U ∈ Set.Icc (0 : ℝ) 1) :
    searchLaw lam φ U ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hU0, hU1⟩ := hU
  obtain ⟨hφ0, hφ1⟩ := hφ
  simp only [searchLaw, Set.mem_Icc]
  constructor <;> nlinarith [mul_nonneg hl0 (by linarith : (0 : ℝ) ≤ 1 - U),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - φ U) hU0, mul_nonneg hφ0 hU0]

end LS.RecursiveEquilibriumI

set_option linter.style.longLine false
#print axioms LS.RecursiveEquilibriumI.qaR
#print axioms LS.RecursiveEquilibriumI.qaPartial
#print axioms LS.RecursiveEquilibriumI.qaShadow
#print axioms LS.RecursiveEquilibriumI.qaEuler
#print axioms LS.RecursiveEquilibriumI.qaAdmissible
#print axioms LS.RecursiveEquilibriumI.qaOptimal
#print axioms LS.RecursiveEquilibriumI.qa_step
#print axioms LS.RecursiveEquilibriumI.qa_bound
#print axioms LS.RecursiveEquilibriumI.qa_tvc
#print axioms LS.RecursiveEquilibriumI.qa_sufficient
#print axioms LS.RecursiveEquilibriumI.qa_euler_necessary
#print axioms LS.RecursiveEquilibriumI.PolyBounded
#print axioms LS.RecursiveEquilibriumI.qa_pb_C_nonneg
#print axioms LS.RecursiveEquilibriumI.qa_one_le_pow
#print axioms LS.RecursiveEquilibriumI.qa_pow_le_pow
#print axioms LS.RecursiveEquilibriumI.qa_pb_const
#print axioms LS.RecursiveEquilibriumI.qa_pb_add
#print axioms LS.RecursiveEquilibriumI.qa_pb_neg
#print axioms LS.RecursiveEquilibriumI.qa_pb_sub
#print axioms LS.RecursiveEquilibriumI.qa_pb_mul
#print axioms LS.RecursiveEquilibriumI.qa_pb_rec
#print axioms LS.RecursiveEquilibriumI.qa_succ_pow_le
#print axioms LS.RecursiveEquilibriumI.qa_weight_summable
#print axioms LS.RecursiveEquilibriumI.qa_pb_summable
#print axioms LS.RecursiveEquilibriumI.qa_pb_sq_tendsto
#print axioms LS.RecursiveEquilibriumI.qa_pb_shift
#print axioms LS.RecursiveEquilibriumI.qa_pb_qaR
#print axioms LS.RecursiveEquilibriumI.qaPath
#print axioms LS.RecursiveEquilibriumI.qaF
#print axioms LS.RecursiveEquilibriumI.qaValue
#print axioms LS.RecursiveEquilibriumI.qaPath_succ
#print axioms LS.RecursiveEquilibriumI.qaR_shift
#print axioms LS.RecursiveEquilibriumI.qa_bellman
#print axioms LS.RecursiveEquilibriumI.lawH
#print axioms LS.RecursiveEquilibriumI.firmF
#print axioms LS.RecursiveEquilibriumI.firmK2
#print axioms LS.RecursiveEquilibriumI.firmK0
#print axioms LS.RecursiveEquilibriumI.firmH
#print axioms LS.RecursiveEquilibriumI.firmPol
#print axioms LS.RecursiveEquilibriumI.firmPath
#print axioms LS.RecursiveEquilibriumI.firmV
#print axioms LS.RecursiveEquilibriumI.firmReturn
#print axioms LS.RecursiveEquilibriumI.firm_one_sub_ne
#print axioms LS.RecursiveEquilibriumI.firm_euler_alg
#print axioms LS.RecursiveEquilibriumI.firm_Y_pb
#print axioms LS.RecursiveEquilibriumI.firmPath_succ
#print axioms LS.RecursiveEquilibriumI.firm_path_pb
#print axioms LS.RecursiveEquilibriumI.firmPrice
#print axioms LS.RecursiveEquilibriumI.firm_price_pb
#print axioms LS.RecursiveEquilibriumI.firm_qaF
#print axioms LS.RecursiveEquilibriumI.firm_R_pb
#print axioms LS.RecursiveEquilibriumI.firm_qaEuler
#print axioms LS.RecursiveEquilibriumI.eq_7_2_7
#print axioms LS.RecursiveEquilibriumI.firm_growth
#print axioms LS.RecursiveEquilibriumI.eq_7_2_8
#print axioms LS.RecursiveEquilibriumI.firm_optimal
#print axioms LS.RecursiveEquilibriumI.eq_7_2_5
#print axioms LS.RecursiveEquilibriumI.firmPath_add
#print axioms LS.RecursiveEquilibriumI.firmV_affine
#print axioms LS.RecursiveEquilibriumI.firm_tsum_Y
#print axioms LS.RecursiveEquilibriumI.firm_envelope
#print axioms LS.RecursiveEquilibriumI.eq_7_2_6
#print axioms LS.RecursiveEquilibriumI.mapM
#print axioms LS.RecursiveEquilibriumI.eq_7_2_10
#print axioms LS.RecursiveEquilibriumI.IsRCE
#print axioms LS.RecursiveEquilibriumI.rce_of_fixed
#print axioms LS.RecursiveEquilibriumI.rce_fixed_point
#print axioms LS.RecursiveEquilibriumI.reeQuad
#print axioms LS.RecursiveEquilibriumI.ree_H1_iff
#print axioms LS.RecursiveEquilibriumI.ree_iff
#print axioms LS.RecursiveEquilibriumI.ree_quad_unique
#print axioms LS.RecursiveEquilibriumI.ree_quad_continuous
#print axioms LS.RecursiveEquilibriumI.ree_root_bracket
#print axioms LS.RecursiveEquilibriumI.ree_exists_unique
#print axioms LS.RecursiveEquilibriumI.rce_exists
#print axioms LS.RecursiveEquilibriumI.ree_steady_state
#print axioms LS.RecursiveEquilibriumI.ree_example_M
#print axioms LS.RecursiveEquilibriumI.mapM_snd
#print axioms LS.RecursiveEquilibriumI.ree_example_iterate
#print axioms LS.RecursiveEquilibriumI.ree_iteration_diverges
#print axioms LS.RecursiveEquilibriumI.ree_not_contraction
#print axioms LS.RecursiveEquilibriumI.footnote_7_5
#print axioms LS.RecursiveEquilibriumI.eq_7_2_11
#print axioms LS.RecursiveEquilibriumI.plannerF
#print axioms LS.RecursiveEquilibriumI.plannerPol
#print axioms LS.RecursiveEquilibriumI.plannerV
#print axioms LS.RecursiveEquilibriumI.planner_path
#print axioms LS.RecursiveEquilibriumI.planner_qaF
#print axioms LS.RecursiveEquilibriumI.planner_iterate
#print axioms LS.RecursiveEquilibriumI.planner_euler_alg
#print axioms LS.RecursiveEquilibriumI.eq_7_2_16
#print axioms LS.RecursiveEquilibriumI.planner_firm_euler
#print axioms LS.RecursiveEquilibriumI.planner_pb
#print axioms LS.RecursiveEquilibriumI.planner_R_pb
#print axioms LS.RecursiveEquilibriumI.planner_sufficient
#print axioms LS.RecursiveEquilibriumI.planner_optimal
#print axioms LS.RecursiveEquilibriumI.eq_7_2_13
#print axioms LS.RecursiveEquilibriumI.planner_value
#print axioms LS.RecursiveEquilibriumI.eq_7_2_15
#print axioms LS.RecursiveEquilibriumI.eq_7_2_14
#print axioms LS.RecursiveEquilibriumI.planner_iff_ree
#print axioms LS.RecursiveEquilibriumI.RCEModel
#print axioms LS.RecursiveEquilibriumI.RCEModel.mk
#print axioms LS.RecursiveEquilibriumI.RCEModel.R
#print axioms LS.RecursiveEquilibriumI.RCEModel.g
#print axioms LS.RecursiveEquilibriumI.RCEModel.ζ
#print axioms LS.RecursiveEquilibriumI.RCEModel.β
#print axioms LS.RecursiveEquilibriumI.RCEModel.SolvesBellman
#print axioms LS.RecursiveEquilibriumI.RCEModel.actualLaw
#print axioms LS.RecursiveEquilibriumI.RCEModel.IsRCE
#print axioms LS.RecursiveEquilibriumI.rce_G_outcome
#print axioms LS.RecursiveEquilibriumI.firmModel
#print axioms LS.RecursiveEquilibriumI.firmModel_isRCE
#print axioms LS.RecursiveEquilibriumI.firmModel_rce_exists
#print axioms LS.RecursiveEquilibriumI.stock
#print axioms LS.RecursiveEquilibriumI.inflow
#print axioms LS.RecursiveEquilibriumI.ttbStock
#print axioms LS.RecursiveEquilibriumI.stock_shift
#print axioms LS.RecursiveEquilibriumI.eq_7_4_1
#print axioms LS.RecursiveEquilibriumI.eq_7_4_1_theta
#print axioms LS.RecursiveEquilibriumI.eq_7_4_5
#print axioms LS.RecursiveEquilibriumI.eq_7_4_5_printed_false
#print axioms LS.RecursiveEquilibriumI.stock_perturb
#print axioms LS.RecursiveEquilibriumI.inflow_update
#print axioms LS.RecursiveEquilibriumI.ttb_perturb
#print axioms LS.RecursiveEquilibriumI.eq_7_4_5_coeff
#print axioms LS.RecursiveEquilibriumI.ttb_pv_perturb
#print axioms LS.RecursiveEquilibriumI.eq_7_4_5_deriv
#print axioms LS.RecursiveEquilibriumI.eq_7_4_3
#print axioms LS.RecursiveEquilibriumI.hhObj
#print axioms LS.RecursiveEquilibriumI.HHOptimal
#print axioms LS.RecursiveEquilibriumI.eq_7_4_6
#print axioms LS.RecursiveEquilibriumI.hh_optimal_zero_wage
#print axioms LS.RecursiveEquilibriumI.eq_7_4_2_shadow_affine
#print axioms LS.RecursiveEquilibriumI.occ_neumann_hasSum
#print axioms LS.RecursiveEquilibriumI.eq_7_5_pv_unskilled
#print axioms LS.RecursiveEquilibriumI.eq_7_5_pv_skilled
#print axioms LS.RecursiveEquilibriumI.eq_7_5_8
#print axioms LS.RecursiveEquilibriumI.famObj
#print axioms LS.RecursiveEquilibriumI.FamOptimal
#print axioms LS.RecursiveEquilibriumI.eq_7_5_foc
#print axioms LS.RecursiveEquilibriumI.eq_7_5_11
#print axioms LS.RecursiveEquilibriumI.fam_optimal_zero_wage
#print axioms LS.RecursiveEquilibriumI.eq_7_5_11_printed_false
#print axioms LS.RecursiveEquilibriumI.duoR
#print axioms LS.RecursiveEquilibriumI.eq_7_6_3
#print axioms LS.RecursiveEquilibriumI.MPEBellman
#print axioms LS.RecursiveEquilibriumI.IsMPE
#print axioms LS.RecursiveEquilibriumI.mpe_euler
#print axioms LS.RecursiveEquilibriumI.MPEStep
#print axioms LS.RecursiveEquilibriumI.mpe_iff_fixed
#print axioms LS.RecursiveEquilibriumI.mpe_instance
#print axioms LS.RecursiveEquilibriumI.LQGame
#print axioms LS.RecursiveEquilibriumI.LQGame.mk
#print axioms LS.RecursiveEquilibriumI.LQGame.A
#print axioms LS.RecursiveEquilibriumI.LQGame.B1
#print axioms LS.RecursiveEquilibriumI.LQGame.B2
#print axioms LS.RecursiveEquilibriumI.LQGame.R1
#print axioms LS.RecursiveEquilibriumI.LQGame.Q1
#print axioms LS.RecursiveEquilibriumI.LQGame.S1
#print axioms LS.RecursiveEquilibriumI.LQGame.R2
#print axioms LS.RecursiveEquilibriumI.LQGame.Q2
#print axioms LS.RecursiveEquilibriumI.LQGame.S2
#print axioms LS.RecursiveEquilibriumI.LQGame.β
#print axioms LS.RecursiveEquilibriumI.LQGame.hor
#print axioms LS.RecursiveEquilibriumI.LQGame.loss1
#print axioms LS.RecursiveEquilibriumI.LQGame.loss2
#print axioms LS.RecursiveEquilibriumI.LQGame.IsPath
#print axioms LS.RecursiveEquilibriumI.LQGame.Best1
#print axioms LS.RecursiveEquilibriumI.LQGame.Best2
#print axioms LS.RecursiveEquilibriumI.LQGame.IsMPE
#print axioms LS.RecursiveEquilibriumI.LQGame.prob1
#print axioms LS.RecursiveEquilibriumI.LQGame.prob2
#print axioms LS.RecursiveEquilibriumI.LQGame.lq_quad_neg
#print axioms LS.RecursiveEquilibriumI.LQGame.lq_loss1
#print axioms LS.RecursiveEquilibriumI.LQGame.lq_loss2
#print axioms LS.RecursiveEquilibriumI.LQGame.lq_path1
#print axioms LS.RecursiveEquilibriumI.LQGame.lq_path2
#print axioms LS.RecursiveEquilibriumI.LQGame.lq_best1
#print axioms LS.RecursiveEquilibriumI.LQGame.lq_best2
#print axioms LS.RecursiveEquilibriumI.LQGame.lq_mpe
#print axioms LS.RecursiveEquilibriumI.LQGame.eq_7_7_4
#print axioms LS.RecursiveEquilibriumI.LQGame.eq_7_7_5
#print axioms LS.RecursiveEquilibriumI.LQGame.eq_7_7_6
#print axioms LS.RecursiveEquilibriumI.LQGame.eq_7_7_7
#print axioms LS.RecursiveEquilibriumI.LQGame.lq_mpe_exists_B2_zero
#print axioms LS.RecursiveEquilibriumI.lq_inv_mul_iff
#print axioms LS.RecursiveEquilibriumI.eq_7_7_linear
#print axioms LS.RecursiveEquilibriumI.exercise_7_1_a
#print axioms LS.RecursiveEquilibriumI.ex71R
#print axioms LS.RecursiveEquilibriumI.ex71A
#print axioms LS.RecursiveEquilibriumI.ex71x
#print axioms LS.RecursiveEquilibriumI.exercise_7_1_b
#print axioms LS.RecursiveEquilibriumI.exercise_7_1_c
#print axioms LS.RecursiveEquilibriumI.exercise_7_1_d
#print axioms LS.RecursiveEquilibriumI.exercise_7_1_e
#print axioms LS.RecursiveEquilibriumI.exercise_7_2_def
#print axioms LS.RecursiveEquilibriumI.exercise_7_2_a
#print axioms LS.RecursiveEquilibriumI.exercise_7_2_b
#print axioms LS.RecursiveEquilibriumI.exercise_7_3_a
#print axioms LS.RecursiveEquilibriumI.ex73R
#print axioms LS.RecursiveEquilibriumI.ex73x
#print axioms LS.RecursiveEquilibriumI.exercise_7_3_b
#print axioms LS.RecursiveEquilibriumI.exercise_7_3_c
#print axioms LS.RecursiveEquilibriumI.exercise_7_4_return
#print axioms LS.RecursiveEquilibriumI.monopoly_law_exists
#print axioms LS.RecursiveEquilibriumI.exercise_7_4_a
#print axioms LS.RecursiveEquilibriumI.exercise_7_4_c
#print axioms LS.RecursiveEquilibriumI.exercise_7_5_a
#print axioms LS.RecursiveEquilibriumI.exercise_7_5_b
#print axioms LS.RecursiveEquilibriumI.scW
#print axioms LS.RecursiveEquilibriumI.scV
#print axioms LS.RecursiveEquilibriumI.SCIsMPE
#print axioms LS.RecursiveEquilibriumI.exercise_7_6_b
#print axioms LS.RecursiveEquilibriumI.scPath
#print axioms LS.RecursiveEquilibriumI.scCons
#print axioms LS.RecursiveEquilibriumI.scPath_succ
#print axioms LS.RecursiveEquilibriumI.exercise_7_6_b_sum
#print axioms LS.RecursiveEquilibriumI.exercise_7_6_b_printed_false
#print axioms LS.RecursiveEquilibriumI.exercise_7_6_delta_one
#print axioms LS.RecursiveEquilibriumI.sc_log_max
#print axioms LS.RecursiveEquilibriumI.scB
#print axioms LS.RecursiveEquilibriumI.scLogRule
#print axioms LS.RecursiveEquilibriumI.scB_pos
#print axioms LS.RecursiveEquilibriumI.scB_succ
#print axioms LS.RecursiveEquilibriumI.sc_log_W
#print axioms LS.RecursiveEquilibriumI.exercise_7_6_log
#print axioms LS.RecursiveEquilibriumI.planVal
#print axioms LS.RecursiveEquilibriumI.PlanFeasible
#print axioms LS.RecursiveEquilibriumI.exercise_7_6_c
#print axioms LS.RecursiveEquilibriumI.greedyPlan
#print axioms LS.RecursiveEquilibriumI.exercise_7_6_c_attain
#print axioms LS.RecursiveEquilibriumI.cU
#print axioms LS.RecursiveEquilibriumI.searchLaw
#print axioms LS.RecursiveEquilibriumI.SearchBellman
#print axioms LS.RecursiveEquilibriumI.exercise_7_7_a
#print axioms LS.RecursiveEquilibriumI.exercise_7_7_b
#print axioms LS.RecursiveEquilibriumI.exercise_7_7_c
#print axioms LS.RecursiveEquilibriumI.SearchRCE
#print axioms LS.RecursiveEquilibriumI.cU_le
#print axioms LS.RecursiveEquilibriumI.exercise_7_7_d
#print axioms LS.RecursiveEquilibriumI.exercise_7_7_law
