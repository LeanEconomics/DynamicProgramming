/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Algebra.InfiniteSum.Real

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
