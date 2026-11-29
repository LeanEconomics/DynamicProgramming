import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Real
import AKMMComputationalTools.Bisection
import AKMMComputationalTools.Newton
import Mathlib.Order.Monotone.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Stopping criteria for iterative algorithms

HM, §15.1–15.2, pp. 811–815.

* §15.1: `x` solves `f(x) = 0` exactly when the sum of squares `S(x) = ∑ fᵢ(x)²` is zero, and
  then `x` minimises `S` (`sumsq_eq_zero_iff`, `root_minimises_sumsq`).
* (15.3): convergence at rate `q` (`ConvergesAtRate`) and superlinear convergence
  (`ConvergesSuperlinearly`); a linear rate implies convergence (`rate_one_tendsto`), a
  quadratic bound along a convergent sequence implies superlinear convergence
  (`quadratic_superlinear`), and superlinear convergence gives every linear rate
  (`superlinear_rate_one`).
* (15.4): the scaling example (`eq_15_4_example`).
* (15.7): the a-posteriori error bound and the stopping rule (`eq_15_7_bound`, `eq_15_7`), and
  the same bound for a contraction map (`eq_15_7_contracting`).
* (15.8)–(15.9): (15.8) is invariant to the scale of `f` (`eq_15_8_scale_f`) but not to the scale
  of `x`, while (15.9) is invariant to both (`eq_15_9_invariant`).

Departures. (1) The book's (15.3) asks for `c < 1` for every `q`; with `q = 2` this excludes the
quadratic convergence of Theorem 15.3.1, whose constant `βγ` may exceed one:
`rate_two_printed_counterexample` gives `x_{s+1} = 2x_s²`, which converges with
`|x_{s+1}| = 2|x_s|²` but at no `c < 1`. (2) In the example after (15.8), the derivative of
`f(x) = (Sₓx)²` with respect to `x` gives `|f′|/|f| = 2/|x|` (`eq_15_8_example`), not the printed
`2/|Sₓx|`; the printed value is the criterion in the scaled variable `u = Sₓx`
(`eq_15_8_example_scaled`), and the two differ (`eq_15_8_printed_counterexample`).
-/

namespace HM.NonlinearEquations

open Filter Topology

/-- HM, §15.1, p. 812: `x` solves `f(x) = 0` exactly when `S(x) = ∑ᵢ fᵢ(x)² = 0`. -/
theorem sumsq_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) : ∑ i, v i ^ 2 = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).1 h i
      (Finset.mem_univ i)
    simpa using hi
  · rintro rfl
    simp

/-- HM, §15.1, pp. 811–812: a solution of (15.1) minimises the sum of squares `S`. -/
theorem root_minimises_sumsq {X : Type*} {n : ℕ} (f : X → Fin n → ℝ) {x : X} (hx : f x = 0)
    (y : X) : ∑ i, f x i ^ 2 ≤ ∑ i, f y i ^ 2 := by
  rw [hx]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero]
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

variable {E : Type*} [NormedAddCommGroup E]

/-- HM, (15.3), p. 812: `xˢ` converges to `x*` at rate `q` if there are `c ∈ [0, 1)` and `s̄`
with `‖x^{s+1} − x*‖ ≤ c‖xˢ − x*‖^q` for all `s ≥ s̄` (linear for `q = 1`, quadratic for
`q = 2`). -/
def ConvergesAtRate (x : ℕ → E) (xs : E) (q : ℕ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∃ sbar : ℕ, ∀ s ≥ sbar, ‖x (s + 1) - xs‖ ≤ c * ‖x s - xs‖ ^ q

/-- HM, p. 813: `xˢ` converges superlinearly to `x*` if `‖x^{s+1} − x*‖ ≤ c_s‖xˢ − x*‖` for a
sequence `c_s → 0`. -/
def ConvergesSuperlinearly (x : ℕ → E) (xs : E) : Prop :=
  ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ s, ‖x (s + 1) - xs‖ ≤ c s * ‖x s - xs‖

/-- HM, (15.3), p. 812–813: a linear rate gives the geometric bound
`‖x^{s̄+k} − x*‖ ≤ cᵏ‖x^{s̄} − x*‖`. -/
theorem rate_one_geometric {x : ℕ → E} {xs : E} {c : ℝ} (hc : 0 ≤ c) {sbar : ℕ}
    (h : ∀ s ≥ sbar, ‖x (s + 1) - xs‖ ≤ c * ‖x s - xs‖ ^ 1) (k : ℕ) :
    ‖x (sbar + k) - xs‖ ≤ c ^ k * ‖x sbar - xs‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := h (sbar + k) (Nat.le_add_right _ _)
    rw [pow_one] at h1
    calc ‖x (sbar + (k + 1)) - xs‖ ≤ c * ‖x (sbar + k) - xs‖ := h1
      _ ≤ c * (c ^ k * ‖x sbar - xs‖) := mul_le_mul_of_nonneg_left ih hc
      _ = c ^ (k + 1) * ‖x sbar - xs‖ := by ring

/-- HM, (15.3), p. 812: a sequence converging linearly converges. -/
theorem rate_one_tendsto {x : ℕ → E} {xs : E} (h : ConvergesAtRate x xs 1) :
    Tendsto x atTop (𝓝 xs) := by
  obtain ⟨c, hc0, hc1, sbar, hs⟩ := h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun k : ℕ => c ^ k * ‖x sbar - xs‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const ‖x sbar - xs‖
  have hk : Tendsto (fun k : ℕ => ‖x (sbar + k) - xs‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (rate_one_geometric hc0 hs) hg
  have := hk.comp (tendsto_sub_atTop_nat sbar)
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop sbar] with s hs'
  simp only [Function.comp_apply, Nat.add_sub_cancel' hs']

/-- HM, pp. 812–813: a quadratic bound `‖x^{s+1} − x*‖ ≤ C‖xˢ − x*‖²` along a sequence converging
to `x*` gives superlinear convergence, with `c_s = C‖xˢ − x*‖`. -/
theorem quadratic_superlinear {x : ℕ → E} {xs : E} {C : ℝ}
    (h : ∀ s, ‖x (s + 1) - xs‖ ≤ C * ‖x s - xs‖ ^ 2) (hx : Tendsto x atTop (𝓝 xs)) :
    ConvergesSuperlinearly x xs := by
  refine ⟨fun s => C * ‖x s - xs‖, ?_, fun s => ?_⟩
  · have := (tendsto_iff_norm_sub_tendsto_zero.1 hx).const_mul C
    simpa using this
  · calc ‖x (s + 1) - xs‖ ≤ C * ‖x s - xs‖ ^ 2 := h s
      _ = C * ‖x s - xs‖ * ‖x s - xs‖ := by ring

/-- HM, p. 813: superlinear convergence implies a linear rate (15.3) with every `c ∈ (0, 1)`. -/
theorem superlinear_rate_one {x : ℕ → E} {xs : E} (h : ConvergesSuperlinearly x xs) {c : ℝ}
    (hc0 : 0 < c) :
    ∃ sbar : ℕ, ∀ s ≥ sbar, ‖x (s + 1) - xs‖ ≤ c * ‖x s - xs‖ ^ 1 := by
  obtain ⟨cs, hcs, hb⟩ := h
  obtain ⟨sbar, hsbar⟩ := eventually_atTop.1 (hcs.eventually (Iic_mem_nhds hc0))
  refine ⟨sbar, fun s hs => ?_⟩
  rw [pow_one]
  exact (hb s).trans (mul_le_mul_of_nonneg_right (hsbar s hs) (norm_nonneg _))

/-- HM, p. 813: superlinear convergence implies convergence. -/
theorem superlinear_tendsto {x : ℕ → E} {xs : E} (h : ConvergesSuperlinearly x xs) :
    Tendsto x atTop (𝓝 xs) := by
  obtain ⟨sbar, hs⟩ := superlinear_rate_one h (by norm_num : (0 : ℝ) < 1 / 2)
  exact rate_one_tendsto ⟨1 / 2, by norm_num, by norm_num, sbar, hs⟩

/-- HM, (15.3), p. 812, correction: with the printed requirement `c < 1`, a sequence obeying the
quadratic bound of Theorem 15.3.1 with constant `2` need not converge "quadratically". The
sequence `x_{s+1} = 2x_s²`, `x₀ = 1/4`, converges to `0` with `|x_{s+1}| = 2|x_s|²`, but
`|x_{s+1}| ≤ c|x_s|²` fails for every `c < 1` and every `s`. -/
theorem rate_two_printed_counterexample :
    let x : ℕ → ℝ := fun s => Nat.rec (1 / 4) (fun _ y => 2 * y ^ 2) s
    Tendsto x atTop (𝓝 0) ∧ (∀ s, ‖x (s + 1) - 0‖ = 2 * ‖x s - 0‖ ^ 2) ∧
      ¬ ConvergesAtRate x 0 2 := by
  intro x
  have hpos : ∀ s, 0 < x s := by
    intro s
    induction s with
    | zero => norm_num [x]
    | succ s ih => change 0 < 2 * x s ^ 2; positivity
  have hle : ∀ s, x s ≤ 1 / 4 := by
    intro s
    induction s with
    | zero => norm_num [x]
    | succ s ih =>
      change 2 * x s ^ 2 ≤ 1 / 4
      nlinarith [hpos s]
  have hstep : ∀ s, x (s + 1) = 2 * x s ^ 2 := fun s => rfl
  have heq : ∀ s, ‖x (s + 1) - 0‖ = 2 * ‖x s - 0‖ ^ 2 := by
    intro s
    have h2 : 0 < 2 * x s ^ 2 := by have := hpos s; positivity
    simp only [sub_zero, Real.norm_eq_abs, hstep]
    rw [abs_of_pos h2, abs_of_pos (hpos s)]
  refine ⟨?_, heq, ?_⟩
  · refine rate_one_tendsto ⟨1 / 2, by norm_num, by norm_num, 0, fun s _ => ?_⟩
    rw [heq s, pow_one, sub_zero, Real.norm_eq_abs, abs_of_pos (hpos s)]
    nlinarith [hpos s, hle s]
  · rintro ⟨c, _, hc1, sbar, hs⟩
    have h1 := hs sbar le_rfl
    rw [heq sbar] at h1
    have : 0 < ‖x sbar - 0‖ ^ 2 := by
      rw [sub_zero, Real.norm_eq_abs, abs_of_pos (hpos sbar)]
      exact pow_pos (hpos sbar) 2
    nlinarith

/-- HM, (15.4), p. 813: if every `f_j(x) ∈ [10⁻⁵, 10⁻⁴]` and `ε = 10⁻³`, the test
`‖f(x)‖ < ε` (sup norm) is passed by every `x`. -/
theorem eq_15_4_example {X : Type*} {n : ℕ} (f : X → Fin n → ℝ)
    (hf : ∀ x j, 1e-5 ≤ f x j ∧ f x j ≤ 1e-4) (x : X) : ‖f x‖ < 1e-3 := by
  have h : ‖f x‖ ≤ 1e-4 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 (fun j => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (by linarith [(hf x j).1])]
    exact (hf x j).2
  linarith

/-- HM, p. 813: if `‖x^{s+1} − x*‖ ≤ c‖xˢ − x*‖` with `0 ≤ c < 1`, then
`‖xˢ − x*‖ ≤ ‖xˢ − x^{s+1}‖/(1 − c)`. -/
theorem eq_15_7_bound {x x' xs : E} {c : ℝ} (hc1 : c < 1) (h : ‖x' - xs‖ ≤ c * ‖x - xs‖) :
    ‖x - xs‖ ≤ ‖x - x'‖ / (1 - c) := by
  rw [le_div_iff₀ (by linarith)]
  have htri : ‖x - xs‖ ≤ ‖x - x'‖ + ‖x' - xs‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub x x' xs
  nlinarith

/-- HM, (15.7), p. 814: under the bound of `eq_15_7_bound`, the stopping rule
`‖xˢ − x^{s+1}‖ ≤ ε(1 − c)` guarantees `‖xˢ − x*‖ ≤ ε`. -/
theorem eq_15_7 {x x' xs : E} {c ε : ℝ} (hc1 : c < 1) (h : ‖x' - xs‖ ≤ c * ‖x - xs‖)
    (hstop : ‖x - x'‖ ≤ ε * (1 - c)) : ‖x - xs‖ ≤ ε := by
  have hc : 0 < 1 - c := by linarith
  calc ‖x - xs‖ ≤ ‖x - x'‖ / (1 - c) := eq_15_7_bound hc1 h
    _ ≤ ε := (div_le_iff₀ hc).2 hstop

/-- HM, (15.7), p. 814, for value-function iteration: for a contraction `T` with modulus `K`,
`d(x, x*) ≤ d(x, Tx)/(1 − K)` (Mathlib's `ContractingWith.dist_fixedPoint_le`), so stopping when
`d(x, Tx) ≤ ε(1 − K)` gives error at most `ε`. -/
theorem eq_15_7_contracting {X : Type*} [MetricSpace X] [Nonempty X] [CompleteSpace X]
    {K : NNReal} {T : X → X} (hT : ContractingWith K T) {x : X} {ε : ℝ}
    (hstop : dist x (T x) ≤ ε * (1 - K)) : dist x (ContractingWith.fixedPoint T hT) ≤ ε := by
  have h1 := ContractingWith.dist_fixedPoint_le hT x
  have hK : (0 : ℝ) < 1 - K := sub_pos.2 (by exact_mod_cast hT.1)
  calc dist x (ContractingWith.fixedPoint T hT) ≤ dist x (T x) / (1 - K) := h1
    _ ≤ ε := (div_le_iff₀ hK).2 hstop

/-- HM, (15.8), p. 814: the gradient test `|f′|/max{|f̃|, |f|}`. -/
noncomputable def crit158 (g fv ft : ℝ) : ℝ := |g| / max |ft| |fv|

/-- HM, (15.8), p. 814: (15.8) is independent of the scale of `f`: replacing `f` and its typical
value `f̃` by `S_f f` and `S_f f̃` (`S_f ≠ 0`) leaves the criterion unchanged. -/
theorem eq_15_8_scale_f {Sf : ℝ} (hS : Sf ≠ 0) (g fv ft : ℝ) :
    crit158 (Sf * g) (Sf * fv) (Sf * ft) = crit158 g fv ft := by
  unfold crit158
  rw [abs_mul, abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg _),
    mul_div_mul_left _ _ (abs_ne_zero.2 hS)]

/-- HM, p. 814, the example after (15.8), corrected: for `f(x) = (Sₓx)²` with `|f̃| ≤ (Sₓx)²`,
the criterion (15.8) computed with the derivative in `x` is `2/|x|`. -/
theorem eq_15_8_example {Sx x : ℝ} (hx : x ≠ 0) (hSx : Sx ≠ 0) {ft : ℝ}
    (hft : |ft| ≤ (Sx * x) ^ 2) :
    HasDerivAt (fun y => (Sx * y) ^ 2) (2 * Sx ^ 2 * x) x ∧
      crit158 (2 * Sx ^ 2 * x) ((Sx * x) ^ 2) ft = 2 / |x| := by
  constructor
  · have := ((hasDerivAt_id x).const_mul Sx).pow 2
    convert this using 1
    · funext y
      simp
    · simp
      ring
  · unfold crit158
    rw [max_eq_right (by rw [abs_of_nonneg (sq_nonneg (Sx * x))]; exact hft),
      abs_of_nonneg (sq_nonneg (Sx * x))]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg Sx)]
    have hx' : |x| ≠ 0 := abs_ne_zero.2 hx
    rw [mul_pow, ← sq_abs x]
    field_simp

/-- HM, p. 814, the example after (15.8), in the scaled variable `u = Sₓx`: there `f(u) = u²`
and (15.8) is `2/|Sₓx|`, the printed value, which falls as the scale `Sₓ` rises. -/
theorem eq_15_8_example_scaled {Sx x : ℝ} (hx : Sx * x ≠ 0) {ft : ℝ}
    (hft : |ft| ≤ (Sx * x) ^ 2) :
    HasDerivAt (fun u => u ^ 2) (2 * (Sx * x)) (Sx * x) ∧
      crit158 (2 * (Sx * x)) ((Sx * x) ^ 2) ft = 2 / |Sx * x| := by
  constructor
  · simpa using hasDerivAt_pow 2 (Sx * x)
  · unfold crit158
    rw [max_eq_right (by rw [abs_of_nonneg (sq_nonneg (Sx * x))]; exact hft),
      abs_of_nonneg (sq_nonneg (Sx * x)), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      ← sq_abs (Sx * x)]
    have : |Sx * x| ≠ 0 := abs_ne_zero.2 hx
    field_simp

/-- HM, p. 814, correction: the two values differ, so the printed `2/|Sₓx|` is not the
criterion of `f(x) = (Sₓx)²` in `x`: with `Sₓ = 2`, `x = 1` one has `2/|x| = 2 ≠ 1`. -/
theorem eq_15_8_printed_counterexample : (2 : ℝ) / |1| ≠ 2 / |2 * 1| := by
  norm_num

/-- HM, (15.9), p. 815: the scaled elasticity test `|fᵢ| max{|xᵢ|, x̃ᵢ}/max{|f|, f̃}`. -/
noncomputable def crit159 (g x xt fv ft : ℝ) : ℝ := |g| * max |x| xt / max |fv| ft

/-- HM, (15.9), p. 815: (15.9) is invariant to the scale of both `f` and `x`. If
`F(x) = S_f f(Sₓx)` with `S_f, Sₓ > 0`, so that `F′(x) = S_f Sₓ f′(Sₓx)`, and the typical values
are rescaled to `x̃/Sₓ` and `S_f f̃`, the criterion for `F` at `x` equals that for `f` at
`Sₓx`. -/
theorem eq_15_9_invariant {Sf Sx : ℝ} (hf : 0 < Sf) (hx : 0 < Sx) (g x xt fv ft : ℝ) :
    crit159 (Sf * Sx * g) x (xt / Sx) (Sf * fv) (Sf * ft) = crit159 g (Sx * x) xt fv ft := by
  unfold crit159
  have h1 : max |x| (xt / Sx) = max |Sx * x| xt / Sx := by
    rw [abs_mul, abs_of_pos hx, ← max_div_div_right hx.le, mul_div_cancel_left₀ _ hx.ne']
  have h2 : max |Sf * fv| (Sf * ft) = Sf * max |fv| ft := by
    rw [abs_mul, abs_of_pos hf, mul_max_of_nonneg _ _ hf.le]
  rw [h1, h2, abs_mul, abs_mul, abs_of_pos hf, abs_of_pos hx]
  field_simp

end HM.NonlinearEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Single equations: bisection, Newton–Raphson and the secant method

HM, §15.3.1, pp. 815–818.

* Bisection: a continuous, *strictly* monotone `f` with `f(a)f(b) ≤ 0` has exactly one zero in
  `[a, b]` (`bisection_unique_root`). Algorithm 15.3.1 is AKMM's `bisect` (its step replaces `a`
  by `p` when `f(a)f(p) > 0`, else `b`, exactly as Step 6): the intervals halve
  (`algorithm_15_3_1_length`), bracket a zero and converge to it (`algorithm_15_3_1_converges`),
  and the parameter test of Step 5 is met after finitely many steps
  (`algorithm_15_3_1_terminates`).
* Newton–Raphson (15.10): the step is the zero of the tangent `g⁰` (`eq_15_10`) and converges
  quadratically near a simple zero of a `C²` function (`eq_15_10_converges`), from AKMM's
  `newton_converges`.
* Secant (15.11): the printed step `xˢ − (x^{s+1} − xˢ)f(xˢ)/(f(x^{s+1}) − f(xˢ))` is the zero of
  the secant through `(xˢ, f(xˢ))` and `(x^{s+1}, f(x^{s+1}))` and equals the usual form based at
  `x^{s+1}` (`eq_15_11`, `eq_15_11_secant_line`).

Departure: the book's uniqueness claim assumes `f` "monotone"; this is false for a merely monotone
`f` (`bisection_monotone_counterexample`: a continuous nondecreasing `f` on `[0, 3]` with
`f(0) < 0 < f(3)` and two zeros), and is proved for strictly monotone `f`.
-/

namespace HM.NonlinearEquations

open Filter Topology AKMM.ComputationalTools

/-- HM, §15.3.1, p. 815, corrected: if `f` is continuous and *strictly* monotone on `[a, b]` and
`f(a)`, `f(b)` are of opposite sign, there is a unique `x* ∈ [a, b]` with `f(x*) = 0`. -/
theorem bisection_unique_root {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hmono : StrictMonoOn f (Set.Icc a b) ∨ StrictAntiOn f (Set.Icc a b))
    (hfab : f a * f b ≤ 0) : ∃! x, x ∈ Set.Icc a b ∧ f x = 0 := by
  obtain ⟨x, hx, hfx⟩ := bisect_bracket_root hab hf hfab
  refine ⟨x, ⟨hx, hfx⟩, fun y ⟨hy, hfy⟩ => ?_⟩
  have hinj : Set.InjOn f (Set.Icc a b) := hmono.elim StrictMonoOn.injOn StrictAntiOn.injOn
  exact hinj hy hx (hfy.trans hfx.symm)

/-- The function of `bisection_monotone_counterexample`: `min(x − 1, 0) + max(x − 2, 0)`. -/
noncomputable def bisectFlat (x : ℝ) : ℝ := min (x - 1) 0 + max (x - 2) 0

/-- HM, §15.3.1, p. 815, correction: "continuous and monotone" does not give a unique zero.
`bisectFlat` is continuous and nondecreasing with `f(0) = −1 < 0 < 1 = f(3)`, and vanishes at both
`1` and `2`. -/
theorem bisection_monotone_counterexample :
    Continuous bisectFlat ∧ Monotone bisectFlat ∧ bisectFlat 0 < 0 ∧ 0 < bisectFlat 3 ∧
      bisectFlat 1 = 0 ∧ bisectFlat 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bisectFlat
    fun_prop
  · intro x y hxy
    unfold bisectFlat
    have h1 : min (x - 1) 0 ≤ min (y - 1) 0 := min_le_min (by linarith) le_rfl
    have h2 : max (x - 2) 0 ≤ max (y - 2) 0 := max_le_max (by linarith) le_rfl
    linarith
  all_goals norm_num [bisectFlat]

/-- HM, Algorithm 15.3.1, p. 816: after `k` steps the interval has length `(b − a)/2ᵏ`. -/
theorem algorithm_15_3_1_length (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    (bisect f a b k).2 - (bisect f a b k).1 = (b - a) / 2 ^ k :=
  bisect_length f a b k

/-- HM, Algorithm 15.3.1, p. 816, Step 6: the step replaces `a` by `p = a + (b − a)/2` when
`f(a)f(p) > 0`, and `b` by `p` otherwise. -/
theorem algorithm_15_3_1_step (f : ℝ → ℝ) (a b : ℝ) :
    bisectStep f (a, b) =
      if 0 < f a * f (a + (b - a) / 2) then (a + (b - a) / 2, b) else (a, a + (b - a) / 2) := by
  have h : (a + b) / 2 = a + (b - a) / 2 := by ring
  simp only [bisectStep, h]

/-- HM, Algorithm 15.3.1, pp. 815–816: for continuous `f` with `f(a)f(b) ≤ 0` the intervals
`I_j` bracket a zero `x*`, both endpoints converge to it, the error of the left endpoint is at most
`(b − a)/2ᵏ`, and `f` at the left endpoint tends to `0`. -/
theorem algorithm_15_3_1_converges {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hfab : f a * f b ≤ 0) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      Tendsto (fun k => (bisect f a b k).1) atTop (𝓝 x) ∧
      Tendsto (fun k => (bisect f a b k).2) atTop (𝓝 x) ∧
      (∀ k, |(bisect f a b k).1 - x| ≤ (b - a) / 2 ^ k) ∧
      Tendsto (fun k => f (bisect f a b k).1) atTop (𝓝 0) :=
  bisect_converges hab hf hfab

/-- HM, Algorithm 15.3.1, p. 816, Step 5: for every `ε₂ > 0` the parameter test
`(b − a)/2 < ε₂` is met after finitely many steps. -/
theorem algorithm_15_3_1_terminates (f : ℝ → ℝ) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∃ k : ℕ, ((bisect f a b k).2 - (bisect f a b k).1) / 2 < ε := by
  obtain ⟨k, hk⟩ := bisect_terminates f hab (by linarith : 0 < 2 * ε)
  exact ⟨k, by linarith⟩

/-- HM, (15.10), p. 817: the Newton–Raphson step `x¹ = x⁰ − f(x⁰)/f′(x⁰)` is the zero of the
linear approximation `g⁰(x) = f(x⁰) + f′(x⁰)(x − x⁰)`. -/
theorem eq_15_10 (f : ℝ → ℝ) {x₀ : ℝ} (hd : deriv f x₀ ≠ 0) (x : ℝ) :
    f x₀ + deriv f x₀ * (x - x₀) = 0 ↔ x = newtonStep f x₀ :=
  eq_10_2 f hd x

/-- HM, (15.10), p. 816 and footnote 2, p. 818: for `C²` `f` with a simple zero `x*`, the
iterations (15.10) from any `x⁰` close to `x*` converge to `x*`, halving the error each step, and
quadratically. -/
theorem eq_15_10_converges {f : ℝ → ℝ} {xs : ℝ} (hf : ContDiff ℝ 2 f) (hroot : f xs = 0)
    (hd : deriv f xs ≠ 0) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x₀, |x₀ - xs| < δ →
      (∀ n, |(newtonStep f)^[n] x₀ - xs| ≤ |x₀ - xs| / 2 ^ n) ∧
      (∀ n, |(newtonStep f)^[n + 1] x₀ - xs| ≤ C * |(newtonStep f)^[n] x₀ - xs| ^ 2) ∧
      Tendsto (fun n => (newtonStep f)^[n] x₀) atTop (𝓝 xs) :=
  newton_converges hf hroot hd

/-- HM, (15.11), p. 818: the secant step from `(xˢ, x^{s+1})`. -/
noncomputable def secantStep (f : ℝ → ℝ) (x0 x1 : ℝ) : ℝ :=
  x0 - (x1 - x0) / (f x1 - f x0) * f x0

/-- HM, (15.11), pp. 817–818: when `f(x^{s+1}) ≠ f(xˢ)`, the printed step based at `xˢ` equals the
step `x^{s+1} − (x^{s+1} − xˢ)f(x^{s+1})/(f(x^{s+1}) − f(xˢ))` based at `x^{s+1}`. -/
theorem eq_15_11 (f : ℝ → ℝ) {x0 x1 : ℝ} (hf : f x1 ≠ f x0) :
    secantStep f x0 x1 = x1 - (x1 - x0) / (f x1 - f x0) * f x1 := by
  unfold secantStep
  have h : f x1 - f x0 ≠ 0 := sub_ne_zero.2 hf
  field_simp
  ring

/-- HM, (15.11), p. 817 and Figure 15.3: the secant line
`ℓ(x) = f(xˢ) + (f(x^{s+1}) − f(xˢ))/(x^{s+1} − xˢ) · (x − xˢ)` passes through both points, and
(for `xˢ ≠ x^{s+1}`, `f(xˢ) ≠ f(x^{s+1})`) its unique zero is the secant step (15.11). -/
theorem eq_15_11_secant_line (f : ℝ → ℝ) {x0 x1 : ℝ} (hx : x1 ≠ x0) (hf : f x1 ≠ f x0) :
    let l := fun x => f x0 + (f x1 - f x0) / (x1 - x0) * (x - x0)
    l x0 = f x0 ∧ l x1 = f x1 ∧ ∀ x, l x = 0 ↔ x = secantStep f x0 x1 := by
  intro l
  have hx' : x1 - x0 ≠ 0 := sub_ne_zero.2 hx
  have hf' : f x1 - f x0 ≠ 0 := sub_ne_zero.2 hf
  refine ⟨by simp [l], by simp only [l]; field_simp; ring, fun x => ?_⟩
  simp only [l, secantStep]
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · rintro rfl
    field_simp
    ring

end HM.NonlinearEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Local convergence of the secant method

HM, (15.11), p. 818 and footnote 2 (Dennis and Schnabel 1983, Theorem 2.6.3): the secant
iteration `x^{s+2} = xˢ − (x^{s+1} − xˢ)f(xˢ)/(f(x^{s+1}) − f(xˢ))` converges "under suitable
conditions". Proved here: if near the zero `x*` the derivative `f′` is Lipschitz with constant
`L` and bounded away from zero, `|f′| ≥ m > 0`, then each step obeys
`|e_{s+2}| ≤ (2L/m)|e_s| max{|e_s|, |e_{s+1}|}` (`secant_step_bound`), and from any two distinct
starting points close enough to `x*` the iterations are well defined (consecutive iterates
differ until they reach `x*`) and converge to `x*` (`eq_15_11_converges`).

The bound is the two-step superlinear estimate behind the order `(1 + √5)/2`; the order itself is
not formalised.
-/

namespace HM.NonlinearEquations

open Filter Topology

/-- Mean value step used by the secant analysis: for `u < v` in the ball where `f′` is the
derivative, `f(v) − f(u) = f′(ξ)(v − u)` with `ξ` between `u` and `v`. -/
theorem secant_mvt {f f' : ℝ → ℝ} {xs r : ℝ}
    (hd : ∀ x ∈ Metric.ball xs r, HasDerivAt f (f' x) x) {u v : ℝ}
    (hu : u ∈ Metric.ball xs r) (hv : v ∈ Metric.ball xs r) (huv : u < v) :
    ∃ ξ ∈ Set.Ioo u v, ξ ∈ Metric.ball xs r ∧ f v - f u = f' ξ * (v - u) := by
  have hsub : Set.Icc u v ⊆ Metric.ball xs r := by
    rw [Real.ball_eq_Ioo] at hu hv ⊢
    exact fun t ht => ⟨lt_of_lt_of_le hu.1 ht.1, lt_of_le_of_lt ht.2 hv.2⟩
  obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope f f' huv
    (fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht => hd t (hsub (Set.Ioo_subset_Icc_self ht)))
  refine ⟨ξ, hξ, hsub (Set.Ioo_subset_Icc_self hξ), ?_⟩
  rw [heq]
  field_simp [(sub_pos.2 huv).ne']

/-- The secant step, symmetric form of `secant_mvt`: for `u ≠ v` in the ball,
`f(v) − f(u) = f′(ξ)(v − u)` with `|ξ − x*| ≤ max{|u − x*|, |v − x*|}`. -/
theorem secant_mvt' {f f' : ℝ → ℝ} {xs r : ℝ}
    (hd : ∀ x ∈ Metric.ball xs r, HasDerivAt f (f' x) x) {u v : ℝ}
    (hu : u ∈ Metric.ball xs r) (hv : v ∈ Metric.ball xs r) (huv : u ≠ v) :
    ∃ ξ ∈ Metric.ball xs r, |ξ - xs| ≤ max |u - xs| |v - xs| ∧ f v - f u = f' ξ * (v - u) := by
  rcases lt_or_gt_of_ne huv with h | h
  · obtain ⟨ξ, hξ, hb, heq⟩ := secant_mvt hd hu hv h
    refine ⟨ξ, hb, ?_, heq⟩
    rw [abs_le]
    constructor
    · have := neg_abs_le (u - xs); have := le_max_left |u - xs| |v - xs|; linarith [hξ.1]
    · have := le_abs_self (v - xs); have := le_max_right |u - xs| |v - xs|; linarith [hξ.2]
  · obtain ⟨ξ, hξ, hb, heq⟩ := secant_mvt hd hv hu h
    refine ⟨ξ, hb, ?_, by linear_combination -heq⟩
    rw [abs_le]
    constructor
    · have := neg_abs_le (v - xs); have := le_max_right |u - xs| |v - xs|; linarith [hξ.1]
    · have := le_abs_self (u - xs); have := le_max_left |u - xs| |v - xs|; linarith [hξ.2]

/-- HM, (15.11), p. 818 (one step): if on `N(x*, r)` the derivative `f′` is Lipschitz with
constant `L` and `|f′| ≥ m > 0`, and `a, b ∈ N(x*, r)` are distinct or both equal to `x*`, then
the secant step `c` obeys `|c − x*| ≤ (2L/m)|a − x*| max{|a − x*|, |b − x*|}`, and `b, c` are
again distinct or both equal to `x*`. -/
theorem secant_step_bound {f f' : ℝ → ℝ} {xs r L m : ℝ} (hm : 0 < m) (hL0 : 0 ≤ L)
    (hd : ∀ x ∈ Metric.ball xs r, HasDerivAt f (f' x) x)
    (hL : ∀ u ∈ Metric.ball xs r, ∀ v ∈ Metric.ball xs r, |f' u - f' v| ≤ L * |u - v|)
    (hmin : ∀ u ∈ Metric.ball xs r, m ≤ |f' u|) (hroot : f xs = 0) {a b : ℝ}
    (ha : a ∈ Metric.ball xs r) (hb : b ∈ Metric.ball xs r) (hab : a ≠ b ∨ (a = xs ∧ b = xs)) :
    |secantStep f a b - xs| ≤ 2 * L / m * |a - xs| * max |a - xs| |b - xs| ∧
      (b ≠ secantStep f a b ∨ (b = xs ∧ secantStep f a b = xs)) := by
  have hxs : xs ∈ Metric.ball xs r := Metric.mem_ball_self (Metric.pos_of_mem_ball ha)
  have hRHS : 0 ≤ 2 * L / m * |a - xs| * max |a - xs| |b - xs| := by
    have : 0 ≤ max |a - xs| |b - xs| := le_max_of_le_left (abs_nonneg _)
    positivity
  -- `f` vanishes in the ball only at `x*`
  have hinj : ∀ u ∈ Metric.ball xs r, f u = 0 → u = xs := by
    intro u hu hfu
    by_contra hne
    obtain ⟨ξ, hξ, _, heq⟩ := secant_mvt' hd hxs hu (Ne.symm hne)
    rw [hfu, hroot, sub_zero] at heq
    have hf'ξ : f' ξ ≠ 0 := fun h0 => by have := hmin ξ hξ; rw [h0, abs_zero] at this; linarith
    exact hne (sub_eq_zero.1 ((mul_eq_zero.1 heq.symm).resolve_left hf'ξ))
  rcases hab with hne | ⟨hax, hbx⟩
  swap
  · have : secantStep f a b = xs := by rw [hax, hbx]; simp [secantStep]
    rw [this, sub_self, abs_zero]
    exact ⟨hRHS, Or.inr ⟨hbx, rfl⟩⟩
  obtain ⟨ξ1, hξ1, hξ1b, heq1⟩ := secant_mvt' hd ha hb hne
  have hf1 : f' ξ1 ≠ 0 := fun h0 => by have := hmin ξ1 hξ1; rw [h0, abs_zero] at this; linarith
  have hfab : f b - f a ≠ 0 := by
    rw [heq1]; exact mul_ne_zero hf1 (sub_ne_zero.2 (Ne.symm hne))
  constructor
  · by_cases hax : a = xs
    · have : secantStep f a b = a := by simp [secantStep, hax, hroot]
      rw [this]
      calc |a - xs| = 0 := by rw [hax, sub_self, abs_zero]
        _ ≤ _ := hRHS
    obtain ⟨ξ2, hξ2, hξ2b, heq2⟩ := secant_mvt' hd hxs ha (Ne.symm hax)
    rw [hroot, sub_zero] at heq2
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at hξ2b
    have hc : secantStep f a b - xs = (a - xs) * (f' ξ1 - f' ξ2) / f' ξ1 := by
      unfold secantStep
      rw [heq1, heq2]
      field_simp [sub_ne_zero.2 (Ne.symm hne)]
      ring
    rw [hc, abs_div, abs_mul]
    have hξ : |ξ1 - ξ2| ≤ 2 * max |a - xs| |b - xs| := by
      calc |ξ1 - ξ2| ≤ |ξ1 - xs| + |ξ2 - xs| := by
            have := abs_sub_le ξ1 xs ξ2; rwa [abs_sub_comm xs ξ2] at this
        _ ≤ max |a - xs| |b - xs| + max |a - xs| |b - xs| :=
            add_le_add hξ1b (hξ2b.trans (le_max_left _ _))
        _ = 2 * max |a - xs| |b - xs| := by ring
    have h1 := hL ξ1 hξ1 ξ2 hξ2
    have hm1 := hmin ξ1 hξ1
    rw [div_le_iff₀ (lt_of_lt_of_le hm hm1)]
    have hM : 0 ≤ max |a - xs| |b - xs| := le_max_of_le_left (abs_nonneg _)
    calc |a - xs| * |f' ξ1 - f' ξ2| ≤ |a - xs| * (L * (2 * max |a - xs| |b - xs|)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hξ hL0))
            (abs_nonneg _)
      _ = 2 * L / m * |a - xs| * max |a - xs| |b - xs| * m := by field_simp
      _ ≤ 2 * L / m * |a - xs| * max |a - xs| |b - xs| * |f' ξ1| :=
          mul_le_mul_of_nonneg_left hm1 hRHS
  · by_cases hbx : b = xs
    · right
      refine ⟨hbx, ?_⟩
      rw [eq_15_11 f (sub_ne_zero.1 hfab), hbx, hroot, mul_zero, sub_zero]
    · left
      intro hbc
      rw [eq_15_11 f (sub_ne_zero.1 hfab)] at hbc
      have h0 : (b - a) / (f b - f a) * f b = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h
      · rcases div_eq_zero_iff.1 h with h' | h'
        · exact hne (sub_eq_zero.1 h').symm
        · exact hfab h'
      · exact hbx (hinj b hb h)

/-- HM, (15.11), p. 818 and footnote 2: if near the zero `x*` of `f` the derivative `f′` is
Lipschitz with constant `L` and `|f′| ≥ m > 0` (on `N(x*, r)`), there is `δ > 0` such that from
any distinct `x⁰, x¹ ∈ N(x*, δ)` the secant iterations (15.11) stay in `N(x*, δ)`, are well
defined (consecutive iterates differ until they reach `x*`), obey
`|e_{s+2}| ≤ (2L/m)|e_s| max{|e_s|, |e_{s+1}|}`, and converge to `x*`. -/
theorem eq_15_11_converges {f f' : ℝ → ℝ} {xs r L m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hL0 : 0 ≤ L) (hd : ∀ x ∈ Metric.ball xs r, HasDerivAt f (f' x) x)
    (hL : ∀ u ∈ Metric.ball xs r, ∀ v ∈ Metric.ball xs r, |f' u - f' v| ≤ L * |u - v|)
    (hmin : ∀ u ∈ Metric.ball xs r, m ≤ |f' u|) (hroot : f xs = 0) :
    ∃ δ > 0, ∀ x : ℕ → ℝ, x 0 ∈ Metric.ball xs δ → x 1 ∈ Metric.ball xs δ → x 0 ≠ x 1 →
      (∀ s, x (s + 2) = secantStep f (x s) (x (s + 1))) →
      (∀ s, x s ∈ Metric.ball xs δ ∧ (x s ≠ x (s + 1) ∨ (x s = xs ∧ x (s + 1) = xs))) ∧
      (∀ s, |x (s + 2) - xs| ≤ 2 * L / m * |x s - xs| * max |x s - xs| |x (s + 1) - xs|) ∧
      Tendsto x atTop (𝓝 xs) := by
  set K := 2 * L / m
  set δ := min r (m / (4 * L + 1))
  have hδ0 : 0 < δ := lt_min hr (by positivity)
  have hδr : δ ≤ r := min_le_left _ _
  have hK0 : 0 ≤ K := by positivity
  have hKδ : K * δ ≤ 1 / 2 := by
    have h1 : δ ≤ m / (4 * L + 1) := min_le_right _ _
    calc K * δ ≤ K * (m / (4 * L + 1)) := mul_le_mul_of_nonneg_left h1 hK0
      _ = 2 * L / (4 * L + 1) := by simp only [K]; field_simp
      _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨δ, hδ0, fun x hx0 hx1 hne hrec => ?_⟩
  have hball : ∀ {u}, u ∈ Metric.ball xs δ → u ∈ Metric.ball xs r :=
    fun hu => Metric.ball_subset_ball hδr hu
  have habs : ∀ {u}, u ∈ Metric.ball xs δ ↔ |u - xs| < δ := by
    intro u; rw [Metric.mem_ball, Real.dist_eq]
  -- invariant: two consecutive iterates in the ball, distinct or both `x*`
  have inv : ∀ s, x s ∈ Metric.ball xs δ ∧ x (s + 1) ∈ Metric.ball xs δ ∧
      (x s ≠ x (s + 1) ∨ (x s = xs ∧ x (s + 1) = xs)) := by
    intro s
    induction s with
    | zero => exact ⟨hx0, hx1, Or.inl hne⟩
    | succ s ih =>
      obtain ⟨h0, h1, hP⟩ := ih
      have hstep := secant_step_bound hm hL0 hd hL hmin hroot (hball h0) (hball h1) hP
      rw [← hrec s] at hstep
      refine ⟨h1, ?_, hstep.2⟩
      rw [habs]
      have hM : max |x s - xs| |x (s + 1) - xs| < δ :=
        max_lt (habs.1 h0) (habs.1 h1)
      calc |x (s + 2) - xs| ≤ K * |x s - xs| * max |x s - xs| |x (s + 1) - xs| := hstep.1
        _ ≤ K * |x s - xs| * δ := mul_le_mul_of_nonneg_left hM.le (by positivity)
        _ = (K * δ) * |x s - xs| := by ring
        _ ≤ 1 / 2 * |x s - xs| := mul_le_mul_of_nonneg_right hKδ (abs_nonneg _)
        _ < δ := by linarith [habs.1 h0]
  have hbound : ∀ s, |x (s + 2) - xs| ≤ K * |x s - xs| * max |x s - xs| |x (s + 1) - xs| := by
    intro s
    have h := (secant_step_bound hm hL0 hd hL hmin hroot (hball (inv s).1) (hball (inv s).2.1)
      (inv s).2.2).1
    rwa [← hrec s] at h
  refine ⟨fun s => ⟨(inv s).1, (inv s).2.2⟩, hbound, ?_⟩
  -- `M_s = max{|e_s|, |e_{s+1}|}` halves every two steps
  set M : ℕ → ℝ := fun s => max |x s - xs| |x (s + 1) - xs|
  have hhalf : ∀ s, |x (s + 2) - xs| ≤ M s / 2 := by
    intro s
    have hM : M s < δ := max_lt (habs.1 (inv s).1) (habs.1 (inv s).2.1)
    have hMnn : 0 ≤ M s := le_max_of_le_left (abs_nonneg _)
    have hle : |x s - xs| ≤ M s := le_max_left _ _
    have h1 : |x s - xs| * M s ≤ M s * δ := mul_le_mul hle hM.le hMnn hMnn
    calc |x (s + 2) - xs| ≤ K * |x s - xs| * M s := hbound s
      _ = K * (|x s - xs| * M s) := by ring
      _ ≤ K * (M s * δ) := mul_le_mul_of_nonneg_left h1 hK0
      _ = (K * δ) * M s := by ring
      _ ≤ 1 / 2 * M s := mul_le_mul_of_nonneg_right hKδ hMnn
      _ = M s / 2 := by ring
  have hM1 : ∀ s, M (s + 1) ≤ M s := by
    intro s
    refine max_le (le_max_right _ _) ((hhalf s).trans ?_)
    have : 0 ≤ M s := le_max_of_le_left (abs_nonneg _)
    linarith
  have hM2 : ∀ s, M (s + 2) ≤ M s / 2 := by
    intro s
    refine max_le (hhalf s) ((hhalf (s + 1)).trans ?_)
    linarith [hM1 s]
  have hgeo : ∀ k, M (2 * k) ≤ M 0 * (1 / 2) ^ k ∧ M (2 * k + 1) ≤ M 0 * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp [hM1 0]
    | succ k ih =>
      have e : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [e, pow_succ]
      refine ⟨(hM2 _).trans (by linarith [ih.1]), ?_⟩
      have h := hM2 (2 * k + 1)
      rw [show 2 * k + 1 + 2 = 2 * k + 2 + 1 by ring] at h
      exact h.trans (by linarith [ih.2])
  have hs : ∀ s, |x s - xs| ≤ M 0 * (1 / 2) ^ (s / 2) := by
    intro s
    have hle : |x s - xs| ≤ M s := le_max_left _ _
    rcases Nat.even_or_odd s with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hs2 : s = 2 * k := by omega
      have : s / 2 = k := by omega
      rw [this]
      have h := (hgeo k).1
      rw [← hs2] at h
      exact hle.trans h
    · have hs2 : s = 2 * k + 1 := by omega
      have : s / 2 = k := by omega
      rw [this]
      have h := (hgeo k).2
      rw [← hs2] at h
      exact hle.trans h
  have hlim : Tendsto (fun s : ℕ => M 0 * (1 / 2 : ℝ) ^ (s / 2)) atTop (𝓝 0) := by
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (Nat.tendsto_div_const_atTop (n := 2) (by norm_num))
    have h3 := h2.const_mul (M 0)
    rw [mul_zero] at h3
    exact h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun s => (Real.norm_eq_abs _).le.trans (hs s)) hlim

end HM.NonlinearEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Gauss–Seidel method

HM, §15.3.2, pp. 818–819 and footnote 3. To solve `f(x) = 0`, `f : ℝⁿ → ℝⁿ`, a Gauss–Seidel
sweep updates the coordinates in turn, `x_i^{s+1}` solving
`0 = fᵢ(x₁^{s+1}, …, x_{i−1}^{s+1}, xᵢ, x_{i+1}ˢ, …, xₙˢ)` (`gsSweep`, with `gsExact`); the
fixed-point form of footnote 3 instead sets `x_i^{s+1} = Fᵢ(…)` with `F(x) = x − f(x)`
(`gsFixed`).

Carnahan et al.'s condition: on the sup-norm ball `N(x*, ε)` there is `K < 1` with
`∑_{j≠i} |∂fᵢ/∂xⱼ| + |1 − ∂fᵢ/∂xᵢ| ≤ K` for every `i` (`CarnahanCondition`). It makes `F` a
sup-norm contraction with modulus `K` on the ball (`carnahan_lipschitz`). Under it each
univariate equation has a solution within `‖y − x*‖` of `x*ᵢ` (`gs_univariate_exists`), every
such solution moves the coordinate to within `K‖y − x*‖` of `x*ᵢ` (`gs_exact_coord`), a sweep in
either form contracts the error by `K` (`gs_sweep_contract`), and the iterations converge to
`x*` from every starting point in the ball (`gauss_seidel_converges_fixed`,
`gauss_seidel_converges_exact`).

Departures. The book says the iterations "converge to x0"; they converge to `x*`. Footnote 3's
`Fᵢ = xᵢ − fᵢ` gives the fixed-point sweep, while the text describes exact univariate solves;
the condition is proved sufficient for both. The book's strict `< K` is weakened to `≤ K`.
-/

namespace HM.NonlinearEquations

open Filter Topology

variable {n : ℕ}

/-- HM, p. 819: the partial derivative `∂fᵢ/∂xⱼ(x)`. -/
noncomputable def partialD (f : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  fderiv ℝ f x (Pi.single j 1) i

/-- HM, p. 819 (Carnahan et al. 1969, p. 308): on the sup-norm ball `N(x*, ε)`, `f` is
differentiable and `∑_{j≠i} |∂fᵢ/∂xⱼ| + |1 − ∂fᵢ/∂xᵢ| ≤ K` for every `i`. -/
def CarnahanCondition (f : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ) (ε K : ℝ) : Prop :=
  (∀ x ∈ Metric.ball xs ε, DifferentiableAt ℝ f x) ∧
    ∀ x ∈ Metric.ball xs ε, ∀ i,
      ∑ j ∈ Finset.univ.erase i, |partialD f x i j| + |1 - partialD f x i i| ≤ K

/-- HM, p. 819: Carnahan's condition is satisfiable: `f(x) = (x − c)/2` meets it on every ball
around its zero `c` with `K = 1/2`. -/
theorem carnahan_instance (c : Fin n → ℝ) (ε : ℝ) :
    CarnahanCondition (fun x => (1 / 2 : ℝ) • (x - c)) c ε (1 / 2) := by
  have hd : ∀ x, HasFDerivAt (fun x => (1 / 2 : ℝ) • (x - c))
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)) x :=
    fun x => ((hasFDerivAt_id x).sub_const c).const_smul (1 / 2 : ℝ)
  refine ⟨fun x _ => (hd x).differentiableAt, fun x _ i => ?_⟩
  have hp : ∀ j, partialD (fun x => (1 / 2 : ℝ) • (x - c)) x i j =
      (1 / 2 : ℝ) * (Pi.single j (1 : ℝ) : Fin n → ℝ) i := by
    intro j
    unfold partialD
    rw [(hd x).fderiv]
    simp
  have h0 : ∑ j ∈ Finset.univ.erase i, |partialD (fun x => (1 / 2 : ℝ) • (x - c)) x i j| = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [hp j]
    simp [(Finset.ne_of_mem_erase hj).symm]
  rw [h0, hp i]
  norm_num

/-- HM, p. 819, footnote 3: Carnahan's condition makes `F(x) = x − f(x)` a sup-norm
contraction with modulus `K` on `N(x*, ε)`. -/
theorem carnahan_lipschitz {f : (Fin n → ℝ) → Fin n → ℝ} {xs : Fin n → ℝ} {ε K : ℝ}
    (hK : 0 ≤ K) (hC : CarnahanCondition f xs ε K) {y z : Fin n → ℝ}
    (hy : y ∈ Metric.ball xs ε) (hz : z ∈ Metric.ball xs ε) :
    ‖(y - f y) - (z - f z)‖ ≤ K * ‖y - z‖ := by
  have hF : ∀ x ∈ Metric.ball xs ε,
      HasFDerivAt (fun x => x - f x) (ContinuousLinearMap.id ℝ (Fin n → ℝ) - fderiv ℝ f x) x :=
    fun x hx => (hasFDerivAt_id x).sub (hC.1 x hx).hasFDerivAt
  have hbound : ∀ x ∈ Metric.ball xs ε,
      ‖fderiv ℝ (fun x => x - f x) x‖ ≤ K := by
    intro x hx
    rw [(hF x hx).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hK (fun v => ?_)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => ?_)
    have hsum : fderiv ℝ f x v = ∑ j, v j • fderiv ℝ f x (Pi.single j 1) := by
      have := LinearMap.pi_apply_eq_sum_univ (fderiv ℝ f x : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) v
      have hs : ∀ j : Fin n, (fun k => if j = k then (1 : ℝ) else 0) = Pi.single j 1 := by
        intro j
        funext k
        simp [Pi.single_apply, eq_comm]
      simpa [hs] using this
    have hvi : v i = ∑ j, (if i = j then (1 : ℝ) else 0) * v j := by simp
    have hcoord : ((ContinuousLinearMap.id ℝ (Fin n → ℝ) - fderiv ℝ f x) v) i =
        ∑ j, ((if i = j then (1 : ℝ) else 0) - partialD f x i j) * v j := by
      simp only [FunLike.coe_sub, ContinuousLinearMap.coe_id', Pi.sub_apply, id_eq,
        hsum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, partialD, sub_mul,
        Finset.sum_sub_distrib]
      rw [← hvi]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    rw [Real.norm_eq_abs, hcoord]
    have hrow : ∑ j, |(if i = j then (1 : ℝ) else 0) - partialD f x i j| =
        ∑ j ∈ Finset.univ.erase i, |partialD f x i j| + |1 - partialD f x i i| := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
      congr 1
      · exact Finset.sum_congr rfl (fun j hj => by
          simp [Ne.symm (Finset.ne_of_mem_erase hj)])
      · simp
    calc |∑ j, ((if i = j then (1 : ℝ) else 0) - partialD f x i j) * v j|
        ≤ ∑ j, |((if i = j then (1 : ℝ) else 0) - partialD f x i j) * v j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |(if i = j then (1 : ℝ) else 0) - partialD f x i j| * ‖v‖ := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm v j) (abs_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i, |partialD f x i j| + |1 - partialD f x i i|) * ‖v‖ := by
          rw [← Finset.sum_mul, hrow]
      _ ≤ K * ‖v‖ := mul_le_mul_of_nonneg_right (hC.2 x hx i) (norm_nonneg _)
  have := (convex_ball xs ε).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hF x hx).differentiableAt) hbound hz hy
  simpa using this

/-- HM, p. 819: the Gauss–Seidel sweep with coordinate rule `u`: coordinates `0, …, k − 1` have
been replaced in turn, `xᵢ ← u i y` with `y` the current vector. -/
noncomputable def gsPartial (u : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x
  | k + 1 =>
    if h : k < n then Function.update (gsPartial u x k) ⟨k, h⟩ (u ⟨k, h⟩ (gsPartial u x k))
    else gsPartial u x k

/-- HM, p. 819: one full Gauss–Seidel sweep `xˢ ↦ x^{s+1}`. -/
noncomputable def gsSweep (u : Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  gsPartial u x n

/-- HM, p. 819, footnote 3: the fixed-point rule `xᵢ ← Fᵢ(y) = yᵢ − fᵢ(y)`. -/
def gsFixed (f : (Fin n → ℝ) → Fin n → ℝ) : Fin n → (Fin n → ℝ) → ℝ :=
  fun i y => y i - f y i

/-- HM, p. 819: a sweep contracts the sup-norm error by `K ∈ [0, 1]` whenever each coordinate
rule obeys `|u i y − x*ᵢ| ≤ K‖y − x*‖` on the ball. -/
theorem gs_sweep_contract {u : Fin n → (Fin n → ℝ) → ℝ} {xs : Fin n → ℝ} {ε K : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K ≤ 1)
    (hu : ∀ i y, y ∈ Metric.ball xs ε → |u i y - xs i| ≤ K * ‖y - xs‖)
    {x : Fin n → ℝ} (hx : x ∈ Metric.ball xs ε) :
    ‖gsSweep u x - xs‖ ≤ K * ‖x - xs‖ := by
  have hx' : ‖x - xs‖ < ε := by simpa [dist_eq_norm] using hx
  have key : ∀ k ≤ n, ‖gsPartial u x k - xs‖ ≤ ‖x - xs‖ ∧
      ∀ j : Fin n, (j : ℕ) < k → |gsPartial u x k j - xs j| ≤ K * ‖x - xs‖ := by
    intro k
    induction k with
    | zero => intro _; exact ⟨le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      have hkn : k < n := hk
      obtain ⟨ih1, ih2⟩ := ih hkn.le
      have hmem : gsPartial u x k ∈ Metric.ball xs ε := by
        simpa [dist_eq_norm] using lt_of_le_of_lt ih1 hx'
      have hnew : |u ⟨k, hkn⟩ (gsPartial u x k) - xs ⟨k, hkn⟩| ≤ K * ‖x - xs‖ :=
        (hu _ _ hmem).trans (mul_le_mul_of_nonneg_left ih1 hK0)
      have hKx : K * ‖x - xs‖ ≤ ‖x - xs‖ := by
        nlinarith [norm_nonneg (x - xs)]
      have hcoord : ∀ j : Fin n, gsPartial u x (k + 1) j =
          if j = ⟨k, hkn⟩ then u ⟨k, hkn⟩ (gsPartial u x k) else gsPartial u x k j := by
        intro j
        simp only [gsPartial, hkn, ↓reduceDIte, Function.update_apply]
      refine ⟨?_, fun j hj => ?_⟩
      · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun j => ?_)
        rw [Pi.sub_apply, hcoord j, Real.norm_eq_abs]
        split_ifs with hjk
        · subst hjk; exact hnew.trans hKx
        · have := norm_le_pi_norm (gsPartial u x k - xs) j
          rw [Pi.sub_apply, Real.norm_eq_abs] at this
          exact this.trans ih1
      · rw [hcoord j]
        split_ifs with hjk
        · subst hjk; exact hnew
        · have : (j : ℕ) < k := by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
            · exact h
            · exact absurd (Fin.ext h) hjk
          exact ih2 j this
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun j => ?_)
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact (key n le_rfl).2 j j.isLt

/-- HM, p. 819: if every sweep contracts the error by `K < 1` on the ball, the Gauss–Seidel
iterations from any `x⁰ ∈ N(x*, ε)` stay in the ball, obey `‖xˢ − x*‖ ≤ Kˢ‖x⁰ − x*‖`, and
converge to `x*`. -/
theorem gs_iterate_converges {u : Fin n → (Fin n → ℝ) → ℝ} {xs : Fin n → ℝ} {ε K : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hu : ∀ i y, y ∈ Metric.ball xs ε → |u i y - xs i| ≤ K * ‖y - xs‖)
    {x0 : Fin n → ℝ} (hx0 : x0 ∈ Metric.ball xs ε) :
    (∀ s, ‖(gsSweep u)^[s] x0 - xs‖ ≤ K ^ s * ‖x0 - xs‖) ∧
      Tendsto (fun s => (gsSweep u)^[s] x0) atTop (𝓝 xs) := by
  have hx0' : ‖x0 - xs‖ < ε := by simpa [dist_eq_norm] using hx0
  have hb : ∀ s, ‖(gsSweep u)^[s] x0 - xs‖ ≤ K ^ s * ‖x0 - xs‖ := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have hpow : K ^ s * ‖x0 - xs‖ ≤ ‖x0 - xs‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hK0 hK1.le)
      have hmem : (gsSweep u)^[s] x0 ∈ Metric.ball xs ε := by
        simpa [dist_eq_norm] using lt_of_le_of_lt (ih.trans hpow) hx0'
      rw [Function.iterate_succ_apply']
      calc ‖gsSweep u ((gsSweep u)^[s] x0) - xs‖ ≤ K * ‖(gsSweep u)^[s] x0 - xs‖ :=
            gs_sweep_contract hK0 hK1.le hu hmem
        _ ≤ K * (K ^ s * ‖x0 - xs‖) := mul_le_mul_of_nonneg_left ih hK0
        _ = K ^ (s + 1) * ‖x0 - xs‖ := by ring
  refine ⟨hb, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK1).mul_const ‖x0 - xs‖

/-- HM, p. 819, footnote 3, corrected: under Carnahan's condition with `K < 1`, the fixed-point
Gauss–Seidel iterations `x_i^{s+1} = Fᵢ(x₁^{s+1}, …, x_{i−1}^{s+1}, xᵢˢ, …, xₙˢ)` from every
`x⁰ ∈ N(x*, ε)` converge to `x*` (not to `x⁰`), with error at most `Kˢ‖x⁰ − x*‖`. -/
theorem gauss_seidel_converges_fixed {f : (Fin n → ℝ) → Fin n → ℝ} {xs : Fin n → ℝ}
    {ε K : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1) (hC : CarnahanCondition f xs ε K) (hroot : f xs = 0)
    {x0 : Fin n → ℝ} (hx0 : x0 ∈ Metric.ball xs ε) :
    (∀ s, ‖(gsSweep (gsFixed f))^[s] x0 - xs‖ ≤ K ^ s * ‖x0 - xs‖) ∧
      Tendsto (fun s => (gsSweep (gsFixed f))^[s] x0) atTop (𝓝 xs) := by
  refine gs_iterate_converges hK0 hK1 (fun i y hy => ?_) hx0
  have hxs : xs ∈ Metric.ball xs ε := Metric.mem_ball_self (Metric.pos_of_mem_ball hx0)
  have hL := carnahan_lipschitz hK0 hC hy hxs
  rw [hroot, sub_zero] at hL
  calc |gsFixed f i y - xs i| = ‖((y - f y) - xs) i‖ := by
        simp [gsFixed, Real.norm_eq_abs]
    _ ≤ ‖(y - f y) - xs‖ := norm_le_pi_norm _ i
    _ ≤ K * ‖y - xs‖ := hL

/-- HM, p. 819: under Carnahan's condition, if `t` solves the `i`-th univariate equation
`fᵢ(y₁, …, t, …, yₙ) = 0` with the updated point in `N(x*, ε)`, then `|t − x*ᵢ| ≤ K‖y − x*‖`. -/
theorem gs_exact_coord {f : (Fin n → ℝ) → Fin n → ℝ} {xs : Fin n → ℝ} {ε K : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K < 1) (hC : CarnahanCondition f xs ε K) (hroot : f xs = 0)
    {y : Fin n → ℝ} {i : Fin n} {t : ℝ} (hzt : Function.update y i t ∈ Metric.ball xs ε)
    (ht : f (Function.update y i t) i = 0) : |t - xs i| ≤ K * ‖y - xs‖ := by
  set z := Function.update y i t
  have hxs : xs ∈ Metric.ball xs ε := Metric.mem_ball_self (Metric.pos_of_mem_ball hzt)
  have hL := carnahan_lipschitz hK0 hC hzt hxs
  rw [hroot, sub_zero] at hL
  have hti : |t - xs i| ≤ K * ‖z - xs‖ := by
    calc |t - xs i| = ‖((z - f z) - xs) i‖ := by
          simp [z, ht, Real.norm_eq_abs]
      _ ≤ ‖(z - f z) - xs‖ := norm_le_pi_norm _ i
      _ ≤ K * ‖z - xs‖ := hL
  have hz : ‖z - xs‖ ≤ max ‖y - xs‖ |t - xs i| := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun j => ?_)
    by_cases hj : j = i
    · subst hj; simp [z, Real.norm_eq_abs]
    · have : ‖(y - xs) j‖ ≤ ‖y - xs‖ := norm_le_pi_norm _ j
      simp only [z, Pi.sub_apply, Function.update_of_ne hj] at this ⊢
      exact this.trans (le_max_left _ _)
  rcases le_total ‖y - xs‖ |t - xs i| with h | h
  · rw [max_eq_right h] at hz
    have : |t - xs i| ≤ K * |t - xs i| := hti.trans (mul_le_mul_of_nonneg_left hz hK0)
    have h0 : |t - xs i| = 0 := by nlinarith [abs_nonneg (t - xs i)]
    rw [h0]
    positivity
  · rw [max_eq_left h] at hz
    exact hti.trans (mul_le_mul_of_nonneg_left hz hK0)

/-- HM, p. 819: under Carnahan's condition, for `y ∈ N(x*, ε)` each univariate equation
`fᵢ(y₁, …, t, …, yₙ) = 0` has a solution `t` with `|t − x*ᵢ| ≤ ‖y − x*‖` (so the updated point
stays in the ball). -/
theorem gs_univariate_exists {f : (Fin n → ℝ) → Fin n → ℝ} {xs : Fin n → ℝ} {ε K : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K < 1) (hC : CarnahanCondition f xs ε K) (hroot : f xs = 0)
    {y : Fin n → ℝ} (hy : y ∈ Metric.ball xs ε) (i : Fin n) :
    ∃ t, |t - xs i| ≤ ‖y - xs‖ ∧ f (Function.update y i t) i = 0 := by
  set ρ := ‖y - xs‖
  have hρ : ρ < ε := by simpa [ρ, dist_eq_norm] using hy
  have hxs : xs ∈ Metric.ball xs ε := Metric.mem_ball_self (Metric.pos_of_mem_ball hy)
  have hmem : ∀ t ∈ Set.Icc (xs i - ρ) (xs i + ρ), Function.update y i t ∈ Metric.ball xs ε ∧
      ‖Function.update y i t - xs‖ ≤ ρ := by
    intro t ht
    have hle : ‖Function.update y i t - xs‖ ≤ ρ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun j => ?_)
      by_cases hj : j = i
      · subst hj
        simp only [Pi.sub_apply, Function.update_self, Real.norm_eq_abs]
        exact abs_sub_le_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · have : ‖(y - xs) j‖ ≤ ρ := norm_le_pi_norm _ j
        simpa [Function.update_of_ne hj] using this
    exact ⟨by simpa [dist_eq_norm] using lt_of_le_of_lt hle hρ, hle⟩
  -- `h t = fᵢ(update y i t)` is continuous on the interval and changes sign there
  set h : ℝ → ℝ := fun t => f (Function.update y i t) i
  have hcont : ContinuousOn h (Set.Icc (xs i - ρ) (xs i + ρ)) := by
    have hfc : ContinuousOn f (Metric.ball xs ε) :=
      fun x hx => (hC.1 x hx).continuousAt.continuousWithinAt
    have hup : Continuous (fun t : ℝ => Function.update y i t) := by fun_prop
    have := (hfc.comp hup.continuousOn (fun t ht => (hmem t ht).1))
    exact (continuous_apply i).comp_continuousOn this
  have hF : ∀ t ∈ Set.Icc (xs i - ρ) (xs i + ρ), |t - h t - xs i| ≤ ρ := by
    intro t ht
    have hL := carnahan_lipschitz hK0 hC (hmem t ht).1 hxs
    rw [hroot, sub_zero] at hL
    calc |t - h t - xs i| = ‖((Function.update y i t - f (Function.update y i t)) - xs) i‖ := by
          simp [h, Real.norm_eq_abs]
      _ ≤ ‖(Function.update y i t - f (Function.update y i t)) - xs‖ := norm_le_pi_norm _ i
      _ ≤ K * ‖Function.update y i t - xs‖ := hL
      _ ≤ 1 * ρ := mul_le_mul hK1.le (hmem t ht).2 (norm_nonneg _) zero_le_one
      _ = ρ := one_mul ρ
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hlo : xs i - ρ ∈ Set.Icc (xs i - ρ) (xs i + ρ) := ⟨le_rfl, by linarith⟩
  have hhi : xs i + ρ ∈ Set.Icc (xs i - ρ) (xs i + ρ) := ⟨by linarith, le_rfl⟩
  have h1 : h (xs i - ρ) ≤ 0 := by
    have := (abs_le.1 (hF _ hlo)).1; linarith
  have h2 : 0 ≤ h (xs i + ρ) := by
    have := (abs_le.1 (hF _ hhi)).2; linarith
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc (by linarith) hcont ⟨h1, h2⟩
  exact ⟨t, abs_sub_le_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩, hzero⟩

open Classical in
/-- HM, p. 819: the exact Gauss–Seidel rule: `xᵢ ← t` for a solution `t` of
`fᵢ(y₁, …, t, …, yₙ) = 0` with `|t − x*ᵢ| ≤ ‖y − x*‖` when one exists (else `yᵢ`). -/
noncomputable def gsExact (f : (Fin n → ℝ) → Fin n → ℝ) (xs : Fin n → ℝ) :
    Fin n → (Fin n → ℝ) → ℝ :=
  fun i y => if h : ∃ t, |t - xs i| ≤ ‖y - xs‖ ∧ f (Function.update y i t) i = 0
    then Classical.choose h else y i

/-- HM, p. 819, corrected: under Carnahan's condition with `K < 1`, the Gauss–Seidel iterations
with exact univariate solves from every `x⁰ ∈ N(x*, ε)` are well defined (`gs_univariate_exists`)
and converge to `x*`, with error at most `Kˢ‖x⁰ − x*‖`. -/
theorem gauss_seidel_converges_exact {f : (Fin n → ℝ) → Fin n → ℝ} {xs : Fin n → ℝ}
    {ε K : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1) (hC : CarnahanCondition f xs ε K) (hroot : f xs = 0)
    {x0 : Fin n → ℝ} (hx0 : x0 ∈ Metric.ball xs ε) :
    (∀ s, ‖(gsSweep (gsExact f xs))^[s] x0 - xs‖ ≤ K ^ s * ‖x0 - xs‖) ∧
      Tendsto (fun s => (gsSweep (gsExact f xs))^[s] x0) atTop (𝓝 xs) := by
  refine gs_iterate_converges hK0 hK1 (fun i y hy => ?_) hx0
  have hex := gs_univariate_exists hK0 hK1 hC hroot hy i
  have hρ : ‖y - xs‖ < ε := by simpa [dist_eq_norm] using hy
  have hval : gsExact f xs i y = Classical.choose hex := by
    simp only [gsExact, hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  rw [hval]
  refine gs_exact_coord hK0 hK1 hC hroot ?_ hspec.2
  have hle : ‖Function.update y i (Classical.choose hex) - xs‖ ≤ ‖y - xs‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun j => ?_)
    by_cases hj : j = i
    · subst hj; simpa [Real.norm_eq_abs] using hspec.1
    · simpa [Function.update_of_ne hj] using norm_le_pi_norm (y - xs) j
  simpa [dist_eq_norm] using lt_of_le_of_lt hle hρ

end HM.NonlinearEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Newton–Raphson for systems: Theorem 15.3.1 and Algorithm 15.3.2

HM, §15.3.2, pp. 819–822. For `f : E → E` on a finite-dimensional real normed space with
Jacobian `J`, the Newton–Raphson step (15.13) is `x^{s+1} = xˢ − J(xˢ)⁻¹f(xˢ)` (`newtonMap`,
`newtonSeq`; it solves `J(xˢ)w = −f(xˢ)`, `eq_15_13`).

**Theorem 15.3.1** (Dennis and Schnabel 1983, Theorem 5.2.1): if `f(x*) = 0`, `J(x*)⁻¹` exists
with `‖J(x*)⁻¹‖ ≤ β`, and `J` is Lipschitz with constant `γ` on `N(x*, r)`, then there is `ε > 0`
such that from every `x⁰ ∈ N(x*, ε)` the iterations are well defined (every `J(xˢ)` is
invertible), converge to `x*`, and obey `‖x^{s+1} − x*‖ ≤ βγ‖xˢ − x*‖²` (`theorem_15_3_1`). The
proof uses the Lipschitz Taylor bound `‖f(y) − f(x) − J(x)(y − x)‖ ≤ (γ/2)‖y − x‖²`
(`newton_taylor_remainder`, Dennis–Schnabel Lemma 4.1.12) and the perturbation bound
`‖u‖ ≤ 2β‖J(x)u‖` near `x*` (`newton_lower_bound`).

Algorithm 15.3.2, Step 2: if `x⁰` lies strictly inside the box `[x̲, x̄]`, some `λ ∈ (0, 1)` puts
`x⁰ + λw` in the box (`algorithm_15_3_2_backtrack`); on the boundary this can fail
(`algorithm_15_3_2_backtrack_boundary`), so the step needs an interior point.

Departure: the book's sufficient condition for Lipschitz `J` ("`J` differentiable on the closure
of `N`") needs a bounded derivative; the theorem takes the Lipschitz condition as stated in
Theorem 15.3.1 itself.
-/

namespace HM.NonlinearEquations

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- HM, (15.13), p. 820: the Newton–Raphson map `x ↦ x − J(x)⁻¹f(x)`. -/
noncomputable def newtonMap (f : E → E) (J : E → E →L[ℝ] E) (x : E) : E :=
  x - (J x).inverse (f x)

/-- HM, Theorem 15.3.1, p. 821: the sequence `x⁰, x¹, …` generated by (15.13). -/
noncomputable def newtonSeq (f : E → E) (J : E → E →L[ℝ] E) (x0 : E) (s : ℕ) : E :=
  (newtonMap f J)^[s] x0

/-- HM, (15.13) and p. 821: when `J(x)` is invertible, the step `w = x¹ − x` solves the linear
system `J(x)w = −f(x)`, and it is the zero of the linear approximation
`g(x¹) = f(x) + J(x)(x¹ − x)`. -/
theorem eq_15_13 {f : E → E} {J : E → E →L[ℝ] E} {x : E} (hJ : (J x).IsInvertible) :
    J x (newtonMap f J x - x) = - f x ∧ f x + J x (newtonMap f J x - x) = 0 := by
  have h : J x ((J x).inverse (f x)) = f x :=
    ((ContinuousLinearMap.IsInvertible.inverse_apply_eq hJ).1 rfl).symm
  have hw : newtonMap f J x - x = - (J x).inverse (f x) := by
    simp only [newtonMap]; abel
  rw [hw, map_neg, h]
  exact ⟨rfl, add_neg_cancel _⟩

/-- HM, p. 820 (Dennis and Schnabel 1983, Lemma 4.1.12): if `J` is the derivative of `f` and
is Lipschitz with constant `γ` on a convex set, then
`‖f(y) − f(x) − J(x)(y − x)‖ ≤ (γ/2)‖y − x‖²` there. -/
theorem newton_taylor_remainder {f : E → E} {J : E → E →L[ℝ] E} {s : Set E}
    (hs : Convex ℝ s) {γ : ℝ} (hf : ∀ x ∈ s, HasFDerivAt f (J x) x)
    (hJ : ∀ x ∈ s, ∀ y ∈ s, ‖J x - J y‖ ≤ γ * ‖x - y‖) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - J x (y - x)‖ ≤ γ / 2 * ‖y - x‖ ^ 2 := by
  set h := y - x
  set φ : ℝ → E := fun t => f (x + t • h) - f x - t • J x h
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ s := fun t ht => hs.add_smul_sub_mem hx hy ht
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (J (x + t • h) h - J x h) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => x + t • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h2 := (hf _ (hmem t ht)).comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun t : ℝ => t • J x h) (J x h) t := by
      simpa using (hasDerivAt_id t).smul_const (J x h)
    exact (h2.sub_const (f x)).sub h3
  have hcont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hB : ∀ t : ℝ, HasDerivAt (fun t => γ / 2 * ‖h‖ ^ 2 * t ^ 2) (γ * ‖h‖ ^ 2 * t) t := by
    intro t
    have := (hasDerivAt_pow 2 t).const_mul (γ / 2 * ‖h‖ ^ 2)
    convert this using 1
    push_cast
    ring
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont
    (fun t ht => (hderiv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (B := fun t => γ / 2 * ‖h‖ ^ 2 * t ^ 2) (by simp [φ]) hB
    (fun t ht => by
      have hst : J (x + t • h) h - J x h = (J (x + t • h) - J x) h := by simp
      rw [hst]
      calc ‖(J (x + t • h) - J x) h‖ ≤ ‖J (x + t • h) - J x‖ * ‖h‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ γ * ‖(x + t • h) - x‖ * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (hJ _ (hmem t (Set.Ico_subset_Icc_self ht)) _ hx) (norm_nonneg _)
        _ = γ * ‖h‖ ^ 2 * t := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
            ring)
    (Set.right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = f y - f x - J x (y - x) := by
    simp [φ, h]
  rw [hφ1] at hbound
  simpa only [one_pow, mul_one] using hbound

/-- HM, Theorem 15.3.1, p. 821 (the perturbation step): if `‖J(x*)⁻¹‖ ≤ β`, `J` is Lipschitz with
constant `γ` on `N(x*, r)`, and `βγ‖x − x*‖ ≤ 1/2`, then `‖u‖ ≤ 2β‖J(x)u‖` for all `u`. -/
theorem newton_lower_bound {J : E → E →L[ℝ] E} {xs : E} {r β γ : ℝ}
    (hinv : (J xs).IsInvertible) (hβn : ‖(J xs).inverse‖ ≤ β)
    (hJ : ∀ x ∈ Metric.ball xs r, ∀ y ∈ Metric.ball xs r, ‖J x - J y‖ ≤ γ * ‖x - y‖)
    {x : E} (hx : x ∈ Metric.ball xs r) (hsmall : β * γ * ‖x - xs‖ ≤ 1 / 2) (u : E) :
    ‖u‖ ≤ 2 * β * ‖J x u‖ := by
  have hxs : xs ∈ Metric.ball xs r := Metric.mem_ball_self (Metric.pos_of_mem_ball hx)
  have hβ : 0 ≤ β := (norm_nonneg _).trans hβn
  have h1 : ‖u‖ ≤ β * ‖J xs u‖ := by
    have hu : (J xs).inverse (J xs u) = u :=
      (ContinuousLinearMap.IsInvertible.inverse_apply_eq hinv).2 rfl
    calc ‖u‖ = ‖(J xs).inverse (J xs u)‖ := by rw [hu]
      _ ≤ ‖(J xs).inverse‖ * ‖J xs u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ β * ‖J xs u‖ := mul_le_mul_of_nonneg_right hβn (norm_nonneg _)
  have h2 : ‖J xs u‖ ≤ ‖J x u‖ + γ * ‖x - xs‖ * ‖u‖ := by
    have hsplit : J xs u = J x u + (J xs - J x) u := by simp
    calc ‖J xs u‖ ≤ ‖J x u‖ + ‖(J xs - J x) u‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖J x u‖ + ‖J xs - J x‖ * ‖u‖ := add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ ‖J x u‖ + γ * ‖x - xs‖ * ‖u‖ := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          rw [norm_sub_rev x xs]
          exact hJ _ hxs _ hx
  have h3 : ‖u‖ ≤ β * ‖J x u‖ + β * γ * ‖x - xs‖ * ‖u‖ := by
    calc ‖u‖ ≤ β * ‖J xs u‖ := h1
      _ ≤ β * (‖J x u‖ + γ * ‖x - xs‖ * ‖u‖) := mul_le_mul_of_nonneg_left h2 hβ
      _ = β * ‖J x u‖ + β * γ * ‖x - xs‖ * ‖u‖ := by ring
  nlinarith [norm_nonneg u, mul_le_mul_of_nonneg_right hsmall (norm_nonneg u)]

/-- HM, Theorem 15.3.1, p. 821: under the perturbation bound, `J(x)` is invertible (so the
iteration is well defined at `x`). -/
theorem newton_isInvertible [FiniteDimensional ℝ E] {J : E → E →L[ℝ] E} {x : E} {c : ℝ}
    (hlow : ∀ u, ‖u‖ ≤ c * ‖J x u‖) : (J x).IsInvertible := by
  have hinj : Function.Injective (J x : E →ₗ[ℝ] E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have := hlow u
    simp only [ContinuousLinearMap.coe_coe] at hu
    rw [hu, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  exact ⟨(LinearEquiv.ofInjectiveEndo (J x : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv,
    by ext v; rfl⟩

/-- HM, Theorem 15.3.1, p. 821 (one step): if `‖u‖ ≤ 2β‖J(x)u‖` for all `u`, `J(x)` is
invertible and the Taylor bound holds between `x` and `x*`, then
`‖x¹ − x*‖ ≤ βγ‖x − x*‖²`. -/
theorem newton_step_bound {f : E → E} {J : E → E →L[ℝ] E} {xs x : E} {β γ : ℝ}
    (hroot : f xs = 0) (hJx : (J x).IsInvertible) (hlow : ∀ u, ‖u‖ ≤ 2 * β * ‖J x u‖)
    (hβ : 0 ≤ β) (htay : ‖f xs - f x - J x (xs - x)‖ ≤ γ / 2 * ‖xs - x‖ ^ 2) :
    ‖newtonMap f J x - xs‖ ≤ β * γ * ‖x - xs‖ ^ 2 := by
  have hinv : J x ((J x).inverse (f x)) = f x :=
    ((ContinuousLinearMap.IsInvertible.inverse_apply_eq hJx).1 rfl).symm
  have hkey : J x (newtonMap f J x - xs) = f xs - f x - J x (xs - x) := by
    simp only [newtonMap, map_sub, hinv, hroot]
    abel
  calc ‖newtonMap f J x - xs‖ ≤ 2 * β * ‖J x (newtonMap f J x - xs)‖ := hlow _
    _ = 2 * β * ‖f xs - f x - J x (xs - x)‖ := by rw [hkey]
    _ ≤ 2 * β * (γ / 2 * ‖xs - x‖ ^ 2) := mul_le_mul_of_nonneg_left htay (by positivity)
    _ = β * γ * ‖x - xs‖ ^ 2 := by rw [norm_sub_rev]; ring

/-- **Theorem 15.3.1** (HM, p. 821; Dennis and Schnabel 1983, Theorem 5.2.1). Let `J` be the
derivative of `f : E → E` on `N(x*, r)`, `E` finite-dimensional, `f(x*) = 0`, `J(x*)` invertible
with `‖J(x*)⁻¹‖ ≤ β`, and `J` Lipschitz with constant `γ` on `N(x*, r)`. Then there is `ε > 0`
such that for all `x⁰ ∈ N(x*, ε)` the sequence `x^{s+1} = xˢ − J(xˢ)⁻¹f(xˢ)` is well defined
(it stays in `N(x*, ε)` and every `J(xˢ)` is invertible), converges to `x*`, and obeys
`‖x^{s+1} − x*‖ ≤ βγ‖xˢ − x*‖²`. -/
theorem theorem_15_3_1 [FiniteDimensional ℝ E] {f : E → E} {J : E → E →L[ℝ] E} {xs : E}
    {r β γ : ℝ} (hr : 0 < r) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hf : ∀ x ∈ Metric.ball xs r, HasFDerivAt f (J x) x) (hroot : f xs = 0)
    (hinv : (J xs).IsInvertible) (hβn : ‖(J xs).inverse‖ ≤ β)
    (hJ : ∀ x ∈ Metric.ball xs r, ∀ y ∈ Metric.ball xs r, ‖J x - J y‖ ≤ γ * ‖x - y‖) :
    ∃ ε > 0, ∀ x0 ∈ Metric.ball xs ε,
      (∀ s, newtonSeq f J x0 s ∈ Metric.ball xs ε ∧ (J (newtonSeq f J x0 s)).IsInvertible) ∧
      (∀ s, ‖newtonSeq f J x0 (s + 1) - xs‖ ≤ β * γ * ‖newtonSeq f J x0 s - xs‖ ^ 2) ∧
      Tendsto (newtonSeq f J x0) atTop (𝓝 xs) := by
  set ε := min r (1 / (2 * β * γ + 1)) with hε
  have hden : 0 < 2 * β * γ + 1 := by positivity
  have hε0 : 0 < ε := lt_min hr (by positivity)
  have hεr : ε ≤ r := min_le_left _ _
  have hεs : β * γ * ε ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * β * γ + 1) := min_le_right _ _
    have h2 : β * γ * ε ≤ β * γ * (1 / (2 * β * γ + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h2.trans ?_
    rw [mul_one_div, div_le_iff₀ hden]
    nlinarith [mul_nonneg hβ.le hγ]
  have hxs : xs ∈ Metric.ball xs r := Metric.mem_ball_self hr
  -- the one-step facts on `N(x*, ε)`
  have step : ∀ x ∈ Metric.ball xs ε, (J x).IsInvertible ∧
      ‖newtonMap f J x - xs‖ ≤ β * γ * ‖x - xs‖ ^ 2 ∧
      ‖newtonMap f J x - xs‖ ≤ ‖x - xs‖ / 2 := by
    intro x hx
    have hxn : ‖x - xs‖ < ε := by simpa [dist_eq_norm] using hx
    have hxr : x ∈ Metric.ball xs r := Metric.ball_subset_ball hεr hx
    have hsmall : β * γ * ‖x - xs‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hxn.le (by positivity)).trans hεs
    have hlow := newton_lower_bound hinv hβn hJ hxr hsmall
    have hJx := newton_isInvertible hlow
    have htay := newton_taylor_remainder (convex_ball xs r) hf hJ hxr hxs
    have hb := newton_step_bound hroot hJx hlow hβ.le htay
    refine ⟨hJx, hb, hb.trans ?_⟩
    calc β * γ * ‖x - xs‖ ^ 2 = (β * γ * ‖x - xs‖) * ‖x - xs‖ := by ring
      _ ≤ 1 / 2 * ‖x - xs‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
      _ = ‖x - xs‖ / 2 := by ring
  refine ⟨ε, hε0, fun x0 hx0 => ?_⟩
  have hseq : ∀ s, newtonSeq f J x0 (s + 1) = newtonMap f J (newtonSeq f J x0 s) := by
    intro s
    simp only [newtonSeq, Function.iterate_succ_apply']
  have hmem : ∀ s, newtonSeq f J x0 s ∈ Metric.ball xs ε ∧
      ‖newtonSeq f J x0 s - xs‖ ≤ ‖x0 - xs‖ / 2 ^ s := by
    intro s
    induction s with
    | zero => exact ⟨hx0, by simp [newtonSeq]⟩
    | succ s ih =>
      have h3 := (step _ ih.1).2.2
      rw [← hseq] at h3
      have hle : ‖newtonSeq f J x0 (s + 1) - xs‖ ≤ ‖x0 - xs‖ / 2 ^ (s + 1) := by
        calc ‖newtonSeq f J x0 (s + 1) - xs‖ ≤ ‖newtonSeq f J x0 s - xs‖ / 2 := h3
          _ ≤ ‖x0 - xs‖ / 2 ^ s / 2 := by gcongr; exact ih.2
          _ = ‖x0 - xs‖ / 2 ^ (s + 1) := by rw [pow_succ, div_div]
      refine ⟨?_, hle⟩
      have hx0n : ‖x0 - xs‖ < ε := by simpa [dist_eq_norm] using hx0
      have : ‖x0 - xs‖ / 2 ^ (s + 1) ≤ ‖x0 - xs‖ :=
        div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))
      simpa [dist_eq_norm] using lt_of_le_of_lt (hle.trans this) hx0n
  refine ⟨fun s => ⟨(hmem s).1, (step _ (hmem s).1).1⟩, fun s => ?_, ?_⟩
  · rw [hseq]
    exact (step _ (hmem s).1).2.1
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => (hmem s).2) ?_
    have : Tendsto (fun s : ℕ => ‖x0 - xs‖ * (1 / 2) ^ s) atTop (𝓝 (‖x0 - xs‖ * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    simpa [div_eq_mul_inv] using this

/-- HM, Algorithm 15.3.2, p. 822, Step 2: if `x⁰` lies strictly inside the box `[x̲, x̄]`
(coordinatewise), then for every Newton step `w` some `λ ∈ (0, 1)` gives `x⁰ + λw ∈ [x̲, x̄]`. -/
theorem algorithm_15_3_2_backtrack {n : ℕ} {lo hi x0 : Fin n → ℝ}
    (hlo : ∀ i, lo i < x0 i) (hhi : ∀ i, x0 i < hi i) (w : Fin n → ℝ) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ x0 + lam • w ∈ Set.Icc lo hi := by
  have hnhds : Set.Icc lo hi ∈ 𝓝 x0 := by
    rw [← Set.pi_univ_Icc]
    exact set_pi_mem_nhds Set.finite_univ (fun i _ => Icc_mem_nhds (hlo i) (hhi i))
  have hc : Tendsto (fun lam : ℝ => x0 + lam • w) (𝓝 0) (𝓝 x0) := by
    have : Continuous (fun lam : ℝ => x0 + lam • w) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hc hnhds)
  refine ⟨min (δ / 2) (1 / 2), lt_min (by linarith) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by linarith) (by norm_num))]
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

/-- HM, Algorithm 15.3.2, p. 822, Step 2: on the boundary of the box the backtracking step can
fail: with `[x̲, x̄] = [0, 1]`, `x⁰ = 0` and `w = −1`, no `λ ∈ (0, 1)` gives `x⁰ + λw ∈ [0, 1]`. -/
theorem algorithm_15_3_2_backtrack_boundary :
    ¬ ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ (0 : ℝ) + lam * (-1) ∈ Set.Icc (0 : ℝ) 1 := by
  rintro ⟨lam, h0, _, h1, _⟩
  linarith

end HM.NonlinearEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Broyden's secant update

HM, §15.3.2, pp. 822–823. With `w = x^{s+1} − xˢ` and `y = f(x^{s+1}) − f(xˢ)`:

* the secant condition (15.14) `A^{s+1}w = y` leaves an affine space of solutions whose
  direction `{D : Dw = 0}` has dimension `n(n − 1)` (`broyden_secant_dim`);
* the update (15.16) `A^{s+1} = Aˢ + (y − Aˢw)wᵀ/(wᵀw)` (`broydenUpdate`) satisfies (15.14)
  (`eq_15_14`) and (15.15) (`eq_15_15`), and is the only matrix that does
  (`eq_15_16_unique`); it is also the matrix closest to `Aˢ` in the Frobenius norm among all
  solutions of (15.14) (`broyden_frobenius_min`, Dennis–Schnabel pp. 170f.);
* the inverse update (15.17), from the Sherman–Morrison formula (`sherman_morrison`,
  `eq_15_17`).

Not formalised: the superlinear convergence of Broyden's method (Dennis–Schnabel Theorem 8.2.2),
beyond the text and deferred.
-/

namespace HM.NonlinearEquations

open Matrix

variable {n : ℕ}

/-- The outer product acts by `(abᵀ)x = (b·x)a`. -/
theorem broyden_outer_mulVec (a b x : Fin n → ℝ) : vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- HM, (15.16), p. 823: Broyden's update `A + (y − Aw)wᵀ/(wᵀw)`. -/
noncomputable def broydenUpdate (A : Matrix (Fin n) (Fin n) ℝ) (w y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A + (1 / (w ⬝ᵥ w)) • vecMulVec (y - A *ᵥ w) w

/-- The update acts by `A⁺x = Ax + (w·x)/(w·w) (y − Aw)`. -/
theorem broydenUpdate_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (w y x : Fin n → ℝ) :
    broydenUpdate A w y *ᵥ x = A *ᵥ x + ((w ⬝ᵥ x) / (w ⬝ᵥ w)) • (y - A *ᵥ w) := by
  rw [broydenUpdate, add_mulVec, smul_mulVec, broyden_outer_mulVec, smul_smul]
  congr 2
  ring

/-- `w·w ≠ 0` for `w ≠ 0`. -/
theorem broyden_dot_self_ne {w : Fin n → ℝ} (hw : w ≠ 0) : w ⬝ᵥ w ≠ 0 := by
  intro h
  exact hw (dotProduct_self_eq_zero.1 h)

/-- HM, (15.14), p. 822: Broyden's update satisfies the secant condition `A^{s+1}w = y`. -/
theorem eq_15_14 (A : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℝ} (hw : w ≠ 0) (y : Fin n → ℝ) :
    broydenUpdate A w y *ᵥ w = y := by
  rw [broydenUpdate_mulVec, div_self (broyden_dot_self_ne hw), one_smul]
  abel

/-- HM, (15.15), p. 822: Broyden's update leaves `Az` unchanged for `z ⊥ w`. -/
theorem eq_15_15 (A : Matrix (Fin n) (Fin n) ℝ) (w y : Fin n → ℝ) {z : Fin n → ℝ}
    (hz : w ⬝ᵥ z = 0) : broydenUpdate A w y *ᵥ z = A *ᵥ z := by
  rw [broydenUpdate_mulVec, hz, zero_div, zero_smul, add_zero]

/-- HM, p. 823: (15.14) and (15.15) determine `A^{s+1}` uniquely: it is the update (15.16). -/
theorem eq_15_16_unique (A A' : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℝ} (hw : w ≠ 0)
    (y : Fin n → ℝ) (hsec : A' *ᵥ w = y) (horth : ∀ z, w ⬝ᵥ z = 0 → A' *ᵥ z = A *ᵥ z) :
    A' = broydenUpdate A w y := by
  have hww := broyden_dot_self_ne hw
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  set c := (w ⬝ᵥ v) / (w ⬝ᵥ w)
  have hz : w ⬝ᵥ (v - c • w) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    simp only [c]
    field_simp
    ring
  have hv : v = c • w + (v - c • w) := by abel
  have h1 : A' *ᵥ v = c • y + A *ᵥ (v - c • w) := by
    conv_lhs => rw [hv]
    rw [mulVec_add, mulVec_smul, hsec, horth _ hz]
  have h2 : broydenUpdate A w y *ᵥ v = c • y + A *ᵥ (v - c • w) := by
    rw [broydenUpdate_mulVec, mulVec_sub, mulVec_smul]
    simp only [c, smul_sub]
    abel
  rw [h1, h2]

/-- HM, p. 822 (Dennis and Schnabel 1983, pp. 170f.): among all `A'` with `A'w = y`, Broyden's
update is closest to `A` in the Frobenius norm. -/
theorem broyden_frobenius_min (A A' : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℝ} (hw : w ≠ 0)
    (y : Fin n → ℝ) (hsec : A' *ᵥ w = y) :
    ∑ i, ∑ j, (broydenUpdate A w y - A) i j ^ 2 ≤ ∑ i, ∑ j, (A' - A) i j ^ 2 := by
  have hww := broyden_dot_self_ne hw
  have hpos : 0 < w ⬝ᵥ w :=
    lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (w i))) (Ne.symm hww)
  refine Finset.sum_le_sum (fun i _ => ?_)
  set c := (y - A *ᵥ w) i
  set r : Fin n → ℝ := fun j => (A' - A) i j
  have hrw : r ⬝ᵥ w = c := by
    have := congrFun (show (A' - A) *ᵥ w = y - A *ᵥ w by rw [sub_mulVec, hsec]) i
    simpa [mulVec, r, c] using this
  have hB : ∀ j, (broydenUpdate A w y - A) i j = c / (w ⬝ᵥ w) * w j := by
    intro j
    simp only [broydenUpdate, add_sub_cancel_left, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, c]
    ring
  have hlhs : ∑ j, (broydenUpdate A w y - A) i j ^ 2 = c ^ 2 / (w ⬝ᵥ w) := by
    simp only [hB, mul_pow]
    rw [← Finset.mul_sum]
    have : ∑ j, w j ^ 2 = w ⬝ᵥ w := by simp [dotProduct, sq]
    rw [this]
    field_simp
  have hsq : 0 ≤ ∑ j, (r j - c / (w ⬝ᵥ w) * w j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hexp : ∑ j, (r j - c / (w ⬝ᵥ w) * w j) ^ 2 =
      ∑ j, r j ^ 2 - 2 * (c / (w ⬝ᵥ w)) * (r ⬝ᵥ w) + (c / (w ⬝ᵥ w)) ^ 2 * (w ⬝ᵥ w) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hexp, hrw] at hsq
  rw [hlhs]
  have : c ^ 2 / (w ⬝ᵥ w) = 2 * (c / (w ⬝ᵥ w)) * c - (c / (w ⬝ᵥ w)) ^ 2 * (w ⬝ᵥ w) := by
    field_simp
    ring
  rw [this]
  change _ ≤ ∑ j, r j ^ 2
  linarith

/-- HM, p. 822: the linear map `D ↦ Dw`, whose kernel is the direction of the affine space of
solutions of the secant condition (15.14). -/
noncomputable def secantMap (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Fin n → ℝ where
  toFun D := D *ᵥ w
  map_add' D D' := add_mulVec D D' w
  map_smul' c D := smul_mulVec c D w

/-- HM, p. 822: for `w ≠ 0` the solutions of (15.14) are `A^{s+1} + D` with `Dw = 0`, and the
space of such `D` has dimension `n(n − 1)`. -/
theorem broyden_secant_dim (A : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℝ} (hw : w ≠ 0)
    (y : Fin n → ℝ) :
    (∀ A' : Matrix (Fin n) (Fin n) ℝ,
      A' *ᵥ w = y ↔ A' - broydenUpdate A w y ∈ LinearMap.ker (secantMap w)) ∧
    Module.finrank ℝ (LinearMap.ker (secantMap w)) = n * (n - 1) := by
  refine ⟨fun A' => ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    change A' *ᵥ w = y ↔ (A' - broydenUpdate A w y) *ᵥ w = 0
    rw [sub_mulVec, eq_15_14 A hw y, sub_eq_zero]
  · have hww := broyden_dot_self_ne hw
    have hsurj : LinearMap.range (secantMap w) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro v
      refine ⟨(1 / (w ⬝ᵥ w)) • vecMulVec v w, ?_⟩
      change ((1 / (w ⬝ᵥ w)) • vecMulVec v w) *ᵥ w = v
      rw [smul_mulVec, broyden_outer_mulVec, smul_smul, one_div_mul_cancel hww, one_smul]
    have h := LinearMap.finrank_range_add_finrank_ker (secantMap w)
    rw [hsurj, finrank_top, Module.finrank_matrix, Module.finrank_fin_fun,
      Module.finrank_self] at h
    simp only [Fintype.card_fin, mul_one] at h
    rw [Nat.mul_sub, mul_one]
    exact Nat.eq_sub_of_add_eq' h

/-- HM, p. 823, footnote 8: the Sherman–Morrison formula. If `A` is invertible and
`1 + vᵀA⁻¹u ≠ 0`, then `(A + uvᵀ)⁻¹ = A⁻¹ − (A⁻¹u)(vᵀA⁻¹)/(1 + vᵀA⁻¹u)`. -/
theorem sherman_morrison {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det) (u v : Fin n → ℝ)
    (hd : 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0) :
    (A + vecMulVec u v)⁻¹ =
      A⁻¹ - (1 / (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))) • vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹) := by
  refine inv_eq_right_inv ?_
  refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, one_mulVec, ← mulVec_mulVec]
  set d := 1 + v ⬝ᵥ (A⁻¹ *ᵥ u)
  have hAA : A *ᵥ (A⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv A hA, one_mulVec]
  have hAu : A *ᵥ (A⁻¹ *ᵥ u) = u := by rw [mulVec_mulVec, mul_nonsing_inv A hA, one_mulVec]
  have hdot : (v ᵥ* A⁻¹) ⬝ᵥ x = v ⬝ᵥ (A⁻¹ *ᵥ x) := (dotProduct_mulVec v A⁻¹ x).symm
  set p := v ⬝ᵥ (A⁻¹ *ᵥ x)
  set q := v ⬝ᵥ (A⁻¹ *ᵥ u)
  have hCx : (A⁻¹ - (1 / d) • vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹)) *ᵥ x =
      A⁻¹ *ᵥ x - (p / d) • (A⁻¹ *ᵥ u) := by
    rw [sub_mulVec, smul_mulVec, broyden_outer_mulVec, hdot, smul_smul, one_div_mul_eq_div]
  have hAC : A *ᵥ (A⁻¹ *ᵥ x - (p / d) • (A⁻¹ *ᵥ u)) = x - (p / d) • u := by
    rw [mulVec_sub, mulVec_smul, hAA, hAu]
  have hvC : v ⬝ᵥ (A⁻¹ *ᵥ x - (p / d) • (A⁻¹ *ᵥ u)) = p - p / d * q := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hcoef : p - p / d * q - p / d = 0 := by
    have hdq : d = 1 + q := rfl
    rw [hdq] at hd ⊢
    field_simp
    ring
  rw [hCx, add_mulVec, broyden_outer_mulVec, hAC, hvC]
  calc x - (p / d) • u + (p - p / d * q) • u = x + (p - p / d * q - p / d) • u := by module
    _ = x := by rw [hcoef, zero_smul, add_zero]

/-- HM, (15.17), p. 823: the inverse of Broyden's update. If `A` is invertible, `w ≠ 0` and
`wᵀA⁻¹y ≠ 0`, then `(A^{s+1})⁻¹ = A⁻¹ + (w − A⁻¹y)(wᵀA⁻¹)/(wᵀA⁻¹y)`. -/
theorem eq_15_17 {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det) {w : Fin n → ℝ}
    (hw : w ≠ 0) (y : Fin n → ℝ) (hd : w ⬝ᵥ (A⁻¹ *ᵥ y) ≠ 0) :
    (broydenUpdate A w y)⁻¹ =
      A⁻¹ + (1 / (w ⬝ᵥ (A⁻¹ *ᵥ y))) • vecMulVec (w - A⁻¹ *ᵥ y) (w ᵥ* A⁻¹) := by
  have hww := broyden_dot_self_ne hw
  refine inv_eq_right_inv ?_
  refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, one_mulVec, ← mulVec_mulVec]
  have hAA : A *ᵥ (A⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv A hA, one_mulVec]
  have hAy : A *ᵥ (A⁻¹ *ᵥ y) = y := by rw [mulVec_mulVec, mul_nonsing_inv A hA, one_mulVec]
  have hdot : (w ᵥ* A⁻¹) ⬝ᵥ x = w ⬝ᵥ (A⁻¹ *ᵥ x) := (dotProduct_mulVec w A⁻¹ x).symm
  set t := (w ⬝ᵥ (A⁻¹ *ᵥ x)) / (w ⬝ᵥ (A⁻¹ *ᵥ y))
  have hCx : (A⁻¹ + (1 / (w ⬝ᵥ (A⁻¹ *ᵥ y))) • vecMulVec (w - A⁻¹ *ᵥ y) (w ᵥ* A⁻¹)) *ᵥ x =
      A⁻¹ *ᵥ x + t • (w - A⁻¹ *ᵥ y) := by
    rw [add_mulVec, smul_mulVec, broyden_outer_mulVec, hdot, smul_smul, one_div_mul_eq_div]
  have hAC : A *ᵥ (A⁻¹ *ᵥ x + t • (w - A⁻¹ *ᵥ y)) = x + t • (A *ᵥ w - y) := by
    rw [mulVec_add, mulVec_smul, mulVec_sub, hAA, hAy]
  have hwC : w ⬝ᵥ (A⁻¹ *ᵥ x + t • (w - A⁻¹ *ᵥ y)) = t * (w ⬝ᵥ w) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    simp only [t]
    field_simp
    ring
  rw [hCx, broydenUpdate_mulVec, hAC, hwC, mul_div_assoc, div_self hww, mul_one]
  module

end HM.NonlinearEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Line search

HM, §15.3.2, pp. 824–827. To solve `f(x) = 0`, minimise `g(x) = ½ f(x)ᵀf(x)` along the Newton
direction `w`, with `h(λ) = g(xˢ + λw)`.

* (15.18): `∇g = Jᵀf` (`eq_15_18`), and the Newton direction is a descent direction:
  `∇gᵀw = −fᵀf`, negative unless `f = 0` (`newton_descent`).
* (15.19): the Armijo condition `h(λ) ≤ h(0) + αλh′(0)` holds for all small `λ > 0` whenever
  `h′(0) < 0` and `α < 1` (`eq_15_19_small_steps`).
* (15.20): the quadratic fit through `h(0)`, `h′(0)`, `h(1)` (`eq_15_20_fit`) is minimised at
  `λ₂ = −h′(0)/(2(h(1) − h(0) − h′(0)))` (`eq_15_20_min`); `λ₂ < 1/2` if `h(1) > h(0)`
  (`eq_15_20_half`), and `0 < λ₂ < 1/(2(1 − α))` if `λ = 1` fails (15.19)
  (`eq_15_20_bound`).
* (15.21)–(15.22): the cubic fit has unique coefficients (`eq_15_21_unique`, `eq_15_21_exists`),
  (15.22) is its local minimiser (`eq_15_22`), and it is real when `α ≤ 1/4` and the cubic fits a
  step that failed (15.19) (`eq_15_22_real`; Dennis–Schnabel p. 129).
* Algorithm 15.3.3: with `λ₁ = 1` and `λ_{k+1} ∈ [0.1λ_k, 0.5λ_k]` the steps fall below every
  `λ_min > 0` (`algorithm_15_3_3_lambda_small`) and, when `h′(0) < 0`, some step satisfies (15.19)
  (`algorithm_15_3_3_terminates`); the threshold `λ_min = ε/Δ` makes every smaller step pass the
  parameter test (15.6) (`lambda_min_spec`).

Departures. (1) The book's "`λ₂ = 1/[2(1 − α)]`" is an inequality: `λ₂ < 1/(2(1 − α))` when the
full step fails (15.19) (`eq_15_20_bound`); the equality fails (`eq_15_20_printed_counterexample`).
(2) "`∆ = arg max{∆ᵢ}`" should be the maximum. (3) The opening claim that the line search "forces
the algorithm to converge to the solution from any starting point" is overstated: Dennis and
Schnabel's Theorem 6.3.3 (global convergence to a stationary point of `g`) is beyond the text and
deferred; proved here is that each line search ends in finitely many steps.
-/

namespace HM.NonlinearEquations

open Filter Topology Matrix

variable {n : ℕ}

/-- HM, (15.18), p. 824: if `f : ℝⁿ → ℝⁿ` has Jacobian matrix `J` at `x`, then
`g(x) = ½ ∑ fᵢ(x)²` is differentiable at `x` with gradient `∇g(x) = J(x)ᵀf(x)`. -/
theorem eq_15_18 {f : (Fin n → ℝ) → Fin n → ℝ} {f' : (Fin n → ℝ) →L[ℝ] Fin n → ℝ}
    {J : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (hf : HasFDerivAt f f' x)
    (hJ : ∀ v, f' v = J *ᵥ v) :
    ∃ g' : (Fin n → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => (1 / 2 : ℝ) * ∑ i, f y i ^ 2) g' x ∧
      ∀ v, g' v = (Jᵀ *ᵥ f x) ⬝ᵥ v := by
  have hi : ∀ i, HasFDerivAt (fun y => f y i) ((ContinuousLinearMap.proj i).comp f') x :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp x hf
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hi i).pow 2)).const_mul
    (1 / 2 : ℝ)
  refine ⟨_, hsum, fun v => ?_⟩
  rw [mulVec_transpose, ← dotProduct_mulVec, ← hJ v]
  simp only [_root_.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  ring

/-- HM, p. 824: the Newton–Raphson step `w = −J⁻¹f` (i.e. `Jw = −f`) is a descent direction for
`g`: `∇gᵀw = (Jᵀf)ᵀw = −fᵀf ≤ 0`, with strict inequality unless `f = 0`. -/
theorem newton_descent {J : Matrix (Fin n) (Fin n) ℝ} {fx w : Fin n → ℝ} (hw : J *ᵥ w = -fx) :
    (Jᵀ *ᵥ fx) ⬝ᵥ w = -(fx ⬝ᵥ fx) ∧ ((Jᵀ *ᵥ fx) ⬝ᵥ w < 0 ↔ fx ≠ 0) := by
  have h : (Jᵀ *ᵥ fx) ⬝ᵥ w = -(fx ⬝ᵥ fx) := by
    rw [mulVec_transpose, ← dotProduct_mulVec, hw, dotProduct_neg]
  refine ⟨h, ?_⟩
  rw [h, neg_lt_zero]
  constructor
  · intro hpos h0
    rw [h0, dotProduct_zero] at hpos
    exact lt_irrefl _ hpos
  · intro hne
    exact lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (fx i)))
      (Ne.symm (fun h0 => hne (dotProduct_self_eq_zero.1 h0)))

/-- HM, (15.19), p. 825: if `h′(0) < 0` and `α < 1`, the sufficient-decrease condition
`h(λ) ≤ h(0) + αλh′(0)` holds for every `λ ∈ (0, λ₀]`, for some `λ₀ > 0`. -/
theorem eq_15_19_small_steps {h : ℝ → ℝ} {d α : ℝ} (hd : HasDerivAt h d 0) (hneg : d < 0)
    (hα : α < 1) : ∃ lam0 > 0, ∀ lam, 0 < lam → lam ≤ lam0 → h lam ≤ h 0 + α * lam * d := by
  have hlt : d < α * d := by nlinarith
  have hev := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (gt_mem_nhds hlt)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  refine ⟨δ / 2, by linarith, fun lam hl0 hl1 => ?_⟩
  have hmem : dist lam 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hl0]; linarith
  have hs := hball hmem (ne_of_gt hl0)
  rw [slope_def_field, sub_zero, div_lt_iff₀ hl0] at hs
  nlinarith

/-- HM, (15.20), p. 825: the parabola `ĥ(λ) = aλ² + bλ + c` with `a = h(1) − h(0) − h′(0)`,
`b = h′(0)`, `c = h(0)` matches `h(0)`, `h′(0)` and `h(1)`. -/
theorem eq_15_20_fit (h0 d h1 : ℝ) :
    let q := fun lam : ℝ => (h1 - h0 - d) * lam ^ 2 + d * lam + h0
    q 0 = h0 ∧ q 1 = h1 ∧ HasDerivAt q d 0 := by
  intro q
  refine ⟨by simp [q], by simp [q], ?_⟩
  have := ((HasDerivAt.const_mul (h1 - h0 - d) (hasDerivAt_pow 2 (0 : ℝ))).add
    (HasDerivAt.const_mul d (hasDerivAt_id (0 : ℝ)))).add_const h0
  convert this using 1
  · rfl
  · simp

/-- HM, (15.20), p. 825: when `a = h(1) − h(0) − h′(0) > 0`, `λ₂ = −h′(0)/(2a)` minimises the
parabola. -/
theorem eq_15_20_min {h0 d h1 : ℝ} (ha : 0 < h1 - h0 - d) (lam : ℝ) :
    (h1 - h0 - d) * (-d / (2 * (h1 - h0 - d))) ^ 2 + d * (-d / (2 * (h1 - h0 - d))) + h0 ≤
      (h1 - h0 - d) * lam ^ 2 + d * lam + h0 := by
  have ha' : (h1 - h0 - d) ≠ 0 := ha.ne'
  have key : (h1 - h0 - d) * lam ^ 2 + d * lam + h0 -
      ((h1 - h0 - d) * (-d / (2 * (h1 - h0 - d))) ^ 2 + d * (-d / (2 * (h1 - h0 - d))) + h0) =
      (h1 - h0 - d) * (lam + d / (2 * (h1 - h0 - d))) ^ 2 := by
    field_simp
    ring
  nlinarith [mul_nonneg ha.le (sq_nonneg (lam + d / (2 * (h1 - h0 - d))))]

/-- HM, p. 825: if `h′(0) < 0` and `h(1) > h(0)`, then `0 < λ₂ < 1/2`. -/
theorem eq_15_20_half {h0 d h1 : ℝ} (hd : d < 0) (h10 : h0 < h1) :
    0 < -d / (2 * (h1 - h0 - d)) ∧ -d / (2 * (h1 - h0 - d)) < 1 / 2 := by
  have ha : 0 < h1 - h0 - d := by linarith
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_iff₀ (by linarith)]
    linarith

/-- HM, p. 825, corrected: if `h′(0) < 0`, `α < 1` and `λ = 1` fails (15.19), i.e.
`h(1) > h(0) + αh′(0)`, then `a > 0` and `0 < λ₂ < 1/(2(1 − α))`. -/
theorem eq_15_20_bound {h0 d h1 α : ℝ} (hd : d < 0) (hα : α < 1) (hfail : h0 + α * d < h1) :
    0 < h1 - h0 - d ∧ 0 < -d / (2 * (h1 - h0 - d)) ∧
      -d / (2 * (h1 - h0 - d)) < 1 / (2 * (1 - α)) := by
  have ha : 0 < h1 - h0 - d := by nlinarith
  refine ⟨ha, div_pos (by linarith) (by linarith), ?_⟩
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- HM, p. 825, correction: `λ₂ = 1/(2(1 − α))` is not an identity. With `h(0) = 0`,
`h′(0) = −1`, `h(1) = 1` and `α = 10⁻⁴` (so `λ = 1` fails (15.19)), `λ₂ = 1/4`. -/
theorem eq_15_20_printed_counterexample :
    let h0 : ℝ := 0
    let d : ℝ := -1
    let h1 : ℝ := 1
    let α : ℝ := 1e-4
    h0 + α * d < h1 ∧ -d / (2 * (h1 - h0 - d)) = 1 / 4 ∧
      -d / (2 * (h1 - h0 - d)) ≠ 1 / (2 * (1 - α)) := by
  norm_num

/-- HM, (15.21), p. 825: for distinct nonzero `λ₁, λ₂`, the cubic
`ĥ(λ) = aλ³ + bλ² + h′(0)λ + h(0)` through `(λ₁, h(λ₁))` and `(λ₂, h(λ₂))` exists, with
`a = (r₁/λ₁² − r₂/λ₂²)/(λ₁ − λ₂)`, `b = (λ₁r₂/λ₂² − λ₂r₁/λ₁²)/(λ₁ − λ₂)`,
`rᵢ = h(λᵢ) − h′(0)λᵢ − h(0)`. -/
theorem eq_15_21_exists {l1 l2 : ℝ} (h1 : l1 ≠ 0) (h2 : l2 ≠ 0) (h12 : l1 ≠ l2)
    (h0 d v1 v2 : ℝ) :
    let r1 := v1 - d * l1 - h0
    let r2 := v2 - d * l2 - h0
    let a := (r1 / l1 ^ 2 - r2 / l2 ^ 2) / (l1 - l2)
    let b := (l1 * r2 / l2 ^ 2 - l2 * r1 / l1 ^ 2) / (l1 - l2)
    a * l1 ^ 3 + b * l1 ^ 2 + d * l1 + h0 = v1 ∧ a * l2 ^ 3 + b * l2 ^ 2 + d * l2 + h0 = v2 := by
  intro r1 r2 a b
  have h12' : l1 - l2 ≠ 0 := sub_ne_zero.2 h12
  constructor
  · simp only [a, b, r1, r2]; field_simp; ring
  · simp only [a, b, r1, r2]; field_simp; ring

/-- HM, (15.21), p. 825: the coefficients `a, b` of the cubic fit are unique. -/
theorem eq_15_21_unique {l1 l2 : ℝ} (h1 : l1 ≠ 0) (h2 : l2 ≠ 0) (h12 : l1 ≠ l2)
    {h0 d v1 v2 a b a' b' : ℝ}
    (ha1 : a * l1 ^ 3 + b * l1 ^ 2 + d * l1 + h0 = v1)
    (ha2 : a * l2 ^ 3 + b * l2 ^ 2 + d * l2 + h0 = v2)
    (hb1 : a' * l1 ^ 3 + b' * l1 ^ 2 + d * l1 + h0 = v1)
    (hb2 : a' * l2 ^ 3 + b' * l2 ^ 2 + d * l2 + h0 = v2) : a = a' ∧ b = b' := by
  have e1 : ((a - a') * l1 + (b - b')) * l1 ^ 2 = 0 := by linear_combination ha1 - hb1
  have e2 : ((a - a') * l2 + (b - b')) * l2 ^ 2 = 0 := by linear_combination ha2 - hb2
  have f1 : (a - a') * l1 + (b - b') = 0 :=
    (mul_eq_zero.1 e1).resolve_right (pow_ne_zero 2 h1)
  have f2 : (a - a') * l2 + (b - b') = 0 :=
    (mul_eq_zero.1 e2).resolve_right (pow_ne_zero 2 h2)
  have g : (a - a') * (l1 - l2) = 0 := by linear_combination f1 - f2
  have ha : a = a' := by
    have := (mul_eq_zero.1 g).resolve_right (sub_ne_zero.2 h12)
    linarith
  refine ⟨ha, ?_⟩
  rw [ha] at f1
  linarith

/-- HM, (15.22), p. 826: for `a ≠ 0` and `b² − 3ac ≥ 0`, `λ₃ = (−b + √(b² − 3ac))/(3a)` is a
critical point of `ĥ(λ) = aλ³ + bλ² + cλ + d` with `ĥ″(λ₃) = 2√(b² − 3ac) ≥ 0`. -/
theorem eq_15_22 {a b c : ℝ} (ha : a ≠ 0) (hD : 0 ≤ b ^ 2 - 3 * a * c) :
    let l3 := (-b + Real.sqrt (b ^ 2 - 3 * a * c)) / (3 * a)
    3 * a * l3 ^ 2 + 2 * b * l3 + c = 0 ∧
      6 * a * l3 + 2 * b = 2 * Real.sqrt (b ^ 2 - 3 * a * c) := by
  intro l3
  have hs := Real.sq_sqrt hD
  constructor
  · simp only [l3]
    field_simp
    linear_combination hs
  · simp only [l3]
    field_simp
    ring

/-- HM, p. 826 and footnote 10 (Dennis and Schnabel 1983, p. 129): if `h′(0) = c < 0`,
`α ≤ 1/4`, and the cubic `ĥ` agrees with `h` at a step `λ > 0` that fails (15.19), i.e.
`ĥ(λ) > ĥ(0) + αλc`, then `b² − 3ac ≥ 0`, so (15.22) is real. -/
theorem eq_15_22_real {a b c d α lam : ℝ} (hc : c < 0) (hα : α ≤ 1 / 4) (hl : 0 < lam)
    (hfail : d + α * lam * c < a * lam ^ 3 + b * lam ^ 2 + c * lam + d) :
    0 ≤ b ^ 2 - 3 * a * c := by
  by_contra hneg
  push Not at hneg
  have hq : α * c < a * lam ^ 2 + b * lam + c := by
    have : lam * (α * c) < lam * (a * lam ^ 2 + b * lam + c) := by nlinarith
    exact lt_of_mul_lt_mul_left this hl.le
  have ha : a < 0 := by nlinarith [sq_nonneg b]
  have hαc : c / 4 ≤ α * c := by nlinarith
  -- `4a q(λ) = (2aλ + b)² − (b² − 4ac)` and `a < 0` give `q(λ) ≤ c − b²/(4a) < c/4`
  have hmax : 4 * a * (a * lam ^ 2 + b * lam + c) = (2 * a * lam + b) ^ 2 - b ^ 2 + 4 * a * c := by
    ring
  nlinarith [sq_nonneg (2 * a * lam + b)]

/-- HM, Algorithm 15.3.3, p. 827: with `λ₀ = 1` and `0.1λ_k ≤ λ_{k+1} ≤ 0.5λ_k`, the steps are
positive with `λ_k ≤ (1/2)ᵏ`, so they fall below every `λ_min > 0`. -/
theorem algorithm_15_3_3_lambda_small {lam : ℕ → ℝ} (h0 : lam 0 = 1)
    (hstep : ∀ k, lam k / 10 ≤ lam (k + 1) ∧ lam (k + 1) ≤ lam k / 2) :
    (∀ k, 0 < lam k ∧ lam k ≤ (1 / 2) ^ k) ∧ ∀ lmin > 0, ∃ k, lam k < lmin := by
  have hb : ∀ k, 0 < lam k ∧ lam k ≤ (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := hstep k
      refine ⟨by linarith [ih.1], h2.trans ?_⟩
      rw [pow_succ]
      linarith [ih.2]
  refine ⟨hb, fun lmin hlmin => ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hlmin (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨k, lt_of_le_of_lt (hb k).2 hk⟩

/-- HM, Algorithm 15.3.3, p. 826–827: if `h′(0) < 0` and `α < 1`, the backtracking steps
`λ₀ = 1`, `λ_{k+1} ∈ [0.1λ_k, 0.5λ_k]` reach a step satisfying (15.19) after finitely many
trials. -/
theorem algorithm_15_3_3_terminates {h : ℝ → ℝ} {d α : ℝ} (hd : HasDerivAt h d 0)
    (hneg : d < 0) (hα : α < 1) {lam : ℕ → ℝ} (h0 : lam 0 = 1)
    (hstep : ∀ k, lam k / 10 ≤ lam (k + 1) ∧ lam (k + 1) ≤ lam k / 2) :
    ∃ k, h (lam k) ≤ h 0 + α * lam k * d := by
  obtain ⟨lam0, hlam0, hsmall⟩ := eq_15_19_small_steps hd hneg hα
  obtain ⟨hpos, hk⟩ := algorithm_15_3_3_lambda_small h0 hstep
  obtain ⟨k, hlt⟩ := hk lam0 hlam0
  exact ⟨k, hsmall _ (hpos k).1 hlt.le⟩

/-- HM, p. 826: with `Δᵢ = |wᵢ|/max{|xᵢ|, |x̃ᵢ|}` for the full step `w` and `Δ = maxᵢ Δᵢ > 0`
(the book's "arg max" corrected to max), every step `λ < λ_min = ε/Δ` changes each coordinate
by less than `ε` in the sense of (15.6). -/
theorem lambda_min_spec {x xt w : Fin n → ℝ} {Δ ε lam : ℝ} (hΔ : 0 < Δ)
    (hmax : ∀ i, |w i| / max |x i| |xt i| ≤ Δ) (hl0 : 0 ≤ lam) (hl : lam < ε / Δ) (i : Fin n) :
    |x i - (x i + lam * w i)| / max |x i| |xt i| < ε := by
  have hε : 0 < ε := by
    have := lt_of_le_of_lt hl0 hl
    exact (div_pos_iff_of_pos_right hΔ).1 this
  rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg hl0, mul_div_assoc]
  calc lam * (|w i| / max |x i| |xt i|) ≤ lam * Δ := mul_le_mul_of_nonneg_left (hmax i) hl0
    _ < ε / Δ * Δ := mul_lt_mul_of_pos_right hl hΔ
    _ = ε := div_mul_cancel₀ ε hΔ.ne'

end HM.NonlinearEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Trust region and the dogleg step

HM, §15.3.2, pp. 827–828 (Dennis and Schnabel 1983, pp. 130ff.). At `xˢ` with `F = f(xˢ)`,
Jacobian `J` and gradient `∇g = JᵀF`, the model is `ĝ(w) = ½(F + Jw)ᵀ(F + Jw)` on the ball
`‖w‖₂ ≤ δ` (`trModel`).

* The Cauchy step: `mu = ‖∇g‖²/(∇gᵀJᵀJ∇g)` minimises `ĝ` along `−∇g` (`cauchy_step_min`), and
  `x^{SD₂} = xˢ − δ∇g/‖∇g‖₂` lies on the boundary (`sd2_on_boundary`).
* The dogleg point `w^{DL} = w^{SD} + λ(w^{NR} − w^{SD})` is on the boundary exactly when `λ`
  solves the printed quadratic (`dogleg_quadratic`); when `w^{SD}` is inside and `w^{NR}` outside,
  it has a root in `[0, 1]` (`dogleg_root_exists`), the only nonnegative one when `w^{SD}` is
  strictly inside (`dogleg_root_unique`).
* Along the dogleg segment `‖w^{SD} + λ(w^{NR} − w^{SD})‖` is nondecreasing in `λ ≥ 0` (a
  Cauchy–Schwarz argument, Dennis–Schnabel Lemma 6.4.2), so the path meets the boundary once
  (`dogleg_norm_monotone`).

Departure: the printed quadratic reads `0 = λˢ + …`; the leading term is `λ²`.
Not formalised: the radius-update heuristics of `hybrd1` (implementation description).
-/

namespace HM.NonlinearEquations

open Matrix

variable {n : ℕ}

/-- Cauchy–Schwarz for the dot product. -/
theorem tr_cauchy_schwarz (a b : Fin n → ℝ) : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

/-- HM, p. 827: the trust-region model `ĝ(w) = ½(F + Jw)ᵀ(F + Jw)`. -/
noncomputable def trModel (J : Matrix (Fin n) (Fin n) ℝ) (F w : Fin n → ℝ) : ℝ :=
  (1 / 2) * ((F + J *ᵥ w) ⬝ᵥ (F + J *ᵥ w))

/-- HM, p. 828: the step `mu = ‖∇g‖₂²/(∇gᵀJᵀJ∇g)`, with `∇g = JᵀF`, minimises the model along the
steepest-descent direction: `ĝ(−mu∇g) ≤ ĝ(−t∇g)` for every `t`. -/
theorem cauchy_step_min (J : Matrix (Fin n) (Fin n) ℝ) (F : Fin n → ℝ)
    (hJg : J *ᵥ (Jᵀ *ᵥ F) ≠ 0) (t : ℝ) :
    trModel J F (-(((Jᵀ *ᵥ F) ⬝ᵥ (Jᵀ *ᵥ F)) /
        ((J *ᵥ (Jᵀ *ᵥ F)) ⬝ᵥ (J *ᵥ (Jᵀ *ᵥ F)))) • (Jᵀ *ᵥ F)) ≤
      trModel J F (-t • (Jᵀ *ᵥ F)) := by
  set gr := Jᵀ *ᵥ F
  set u := J *ᵥ gr
  set G := gr ⬝ᵥ gr
  set H := u ⬝ᵥ u
  have hH : 0 < H := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i)))
    (Ne.symm (fun h0 => hJg (dotProduct_self_eq_zero.1 h0)))
  have hFu : F ⬝ᵥ u = G := by
    simp only [u, G]
    rw [dotProduct_mulVec, show F ᵥ* J = gr from (mulVec_transpose J F).symm]
  have hval : ∀ s : ℝ,
      trModel J F (-s • gr) = (1 / 2) * (F ⬝ᵥ F) - s * G + (1 / 2) * s ^ 2 * H := by
    intro s
    simp only [trModel, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm u F, hFu]
    simp only [u] at *
    ring
  rw [hval, hval]
  have key : (1 / 2) * (F ⬝ᵥ F) - t * G + (1 / 2) * t ^ 2 * H -
      ((1 / 2) * (F ⬝ᵥ F) - G / H * G + (1 / 2) * (G / H) ^ 2 * H) =
      (1 / 2) * H * (t - G / H) ^ 2 := by
    field_simp
    ring
  nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hH.le)
    (sq_nonneg (t - G / H))]

/-- HM, p. 828: `x^{SD₂} − xˢ = −δ∇g/‖∇g‖₂` has Euclidean length `δ` (it lies on the boundary of
`N(xˢ, δ)`), for `∇g ≠ 0` and `δ ≥ 0`. -/
theorem sd2_on_boundary {gr : Fin n → ℝ} (hg : gr ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.sqrt ((-(δ / Real.sqrt (gr ⬝ᵥ gr)) • gr) ⬝ᵥ (-(δ / Real.sqrt (gr ⬝ᵥ gr)) • gr)) = δ := by
  have hG : 0 < gr ⬝ᵥ gr := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (gr i)))
    (Ne.symm (fun h0 => hg (dotProduct_self_eq_zero.1 h0)))
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  set G := gr ⬝ᵥ gr
  set s := Real.sqrt G
  have hs : s ^ 2 = G := Real.sq_sqrt hG.le
  have hs0 : 0 < s := Real.sqrt_pos.2 hG
  have : -(δ / s) * (-(δ / s) * G) = δ ^ 2 := by
    rw [← hs]
    field_simp
  rw [this, Real.sqrt_sq hδ]

/-- HM, p. 828: with `α = (w^{NR} − w^{SD})ᵀ(w^{NR} − w^{SD}) ≠ 0`, the dogleg point
`w^{SD} + λ(w^{NR} − w^{SD})` has squared length `δ²` exactly when
`0 = λ² + λ(2/α)(w^{NR} − w^{SD})ᵀw^{SD} + ((w^{SD})ᵀw^{SD} − δ²)/α` (printed with `λˢ` for
`λ²`). -/
theorem dogleg_quadratic {wSD wNR : Fin n → ℝ} (hα : (wNR - wSD) ⬝ᵥ (wNR - wSD) ≠ 0)
    (δ lam : ℝ) :
    (wSD + lam • (wNR - wSD)) ⬝ᵥ (wSD + lam • (wNR - wSD)) = δ ^ 2 ↔
      0 = lam ^ 2 + lam * (2 / ((wNR - wSD) ⬝ᵥ (wNR - wSD))) * ((wNR - wSD) ⬝ᵥ wSD) +
        (wSD ⬝ᵥ wSD - δ ^ 2) / ((wNR - wSD) ⬝ᵥ (wNR - wSD)) := by
  set d := wNR - wSD
  have hexp : (wSD + lam • d) ⬝ᵥ (wSD + lam • d) =
      wSD ⬝ᵥ wSD + 2 * lam * (d ⬝ᵥ wSD) + lam ^ 2 * (d ⬝ᵥ d) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm wSD d]
    ring
  rw [hexp]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    field_simp at h
    linarith

/-- HM, p. 828: if the steepest-descent point is inside the trust region
(`(w^{SD})ᵀw^{SD} ≤ δ²`) and the Newton point outside (`δ² ≤ (w^{NR})ᵀw^{NR}`), the dogleg
quadratic has a root `λ ∈ [0, 1]`. -/
theorem dogleg_root_exists {wSD wNR : Fin n → ℝ} {δ : ℝ} (hin : wSD ⬝ᵥ wSD ≤ δ ^ 2)
    (hout : δ ^ 2 ≤ wNR ⬝ᵥ wNR) :
    ∃ lam ∈ Set.Icc (0 : ℝ) 1,
      (wSD + lam • (wNR - wSD)) ⬝ᵥ (wSD + lam • (wNR - wSD)) = δ ^ 2 := by
  set p : ℝ → ℝ := fun lam => (wSD + lam • (wNR - wSD)) ⬝ᵥ (wSD + lam • (wNR - wSD))
  have hp : Continuous p := by
    simp only [p, dotProduct]
    fun_prop
  have h0 : p 0 = wSD ⬝ᵥ wSD := by simp [p]
  have h1 : p 1 = wNR ⬝ᵥ wNR := by simp [p]
  obtain ⟨lam, hlam, hval⟩ := intermediate_value_Icc (zero_le_one' ℝ) hp.continuousOn
    (show δ ^ 2 ∈ Set.Icc (p 0) (p 1) by rw [h0, h1]; exact ⟨hin, hout⟩)
  exact ⟨lam, hlam, hval⟩

/-- HM, p. 828: when `w^{SD}` lies strictly inside the trust region, the dogleg quadratic has at
most one nonnegative root ("the positive root"): its constant term is negative. -/
theorem dogleg_root_unique {B C l1 l2 : ℝ} (hC : C < 0) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2)
    (e1 : l1 ^ 2 + l1 * B + C = 0) (e2 : l2 ^ 2 + l2 * B + C = 0) : l1 = l2 := by
  by_contra hne
  have hsum : l1 + l2 + B = 0 := by
    have : (l1 - l2) * (l1 + l2 + B) = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have hprod : l1 * l2 = C := by
    have hB : B = -(l1 + l2) := by linarith
    rw [hB] at e1
    linarith
  nlinarith [mul_nonneg h1 h2]

/-- HM, p. 828 (Dennis and Schnabel 1983, Lemma 6.4.2): with `Jw^{NR} = −F`,
`w^{SD} = −mu∇g`, `∇g = JᵀF` and `mu` the Cauchy step, `(w^{SD})ᵀ(w^{NR} − w^{SD}) ≥ 0`, so the
squared length of `w^{SD} + λ(w^{NR} − w^{SD})` is nondecreasing in `λ ≥ 0`: the dogleg path
leaves the trust region at most once. -/
theorem dogleg_norm_monotone (J : Matrix (Fin n) (Fin n) ℝ) (F wNR : Fin n → ℝ)
    (hNR : J *ᵥ wNR = -F) :
    let gr := Jᵀ *ᵥ F
    let wSD := -((gr ⬝ᵥ gr) / ((J *ᵥ gr) ⬝ᵥ (J *ᵥ gr))) • gr
    0 ≤ wSD ⬝ᵥ (wNR - wSD) ∧
      ∀ l1 l2 : ℝ, 0 ≤ l1 → l1 ≤ l2 →
        (wSD + l1 • (wNR - wSD)) ⬝ᵥ (wSD + l1 • (wNR - wSD)) ≤
          (wSD + l2 • (wNR - wSD)) ⬝ᵥ (wSD + l2 • (wNR - wSD)) := by
  intro gr wSD
  set u := J *ᵥ gr
  set G := gr ⬝ᵥ gr
  set H := u ⬝ᵥ u
  set mu := G / H
  have hG0 : 0 ≤ G := Finset.sum_nonneg (fun i _ => mul_self_nonneg (gr i))
  have hH0 : 0 ≤ H := Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))
  have hFu : F ⬝ᵥ u = G := by
    simp only [u, G]
    rw [dotProduct_mulVec, show F ᵥ* J = gr from (mulVec_transpose J F).symm]
  have hgNR : gr ⬝ᵥ wNR = -(F ⬝ᵥ F) := by
    simp only [gr, mulVec_transpose, ← dotProduct_mulVec, hNR, dotProduct_neg]
  have hcs : G ^ 2 ≤ (F ⬝ᵥ F) * H := by
    rw [← hFu]; exact tr_cauchy_schwarz F u
  have hkey : 0 ≤ wSD ⬝ᵥ (wNR - wSD) := by
    have hexp : wSD ⬝ᵥ (wNR - wSD) = mu * (F ⬝ᵥ F) - mu ^ 2 * G := by
      simp only [wSD, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hgNR]
      simp only [mu, G, H, u]
      ring
    rw [hexp]
    rcases hH0.eq_or_lt with hH | hH
    · simp [mu, ← hH]
    · have hmu : mu * (F ⬝ᵥ F) - mu ^ 2 * G = G / H ^ 2 * ((F ⬝ᵥ F) * H - G ^ 2) := by
        simp only [mu]
        field_simp
      rw [hmu]
      exact mul_nonneg (div_nonneg hG0 (sq_nonneg _)) (by linarith)
  refine ⟨hkey, fun l1 l2 hl1 hl12 => ?_⟩
  set d := wNR - wSD
  have hexp : ∀ l : ℝ, (wSD + l • d) ⬝ᵥ (wSD + l • d) =
      wSD ⬝ᵥ wSD + 2 * l * (wSD ⬝ᵥ d) + l ^ 2 * (d ⬝ᵥ d) := by
    intro l
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm d wSD]
    ring
  rw [hexp, hexp]
  have hdd : 0 ≤ d ⬝ᵥ d := Finset.sum_nonneg (fun i _ => mul_self_nonneg (d i))
  nlinarith [mul_nonneg (sub_nonneg.2 hl12) hkey, mul_nonneg (sub_nonneg.2 hl12) hdd,
    mul_nonneg (mul_nonneg (sub_nonneg.2 hl12) hdd) hl1]

end HM.NonlinearEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Golden-section search

HM, §15.4.1, pp. 829–831, Algorithm 15.4.1. The maximiser of a single-peaked `f` on `[A, D]` is
bracketed with interior points `B = pA + (1 − p)D` and `C = (1 − p)A + pD`.

* (15.23)–(15.26): `p = (√5 − 1)/2 = φ⁻¹` is the unique `p ∈ (0, 1)` with `(1 − p)/p = p`
  (`eq_15_26`, `eq_15_25_unique`, `gss_p_eq_inv_goldenRatio`); with it `AC = BD`, `AB = CD`
  (`eq_15_23`) and each subinterval is a scaled copy of `[A, D]` whose golden points include the
  retained old point (`gss_self_similar`).
* Algorithm 15.4.1, Step 2 (`gssStep`): the update formulas `B = pC + (1 − p)A` and
  `C = pB + (1 − p)D`, read with the step's sequential replacements, reproduce the golden points
  of the new interval (`algorithm_15_4_1_golden`); the interval shrinks by the factor `p`
  (`algorithm_15_4_1_length`); for a single-peaked `f` the interval keeps the maximiser
  (`algorithm_15_4_1_bracket`), the endpoints converge to it (`algorithm_15_4_1_converges`) and
  the Step 3 test is met after finitely many steps (`algorithm_15_4_1_terminates`).
-/

namespace HM.NonlinearEquations

open Filter Topology

/-- HM, (15.26), p. 831: `p = (√5 − 1)/2`. -/
noncomputable def gssP : ℝ := (Real.sqrt 5 - 1) / 2

/-- HM, (15.26), p. 831: `p² = 1 − p`, `0 < p < 1`, and so `(1 − p)/p = p` (15.25). -/
theorem eq_15_26 : gssP ^ 2 = 1 - gssP ∧ 0 < gssP ∧ gssP < 1 ∧ (1 - gssP) / gssP = gssP := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : 2 < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : gssP ^ 2 = 1 - gssP := by
    unfold gssP
    nlinarith
  have hpos : 0 < gssP := by unfold gssP; linarith
  refine ⟨hsq, hpos, by unfold gssP; linarith, ?_⟩
  rw [div_eq_iff hpos.ne', ← hsq, sq]

/-- HM, (15.25)–(15.26), p. 830: `p = (√5 − 1)/2` is the only `p ∈ (0, 1)` solving (15.25). -/
theorem eq_15_25_unique {p : ℝ} (hp0 : 0 < p) (h : (1 - p) / p = p) : p = gssP := by
  obtain ⟨hsq, hpos, _, _⟩ := eq_15_26
  have hp : p ^ 2 = 1 - p := by
    rw [div_eq_iff hp0.ne'] at h; nlinarith
  have : (p - gssP) * (p + gssP + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · linarith

/-- HM, p. 831: `p` is the inverse of the golden ratio `φ = (1 + √5)/2`. -/
theorem gss_p_eq_inv_goldenRatio : gssP = Real.goldenRatio⁻¹ := by
  rw [Real.inv_goldenRatio]
  unfold gssP
  ring

/-- HM, (15.23)–(15.24), p. 829–830: with `B = pA + (1 − p)D` and `C = (1 − p)A + pD`, `p` the
fraction `AC/AD` (15.24a), the two candidate intervals have the same length, `AC = BD`, hence
`AB = CD`. -/
theorem eq_15_23 (A D : ℝ) :
    let B := gssP * A + (1 - gssP) * D
    let C := (1 - gssP) * A + gssP * D
    C - A = gssP * (D - A) ∧ C - A = D - B ∧ B - A = D - C := by
  intro B C
  refine ⟨by simp only [C]; ring, by simp only [B, C]; ring, by simp only [B, C]; ring⟩

/-- HM, p. 830: self-similarity. If the next interval is `[A, C]`, the old `B` is its right
golden point `(1 − p)A + pC`; if it is `[B, D]`, the old `C` is its left golden point
`pB + (1 − p)D`. -/
theorem gss_self_similar (A D : ℝ) :
    let B := gssP * A + (1 - gssP) * D
    let C := (1 - gssP) * A + gssP * D
    B = (1 - gssP) * A + gssP * C ∧ C = gssP * B + (1 - gssP) * D := by
  intro B C
  obtain ⟨hsq, _, _, _⟩ := eq_15_26
  constructor
  · simp only [B, C]
    linear_combination (A - D) * hsq
  · simp only [B, C]
    linear_combination (D - A) * hsq

/-- HM, Algorithm 15.4.1, p. 831: the state `[A, D]` with interior points `B`, `C`. -/
structure GSSBracket where
  /-- left end -/
  A : ℝ
  /-- left interior point -/
  B : ℝ
  /-- right interior point -/
  C : ℝ
  /-- right end -/
  D : ℝ

/-- HM, Algorithm 15.4.1, p. 831: the golden configuration `B = pA + (1 − p)D`,
`C = (1 − p)A + pD`, `A < D`. -/
def GSSBracket.IsGolden (q : GSSBracket) : Prop :=
  q.B = gssP * q.A + (1 - gssP) * q.D ∧ q.C = (1 - gssP) * q.A + gssP * q.D ∧ q.A < q.D

/-- HM, Algorithm 15.4.1, Step 2, p. 831: if `f(B) > f(C)`, replace `D` by `C`, `C` by `B` and
find the new `B = pC + (1 − p)A` (with the new `C`); otherwise replace `A` by `B`, `B` by `C`
and find the new `C = pB + (1 − p)D` (with the new `B`). -/
noncomputable def gssStep (f : ℝ → ℝ) (q : GSSBracket) : GSSBracket :=
  if f q.C < f q.B then ⟨q.A, gssP * q.B + (1 - gssP) * q.A, q.B, q.C⟩
  else ⟨q.B, q.C, gssP * q.C + (1 - gssP) * q.D, q.D⟩

/-- HM, Algorithm 15.4.1, p. 831: Step 2 keeps the golden configuration and shrinks the interval
by the factor `p`. -/
theorem algorithm_15_4_1_golden (f : ℝ → ℝ) {q : GSSBracket} (hq : q.IsGolden) :
    (gssStep f q).IsGolden ∧ (gssStep f q).D - (gssStep f q).A = gssP * (q.D - q.A) := by
  obtain ⟨hsq, hp0, hp1, _⟩ := eq_15_26
  obtain ⟨hB, hC, hAD⟩ := hq
  unfold gssStep
  split_ifs
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only; rw [hB, hC]; ring
    · simp only; rw [hB, hC]; linear_combination (q.A - q.D) * hsq
    · simp only; rw [hC]; nlinarith
    · simp only; rw [hC]; ring
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only; rw [hB, hC]; linear_combination (q.D - q.A) * hsq
    · simp only; rw [hB, hC]; ring
    · simp only; rw [hB]; nlinarith
    · simp only; rw [hB]; ring

/-- HM, Algorithm 15.4.1, p. 831: `k` steps of the search. -/
noncomputable def gssIter (f : ℝ → ℝ) (q : GSSBracket) (k : ℕ) : GSSBracket := (gssStep f)^[k] q

/-- HM, Algorithm 15.4.1, p. 831: after `k` steps the configuration is golden and
`D_k − A_k = pᵏ(D − A)`. -/
theorem algorithm_15_4_1_length (f : ℝ → ℝ) {q : GSSBracket} (hq : q.IsGolden) (k : ℕ) :
    (gssIter f q k).IsGolden ∧ (gssIter f q k).D - (gssIter f q k).A = gssP ^ k * (q.D - q.A) := by
  induction k with
  | zero => exact ⟨hq, by simp [gssIter]⟩
  | succ k ih =>
    have h := algorithm_15_4_1_golden f ih.1
    simp only [gssIter, Function.iterate_succ_apply'] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [h.2]
    simp only [gssIter] at ih
    rw [ih.2, pow_succ]
    ring

/-- HM, §15.4.1, p. 829: `f` is single peaked on `[lo, hi]` with peak `x*`: strictly increasing
on `[lo, x*]` and strictly decreasing on `[x*, hi]`. -/
def SinglePeaked (f : ℝ → ℝ) (lo hi xs : ℝ) : Prop :=
  StrictMonoOn f (Set.Icc lo xs) ∧ StrictAntiOn f (Set.Icc xs hi)

/-- HM, §15.4.1: a single-peaked function exists on every interval, e.g. `−(x − x*)²`. -/
theorem singlePeaked_instance (lo hi xs : ℝ) : SinglePeaked (fun x => -(x - xs) ^ 2) lo hi xs := by
  constructor
  · intro a ha b hb hab
    simp only
    nlinarith [ha.2, hb.2]
  · intro a ha b hb hab
    simp only
    nlinarith [ha.1, hb.1]

/-- HM, p. 829, Figure 15.6, and Algorithm 15.4.1: for a single-peaked `f` on `[lo, hi]` with
peak `x*`, if `x* ∈ [A, D] ⊆ [lo, hi]` for a golden bracket, the same holds after a step. -/
theorem algorithm_15_4_1_bracket_step {f : ℝ → ℝ} {lo hi xs : ℝ} (hf : SinglePeaked f lo hi xs)
    {q : GSSBracket} (hq : q.IsGolden) (hlo : lo ≤ q.A) (hhi : q.D ≤ hi)
    (hx : xs ∈ Set.Icc q.A q.D) :
    lo ≤ (gssStep f q).A ∧ (gssStep f q).D ≤ hi ∧ xs ∈ Set.Icc (gssStep f q).A (gssStep f q).D := by
  obtain ⟨_, hp0, hp1, _⟩ := eq_15_26
  obtain ⟨hB, hC, hAD⟩ := hq
  have hAB : q.A < q.B := by rw [hB]; nlinarith
  have hBC : q.B < q.C := by
    rw [hB, hC]
    have : gssP > 1 / 2 := by
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
      unfold gssP; linarith
    nlinarith
  have hCD : q.C < q.D := by rw [hC]; nlinarith
  unfold gssStep
  split_ifs with h
  · -- `f(C) < f(B)`: the peak is not beyond `C`
    refine ⟨hlo, by simp only; linarith, ⟨hx.1, ?_⟩⟩
    simp only
    by_contra hlt
    push Not at hlt
    have hBi : q.B ∈ Set.Icc lo xs := ⟨by linarith, by linarith⟩
    have hCi : q.C ∈ Set.Icc lo xs := ⟨by linarith, hlt.le⟩
    exact absurd (hf.1 hBi hCi hBC) (not_lt.2 h.le)
  · -- `f(B) ≤ f(C)`: the peak is not before `B`
    refine ⟨by simp only; linarith, hhi, ⟨?_, hx.2⟩⟩
    simp only
    by_contra hlt
    push Not at hlt
    push Not at h
    have hBi : q.B ∈ Set.Icc xs hi := ⟨hlt.le, by linarith⟩
    have hCi : q.C ∈ Set.Icc xs hi := ⟨by linarith, by linarith⟩
    exact absurd (hf.2 hBi hCi hBC) (not_lt.2 h)

/-- HM, Algorithm 15.4.1, p. 831: started from `[A, D] = [lo, hi]` containing the peak, every
interval of the search contains the maximiser `x*` of a single-peaked `f`. -/
theorem algorithm_15_4_1_bracket {f : ℝ → ℝ} {lo hi xs : ℝ} (hf : SinglePeaked f lo hi xs)
    {q : GSSBracket} (hq : q.IsGolden) (hlo : q.A = lo) (hhi : q.D = hi)
    (hx : xs ∈ Set.Icc lo hi) (k : ℕ) :
    xs ∈ Set.Icc (gssIter f q k).A (gssIter f q k).D := by
  have key : ∀ k, lo ≤ (gssIter f q k).A ∧ (gssIter f q k).D ≤ hi ∧
      xs ∈ Set.Icc (gssIter f q k).A (gssIter f q k).D := by
    intro k
    induction k with
    | zero => exact ⟨hlo.ge, hhi.le, by simpa [gssIter, hlo, hhi] using hx⟩
    | succ k ih =>
      have h := algorithm_15_4_1_bracket_step hf (algorithm_15_4_1_length f hq k).1 ih.1 ih.2.1
        ih.2.2
      simpa only [gssIter, Function.iterate_succ_apply'] using h
  exact (key k).2.2

/-- HM, Algorithm 15.4.1, p. 831: the endpoints `A_k`, `D_k` converge to the maximiser `x*`. -/
theorem algorithm_15_4_1_converges {f : ℝ → ℝ} {lo hi xs : ℝ} (hf : SinglePeaked f lo hi xs)
    {q : GSSBracket} (hq : q.IsGolden) (hlo : q.A = lo) (hhi : q.D = hi)
    (hx : xs ∈ Set.Icc lo hi) :
    Tendsto (fun k => (gssIter f q k).A) atTop (𝓝 xs) ∧
      Tendsto (fun k => (gssIter f q k).D) atTop (𝓝 xs) := by
  obtain ⟨_, hp0, hp1, _⟩ := eq_15_26
  have hlen : Tendsto (fun k => gssP ^ k * (q.D - q.A)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1).mul_const (q.D - q.A)
  have hb := algorithm_15_4_1_bracket hf hq hlo hhi hx
  have hL := fun k => (algorithm_15_4_1_length f hq k).2
  constructor
  · have h1 : Tendsto (fun k => xs - gssP ^ k * (q.D - q.A)) atTop (𝓝 xs) := by
      simpa using tendsto_const_nhds.sub hlen
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun k => ?_)
      (fun k => (hb k).1)
    have := (hb k).2; have := hL k; simp only; linarith
  · have h1 : Tendsto (fun k => xs + gssP ^ k * (q.D - q.A)) atTop (𝓝 xs) := by
      simpa using tendsto_const_nhds.add hlen
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun k => (hb k).2)
      (fun k => ?_)
    have := (hb k).1; have := hL k; simp only; linarith

/-- HM, Algorithm 15.4.1, Step 3, p. 831: for every `ε > 0` the test
`|D − A| < ε max{1, |B| + |C|}` is met after finitely many steps. -/
theorem algorithm_15_4_1_terminates (f : ℝ → ℝ) {q : GSSBracket} (hq : q.IsGolden) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k, |(gssIter f q k).D - (gssIter f q k).A| <
      ε * max 1 (|(gssIter f q k).B| + |(gssIter f q k).C|) := by
  obtain ⟨_, hp0, hp1, _⟩ := eq_15_26
  have hAD : 0 < q.D - q.A := sub_pos.2 hq.2.2
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hAD) hp1
  refine ⟨k, ?_⟩
  rw [(algorithm_15_4_1_length f hq k).2, abs_of_pos (by positivity)]
  calc gssP ^ k * (q.D - q.A) < ε / (q.D - q.A) * (q.D - q.A) :=
        mul_lt_mul_of_pos_right hk hAD
    _ = ε * 1 := by field_simp
    _ ≤ ε * max 1 (|(gssIter f q k).B| + |(gssIter f q k).C|) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le

end HM.NonlinearEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Gauss–Newton method

HM, §15.4.2, pp. 831–834, Algorithm 15.4.2. Nonlinear least squares: minimise
`S(γ) = (1/m) ∑ᵢ (yᵢ − f(γ, xᵢ))²` (15.27). Write `F(γ) = (f(γ, xᵢ))ᵢ` with Jacobian `X̄`
(an `m × p` matrix) and residual `ȳ = y − F(γ)`.

* `∇S(γ) = −(2/m)X̄ᵀȳ` (`gn_gradient`), so a minimiser solves the first-order conditions (15.28)
  (`eq_15_28`).
* Any solution `γ̄` of the normal equations `X̄ᵀX̄γ̄ = X̄ᵀȳ` minimises the linearised problem
  (`gn_normal_equations_min`); with full column rank, `X̄ᵀX̄` is invertible and
  `γ̄ = (X̄ᵀX̄)⁻¹X̄ᵀȳ` (`gn_step_exists`).
* Descent: `∇S(γ)ᵀγ̄ = −(2/m)‖X̄γ̄‖² < 0` when `X̄` has full column rank and `X̄ᵀȳ ≠ 0`
  (`gn_descent`), so the backtracking line search of Algorithm 15.4.2, Step 3, ends after
  finitely many trials (`algorithm_15_4_2_step`).

Departures. The book's `ȳ`, `X̄` use `T`, `t` and `m`, `i` interchangeably; the formulas are the
same. The book's justification for Dennis–Schnabel's Theorem 6.3.3 ("the gradient of a polynomial
is continuously differentiable and thus Lipschitz") is wrong on both counts: `f` is not a
polynomial, and a `C¹` (even polynomial) gradient need not be Lipschitz
(`gn_polynomial_gradient_not_lipschitz`: the derivative `4x³` of `x⁴`). The global convergence of
damped Gauss–Newton (Dennis–Schnabel Theorem 6.3.3) is beyond the text and deferred.
-/

namespace HM.NonlinearEquations

open Filter Topology Matrix

variable {m p : ℕ}

/-- HM, (15.27), p. 832: the sum of squares `S(γ) = (1/m) ∑ᵢ (yᵢ − Fᵢ(γ))²`. -/
noncomputable def gnS (F : (Fin p → ℝ) → Fin m → ℝ) (y : Fin m → ℝ) (γ : Fin p → ℝ) : ℝ :=
  (1 / m) * ∑ i, (y i - F γ i) ^ 2

/-- HM, p. 833: if `F` has Jacobian matrix `X̄` at `γ`, then `S` is differentiable at `γ` with
gradient `∇S(γ) = −(2/m)X̄ᵀȳ`, `ȳ = y − F(γ)`. -/
theorem gn_gradient {F : (Fin p → ℝ) → Fin m → ℝ} {F' : (Fin p → ℝ) →L[ℝ] Fin m → ℝ}
    {X : Matrix (Fin m) (Fin p) ℝ} {γ : Fin p → ℝ} (hF : HasFDerivAt F F' γ)
    (hX : ∀ v, F' v = X *ᵥ v) (y : Fin m → ℝ) :
    ∃ S' : (Fin p → ℝ) →L[ℝ] ℝ, HasFDerivAt (gnS F y) S' γ ∧
      ∀ v, S' v = ((-(2 / (m : ℝ))) • (Xᵀ *ᵥ (y - F γ))) ⬝ᵥ v := by
  have hi : ∀ i, HasFDerivAt (fun g => y i - F g i) (-((ContinuousLinearMap.proj i).comp F')) γ :=
    fun i => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).hasFDerivAt.comp
      γ hF).const_sub (y i)
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hi i).pow 2)).const_mul
    (1 / (m : ℝ))
  refine ⟨_, hsum, fun v => ?_⟩
  rw [smul_dotProduct, mulVec_transpose, ← dotProduct_mulVec, ← hX v]
  simp only [_root_.smul_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, _root_.neg_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct,
    Finset.mul_sum, Pi.sub_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  ring

/-- HM, (15.28), p. 832: at a (local) minimiser `γ*` of `S` the first-order conditions hold:
`X̄ᵀȳ = 0`, i.e. `−(2/m) ∑ᵢ (yᵢ − f(γ*, xᵢ)) ∂f(γ*, xᵢ)/∂γⱼ = 0` for every `j`. -/
theorem eq_15_28 {F : (Fin p → ℝ) → Fin m → ℝ} {F' : (Fin p → ℝ) →L[ℝ] Fin m → ℝ}
    {X : Matrix (Fin m) (Fin p) ℝ} {γ : Fin p → ℝ} (hF : HasFDerivAt F F' γ)
    (hX : ∀ v, F' v = X *ᵥ v) (y : Fin m → ℝ) (hmin : IsLocalMin (gnS F y) γ) :
    (-(2 / (m : ℝ))) • (Xᵀ *ᵥ (y - F γ)) = 0 := by
  obtain ⟨S', hS, hS'⟩ := gn_gradient hF hX y
  have h0 := hmin.hasFDerivAt_eq_zero hS
  funext j
  have := hS' (Pi.single j 1)
  rw [h0, _root_.zero_apply, dotProduct_single, mul_one] at this
  exact this.symm

/-- HM, p. 832: any solution `γ̄` of the normal equations `X̄ᵀX̄γ̄ = X̄ᵀȳ` minimises the linear
least-squares problem `‖ȳ − X̄γ‖²`. -/
theorem gn_normal_equations_min (X : Matrix (Fin m) (Fin p) ℝ) (ybar : Fin m → ℝ)
    {gbar : Fin p → ℝ} (hn : (Xᵀ * X) *ᵥ gbar = Xᵀ *ᵥ ybar) (g : Fin p → ℝ) :
    (ybar - X *ᵥ gbar) ⬝ᵥ (ybar - X *ᵥ gbar) ≤ (ybar - X *ᵥ g) ⬝ᵥ (ybar - X *ᵥ g) := by
  set r := ybar - X *ᵥ gbar
  set u := X *ᵥ (gbar - g)
  have hsplit : ybar - X *ᵥ g = r + u := by
    simp only [r, u, mulVec_sub]; abel
  have hXr : Xᵀ *ᵥ r = 0 := by
    simp only [r]; rw [mulVec_sub, mulVec_mulVec, hn, sub_self]
  have horth : r ⬝ᵥ u = 0 := by
    change r ⬝ᵥ (X *ᵥ (gbar - g)) = 0
    rw [dotProduct_mulVec, ← mulVec_transpose, hXr, zero_dotProduct]
  rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, horth, dotProduct_comm u r, horth]
  have : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))
  linarith

/-- HM, p. 832: with full column rank (`X̄γ = 0 ⇒ γ = 0`), `X̄ᵀX̄` is invertible and
`γ̄ = (X̄ᵀX̄)⁻¹X̄ᵀȳ` solves the normal equations. -/
theorem gn_step_exists {X : Matrix (Fin m) (Fin p) ℝ}
    (hX : Function.Injective (X *ᵥ ·)) (ybar : Fin m → ℝ) :
    IsUnit (Xᵀ * X) ∧ (Xᵀ * X) *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ ybar)) = Xᵀ *ᵥ ybar := by
  have hinj : Function.Injective ((Xᵀ * X) *ᵥ ·) := by
    intro a b hab
    have h0 : (Xᵀ * X) *ᵥ (a - b) = 0 := by
      simp only at hab; rw [mulVec_sub, hab, sub_self]
    have h1 : (X *ᵥ (a - b)) ⬝ᵥ (X *ᵥ (a - b)) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h0, zero_dotProduct]
    have h2 : X *ᵥ (a - b) = 0 := dotProduct_self_eq_zero.1 h1
    have h3 : a - b = 0 := hX (by simp only; rw [h2, mulVec_zero])
    exact sub_eq_zero.1 h3
  have hu : IsUnit (Xᵀ * X) := mulVec_injective_iff_isUnit.1 hinj
  refine ⟨hu, ?_⟩
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu), one_mulVec]

/-- HM, p. 833: the Gauss–Newton step is a descent direction. If `X̄ᵀX̄γ̄ = X̄ᵀȳ`, then
`∇S(γ)ᵀγ̄ = −(2/m)‖X̄γ̄‖²`, which is negative when `X̄` has full column rank and
`z = X̄ᵀȳ ≠ 0` (and `m > 0`). -/
theorem gn_descent {X : Matrix (Fin m) (Fin p) ℝ} (hX : Function.Injective (X *ᵥ ·))
    (hm : 0 < m) {gbar : Fin p → ℝ} {yb : Fin m → ℝ}
    (hn : (Xᵀ * X) *ᵥ gbar = Xᵀ *ᵥ yb) (hz : Xᵀ *ᵥ yb ≠ 0) :
    ((-(2 / (m : ℝ))) • (Xᵀ *ᵥ yb)) ⬝ᵥ gbar = -(2 / (m : ℝ)) * ((X *ᵥ gbar) ⬝ᵥ (X *ᵥ gbar)) ∧
      ((-(2 / (m : ℝ))) • (Xᵀ *ᵥ yb)) ⬝ᵥ gbar < 0 := by
  have hval : ((-(2 / (m : ℝ))) • (Xᵀ *ᵥ yb)) ⬝ᵥ gbar =
      -(2 / (m : ℝ)) * ((X *ᵥ gbar) ⬝ᵥ (X *ᵥ gbar)) := by
    rw [smul_dotProduct, smul_eq_mul, ← hn, ← mulVec_mulVec, mulVec_transpose,
      ← dotProduct_mulVec, dotProduct_comm]
  refine ⟨hval, ?_⟩
  rw [hval]
  have hg : gbar ≠ 0 := by
    rintro rfl
    rw [mulVec_zero] at hn
    exact hz hn.symm
  have hXg : X *ᵥ gbar ≠ 0 := fun h => hg (hX (by simp only; rw [h, mulVec_zero]))
  have hpos : 0 < (X *ᵥ gbar) ⬝ᵥ (X *ᵥ gbar) :=
    lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg _))
      (Ne.symm (fun h0 => hXg (dotProduct_self_eq_zero.1 h0)))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : 0 < 2 / (m : ℝ) := by positivity
  nlinarith

/-- HM, Algorithm 15.4.2, Step 3, p. 834: if `F` has Jacobian `X̄` at `γ`, `X̄` has full column
rank, `X̄ᵀȳ ≠ 0`, and `γ̄` solves the normal equations, then for `α < 1` the backtracking line
search (`λ₀ = 1`, `λ_{k+1} ∈ [0.1λ_k, 0.5λ_k]`) along `γ̄` finds a step satisfying (15.19)
after finitely many trials. -/
theorem algorithm_15_4_2_step {F : (Fin p → ℝ) → Fin m → ℝ} {F' : (Fin p → ℝ) →L[ℝ] Fin m → ℝ}
    {X : Matrix (Fin m) (Fin p) ℝ} {γ : Fin p → ℝ} (hF : HasFDerivAt F F' γ)
    (hX : ∀ v, F' v = X *ᵥ v) (y : Fin m → ℝ) (hinj : Function.Injective (X *ᵥ ·))
    (hm : 0 < m) {gbar : Fin p → ℝ} (hn : (Xᵀ * X) *ᵥ gbar = Xᵀ *ᵥ (y - F γ))
    (hz : Xᵀ *ᵥ (y - F γ) ≠ 0) {α : ℝ} (hα : α < 1) {lam : ℕ → ℝ} (h0 : lam 0 = 1)
    (hstep : ∀ k, lam k / 10 ≤ lam (k + 1) ∧ lam (k + 1) ≤ lam k / 2) :
    ∃ k, gnS F y (γ + lam k • gbar) ≤
      gnS F y γ + α * lam k * (((-(2 / (m : ℝ))) • (Xᵀ *ᵥ (y - F γ))) ⬝ᵥ gbar) := by
  obtain ⟨S', hS, hS'⟩ := gn_gradient hF hX y
  have hline : HasDerivAt (fun t : ℝ => γ + t • gbar) gbar 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const gbar).const_add γ
  have hS0 : HasFDerivAt (gnS F y) S' (γ + (0 : ℝ) • gbar) := by simpa using hS
  have hh := hS0.comp_hasDerivAt (0 : ℝ) hline
  rw [hS' gbar] at hh
  have hd := (gn_descent hinj hm hn hz).2
  have := algorithm_15_3_3_terminates hh hd hα h0 hstep
  simpa using this

/-- HM, p. 833, correction: a polynomial's gradient is `C¹` but need not be Lipschitz: the
derivative `4x³` of `x⁴` is not Lipschitz on `ℝ`. -/
theorem gn_polynomial_gradient_not_lipschitz :
    ¬ ∃ K : ℝ, ∀ x y : ℝ, |4 * x ^ 3 - 4 * y ^ 3| ≤ K * |x - y| := by
  rintro ⟨K, hK⟩
  have h := hK (|K| + 1) 0
  have hp : 0 < |K| + 1 := by positivity
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    abs_of_pos hp] at h
  rw [abs_of_pos (by positivity)] at h
  have hK' : K ≤ |K| := le_abs_self K
  nlinarith [abs_nonneg K, mul_pos hp hp]

end HM.NonlinearEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Newton's method for minimisation and the BFGS update

HM, §15.4.3, pp. 835–838, Algorithm 15.4.3.

* Newton's method (15.29): with the quadratic model `f̂(x⁰ + h) = f(x⁰) + ∇fᵀh + ½hᵀHh`
  (`qnModel`), the step `Hh = −∇f` satisfies `f̂(x¹) − f(x⁰) = −½hᵀHh` (`eq_15_29_decrease`),
  which is negative for positive definite `H` and `∇f ≠ 0` (a descent direction), and then `h`
  is the unique minimiser of the model (`eq_15_29_min`). Footnote 19: the iterations are
  Newton–Raphson on `∇f = 0`, so Theorem 15.3.1 gives local quadratic convergence
  (`eq_15_29_converges`).
* Second-order conditions (p. 835, corrected): with `f′(x*) = 0`, `f″ ≥ 0` on a neighbourhood
  is *sufficient* for a local minimum (`second_order_sufficient`), but it is not *necessary*:
  `f(x, y) = (y − x²)²` has a global minimum at `0` while `∂²f/∂x²(0, t) = −4t < 0` for
  every `t > 0` (`second_order_nbhd_not_necessary`).
* BFGS (15.30d) (`bfgsUpdate`): the secant condition `H_{k+1}w_k = z_k` (`bfgs_secant`),
  symmetry (`bfgs_symmetric`), and positive definiteness is preserved when `z_kᵀw_k > 0`
  (`bfgs_posDef`).
* (15.31) (`bfgsInvUpdate`) is the inverse of (15.30d) when `A_k = H_k⁻¹` (`eq_15_31`).

Departures. (1) "The second-order conditions for a local minimum require the Hessian matrix to be
positive semidefinite in a neighborhood of `x*`": the necessary condition is positive
semidefiniteness at `x*`; on a neighbourhood it is sufficient, not necessary (above).
(2) (15.31) prints `(zₖAₖzₖ)` and `(Azₖ)ᵀ` for `zₖᵀAₖzₖ` and `(Aₖzₖ)ᵀ`. (3) Algorithm 15.4.3,
Step 5: "(15.30d) or (15.31) to obtain `A_{k+1}` or `H_{k+1}`, respectively" has the order
reversed: (15.30d) gives `H_{k+1}` and (15.31) gives `A_{k+1}`. (4) "Theorem 9.51" of Dennis and
Schnabel is Theorem 9.5.1. Not formalised: Theorem 15.4.1 (local superlinear convergence of BFGS,
Dennis–Schnabel Theorems 9.1.2 and 9.3.1) and Powell's global convergence theorem, beyond the
text and deferred.
-/

namespace HM.NonlinearEquations

open Filter Topology Matrix

variable {n : ℕ}

/-- HM, p. 835: the quadratic model `f̂(x⁰ + h) = f(x⁰) + ∇f(x⁰)ᵀh + ½hᵀH(x⁰)h`. -/
noncomputable def qnModel (f0 : ℝ) (g : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (h : Fin n → ℝ) : ℝ :=
  f0 + g ⬝ᵥ h + (1 / 2) * (h ⬝ᵥ (H *ᵥ h))

/-- For symmetric `H`, `(Ha)ᵀb = aᵀ(Hb)`. -/
theorem qn_dot_sym {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) (a b : Fin n → ℝ) :
    (H *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (H *ᵥ b) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hH]

/-- HM, p. 835: the Newton step `H(x⁰)h = −∇f(x⁰)` gives `f̂(x¹) − f(x⁰) = −½hᵀH(x⁰)h`. -/
theorem eq_15_29_decrease (f0 : ℝ) {g h : Fin n → ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hN : H *ᵥ h = -g) : qnModel f0 g H h - f0 = -(1 / 2) * (h ⬝ᵥ (H *ᵥ h)) := by
  have hg : g = -(H *ᵥ h) := by rw [hN, neg_neg]
  rw [qnModel, hg, neg_dotProduct, dotProduct_comm (H *ᵥ h) h]
  ring

/-- HM, (15.29), p. 835: for symmetric positive definite `H`, the Newton step `Hh = −∇f` is the
unique minimiser of the quadratic model, and the model decreases strictly unless `∇f = 0`. -/
theorem eq_15_29_min (f0 : ℝ) {g h : Fin n → ℝ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H)
    (hpd : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ (H *ᵥ v)) (hN : H *ᵥ h = -g) :
    (∀ k, k ≠ h → qnModel f0 g H h < qnModel f0 g H k) ∧ (g ≠ 0 → qnModel f0 g H h < f0) := by
  have hg : g = -(H *ᵥ h) := by rw [hN, neg_neg]
  constructor
  · intro k hk
    have hdiff : qnModel f0 g H k - qnModel f0 g H h = (1 / 2) * ((k - h) ⬝ᵥ (H *ᵥ (k - h))) := by
      simp only [qnModel, hg, mulVec_sub, dotProduct_sub, sub_dotProduct, neg_dotProduct]
      rw [qn_dot_sym hH h k, dotProduct_comm (H *ᵥ h) h]
      have hs : k ⬝ᵥ (H *ᵥ h) = h ⬝ᵥ (H *ᵥ k) := by rw [dotProduct_comm, qn_dot_sym hH]
      rw [hs]
      ring
    have := hpd (k - h) (sub_ne_zero.2 hk)
    linarith
  · intro hg0
    have hh : h ≠ 0 := by
      rintro rfl
      rw [mulVec_zero] at hN
      exact hg0 (neg_eq_zero.1 hN.symm)
    have := eq_15_29_decrease f0 hN
    have := hpd h hh
    linarith

/-- HM, (15.29) and footnote 19, p. 835: Newton's method for minimisation is Newton–Raphson on
the first-order conditions `∇f(x) = 0`; with the Hessian `H` Lipschitz on `N(x*, r)` and
`H(x*)` invertible, Theorem 15.3.1 gives local quadratic convergence. -/
theorem eq_15_29_converges {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {grad : E → E} {H : E → E →L[ℝ] E} {xs : E} {r β γ : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hgrad : ∀ x ∈ Metric.ball xs r, HasFDerivAt grad (H x) x) (hfoc : grad xs = 0)
    (hinv : (H xs).IsInvertible) (hβn : ‖(H xs).inverse‖ ≤ β)
    (hL : ∀ x ∈ Metric.ball xs r, ∀ y ∈ Metric.ball xs r, ‖H x - H y‖ ≤ γ * ‖x - y‖) :
    ∃ ε > 0, ∀ x0 ∈ Metric.ball xs ε,
      (∀ s, ‖newtonSeq grad H x0 (s + 1) - xs‖ ≤ β * γ * ‖newtonSeq grad H x0 s - xs‖ ^ 2) ∧
      Tendsto (newtonSeq grad H x0) atTop (𝓝 xs) := by
  obtain ⟨ε, hε, h⟩ := theorem_15_3_1 hr hβ hγ hgrad hfoc hinv hβn hL
  exact ⟨ε, hε, fun x0 hx0 => ⟨(h x0 hx0).2.1, (h x0 hx0).2.2⟩⟩

/-- HM, p. 835, corrected: with `f′(x*) = 0` and `f″ ≥ 0` on a neighbourhood `(x* − r, x* + r)`,
`x*` is a local minimum (positive semidefiniteness on a neighbourhood is sufficient). -/
theorem second_order_sufficient {f f' f'' : ℝ → ℝ} {xs r : ℝ} (hr : 0 < r)
    (hf : ∀ x ∈ Set.Ioo (xs - r) (xs + r), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Ioo (xs - r) (xs + r), HasDerivAt f' (f'' x) x)
    (hpsd : ∀ x ∈ Set.Ioo (xs - r) (xs + r), 0 ≤ f'' x) (hfoc : f' xs = 0) :
    IsLocalMin f xs := by
  set I := Set.Ioo (xs - r) (xs + r)
  have hxs : xs ∈ I := ⟨by linarith, by linarith⟩
  have hmono' : MonotoneOn f' I := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun x hx => (hf' x hx).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]; exact fun x hx => (hf' x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]; intro x hx; rw [(hf' x hx).deriv]; exact hpsd x hx
  refine Filter.mem_of_superset (Ioo_mem_nhds (by linarith : xs - r < xs)
    (by linarith : xs < xs + r)) (fun x hx => ?_)
  rcases le_total xs x with hle | hle
  · -- on `[x*, x]`, `f′ ≥ f′(x*) = 0`
    have hmono : MonotoneOn f (Set.Icc xs x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · exact fun t ht => (hf t ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩).continuousAt
          |>.continuousWithinAt
      · rw [interior_Icc]
        exact fun t ht => (hf t ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        have htI : t ∈ I := ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩
        rw [(hf t htI).deriv, ← hfoc]
        exact hmono' hxs htI ht.1.le
    exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  · -- on `[x, x*]`, `f′ ≤ f′(x*) = 0`
    have hanti : AntitoneOn f (Set.Icc x xs) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · exact fun t ht => (hf t ⟨by linarith [ht.1, hx.1], by linarith [ht.2]⟩).continuousAt
          |>.continuousWithinAt
      · rw [interior_Icc]
        exact fun t ht => (hf t ⟨by linarith [ht.1, hx.1], by linarith [ht.2]⟩).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        have htI : t ∈ I := ⟨by linarith [ht.1, hx.1], by linarith [ht.2]⟩
        rw [(hf t htI).deriv, ← hfoc]
        exact hmono' htI hxs ht.2.le
    exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

/-- HM, p. 835, correction: positive semidefiniteness of the Hessian on a neighbourhood is not
necessary for a minimum. `f(x, y) = (y − x²)²` attains its global minimum `0` at the origin, yet
for every `t > 0` the second derivative of `x ↦ f(x, t)` at `x = 0` is `−4t < 0`, so the Hessian
at `(0, t)` is not positive semidefinite, at points arbitrarily close to the origin. -/
theorem second_order_nbhd_not_necessary :
    (∀ x y : ℝ, (0 - 0 ^ 2 : ℝ) ^ 2 ≤ (y - x ^ 2) ^ 2) ∧
      ∀ t : ℝ, 0 < t →
        HasDerivAt (fun x : ℝ => (t - x ^ 2) ^ 2) 0 0 ∧
        HasDerivAt (fun x : ℝ => -4 * x * (t - x ^ 2)) (-4 * t) 0 ∧
        (∀ x, HasDerivAt (fun x : ℝ => (t - x ^ 2) ^ 2) (-4 * x * (t - x ^ 2)) x) ∧
        -4 * t < 0 := by
  refine ⟨fun x y => by norm_num; positivity, fun t ht => ?_⟩
  have hd : ∀ x, HasDerivAt (fun x : ℝ => (t - x ^ 2) ^ 2) (-4 * x * (t - x ^ 2)) x := by
    intro x
    have := ((hasDerivAt_pow 2 x).const_sub t).pow 2
    convert this using 1
    push_cast
    ring
  refine ⟨by simpa using hd 0, ?_, hd, by linarith⟩
  have h1 := (hasDerivAt_id (0 : ℝ)).const_mul (-4)
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_sub t
  convert h1.mul h2 using 1
  · funext x; simp
  · simp

/-- HM, (15.30d), p. 836: the BFGS update
`H_{k+1} = H_k + z_kz_kᵀ/(z_kᵀw_k) − H_kw_kw_kᵀH_kᵀ/(w_kᵀH_kw_k)`. -/
noncomputable def bfgsUpdate (H : Matrix (Fin n) (Fin n) ℝ) (w z : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  H + (1 / (z ⬝ᵥ w)) • vecMulVec z z - (1 / (w ⬝ᵥ (H *ᵥ w))) • vecMulVec (H *ᵥ w) (H *ᵥ w)

/-- The BFGS update acts by
`H⁺v = Hv + (zᵀv/zᵀw) z − ((Hw)ᵀv/wᵀHw) Hw`. -/
theorem bfgsUpdate_mulVec (H : Matrix (Fin n) (Fin n) ℝ) (w z v : Fin n → ℝ) :
    bfgsUpdate H w z *ᵥ v = H *ᵥ v + ((z ⬝ᵥ v) / (z ⬝ᵥ w)) • z -
      (((H *ᵥ w) ⬝ᵥ v) / (w ⬝ᵥ (H *ᵥ w))) • (H *ᵥ w) := by
  rw [bfgsUpdate, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, broyden_outer_mulVec,
    broyden_outer_mulVec, smul_smul, smul_smul, one_div_mul_eq_div, one_div_mul_eq_div]

/-- HM, (15.30), p. 836: the BFGS update satisfies the secant condition `H_{k+1}w_k = z_k`. -/
theorem bfgs_secant (H : Matrix (Fin n) (Fin n) ℝ) {w z : Fin n → ℝ} (hzw : z ⬝ᵥ w ≠ 0)
    (hwHw : w ⬝ᵥ (H *ᵥ w) ≠ 0) : bfgsUpdate H w z *ᵥ w = z := by
  rw [bfgsUpdate_mulVec, div_self hzw, dotProduct_comm (H *ᵥ w) w, div_self hwHw, one_smul,
    one_smul]
  abel

/-- HM, (15.30d), p. 836: the BFGS update of a symmetric matrix is symmetric. -/
theorem bfgs_symmetric {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) (w z : Fin n → ℝ) :
    (bfgsUpdate H w z)ᵀ = bfgsUpdate H w z := by
  simp only [bfgsUpdate, transpose_sub, transpose_add, transpose_smul, transpose_vecMulVec, hH]

/-- HM, p. 836: the BFGS update preserves positive definiteness: if `H_k` is symmetric positive
definite and `z_kᵀw_k > 0`, then `H_{k+1}` is positive definite. -/
theorem bfgs_posDef {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H)
    (hpd : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ (H *ᵥ v)) {w z : Fin n → ℝ} (hw : w ≠ 0)
    (hzw : 0 < z ⬝ᵥ w) (v : Fin n → ℝ) (hv : v ≠ 0) :
    0 < v ⬝ᵥ (bfgsUpdate H w z *ᵥ v) := by
  have hc : 0 < w ⬝ᵥ (H *ᵥ w) := hpd w hw
  set c := w ⬝ᵥ (H *ᵥ w)
  set b := (H *ᵥ w) ⬝ᵥ v
  set t := b / c
  have hb' : v ⬝ᵥ (H *ᵥ w) = b := by rw [dotProduct_comm]
  have hval : v ⬝ᵥ (bfgsUpdate H w z *ᵥ v) =
      v ⬝ᵥ (H *ᵥ v) - b ^ 2 / c + (z ⬝ᵥ v) ^ 2 / (z ⬝ᵥ w) := by
    rw [bfgsUpdate_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, dotProduct_comm v z, hb']
    ring
  -- `vᵀHv − b²/c = (v − tw)ᵀH(v − tw) ≥ 0`
  have hrest : v ⬝ᵥ (H *ᵥ v) - b ^ 2 / c = (v - t • w) ⬝ᵥ (H *ᵥ (v - t • w)) := by
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    have hwv : w ⬝ᵥ (H *ᵥ v) = b := by rw [← qn_dot_sym hH w v]
    have hcdef : w ⬝ᵥ (H *ᵥ w) = c := rfl
    rw [hb', hwv, hcdef]
    simp only [t]
    field_simp
    ring
  rw [hval, hrest]
  by_cases hvt : v - t • w = 0
  · have hvw : v = t • w := sub_eq_zero.1 hvt
    have ht : t ≠ 0 := by rintro h; rw [h, zero_smul] at hvw; exact hv hvw
    rw [hvt, mulVec_zero, dotProduct_zero, zero_add, hvw, dotProduct_smul, smul_eq_mul]
    have : 0 < (t * (z ⬝ᵥ w)) ^ 2 := by positivity
    positivity
  · have h1 := hpd _ hvt
    have h2 : 0 ≤ (z ⬝ᵥ v) ^ 2 / (z ⬝ᵥ w) := by positivity
    linarith

/-- HM, (15.31), p. 837: the BFGS update of the inverse `A_k = H_k⁻¹`:
`A_{k+1} = A_k + w_kw_kᵀ/(w_kᵀz_k) − (A_kz_k)(A_kz_k)ᵀ/(z_kᵀA_kz_k) + (z_kᵀA_kz_k)u_ku_kᵀ`,
`u_k = w_k/(w_kᵀz_k) − A_kz_k/(z_kᵀA_kz_k)`. -/
noncomputable def bfgsInvUpdate (A : Matrix (Fin n) (Fin n) ℝ) (w z : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A + (1 / (w ⬝ᵥ z)) • vecMulVec w w - (1 / (z ⬝ᵥ (A *ᵥ z))) • vecMulVec (A *ᵥ z) (A *ᵥ z) +
    (z ⬝ᵥ (A *ᵥ z)) • vecMulVec ((1 / (w ⬝ᵥ z)) • w - (1 / (z ⬝ᵥ (A *ᵥ z))) • (A *ᵥ z))
      ((1 / (w ⬝ᵥ z)) • w - (1 / (z ⬝ᵥ (A *ᵥ z))) • (A *ᵥ z))

/-- HM, (15.31), p. 837: if `H_k` is symmetric and invertible with `A_k = H_k⁻¹`, and
`w_kᵀz_k`, `z_kᵀA_kz_k`, `w_kᵀH_kw_k` are nonzero, then (15.31) is the inverse of the BFGS
update (15.30d): `A_{k+1} = H_{k+1}⁻¹`. -/
theorem eq_15_31 {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) (hdet : IsUnit H.det)
    {w z : Fin n → ℝ} (hwz : w ⬝ᵥ z ≠ 0) (hzAz : z ⬝ᵥ (H⁻¹ *ᵥ z) ≠ 0)
    (hwHw : w ⬝ᵥ (H *ᵥ w) ≠ 0) :
    (bfgsUpdate H w z)⁻¹ = bfgsInvUpdate H⁻¹ w z := by
  set A := H⁻¹
  have hA : Aᵀ = A := by simp only [A]; rw [transpose_nonsing_inv, hH]
  have hHA : ∀ v, H *ᵥ (A *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, mul_nonsing_inv H hdet, one_mulVec]
  refine inv_eq_right_inv ?_
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, one_mulVec, ← mulVec_mulVec]
  set a := w ⬝ᵥ z
  set b := z ⬝ᵥ (A *ᵥ z)
  set c := w ⬝ᵥ (H *ᵥ w)
  set s := w ⬝ᵥ v
  set q := z ⬝ᵥ (A *ᵥ v)
  set k := (a + b) * s / a ^ 2 - q / a
  have hAzv : (A *ᵥ z) ⬝ᵥ v = q := by rw [qn_dot_sym hA]
  have hza : z ⬝ᵥ w = a := dotProduct_comm z w
  -- the inverse update acts by `A⁺v = Av + k w − (s/a) Az`
  have hAplus : bfgsInvUpdate A w z *ᵥ v = A *ᵥ v + k • w - (s / a) • (A *ᵥ z) := by
    rw [bfgsInvUpdate, add_mulVec, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
      smul_mulVec, broyden_outer_mulVec, broyden_outer_mulVec, broyden_outer_mulVec, hAzv,
      sub_dotProduct, smul_dotProduct, smul_dotProduct, hAzv, smul_eq_mul, smul_eq_mul]
    have hcoef1 : b * (1 / a * s - 1 / b * q) * (1 / a) + 1 / a * s = k := by
      simp only [k]; field_simp; ring
    have hcoef2 : b * (1 / a * s - 1 / b * q) * (1 / b) + 1 / b * q = s / a := by
      field_simp; ring
    calc A *ᵥ v + (1 / a) • (s • w) - (1 / b) • (q • (A *ᵥ z)) +
          b • ((1 / a * s - 1 / b * q) • ((1 / a) • w - (1 / b) • (A *ᵥ z)))
        = A *ᵥ v + (b * (1 / a * s - 1 / b * q) * (1 / a) + 1 / a * s) • w -
            (b * (1 / a * s - 1 / b * q) * (1 / b) + 1 / b * q) • (A *ᵥ z) := by module
      _ = A *ᵥ v + k • w - (s / a) • (A *ᵥ z) := by rw [hcoef1, hcoef2]
  rw [hAplus, bfgsUpdate_mulVec]
  set u := A *ᵥ v + k • w - (s / a) • (A *ᵥ z)
  have hHu : H *ᵥ u = v + k • (H *ᵥ w) - (s / a) • z := by
    simp only [u, mulVec_add, mulVec_sub, mulVec_smul, hHA]
  have hzu : z ⬝ᵥ u = s := by
    simp only [u, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hza]
    simp only [k]
    field_simp
    ring
  have hHwu : (H *ᵥ w) ⬝ᵥ u = k * c := by
    rw [qn_dot_sym hH, hHu, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    have haw : w ⬝ᵥ z = a := rfl
    rw [haw]
    field_simp
    ring
  rw [hHu, hzu, hHwu, hza, mul_div_assoc, div_self hwHw, mul_one]
  module

end HM.NonlinearEquations

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Genetic search algorithms

HM, §15.4.4, pp. 838–846. The book states no convergence theorem for genetic algorithms (its
remark that GAs act "as contractive mappings" is a heuristic, Michalewicz 1996, and is not
formalised). Proved here are the elementary properties of the operators the text describes.

* Fitness-proportionate selection, Algorithm 15.4.4: with cumulative shares `q(i)`, the draw
  `y` selects `i` exactly when `q(i − 1) < y ≤ q(i)` (`algorithm_15_4_4_select_iff`), so a
  uniform `y` selects `i` with probability `p(i)` (`algorithm_15_4_4_prob`).
* Stochastic universal sampling, Algorithm 15.4.5: a slice of length `r(i) = np(i)` receives
  `⌊r(i)⌋` or `⌈r(i)⌉` of the equally spaced pointers (`algorithm_15_4_5_count`), all of them
  among the pointers `y, y + 1, …, y + n − 1` (`algorithm_15_4_5_range`).
* Sigma scaling: the weights add to `n` (`sigma_scaling_sum`) but can be negative, so they are
  not probabilities without truncation (`sigma_scaling_negative`).
* Crossover: simple and shuffle crossover exchange genes (`crossover_swap`); arithmetical
  crossover keeps each gene between the parents' (`arithmetical_crossover`); BLX-α samples an
  interval containing the parents' (`blx_interval`); linear crossover, corrected
  (`linear_crossover`, `linear_crossover_printed_counterexample`).
* Mutation (15.32): `∆(t) ∈ [0, y]`, `∆(T) = 0`, and `∆` falls with `t`
  (`eq_15_32`); (15.33): `π(t)` falls to `µ₁` (`eq_15_33`).
* Elitism (p. 842, Algorithm 15.4.6): the best fitness never falls from one generation to the
  next (`elitism_best_monotone`).

Departure: the linear-crossover child printed as `c₂ = (2/3)p₁ − (1/2)p₂` is
`(3/2)p₁ − (1/2)p₂` (Wright 1991; Herrera et al. 1998): the printed coefficients sum to `1/6`,
so `c₂` is not on the line through the parents and two equal parents give a different child.
-/

namespace HM.NonlinearEquations

open Filter Topology MeasureTheory

/-- HM, Algorithm 15.4.4, Step 3, p. 840: cumulative shares `Q k = p(0) + ⋯ + p(k − 1)`. -/
def gaCum (p : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, p j

/-- Cumulative shares of nonnegative shares are monotone. -/
theorem gaCum_mono {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) : Monotone (gaCum p) := by
  intro a b hab
  unfold gaCum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun j _ _ => hp j)

open Classical in
/-- HM, Algorithm 15.4.4, Step 3, p. 840: select the first `i` (counting from `0`) with
`y ≤ q(i) = Q(i + 1)`. -/
noncomputable def fpsSelect (p : ℕ → ℝ) (y : ℝ) : ℕ :=
  if h : ∃ i, y ≤ gaCum p (i + 1) then Nat.find h else 0

/-- HM, Algorithm 15.4.4, p. 840: with nonnegative shares and `0 < y ≤ Q(n)`, the draw `y`
selects `i` exactly when `Q(i) < y ≤ Q(i + 1)`. -/
theorem algorithm_15_4_4_select_iff {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) {n : ℕ} {y : ℝ}
    (hy0 : 0 < y) (hyn : y ≤ gaCum p n) (i : ℕ) :
    fpsSelect p y = i ↔ gaCum p i < y ∧ y ≤ gaCum p (i + 1) := by
  classical
  have hex : ∃ i, y ≤ gaCum p (i + 1) := ⟨n, hyn.trans (gaCum_mono hp (Nat.le_succ n))⟩
  have hsel : fpsSelect p y = Nat.find hex := by
    unfold fpsSelect
    simp only [hex, ↓reduceDIte]
  rw [hsel, Nat.find_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rcases i with _ | i
    · simpa [gaCum] using hy0
    · exact lt_of_not_ge (h2 i (Nat.lt_succ_self i))
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun j hj => ?_⟩
    exact not_le.2 (lt_of_le_of_lt (gaCum_mono hp (Nat.succ_le_of_lt hj)) h1)

/-- HM, Algorithm 15.4.4, p. 840: if the shares `p(i) = f(i)/∑ f` are nonnegative and add to
one over `i < n`, a draw `y` uniform on `(0, 1]` selects chromosome `i < n` with probability
`p(i)`. -/
theorem algorithm_15_4_4_prob {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) {n : ℕ} (hsum : gaCum p n = 1)
    {i : ℕ} (hi : i < n) :
    volume (Set.Ioc (0 : ℝ) 1 ∩ {y | fpsSelect p y = i}) = ENNReal.ofReal (p i) := by
  have hset : Set.Ioc (0 : ℝ) 1 ∩ {y | fpsSelect p y = i} =
      Set.Ioc (gaCum p i) (gaCum p (i + 1)) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq]
    have h0 : 0 ≤ gaCum p i := Finset.sum_nonneg (fun j _ => hp j)
    have h1 : gaCum p (i + 1) ≤ 1 := hsum ▸ gaCum_mono hp (Nat.succ_le_of_lt hi)
    constructor
    · rintro ⟨⟨hy0, hy1⟩, hsel⟩
      exact (algorithm_15_4_4_select_iff hp hy0 (hsum ▸ hy1) i).1 hsel
    · rintro ⟨hlo, hhi⟩
      have hy0 : 0 < y := lt_of_le_of_lt h0 hlo
      exact ⟨⟨hy0, hhi.trans h1⟩,
        (algorithm_15_4_4_select_iff hp hy0 (hsum ▸ hhi.trans h1) i).2 ⟨hlo, hhi⟩⟩
  rw [hset, Real.volume_Ioc]
  congr 1
  simp [gaCum, Finset.sum_range_succ]

/-- HM, Algorithm 15.4.5 and footnote 26, pp. 840–842: the pointers `y + k`, `k ∈ ℤ`, falling in
a slice `[c + y, c + y + L)` of length `L ≥ 0` are those with `⌈c⌉ ≤ k < ⌈c + L⌉`, and there are
`⌊L⌋` or `⌈L⌉` of them. -/
theorem algorithm_15_4_5_count (c y L : ℝ) (hL : 0 ≤ L) :
    (∀ k : ℤ, k ∈ Finset.Ico ⌈c⌉ ⌈c + L⌉ ↔ c + y ≤ y + k ∧ y + k < c + y + L) ∧
      (((Finset.Ico ⌈c⌉ ⌈c + L⌉).card : ℤ) = ⌊L⌋ ∨ ((Finset.Ico ⌈c⌉ ⌈c + L⌉).card : ℤ) = ⌈L⌉) := by
  refine ⟨fun k => ?_, ?_⟩
  · rw [Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rw [Int.card_Ico]
    have hup : ⌈c + L⌉ ≤ ⌈c⌉ + ⌈L⌉ := Int.ceil_add_le c L
    have hlo : ⌈c⌉ + ⌊L⌋ ≤ ⌈c + L⌉ := by
      rw [← Int.ceil_add_intCast]
      exact Int.ceil_mono (by linarith [Int.floor_le L])
    have hfc : ⌈L⌉ ≤ ⌊L⌋ + 1 := Int.ceil_le_floor_add_one L
    have hfl : ⌊L⌋ ≤ ⌈L⌉ := Int.floor_le_ceil L
    have hf0 : 0 ≤ ⌊L⌋ := Int.floor_nonneg.2 hL
    omega

/-- HM, Algorithm 15.4.5, p. 841–842: if the slice `[R, R + L)` lies in `[0, n]` and `y ∈ [0, 1)`,
every pointer `y + k` in it has `0 ≤ k < n`: it is one of the `n` pointers
`y, y + 1, …, y + n − 1`. -/
theorem algorithm_15_4_5_range {R L y : ℝ} {n : ℕ} (hR : 0 ≤ R) (hRL : R + L ≤ n) (hy0 : 0 ≤ y)
    (hy1 : y < 1) {k : ℤ} (hk : R ≤ y + k ∧ y + k < R + L) : 0 ≤ k ∧ k < n := by
  have h1 : (-1 : ℝ) < k := by linarith [hk.1]
  have h2 : (k : ℝ) < n := by linarith [hk.2]
  exact ⟨by exact_mod_cast (Int.lt_iff_add_one_le.1 (by exact_mod_cast h1 : (-1 : ℤ) < k)),
    by exact_mod_cast h2⟩

/-- HM, p. 842: sigma scaling `p(i) = 1 + (f(i) − f̄)/(2σ)` (`σ ≠ 0`) gives weights adding to
`n`, the population size, as do the weights `1` when `σ = 0`. -/
theorem sigma_scaling_sum {n : ℕ} (f : Fin n → ℝ) (σ : ℝ) :
    ∑ i, (1 + (f i - (∑ j, f j) / n) / (2 * σ)) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [mul_div_cancel₀ _ hn', sub_self, zero_div, add_zero]

/-- HM, p. 842: sigma-scaling weights can be negative, so they are not probabilities without
truncation. With fitnesses `(0, 1, 1, 1, 1, 1)` the mean is `5/6`, the standard deviation
`σ = √5/6`, and chromosome `0` gets `p = 1 − √5/2 < 0`. -/
theorem sigma_scaling_negative :
    let f : Fin 6 → ℝ := ![0, 1, 1, 1, 1, 1]
    let fbar := (∑ j, f j) / 6
    let σ := Real.sqrt ((∑ j, (f j - fbar) ^ 2) / 6)
    fbar = 5 / 6 ∧ σ = Real.sqrt 5 / 6 ∧ 1 + (f 0 - fbar) / (2 * σ) < 0 := by
  intro f fbar σ
  have hfbar : fbar = 5 / 6 := by
    simp only [fbar, f, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  have hvar : (∑ j, (f j - fbar) ^ 2) / 6 = 5 / 36 := by
    rw [hfbar]
    simp only [f, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  have hσ : σ = Real.sqrt 5 / 6 := by
    simp only [σ]
    rw [hvar, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 36),
      show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hfbar, hσ, ?_⟩
  rw [hfbar, hσ]
  have h5 : 2 < Real.sqrt 5 := by
    have : Real.sqrt 4 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 5 := by linarith
  simp only [f, Matrix.cons_val_zero]
  rw [show (1 : ℝ) + (0 - 5 / 6) / (2 * (Real.sqrt 5 / 6)) = 1 - 5 / (2 * Real.sqrt 5) by
    field_simp; ring]
  rw [sub_neg, lt_div_iff₀ (by positivity)]
  nlinarith

/-- HM, p. 842: simple crossover (mask `j ≤ i`) and shuffle crossover (mask `λⱼ < 0.5`) are both
of the form "child 1 takes parent 1's gene where the mask is true, child 2 the other one"; the
children's genes are the parents' genes, exchanged, and `c₁ + c₂ = p₁ + p₂`. -/
theorem crossover_swap {m : ℕ} (mask : Fin m → Bool) (p1 p2 : Fin m → ℝ) (j : Fin m) :
    let c1 := fun j => if mask j then p1 j else p2 j
    let c2 := fun j => if mask j then p2 j else p1 j
    ((c1 j = p1 j ∧ c2 j = p2 j) ∨ (c1 j = p2 j ∧ c2 j = p1 j)) ∧ c1 j + c2 j = p1 j + p2 j := by
  intro c1 c2
  cases h : mask j
  · simp [c1, c2, h, add_comm]
  · simp [c1, c2, h]

/-- HM, p. 843: arithmetical crossover with `λ ∈ [0, 1]`: each child gene lies between the
parents' genes, and `c₁ + c₂ = p₁ + p₂`. -/
theorem arithmetical_crossover {lam p1 p2 : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    min p1 p2 ≤ lam * p1 + (1 - lam) * p2 ∧ lam * p1 + (1 - lam) * p2 ≤ max p1 p2 ∧
      min p1 p2 ≤ (1 - lam) * p1 + lam * p2 ∧ (1 - lam) * p1 + lam * p2 ≤ max p1 p2 ∧
      (lam * p1 + (1 - lam) * p2) + ((1 - lam) * p1 + lam * p2) = p1 + p2 := by
  have hm1 := min_le_left p1 p2
  have hm2 := min_le_right p1 p2
  have hM1 := le_max_left p1 p2
  have hM2 := le_max_right p1 p2
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by ring⟩

/-- HM, p. 843: the BLX-α interval `[p_min − α∆, p_max + α∆]`, `∆ = p_max − p_min`, contains the
parents' interval for `α ≥ 0` and has length `(1 + 2α)∆`. -/
theorem blx_interval {α p1 p2 : ℝ} (hα : 0 ≤ α) :
    let pmin := min p1 p2
    let pmax := max p1 p2
    Set.Icc pmin pmax ⊆ Set.Icc (pmin - α * (pmax - pmin)) (pmax + α * (pmax - pmin)) ∧
      (pmax + α * (pmax - pmin)) - (pmin - α * (pmax - pmin)) = (1 + 2 * α) * (pmax - pmin) := by
  intro pmin pmax
  have hΔ : 0 ≤ pmax - pmin := sub_nonneg.2 (min_le_max)
  refine ⟨fun x hx => ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩, by ring⟩

/-- HM, p. 843, corrected: the linear-crossover children `c₁ = ½p₁ + ½p₂`,
`c₂ = (3/2)p₁ − ½p₂`, `c₃ = −½p₁ + (3/2)p₂` are affine combinations of the parents (on the line
through them, reproducing two equal parents), with `c₂ = p₁ + ½(p₁ − p₂)` and
`c₃ = p₂ + ½(p₂ − p₁)`. -/
theorem linear_crossover (p1 p2 : ℝ) :
    (1 / 2 + 1 / 2 : ℝ) = 1 ∧ (3 / 2 - 1 / 2 : ℝ) = 1 ∧ (-1 / 2 + 3 / 2 : ℝ) = 1 ∧
      3 / 2 * p1 - 1 / 2 * p2 = p1 + 1 / 2 * (p1 - p2) ∧
      -1 / 2 * p1 + 3 / 2 * p2 = p2 + 1 / 2 * (p2 - p1) ∧
      (∀ p : ℝ, 1 / 2 * p + 1 / 2 * p = p ∧ 3 / 2 * p - 1 / 2 * p = p ∧
        -1 / 2 * p + 3 / 2 * p = p) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by ring, by ring, fun p => ⟨by ring, by ring,
    by ring⟩⟩

/-- HM, p. 843, correction: the printed `c₂ = (2/3)p₁ − (1/2)p₂` has coefficients summing to
`1/6`; two equal parents `p₁ = p₂ = 1` give `c₂ = 1/6 ≠ 1`, so `c₂` is not on the line through
the parents. -/
theorem linear_crossover_printed_counterexample :
    (2 / 3 - 1 / 2 : ℝ) = 1 / 6 ∧ (2 / 3 * 1 - 1 / 2 * 1 : ℝ) ≠ 1 := by
  norm_num

/-- HM, (15.32), p. 844: the nonuniform mutation step `∆(t) = y(1 − r^{(1 − t/T)^b})`. -/
noncomputable def mutationStep (y r T b t : ℝ) : ℝ := y * (1 - r ^ ((1 - t / T) ^ b))

/-- HM, (15.32), p. 844: for `y ≥ 0`, `r ∈ [0, 1]`, `T > 0`, `b > 0` and `t ∈ [0, T]`:
`0 ≤ ∆(t) ≤ y`, `∆(T) = 0` (no mutation in the last generation), and for `r ∈ (0, 1)` the step
`∆(t)` is nonincreasing in `t`, decreasing toward zero. -/
theorem eq_15_32 {y r T b : ℝ} (hy : 0 ≤ y) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hT : 0 < T)
    (hb : 0 < b) :
    (∀ t, 0 ≤ t → t ≤ T → 0 ≤ mutationStep y r T b t ∧ mutationStep y r T b t ≤ y) ∧
      mutationStep y r T b T = 0 ∧
      (0 < r → ∀ t1 t2, 0 ≤ t1 → t1 ≤ t2 → t2 ≤ T →
        mutationStep y r T b t2 ≤ mutationStep y r T b t1) := by
  have hexp : ∀ t, t ≤ T → 0 ≤ (1 - t / T) ^ b := fun t ht =>
    Real.rpow_nonneg (by rw [sub_nonneg, div_le_one hT]; exact ht) b
  refine ⟨fun t _ ht => ?_, ?_, fun hr t1 t2 h1 h12 h2 => ?_⟩
  · have hle1 : r ^ ((1 - t / T) ^ b) ≤ 1 := Real.rpow_le_one hr0 hr1 (hexp t ht)
    have hge0 : 0 ≤ r ^ ((1 - t / T) ^ b) := Real.rpow_nonneg hr0 _
    unfold mutationStep
    constructor
    · exact mul_nonneg hy (by linarith)
    · nlinarith
  · unfold mutationStep
    rw [div_self hT.ne', sub_self, Real.zero_rpow hb.ne', Real.rpow_zero, sub_self, mul_zero]
  · unfold mutationStep
    have he : (1 - t2 / T) ^ b ≤ (1 - t1 / T) ^ b := by
      apply Real.rpow_le_rpow (by rw [sub_nonneg, div_le_one hT]; exact h2)
      · have : t1 / T ≤ t2 / T := div_le_div_of_nonneg_right h12 hT.le
        linarith
      · exact hb.le
    have hrr : r ^ ((1 - t1 / T) ^ b) ≤ r ^ ((1 - t2 / T) ^ b) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 he
    nlinarith

/-- HM, (15.33), p. 845: the mutation probability `π(t) = µ₁ + µ₂/t` (`µ₂ ≥ 0`) is
nonincreasing in `t ≥ 1` and tends to `µ₁`; with Duffy and McNelis's `µ₁ = 0.15`, `µ₂ = 0.33`
it lies in `(0.15, 0.48]`, a probability. -/
theorem eq_15_33 {mu1 mu2 : ℝ} (h2 : 0 ≤ mu2) :
    (∀ t1 t2 : ℝ, 1 ≤ t1 → t1 ≤ t2 → mu1 + mu2 / t2 ≤ mu1 + mu2 / t1) ∧
      Tendsto (fun t : ℕ => mu1 + mu2 / (t : ℝ)) atTop (𝓝 mu1) ∧
      ∀ t : ℝ, 1 ≤ t → (0.15 : ℝ) < 0.15 + 0.33 / t ∧ 0.15 + 0.33 / t ≤ (0.48 : ℝ) := by
  refine ⟨fun t1 t2 h1 h12 => ?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · have := div_le_div_of_nonneg_left h2 (by linarith) h12
    linarith
  · simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat mu2)
  · have : 0 < 0.33 / t := div_pos (by norm_num) (by linarith)
    linarith
  · have : 0.33 / t ≤ 0.33 := div_le_self (by norm_num) ht
    linarith

/-- HM, p. 842 and p. 845 (elitism): if the best chromosome `P(ib)` of the old generation replaces
chromosome `iw` of the new generation, the best fitness of the new generation is at least that of
the old one. -/
theorem elitism_best_monotone {X : Type*} {n : ℕ} (hn : 0 < n) (fit : X → ℝ)
    (P P' : Fin n → X) (ib iw : Fin n) (hbest : ∀ i, fit (P i) ≤ fit (P ib)) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (fun i => fit (P i)) ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
        (fun i => fit (Function.update P' iw (P ib) i)) := by
  refine Finset.sup'_le _ _ (fun i _ => ?_)
  refine le_trans (hbest i) ?_
  refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (Finset.mem_univ iw))
  simp

end HM.NonlinearEquations

set_option linter.style.longLine false
#print axioms HM.NonlinearEquations.sumsq_eq_zero_iff
#print axioms HM.NonlinearEquations.root_minimises_sumsq
#print axioms HM.NonlinearEquations.ConvergesAtRate
#print axioms HM.NonlinearEquations.ConvergesSuperlinearly
#print axioms HM.NonlinearEquations.rate_one_geometric
#print axioms HM.NonlinearEquations.rate_one_tendsto
#print axioms HM.NonlinearEquations.quadratic_superlinear
#print axioms HM.NonlinearEquations.superlinear_rate_one
#print axioms HM.NonlinearEquations.superlinear_tendsto
#print axioms HM.NonlinearEquations.rate_two_printed_counterexample
#print axioms HM.NonlinearEquations.eq_15_4_example
#print axioms HM.NonlinearEquations.eq_15_7_bound
#print axioms HM.NonlinearEquations.eq_15_7
#print axioms HM.NonlinearEquations.eq_15_7_contracting
#print axioms HM.NonlinearEquations.crit158
#print axioms HM.NonlinearEquations.eq_15_8_scale_f
#print axioms HM.NonlinearEquations.eq_15_8_example
#print axioms HM.NonlinearEquations.eq_15_8_example_scaled
#print axioms HM.NonlinearEquations.eq_15_8_printed_counterexample
#print axioms HM.NonlinearEquations.crit159
#print axioms HM.NonlinearEquations.eq_15_9_invariant
#print axioms HM.NonlinearEquations.bisection_unique_root
#print axioms HM.NonlinearEquations.bisectFlat
#print axioms HM.NonlinearEquations.bisection_monotone_counterexample
#print axioms HM.NonlinearEquations.algorithm_15_3_1_length
#print axioms HM.NonlinearEquations.algorithm_15_3_1_step
#print axioms HM.NonlinearEquations.algorithm_15_3_1_converges
#print axioms HM.NonlinearEquations.algorithm_15_3_1_terminates
#print axioms HM.NonlinearEquations.eq_15_10
#print axioms HM.NonlinearEquations.eq_15_10_converges
#print axioms HM.NonlinearEquations.secantStep
#print axioms HM.NonlinearEquations.eq_15_11
#print axioms HM.NonlinearEquations.eq_15_11_secant_line
#print axioms HM.NonlinearEquations.secant_mvt
#print axioms HM.NonlinearEquations.secant_mvt'
#print axioms HM.NonlinearEquations.secant_step_bound
#print axioms HM.NonlinearEquations.eq_15_11_converges
#print axioms HM.NonlinearEquations.partialD
#print axioms HM.NonlinearEquations.CarnahanCondition
#print axioms HM.NonlinearEquations.carnahan_instance
#print axioms HM.NonlinearEquations.carnahan_lipschitz
#print axioms HM.NonlinearEquations.gsPartial
#print axioms HM.NonlinearEquations.gsSweep
#print axioms HM.NonlinearEquations.gsFixed
#print axioms HM.NonlinearEquations.gs_sweep_contract
#print axioms HM.NonlinearEquations.gs_iterate_converges
#print axioms HM.NonlinearEquations.gauss_seidel_converges_fixed
#print axioms HM.NonlinearEquations.gs_exact_coord
#print axioms HM.NonlinearEquations.gs_univariate_exists
#print axioms HM.NonlinearEquations.gsExact
#print axioms HM.NonlinearEquations.gauss_seidel_converges_exact
#print axioms HM.NonlinearEquations.newtonMap
#print axioms HM.NonlinearEquations.newtonSeq
#print axioms HM.NonlinearEquations.eq_15_13
#print axioms HM.NonlinearEquations.newton_taylor_remainder
#print axioms HM.NonlinearEquations.newton_lower_bound
#print axioms HM.NonlinearEquations.newton_isInvertible
#print axioms HM.NonlinearEquations.newton_step_bound
#print axioms HM.NonlinearEquations.theorem_15_3_1
#print axioms HM.NonlinearEquations.algorithm_15_3_2_backtrack
#print axioms HM.NonlinearEquations.algorithm_15_3_2_backtrack_boundary
#print axioms HM.NonlinearEquations.broyden_outer_mulVec
#print axioms HM.NonlinearEquations.broydenUpdate
#print axioms HM.NonlinearEquations.broydenUpdate_mulVec
#print axioms HM.NonlinearEquations.broyden_dot_self_ne
#print axioms HM.NonlinearEquations.eq_15_14
#print axioms HM.NonlinearEquations.eq_15_15
#print axioms HM.NonlinearEquations.eq_15_16_unique
#print axioms HM.NonlinearEquations.broyden_frobenius_min
#print axioms HM.NonlinearEquations.secantMap
#print axioms HM.NonlinearEquations.broyden_secant_dim
#print axioms HM.NonlinearEquations.sherman_morrison
#print axioms HM.NonlinearEquations.eq_15_17
#print axioms HM.NonlinearEquations.eq_15_18
#print axioms HM.NonlinearEquations.newton_descent
#print axioms HM.NonlinearEquations.eq_15_19_small_steps
#print axioms HM.NonlinearEquations.eq_15_20_fit
#print axioms HM.NonlinearEquations.eq_15_20_min
#print axioms HM.NonlinearEquations.eq_15_20_half
#print axioms HM.NonlinearEquations.eq_15_20_bound
#print axioms HM.NonlinearEquations.eq_15_20_printed_counterexample
#print axioms HM.NonlinearEquations.eq_15_21_exists
#print axioms HM.NonlinearEquations.eq_15_21_unique
#print axioms HM.NonlinearEquations.eq_15_22
#print axioms HM.NonlinearEquations.eq_15_22_real
#print axioms HM.NonlinearEquations.algorithm_15_3_3_lambda_small
#print axioms HM.NonlinearEquations.algorithm_15_3_3_terminates
#print axioms HM.NonlinearEquations.lambda_min_spec
#print axioms HM.NonlinearEquations.tr_cauchy_schwarz
#print axioms HM.NonlinearEquations.trModel
#print axioms HM.NonlinearEquations.cauchy_step_min
#print axioms HM.NonlinearEquations.sd2_on_boundary
#print axioms HM.NonlinearEquations.dogleg_quadratic
#print axioms HM.NonlinearEquations.dogleg_root_exists
#print axioms HM.NonlinearEquations.dogleg_root_unique
#print axioms HM.NonlinearEquations.dogleg_norm_monotone
#print axioms HM.NonlinearEquations.gssP
#print axioms HM.NonlinearEquations.eq_15_26
#print axioms HM.NonlinearEquations.eq_15_25_unique
#print axioms HM.NonlinearEquations.gss_p_eq_inv_goldenRatio
#print axioms HM.NonlinearEquations.eq_15_23
#print axioms HM.NonlinearEquations.gss_self_similar
#print axioms HM.NonlinearEquations.GSSBracket
#print axioms HM.NonlinearEquations.GSSBracket.mk
#print axioms HM.NonlinearEquations.GSSBracket.A
#print axioms HM.NonlinearEquations.GSSBracket.B
#print axioms HM.NonlinearEquations.GSSBracket.C
#print axioms HM.NonlinearEquations.GSSBracket.D
#print axioms HM.NonlinearEquations.GSSBracket.IsGolden
#print axioms HM.NonlinearEquations.gssStep
#print axioms HM.NonlinearEquations.algorithm_15_4_1_golden
#print axioms HM.NonlinearEquations.gssIter
#print axioms HM.NonlinearEquations.algorithm_15_4_1_length
#print axioms HM.NonlinearEquations.SinglePeaked
#print axioms HM.NonlinearEquations.singlePeaked_instance
#print axioms HM.NonlinearEquations.algorithm_15_4_1_bracket_step
#print axioms HM.NonlinearEquations.algorithm_15_4_1_bracket
#print axioms HM.NonlinearEquations.algorithm_15_4_1_converges
#print axioms HM.NonlinearEquations.algorithm_15_4_1_terminates
#print axioms HM.NonlinearEquations.gnS
#print axioms HM.NonlinearEquations.gn_gradient
#print axioms HM.NonlinearEquations.eq_15_28
#print axioms HM.NonlinearEquations.gn_normal_equations_min
#print axioms HM.NonlinearEquations.gn_step_exists
#print axioms HM.NonlinearEquations.gn_descent
#print axioms HM.NonlinearEquations.algorithm_15_4_2_step
#print axioms HM.NonlinearEquations.gn_polynomial_gradient_not_lipschitz
#print axioms HM.NonlinearEquations.qnModel
#print axioms HM.NonlinearEquations.qn_dot_sym
#print axioms HM.NonlinearEquations.eq_15_29_decrease
#print axioms HM.NonlinearEquations.eq_15_29_min
#print axioms HM.NonlinearEquations.eq_15_29_converges
#print axioms HM.NonlinearEquations.second_order_sufficient
#print axioms HM.NonlinearEquations.second_order_nbhd_not_necessary
#print axioms HM.NonlinearEquations.bfgsUpdate
#print axioms HM.NonlinearEquations.bfgsUpdate_mulVec
#print axioms HM.NonlinearEquations.bfgs_secant
#print axioms HM.NonlinearEquations.bfgs_symmetric
#print axioms HM.NonlinearEquations.bfgs_posDef
#print axioms HM.NonlinearEquations.bfgsInvUpdate
#print axioms HM.NonlinearEquations.eq_15_31
#print axioms HM.NonlinearEquations.gaCum
#print axioms HM.NonlinearEquations.gaCum_mono
#print axioms HM.NonlinearEquations.fpsSelect
#print axioms HM.NonlinearEquations.algorithm_15_4_4_select_iff
#print axioms HM.NonlinearEquations.algorithm_15_4_4_prob
#print axioms HM.NonlinearEquations.algorithm_15_4_5_count
#print axioms HM.NonlinearEquations.algorithm_15_4_5_range
#print axioms HM.NonlinearEquations.sigma_scaling_sum
#print axioms HM.NonlinearEquations.sigma_scaling_negative
#print axioms HM.NonlinearEquations.crossover_swap
#print axioms HM.NonlinearEquations.arithmetical_crossover
#print axioms HM.NonlinearEquations.blx_interval
#print axioms HM.NonlinearEquations.linear_crossover
#print axioms HM.NonlinearEquations.linear_crossover_printed_counterexample
#print axioms HM.NonlinearEquations.mutationStep
#print axioms HM.NonlinearEquations.eq_15_32
#print axioms HM.NonlinearEquations.eq_15_33
#print axioms HM.NonlinearEquations.elitism_best_monotone
