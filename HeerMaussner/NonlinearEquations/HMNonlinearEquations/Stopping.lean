/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Real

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
