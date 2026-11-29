/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRecursiveEquilibriumI.REE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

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
