/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exercises 8.1 and 8.2: family economics

Ljungqvist and Sargent (LS), Chapter 8, Exercises 8.1–8.2, pp. 304–305.

Both exercises are the static problem: maximise `λ₁ log c₁ + λ₂ (log c₂ − n₂)` subject to
`c₁ + c₂ ≤ a n₂ + b`, `n₂ ≥ 0`, where `a > 0` is the productivity of person 2's labour and `b > 0`
the endowment of person 1. Exercise 8.1 is `a = 1`, `b = s`; Exercise 8.2 is `a = s`, `b = 1`.
We solve the general problem once and specialise.

* (a) The Lagrangian `ls_familyLagrangian` and its first-order conditions at the candidate
  (`exercise_8_1_a`).
* (b) The interior solution `c₁ = aλ₁/λ₂`, `c₂ = a`, `n₂ = λ₁/λ₂ + 1 − b/a`, multiplier
  `μ = λ₂/a`, optimal whenever `bλ₂ ≤ a(λ₁ + λ₂)` (`ls_family_interior`, `exercise_8_1_b`,
  `exercise_8_2_b`); otherwise the corner `n₂ = 0`, `cᵢ = λᵢ b/(λ₁ + λ₂)` is optimal
  (`ls_family_corner`).
* (c) The multiplier is the derivative of the optimal value with respect to the endowment `b`:
  the shadow price of the endowment of goods (`exercise_8_1_c`, `exercise_8_2_c`).
* (d)–(e) Decentralisation: with the wage `a` (goods per unit of labour), person 1 owning the
  endowment and transferring `τ` to person 2, person 2's problem is solved by `c₂ = a`,
  `n₂ = 1 − τ/a` (`ls_family_worker_opt`); markets clear; the transfer `τ = b − aλ₁/λ₂` supports
  the Pareto allocation with weights `λ` (`ls_family_decentralise`), and with no transfer the
  equilibrium is the Pareto allocation with `λ₁/λ₂ = b/a` (`exercise_8_1_e`, `exercise_8_2_e`).
* (f) Exercise 8.1: `n₂ = λ₁/λ₂ + 1 − s` falls one for one with `s` (`exercise_8_1_f`);
  Exercise 8.2: `n₂ = λ₁/λ₂ + 1 − 1/s` rises with `s` (`exercise_8_2_f`).

Corrections. Exercise 8.1 says "Person 2 has no labor but is endowed with `s` units", but `n₂` is
person 2's labour; the endowment belongs to person 1 (as in Exercise 8.2). Exercise 8.2 says
"Preferences are identical with those described in exercise 8.25"; it means Exercise 8.1. Labour
must be nonnegative, `n₂ ≥ 0`; the book's interior solution needs `bλ₂ ≤ a(λ₁ + λ₂)`.
-/

namespace LS.CompleteMarkets

open Real

/-- The tangent-line bound for the logarithm, `log x ≤ log y + x/y − 1`. -/
theorem ls_ex1_log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log x ≤ log y + x / y - 1 := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  linarith

/-- The family's welfare `λ₁ log c₁ + λ₂ (log c₂ − n₂)`. -/
noncomputable def ls_familyW (lam1 lam2 c1 c2 n2 : ℝ) : ℝ :=
  lam1 * log c1 + lam2 * (log c2 - n2)

/-- LS, Exercise 8.1(a), p. 304: the Lagrangian of the family's Pareto problem with feasibility
`c₁ + c₂ ≤ a n₂ + b`. -/
noncomputable def ls_familyLagrangian (lam1 lam2 a b c1 c2 n2 mu : ℝ) : ℝ :=
  ls_familyW lam1 lam2 c1 c2 n2 + mu * (a * n2 + b - c1 - c2)

/-- LS, Exercise 8.1(a)–(b), p. 304: at `c₁ = aλ₁/λ₂`, `c₂ = a`, multiplier `μ = λ₂/a`, the three
partial derivatives of the Lagrangian vanish (in `c₁`, `c₂`, `n₂`), and the constraint binds at
`n₂ = λ₁/λ₂ + 1 − b/a`. -/
theorem exercise_8_1_a {lam1 lam2 a b : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2) (ha : 0 < a)
    (c1 c2 n2 : ℝ) :
    HasDerivAt (fun x ↦ ls_familyLagrangian lam1 lam2 a b x c2 n2 (lam2 / a)) 0
        (a * lam1 / lam2) ∧
      HasDerivAt (fun x ↦ ls_familyLagrangian lam1 lam2 a b c1 x n2 (lam2 / a)) 0 a ∧
      HasDerivAt (fun x ↦ ls_familyLagrangian lam1 lam2 a b c1 c2 x (lam2 / a)) 0 n2 ∧
      a * lam1 / lam2 + a = a * (lam1 / lam2 + 1 - b / a) + b := by
  have hc : a * lam1 / lam2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (((hasDerivAt_log hc).const_mul lam1).add_const (lam2 * (log c2 - n2))).add
      (((hasDerivAt_id (a * lam1 / lam2)).const_sub (a * n2 + b)).sub_const c2 |>.const_mul
        (lam2 / a))
    convert h using 1
    · funext x; simp only [ls_familyLagrangian, ls_familyW, Pi.add_apply, id]
    · field_simp; ring
  · have h := ((((hasDerivAt_log ha.ne').sub_const n2).const_mul lam2).const_add
      (lam1 * log c1)).add
      ((((hasDerivAt_id a).const_sub (a * n2 + b - c1))).const_mul (lam2 / a))
    convert h using 1
    · funext x; simp only [ls_familyLagrangian, ls_familyW, Pi.add_apply, id]
    · field_simp; ring
  · have h := ((((hasDerivAt_id n2).const_sub (log c2)).const_mul lam2).const_add
      (lam1 * log c1)).add (((hasDerivAt_id n2).const_mul a).add_const (b - c1 - c2) |>.const_mul
        (lam2 / a))
    convert h using 1
    · funext x; simp only [ls_familyLagrangian, ls_familyW, Pi.add_apply, id]; ring
    · field_simp; ring
  · field_simp; ring

/-- LS, Exercise 8.1(b), p. 304, general form: if `bλ₂ ≤ a(λ₁ + λ₂)`, the allocation
`c₁ = aλ₁/λ₂`, `c₂ = a`, `n₂ = λ₁/λ₂ + 1 − b/a` is feasible (with `n₂ ≥ 0` and a binding
constraint) and attains at least the welfare of every feasible allocation. -/
theorem ls_family_interior {lam1 lam2 a b : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2) (ha : 0 < a)
    (hint : b * lam2 ≤ a * (lam1 + lam2)) :
    0 ≤ lam1 / lam2 + 1 - b / a ∧
      a * lam1 / lam2 + a = a * (lam1 / lam2 + 1 - b / a) + b ∧
      ∀ c1 c2 n2 : ℝ, 0 < c1 → 0 < c2 → 0 ≤ n2 → c1 + c2 ≤ a * n2 + b →
        ls_familyW lam1 lam2 c1 c2 n2 ≤
          ls_familyW lam1 lam2 (a * lam1 / lam2) a (lam1 / lam2 + 1 - b / a) := by
  refine ⟨?_, by field_simp; ring, ?_⟩
  · have e : lam1 / lam2 + 1 - b / a = (a * (lam1 + lam2) - b * lam2) / (a * lam2) := by
      field_simp
    rw [e]; exact div_nonneg (by linarith) (by positivity)
  · intro c1 c2 n2 hc1 hc2 _ hf
    have hA : 0 < a * lam1 / lam2 := by positivity
    have e1 := ls_ex1_log_le hc1 hA
    have e2 := ls_ex1_log_le hc2 ha
    have k1 : lam1 * (c1 / (a * lam1 / lam2)) = lam2 / a * c1 := by field_simp
    have k2 : lam2 * (c2 / a) = lam2 / a * c2 := by ring
    have k3 : lam2 / a * (a * n2) = lam2 * n2 := by field_simp
    have k4 : lam2 / a * b = lam2 * (b / a) := by ring
    have hmu : 0 ≤ lam2 / a := by positivity
    simp only [ls_familyW]
    have := mul_le_mul_of_nonneg_left e1 h1.le
    have := mul_le_mul_of_nonneg_left e2 h2.le
    have := mul_le_mul_of_nonneg_left hf hmu
    have k6 : lam2 * (lam1 / lam2) = lam1 := by field_simp
    have f1 : lam1 * (log (a * lam1 / lam2) + c1 / (a * lam1 / lam2) - 1) =
        lam1 * log (a * lam1 / lam2) + lam2 / a * c1 - lam1 := by rw [← k1]; ring
    have f2 : lam2 * (log a + c2 / a - 1) = lam2 * log a + lam2 / a * c2 - lam2 := by ring
    have f3 : lam2 / a * (a * n2 + b) = lam2 * n2 + lam2 * (b / a) := by rw [← k3, ← k4]; ring
    have f4 : lam2 * (log a - (lam1 / lam2 + 1 - b / a)) =
        lam2 * log a - lam1 - lam2 + lam2 * (b / a) := by
      rw [mul_sub, mul_sub, mul_add, k6]; ring
    rw [f4]
    nlinarith

/-- LS, Exercise 8.1(b), p. 304, the corner: if `bλ₂ ≥ a(λ₁ + λ₂)`, then `n₂ = 0`,
`cᵢ = λᵢ b/(λ₁ + λ₂)` (multiplier `μ = (λ₁ + λ₂)/b ≤ λ₂/a`) is optimal. -/
theorem ls_family_corner {lam1 lam2 a b : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2) (hb : 0 < b)
    (hcorner : a * (lam1 + lam2) ≤ b * lam2) :
    ∀ c1 c2 n2 : ℝ, 0 < c1 → 0 < c2 → 0 ≤ n2 → c1 + c2 ≤ a * n2 + b →
      ls_familyW lam1 lam2 c1 c2 n2 ≤
        ls_familyW lam1 lam2 (lam1 * b / (lam1 + lam2)) (lam2 * b / (lam1 + lam2)) 0 := by
  intro c1 c2 n2 hc1 hc2 hn hf
  have hs : 0 < lam1 + lam2 := by linarith
  have hA : 0 < lam1 * b / (lam1 + lam2) := by positivity
  have hB : 0 < lam2 * b / (lam1 + lam2) := by positivity
  have e1 := mul_le_mul_of_nonneg_left (ls_ex1_log_le hc1 hA) h1.le
  have e2 := mul_le_mul_of_nonneg_left (ls_ex1_log_le hc2 hB) h2.le
  set mu := (lam1 + lam2) / b with hmu
  have k1 : lam1 * (c1 / (lam1 * b / (lam1 + lam2))) = mu * c1 := by rw [hmu]; field_simp
  have k2 : lam2 * (c2 / (lam2 * b / (lam1 + lam2))) = mu * c2 := by rw [hmu]; field_simp
  have hmu0 : 0 ≤ mu := by positivity
  have hmua : mu * a ≤ lam2 := by
    rw [hmu, div_mul_eq_mul_div, div_le_iff₀ hb]; linarith
  have hf' := mul_le_mul_of_nonneg_left hf hmu0
  have hmub : mu * b = lam1 + lam2 := by rw [hmu]; field_simp
  simp only [ls_familyW]
  nlinarith [mul_le_mul_of_nonneg_right hmua hn]

/-- LS, Exercise 8.1(b), p. 304, Exercise 8.1 itself (`a = 1`, `b = s`): if `s ≤ 1 + λ₁/λ₂`, the
optimum is `c₁ = λ₁/λ₂`, `c₂ = 1`, `n₂ = λ₁/λ₂ + 1 − s`, with multiplier `λ₂`. -/
theorem exercise_8_1_b {lam1 lam2 s : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2)
    (hs : s * lam2 ≤ lam1 + lam2) :
    ∀ c1 c2 n2 : ℝ, 0 < c1 → 0 < c2 → 0 ≤ n2 → c1 + c2 ≤ n2 + s →
      ls_familyW lam1 lam2 c1 c2 n2 ≤
        ls_familyW lam1 lam2 (lam1 / lam2) 1 (lam1 / lam2 + 1 - s) := by
  intro c1 c2 n2 hc1 hc2 hn hf
  have h := (ls_family_interior h1 h2 one_pos (b := s) (by linarith)).2.2 c1 c2 n2 hc1 hc2 hn
    (by linarith)
  simpa using h

/-- LS, Exercise 8.2(b), p. 305 (`a = s`, `b = 1`): if `λ₂ ≤ s(λ₁ + λ₂)`, the optimum is
`c₁ = sλ₁/λ₂`, `c₂ = s`, `n₂ = λ₁/λ₂ + 1 − 1/s`, with multiplier `λ₂/s`. -/
theorem exercise_8_2_b {lam1 lam2 s : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2) (hs0 : 0 < s)
    (hs : lam2 ≤ s * (lam1 + lam2)) :
    ∀ c1 c2 n2 : ℝ, 0 < c1 → 0 < c2 → 0 ≤ n2 → c1 + c2 ≤ s * n2 + 1 →
      ls_familyW lam1 lam2 c1 c2 n2 ≤
        ls_familyW lam1 lam2 (s * lam1 / lam2) s (lam1 / lam2 + 1 - 1 / s) :=
  (ls_family_interior h1 h2 hs0 (b := 1) (by linarith)).2.2

/-- The optimal value of the interior problem as a function of the endowment `b`. -/
noncomputable def ls_familyValue (lam1 lam2 a b : ℝ) : ℝ :=
  ls_familyW lam1 lam2 (a * lam1 / lam2) a (lam1 / lam2 + 1 - b / a)

/-- LS, Exercise 8.1(c), p. 305: the multiplier `μ = λ₂/a` is the derivative of the optimal
value with respect to the endowment `b`, i.e. the shadow price of a unit of the endowed good. -/
theorem exercise_8_1_c (lam1 lam2 : ℝ) {a : ℝ} (b : ℝ) :
    HasDerivAt (ls_familyValue lam1 lam2 a) (lam2 / a) b := by
  have h := (((hasDerivAt_id b).div_const a).const_sub (lam1 / lam2 + 1)).const_sub (log a)
    |>.const_mul lam2 |>.const_add (lam1 * log (a * lam1 / lam2))
  convert h using 1
  · funext x; simp [ls_familyValue, ls_familyW]
  · ring

/-- LS, Exercise 8.2(c), p. 305: with `a = s`, `b = 1`, the shadow price of the good is `λ₂/s`. -/
theorem exercise_8_2_c (lam1 lam2 s : ℝ) :
    HasDerivAt (ls_familyValue lam1 lam2 s) (lam2 / s) 1 :=
  exercise_8_1_c lam1 lam2 1

/-- LS, Exercise 8.1(d)–(e), p. 305, the worker: with wage `a` and a lump-sum transfer
`τ ≤ a`, person 2's problem `max log c₂ − n₂` s.t. `c₂ ≤ a n₂ + τ`, `n₂ ≥ 0` is solved by
`c₂ = a`, `n₂ = 1 − τ/a`. -/
theorem ls_family_worker_opt {a τ : ℝ} (ha : 0 < a) (hτ : τ ≤ a) :
    0 ≤ 1 - τ / a ∧ a = a * (1 - τ / a) + τ ∧
      ∀ c2 n2 : ℝ, 0 < c2 → c2 ≤ a * n2 + τ → log c2 - n2 ≤ log a - (1 - τ / a) := by
  refine ⟨?_, by field_simp; ring, ?_⟩
  · have : τ / a ≤ 1 := (div_le_one ha).mpr hτ
    linarith
  · intro c2 n2 hc2 hb
    have e := ls_ex1_log_le hc2 ha
    have : c2 / a ≤ n2 + τ / a := by
      rw [div_le_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne']; linarith
    linarith

/-- LS, Exercise 8.1(d)–(e), p. 305: the competitive economy. Person 1 owns the endowment `b`,
person 2 owns its labour, the wage is `a`, and person 1 transfers `τ = b − aλ₁/λ₂` to person 2.
Person 1 consumes `b − τ = aλ₁/λ₂`, person 2 chooses `c₂ = a`, `n₂ = 1 − τ/a`; the goods market
clears and the allocation is the Pareto optimum of `ls_family_interior`. -/
theorem ls_family_decentralise {lam1 lam2 a b : ℝ} (h2 : 0 < lam2) (ha : 0 < a)
    (hint : b * lam2 ≤ a * (lam1 + lam2)) :
    let τ := b - a * lam1 / lam2
    τ ≤ a ∧ b - τ = a * lam1 / lam2 ∧ 1 - τ / a = lam1 / lam2 + 1 - b / a ∧
      (b - τ) + a = a * (1 - τ / a) + b := by
  intro τ
  refine ⟨?_, by ring, ?_, ?_⟩
  · change b - a * lam1 / lam2 ≤ a
    have e : a + a * lam1 / lam2 = a * (lam1 + lam2) / lam2 := by field_simp; ring
    have : b ≤ a * (lam1 + lam2) / lam2 := (le_div_iff₀ h2).mpr hint
    linarith
  · change 1 - (b - a * lam1 / lam2) / a = lam1 / lam2 + 1 - b / a
    field_simp; ring
  · change (b - (b - a * lam1 / lam2)) + a = a * (1 - (b - a * lam1 / lam2) / a) + b
    field_simp; ring

/-- LS, Exercise 8.1(e), p. 305: with no transfer (person 1 owns `s`, wage `1`), the competitive
equilibrium is `c₁ = s`, `c₂ = 1`, `n₂ = 1`; it is the Pareto optimum for weights with
`λ₁/λ₂ = s`. -/
theorem exercise_8_1_e {s : ℝ} (hs : 0 < s) :
    (∀ c2 n2 : ℝ, 0 < c2 → c2 ≤ 1 * n2 + 0 → log c2 - n2 ≤ log 1 - (1 - 0 / 1)) ∧
      s + 1 = 1 * 1 + s ∧
      ∀ c1 c2 n2 : ℝ, 0 < c1 → 0 < c2 → 0 ≤ n2 → c1 + c2 ≤ n2 + s →
        ls_familyW s 1 c1 c2 n2 ≤ ls_familyW s 1 s 1 1 := by
  refine ⟨(ls_family_worker_opt one_pos zero_le_one).2.2, by ring, ?_⟩
  intro c1 c2 n2 hc1 hc2 hn hf
  have h := exercise_8_1_b hs one_pos (by linarith) c1 c2 n2 hc1 hc2 hn hf
  simpa using h

/-- LS, Exercise 8.2(e), p. 305: with no transfer (household 1 owns one unit, wage `s`), the
competitive equilibrium is `c₁ = 1`, `c₂ = s`, `n₂ = 1`; it is the Pareto optimum for
`λ₁/λ₂ = 1/s`. -/
theorem exercise_8_2_e {s : ℝ} (hs : 0 < s) :
    (∀ c2 n2 : ℝ, 0 < c2 → c2 ≤ s * n2 + 0 → log c2 - n2 ≤ log s - (1 - 0 / s)) ∧
      1 + s = s * 1 + 1 ∧
      ∀ c1 c2 n2 : ℝ, 0 < c1 → 0 < c2 → 0 ≤ n2 → c1 + c2 ≤ s * n2 + 1 →
        ls_familyW 1 s c1 c2 n2 ≤ ls_familyW 1 s 1 s 1 := by
  refine ⟨(ls_family_worker_opt hs hs.le).2.2, by ring, ?_⟩
  intro c1 c2 n2 hc1 hc2 hn hf
  have h := (ls_family_interior one_pos hs hs (b := 1) (by nlinarith)).2.2 c1 c2 n2 hc1 hc2 hn hf
  have e1 : s * 1 / s = 1 := by field_simp
  have e2 : 1 / s + 1 - 1 / s = 1 := by ring
  rwa [e1, e2] at h

/-- LS, Exercise 8.1(f), p. 305: in the interior region the optimal labour supply
`n₂(s) = λ₁/λ₂ + 1 − s` falls one for one with the endowment `s` (derivative `−1`); it is
antitone on `s ≤ 1 + λ₁/λ₂`. -/
theorem exercise_8_1_f (lam1 lam2 s : ℝ) :
    HasDerivAt (fun x ↦ lam1 / lam2 + 1 - x) (-1) s ∧
      Antitone fun x : ℝ ↦ lam1 / lam2 + 1 - x :=
  ⟨by simpa using (hasDerivAt_id s).const_sub (lam1 / lam2 + 1),
    fun _ _ h ↦ by simp only; linarith⟩

/-- LS, Exercise 8.2(f), p. 305: in the interior region the optimal labour supply
`n₂(s) = λ₁/λ₂ + 1 − 1/s` rises with the productivity `s` (derivative `1/s² > 0`). -/
theorem exercise_8_2_f (lam1 lam2 : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x ↦ lam1 / lam2 + 1 - 1 / x) (1 / s ^ 2) s ∧
      StrictMonoOn (fun x : ℝ ↦ lam1 / lam2 + 1 - 1 / x) (Set.Ioi 0) := by
  refine ⟨?_, fun x hx y hy hxy ↦ ?_⟩
  · have h := ((hasDerivAt_inv hs.ne').const_sub (lam1 / lam2 + 1))
    convert h using 1
    · funext x; simp [one_div]
    · simp [one_div]
  · simp only
    have : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx hxy
    linarith

end LS.CompleteMarkets
