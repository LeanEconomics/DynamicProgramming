/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The numerics of Moser's iteration (10.37)–(10.39)

Bensoussan, Frehse and Yam (2013), Section 10.3.2, pp. 113–115 (proof of Proposition 13). All
results here are real-number statements and are proved fully [level (a)]:
* (10.37) from (10.36) and the interpolation inequality: if `Y + Z ≤ βp²I` and `W ≤ Y^{2/n} Z`,
  then `W ≤ (βp²)^{1+2/n} I^{1+2/n}` (`eq_10_37`);
* (10.38), the `p`-th root form `W^{1/(p(1+2/n))} ≤ β^{1/p} p^{2/p} I^{1/p}` (`eq_10_38`);
* the bounds of p. 114: `A^{(p-2)/p} ≤ max(1, A)` and `V^{2/p} ≤ max(1, V)` for `p ≥ 2`
  (`at_rpow_sub_two_div_le_max`, `at_rpow_two_div_le_max`); the printed factor
  "`1 + max(1 + T|O|)`" is a misprint for `1 + max(1, T|O|)` (`at_p114_corrected`); the literal
  reading `1 + (1 + T|O|)` is also an upper bound (`at_p114_printed`);
  `max(1, A)^{1/p} = max(1, A^{1/p})` (`at_max_one_rpow`);
* (10.39): `x ≤ c max(1, y)` with `c ≥ 1` gives `max(1, x) ≤ c max(1, y)` (`eq_10_39`), and
  `c = β^{1/p} p^{2/p} ≥ 1` ("1 is smaller than the right-hand side", `at_one_le_moser_factor`);
  the whole step from (10.38) to (10.39) with the constant modified (`at_moser_step`);
* the iteration: with `p_j = 2aʲ`, `a > 1`, the series `∑ 1/p_h` and `∑ 2 log p_h / p_h`
  converge (`at_summable_inv_moserP`, `at_summable_log_moserP`), and
  `z_{j+1} ≤ β^{1/p_j} p_j^{2/p_j} z_j` gives
  `z_j ≤ z₀ β^{∑_{h<j} 1/p_h} exp(∑_{h<j} 2 log p_h/p_h)` (`at_moser_partial`), hence the book's
  bound `z_j ≤ z₀ β^{∑_h 1/p_h} exp(∑_h 2 log p_h/p_h)` (`at_moser_bound`) and boundedness of
  `(z_j)` (`at_moser_bounded`).
-/

namespace BFY.AnalyticTechniques

open Real Finset

/-- BFY, p. 114: the Moser exponents `p_j = 2aʲ`. -/
noncomputable def at_moserP (a : ℝ) (j : ℕ) : ℝ := 2 * a ^ j

/-- BFY, p. 114 [level (a)]: `p_j > 0` for `a > 0`. -/
theorem at_moserP_pos {a : ℝ} (ha : 0 < a) (j : ℕ) : 0 < at_moserP a j := by
  unfold at_moserP; positivity

/-- BFY, p. 114 [level (a)]: `p_j ≥ 2` for `a ≥ 1`. -/
theorem at_two_le_moserP {a : ℝ} (ha : 1 ≤ a) (j : ℕ) : 2 ≤ at_moserP a j := by
  unfold at_moserP
  nlinarith [one_le_pow₀ ha (n := j)]

/-- BFY, p. 114 [level (a)]: `p_{j+1} = p_j a`, so (10.39) passes from `L^{p_j}` to
`L^{p_{j+1}}`. -/
theorem at_moserP_succ (a : ℝ) (j : ℕ) : at_moserP a (j + 1) = at_moserP a j * a := by
  unfold at_moserP; ring

/-- BFY, p. 115 [level (a)]: `∑_h 1/p_h` converges for `a > 1`. -/
theorem at_summable_inv_moserP {a : ℝ} (ha : 1 < a) :
    Summable (fun h => 1 / at_moserP a h) := by
  have ha0 : 0 < a := by linarith
  have hr : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hs := (summable_geometric_of_lt_one (inv_nonneg.2 ha0.le) hr).mul_left (1 / 2)
  refine hs.congr fun h => ?_
  unfold at_moserP
  rw [inv_pow]
  field_simp

/-- BFY, p. 115 [level (a)]: `∑_h 2 log p_h / p_h` converges for `a > 1`. -/
theorem at_summable_log_moserP {a : ℝ} (ha : 1 < a) :
    Summable (fun h => 2 * Real.log (at_moserP a h) / at_moserP a h) := by
  have ha0 : 0 < a := by linarith
  have hr : ‖a⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha0)]
    exact inv_lt_one_of_one_lt₀ ha
  have h1 := (summable_geometric_of_lt_one (inv_nonneg.2 ha0.le)
    (inv_lt_one_of_one_lt₀ ha)).mul_left (Real.log 2)
  have h2 := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left (Real.log a)
  refine (h1.add h2).congr fun h => ?_
  unfold at_moserP
  rw [Real.log_mul (by norm_num) (pow_pos ha0 h).ne', Real.log_pow, inv_pow, pow_one]
  field_simp

/-- BFY, p. 115 [level (a)]: Moser's iteration, finite form. If `β > 0` and
`z_{j+1} ≤ β^{1/p_j} p_j^{2/p_j} z_j` with `p_j = 2aʲ`, `a > 0`, then
`z_j ≤ z₀ β^{∑_{h<j} 1/p_h} exp(∑_{h<j} 2 log p_h / p_h)`. -/
theorem at_moser_partial {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) {z : ℕ → ℝ}
    (h : ∀ j, z (j + 1) ≤ β ^ (1 / at_moserP a j) * at_moserP a j ^ (2 / at_moserP a j) * z j)
    (j : ℕ) :
    z j ≤ z 0 * β ^ (∑ h ∈ range j, 1 / at_moserP a h) *
      exp (∑ h ∈ range j, 2 * Real.log (at_moserP a h) / at_moserP a h) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp := at_moserP_pos ha j
    have hc : 0 ≤ β ^ (1 / at_moserP a j) * at_moserP a j ^ (2 / at_moserP a j) := by positivity
    calc z (j + 1) ≤ β ^ (1 / at_moserP a j) * at_moserP a j ^ (2 / at_moserP a j) * z j := h j
      _ ≤ β ^ (1 / at_moserP a j) * at_moserP a j ^ (2 / at_moserP a j) *
          (z 0 * β ^ (∑ h ∈ range j, 1 / at_moserP a h) *
            exp (∑ h ∈ range j, 2 * Real.log (at_moserP a h) / at_moserP a h)) :=
          mul_le_mul_of_nonneg_left ih hc
      _ = z 0 * β ^ (∑ h ∈ range (j + 1), 1 / at_moserP a h) *
            exp (∑ h ∈ range (j + 1), 2 * Real.log (at_moserP a h) / at_moserP a h) := by
          rw [sum_range_succ, sum_range_succ, rpow_add hβ, exp_add,
            rpow_def_of_pos hp (2 / at_moserP a j)]
          have : Real.log (at_moserP a j) * (2 / at_moserP a j) =
              2 * Real.log (at_moserP a j) / at_moserP a j := by ring
          rw [this]
          ring

/-- BFY, p. 115 [level (a)]: Moser's iteration, the book's bound. With `p_j = 2aʲ`, `a > 1`,
`β ≥ 1`, `z_j ≥ 0` and `z_{j+1} ≤ β^{1/p_j} p_j^{2/p_j} z_j`,
`z_j ≤ z₀ β^{∑_{h ≥ 0} 1/p_h} exp(∑_{h ≥ 0} 2 log p_h / p_h)` for every `j`. -/
theorem at_moser_bound {a β : ℝ} (ha : 1 < a) (hβ : 1 ≤ β) {z : ℕ → ℝ} (hz : ∀ j, 0 ≤ z j)
    (h : ∀ j, z (j + 1) ≤ β ^ (1 / at_moserP a j) * at_moserP a j ^ (2 / at_moserP a j) * z j)
    (j : ℕ) :
    z j ≤ z 0 * β ^ (∑' h, 1 / at_moserP a h) *
      exp (∑' h, 2 * Real.log (at_moserP a h) / at_moserP a h) := by
  have ha0 : 0 < a := by linarith
  refine (at_moser_partial ha0 (by linarith) h j).trans ?_
  have hp : ∀ h, 0 < at_moserP a h := at_moserP_pos ha0
  have h1 : ∑ h ∈ range j, 1 / at_moserP a h ≤ ∑' h, 1 / at_moserP a h :=
    (at_summable_inv_moserP ha).sum_le_tsum _ fun h _ => (one_div_pos.2 (hp h)).le
  have h2 : ∑ h ∈ range j, 2 * Real.log (at_moserP a h) / at_moserP a h ≤
      ∑' h, 2 * Real.log (at_moserP a h) / at_moserP a h :=
    (at_summable_log_moserP ha).sum_le_tsum _ fun h _ => div_nonneg
      (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [at_two_le_moserP ha.le h])))
      (hp h).le
  have hb1 := rpow_le_rpow_of_exponent_le hβ h1
  have hz0 := hz 0
  have hb0 : 0 ≤ β ^ (∑ h ∈ range j, 1 / at_moserP a h) := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb1 hz0) (exp_le_exp.2 h2) (exp_pos _).le
    (mul_nonneg hz0 (by positivity))

/-- BFY, p. 115 [level (a)]: under the hypotheses of `at_moser_bound`, `(z_j)` is bounded. -/
theorem at_moser_bounded {a β : ℝ} (ha : 1 < a) (hβ : 1 ≤ β) {z : ℕ → ℝ} (hz : ∀ j, 0 ≤ z j)
    (h : ∀ j, z (j + 1) ≤ β ^ (1 / at_moserP a j) * at_moserP a j ^ (2 / at_moserP a j) * z j) :
    ∃ B, ∀ j, z j ≤ B :=
  ⟨_, at_moser_bound ha hβ hz h⟩

/-- BFY, (10.37), p. 114 [level (a)]: with `Y = sup_t ∫|π|^p`,
`Z = ∫₀ᵀ (∫|π|^{pn/(n-2)})^{(n-2)/n} dt`, `W = ∫₀ᵀ∫|π|^{p(1+2/n)}` and
`I = ∫₀ᵀ∫|π|^{p-2}(1+|π|²)`, (10.36) `Y + Z ≤ βp²I` and the interpolation inequality
`W ≤ Y^{2/n} Z` give `W ≤ (βp²)^{1+2/n} I^{1+2/n}`. -/
theorem eq_10_37 {n β p Y Z W I : ℝ} (hn : 0 < n) (hβ : 0 ≤ β) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hI : 0 ≤ I) (h36 : Y + Z ≤ β * p ^ 2 * I) (hW : W ≤ Y ^ (2 / n) * Z) :
    W ≤ (β * p ^ 2) ^ (1 + 2 / n) * I ^ (1 + 2 / n) := by
  have hR : 0 ≤ β * p ^ 2 * I := by positivity
  have h1 : Y ^ (2 / n) ≤ (β * p ^ 2 * I) ^ (2 / n) :=
    rpow_le_rpow hY (by linarith) (by positivity)
  have hpos : (1 : ℝ) + 2 / n ≠ 0 := by positivity
  rw [← mul_rpow (by positivity) hI, rpow_add' hR hpos, rpow_one]
  calc W ≤ Y ^ (2 / n) * Z := hW
    _ ≤ (β * p ^ 2 * I) ^ (2 / n) * (β * p ^ 2 * I) :=
        mul_le_mul h1 (by linarith) hZ (by positivity)
    _ = β * p ^ 2 * I * (β * p ^ 2 * I) ^ (2 / n) := by ring

/-- BFY, (10.38), p. 114 [level (a)]: (10.37) in root form,
`W^{1/(p(1+2/n))} ≤ β^{1/p} p^{2/p} I^{1/p}`, i.e.
`‖π‖_{L^{p(1+2/n)}} ≤ β^{1/p} p^{2/p} [∫∫|π|^{p-2}(1+|π|²)]^{1/p}`. -/
theorem eq_10_38 {n β p W I : ℝ} (hn : 0 < n) (hβ : 0 ≤ β) (hp : 0 < p) (hW : 0 ≤ W)
    (hI : 0 ≤ I) (h37 : W ≤ (β * p ^ 2) ^ (1 + 2 / n) * I ^ (1 + 2 / n)) :
    W ^ (1 / (p * (1 + 2 / n))) ≤ β ^ (1 / p) * p ^ (2 / p) * I ^ (1 / p) := by
  have ha : 0 < 1 + 2 / n := by positivity
  have hR : 0 ≤ β * p ^ 2 * I := by positivity
  rw [← mul_rpow (by positivity) hI] at h37
  have h1 : W ^ (1 / (p * (1 + 2 / n))) ≤
      ((β * p ^ 2 * I) ^ (1 + 2 / n)) ^ (1 / (p * (1 + 2 / n))) :=
    rpow_le_rpow hW h37 (by positivity)
  rw [← rpow_mul hR] at h1
  have he : (1 + 2 / n) * (1 / (p * (1 + 2 / n))) = 1 / p := by field_simp
  rw [he, mul_rpow (by positivity) hI, mul_rpow hβ (by positivity)] at h1
  have hp2 : (p ^ 2) ^ (1 / p) = p ^ (2 / p) := by
    rw [← rpow_natCast, ← rpow_mul hp.le]
    congr 1
    push_cast
    ring
  rwa [hp2] at h1

/-- BFY, p. 114 [level (a)]: `A^{(p-2)/p} ≤ max(1, A)` for `A ≥ 0`, `p ≥ 2`. -/
theorem at_rpow_sub_two_div_le_max {A p : ℝ} (hA : 0 ≤ A) (hp : 2 ≤ p) :
    A ^ ((p - 2) / p) ≤ max 1 A := by
  have hp0 : 0 < p := by linarith
  have he0 : 0 ≤ (p - 2) / p := div_nonneg (by linarith) hp0.le
  have he1 : (p - 2) / p ≤ 1 := by rw [div_le_one hp0]; linarith
  rcases le_total A 1 with h | h
  · exact (rpow_le_one hA h he0).trans (le_max_left _ _)
  · calc A ^ ((p - 2) / p) ≤ A ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le h he1
      _ = A := rpow_one A
      _ ≤ max 1 A := le_max_right _ _

/-- BFY, p. 114 [level (a)]: `V^{2/p} ≤ max(1, V)` for `V ≥ 0`, `p ≥ 2` (here `V = T|O|`). -/
theorem at_rpow_two_div_le_max {V p : ℝ} (hV : 0 ≤ V) (hp : 2 ≤ p) :
    V ^ (2 / p) ≤ max 1 V := by
  have hp0 : 0 < p := by linarith
  have he0 : 0 ≤ 2 / p := by positivity
  have he1 : 2 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
  rcases le_total V 1 with h | h
  · exact (rpow_le_one hV h he0).trans (le_max_left _ _)
  · calc V ^ (2 / p) ≤ V ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le h he1
      _ = V := rpow_one V
      _ ≤ max 1 V := le_max_right _ _

/-- BFY, p. 114 [level (a)], corrected: `1 + (T|O|)^{2/p} ≤ 1 + max(1, T|O|)` for `p ≥ 2`; the
book prints `1 + max(1 + T|O|)`. -/
theorem at_p114_corrected {V p : ℝ} (hV : 0 ≤ V) (hp : 2 ≤ p) :
    1 + V ^ (2 / p) ≤ 1 + max 1 V := by
  linarith [at_rpow_two_div_le_max hV hp]

/-- BFY, p. 114 [level (a)]: the printed `1 + max(1 + T|O|)`, read as `1 + (1 + T|O|)`, is also
an upper bound for `1 + (T|O|)^{2/p}` (weaker than the corrected one). -/
theorem at_p114_printed {V p : ℝ} (hV : 0 ≤ V) (hp : 2 ≤ p) :
    1 + V ^ (2 / p) ≤ 1 + (1 + V) := by
  have := at_rpow_two_div_le_max hV hp
  have : max 1 V ≤ 1 + V := max_le (by linarith) (by linarith)
  linarith

/-- BFY, p. 114 [level (a)]: `max(1, A)^{1/p} = max(1, A^{1/p})` for `A ≥ 0`, `p > 0`. -/
theorem at_max_one_rpow {A p : ℝ} (hA : 0 ≤ A) (hp : 0 < p) :
    (max 1 A) ^ (1 / p) = max 1 (A ^ (1 / p)) := by
  have he : 0 ≤ 1 / p := by positivity
  rcases le_total A 1 with h | h
  · rw [max_eq_left h, one_rpow, max_eq_left (rpow_le_one hA h he)]
  · rw [max_eq_right h, max_eq_right (one_le_rpow h he)]

/-- BFY, (10.39), p. 114 [level (a)]: if `x ≤ c max(1, y)` and `c ≥ 1`, then
`max(1, x) ≤ c max(1, y)` ("since 1 is smaller than the right-hand side"). -/
theorem eq_10_39 {x y c : ℝ} (hc : 1 ≤ c) (h : x ≤ c * max 1 y) : max 1 x ≤ c * max 1 y :=
  max_le (by nlinarith [le_max_left 1 y]) h

/-- BFY, p. 114 [level (a)]: `β^{1/p} p^{2/p} ≥ 1` for `β ≥ 1`, `p ≥ 1`. -/
theorem at_one_le_moser_factor {β p : ℝ} (hβ : 1 ≤ β) (hp : 1 ≤ p) :
    1 ≤ β ^ (1 / p) * p ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have h1 : 1 ≤ β ^ (1 / p) := one_le_rpow hβ (by positivity)
  have h2 : 1 ≤ p ^ (2 / p) := one_le_rpow hp (by positivity)
  nlinarith

/-- BFY, pp. 114–115 [level (a)]: the step from (10.38) to (10.39) with the constant modified.
If `A_q^{1/q} ≤ β^{1/p} p^{2/p} I^{1/p}` (10.38) and `I ≤ max(1, A_p) C` with `C ≥ 1` (p. 114),
then `max(1, A_q^{1/q}) ≤ (βC)^{1/p} p^{2/p} max(1, A_p^{1/p})`: this is (10.39) with
`β` replaced by `βC`, i.e. `z_{j+1} ≤ (βC)^{1/p_j} p_j^{2/p_j} z_j` for
`z_j = max(1, ‖π‖_{L^{p_j}})`. -/
theorem at_moser_step {β p q Ap Aq I C : ℝ} (hβ : 1 ≤ β) (hp : 2 ≤ p) (hAp : 0 ≤ Ap)
    (hI : 0 ≤ I) (hC : 1 ≤ C) (h38 : Aq ^ (1 / q) ≤ β ^ (1 / p) * p ^ (2 / p) * I ^ (1 / p))
    (hIC : I ≤ max 1 Ap * C) :
    max 1 (Aq ^ (1 / q)) ≤ (β * C) ^ (1 / p) * p ^ (2 / p) * max 1 (Ap ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hM : 0 ≤ max 1 Ap := le_trans zero_le_one (le_max_left _ _)
  have h1 : I ^ (1 / p) ≤ max 1 (Ap ^ (1 / p)) * C ^ (1 / p) := by
    calc I ^ (1 / p) ≤ (max 1 Ap * C) ^ (1 / p) := rpow_le_rpow hI hIC (by positivity)
      _ = max 1 (Ap ^ (1 / p)) * C ^ (1 / p) := by
        rw [mul_rpow hM hC0, at_max_one_rpow hAp hp0]
  have hc : 1 ≤ (β * C) ^ (1 / p) * p ^ (2 / p) :=
    at_one_le_moser_factor (by nlinarith) (by linarith)
  refine eq_10_39 hc ?_
  have hb : 0 ≤ β ^ (1 / p) * p ^ (2 / p) := by positivity
  calc Aq ^ (1 / q) ≤ β ^ (1 / p) * p ^ (2 / p) * I ^ (1 / p) := h38
    _ ≤ β ^ (1 / p) * p ^ (2 / p) * (max 1 (Ap ^ (1 / p)) * C ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left h1 hb
    _ = (β * C) ^ (1 / p) * p ^ (2 / p) * max 1 (Ap ^ (1 / p)) := by
        rw [mul_rpow (by linarith) hC0]; ring

end BFY.AnalyticTechniques
