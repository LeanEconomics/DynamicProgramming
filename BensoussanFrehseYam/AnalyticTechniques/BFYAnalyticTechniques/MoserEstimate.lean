/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYAnalyticTechniques.Moser
import BFYAnalyticTechniques.Energy
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proposition 13: the `L^∞` bound by Moser's iteration

Bensoussan, Frehse and Yam (2013), Section 10.3.2, pp. 111–115. Proposition 13 bounds the
solution `π = m − m̃` of (10.34) in `L^∞(O × (0, T))` by testing with `|π|^{p−2}π`, estimating, and
iterating over `p_j = 2aʲ`, `a = 1 + 2/n`.

Level (a) here: the elementary inequalities of the proof.
* Young's absorption ("by standard estimation", p. 112), pointwise and integrated
  (`at_young_pointwise`, `prop_13_young`);
* the chain-rule identity `|D|π||²|π|^{p−2} = (4/p²)|D(|π|^{p/2})|²` for a smooth positive
  function (`prop_13_chain_rule`);
* Hölder's inequality, from Mathlib's `integral_mul_le_Lp_mul_Lq_of_nonneg`, in the two forms the
  proof uses: `∫|π|^{p−2} ≤ (∫|π|^p)^{(p−2)/p} (T|O|)^{2/p}` (`prop_13_holder`, p. 114) and the
  interpolation inequality before (10.37) (`prop_13_interpolation`, for one time slice, and
  `prop_13_interpolation_time`, integrated in time with the supremum);
* the bound `∫|π|^{p−2}(1 + |π|²) ≤ max(1, ∫|π|^p)(1 + max(1, T|O|))` of p. 114
  (`prop_13_holder_max`);
* "letting `j → ∞`" (p. 115): bounded `L^{p_j}` norms with `p_j → ∞` on a finite measure space
  bound the function almost everywhere (`at_ae_le_of_lp_bounded`).

Level (b): Proposition 13 itself (`prop_10_13`). The energy inequality (10.35) comes from testing
the weak form (10.34) with `|π|^{p−2}π`, which needs the chain rule in Sobolev spaces and the
Sobolev–Poincaré inequality on `O`, neither available in Mathlib; time integration turns it into
(10.36) (`eq_10_36` in `BFYAnalyticTechniques.Energy`), and with the interpolation inequality
into (10.37) (`eq_10_37`; the whole chain for real functions of time is
`eq_10_37_of_10_35`). We take (10.37) for every `p_j` as the hypothesis, on a finite
measure space standing for `O × (0, T)` (so `T|O|` is its total mass), and prove the conclusion:
`|π| ≤ max(1, ‖π‖_{L²}) (β(1 + max(1, T|O|)))^{∑ 1/p_h} exp(∑ 2 log p_h/p_h)` almost everywhere.
The hypotheses hold for every constant function on a probability space (`at_prop13_instance`).

The book assumes "the assumptions of Proposition 14", which is stated after Proposition 13 and uses
its conclusion; the intended hypotheses are those of Proposition 12 with `m₀ ∈ L^∞` (see the
corrections).
-/

namespace BFY.AnalyticTechniques

open MeasureTheory Real Filter Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `f ∈ L^P` from integrability of `f^P` for a nonnegative `f` (helper for Hölder). -/
theorem at_memLp_of_integrable_rpow {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf0 : ∀ x, 0 ≤ f x) {P : ℝ} (hP : 0 < P) (hi : Integrable (fun x => f x ^ P) μ) :
    MemLp f (ENNReal.ofReal P) μ := by
  have hq0 : ENNReal.ofReal P ≠ 0 := by simpa using hP
  refine (memLp_norm_rpow_iff hf hq0 ENNReal.ofReal_ne_top).1 ?_
  rw [ENNReal.div_self hq0 ENNReal.ofReal_ne_top, memLp_one_iff_integrable]
  refine hi.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (hf0 x), ENNReal.toReal_ofReal hP.le]

/-- BFY, p. 112 [level (a)]: Young's absorption, pointwise:
`c(r + 1)g ≤ (α/2)g² + (c²/α)(1 + r²)` for `α > 0` (`r = |π|`, `g = |D|π||`). -/
theorem at_young_pointwise {α c r g : ℝ} (hα : 0 < α) :
    c * (r + 1) * g ≤ α / 2 * g ^ 2 + c ^ 2 / α * (1 + r ^ 2) := by
  have h1 : c * (r + 1) * g ≤ α / 2 * g ^ 2 + c ^ 2 / (2 * α) * (r + 1) ^ 2 := by
    have h : 0 ≤ (α * g - c * (r + 1)) ^ 2 / (2 * α) := by positivity
    have e : α / 2 * g ^ 2 + c ^ 2 / (2 * α) * (r + 1) ^ 2 - c * (r + 1) * g =
        (α * g - c * (r + 1)) ^ 2 / (2 * α) := by field_simp; ring
    linarith
  have h2 : c ^ 2 / (2 * α) * (r + 1) ^ 2 ≤ c ^ 2 / α * (1 + r ^ 2) := by
    have e : c ^ 2 / α * (1 + r ^ 2) - c ^ 2 / (2 * α) * (r + 1) ^ 2 =
        c ^ 2 / (2 * α) * (r - 1) ^ 2 := by field_simp; ring
    have : 0 ≤ c ^ 2 / (2 * α) * (r - 1) ^ 2 := by positivity
    linarith
  linarith

/-- BFY, p. 112 [level (a)]: Young's absorption ("by standard estimation"). If
`(1/p) J' + (p−1)α ∫ g²r^{p−2} ≤ (p−1)c ∫ r^{p−2}(r+1)g` (the inequality after testing (10.34) with
`|π|^{p−2}π`, with `r = |π|`, `g = |D|π||`), then
`(1/p) J' + (p−1)(α/2) ∫ g²r^{p−2} ≤ (p−1)(c²/α) ∫ r^{p−2}(1 + r²)`. -/
theorem prop_13_young {r g : α → ℝ} {p α c D : ℝ} (hp : 1 ≤ p) (hα : 0 < α)
    (hr : ∀ x, 0 ≤ r x)
    (hi1 : Integrable (fun x => c * (r x ^ (p - 2) * (r x + 1) * g x)) μ)
    (hi2 : Integrable (fun x => g x ^ 2 * r x ^ (p - 2)) μ)
    (hi3 : Integrable (fun x => r x ^ (p - 2) * (1 + r x ^ 2)) μ)
    (h : 1 / p * D + (p - 1) * α * ∫ x, g x ^ 2 * r x ^ (p - 2) ∂μ ≤
      (p - 1) * c * ∫ x, r x ^ (p - 2) * (r x + 1) * g x ∂μ) :
    1 / p * D + (p - 1) * (α / 2) * ∫ x, g x ^ 2 * r x ^ (p - 2) ∂μ ≤
      (p - 1) * (c ^ 2 / α) * ∫ x, r x ^ (p - 2) * (1 + r x ^ 2) ∂μ := by
  have hmono : ∫ x, c * (r x ^ (p - 2) * (r x + 1) * g x) ∂μ ≤
      ∫ x, (α / 2 * (g x ^ 2 * r x ^ (p - 2)) +
        c ^ 2 / α * (r x ^ (p - 2) * (1 + r x ^ 2))) ∂μ := by
    refine integral_mono hi1 ((hi2.const_mul _).add (hi3.const_mul _)) fun x => ?_
    have hrp : 0 ≤ r x ^ (p - 2) := rpow_nonneg (hr x) _
    have := mul_le_mul_of_nonneg_left (at_young_pointwise (c := c) (r := r x) (g := g x) hα) hrp
    simp only
    nlinarith
  rw [integral_add (hi2.const_mul _) (hi3.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at hmono
  have hp1 : 0 ≤ p - 1 := by linarith
  have := mul_le_mul_of_nonneg_left hmono hp1
  nlinarith

/-- BFY, p. 112 [level (a)]: the chain-rule identity `|D|π||²|π|^{p−2} = (4/p²)|D|π|^{p/2}|²`,
for a function `f > 0` differentiable at `x`: the derivative of `f^{p/2}` is
`(p/2) f^{p/2−1} Df`, and `‖Df‖² f^{p−2} = (4/p²)‖D(f^{p/2})‖²`. -/
theorem prop_13_chain_rule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {f' : E →L[ℝ] ℝ} {x : E} {p : ℝ} (hf : HasFDerivAt f f' x) (hfx : 0 < f x) (hp : 0 < p) :
    HasFDerivAt (fun y => f y ^ (p / 2)) ((p / 2 * f x ^ (p / 2 - 1)) • f') x ∧
      ‖f'‖ ^ 2 * f x ^ (p - 2) = 4 / p ^ 2 * ‖(p / 2 * f x ^ (p / 2 - 1)) • f'‖ ^ 2 := by
  refine ⟨hf.rpow_const (Or.inl hfx.ne'), ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, mul_pow]
  have h2 : (f x ^ (p / 2 - 1)) ^ 2 = f x ^ (p - 2) := by
    rw [← rpow_natCast, ← rpow_mul hfx.le]
    congr 1
    push_cast
    ring
  rw [h2]
  field_simp
  ring

/-- BFY, p. 114 [level (a)]: Hölder's inequality
`∫|π|^{p−2} ≤ (∫|π|^p)^{(p−2)/p} (T|O|)^{2/p}` on a finite measure space of total mass
`T|O|`, for `p > 2`. -/
theorem prop_13_holder [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf0 : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 2 < p) (hi : Integrable (fun x => f x ^ p) μ) :
    ∫ x, f x ^ (p - 2) ∂μ ≤ (∫ x, f x ^ p ∂μ) ^ ((p - 2) / p) * μ.real Set.univ ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have ha : 0 < (p - 2) / p := div_pos (by linarith) hp0
  have hb : 0 < 2 / p := by positivity
  have hab : (p - 2) / p + 2 / p = 1 := by field_simp; ring
  have hH := holderConjugate_one_div ha hb hab
  have hF0 : ∀ x, 0 ≤ f x ^ (p - 2) := fun x => rpow_nonneg (hf0 x) _
  have hFP : ∀ x, (f x ^ (p - 2)) ^ (1 / ((p - 2) / p)) = f x ^ p := fun x => by
    rw [← rpow_mul (hf0 x)]
    congr 1
    have : p - 2 ≠ 0 := by linarith
    field_simp
  have hFm : MemLp (fun x => f x ^ (p - 2)) (ENNReal.ofReal (1 / ((p - 2) / p))) μ := by
    refine at_memLp_of_integrable_rpow (hf.aemeasurable.pow_const _).aestronglyMeasurable hF0
      (by positivity) ?_
    simpa only [hFP] using hi
  have hGm : MemLp (fun _ : α => (1 : ℝ)) (ENNReal.ofReal (1 / (2 / p))) μ := memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hH (Eventually.of_forall hF0)
    (Eventually.of_forall fun _ => zero_le_one) hFm hGm
  simp only [mul_one, one_rpow, integral_const, smul_eq_mul, one_div_one_div, hFP] at h
  exact h

/-- BFY, p. 113 [level (a)]: the interpolation inequality before (10.37), for one time slice:
for `n > 2`, `∫|π|^{p(1+2/n)} ≤ (∫|π|^p)^{2/n} (∫|π|^{pn/(n−2)})^{(n−2)/n}`
(Hölder with exponents `n/(n−2)` and `n/2`). -/
theorem prop_13_interpolation {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (hf0 : ∀ x, 0 ≤ f x)
    {p n : ℝ} (hp : 0 < p) (hn : 2 < n) (hi1 : Integrable (fun x => f x ^ p) μ)
    (hi2 : Integrable (fun x => f x ^ (p * n / (n - 2))) μ) :
    ∫ x, f x ^ (p * (1 + 2 / n)) ∂μ ≤
      (∫ x, f x ^ p ∂μ) ^ (2 / n) * (∫ x, f x ^ (p * n / (n - 2)) ∂μ) ^ ((n - 2) / n) := by
  have hn0 : 0 < n := by linarith
  have ha : 0 < (n - 2) / n := div_pos (by linarith) hn0
  have hb : 0 < 2 / n := by positivity
  have hab : (n - 2) / n + 2 / n = 1 := by field_simp; ring
  have hH := holderConjugate_one_div ha hb hab
  have hF0 : ∀ x, 0 ≤ f x ^ p := fun x => rpow_nonneg (hf0 x) _
  have hG0 : ∀ x, 0 ≤ f x ^ (2 * p / n) := fun x => rpow_nonneg (hf0 x) _
  have hFP : ∀ x, (f x ^ p) ^ (1 / ((n - 2) / n)) = f x ^ (p * n / (n - 2)) := fun x => by
    rw [← rpow_mul (hf0 x)]
    congr 1
    have : n - 2 ≠ 0 := by linarith
    field_simp
  have hGQ : ∀ x, (f x ^ (2 * p / n)) ^ (1 / (2 / n)) = f x ^ p := fun x => by
    rw [← rpow_mul (hf0 x)]
    congr 1
    field_simp
  have hFm : MemLp (fun x => f x ^ p) (ENNReal.ofReal (1 / ((n - 2) / n))) μ := by
    refine at_memLp_of_integrable_rpow (hf.aemeasurable.pow_const _).aestronglyMeasurable hF0
      (by positivity) ?_
    simpa only [hFP] using hi2
  have hGm : MemLp (fun x => f x ^ (2 * p / n)) (ENNReal.ofReal (1 / (2 / n))) μ := by
    refine at_memLp_of_integrable_rpow (hf.aemeasurable.pow_const _).aestronglyMeasurable hG0
      (by positivity) ?_
    simpa only [hGQ] using hi1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hH (Eventually.of_forall hF0)
    (Eventually.of_forall hG0) hFm hGm
  simp only [hFP, hGQ, one_div_one_div] at h
  have hprod : ∀ x, f x ^ p * f x ^ (2 * p / n) = f x ^ (p * (1 + 2 / n)) := fun x => by
    rw [← rpow_add' (hf0 x) (by positivity)]
    congr 1
    ring
  simp only [hprod] at h
  linarith [mul_comm ((∫ x, f x ^ (p * n / (n - 2)) ∂μ) ^ ((n - 2) / n))
    ((∫ x, f x ^ p ∂μ) ^ (2 / n))]

/-- BFY, p. 113 [level (a)]: the interpolation inequality before (10.37), integrated in time:
if for each `t ∈ [0, T]`, `w(t) ≤ y(t)^{2/n} z(t)` (the slice inequality
`prop_13_interpolation`), `0 ≤ y(t) ≤ Y` (`Y = sup_t ∫|π(t)|^p`) and `z(t) ≥ 0`, then
`∫₀ᵀ w ≤ Y^{2/n} ∫₀ᵀ z`. -/
theorem prop_13_interpolation_time {w y z : ℝ → ℝ} {T n Y : ℝ} (hT : 0 ≤ T) (hn : 0 < n)
    (hw : IntervalIntegrable w MeasureTheory.volume 0 T)
    (hz : IntervalIntegrable z MeasureTheory.volume 0 T)
    (hslice : ∀ t ∈ Set.Icc 0 T, w t ≤ y t ^ (2 / n) * z t)
    (hy : ∀ t ∈ Set.Icc 0 T, 0 ≤ y t ∧ y t ≤ Y) (hz0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ z t) :
    ∫ t in (0 : ℝ)..T, w t ≤ Y ^ (2 / n) * ∫ t in (0 : ℝ)..T, z t := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hT hw (hz.const_mul _) fun t ht => ?_
  refine (hslice t ht).trans (mul_le_mul_of_nonneg_right ?_ (hz0 t ht))
  exact rpow_le_rpow (hy t ht).1 (hy t ht).2 (by positivity)

/-- BFY, (10.35)–(10.37), pp. 113–114 [level (a)]: the chain from the energy inequality to
(10.37), for real functions of time. With `J(t) = ∫|π(t)|^p` (`J(0) = 0`),
`S(t) = (∫|π(t)|^{pn/(n−2)})^{(n−2)/n}`, `R(t) = βp²∫|π(t)|^{p−2}(1 + |π(t)|²)` and
`W(t) = ∫|π(t)|^{p(1+2/n)}`: if `J' + S ≤ R` on `[0, T]` (10.35) and `W ≤ J^{2/n} S` (the slice
interpolation `prop_13_interpolation`), then `∫₀ᵀ W ≤ (2∫₀ᵀ R)^{1+2/n}`, i.e. (10.37) with `β`
replaced by `2β`. -/
theorem eq_10_37_of_10_35 {J J' S R W : ℝ → ℝ} {T n : ℝ} (hT : 0 ≤ T) (hn : 0 < n)
    (hJ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt J (J' t) (Set.Icc 0 T) t) (hJ00 : J 0 = 0)
    (hJ0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ J t) (hS : Continuous S) (hR : Continuous R)
    (hW : Continuous W) (hS0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ S t) (hR0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ R t)
    (h35 : ∀ t ∈ Set.Icc 0 T, J' t + S t ≤ R t)
    (hslice : ∀ t ∈ Set.Icc 0 T, W t ≤ J t ^ (2 / n) * S t) :
    ∫ t in (0 : ℝ)..T, W t ≤ (2 * ∫ t in (0 : ℝ)..T, R t) ^ (1 + 2 / n) := by
  have h36 := eq_10_36 hJ hJ00 hJ0 hS hR hS0 hR0 h35
  set Rb := 2 * ∫ t in (0 : ℝ)..T, R t with hRb
  have hSint : 0 ≤ ∫ t in (0 : ℝ)..T, S t := intervalIntegral.integral_nonneg hT hS0
  have hT0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hJb : ∀ t ∈ Set.Icc 0 T, J t ≤ Rb := fun t ht => by linarith [h36 t ht]
  have hSb : ∫ t in (0 : ℝ)..T, S t ≤ Rb := by linarith [h36 0 hT0, hJ0 0 hT0]
  have hRb0 : 0 ≤ Rb := hSint.trans hSb
  have h1 := prop_13_interpolation_time hT hn (hW.intervalIntegrable 0 T)
    (hS.intervalIntegrable 0 T) hslice (fun t ht => ⟨hJ0 t ht, hJb t ht⟩) hS0
  have hpos : (1 : ℝ) + 2 / n ≠ 0 := by positivity
  rw [rpow_add' hRb0 hpos, rpow_one]
  calc ∫ t in (0 : ℝ)..T, W t ≤ Rb ^ (2 / n) * ∫ t in (0 : ℝ)..T, S t := h1
    _ ≤ Rb ^ (2 / n) * Rb := mul_le_mul_of_nonneg_left hSb (by positivity)
    _ = Rb * Rb ^ (2 / n) := by ring

/-- BFY, p. 114 [level (a)]: for `p ≥ 2`, on a finite measure space of total mass `V = T|O|`,
`∫|π|^{p−2}(1 + |π|²) ≤ max(1, ∫|π|^p) (1 + max(1, T|O|))`. -/
theorem prop_13_holder_max [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf0 : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 2 ≤ p) (hi : Integrable (fun x => f x ^ p) μ)
    (hi2 : Integrable (fun x => f x ^ (p - 2)) μ) :
    ∫ x, f x ^ (p - 2) * (1 + f x ^ 2) ∂μ ≤
      max 1 (∫ x, f x ^ p ∂μ) * (1 + max 1 (μ.real Set.univ)) := by
  have hsplit : ∀ x, f x ^ (p - 2) * (1 + f x ^ 2) = f x ^ (p - 2) + f x ^ p := fun x => by
    rw [mul_add, mul_one, ← rpow_natCast, ← rpow_add' (hf0 x) (by norm_num; linarith)]
    norm_num
  simp only [hsplit]
  rw [integral_add hi2 hi]
  set A := ∫ x, f x ^ p ∂μ
  set V := μ.real Set.univ
  have hA0 : 0 ≤ A := integral_nonneg fun x => rpow_nonneg (hf0 x) _
  have hV0 : 0 ≤ V := measureReal_nonneg
  have h1 : ∫ x, f x ^ (p - 2) ∂μ ≤ max 1 A * max 1 V := by
    rcases eq_or_lt_of_le hp with h | h
    · subst h
      simp only [sub_self, rpow_zero, integral_const, smul_eq_mul, mul_one]
      exact (le_max_right 1 V).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · refine (prop_13_holder hf hf0 h hi).trans ?_
      exact mul_le_mul (at_rpow_sub_two_div_le_max hA0 hp) (at_rpow_two_div_le_max hV0 hp)
        (by positivity) (by positivity)
  nlinarith [le_max_right 1 A]

/-- BFY, p. 115 [level (a)]: "letting `j → ∞`". On a finite measure space, if
`(∫|f|^{q_j})^{1/q_j} ≤ B` for exponents `q_j > 0` tending to `∞`, then `|f| ≤ B` almost
everywhere. -/
theorem at_ae_le_of_lp_bounded [IsFiniteMeasure μ] {f : α → ℝ} {q : ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hq : ∀ j, 0 < q j) (hqt : Tendsto q atTop atTop)
    (hi : ∀ j, Integrable (fun x => |f x| ^ q j) μ)
    (hbd : ∀ j, (∫ x, |f x| ^ q j ∂μ) ^ (1 / q j) ≤ B) : ∀ᵐ x ∂μ, |f x| ≤ B := by
  -- each level set `{B + δ ≤ |f|}` is null
  have hnull : ∀ δ : ℝ, 0 < δ → μ {x | B + δ ≤ |f x|} = 0 := by
    intro δ hδ
    have hBd : 0 < B + δ := by linarith
    set r := B / (B + δ)
    have hr0 : 0 ≤ r := div_nonneg hB hBd.le
    have hr1 : r < 1 := (div_lt_one hBd).2 (by linarith)
    have hle : ∀ j, μ.real {x | B + δ ≤ |f x|} ≤ r ^ q j := by
      intro j
      have hI0 : 0 ≤ ∫ x, |f x| ^ q j ∂μ := integral_nonneg fun x => rpow_nonneg (abs_nonneg _) _
      have hI : ∫ x, |f x| ^ q j ∂μ ≤ B ^ q j := by
        have := rpow_le_rpow (by positivity) (hbd j) (hq j).le
        rwa [← rpow_mul hI0, one_div_mul_cancel (hq j).ne', rpow_one] at this
      have hcheb := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun x => rpow_nonneg (abs_nonneg (f x)) (q j)) (hi j)
        ((B + δ) ^ q j)
      have hsub : {x | B + δ ≤ |f x|} ⊆ {x | (B + δ) ^ q j ≤ |f x| ^ q j} := fun x hx =>
        rpow_le_rpow hBd.le hx (hq j).le
      have hpos : 0 < (B + δ) ^ q j := rpow_pos_of_pos hBd _
      have hm := measureReal_mono (μ := μ) hsub
      have : (B + δ) ^ q j * μ.real {x | B + δ ≤ |f x|} ≤ B ^ q j := by
        nlinarith [mul_le_mul_of_nonneg_left hm hpos.le]
      rw [div_rpow hB hBd.le, le_div_iff₀ hpos]
      linarith
    have ht : Tendsto (fun j => r ^ q j) atTop (𝓝 0) :=
      (tendsto_rpow_atTop_of_base_lt_one r (by linarith) hr1).comp hqt
    have h0 : μ.real {x | B + δ ≤ |f x|} ≤ 0 := ge_of_tendsto' ht hle
    exact (measureReal_eq_zero_iff).1 (le_antisymm h0 measureReal_nonneg)
  have hU : {x | ¬ |f x| ≤ B} ⊆ ⋃ k : ℕ, {x | B + 1 / ((k : ℝ) + 1) ≤ |f x|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, not_le] at hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
    exact Set.mem_iUnion.2 ⟨k, by simp only [Set.mem_ofPred_eq]; linarith⟩
  rw [ae_iff]
  exact measure_mono_null hU (measure_iUnion_null fun k => hnull _ (by positivity))

/-- BFY, Proposition 13, pp. 112–115 [level (b)]. On a finite measure space (standing for
`O × (0, T)`, total mass `T|O|`), let `a = 1 + 2/n` with `n > 2`, `p_j = 2aʲ`, `β ≥ 1`, and let
`π` have all moments `∫|π|^q`, `q ≥ 0`, finite. If (10.37) holds for every `p_j`,
`∫|π|^{p_j a} ≤ (βp_j²)^a (∫|π|^{p_j−2}(1 + |π|²))^a`, then almost everywhere
`|π| ≤ max(1, ‖π‖_{L²}) (β(1 + max(1, T|O|)))^{∑ 1/p_h} exp(∑ 2 log p_h/p_h)`. -/
theorem prop_10_13 [IsFiniteMeasure μ] {w : α → ℝ} (hw : AEStronglyMeasurable w μ)
    {n β : ℝ} (hn : 2 < n) (hβ : 1 ≤ β)
    (hint : ∀ q : ℝ, 0 ≤ q → Integrable (fun x => |w x| ^ q) μ)
    (h37 : ∀ j : ℕ, ∫ x, |w x| ^ (at_moserP (1 + 2 / n) j * (1 + 2 / n)) ∂μ ≤
      (β * at_moserP (1 + 2 / n) j ^ 2) ^ (1 + 2 / n) *
        (∫ x, |w x| ^ (at_moserP (1 + 2 / n) j - 2) * (1 + |w x| ^ 2) ∂μ) ^ (1 + 2 / n)) :
    ∀ᵐ x ∂μ, |w x| ≤ max 1 ((∫ x, |w x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) *
      (β * (1 + max 1 (μ.real Set.univ))) ^ (∑' h, 1 / at_moserP (1 + 2 / n) h) *
      exp (∑' h, 2 * Real.log (at_moserP (1 + 2 / n) h) / at_moserP (1 + 2 / n) h) := by
  set a : ℝ := 1 + 2 / n with ha_def
  have hn0 : 0 < n := by linarith
  have ha1 : 1 < a := by rw [ha_def]; linarith [div_pos two_pos hn0]
  have ha0 : 0 < a := by linarith
  set p : ℕ → ℝ := at_moserP a with hp_def
  have hp2 : ∀ j, 2 ≤ p j := at_two_le_moserP ha1.le
  have hp0 : ∀ j, 0 < p j := at_moserP_pos ha0
  set V := μ.real Set.univ
  set C : ℝ := 1 + max 1 V with hC_def
  have hC : 1 ≤ C := by rw [hC_def]; linarith [le_max_left 1 V]
  set A : ℕ → ℝ := fun j => ∫ x, |w x| ^ p j ∂μ with hA_def
  have hA0 : ∀ j, 0 ≤ A j := fun j => integral_nonneg fun x => rpow_nonneg (abs_nonneg _) _
  set z : ℕ → ℝ := fun j => max 1 (A j ^ (1 / p j)) with hz_def
  have habs : AEStronglyMeasurable (fun x => |w x|) μ := hw.norm
  -- the step (10.38) ⇒ (10.39)
  have hstep : ∀ j, z (j + 1) ≤ (β * C) ^ (1 / p j) * p j ^ (2 / p j) * z j := by
    intro j
    set I := ∫ x, |w x| ^ (p j - 2) * (1 + |w x| ^ 2) ∂μ
    have hI0 : 0 ≤ I := integral_nonneg fun x =>
      mul_nonneg (rpow_nonneg (abs_nonneg _) _) (by positivity)
    have hIC : I ≤ max 1 (A j) * C :=
      prop_13_holder_max habs (fun x => abs_nonneg _) (hp2 j) (hint _ (hp0 j).le)
        (hint _ (by linarith [hp2 j]))
    have hW0 : 0 ≤ ∫ x, |w x| ^ (p j * a) ∂μ :=
      integral_nonneg fun x => rpow_nonneg (abs_nonneg _) _
    have h38 := eq_10_38 hn0 (by linarith) (hp0 j) hW0 hI0 (h37 j)
    have hsucc : p (j + 1) = p j * a := at_moserP_succ a j
    have h38' : A (j + 1) ^ (1 / p (j + 1)) ≤ β ^ (1 / p j) * p j ^ (2 / p j) * I ^ (1 / p j) := by
      simp only [hA_def, hsucc]
      exact h38
    exact at_moser_step hβ (hp2 j) (hA0 j) hI0 hC h38' hIC
  have hz0 : ∀ j, 0 ≤ z j := fun j => le_trans zero_le_one (le_max_left _ _)
  have hbound := at_moser_bound ha1 (by nlinarith : 1 ≤ β * C) hz0 hstep
  set Bd := z 0 * (β * C) ^ (∑' h, 1 / p h) *
    exp (∑' h, 2 * Real.log (p h) / p h) with hBd
  have hBd0 : 0 ≤ Bd := le_trans (hz0 0) (hbound 0)
  have hqt : Tendsto p atTop atTop := by
    simp only [hp_def]
    exact (tendsto_pow_atTop_atTop_of_one_lt ha1).const_mul_atTop two_pos
  have hfin := at_ae_le_of_lp_bounded (f := w) hBd0 hp0 hqt (fun j => hint _ (hp0 j).le)
    (fun j => (le_max_right _ _).trans (hbound j))
  have hp00 : p 0 = 2 := by simp [hp_def, at_moserP]
  have hz00 : z 0 = max 1 ((∫ x, |w x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) := by
    simp only [hz_def, hA_def, hp00]
  rw [hz00] at hBd
  rw [hBd] at hfin
  exact hfin

/-- BFY, Proposition 13, p. 112 [level (b)]: the hypotheses of `prop_10_13` are satisfiable by a
nonzero function: on any probability space, a constant `π ≡ c` has all moments and satisfies
(10.37) for every `p_j` when `β ≥ 1`. -/
theorem at_prop13_instance [IsProbabilityMeasure μ] (c : ℝ) {n β : ℝ} (hn : 2 < n)
    (hβ : 1 ≤ β) :
    (∀ q : ℝ, 0 ≤ q → Integrable (fun _ : α => |c| ^ q) μ) ∧
    ∀ j : ℕ, ∫ _ : α, |c| ^ (at_moserP (1 + 2 / n) j * (1 + 2 / n)) ∂μ ≤
      (β * at_moserP (1 + 2 / n) j ^ 2) ^ (1 + 2 / n) *
        (∫ _ : α, |c| ^ (at_moserP (1 + 2 / n) j - 2) * (1 + |c| ^ 2) ∂μ) ^ (1 + 2 / n) := by
  refine ⟨fun q _ => integrable_const _, fun j => ?_⟩
  have hn0 : 0 < n := by linarith
  have ha : 0 < 1 + 2 / n := by positivity
  set p := at_moserP (1 + 2 / n) j
  have hp2 : 2 ≤ p := at_two_le_moserP (by linarith [div_pos two_pos hn0]) j
  simp only [integral_const, probReal_univ, one_smul]
  have hc := abs_nonneg c
  have h1 : |c| ^ p ≤ β * p ^ 2 * (|c| ^ (p - 2) * (1 + |c| ^ 2)) := by
    have hsplit : |c| ^ p = |c| ^ (p - 2) * |c| ^ 2 := by
      rw [← rpow_natCast, ← rpow_add' hc (by norm_num; linarith)]
      norm_num
    have hq : 0 ≤ |c| ^ (p - 2) := rpow_nonneg hc _
    have hbp : 1 ≤ β * p ^ 2 := by nlinarith
    rw [hsplit]
    calc |c| ^ (p - 2) * |c| ^ 2 ≤ |c| ^ (p - 2) * (1 + |c| ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hq
      _ ≤ β * p ^ 2 * (|c| ^ (p - 2) * (1 + |c| ^ 2)) :=
          le_mul_of_one_le_left (by positivity) hbp
  rw [rpow_mul hc, ← mul_rpow (by positivity) (by positivity)]
  exact rpow_le_rpow (rpow_nonneg hc _) h1 ha.le

end BFY.AnalyticTechniques
