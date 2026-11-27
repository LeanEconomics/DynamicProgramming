/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin

/-!
# Decentralization: Kehoe–Levine and Alvarez–Jermann

LS, §22.14–§22.15, pp. 975–979. Kehoe and Levine add the participation constraints (22.2.1) to the
Arrow–Debreu budget constraints (22.14.1); Alvarez and Jermann price Arrow securities by the
kernel (22.15.3), the larger of the two households' marginal rates of substitution.

Proved: on any finite set of histories, a budget set (22.14.1a) restricted by participation
constraints with concave `u` is **convex** (`dc_KL_budget_convex`), the property the text uses to
invoke the second welfare theorem; the kernel (22.15.3) is at least each household's marginal rate
of substitution (`eq_22_15_3`); with two households sharing a unit endowment the larger of the two
ratios of marginal utilities is `≥ 1`, and `> 1` exactly when consumption moves (`dc_max_ratio`),
so the risk-free rate is at most `β⁻¹`, and strictly below `β⁻¹` when some participation
constraint binds with positive probability (`dc_rate_le`, `dc_rate_lt`); the bond price in the
two-state stationary allocation is `β · ½[1 + u'(1 − c)/u'(c)]` (`dc_two_state_kernel`); and
footnote 14: at the book's own inputs `(β, γ, c) = (.85, 1.1, .536)` the kernel gives a risk-free
rate between `1.02` and `β⁻¹`, so the printed `1.0146` is wrong (`dc_footnote_14`).

Not formalised (beyond the text, deferred): the existence of the Kehoe–Levine and Alvarez–Jermann
equilibria and the second welfare theorem in the infinite-dimensional commodity space.
-/

namespace LS.NoCommitment

open Finset

/-- LS, §22.14, p. 975: on a finite set `ι` of histories, the budget set (22.14.1a) restricted by
the participation constraints `Σ_{h'} w_h(h') [u(c(h')) − u(y(h'))] ≥ 0` (one for each history `h`,
with nonnegative discounted probabilities `w_h`) is convex when `u` is concave on a convex set
`D` of consumption levels. -/
theorem dc_KL_budget_convex {ι : Type*} [Fintype ι] {u : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hu : ConcaveOn ℝ D u) (q y : ι → ℝ) (w : ι → ι → ℝ) (hw : ∀ h h', 0 ≤ w h h') :
    Convex ℝ {c : ι → ℝ | (∀ h, c h ∈ D) ∧ ∑ h, q h * c h ≤ ∑ h, q h * y h ∧
      ∀ h, 0 ≤ ∑ h', w h h' * (u (c h') - u (y h'))} := by
  intro c hc c' hc' a b ha hb hab
  obtain ⟨hcD, hcb, hcp⟩ := hc
  obtain ⟨hcD', hcb', hcp'⟩ := hc'
  refine ⟨fun h => hD (hcD h) (hcD' h) ha hb hab, ?_, fun h => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : ∑ h, q h * (a * c h + b * c' h) =
        a * ∑ h, q h * c h + b * ∑ h, q h * c' h := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun h _ => by ring
    rw [this]
    have h1 := mul_le_mul_of_nonneg_left hcb ha
    have h2 := mul_le_mul_of_nonneg_left hcb' hb
    have h3 : a * ∑ h, q h * y h + b * ∑ h, q h * y h = ∑ h, q h * y h := by
      rw [← add_mul, hab, one_mul]
    linarith
  · have hconc : ∀ h', a * u (c h') + b * u (c' h') ≤ u (a * c h' + b * c' h') := fun h' => by
      have := hu.2 (hcD h') (hcD' h') ha hb hab
      simpa [smul_eq_mul] using this
    have hstep : ∑ h', w h h' * (a * (u (c h') - u (y h')) + b * (u (c' h') - u (y h'))) ≤
        ∑ h', w h h' * (u ((a • c + b • c') h') - u (y h')) := by
      refine sum_le_sum fun h' _ => mul_le_mul_of_nonneg_left ?_ (hw h h')
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hconc h'
      have hab' : a * u (y h') + b * u (y h') = u (y h') := by rw [← add_mul, hab, one_mul]
      linarith
    have : ∑ h', w h h' * (a * (u (c h') - u (y h')) + b * (u (c' h') - u (y h'))) =
        a * ∑ h', w h h' * (u (c h') - u (y h')) + b * ∑ h', w h h' * (u (c' h') - u (y h')) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun h' _ => by ring
    rw [this] at hstep
    have := hcp h
    have := hcp' h
    nlinarith

/-- LS, (22.15.3), p. 977: the Alvarez–Jermann kernel
`q(X'|X) = max_i β u'(cᵢ')/u'(cᵢ) Π(X'|X)` is at least each household's marginal rate of
substitution, with equality for the household whose constraint does not bind. -/
theorem eq_22_15_3 {β pr m1 m2 : ℝ} (hβ : 0 ≤ β) (hpr : 0 ≤ pr) :
    β * m1 * pr ≤ β * max m1 m2 * pr ∧ β * m2 * pr ≤ β * max m1 m2 * pr := by
  refine ⟨?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ) hpr
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ) hpr

/-- LS, p. 978: with consumptions `c, 1 − c` today and `c', 1 − c'` tomorrow and `u'` positive and
strictly decreasing on `(0, 1)`, the larger ratio of marginal utilities is at least `1`, and
strictly larger than `1` when `c' ≠ c` (a participation constraint binds). -/
theorem dc_max_ratio {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hanti : StrictAntiOn du (Set.Ioo 0 1)) {c c' : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hc' : c' ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ max (du c' / du c) (du (1 - c') / du (1 - c)) ∧
      (c' ≠ c → 1 < max (du c' / du c) (du (1 - c') / du (1 - c))) := by
  have m1 : 1 - c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have m2 : 1 - c' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc'.2], by linarith [hc'.1]⟩
  have p1 := hpos c hc
  have p2 := hpos _ m1
  have hstrict : c' ≠ c → 1 < max (du c' / du c) (du (1 - c') / du (1 - c)) := by
    intro hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_max_of_lt_left ((one_lt_div p1).mpr (hanti hc' hc h))
    · exact lt_max_of_lt_right ((one_lt_div p2).mpr (hanti m2 m1 (by linarith)))
  refine ⟨?_, hstrict⟩
  by_cases hne : c' = c
  · subst hne
    rw [div_self p1.ne']
    exact le_max_left _ _
  · exact (hstrict hne).le

/-- LS, p. 978: if every next-period state has kernel `q_j = β p_j m_j` with `m_j ≥ 1`, the
risk-free rate `R = 1/Σ_j q_j` is at most `β⁻¹`. -/
theorem dc_rate_le {S : ℕ} {β : ℝ} (hβ : 0 < β) {p m : Fin S → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hsum : ∑ j, p j = 1) (hm : ∀ j, 1 ≤ m j) : 1 / ∑ j, β * p j * m j ≤ 1 / β := by
  have h : β ≤ ∑ j, β * p j * m j := by
    calc β = ∑ j, β * p j * 1 := by simp only [mul_one]; rw [← mul_sum, hsum, mul_one]
      _ ≤ ∑ j, β * p j * m j :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j) (mul_nonneg hβ.le (hp j))
  exact one_div_le_one_div_of_le hβ h

/-- LS, p. 978–979: if moreover some state with positive probability has `m_j > 1` (a binding
participation constraint), the risk-free rate is strictly below `β⁻¹`: interest rates are lower
than with complete markets. -/
theorem dc_rate_lt {S : ℕ} {β : ℝ} (hβ : 0 < β) {p m : Fin S → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hsum : ∑ j, p j = 1) (hm : ∀ j, 1 ≤ m j) {j₀ : Fin S} (hj₀ : 0 < p j₀) (hm₀ : 1 < m j₀) :
    1 / ∑ j, β * p j * m j < 1 / β := by
  have h : β < ∑ j, β * p j * m j := by
    calc β = ∑ j, β * p j * 1 := by simp only [mul_one]; rw [← mul_sum, hsum, mul_one]
      _ < ∑ j, β * p j * m j :=
          sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hm j) (mul_nonneg hβ.le (hp j)))
            ⟨j₀, mem_univ _, mul_lt_mul_of_pos_left hm₀ (mul_pos hβ hj₀)⟩
  exact one_div_lt_one_div_of_lt hβ h

/-- LS, footnote 14, p. 978, and Exercise 22.5(i), p. 984: in the two-state stationary allocation
(the household with the binding constraint consumes `c > ½`), the kernel is `β · ½ · 1` for the
same state tomorrow and `β · ½ · u'(1 − c)/u'(c)` for the other state, so the bond price is
`β · ½[1 + u'(1 − c)/u'(c)]`. -/
theorem dc_two_state_kernel {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hanti : StrictAntiOn du (Set.Ioo 0 1)) {β c : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1) :
    β * (1 / 2) * max (du c / du c) (du (1 - c) / du (1 - c)) +
        β * (1 / 2) * max (du (1 - c) / du c) (du c / du (1 - c)) =
      β * (1 / 2) * (1 + du (1 - c) / du c) := by
  have m1 : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hc1⟩
  have m2 : 1 - c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have p1 := hpos c m1
  have p2 := hpos _ m2
  have h := hanti m2 m1 (by linarith)
  rw [div_self p1.ne', div_self p2.ne', max_self]
  rw [max_eq_left]
  · ring
  · rw [div_le_div_iff₀ p2 p1]
    nlinarith

/-- LS, footnote 14, p. 978: with `u'(x) = x^{−γ}` and the book's inputs `β = .85`, `γ = 1.1`,
`c = .536`, the bond price `β · ½[1 + (c/(1 − c))^γ]` lies in `(.85, .9775)`, so the risk-free
rate lies in `(1.02, β⁻¹)`; the printed value `1.0146` is not attained (the kernel gives about
`1.083`). -/
theorem dc_footnote_14 :
    let q := (0.85 : ℝ) * (1 / 2) * (1 + (0.536 / 0.464 : ℝ) ^ (1.1 : ℝ))
    1.02 < 1 / q ∧ 1 / q < 1 / 0.85 ∧ 1 / q ≠ 1.0146 := by
  intro q
  have hx : (0.536 / 0.464 : ℝ) = 67 / 58 := by norm_num
  have hlo : 1 < (67 / 58 : ℝ) ^ (1.1 : ℝ) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have hhi : (67 / 58 : ℝ) ^ (1.1 : ℝ) < 1.3 := by
    have e1 : (67 / 58 : ℝ) ^ (1.1 : ℝ) = ((67 / 58 : ℝ) ^ (11 : ℕ)) ^ ((10 : ℕ)⁻¹ : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have e2 : (1.3 : ℝ) = ((1.3 : ℝ) ^ (10 : ℕ)) ^ ((10 : ℕ)⁻¹ : ℝ) :=
      (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
    rw [e1, e2]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
  have hq : q = 0.85 * (1 / 2) * (1 + (67 / 58 : ℝ) ^ (1.1 : ℝ)) := by
    simp only [q, hx]
  have hq1 : 0.85 < q := by rw [hq]; nlinarith
  have hq2 : q < 0.9775 := by rw [hq]; nlinarith
  have hq0 : 0 < q := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_one_div (by norm_num) hq0]; linarith
  · exact one_div_lt_one_div_of_lt (by norm_num) hq1
  · intro h
    have : q = 1 / 1.0146 := by
      rw [← h, one_div_one_div]
    rw [this] at hq2
    norm_num at hq2

end LS.NoCommitment
