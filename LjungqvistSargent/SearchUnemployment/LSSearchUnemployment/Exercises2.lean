/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.Exercises1
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Exercises 6.4–6.7: Markov offers, choosing the number of offers, the Mortensen externality,
and variable labor supply (LS, pp. 207–209)

* Exercise 6.4: the number of offers follows a Markov chain `P` on `N` states and the best of
  `n` offers has law `ψₙ`. The continuation values `Q(n)` are the fixed point of a
  `β`-contraction on `ℝᴺ` (`ex64_contracting`); `v(w, n) = max{w/(1 − β), Q(n)}` solves the
  Bellman equation (`exercise_6_4_a`), and the policy is a reservation wage
  `w̄(n) = (1 − β)Q(n)` depending on the current number of offers (`exercise_6_4_b`).
* Exercise 6.5: choosing `n` at cost `k(n)` from a finite menu. The value
  `Q = maxₙ{−k(n) + ∫ max{w/(1 − β), c + βQ} dψₙ}` is the fixed point of a `β`-contraction
  (`ex65_contracting`); an optimal `n` exists and offers are accepted iff
  `w ≥ (1 − β)(c + βQ)`, whatever `n` was chosen (`exercise_6_5`).
* Exercise 6.6: with `B(s)` the expected value of a match given total search resources
  `s = c₁ + c₂`, the Nash first-order condition is `B′(s) = 1` (`exercise_6_6_a`), the planner's
  is `B′(s) = λ` (`exercise_6_6_b`); with `B′` strictly decreasing the Nash equilibrium devotes
  strictly fewer resources to search (`exercise_6_6_c`).
* Exercise 6.7: once employed at `w`, the worker faces the same static problem
  `U(w) = max_{l ∈ [0, 1]} u(w(1 − l), l)` every period: a constant plan at a static maximiser is
  optimal, with value `U(w)/(1 − β)`, and when the maximiser is unique every optimal plan works the
  same hours each period (`exercise_6_7_hours`); `U` is nondecreasing, so the acceptance set is
  an upper set: the reservation-wage property (`exercise_6_7_reservation`).

Departures. In Exercise 6.6 the book asks to "argue"; the argument is made precise for the
reduced problem in which `B` collects the continuation values (the dynamic Bellman equations of
parts a and b reduce to it once the values are fixed), assuming `B` differentiable and strictly
concave, which the book leaves implicit. In Exercise 6.5 the menu of `n` is finite.
-/

namespace LS.SearchUnemployment

open MeasureTheory Set Filter Topology

/-! ## Exercise 6.4 -/

/-- Exercise 6.4: `T(Q)(n) = c + β ∑ₘ Pₙₘ ∫ max{w/(1 − β), Q(m)} dψₘ`. -/
noncomputable def ex64T {N : ℕ} (ψ : Fin N → Measure ℝ) (P : Fin N → Fin N → ℝ) (c β : ℝ)
    (Q : Fin N → ℝ) (n : Fin N) : ℝ :=
  c + β * ∑ m, P n m * ∫ x, max (x / (1 - β)) (Q m) ∂(ψ m)

/-- LS, Exercise 6.4(a), p. 207: for a stochastic matrix `P` the Bellman map is a
`β`-contraction. -/
theorem ex64_contracting {N : ℕ} {ψ : Fin N → Measure ℝ} [∀ m, IsProbabilityMeasure (ψ m)]
    (hi : ∀ m, Integrable id (ψ m)) {P : Fin N → Fin N → ℝ} (hP0 : ∀ n m, 0 ≤ P n m)
    (hP1 : ∀ n, ∑ m, P n m = 1) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith ⟨β, hβ0⟩ (ex64T ψ P c β) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun Q Q' => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun n => ?_
  rw [Real.dist_eq, ex64T, ex64T, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg hβ0, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ hβ0
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m, |P n m * ∫ x, max (x / (1 - β)) (Q m) ∂(ψ m) -
        P n m * ∫ x, max (x / (1 - β)) (Q' m) ∂(ψ m)|
      ≤ ∑ m, P n m * dist Q Q' := Finset.sum_le_sum fun m _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hP0 n m)]
        refine mul_le_mul_of_nonneg_left ?_ (hP0 n m)
        refine (ex_integral_max_lip ((hi m).div_const _) _ _).trans ?_
        rw [← Real.dist_eq]
        exact dist_le_pi_dist Q Q' m
    _ = dist Q Q' := by rw [← Finset.sum_mul, hP1, one_mul]

/-- Exercise 6.4: the continuation values `Q(n)`. -/
noncomputable def ex64Q {N : ℕ} (ψ : Fin N → Measure ℝ) [∀ m, IsProbabilityMeasure (ψ m)]
    (hi : ∀ m, Integrable id (ψ m)) {P : Fin N → Fin N → ℝ} (hP0 : ∀ n m, 0 ≤ P n m)
    (hP1 : ∀ n, ∑ m, P n m = 1) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : Fin N → ℝ :=
  ContractingWith.fixedPoint _ (ex64_contracting hi hP0 hP1 c hβ0 hβ1)

/-- LS, Exercise 6.4(a), p. 207: `v(w, n) = max{w/(1 − β), Q(n)}` solves the Bellman equation
`v(w, n) = max{w/(1 − β), c + β ∑ₘ Pₙₘ ∫ v(w′, m) dψₘ(w′)}`. -/
theorem exercise_6_4_a {N : ℕ} {ψ : Fin N → Measure ℝ} [∀ m, IsProbabilityMeasure (ψ m)]
    (hi : ∀ m, Integrable id (ψ m)) {P : Fin N → Fin N → ℝ} (hP0 : ∀ n m, 0 ≤ P n m)
    (hP1 : ∀ n, ∑ m, P n m = 1) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ)
    (n : Fin N) :
    let v := fun (w : ℝ) (m : Fin N) => max (w / (1 - β)) (ex64Q ψ hi hP0 hP1 c hβ0 hβ1 m)
    v w n = max (w / (1 - β)) (c + β * ∑ m, P n m * ∫ x, v x m ∂(ψ m)) := by
  intro v
  have h := ContractingWith.fixedPoint_isFixedPt (ex64_contracting hi hP0 hP1 c hβ0 hβ1)
  have hn : ex64T ψ P c β (ex64Q ψ hi hP0 hP1 c hβ0 hβ1) n = ex64Q ψ hi hP0 hP1 c hβ0 hβ1 n :=
    congrFun h n
  change max _ _ = max _ _
  rw [← hn]
  rfl

/-- LS, Exercise 6.4(b), p. 207: the optimal policy is a reservation wage
`w̄(n) = (1 − β)Q(n)` that depends on the number of offers received this period. -/
theorem exercise_6_4_b {N : ℕ} {ψ : Fin N → Measure ℝ} [∀ m, IsProbabilityMeasure (ψ m)]
    (hi : ∀ m, Integrable id (ψ m)) {P : Fin N → Fin N → ℝ} (hP0 : ∀ n m, 0 ≤ P n m)
    (hP1 : ∀ n, ∑ m, P n m = 1) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ)
    (n : Fin N) :
    (c + β * ∑ m, P n m * ∫ x, max (x / (1 - β)) (ex64Q ψ hi hP0 hP1 c hβ0 hβ1 m) ∂(ψ m) ≤
        w / (1 - β) ↔ (1 - β) * ex64Q ψ hi hP0 hP1 c hβ0 hβ1 n ≤ w) := by
  have h := ContractingWith.fixedPoint_isFixedPt (ex64_contracting hi hP0 hP1 c hβ0 hβ1)
  have hn : ex64T ψ P c β (ex64Q ψ hi hP0 hP1 c hβ0 hβ1) n = ex64Q ψ hi hP0 hP1 c hβ0 hβ1 n :=
    congrFun h n
  rw [ex64T] at hn
  rw [hn, le_div_iff₀ (sub_pos.2 hβ1), mul_comm]

/-! ## Exercise 6.5 -/

/-- Exercise 6.5: `T(Q) = maxₙ {−k(n) + ∫ max{w/(1 − β), c + βQ} dψₙ}` over a finite menu. -/
noncomputable def ex65T {M : ℕ} (ψ : Fin (M + 1) → Measure ℝ) (k : Fin (M + 1) → ℝ)
    (c β Q : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n => -k n + ∫ x, max (x / (1 - β)) (c + β * Q) ∂(ψ n)

/-- LS, Exercise 6.5, p. 208: the Bellman map for choosing the number of offers is a
`β`-contraction. -/
theorem ex65_contracting {M : ℕ} {ψ : Fin (M + 1) → Measure ℝ}
    [∀ m, IsProbabilityMeasure (ψ m)] (hi : ∀ m, Integrable id (ψ m)) (k : Fin (M + 1) → ℝ)
    (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith ⟨β, hβ0⟩ (ex65T ψ k c β) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun Q Q' => ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  change _ ≤ β * _
  have hb : ∀ n (a b : ℝ), -k n + ∫ x, max (x / (1 - β)) (c + β * a) ∂(ψ n) ≤
      -k n + ∫ x, max (x / (1 - β)) (c + β * b) ∂(ψ n) + β * |a - b| := fun n a b => by
    have h := ex_integral_max_lip (g := fun x => x / (1 - β)) ((hi n).div_const (1 - β))
      (c + β * a) (c + β * b)
    rw [show c + β * a - (c + β * b) = β * (a - b) by ring, abs_mul, abs_of_nonneg hβ0] at h
    linarith [le_abs_self (∫ x, max (x / (1 - β)) (c + β * a) ∂(ψ n) -
      ∫ x, max (x / (1 - β)) (c + β * b) ∂(ψ n))]
  have h1 : ex65T ψ k c β Q ≤ ex65T ψ k c β Q' + β * |Q - Q'| :=
    Finset.sup'_le _ _ fun n _ => (hb n Q Q').trans
      (add_le_add (Finset.le_sup' (fun n => -k n +
        ∫ x, max (x / (1 - β)) (c + β * Q') ∂(ψ n)) (Finset.mem_univ n)) le_rfl)
  have h2 : ex65T ψ k c β Q' ≤ ex65T ψ k c β Q + β * |Q - Q'| := by
    rw [abs_sub_comm]
    exact Finset.sup'_le _ _ fun n _ => (hb n Q' Q).trans
      (add_le_add (Finset.le_sup' (fun n => -k n +
        ∫ x, max (x / (1 - β)) (c + β * Q) ∂(ψ n)) (Finset.mem_univ n)) le_rfl)
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- LS, Exercise 6.5, p. 208: the value `Q` of an unemployed worker who has not yet chosen the
number of offers is the unique solution of
`Q = maxₙ {−k(n) + ∫ max{w/(1 − β), c + βQ} dψₙ}`; some `n` attains the maximum, and offers are
accepted iff `w ≥ (1 − β)(c + βQ)`, whatever `n` was chosen. -/
theorem exercise_6_5 {M : ℕ} {ψ : Fin (M + 1) → Measure ℝ} [∀ m, IsProbabilityMeasure (ψ m)]
    (hi : ∀ m, Integrable id (ψ m)) (k : Fin (M + 1) → ℝ) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    let Q := ContractingWith.fixedPoint _ (ex65_contracting hi k c hβ0 hβ1)
    ex65T ψ k c β Q = Q ∧ (∀ Q', ex65T ψ k c β Q' = Q' → Q' = Q) ∧
      (∃ n, Q = -k n + ∫ x, max (x / (1 - β)) (c + β * Q) ∂(ψ n)) ∧
        ∀ w, c + β * Q ≤ w / (1 - β) ↔ (1 - β) * (c + β * Q) ≤ w := by
  intro Q
  have hfix : ex65T ψ k c β Q = Q :=
    ContractingWith.fixedPoint_isFixedPt (ex65_contracting hi k c hβ0 hβ1)
  refine ⟨hfix, fun Q' h => ContractingWith.fixedPoint_unique _ h, ?_, fun w => ?_⟩
  · obtain ⟨n, -, hn⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (M + 1)))
      fun n => -k n + ∫ x, max (x / (1 - β)) (c + β * Q) ∂(ψ n)
    exact ⟨n, hfix.symm.trans hn⟩
  · rw [le_div_iff₀ (sub_pos.2 hβ1), mul_comm]

/-! ## Exercise 6.6 -/

/-- LS, Exercise 6.6(a), p. 208: in the Nash equilibrium party 1 maximises
`−c₁ + B(c₁ + c₂)` taking `c₂` as given; at an interior optimum `B′(c₁ + c₂) = 1`. -/
theorem exercise_6_6_a {B B' : ℝ → ℝ} (hB : ∀ s, HasDerivAt B (B' s) s) {c₁ c₂ : ℝ}
    (hmax : IsLocalMax (fun c => -c + B (c + c₂)) c₁) : B' (c₁ + c₂) = 1 := by
  have hd : HasDerivAt (fun c => -c + B (c + c₂)) (-1 + B' (c₁ + c₂)) c₁ :=
    (hasDerivAt_neg c₁).add (HasDerivAt.comp_add_const c₁ c₂ (hB (c₁ + c₂)))
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- LS, Exercise 6.6(b), p. 208: the planner maximises
`λ(−c₁ + B(c₁ + c₂)) + (1 − λ)(−c₂ + B(c₁ + c₂))`; at an interior optimum in `c₁`,
`B′(c₁ + c₂) = λ`. -/
theorem exercise_6_6_b {B B' : ℝ → ℝ} (hB : ∀ s, HasDerivAt B (B' s) s) {lam c₁ c₂ : ℝ}
    (hmax : IsLocalMax (fun c => lam * (-c + B (c + c₂)) + (1 - lam) * (-c₂ + B (c + c₂))) c₁) :
    B' (c₁ + c₂) = lam := by
  have hB1 : HasDerivAt (fun c => B (c + c₂)) (B' (c₁ + c₂)) c₁ := by
    exact HasDerivAt.comp_add_const c₁ c₂ (hB (c₁ + c₂))
  have hd : HasDerivAt (fun c => lam * (-c + B (c + c₂)) + (1 - lam) * (-c₂ + B (c + c₂)))
      (lam * (-1 + B' (c₁ + c₂)) + (1 - lam) * (0 + B' (c₁ + c₂))) c₁ :=
    (((hasDerivAt_neg c₁).add hB1).const_mul lam).add
      (((hasDerivAt_const c₁ (-c₂)).add hB1).const_mul (1 - lam))
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- LS, Exercise 6.6(c), p. 209: with `B′` strictly decreasing (strictly concave match value) and
`λ < 1`, total search in the Nash equilibrium is strictly below the planner's: each party
ignores the benefit its search confers on the other. -/
theorem exercise_6_6_c {B B' : ℝ → ℝ} (hB : ∀ s, HasDerivAt B (B' s) s) (hB' : StrictAnti B')
    {lam : ℝ} (hlam : lam < 1) {c₁ c₂ d₁ d₂ : ℝ}
    (hnash : IsLocalMax (fun c => -c + B (c + c₂)) c₁)
    (hplan : IsLocalMax (fun c => lam * (-c + B (c + d₂)) + (1 - lam) * (-d₂ + B (c + d₂))) d₁) :
    c₁ + c₂ < d₁ + d₂ := by
  have h1 := exercise_6_6_a hB hnash
  have h2 := exercise_6_6_b hB hplan
  by_contra hle
  have := hB'.antitone (not_lt.1 hle)
  linarith

/-! ## Exercise 6.7 -/

/-- Exercise 6.7: the static value of a job at wage `w`,
`U(w) = sup_{l ∈ [0, 1]} u(w(1 − l), l)`. -/
noncomputable def ex67U (u : ℝ → ℝ → ℝ) (w : ℝ) : ℝ :=
  sSup ((fun l => u (w * (1 - l)) l) '' Icc 0 1)

theorem ex67_bdd {u : ℝ → ℝ → ℝ} (hu : Continuous fun p : ℝ × ℝ => u p.1 p.2) (w : ℝ) :
    BddAbove ((fun l => u (w * (1 - l)) l) '' Icc 0 1) :=
  (isCompact_Icc.image (hu.comp ((continuous_const.mul (continuous_const.sub continuous_id)).prodMk
    continuous_id))).bddAbove

/-- LS, Exercise 6.7, p. 209: hours are the same in every period. If `l⋆` maximises the static
payoff `u(w(1 − l), l)` on `[0, 1]`, then every leisure plan `(lₜ)` yields at most
`∑ βᵗ u(w(1 − l⋆), l⋆) = U(w)/(1 − β)`, the value of the constant plan; if `l⋆` is the unique
maximiser, every plan attaining this value has `lₜ = l⋆` for all `t`. -/
theorem exercise_6_7_hours {u : ℝ → ℝ → ℝ} (hu : Continuous fun p : ℝ × ℝ => u p.1 p.2)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w : ℝ) {ls : ℝ} (hls : ls ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ l ∈ Icc (0 : ℝ) 1, u (w * (1 - l)) l ≤ u (w * (1 - ls)) ls)
    (l : ℕ → ℝ) (hl : ∀ t, l t ∈ Icc (0 : ℝ) 1) :
    (∑' t, β ^ t * u (w * (1 - l t)) (l t) ≤ ∑' t, β ^ t * u (w * (1 - ls)) ls) ∧
      ∑' t, β ^ t * u (w * (1 - ls)) ls = ex67U u w / (1 - β) ∧
      ((∀ l' ∈ Icc (0 : ℝ) 1, u (w * (1 - l')) l' = u (w * (1 - ls)) ls → l' = ls) →
        ∑' t, β ^ t * u (w * (1 - l t)) (l t) = ∑' t, β ^ t * u (w * (1 - ls)) ls →
          ∀ t, l t = ls) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  obtain ⟨K, hK⟩ := (isCompact_Icc.image (hu.comp ((continuous_const.mul
    (continuous_const.sub continuous_id)).prodMk continuous_id))).isBounded.exists_norm_le
  have hbd : ∀ t, ‖β ^ t * u (w * (1 - l t)) (l t)‖ ≤ K * β ^ t := fun t => by
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hβ0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK _ ⟨l t, hl t, rfl⟩) (pow_nonneg hβ0.le t)
  have hgeo : Summable fun t : ℕ => K * β ^ t :=
    (summable_geometric_of_lt_one hβ0.le hβ1).mul_left K
  have hs₁ : Summable fun t => β ^ t * u (w * (1 - l t)) (l t) :=
    Summable.of_norm_bounded hgeo hbd
  have hs₂ : Summable fun t : ℕ => β ^ t * u (w * (1 - ls)) ls :=
    (summable_geometric_of_lt_one hβ0.le hβ1).mul_right _
  have hterm : ∀ t, β ^ t * u (w * (1 - l t)) (l t) ≤ β ^ t * u (w * (1 - ls)) ls := fun t =>
    mul_le_mul_of_nonneg_left (hmax _ (hl t)) (pow_nonneg hβ0.le t)
  refine ⟨hs₁.tsum_le_tsum hterm hs₂, ?_, fun huniq heq t => ?_⟩
  · have hU : ex67U u w = u (w * (1 - ls)) ls :=
      le_antisymm (csSup_le ⟨_, ls, hls, rfl⟩ fun y ⟨l', hl', hy⟩ => hy ▸ hmax l' hl')
        (le_csSup (ex67_bdd hu w) ⟨ls, hls, rfl⟩)
    rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0.le hβ1, hU, div_eq_inv_mul]
  · by_contra hne
    have hlt : u (w * (1 - l t)) (l t) < u (w * (1 - ls)) ls :=
      lt_of_le_of_ne (hmax _ (hl t)) fun h => hne (huniq _ (hl t) h)
    have := hs₁.tsum_lt_tsum hterm (mul_lt_mul_of_pos_left hlt (pow_pos hβ0 t)) hs₂
    linarith

/-- LS, Exercise 6.7, p. 209: the reservation-wage property. If `u` is nondecreasing in income,
`U` is nondecreasing, so a worker who accepts `w` (value `U(w)/(1 − β)` at least the
value `Q` of continuing to search) accepts every `w′ ≥ w`. -/
theorem exercise_6_7_reservation {u : ℝ → ℝ → ℝ} (hu : Continuous fun p : ℝ × ℝ => u p.1 p.2)
    (humono : ∀ l, Monotone fun y => u y l) {β : ℝ} (hβ1 : β < 1) {Q w w' : ℝ}
    (hww : w ≤ w') (hacc : Q ≤ ex67U u w / (1 - β)) : Q ≤ ex67U u w' / (1 - β) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hU : ex67U u w ≤ ex67U u w' :=
    csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ fun y ⟨l, hl, hy⟩ => by
      rw [← hy]
      refine (humono l (mul_le_mul_of_nonneg_right hww (sub_nonneg.2 hl.2))).trans ?_
      exact le_csSup (ex67_bdd hu w') ⟨l, hl, rfl⟩
  exact hacc.trans (div_le_div_of_nonneg_right hU hp.le)

end LS.SearchUnemployment
