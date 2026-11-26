/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingTheory.Basics

/-!
# The equivalent martingale measure

Ljungqvist and Sargent, §13.4, pp. 508–510 (with fns. 7–9).

The state follows a finite Markov chain with transition matrix `π(s'|s)` (here `P s s'`), and
`mu s = u'(cⁱ(s)) > 0` is agent `i`'s marginal utility.

* (13.4.4) `emm_Rinv`: `R⁻¹(s) = β Σ_{s'} u'(c(s'))/u'(c(s)) π(s'|s)`, positive
  (`emm_Rinv_pos`).
* (13.4.5a) `emm_twist`: `π̃(s'|s) = R(s)βu'(c(s'))/u'(c(s)) π(s'|s)` is a transition matrix
  (`eq_13_4_5a`) equivalent to `π` (`emm_twist_pos_iff`); (13.4.5b) for two steps
  (`eq_13_4_5b`).
* (13.4.1)–(13.4.3), (13.4.9): `β Σ u'(c')/u'(c) a' π = R⁻¹ Ẽ a'` (`eq_13_4_2`), hence the
  pricing recursion in either form, and `Ẽ[a(s')|s] = R(s)[a(s) − d(s)]` (`eq_13_4_9`).
* (13.4.6), (13.4.8): `emm_disc k g` is the twisted expectation of `g(s_{t+k})` discounted by the
  `k` one-period risk-free rates along the path, defined by the law of iterated expectations.
  The price of a claim to `d(s_T)` is `a_t = emm_disc (T − t) d` (`eq_13_4_6`), and the
  interest-adjusted price is a `π̃`-martingale, `a_t = emm_disc j a_{t+j}` (`eq_13_4_8`).
* (13.4.10): the European call price is `Y_t = emm_disc (T − t) (a_T − K)⁺` (`eq_13_4_10`): it
  is discounted by the `T − t` factors `R_t ⋯ R_{T−1}`, not the `T` factors
  `R_t ⋯ R_{t+T−1}` printed (`eq_13_4_10_printed_counterexample`).
* Fn. 9: the likelihood ratio `L(sᵗ) = π̃ᵗ(sᵗ)/πᵗ(sᵗ)` is a `π`-martingale
  (`fn9_one_step`, `fn9_martingale`).
-/

namespace LS.AssetPricingTheory

variable {S : Type*} [Fintype S]

/-- LS, (13.4.4), p. 508: the reciprocal of the gross risk-free rate,
`R⁻¹(s) = β Σ_{s'} u'(c(s'))/u'(c(s)) π(s'|s)`. -/
noncomputable def emm_Rinv (P : S → S → ℝ) (mu : S → ℝ) (β : ℝ) (s : S) : ℝ :=
  β * ∑ s', mu s' / mu s * P s s'

/-- LS, (13.4.5a), p. 508: the twisted transition density
`π̃(s'|s) = R(s) β u'(c(s'))/u'(c(s)) π(s'|s)`. -/
noncomputable def emm_twist (P : S → S → ℝ) (mu : S → ℝ) (β : ℝ) (s s' : S) : ℝ :=
  (emm_Rinv P mu β s)⁻¹ * (β * (mu s' / mu s) * P s s')

/-- LS, (13.4.4), p. 508: `R⁻¹(s) > 0` when `β > 0`, `u' > 0` and `π(·|s)` is a distribution. -/
theorem emm_Rinv_pos {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β) (s : S) : 0 < emm_Rinv P mu β s := by
  obtain ⟨s', hs'⟩ : ∃ s', 0 < P s s' := by
    by_contra h
    push Not at h
    have : ∑ s', P s s' = 0 := Finset.sum_eq_zero fun s' _ => le_antisymm (h s') (hP s s')
    rw [hsum] at this
    exact one_ne_zero this
  refine mul_pos hβ (lt_of_lt_of_le (mul_pos (div_pos (hmu s') (hmu s)) hs') ?_)
  exact Finset.single_le_sum (f := fun s' => mu s' / mu s * P s s')
    (fun t _ => mul_nonneg (div_pos (hmu t) (hmu s)).le (hP s t)) (Finset.mem_univ s')

/-- LS, (13.4.5a) and p. 508: `π̃(·|s)` is a probability distribution: `π̃ ≥ 0` and
`Σ_{s'} π̃(s'|s) = 1`. -/
theorem eq_13_4_5a {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β) :
    (∀ s s', 0 ≤ emm_twist P mu β s s') ∧ ∀ s, ∑ s', emm_twist P mu β s s' = 1 := by
  refine ⟨fun s s' => mul_nonneg (inv_nonneg.2 (emm_Rinv_pos hP hsum hmu hβ s).le)
    (mul_nonneg (mul_nonneg hβ.le (div_pos (hmu s') (hmu s)).le) (hP s s')), fun s => ?_⟩
  have hR := (emm_Rinv_pos hP hsum hmu hβ s).ne'
  unfold emm_twist
  rw [← Finset.mul_sum]
  have : ∑ s', β * (mu s' / mu s) * P s s' = emm_Rinv P mu β s := by
    unfold emm_Rinv
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring
  rw [this, inv_mul_cancel₀ hR]

/-- LS, p. 509: `π̃` and `π` are equivalent: `π̃(s'|s) > 0` iff `π(s'|s) > 0` (because
`u' > 0`). -/
theorem emm_twist_pos_iff {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β)
    (s s' : S) : 0 < emm_twist P mu β s s' ↔ 0 < P s s' := by
  have hk : 0 < (emm_Rinv P mu β s)⁻¹ * (β * (mu s' / mu s)) :=
    mul_pos (inv_pos.2 (emm_Rinv_pos hP hsum hmu hβ s)) (mul_pos hβ (div_pos (hmu s') (hmu s)))
  unfold emm_twist
  rw [← mul_assoc]
  exact ⟨fun h => pos_of_mul_pos_right h hk.le, fun h => mul_pos hk h⟩

/-- LS, (13.4.5b), p. 509: the two-step twisted density
`π̃(s₂|s₁)π̃(s₁|s) = R(s)R(s₁)β² u'(c(s₂))/u'(c(s)) π(s₂|s₁)π(s₁|s)`. -/
theorem eq_13_4_5b (P : S → S → ℝ) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) (β : ℝ) (s s₁ s₂ : S) :
    emm_twist P mu β s s₁ * emm_twist P mu β s₁ s₂ =
      (emm_Rinv P mu β s)⁻¹ * (emm_Rinv P mu β s₁)⁻¹ * β ^ 2 * (mu s₂ / mu s) * P s₁ s₂ *
        P s s₁ := by
  have := (hmu s₁).ne'
  have := (hmu s).ne'
  unfold emm_twist
  field_simp

/-- LS, (13.4.1)–(13.4.3), p. 508: the risk adjustment is absorbed by the twisted measure,
`β Σ u'(c(s'))/u'(c(s)) a(s') π(s'|s) = R⁻¹(s) Σ a(s') π̃(s'|s)`. -/
theorem eq_13_4_2 {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β) (a : S → ℝ) (s : S) :
    β * ∑ s', mu s' / mu s * a s' * P s s' =
      emm_Rinv P mu β s * ∑ s', a s' * emm_twist P mu β s s' := by
  have hR := (emm_Rinv_pos hP hsum hmu hβ s).ne'
  unfold emm_twist
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  field_simp

/-- LS, (13.4.1) ⇔ (13.4.3), p. 508: the cum-dividend price recursion
`a(s) = d(s) + β Σ u'(c')/u'(c) a(s') π(s'|s)` holds iff `a(s) = d(s) + R⁻¹(s) Ẽ a(s')`. -/
theorem eq_13_4_3 {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β) (a a' d : S → ℝ) (s : S) :
    a s = d s + β * ∑ s', mu s' / mu s * a' s' * P s s' ↔
      a s = d s + emm_Rinv P mu β s * ∑ s', a' s' * emm_twist P mu β s s' := by
  rw [eq_13_4_2 hP hsum hmu hβ]

/-- LS, (13.4.9), p. 510: `Ẽ[a(s')|s] = R(s)[a(s) − d(s)]`. -/
theorem eq_13_4_9 {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β) {a d : S → ℝ} {s : S}
    (h : a s = d s + β * ∑ s', mu s' / mu s * a s' * P s s') :
    ∑ s', a s' * emm_twist P mu β s s' = (emm_Rinv P mu β s)⁻¹ * (a s - d s) := by
  have hR := (emm_Rinv_pos hP hsum hmu hβ s).ne'
  rw [(eq_13_4_3 hP hsum hmu hβ a a d s).1 h]
  field_simp
  ring

/-- LS, (13.4.6), p. 509: the `k`-step twisted expectation discounted at the one-period
risk-free rates along the path, `Ẽ_t[R_t⁻¹ R_{t+1}⁻¹ ⋯ R_{t+k−1}⁻¹ g(s_{t+k})]`, defined by the
law of iterated expectations. -/
noncomputable def emm_disc (P : S → S → ℝ) (mu : S → ℝ) (β : ℝ) : ℕ → (S → ℝ) → S → ℝ
  | 0, g => g
  | k + 1, g => fun s => emm_Rinv P mu β s * ∑ s', emm_disc P mu β k g s' * emm_twist P mu β s s'

/-- LS, (13.4.6a)–(13.4.6c), p. 509: if `a_T = d` and `a_t` satisfies (13.4.1) with no dividend
before `T`, then `a_t = Ẽ_t[R_t⁻¹ ⋯ R_{T−1}⁻¹ d(s_T)]`, a product of `T − t` factors. -/
theorem eq_13_4_6 {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β) {T : ℕ} {a : ℕ → S → ℝ}
    {d : S → ℝ} (hT : a T = d)
    (ha : ∀ t < T, ∀ s, a t s = β * ∑ s', mu s' / mu s * a (t + 1) s' * P s s') :
    ∀ t ≤ T, a t = emm_disc P mu β (T - t) d := by
  intro t ht
  induction h : T - t generalizing t with
  | zero =>
    have : t = T := by omega
    rw [this, hT]
    rfl
  | succ k ih =>
    have hlt : t < T := by omega
    have := ih (t + 1) (by omega) (by omega)
    funext s
    rw [ha t hlt s, eq_13_4_2 hP hsum hmu hβ, this]
    rfl

/-- LS, (13.4.7)–(13.4.8), p. 510: the interest-adjusted price is a martingale under `π̃`:
`a_t = Ẽ_t[a_{t+j}/(R_t ⋯ R_{t+j−1})]` for `t + j ≤ T`. -/
theorem eq_13_4_8 {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β) {T : ℕ} {a : ℕ → S → ℝ}
    (ha : ∀ t < T, ∀ s, a t s = β * ∑ s', mu s' / mu s * a (t + 1) s' * P s s') :
    ∀ t j, t + j ≤ T → a t = emm_disc P mu β j (a (t + j)) := by
  intro t j htj
  have := eq_13_4_6 hP hsum hmu hβ (T := t + j) (a := a) (d := a (t + j)) rfl
    (fun t' ht' s => ha t' (by omega) s) t (by omega)
  rwa [Nat.add_sub_cancel_left] at this

/-- LS, (13.4.10), p. 510: the European call on the claim to `a_T`, struck at `K` and priced by
(13.4.1) (`Y_T = (a_T − K)⁺`, `Y_t = βE_t[u'(c')/u'(c) Y_{t+1}]`), has price
`Y_t = Ẽ_t[(a_T − K)⁺/(R_t ⋯ R_{T−1})]`. -/
theorem eq_13_4_10 {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β) {T : ℕ} {aT : S → ℝ} {K : ℝ}
    {Y : ℕ → S → ℝ} (hT : Y T = fun s => max (aT s - K) 0)
    (hY : ∀ t < T, ∀ s, Y t s = β * ∑ s', mu s' / mu s * Y (t + 1) s' * P s s') :
    ∀ t ≤ T, Y t = emm_disc P mu β (T - t) fun s => max (aT s - K) 0 :=
  eq_13_4_6 hP hsum hmu hβ hT hY

/-- LS, (13.4.10), p. 510, as printed, is wrong: the discount `R_t R_{t+1} ⋯ R_{t+T−1}` has `T`
factors. In a one-state economy with `β = 1/2` and constant marginal utility (so `R⁻¹ = 1/2`),
at `t = 1`, `T = 2`, the claim to `1` is worth `emm_disc 1 = 1/2`, but the printed discount gives
`(1/2)²`. -/
theorem eq_13_4_10_printed_counterexample :
    emm_disc (S := Unit) (fun _ _ => 1) (fun _ => 1) (1 / 2) (2 - 1) (fun _ => 1) () = 1 / 2 ∧
      emm_Rinv (S := Unit) (fun _ _ => 1) (fun _ => 1) (1 / 2) () ^ 2 * 1 ≠ 1 / 2 := by
  simp [emm_disc, emm_twist, emm_Rinv]
  norm_num

/-- LS, fn. 9, p. 509: `E[π̃(s'|s)/π(s'|s) | s] = Σ_{s'} π̃(s'|s) = 1` (the sum runs over the
next state `s'`; the footnote's index `s_{t+1}` is a typo for `s_t`). -/
theorem fn9_one_step {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β) (s : S) :
    ∑ s', P s s' * (emm_twist P mu β s s' / P s s') = 1 := by
  rw [← (eq_13_4_5a hP hsum hmu hβ).2 s]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rcases (hP s s').eq_or_lt with h | h
  · have : emm_twist P mu β s s' = 0 := by
      unfold emm_twist
      rw [← h, mul_zero, mul_zero]
    rw [← h, this, zero_mul]
  · field_simp

/-- LS, fn. 9, p. 509: the likelihood ratio `L(sᵗ) = L(s^{t−1}) π̃(sₜ|sₜ₋₁)/π(sₜ|sₜ₋₁)` is a
martingale under `π`: `E[L(sᵗ)|s^{t−1}] = L(s^{t−1})`. -/
theorem fn9_martingale {P : S → S → ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) {β : ℝ} (hβ : 0 < β)
    (Lprev : ℝ) (s : S) :
    ∑ s', P s s' * (Lprev * (emm_twist P mu β s s' / P s s')) = Lprev := by
  have := fn9_one_step hP hsum hmu hβ s
  calc ∑ s', P s s' * (Lprev * (emm_twist P mu β s s' / P s s'))
      = Lprev * ∑ s', P s s' * (emm_twist P mu β s s' / P s s') := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s' _ => by ring
    _ = Lprev := by rw [this, mul_one]

end LS.AssetPricingTheory
