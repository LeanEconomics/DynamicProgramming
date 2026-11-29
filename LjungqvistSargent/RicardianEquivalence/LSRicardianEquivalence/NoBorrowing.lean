/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRicardianEquivalence.Utility
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The consumption–saving problem with no borrowing

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §10.2.1, p. 381.

The household chooses `{c_t, b_{t+1}}` to maximise `∑ βᵗ u(c_t)` subject to the budget (10.2.2)
(or (10.3.3) with taxes) and `b_{t+1} ≥ 0`, with `βR = 1`. We prove:

* `nb_pv_le`: every feasible plan has summable discounted consumption and satisfies the
  present-value budget; hence (`nbFeasible_natFeasible`) the no-borrowing set lies inside the
  natural-limit set;
* `kkt_sufficient`: the first-order conditions (10.2.6a), (10.2.6b), the budget at equality and a
  transversality condition `β^{T+1} u'(c_T) b_{T+1} → 0` are SUFFICIENT for optimality;
* `eq_10_2_6_consequences`: with `βR = 1` they imply `c_{t+1} = c_t` when `b_{t+1} > 0`, and
  `b_{t+1} = 0`, `c_t = y_t − τ_t + b_t < c_{t+1}` when the household is borrowing constrained;
* NECESSITY, by two-period perturbations of an optimal plan: (10.2.6a) whenever `c_t, c_{t+1} > 0`
  (`eq_10_2_6a_necessary`), the Euler equation at an interior `b_{t+1} > 0`
  (`euler_interior`), and so (10.2.6b) (`eq_10_2_6b_necessary`);
* the Inada condition at work (p. 380, "important because ... `c ≥ 0`"): along an optimal plan
  positive consumption stays positive (`inada_forward`), and positive consumption at `t + 1` with
  `b_{t+1} > 0` forces positive consumption at `t` (`inada_backward`).
-/

open Filter Topology

namespace LS.RicardianEquivalence

/-- A household plan feasible under the no-borrowing constraint (LS, p. 381): initial assets `b₀`,
`c ≥ 0`, the budget `c_t + R⁻¹ b_{t+1} ≤ y_t − τ_t + b_t` and `b_{t+1} ≥ 0`. -/
def NBFeasible (R : ℝ) (y τ : ℕ → ℝ) (b0 : ℝ) (c b : ℕ → ℝ) : Prop :=
  b 0 = b0 ∧ (∀ t, 0 ≤ c t) ∧ (∀ t, c t + R⁻¹ * b (t + 1) ≤ y t - τ t + b t) ∧
    ∀ t, 0 ≤ b (t + 1)

/-- An optimal plan under the no-borrowing constraint for an objective `U`. -/
def NBOptimal (U : (ℕ → ℝ) → ℝ) (R : ℝ) (y τ : ℕ → ℝ) (b0 : ℝ) (c b : ℕ → ℝ) : Prop :=
  NBFeasible R y τ b0 c b ∧ ∀ c' b', NBFeasible R y τ b0 c' b' → U c' ≤ U c

/-- Under no borrowing, discounted consumption is summable and satisfies the present-value budget
`∑ R^{-t} c_t ≤ b₀ + ∑ R^{-t}(y_t − τ_t)`. -/
theorem nb_pv_le {R : ℝ} (hR : 0 < R) {y τ c b : ℕ → ℝ} {b0 : ℝ}
    (hy : Summable fun s => R⁻¹ ^ s * y s) (hτ : Summable fun s => R⁻¹ ^ s * τ s)
    (h : NBFeasible R y τ b0 c b) :
    (Summable fun s => R⁻¹ ^ s * c s) ∧
      ∑' s, R⁻¹ ^ s * c s ≤ b0 + ∑' s, R⁻¹ ^ s * (y s - τ s) := by
  obtain ⟨h0, hc0, hb, hnb⟩ := h
  have he : Summable fun s => R⁻¹ ^ s * (y s - τ s) := by
    simpa [mul_sub] using hy.sub hτ
  have hq : 0 ≤ R⁻¹ := inv_nonneg.2 hR.le
  have hpart : ∀ T, 1 ≤ T → ∑ j ∈ Finset.range T, R⁻¹ ^ j * c j ≤
      b0 + ∑ j ∈ Finset.range T, R⁻¹ ^ j * (y j - τ j) := by
    intro T hT
    have hp := partial_le hR (a := fun s => c s + τ s - y s) (b := b)
      (fun s => by linarith [hb s]) 0 T
    simp only [zero_add] at hp
    obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
    have hbT : 0 ≤ R⁻¹ ^ (n + 1) * b (n + 1) := mul_nonneg (pow_nonneg hq _) (hnb n)
    have hsplit : ∑ j ∈ Finset.range (n + 1), R⁻¹ ^ j * c j =
        ∑ j ∈ Finset.range (n + 1), R⁻¹ ^ j * (c j + τ j - y j) +
          ∑ j ∈ Finset.range (n + 1), R⁻¹ ^ j * (y j - τ j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h0] at hp
    linarith
  have habs : Summable fun s => |R⁻¹ ^ s * (y s - τ s)| := he.abs
  have hbound : ∀ T, ∑ j ∈ Finset.range T, R⁻¹ ^ j * c j ≤
      |b0| + ∑' s, |R⁻¹ ^ s * (y s - τ s)| := by
    intro T
    rcases Nat.eq_zero_or_pos T with hT | hT
    · subst hT
      simp only [Finset.range_zero, Finset.sum_empty]
      exact add_nonneg (abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _)
    · refine (hpart T hT).trans (add_le_add (le_abs_self _) ?_)
      refine le_trans (Finset.sum_le_sum fun j _ => le_abs_self _) ?_
      exact habs.sum_le_tsum _ fun _ _ => abs_nonneg _
  have hnn : ∀ s, 0 ≤ R⁻¹ ^ s * c s := fun s => mul_nonneg (pow_nonneg hq s) (hc0 s)
  have hsum := summable_of_sum_range_le hnn hbound
  refine ⟨hsum, ?_⟩
  have hlim := (hsum.hasSum.tendsto_sum_nat).sub he.hasSum.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto hsum.hasSum.tendsto_sum_nat
    (tendsto_const_nhds.add he.hasSum.tendsto_sum_nat) ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact hpart T hT

/-- LS, p. 380: the no-borrowing constraint is tighter than the natural debt limit: every plan
feasible under no borrowing is feasible under the natural debt limit. -/
theorem nbFeasible_natFeasible {R : ℝ} (hR : 0 < R) {y τ c b : ℕ → ℝ} {b0 : ℝ}
    (hy : Summable fun s => R⁻¹ ^ s * y s) (hτ : Summable fun s => R⁻¹ ^ s * τ s)
    (h : NBFeasible R y τ b0 c b) : NatFeasible R y τ b0 c b := by
  have hc := (nb_pv_le hR hy hτ h).1
  obtain ⟨h0, hc0, hb, hnb⟩ := h
  refine ⟨h0, hc0, hb, fun t => ?_⟩
  have ha : Summable fun s => R⁻¹ ^ s * (c s + τ s - y s) := by
    simpa [mul_add, mul_sub] using (hc.add hτ).sub hy
  have hF := forward_le hR ha (b := b) (fun s => by linarith [hb s]) t tendsto_const_nhds
    (by
      filter_upwards [eventually_ge_atTop 1] with T hT
      obtain ⟨n, hn⟩ : ∃ n, t + T = n + 1 := ⟨t + T - 1, by omega⟩
      rw [hn]
      exact mul_nonneg (pow_nonneg (inv_nonneg.2 hR.le) _) (hnb n))
  rw [natural_pv_split hR.ne' hc hy hτ t] at hF
  unfold natDebtLimit
  linarith [fwdPV_nonneg hR hc0 t]

/-- **KKT sufficiency** (LS, (10.2.6a), (10.2.6b), p. 381). Let `βR = 1`. A plan with positive
consumption, the budget at equality, `b_{t+1} ≥ 0`, the first-order conditions
`u'(c_t) ≥ βR u'(c_{t+1})` (10.2.6a) and `u'(c_t) > βR u'(c_{t+1}) ⇒ b_{t+1} = 0` (10.2.6b), and the
transversality condition `β^{T+1} u'(c_T) b_{T+1} → 0`, is optimal under the no-borrowing
constraint. -/
theorem kkt_sufficient (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (hcpos : ∀ t, 0 < c t) (h0 : b 0 = b0)
    (hbud : ∀ t, c t + R⁻¹ * b (t + 1) = y t - τ t + b t) (hnb : ∀ t, 0 ≤ b (t + 1))
    (ha : ∀ t, β * R * U.du (c (t + 1)) ≤ U.du (c t))
    (hb : ∀ t, β * R * U.du (c (t + 1)) < U.du (c t) → b (t + 1) = 0)
    (htvc : Tendsto (fun T => β ^ (T + 1) * U.du (c T) * b (T + 1)) atTop (𝓝 0)) :
    NBOptimal (U.lifetime β) R y τ b0 c b := by
  have hR : 0 < R := by
    by_contra h
    push Not at h
    nlinarith
  have hRβ : R⁻¹ = β := (eq_inv_of_mul_eq_one_left hβR).symm
  have hfeas : NBFeasible R y τ b0 c b :=
    ⟨h0, fun t => (hcpos t).le, fun t => (hbud t).le, hnb⟩
  refine ⟨hfeas, fun c' b' h' => ?_⟩
  have hcs := (nb_pv_le hR hy hτ hfeas).1
  have hcs' := (nb_pv_le hR hy hτ h').1
  rw [hRβ] at hcs hcs'
  have hf := U.summable_utility hβ0.le hβ1 (fun t => (hcpos t).le) hcs
  have hf' := U.summable_utility hβ0.le hβ1 h'.2.1 hcs'
  obtain ⟨h0', hc0', hb', hnb'⟩ := h'
  simp only [hβR, one_mul] at ha hb
  rw [hRβ] at hbud hb'
  -- the key finite-horizon bound
  have key : ∀ n, ∑ t ∈ Finset.range (n + 1), (β ^ t * U.u (c' t) - β ^ t * U.u (c t)) ≤
      β ^ (n + 1) * U.du (c n) * (b (n + 1) - b' (n + 1)) := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_one]
      have ht := U.tangent (hcpos 0) (hc0' 0)
      have hd := U.du_pos (hcpos 0)
      have e1 := hbud 0
      have e2 := hb' 0
      rw [h0] at e1
      rw [h0'] at e2
      have hdiff : c' 0 - c 0 ≤ β * (b 1 - b' 1) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hdiff hd.le]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have ht := U.tangent (hcpos (n + 1)) (hc0' (n + 1))
      have hd := U.du_pos (hcpos (n + 1))
      have hdiff : c' (n + 1) - c (n + 1) ≤
          (b' (n + 1) - b (n + 1)) + β * (b (n + 1 + 1) - b' (n + 1 + 1)) := by
        linarith [hbud (n + 1), hb' (n + 1)]
      have hp : 0 < β ^ (n + 1) := pow_pos hβ0 _
      have h1 : β ^ (n + 1) * (U.u (c' (n + 1)) - U.u (c (n + 1))) ≤
          β ^ (n + 1) * (U.du (c (n + 1)) *
            ((b' (n + 1) - b (n + 1)) + β * (b (n + 1 + 1) - b' (n + 1 + 1)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hp.le
        nlinarith [mul_le_mul_of_nonneg_left hdiff hd.le]
      have h2 : (U.du (c n) - U.du (c (n + 1))) * (b (n + 1) - b' (n + 1)) ≤ 0 := by
        rcases (ha n).lt_or_eq with hlt | heq
        · rw [hb n hlt]
          have := hnb' n
          nlinarith
        · rw [heq, sub_self, zero_mul]
      have h3 : β ^ (n + 1) * ((U.du (c n) - U.du (c (n + 1))) * (b (n + 1) - b' (n + 1))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hp.le h2
      rw [pow_succ β (n + 1)]
      nlinarith
  -- pass to the limit
  have hD : Tendsto (fun n => ∑ t ∈ Finset.range (n + 1),
      (β ^ t * U.u (c' t) - β ^ t * U.u (c t))) atTop
      (𝓝 (U.lifetime β c' - U.lifetime β c)) := by
    have h := (hf'.sub hf).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    unfold Utility.lifetime
    rw [← hf'.tsum_sub hf]
    exact h
  have hle : ∀ n, ∑ t ∈ Finset.range (n + 1), (β ^ t * U.u (c' t) - β ^ t * U.u (c t)) ≤
      β ^ (n + 1) * U.du (c n) * b (n + 1) := by
    intro n
    refine (key n).trans ?_
    have := hnb' n
    have := U.du_pos (hcpos n)
    have := pow_pos hβ0 (n + 1)
    have : 0 ≤ β ^ (n + 1) * U.du (c n) := by positivity
    nlinarith
  have := le_of_tendsto_of_tendsto hD htvc (Eventually.of_forall hle)
  linarith

/-- LS, p. 381: with `βR = 1`, conditions (10.2.6a), (10.2.6b) and the budget at equality imply
`c_{t+1} = c_t` when `b_{t+1} > 0`, while a borrowing-constrained household
(`u'(c_t) > βR u'(c_{t+1})`) has `b_{t+1} = 0` and `y_t − τ_t + b_t = c_t < c_{t+1}`. -/
theorem eq_10_2_6_consequences (U : Utility) {β R : ℝ} (hβR : β * R = 1) {y τ c b : ℕ → ℝ}
    (hcpos : ∀ t, 0 < c t) (hbud : ∀ t, c t + R⁻¹ * b (t + 1) = y t - τ t + b t)
    (ha : ∀ t, β * R * U.du (c (t + 1)) ≤ U.du (c t))
    (hb : ∀ t, β * R * U.du (c (t + 1)) < U.du (c t) → b (t + 1) = 0) (t : ℕ) :
    (0 < b (t + 1) → c (t + 1) = c t) ∧
      (β * R * U.du (c (t + 1)) < U.du (c t) →
        b (t + 1) = 0 ∧ c t = y t - τ t + b t ∧ c t < c (t + 1)) := by
  simp only [hβR, one_mul] at ha hb ⊢
  constructor
  · intro hpos
    rcases (ha t).lt_or_eq with hlt | heq
    · exact absurd (hb t hlt) hpos.ne'
    · exact U.du_inj (hcpos _) (hcpos _) heq
  · intro hlt
    have h0 := hb t hlt
    refine ⟨h0, by linarith [hbud t, show R⁻¹ * b (t + 1) = 0 by rw [h0, mul_zero]], ?_⟩
    by_contra hle
    push Not at hle
    exact absurd (U.du_anti (hcpos _) hle) (not_le.2 hlt)

/-- The two-period perturbation of consumption: `c_t + R⁻¹δ` at `t` and `c_{t+1} − δ` at `t+1`. -/
noncomputable def perturbC (R : ℝ) (c : ℕ → ℝ) (t : ℕ) (δ : ℝ) : ℕ → ℝ :=
  Function.update (Function.update c t (c t + R⁻¹ * δ)) (t + 1) (c (t + 1) - δ)

/-- The matching perturbation of assets: `b_{t+1} − δ`. -/
noncomputable def perturbB (b : ℕ → ℝ) (t : ℕ) (δ : ℝ) : ℕ → ℝ :=
  Function.update b (t + 1) (b (t + 1) - δ)

/-- The two-period perturbation preserves feasibility under no borrowing as long as the new
consumptions and `b_{t+1} − δ` stay nonnegative. -/
theorem perturb_feasible {R : ℝ} {y τ c b : ℕ → ℝ} {b0 : ℝ} (h : NBFeasible R y τ b0 c b)
    {t : ℕ} {δ : ℝ} (h1 : 0 ≤ c t + R⁻¹ * δ) (h2 : 0 ≤ c (t + 1) - δ)
    (h3 : 0 ≤ b (t + 1) - δ) : NBFeasible R y τ b0 (perturbC R c t δ) (perturbB b t δ) := by
  obtain ⟨h0, hc0, hb, hnb⟩ := h
  have hpc : ∀ s, perturbC R c t δ s =
      if s = t + 1 then c (t + 1) - δ else if s = t then c t + R⁻¹ * δ else c s := by
    intro s
    simp only [perturbC, Function.update_apply]
  have hpb : ∀ s, perturbB b t δ s = if s = t + 1 then b (t + 1) - δ else b s := by
    intro s
    simp only [perturbB, Function.update_apply]
  refine ⟨?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · rw [hpb]
    simpa using h0
  · rw [hpc]
    split_ifs
    · exact h2
    · exact h1
    · exact hc0 s
  · rw [hpc, hpb, hpb]
    by_cases hs : s = t
    · subst hs
      simp only [show s ≠ s + 1 by omega, ↓reduceIte]
      linarith [hb s]
    · by_cases hs' : s = t + 1
      · subst hs'
        simp only [show t + 1 + 1 ≠ t + 1 by omega, ↓reduceIte]
        linarith [hb (t + 1)]
      · simp only [hs, hs', show s + 1 ≠ t + 1 by omega, ↓reduceIte]
        exact hb s
  · rw [hpb]
    split_ifs
    · exact h3
    · exact hnb s

/-- The change in lifetime utility from the two-period perturbation. -/
theorem perturb_lifetime (U : Utility) {β R : ℝ} {c : ℕ → ℝ}
    (hs : Summable fun s => β ^ s * U.u (c s)) (t : ℕ) (δ : ℝ) :
    U.lifetime β (perturbC R c t δ) = U.lifetime β c +
      (β ^ t * (U.u (c t + R⁻¹ * δ) - U.u (c t)) +
        β ^ (t + 1) * (U.u (c (t + 1) - δ) - U.u (c (t + 1)))) := by
  obtain ⟨hs1, he1⟩ := U.lifetime_update hs t (c t + R⁻¹ * δ)
  have he2 := (U.lifetime_update hs1 (t + 1) (c (t + 1) - δ)).2
  rw [Function.update_of_ne (by omega : t + 1 ≠ t)] at he2
  unfold perturbC
  rw [he2, he1]
  ring

/-- The two-period perturbation cannot raise the utility of an optimal plan. -/
theorem perturb_le (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (hopt : NBOptimal (U.lifetime β) R y τ b0 c b)
    {t : ℕ} {δ : ℝ} (h1 : 0 ≤ c t + β * δ) (h2 : 0 ≤ c (t + 1) - δ) (h3 : 0 ≤ b (t + 1) - δ) :
    β ^ t * (U.u (c t + β * δ) - U.u (c t)) +
      β ^ (t + 1) * (U.u (c (t + 1) - δ) - U.u (c (t + 1))) ≤ 0 := by
  have hR : 0 < R := by
    by_contra h
    push Not at h
    nlinarith
  have hRβ : R⁻¹ = β := (eq_inv_of_mul_eq_one_left hβR).symm
  have hcs := (nb_pv_le hR hy hτ hopt.1).1
  rw [hRβ] at hcs
  have hf := U.summable_utility hβ0.le hβ1 hopt.1.2.1 hcs
  have hle := hopt.2 _ _ (perturb_feasible hopt.1 (by rwa [hRβ]) h2 h3)
  rw [perturb_lifetime U hf t δ, hRβ] at hle
  linarith

/-- The perturbation gain `g(δ)` has derivative `β^{t+1}(u'(c_t) − u'(c_{t+1}))` at `δ = 0`. -/
theorem perturb_hasDerivAt (U : Utility) {β : ℝ} {c : ℕ → ℝ} {t : ℕ} (hc : 0 < c t)
    (hc' : 0 < c (t + 1)) :
    HasDerivAt (fun δ => β ^ t * (U.u (c t + β * δ) - U.u (c t)) +
      β ^ (t + 1) * (U.u (c (t + 1) - δ) - U.u (c (t + 1))))
      (β ^ (t + 1) * (U.du (c t) - U.du (c (t + 1)))) 0 := by
  have h1 : HasDerivAt (fun δ => U.u (c t + β * δ)) (U.du (c t) * β) 0 := by
    have hu : HasDerivAt U.u (U.du (c t)) (c t + β * 0) := by
      simpa using U.hasDeriv (c t) hc
    have hl : HasDerivAt (fun δ : ℝ => c t + β * δ) β 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul β).const_add (c t)
    exact hu.comp 0 hl
  have h2 : HasDerivAt (fun δ => U.u (c (t + 1) - δ)) (U.du (c (t + 1)) * (-1)) 0 := by
    have hu : HasDerivAt U.u (U.du (c (t + 1))) (c (t + 1) - 0) := by
      simpa using U.hasDeriv (c (t + 1)) hc'
    have hl : HasDerivAt (fun δ : ℝ => c (t + 1) - δ) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (c (t + 1))
    exact hu.comp 0 hl
  have h := ((h1.sub_const (U.u (c t))).const_mul (β ^ t)).add
    ((h2.sub_const (U.u (c (t + 1)))).const_mul (β ^ (t + 1)))
  convert h using 1
  ring

/-- LS, (10.2.6a), p. 381, necessity: along an optimal plan with `c_t, c_{t+1} > 0`,
`u'(c_t) ≥ βR u'(c_{t+1})`. -/
theorem eq_10_2_6a_necessary (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (hopt : NBOptimal (U.lifetime β) R y τ b0 c b)
    {t : ℕ} (hc : 0 < c t) (hc' : 0 < c (t + 1)) :
    β * R * U.du (c (t + 1)) ≤ U.du (c t) := by
  rw [hβR, one_mul]
  set g := fun δ => β ^ t * (U.u (c t + β * δ) - U.u (c t)) +
    β ^ (t + 1) * (U.u (c (t + 1) - δ) - U.u (c (t + 1))) with hg
  have hd := perturb_hasDerivAt U hc hc' (β := β)
  have hsub : Set.Iio (0 : ℝ) ⊆ {0}ᶜ := fun x (hx : x < 0) => (ne_of_lt hx : x ≠ 0)
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ hsub)
  have hev : ∀ᶠ δ in 𝓝[<] (0 : ℝ), 0 ≤ slope g 0 δ := by
    have hmem : Set.Ioo (-(c t / β)) 0 ∈ 𝓝[<] (0 : ℝ) :=
      Ioo_mem_nhdsLT (by have := div_pos hc hβ0; linarith)
    filter_upwards [hmem] with δ hδ
    obtain ⟨hδ1, hδ2⟩ := hδ
    have h1 : 0 ≤ c t + β * δ := by
      have : -(c t / β) * β = -c t := by field_simp
      nlinarith
    have hle := perturb_le U hβ0 hβ1 hβR hy hτ hopt h1 (by linarith)
      (by linarith [hopt.1.2.2.2 t])
    have hg0 : g 0 = 0 := by simp [hg]
    rw [slope_def_field, hg0, sub_zero, sub_zero]
    exact div_nonneg_of_nonpos hle hδ2.le
  have h := ge_of_tendsto hslope hev
  have hp := pow_pos hβ0 (t + 1)
  nlinarith

/-- LS, p. 381, the Euler equation at an interior asset choice: along an optimal plan with
`c_t, c_{t+1} > 0` and `b_{t+1} > 0`, `u'(c_t) = βR u'(c_{t+1})`. -/
theorem euler_interior (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (hopt : NBOptimal (U.lifetime β) R y τ b0 c b)
    {t : ℕ} (hc : 0 < c t) (hc' : 0 < c (t + 1)) (hb : 0 < b (t + 1)) :
    U.du (c t) = β * R * U.du (c (t + 1)) := by
  rw [hβR, one_mul]
  have hd := perturb_hasDerivAt U hc hc' (β := β)
  have hmax : IsLocalMax (fun δ => β ^ t * (U.u (c t + β * δ) - U.u (c t)) +
      β ^ (t + 1) * (U.u (c (t + 1) - δ) - U.u (c (t + 1)))) 0 := by
    have hmem : Set.Ioo (-(c t / β)) (min (c (t + 1)) (b (t + 1))) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by have := div_pos hc hβ0; linarith) (lt_min hc' hb)
    filter_upwards [hmem] with δ hδ
    obtain ⟨hδ1, hδ2⟩ := hδ
    have h1 : 0 ≤ c t + β * δ := by
      have : -(c t / β) * β = -c t := by field_simp
      nlinarith
    have hle := perturb_le U hβ0 hβ1 hβR hy hτ hopt h1
      (by linarith [min_le_left (c (t + 1)) (b (t + 1))])
      (by linarith [min_le_right (c (t + 1)) (b (t + 1))])
    simpa using hle
  have h := hmax.hasDerivAt_eq_zero hd
  have hp := pow_pos hβ0 (t + 1)
  have : U.du (c t) - U.du (c (t + 1)) = 0 := by
    rcases mul_eq_zero.1 h with h' | h'
    · exact absurd h' hp.ne'
    · exact h'
  linarith

/-- LS, (10.2.6b), p. 381, necessity: along an optimal plan with `c_t, c_{t+1} > 0`, if
`u'(c_t) > βR u'(c_{t+1})` then `b_{t+1} = 0`. -/
theorem eq_10_2_6b_necessary (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (hopt : NBOptimal (U.lifetime β) R y τ b0 c b)
    {t : ℕ} (hc : 0 < c t) (hc' : 0 < c (t + 1))
    (hlt : β * R * U.du (c (t + 1)) < U.du (c t)) : b (t + 1) = 0 := by
  rcases (hopt.1.2.2.2 t).lt_or_eq with hpos | hzero
  · exact absurd (euler_interior U hβ0 hβ1 hβR hy hτ hopt hc hc' hpos) hlt.ne'
  · exact hzero.symm

/-- The Inada condition (LS, p. 380): along an optimal plan, positive consumption at `t` implies
positive consumption at `t + 1`. -/
theorem inada_forward (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (hopt : NBOptimal (U.lifetime β) R y τ b0 c b)
    {t : ℕ} (hc : 0 < c t) : 0 < c (t + 1) := by
  by_contra hzero
  have hz : c (t + 1) = 0 := le_antisymm (not_lt.1 hzero) (hopt.1.2.1 _)
  have hct2 : 0 < c t / 2 := by linarith
  have hev := U.inada.eventually (eventually_gt_atTop (U.du (c t / 2)))
  have hmem : Set.Ioo 0 (c t / (2 * β)) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  obtain ⟨η, hη1, ⟨hη0, hη2⟩⟩ := (hev.and hmem).exists
  have hβη : β * η < c t / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hη2
    linarith
  have hle := perturb_le U hβ0 hβ1 hβR hy hτ hopt (t := t) (δ := -η)
    (by nlinarith) (by rw [hz]; linarith) (by linarith [hopt.1.2.2.2 t])
  rw [hz, show c t + β * -η = c t - β * η by ring, show (0 : ℝ) - -η = η by ring,
    pow_succ] at hle
  have hpos1 : 0 < c t - β * η := by linarith
  have ht1 := U.tangent hpos1 hc.le
  have ht2 := U.tangent hη0 (le_refl (0 : ℝ))
  have hdu := U.du_anti hct2 (by linarith : c t / 2 ≤ c t - β * η)
  have hp := pow_pos hβ0 t
  have hβη0 : 0 ≤ β * η := by positivity
  have hA : -(U.du (c t / 2) * (β * η)) ≤ U.u (c t - β * η) - U.u (c t) := by
    nlinarith [mul_le_mul_of_nonneg_right hdu hβη0]
  have hB : U.du η * η ≤ U.u η - U.u 0 := by linarith
  have hA' := mul_le_mul_of_nonneg_left hA hp.le
  have hB' := mul_le_mul_of_nonneg_left hB (mul_pos hp hβ0).le
  have hgain : 0 < β ^ t * (β * η) * (U.du η - U.du (c t / 2)) := by
    have := mul_pos hβ0 hη0
    have : 0 < U.du η - U.du (c t / 2) := by linarith
    positivity
  nlinarith

/-- The Inada condition (LS, p. 380): along an optimal plan with `b_{t+1} > 0`, positive
consumption at `t + 1` implies positive consumption at `t`. -/
theorem inada_backward (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (hopt : NBOptimal (U.lifetime β) R y τ b0 c b)
    {t : ℕ} (hb : 0 < b (t + 1)) (hc' : 0 < c (t + 1)) : 0 < c t := by
  by_contra hzero
  have hz : c t = 0 := le_antisymm (not_lt.1 hzero) (hopt.1.2.1 _)
  set m := min (c (t + 1) / 2) (b (t + 1)) with hm
  have hm0 : 0 < m := lt_min (by linarith) hb
  have hev := U.inada.eventually (eventually_gt_atTop (U.du (c (t + 1) / 2)))
  have hmem : Set.Ioo 0 (β * m) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  obtain ⟨η, hη1, ⟨hη0, hη2⟩⟩ := (hev.and hmem).exists
  -- perturb by δ = η / β
  set δ := η / β with hδ
  have hδ0 : 0 < δ := div_pos hη0 hβ0
  have hβδ : β * δ = η := by rw [hδ]; field_simp
  have hδm : δ < m := by
    rw [hδ, div_lt_iff₀ hβ0]
    linarith
  have hδc : δ ≤ c (t + 1) / 2 := (hδm.trans_le (min_le_left _ _)).le
  have hδb : δ ≤ b (t + 1) := (hδm.trans_le (min_le_right _ _)).le
  have hle := perturb_le U hβ0 hβ1 hβR hy hτ hopt (δ := δ) (by rw [hz]; positivity)
    (by linarith) (by linarith)
  rw [hz, zero_add, hβδ, pow_succ] at hle
  have hpos1 : 0 < c (t + 1) - δ := by linarith
  have ht1 := U.tangent hpos1 hc'.le
  have ht2 := U.tangent hη0 (le_refl (0 : ℝ))
  have hdu := U.du_anti (by linarith : 0 < c (t + 1) / 2) (by linarith :
    c (t + 1) / 2 ≤ c (t + 1) - δ)
  have hp := pow_pos hβ0 t
  have hA : -(U.du (c (t + 1) / 2) * δ) ≤ U.u (c (t + 1) - δ) - U.u (c (t + 1)) := by
    nlinarith [mul_le_mul_of_nonneg_right hdu hδ0.le]
  have hB : U.du η * η ≤ U.u η - U.u 0 := by linarith
  have hA' := mul_le_mul_of_nonneg_left hA (mul_pos hp hβ0).le
  have hB' := mul_le_mul_of_nonneg_left hB hp.le
  have hgain : 0 < β ^ t * η * (U.du η - U.du (c (t + 1) / 2)) := by
    have : 0 < U.du η - U.du (c (t + 1) / 2) := by linarith
    positivity
  have hsub : β ^ t * β * (U.du (c (t + 1) / 2) * δ) = β ^ t * (U.du (c (t + 1) / 2) * η) := by
    rw [← hβδ]
    ring
  nlinarith

end LS.RicardianEquivalence
