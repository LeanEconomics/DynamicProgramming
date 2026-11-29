/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSIncentivesInsurance.ClosedForm
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators

/-!
# Many households and the moneylender's bank balance (LS §21.3.6)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., §21.3.6, pp. 890–893.

* (21.3.37)–(21.3.38): with i.i.d. endowments the record state after `t + 1` draws is at most
  `j` with probability `(F j)^{t+1}` — the probability that every draw lies in `{1, …, j}`,
  computed as a sum over the `S^{t+1}` histories;
* the densities (21.3.39) sum to one, and `Prob(c_t = c_S) → 1`;
* (21.3.40): the bank balance `B_t = β⁻¹ B_{t−1} + fl_t` (with `fl_t = E y − Σⱼ f_{j,t} cⱼ` the
  cross-section average profit flow) satisfies `βᵗ B_t = Σ_{τ ≤ t} β^τ fl_τ`;
* (21.3.41): once consumption concentrates on `c_S`, `B_t − (1 + r) B_{t−1} → E y − c_S`;
* (21.3.42): with `P(v₀) = Σ βᵗ fl_t` the present value of the profit flow (the book's law of
  large numbers reading) and `R_t` the value of the remaining stream, `P(v₀) = βᵗ (B_t + βR_t)`,
  i.e. `(B_t + βR_t)/(1 + r)ᵗ`, and `R_t → P(w_S) = (E y − c_S)/(1 − β)`;
* hence `B_t → (c_S − E y)/r` when `P(v₀) = 0`, and `B_t → +∞` when `P(v₀) > 0`.

The book writes (21.3.42) with `βP(w_S)` "for `t` such that the distribution of `c` has
converged"; the distribution converges only in the limit, so the exact identity carries the
remaining value `R_t`, which tends to `P(w_S)`.
-/

namespace LS.IncentivesInsurance

open Finset Filter Topology

/-- LS, (21.3.38b), p. 891: after `t + 1` i.i.d. draws, the probability that every draw lies in
the `j` lowest states, i.e. that the record state is at most `j` (so `c_t ≤ cⱼ`), is
`(F j)^{t+1}`. (21.3.37) is the case `t = 0`, and (21.3.38a) the case `j = k − 1`. -/
theorem eq_21_3_38 (p : ℕ → ℝ) (j t : ℕ) :
    ∑ h ∈ Fintype.piFinset (fun _ : Fin (t + 1) => Ioc 0 j), ∏ i, p (h i) =
      os_cum p j ^ (t + 1) := by
  rw [← prod_univ_sum, prod_const, card_univ, Fintype.card_fin]
  rfl

/-- LS, (21.3.39), p. 891: the densities `f_{j,t} = F(j)^{t+1} − F(j − 1)^{t+1}` for the
record states `j > m`, with mass `F(m)^{t+1}` on `c̃`, sum to one. -/
theorem eq_21_3_39 {p : ℕ → ℝ} {S : ℕ} (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (m t : ℕ) (hm : m ≤ S) :
    os_cum p m ^ (t + 1) +
      ∑ j ∈ Ioc m S, (os_cum p j ^ (t + 1) - os_cum p (j - 1) ^ (t + 1)) = 1 := by
  have hS : os_cum p S = 1 := hsum
  have tele : ∀ d n, n + d = S → ∑ j ∈ Ioc n S, (os_cum p j ^ (t + 1) -
      os_cum p (j - 1) ^ (t + 1)) = os_cum p S ^ (t + 1) - os_cum p n ^ (t + 1) := by
    intro d
    induction d with
    | zero => intro n hn; subst hn; simp
    | succ d ih =>
      intro n hn
      rw [← sum_Ioc_consecutive _ (Nat.le_succ n) (show n + 1 ≤ S by omega),
        Nat.Ioc_succ_singleton, sum_singleton, ih (n + 1) (by omega), Nat.add_sub_cancel]
      ring
  rw [tele (S - m) m (by omega), hS, one_pow]
  ring

/-- `F(S − 1) + Π_S = 1`. -/
theorem bb_split_top {p : ℕ → ℝ} {S : ℕ} (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (hS : 1 ≤ S) :
    os_cum p (S - 1) + p S = 1 := by
  have := sum_Ioc_succ_top (Nat.zero_le (S - 1)) p
  rw [Nat.sub_add_cancel hS] at this
  unfold os_cum
  linarith

/-- LS, p. 892: everyone is eventually perfectly insured: for `j < S` with `Π_S > 0`,
`F(j)^{t+1} → 0`, so `Prob(c_t = c_S) = 1 − F(S − 1)^{t+1} → 1`. -/
theorem bb_prob_cS_tendsto {p : ℕ → ℝ} {S : ℕ} (hS : 1 ≤ S) (hp : ∀ k ∈ Ioc 0 S, 0 < p k)
    (hsum : ∑ k ∈ Ioc 0 S, p k = 1) :
    Tendsto (fun t : ℕ => 1 - os_cum p (S - 1) ^ (t + 1)) atTop (𝓝 1) := by
  have hF0 : 0 ≤ os_cum p (S - 1) :=
    sum_nonneg fun k hk => (hp k (Ioc_subset_Ioc_right (by omega) hk)).le
  have hF1 : os_cum p (S - 1) < 1 := by
    have h := bb_split_top hsum hS
    have := hp S (mem_Ioc.mpr ⟨by omega, le_rfl⟩)
    linarith
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one hF0 hF1).comp (tendsto_add_atTop_nat 1)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this

/-- LS, (21.3.40), p. 891: the bank balance, `B₀ = fl₀` (from `β⁻¹ B_{−1} = 0`) and
`B_t = β⁻¹ B_{t−1} + fl_t`. -/
noncomputable def bb_B (β : ℝ) (fl : ℕ → ℝ) : ℕ → ℝ
  | 0 => fl 0
  | t + 1 => β⁻¹ * bb_B β fl t + fl (t + 1)

/-- LS, (21.3.40), p. 891: the recursion `B_t = β⁻¹ B_{t−1} + fl_t`. -/
theorem eq_21_3_40 (β : ℝ) (fl : ℕ → ℝ) (t : ℕ) :
    bb_B β fl (t + 1) = β⁻¹ * bb_B β fl t + fl (t + 1) := rfl

/-- The discounted bank balance is the discounted sum of the profit flow:
`βᵗ B_t = Σ_{τ ≤ t} β^τ fl_τ`. -/
theorem bb_B_eq {β : ℝ} (hβ : β ≠ 0) (fl : ℕ → ℝ) (t : ℕ) :
    β ^ t * bb_B β fl t = ∑ τ ∈ range (t + 1), β ^ τ * fl τ := by
  induction t with
  | zero => simp [bb_B]
  | succ t ih =>
    rw [sum_range_succ, ← ih, eq_21_3_40, pow_succ]
    field_simp

/-- LS, (21.3.41), p. 891: once the profit flow has converged to `E y − c_S`, the balance obeys
`B_t = (1 + r) B_{t−1} + E y − c_S` asymptotically: `B_t − β⁻¹ B_{t−1} → E y − c_S`. -/
theorem eq_21_3_41 {β L : ℝ} {fl : ℕ → ℝ} (hfl : Tendsto fl atTop (𝓝 L)) :
    Tendsto (fun t => bb_B β fl (t + 1) - β⁻¹ * bb_B β fl t) atTop (𝓝 L) := by
  simp only [eq_21_3_40, add_sub_cancel_left]
  exact hfl.comp (tendsto_add_atTop_nat 1)

/-- A bounded flow has a summable discounted value. -/
theorem bb_summable {β M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {fl : ℕ → ℝ} (hM : ∀ t, |fl t| ≤ M)
    (n : ℕ) : Summable fun τ => β ^ τ * fl (n + τ) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M) ?_
  intro τ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 τ)]
  exact mul_le_mul_of_nonneg_left (hM _) (pow_nonneg hβ0 τ)

/-- The value at `t + 1` of the remaining profit stream, `R_t = Σ_τ β^τ fl_{t+1+τ}`. -/
noncomputable def bb_R (β : ℝ) (fl : ℕ → ℝ) (t : ℕ) : ℝ := ∑' τ, β ^ τ * fl (t + 1 + τ)

/-- LS, (21.3.42), p. 892: with `P(v₀) = Σ_t βᵗ fl_t`, `P(v₀) = βᵗ (B_t + β R_t)`, i.e.
`P(v₀) = (B_t + βR_t)/(1 + r)ᵗ` with `1 + r = β⁻¹`. -/
theorem eq_21_3_42 {β M : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {fl : ℕ → ℝ} (hM : ∀ t, |fl t| ≤ M)
    (t : ℕ) :
    ∑' τ, β ^ τ * fl τ = β ^ t * (bb_B β fl t + β * bb_R β fl t) := by
  have hs := bb_summable hβ0.le hβ1 hM 0
  simp only [zero_add] at hs
  rw [← hs.sum_add_tsum_nat_add (t + 1), mul_add, bb_B_eq hβ0.ne', bb_R]
  congr 1
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun τ => by rw [add_comm τ (t + 1)]; ring

/-- LS, p. 892: the remaining value tends to `P(w_S) = L/(1 − β)` when the flow tends to
`L = E y − c_S`. -/
theorem bb_R_tendsto {β M L : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {fl : ℕ → ℝ}
    (hM : ∀ t, |fl t| ≤ M) (hfl : Tendsto fl atTop (𝓝 L)) :
    Tendsto (bb_R β fl) atTop (𝓝 (L / (1 - β))) := by
  rw [← os_tsum_const hβ0 hβ1 L]
  refine tendsto_tsum_of_dominated_convergence (bound := fun τ => β ^ τ * M)
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M) (fun τ => ?_) ?_
  · exact (hfl.comp ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat τ) |>.congr
      fun t => by simp [add_assoc, add_comm τ])).const_mul _
  · refine Eventually.of_forall fun t τ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 τ)]
    exact mul_le_mul_of_nonneg_left (hM _) (pow_nonneg hβ0 τ)

/-- LS, p. 892: if `P(v₀) = 0`, the bank balance converges to `−βP(w_S) = (c_S − E y)/r`,
where `r = β⁻¹ − 1`. -/
theorem bb_B_tendsto_of_zero {β M L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {fl : ℕ → ℝ}
    (hM : ∀ t, |fl t| ≤ M) (hfl : Tendsto fl atTop (𝓝 L)) (hP : ∑' τ, β ^ τ * fl τ = 0) :
    Tendsto (bb_B β fl) atTop (𝓝 (-L / (β⁻¹ - 1))) := by
  have hR := (bb_R_tendsto hβ0.le hβ1 hM hfl).const_mul (-β)
  have heq : ∀ t, bb_B β fl t = -β * bb_R β fl t := by
    intro t
    have h := eq_21_3_42 hβ0 hβ1 hM t
    rw [hP] at h
    have hpow : β ^ t ≠ 0 := pow_ne_zero t hβ0.ne'
    have : bb_B β fl t + β * bb_R β fl t = 0 := by
      rcases mul_eq_zero.mp h.symm with h' | h'
      · exact absurd h' hpow
      · exact h'
    linarith
  have hlim : -β * (L / (1 - β)) = -L / (β⁻¹ - 1) := by
    have h1 : 1 - β ≠ 0 := by linarith
    have h2 : β⁻¹ - 1 ≠ 0 := by
      rw [sub_ne_zero]; exact (one_lt_inv₀ hβ0 |>.mpr hβ1).ne'
    field_simp
  rw [← hlim]
  exact hR.congr fun t => (heq t).symm

/-- LS, p. 892: if `P(v₀) > 0`, the bank balance goes to `+∞` at an exponential rate. -/
theorem bb_B_tendsto_atTop {β M L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {fl : ℕ → ℝ}
    (hM : ∀ t, |fl t| ≤ M) (hfl : Tendsto fl atTop (𝓝 L)) (hP : 0 < ∑' τ, β ^ τ * fl τ) :
    Tendsto (bb_B β fl) atTop atTop := by
  have hR := (bb_R_tendsto hβ0.le hβ1 hM hfl).const_mul (-β)
  have hgrow : Tendsto (fun t : ℕ => (β⁻¹) ^ t * ∑' τ, β ^ τ * fl τ) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_inv₀ hβ0 |>.mpr hβ1)).atTop_mul_const hP
  refine (hgrow.atTop_add hR).congr fun t => ?_
  have h := eq_21_3_42 hβ0 hβ1 hM t
  rw [h, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero t hβ0.ne')]
  ring

/-- The cross-section average profit flow `fl_t = E y − [F(m)^{t+1} c̃ + Σ_{j > m} f_{j,t} cⱼ]`
converges to `E y − c_S` (every density except that of `c_S` vanishes in the limit). -/
theorem bb_flow_tendsto {p : ℕ → ℝ} {S m : ℕ} (hmS : m < S) (hp : ∀ k ∈ Ioc 0 S, 0 < p k)
    (hsum : ∑ k ∈ Ioc 0 S, p k = 1) (Ey ct : ℝ) (c : ℕ → ℝ) :
    Tendsto (fun t : ℕ => Ey - (os_cum p m ^ (t + 1) * ct +
      ∑ j ∈ Ioc m S, (os_cum p j ^ (t + 1) - os_cum p (j - 1) ^ (t + 1)) * c j)) atTop
      (𝓝 (Ey - c S)) := by
  have hlim : ∀ j, j < S → Tendsto (fun t : ℕ => os_cum p j ^ (t + 1)) atTop (𝓝 0) := by
    intro j hj
    have hF0 : 0 ≤ os_cum p j :=
      sum_nonneg fun k hk => (hp k (Ioc_subset_Ioc_right hj.le hk)).le
    have hF1 : os_cum p j < 1 := by
      have h1 := os_cum_le_one (fun k hk => (hp k hk).le) hsum (show S - 1 ≤ S by omega)
      have h2 := bb_split_top hsum (show 1 ≤ S by omega)
      have h3 : os_cum p j ≤ os_cum p (S - 1) := by
        unfold os_cum
        exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (by omega)) fun k hk _ =>
          (hp k (Ioc_subset_Ioc_right (by omega) hk)).le
      have := hp S (mem_Ioc.mpr ⟨by omega, le_rfl⟩)
      linarith
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hF0 hF1).comp (tendsto_add_atTop_nat 1)
  have hS1 : Tendsto (fun t : ℕ => os_cum p S ^ (t + 1)) atTop (𝓝 1) := by
    have : os_cum p S = 1 := hsum
    simp [this]
  have hsplit : ∀ t : ℕ, ∑ j ∈ Ioc m S, (os_cum p j ^ (t + 1) - os_cum p (j - 1) ^ (t + 1)) * c j =
      ∑ j ∈ Ioc m (S - 1), (os_cum p j ^ (t + 1) - os_cum p (j - 1) ^ (t + 1)) * c j +
        (os_cum p S ^ (t + 1) - os_cum p (S - 1) ^ (t + 1)) * c S := by
    intro t
    rw [← sum_Ioc_consecutive _ (show m ≤ S - 1 by omega) (show S - 1 ≤ S by omega),
      show Ioc (S - 1) S = {S} by ext x; simp only [mem_Ioc, mem_singleton]; omega, sum_singleton]
  have hA : Tendsto (fun t : ℕ => ∑ j ∈ Ioc m (S - 1),
      (os_cum p j ^ (t + 1) - os_cum p (j - 1) ^ (t + 1)) * c j) atTop
      (𝓝 (∑ j ∈ Ioc m (S - 1), (0 - 0) * c j)) :=
    tendsto_finsetSum _ fun j hj => ((hlim j (by have := (mem_Ioc.mp hj).2; omega)).sub
      (hlim (j - 1) (by have := (mem_Ioc.mp hj).2; omega))).mul_const (c j)
  have hB := (hS1.sub (hlim (S - 1) (by omega))).mul_const (c S)
  have hC := (hlim m hmS).mul_const ct
  have key := (tendsto_const_nhds (x := Ey)).sub (hC.add (hA.add hB))
  have hval : Ey - (0 * ct + (∑ j ∈ Ioc m (S - 1), (0 - 0) * c j + (1 - 0) * c S)) =
      Ey - c S := by simp
  rw [hval] at key
  refine key.congr fun t => ?_
  simp only [hsplit t]

end LS.IncentivesInsurance
