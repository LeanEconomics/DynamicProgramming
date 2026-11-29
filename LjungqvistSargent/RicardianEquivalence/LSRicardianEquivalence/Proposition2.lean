/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRicardianEquivalence.Examples

/-!
# Proposition 2: restricted Ricardian equivalence under no borrowing

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §10.3.1, p. 386. The book
leaves the proof to the reader.

**The printed statement is false.** It requires only that the new taxes `τ̂` keep
`b̂_t = ∑ⱼ R^{-j}(c̄_{t+j} + τ̂_{t+j} − y_{t+j}) ≥ 0`; it omits the present-value condition
(10.3.6).
`proposition_2_printed_false` gives an initial equilibrium with `b̄_{t+1} > 0` for all `t` and a
tax cut at `t = 0` for which every `b̂_t ≥ 0`, yet `c̄` is not optimal under the new taxes (the
household is richer).

**Corrected statement** (`proposition_2`): add (10.3.6), and assume, as footnote 6 does for the
equilibrium borrowing plan, that the initial plan satisfies the transversality condition (10.2.4).
Then `c̄`, financed by `b̂`, is optimal under `τ̂`. The proof:

1. at an optimum the budget binds (`nb_budget_binds`), so by (10.2.4) `b₀` equals the present value
   (10.3.4) of `c̄ + τ̄ − y`;
2. by the Inada condition consumption is either positive at every date or zero at every date
   (`inada_forward`, `inada_backward`); in the first case the Euler equation at the interior
   `b̄_{t+1} > 0` and strict concavity make `c̄` constant (`euler_interior`), so in both cases `c̄`
   is constant (`nb_interior_constant`);
3. by (10.3.6) `b̂₀ = b₀`, `b̂` finances `c̄` under `τ̂` with `b̂ ≥ 0`, and every plan
feasible under
   `τ̂` has present value at most that of `c̄`, so `c̄` is optimal (`Utility.constant_optimal`).
-/

open Filter Topology

namespace LS.RicardianEquivalence

/-- At an optimum under no borrowing the budget binds at every date (`u` is strictly
increasing). -/
theorem nb_budget_binds (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (hopt : NBOptimal (U.lifetime β) R y τ b0 c b)
    (t : ℕ) : c t + R⁻¹ * b (t + 1) = y t - τ t + b t := by
  have hRβ := examples_inv hβR
  have hR := examples_R_pos hβ0 hβR
  obtain ⟨⟨h0, hc0, hb, hnb⟩, hmax⟩ := hopt
  by_contra hne
  have hslack : 0 < y t - τ t + b t - (c t + R⁻¹ * b (t + 1)) := by
    have := hb t
    rcases this.lt_or_eq with h | h
    · linarith
    · exact absurd h hne
  set x := c t + (y t - τ t + b t - (c t + R⁻¹ * b (t + 1))) with hx
  have hfeas : NBFeasible R y τ b0 (Function.update c t x) b := by
    refine ⟨h0, fun s => ?_, fun s => ?_, hnb⟩
    · by_cases hs : s = t
      · subst hs
        simp only [Function.update_self]
        linarith [hc0 s]
      · rw [Function.update_of_ne hs]
        exact hc0 s
    · by_cases hs : s = t
      · subst hs
        simp only [Function.update_self, hx]
        linarith
      · rw [Function.update_of_ne hs]
        exact hb s
  have hcs := (nb_pv_le hR hy hτ ⟨h0, hc0, hb, hnb⟩).1
  rw [hRβ] at hcs
  have hf := U.summable_utility hβ0.le hβ1 hc0 hcs
  have hlt := U.lifetime_update_lt hβ0 hf (hc0 t) (by linarith : c t < x)
  exact absurd (hmax _ _ hfeas) (not_le.2 hlt)

/-- Along an optimal no-borrowing plan with `b_{t+1} > 0` for every `t`, consumption is constant
(the Inada condition, the interior Euler equation and strict concavity). -/
theorem nb_interior_constant (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (hopt : NBOptimal (U.lifetime β) R y τ b0 c b)
    (hpos : ∀ t, 0 < b (t + 1)) : ∀ t, c t = c 0 := by
  rcases (hopt.1.2.1 0).lt_or_eq with h0 | h0
  · -- consumption is positive at every date
    have hall : ∀ t, 0 < c t := by
      intro t
      induction t with
      | zero => exact h0
      | succ t ih => exact inada_forward U hβ0 hβ1 hβR hy hτ hopt ih
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have he := euler_interior U hβ0 hβ1 hβR hy hτ hopt (hall t) (hall (t + 1)) (hpos t)
      rw [hβR, one_mul] at he
      rw [← ih]
      exact (U.du_inj (hall t) (hall (t + 1)) he).symm
  · -- consumption is zero at every date
    have hback : ∀ t, 0 < c t → 0 < c 0 := by
      intro t
      induction t with
      | zero => exact id
      | succ t ih => exact fun h => ih (inada_backward U hβ0 hβ1 hβR hy hτ hopt (hpos t) h)
    intro t
    rw [← h0]
    rcases (hopt.1.2.1 t).lt_or_eq with ht | ht
    · exact absurd (hback t ht) (by rw [← h0]; exact lt_irrefl 0)
    · exact ht.symm

/-- **Proposition 2, corrected** (LS, p. 386). Consider an initial equilibrium under no borrowing
with consumption `c̄` and taxes `τ̄` in which `b̄_{t+1} > 0` for all `t` and the borrowing plan
satisfies the transversality condition (10.2.4). Let `τ̂` have the same present value as `τ̄`
(10.3.6) and satisfy `b̂_t = ∑ⱼ R^{-j}(c̄_{t+j} + τ̂_{t+j} − y_{t+j}) ≥ 0` for all `t`. Then `c̄`,
financed by `b̂`, is optimal under `τ̂` (and `b̂₀ = b₀`). -/
theorem proposition_2 (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {y τb τh c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτb : Summable fun s => R⁻¹ ^ s * τb s) (hτh : Summable fun s => R⁻¹ ^ s * τh s)
    (hopt : NBOptimal (U.lifetime β) R y τb b0 c b) (hpos : ∀ t, 0 < b (t + 1))
    (htvc : Tendsto (fun T => R⁻¹ ^ T * b T) atTop (𝓝 0))
    (hpv : ∑' s, R⁻¹ ^ s * τh s = ∑' s, R⁻¹ ^ s * τb s)
    (hbh : ∀ t, 0 ≤ fwdPV R (fun s => c s + τh s - y s) t) :
    NBOptimal (U.lifetime β) R y τh b0 c (fwdPV R fun s => c s + τh s - y s) := by
  have hRβ := examples_inv hβR
  have hR := examples_R_pos hβ0 hβR
  have hR0 : R ≠ 0 := hR.ne'
  have hcs := (nb_pv_le hR hy hτb hopt.1).1
  have hc0 := hopt.1.2.1
  -- step 1: `b₀` is the present value of `c̄ + τ̄ − y`
  have hab : Summable fun s => R⁻¹ ^ s * (c s + τb s - y s) := by
    simpa [mul_add, mul_sub] using (hcs.add hτb).sub hy
  have hah : Summable fun s => R⁻¹ ^ s * (c s + τh s - y s) := by
    simpa [mul_add, mul_sub] using (hcs.add hτh).sub hy
  have hb0 : b0 = fwdPV R (fun s => c s + τb s - y s) 0 := by
    rw [← hopt.1.1]
    exact eq_10_3_4 hR0 hab (nb_budget_binds U hβ0 hβ1 hβR hy hτb hopt) 0 (by simpa using htvc)
  have hsplit : ∀ τ : ℕ → ℝ, (Summable fun s => R⁻¹ ^ s * τ s) →
      fwdPV R (fun s => c s + τ s - y s) 0 =
        ∑' s, R⁻¹ ^ s * c s + ∑' s, R⁻¹ ^ s * τ s - ∑' s, R⁻¹ ^ s * y s := by
    intro τ hτ
    rw [fwdPV_zero, ← hcs.tsum_add hτ, ← (hcs.add hτ).tsum_sub hy]
    congr 1
    funext s
    ring
  have hb0h : fwdPV R (fun s => c s + τh s - y s) 0 = b0 := by
    rw [hb0, hsplit τh hτh, hsplit τb hτb, hpv]
  -- step 2: consumption is constant
  have hconst := nb_interior_constant U hβ0 hβ1 hβR hy hτb hopt hpos
  set κ := c 0 with hκ
  have hcfun : c = fun _ => κ := funext hconst
  -- feasibility of `(c̄, b̂)` under `τ̂`
  have hfeas : NBFeasible R y τh b0 c (fwdPV R fun s => c s + τh s - y s) := by
    refine ⟨hb0h, hc0, fun t => ?_, fun t => hbh (t + 1)⟩
    have := fwdPV_succ hR0 hah t
    linarith
  refine ⟨hfeas, fun c' b' h' => ?_⟩
  -- step 3: every competitor has present value at most that of `c̄`
  obtain ⟨hs', hpv'⟩ := nb_pv_le hR hy hτh h'
  have hpvc : ∑' s, R⁻¹ ^ s * c s = b0 + ∑' s, R⁻¹ ^ s * (y s - τh s) := by
    have h1 : ∑' s, R⁻¹ ^ s * (y s - τh s) = ∑' s, R⁻¹ ^ s * y s - ∑' s, R⁻¹ ^ s * τh s := by
      rw [← hy.tsum_sub hτh]
      congr 1
      funext s
      ring
    rw [h1, ← hb0h, hsplit τh hτh]
    ring
  have hle : ∑' s, β ^ s * c' s ≤ κ / (1 - β) := by
    have hk : ∑' s, R⁻¹ ^ s * c s = κ / (1 - β) := by
      rw [hcfun, hRβ, tsum_mul_right, tsum_geometric_of_lt_one hβ0.le hβ1, div_eq_inv_mul]
    rw [hRβ] at hpv' hpvc
    rw [hRβ] at hk
    linarith
  rw [hRβ] at hs'
  rcases (hc0 0).lt_or_eq with hκpos | hκzero
  · rw [hcfun]
    exact (U.constant_optimal hβ0 hβ1 hκpos h'.2.1 hs' hle).1
  · -- zero consumption: the only feasible plan consumes nothing
    rw [hκ, ← hκzero, zero_div] at hle
    have hnn : ∀ s, 0 ≤ β ^ s * c' s := fun s => mul_nonneg (pow_nonneg hβ0.le s) (h'.2.1 s)
    have hzero : ∑' s, β ^ s * c' s = 0 := le_antisymm hle (tsum_nonneg hnn)
    have hall : ∀ s, β ^ s * c' s = 0 := by
      have h0 := (hasSum_zero_iff_of_nonneg hnn).1 (hzero ▸ hs'.hasSum)
      exact fun s => congrFun h0 s
    have hc'0 : c' = c := by
      funext s
      have := hall s
      rw [hcfun]
      simp only
      rw [hκ, ← hκzero]
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (pow_pos hβ0 s).ne'
      · exact h
    rw [hc'0]

/-- The tax change of `proposition_2_printed_false`: a transfer of `1/2` at `t = 0`. -/
noncomputable def cexTransfer (t : ℕ) : ℝ := if t = 0 then -(1 / 2) else 0

/-- **Proposition 2 as printed is false** (LS, p. 386). Take any utility, `y_t = 1`, `b₀ = 1` and
no taxes. The plan `c̄_t = 2 − β`, `b̄_t = 1` is optimal under no borrowing, with `b̄_{t+1} > 0`
for all `t` and the transversality condition. The tax change `τ̂ = cexTransfer` (a transfer of
`1/2` at `t = 0`) gives `b̂_t ≥ 0` for all `t`, as the printed statement requires, but `c̄`
is not an
equilibrium allocation under `τ̂`: the present-value condition (10.3.6) fails. -/
theorem proposition_2_printed_false (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) :
    NBOptimal (U.lifetime β) R (fun _ => 1) 0 1 (fun _ => 2 - β) (fun _ => 1) ∧
      (∀ t, (0 : ℝ) < (fun _ => (1 : ℝ)) (t + 1)) ∧
      Tendsto (fun T => R⁻¹ ^ T * (fun _ => (1 : ℝ)) T) atTop (𝓝 0) ∧
      (∀ t, 0 ≤ fwdPV R (fun s => (fun _ => 2 - β) s + cexTransfer s - (fun _ => (1 : ℝ)) s) t) ∧
      ∑' s, R⁻¹ ^ s * cexTransfer s ≠ ∑' s, R⁻¹ ^ s * (0 : ℕ → ℝ) s ∧
      ¬ ∃ b, NBOptimal (U.lifetime β) R (fun _ => 1) cexTransfer 1 (fun _ => 2 - β) b := by
  have hRβ := examples_inv hβR
  have hR := examples_R_pos hβ0 hβR
  have hR0 : R ≠ 0 := hR.ne'
  have hg := summable_geometric_of_lt_one hβ0.le hβ1
  have hy : Summable fun s => R⁻¹ ^ s * (fun _ : ℕ => (1 : ℝ)) s := by
    rw [hRβ]
    simpa using hg
  have hτ : Summable fun s => R⁻¹ ^ s * (0 : ℕ → ℝ) s := by simp
  have hκ : 0 < 2 - β := by linarith
  have hfin : ∀ s ∉ Finset.range 1, R⁻¹ ^ s * cexTransfer s = 0 := by
    intro s hs
    rw [Finset.mem_range, not_lt] at hs
    simp [cexTransfer, show s ≠ 0 by omega]
  have hτh : Summable fun s => R⁻¹ ^ s * cexTransfer s := summable_of_ne_finset_zero hfin
  have hpvh : ∑' s, R⁻¹ ^ s * cexTransfer s = -(1 / 2) := by
    rw [tsum_eq_sum hfin]
    simp [cexTransfer]
  have hgeo : ∑' t, β ^ t * (1 : ℝ) = 1 / (1 - β) := by
    simp [tsum_geometric_of_lt_one hβ0.le hβ1]
  have hbud : ∀ t, (2 - β) + R⁻¹ * 1 ≤ 1 - (0 : ℕ → ℝ) t + 1 := by
    intro t
    rw [hRβ]
    norm_num
  refine ⟨⟨⟨rfl, fun _ => hκ.le, hbud, fun _ => zero_le_one⟩, fun c' b' h' => ?_⟩,
    fun _ => one_pos, ?_, fun t => ?_, ?_, ?_⟩
  · obtain ⟨hs, hpv'⟩ := nb_pv_le hR hy hτ h'
    rw [hRβ] at hs hpv'
    simp only [Pi.zero_apply, sub_zero] at hpv'
    rw [hgeo] at hpv'
    refine (U.constant_optimal hβ0 hβ1 hκ h'.2.1 hs (le_trans hpv' (le_of_eq ?_))).1
    have : (1 : ℝ) - β ≠ 0 := by linarith
    field_simp
    ring
  · simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hR.le)
      (by rw [hRβ]; exact hβ1)
  · -- `b̂_t = 1 + fwdPV(τ̂) t ≥ 1/2`
    have hconst : Summable fun s => R⁻¹ ^ s * (fun _ : ℕ => 1 - β) s := by
      rw [hRβ]
      simpa using hg.mul_right (1 - β)
    have heq : (fun s => (fun _ => 2 - β) s + cexTransfer s - (fun _ => (1 : ℝ)) s) =
        fun s => (fun _ : ℕ => 1 - β) s + cexTransfer s := by
      funext s
      simp only
      ring
    rw [heq, fwdPV_add hR0 hconst hτh]
    have h1 : fwdPV R (fun _ => 1 - β) t = 1 := by
      unfold fwdPV
      rw [hRβ, tsum_mul_right, tsum_geometric_of_lt_one hβ0.le hβ1]
      have : (1 : ℝ) - β ≠ 0 := by linarith
      field_simp
    have h2 : -(1 / 2) ≤ fwdPV R cexTransfer t := by
      unfold fwdPV
      have hfin' : ∀ j ∉ Finset.range 1, R⁻¹ ^ j * cexTransfer (t + j) = 0 := by
        intro j hj
        rw [Finset.mem_range, not_lt] at hj
        have htj : t + j ≠ 0 := by omega
        simp only [cexTransfer, htj, ↓reduceIte, mul_zero]
      rw [tsum_eq_sum hfin']
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, add_zero,
        cexTransfer]
      split_ifs <;> norm_num
    linarith
  · rw [hpvh]
    simp
  · rintro ⟨b, ⟨-, hmax⟩⟩
    -- a richer plan: consume the transfer at `t = 0`
    have hfeas : NBFeasible R (fun _ => 1) cexTransfer 1
        (Function.update (fun _ => 2 - β) 0 (2 - β + 1 / 2)) (fun _ => 1) := by
      refine ⟨rfl, fun s => ?_, fun s => ?_, fun _ => zero_le_one⟩
      · by_cases hs : s = 0
        · subst hs
          simp only [Function.update_self]
          linarith
        · rw [Function.update_of_ne hs]
          exact hκ.le
      · rw [hRβ]
        by_cases hs : s = 0
        · subst hs
          simp [cexTransfer]
          linarith
        · rw [Function.update_of_ne hs]
          norm_num [cexTransfer, hs]
    have hcs : Summable fun t => β ^ t * (fun _ : ℕ => 2 - β) t := by
      simpa using hg.mul_right (2 - β)
    have hf := U.summable_utility hβ0.le hβ1 (fun _ => hκ.le) hcs
    have hlt := U.lifetime_update_lt hβ0 hf (t := 0) hκ.le (by linarith : 2 - β < 2 - β + 1 / 2)
    exact absurd (hmax _ _ hfeas) (not_le.2 hlt)

end LS.RicardianEquivalence
