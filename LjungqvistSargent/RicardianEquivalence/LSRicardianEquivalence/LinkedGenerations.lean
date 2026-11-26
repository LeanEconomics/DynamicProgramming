/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRicardianEquivalence.Proposition2

/-!
# The linked-generations interpretation

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §10.4, p. 387.

A one-period-lived agent born at `t` with bequest `b_t` maximises `u(c_t) + βV_{t+1}(b_{t+1})`
subject to (10.4.2) `c_t + R⁻¹ b_{t+1} ≤ y_t − τ_t + b_t` and `b_{t+1} ≥ 0`. We define the
dynasty's value `V_t(b)` as the supremum of lifetime utility over continuation plans from `t`
feasible under the no-borrowing constraint (bequests play the role of savings), and prove, for a
nonnegative net endowment `y − τ ≥ 0`:

* `eq_10_4_1`: `V_t` satisfies the recursion (10.4.1)–(10.4.2);
* `linked_generations_optimal`: along an optimal plan of the infinitely lived household with no
  borrowing, every generation's choice `(c_t, b_{t+1})` attains the maximum in (10.4.1), and the
  continuation from every date is optimal;
* `linked_generations_converse`: conversely, if every generation's choice attains the maximum in
  (10.4.1) and the bequests satisfy `βᵀ b_T → 0`, the dynasty's plan is optimal. Together these
  are the book's claim that "in consumption outcomes, this model is equivalent to the previous
  model with a no-borrowing constraint";
* `linked_generations_ricardian`: the restricted Ricardian proposition with an operative bequest
  motive `b_{t+1} > 0`, qualified as in the corrected Proposition 2.
-/

open Filter Topology

namespace LS.RicardianEquivalence

/-- The continuation plans of the generation born at `t` with bequest `bq`: plans indexed from
`0`, feasible under no borrowing for the endowment and taxes from date `t` on. -/
def DynastyFeasible (R : ℝ) (y τ : ℕ → ℝ) (t : ℕ) (bq : ℝ) (c b : ℕ → ℝ) : Prop :=
  NBFeasible R (fun s => y (t + s)) (fun s => τ (t + s)) bq c b

/-- The dynasty's value `V_t(b)`: the supremum of lifetime utility over continuation plans from
date `t` with bequest `b` (LS, p. 387). -/
noncomputable def dynastyValue (U : Utility) (β R : ℝ) (y τ : ℕ → ℝ) (t : ℕ) (bq : ℝ) : ℝ :=
  sSup {v | ∃ c b, DynastyFeasible R y τ t bq c b ∧ v = U.lifetime β c}

/-- The bound `K_t(b) = (u(1) − u'(1))/(1 − β) + u'(1)(b + ∑ βˢ(y_{t+s} − τ_{t+s}))` on lifetime
utility from date `t` with bequest `b`. -/
noncomputable def dynastyBound (U : Utility) (β : ℝ) (y τ : ℕ → ℝ) (t : ℕ) (bq : ℝ) : ℝ :=
  (U.u 1 - U.du 1) / (1 - β) + U.du 1 * (bq + ∑' s, β ^ s * (y (t + s) - τ (t + s)))

/-- Lifetime utility splits as `u(c₀) + β ∑ βˢ u(c_{s+1})`. -/
theorem lifetime_split (U : Utility) {β : ℝ} {c : ℕ → ℝ}
    (hs : Summable fun s => β ^ s * U.u (c s)) :
    U.lifetime β c = U.u (c 0) + β * U.lifetime β (fun s => c (s + 1)) := by
  unfold Utility.lifetime
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, one_mul]
  congr 1
  congr 1
  funext s
  ring

/-- Every continuation plan has summable discounted consumption and utility. -/
theorem dynasty_summable (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ : ℕ → ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) {t : ℕ} {bq : ℝ} {c b : ℕ → ℝ}
    (h : DynastyFeasible R y τ t bq c b) :
    (Summable fun s => β ^ s * c s) ∧ (Summable fun s => β ^ s * U.u (c s)) ∧
      ∑' s, β ^ s * c s ≤ bq + ∑' s, β ^ s * (y (t + s) - τ (t + s)) := by
  have hRβ := examples_inv hβR
  have hR := examples_R_pos hβ0 hβR
  obtain ⟨hs, hpv⟩ := nb_pv_le hR (basic_summable_shift hR.ne' hy t)
    (basic_summable_shift hR.ne' hτ t) h
  rw [hRβ] at hs hpv
  exact ⟨hs, U.summable_utility hβ0.le hβ1 h.2.1 hs, hpv⟩

/-- Lifetime utility of any continuation plan from `t` with bequest `b` is at most `K_t(b)`. -/
theorem dynasty_le_bound (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ : ℕ → ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) {t : ℕ} {bq : ℝ} {c b : ℕ → ℝ}
    (h : DynastyFeasible R y τ t bq c b) : U.lifetime β c ≤ dynastyBound U β y τ t bq := by
  obtain ⟨hs, hf, hpv⟩ := dynasty_summable U hβ0 hβ1 hβR hy hτ h
  have hgeo := summable_geometric_of_lt_one hβ0.le hβ1
  have hg : Summable fun s => β ^ s * (U.u 1 - U.du 1) + U.du 1 * (β ^ s * c s) :=
    (hgeo.mul_right _).add (hs.mul_left _)
  have hpt : ∀ s, β ^ s * U.u (c s) ≤ β ^ s * (U.u 1 - U.du 1) + U.du 1 * (β ^ s * c s) := by
    intro s
    have := (U.u_bounds (h.2.1 s)).2
    have := pow_pos hβ0 s
    nlinarith
  refine (hf.tsum_le_tsum hpt hg).trans ?_
  rw [(hgeo.mul_right _).tsum_add (hs.mul_left _), tsum_mul_right, tsum_mul_left,
    tsum_geometric_of_lt_one hβ0.le hβ1]
  unfold dynastyBound
  have hd := U.du_pos one_pos
  have := mul_le_mul_of_nonneg_left hpv hd.le
  rw [div_eq_inv_mul]
  linarith

/-- With a nonnegative net endowment and `b ≥ 0`, the generation can consume its resources
`y_t − τ_t + b` now and endowments thereafter: the set of continuation plans is nonempty. -/
theorem dynasty_nonempty {R : ℝ} {y τ : ℕ → ℝ} (he : ∀ s, 0 ≤ y s - τ s) (t : ℕ) {bq : ℝ}
    (hbq : 0 ≤ bq) :
    DynastyFeasible R y τ t bq (fun s => if s = 0 then y t - τ t + bq else y (t + s) - τ (t + s))
      (fun s => if s = 0 then bq else 0) := by
  refine ⟨by simp, fun s => ?_, fun s => ?_, fun s => by simp⟩
  · dsimp only
    split_ifs
    · linarith [he t]
    · exact he _
  · rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp
    · simp [Nat.pos_iff_ne_zero.1 h]

/-- The tail of a continuation plan from `t` is a continuation plan from `t + 1` with bequest
`b₁`. -/
theorem dynasty_tail {R : ℝ} {y τ : ℕ → ℝ} {t : ℕ} {bq : ℝ} {c b : ℕ → ℝ}
    (h : DynastyFeasible R y τ t bq c b) :
    DynastyFeasible R y τ (t + 1) (b 1) (fun s => c (s + 1)) (fun s => b (s + 1)) := by
  obtain ⟨-, hc0, hb, hnb⟩ := h
  refine ⟨rfl, fun s => hc0 _, fun s => ?_, fun s => hnb _⟩
  have := hb (s + 1)
  simp only [show t + (s + 1) = t + 1 + s by ring] at this
  exact this

/-- Concatenating a first-period choice with a continuation plan from `t + 1`. -/
theorem dynasty_cons (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {y τ : ℕ → ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) {t : ℕ} {bq c0 bq' : ℝ} (hc0 : 0 ≤ c0)
    (hbq' : 0 ≤ bq') (hbud : c0 + R⁻¹ * bq' ≤ y t - τ t + bq) {c b : ℕ → ℝ}
    (h : DynastyFeasible R y τ (t + 1) bq' c b) :
    DynastyFeasible R y τ t bq (fun s => if s = 0 then c0 else c (s - 1))
        (fun s => if s = 0 then bq else b (s - 1)) ∧
      U.lifetime β (fun s => if s = 0 then c0 else c (s - 1)) =
        U.u c0 + β * U.lifetime β c := by
  obtain ⟨h0, hc, hb, hnb⟩ := h
  have hfeas : DynastyFeasible R y τ t bq (fun s => if s = 0 then c0 else c (s - 1))
      (fun s => if s = 0 then bq else b (s - 1)) := by
    refine ⟨by simp, fun s => ?_, fun s => ?_, fun s => ?_⟩
    · dsimp only
      split_ifs
      · exact hc0
      · exact hc _
    · rcases Nat.eq_zero_or_pos s with hs | hs
      · subst hs
        simp only [↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel, h0, add_zero]
        exact hbud
      · obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have := hb n
        simp only [show t + 1 + n = t + (n + 1) by ring] at this
        exact this
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos s with hs | hs
      · subst hs
        rw [h0]
        exact hbq'
      · obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
        exact hnb n
  refine ⟨hfeas, ?_⟩
  rw [lifetime_split U (dynasty_summable U hβ0 hβ1 hβR hy hτ hfeas).2.1]
  simp

/-- The plan-value set from `t` with bequest `b` is bounded above by `K_t(b)`. -/
theorem dynasty_bddAbove (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ : ℕ → ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (t : ℕ) (bq : ℝ) :
    BddAbove {v | ∃ c b, DynastyFeasible R y τ t bq c b ∧ v = U.lifetime β c} := by
  refine ⟨dynastyBound U β y τ t bq, ?_⟩
  rintro v ⟨c, b, h, rfl⟩
  exact dynasty_le_bound U hβ0 hβ1 hβR hy hτ h

/-- `V_t(b) ≤ K_t(b)` for `b ≥ 0`. -/
theorem dynastyValue_le_bound (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ : ℕ → ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (he : ∀ s, 0 ≤ y s - τ s) (t : ℕ) {bq : ℝ}
    (hbq : 0 ≤ bq) : dynastyValue U β R y τ t bq ≤ dynastyBound U β y τ t bq :=
  csSup_le ⟨_, _, _, dynasty_nonempty he t hbq, rfl⟩ fun _ ⟨_, _, hf, hv⟩ =>
    hv ▸ dynasty_le_bound U hβ0 hβ1 hβR hy hτ hf

/-- The right side of (10.4.1) is a bounded-above set. -/
theorem dynasty_rhs_bddAbove (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ : ℕ → ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (he : ∀ s, 0 ≤ y s - τ s) (t : ℕ) {bq : ℝ}
    (hbq : 0 ≤ bq) :
    BddAbove {v | ∃ c bq', 0 ≤ c ∧ 0 ≤ bq' ∧ c + R⁻¹ * bq' ≤ y t - τ t + bq ∧
      v = U.u c + β * dynastyValue U β R y τ (t + 1) bq'} := by
  have hR := examples_R_pos hβ0 hβR
  have hW0 : 0 ≤ y t - τ t + bq := by linarith [he t]
  refine ⟨U.u (y t - τ t + bq) + β * dynastyBound U β y τ (t + 1) (R * (y t - τ t + bq)), ?_⟩
  rintro v ⟨c, bq', hc, hbq', hbud, rfl⟩
  have hcW : c ≤ y t - τ t + bq := by
    have := mul_nonneg (inv_nonneg.2 hR.le) hbq'
    linarith
  have hbW : bq' ≤ R * (y t - τ t + bq) := by
    have h1 : R⁻¹ * bq' ≤ y t - τ t + bq := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hR.le
    rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at h2
  have hu := U.strictMono.monotoneOn (Set.mem_Ici.2 hc) (Set.mem_Ici.2 hW0) hcW
  have hV := dynastyValue_le_bound U hβ0 hβ1 hβR hy hτ he (t + 1) hbq'
  have hK : dynastyBound U β y τ (t + 1) bq' ≤
      dynastyBound U β y τ (t + 1) (R * (y t - τ t + bq)) := by
    unfold dynastyBound
    have := U.du_pos one_pos
    nlinarith
  nlinarith

/-- **The dynasty's recursion** (LS, (10.4.1)–(10.4.2), p. 387). With a nonnegative net endowment
and `b ≥ 0`, `V_t(b) = max {u(c) + βV_{t+1}(b') : c ≥ 0, b' ≥ 0, c + R⁻¹b' ≤ y_t − τ_t + b}`. -/
theorem eq_10_4_1 (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβR : β * R = 1)
    {y τ : ℕ → ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s) (hτ : Summable fun s => R⁻¹ ^ s * τ s)
    (he : ∀ s, 0 ≤ y s - τ s) (t : ℕ) {bq : ℝ} (hbq : 0 ≤ bq) :
    dynastyValue U β R y τ t bq = sSup {v | ∃ c bq', 0 ≤ c ∧ 0 ≤ bq' ∧
      c + R⁻¹ * bq' ≤ y t - τ t + bq ∧ v = U.u c + β * dynastyValue U β R y τ (t + 1) bq'} := by
  have hR := examples_R_pos hβ0 hβR
  -- the plan-value sets are nonempty and bounded above
  have hne : ∀ t' bq', 0 ≤ bq' →
      {v | ∃ c b, DynastyFeasible R y τ t' bq' c b ∧ v = U.lifetime β c}.Nonempty :=
    fun t' bq' h => ⟨_, _, _, dynasty_nonempty he t' h, rfl⟩
  have hbdd := dynasty_bddAbove U hβ0 hβ1 hβR hy hτ
  set W := y t - τ t + bq with hW
  have hW0 : 0 ≤ W := by linarith [he t]
  have hRne : {v | ∃ c bq', 0 ≤ c ∧ 0 ≤ bq' ∧ c + R⁻¹ * bq' ≤ W ∧
      v = U.u c + β * dynastyValue U β R y τ (t + 1) bq'}.Nonempty :=
    ⟨_, W, 0, hW0, le_rfl, by simp, rfl⟩
  have hRbdd := dynasty_rhs_bddAbove U hβ0 hβ1 hβR hy hτ he t hbq
  apply le_antisymm
  · -- `V_t(b) ≤` the right side: split any plan into its first period and its tail
    refine csSup_le (hne t bq hbq) ?_
    rintro v ⟨c, b, hf, rfl⟩
    have hsplit := lifetime_split U (dynasty_summable U hβ0 hβ1 hβR hy hτ hf).2.1
    have htail := dynasty_tail hf
    have hle1 : U.lifetime β (fun s => c (s + 1)) ≤ dynastyValue U β R y τ (t + 1) (b 1) :=
      le_csSup (hbdd _ _) ⟨_, _, htail, rfl⟩
    obtain ⟨h0, hc0, hbud, hnb⟩ := hf
    have hmem : U.u (c 0) + β * dynastyValue U β R y τ (t + 1) (b 1) ∈
        {v | ∃ c bq', 0 ≤ c ∧ 0 ≤ bq' ∧ c + R⁻¹ * bq' ≤ W ∧
          v = U.u c + β * dynastyValue U β R y τ (t + 1) bq'} := by
      refine ⟨c 0, b 1, hc0 0, hnb 0, ?_, rfl⟩
      have := hbud 0
      simp only [add_zero, h0] at this
      exact this
    rw [hsplit]
    exact le_trans (by nlinarith) (le_csSup hRbdd hmem)
  · -- the right side `≤ V_t(b)`: concatenate a first-period choice with any continuation
    refine csSup_le hRne ?_
    rintro v ⟨c0, bq', hc0, hbq', hbud, rfl⟩
    have hle : dynastyValue U β R y τ (t + 1) bq' ≤
        (dynastyValue U β R y τ t bq - U.u c0) / β := by
      refine csSup_le (hne (t + 1) bq' hbq') ?_
      rintro w ⟨c, b, hf, rfl⟩
      obtain ⟨hcons, hval⟩ := dynasty_cons U hβ0 hβ1 hβR hy hτ hc0 hbq' hbud hf
      have : U.lifetime β (fun s => if s = 0 then c0 else c (s - 1)) ≤
          dynastyValue U β R y τ t bq := le_csSup (hbdd t bq) ⟨_, _, hcons, rfl⟩
      rw [hval] at this
      rw [le_div_iff₀ hβ0]
      linarith
    rw [le_div_iff₀ hβ0] at hle
    linarith

/-- An optimal plan of the infinitely lived household from date `0` is a continuation plan from
date `0`. -/
theorem dynasty_shift {R : ℝ} {y τ c b : ℕ → ℝ} {b0 : ℝ} (h : NBFeasible R y τ b0 c b) (t : ℕ) :
    DynastyFeasible R y τ t (b t) (fun s => c (t + s)) (fun s => b (t + s)) := by
  obtain ⟨-, hc0, hb, hnb⟩ := h
  refine ⟨by simp, fun s => hc0 _, fun s => ?_, fun s => ?_⟩
  · have := hb (t + s)
    simp only [show t + s + 1 = t + (s + 1) by ring] at this
    exact this
  · have := hnb (t + s)
    simp only [show t + s + 1 = t + (s + 1) by ring] at this
    exact this

/-- **Linked generations, consumption outcomes** (LS, p. 387). Along an optimal no-borrowing plan
`(c, b)` with `b₀ ≥ 0` (and `y − τ ≥ 0`), every generation's choice `(c_t, b_{t+1})` attains the
maximum in (10.4.1): `V_t(b_t) = u(c_t) + βV_{t+1}(b_{t+1})`, and the continuation from every date
attains `V_t(b_t)`. -/
theorem linked_generations_optimal (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (he : ∀ s, 0 ≤ y s - τ s) (hb0 : 0 ≤ b0)
    (hopt : NBOptimal (U.lifetime β) R y τ b0 c b) (t : ℕ) :
    U.lifetime β (fun s => c (t + s)) = dynastyValue U β R y τ t (b t) ∧
      dynastyValue U β R y τ t (b t) =
        U.u (c t) + β * dynastyValue U β R y τ (t + 1) (b (t + 1)) := by
  have hbt : ∀ t, 0 ≤ b t := by
    intro t
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      rw [hopt.1.1]
      exact hb0
    · obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
      exact hopt.1.2.2.2 n
  have hbdd := dynasty_bddAbove U hβ0 hβ1 hβR hy hτ
  -- the continuation from `t` attains `V_t(b_t)`, by induction on `t`
  have hstep : ∀ t, U.lifetime β (fun s => c (t + s)) = dynastyValue U β R y τ t (b t) →
      U.lifetime β (fun s => c (t + 1 + s)) = dynastyValue U β R y τ (t + 1) (b (t + 1)) ∧
        dynastyValue U β R y τ t (b t) =
          U.u (c t) + β * dynastyValue U β R y τ (t + 1) (b (t + 1)) := by
    intro t ht
    have hf := dynasty_shift hopt.1 t
    have hsplit := lifetime_split U (dynasty_summable U hβ0 hβ1 hβR hy hτ hf).2.1
    have hcongr : (fun s => c (t + (s + 1))) = fun s => c (t + 1 + s) := by
      funext s
      congr 1
      ring
    simp only [add_zero, hcongr] at hsplit
    have hle1 : U.lifetime β (fun s => c (t + 1 + s)) ≤
        dynastyValue U β R y τ (t + 1) (b (t + 1)) :=
      le_csSup (hbdd _ _) ⟨_, _, dynasty_shift hopt.1 (t + 1), rfl⟩
    have hbell := eq_10_4_1 U hβ0 hβ1 hβR hy hτ he t (hbt t)
    have hle2 : U.u (c t) + β * dynastyValue U β R y τ (t + 1) (b (t + 1)) ≤
        dynastyValue U β R y τ t (b t) := by
      rw [hbell]
      exact le_csSup (dynasty_rhs_bddAbove U hβ0 hβ1 hβR hy hτ he t (hbt t))
        ⟨c t, b (t + 1), hopt.1.2.1 t, hopt.1.2.2.2 t, hopt.1.2.2.1 t, rfl⟩
    constructor
    · by_contra hne
      have hlt := lt_of_le_of_ne hle1 hne
      have : U.lifetime β (fun s => c (t + s)) < dynastyValue U β R y τ t (b t) := by
        rw [hsplit]
        nlinarith
      exact absurd ht this.ne
    · apply le_antisymm _ hle2
      rw [← ht, hsplit]
      nlinarith
  have hall : ∀ t, U.lifetime β (fun s => c (t + s)) = dynastyValue U β R y τ t (b t) := by
    intro t
    induction t with
    | zero =>
      simp only [zero_add]
      apply le_antisymm
      · exact le_csSup (hbdd _ _) ⟨_, _, by simpa using dynasty_shift hopt.1 0, by simp⟩
      · refine csSup_le ⟨_, _, _, dynasty_nonempty he 0 (hbt 0), rfl⟩ ?_
        rintro v ⟨c', b', hf, rfl⟩
        have hf' : NBFeasible R y τ b0 c' b' := by
          have h0 := hopt.1.1
          simp only [DynastyFeasible, zero_add] at hf
          exact ⟨hf.1.trans h0, hf.2⟩
        exact hopt.2 c' b' hf'
    | succ t ih => exact (hstep t ih).1
  exact ⟨hall t, (hstep t (hall t)).2⟩

/-- Lifetime utility of any continuation plan is at least `u(0)/(1 − β)`. -/
theorem dynasty_ge_bound (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ : ℕ → ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) {t : ℕ} {bq : ℝ} {c b : ℕ → ℝ}
    (h : DynastyFeasible R y τ t bq c b) : U.u 0 / (1 - β) ≤ U.lifetime β c := by
  have hf := (dynasty_summable U hβ0 hβ1 hβR hy hτ h).2.1
  have hgeo := summable_geometric_of_lt_one hβ0.le hβ1
  have hle : ∑' s, β ^ s * U.u 0 ≤ U.lifetime β c :=
    (hgeo.mul_right _).tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left
      (U.u_bounds (h.2.1 s)).1 (pow_nonneg hβ0.le s)) hf
  rwa [tsum_mul_right, tsum_geometric_of_lt_one hβ0.le hβ1, ← div_eq_inv_mul] at hle

/-- **Linked generations, converse** (LS, p. 387). If every generation's choice `(c_t, b_{t+1})`
of a feasible plan attains the maximum in (10.4.1), `V_t(b_t) = u(c_t) + βV_{t+1}(b_{t+1})`, and
bequests satisfy `βᵀ b_T → 0`, then the dynasty's plan is optimal for the infinitely lived
household under no borrowing. -/
theorem linked_generations_converse (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τ c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτ : Summable fun s => R⁻¹ ^ s * τ s) (he : ∀ s, 0 ≤ y s - τ s) (hb0 : 0 ≤ b0)
    (hfeas : NBFeasible R y τ b0 c b)
    (hbell : ∀ t, dynastyValue U β R y τ t (b t) =
      U.u (c t) + β * dynastyValue U β R y τ (t + 1) (b (t + 1)))
    (htvc : Tendsto (fun T => β ^ T * b T) atTop (𝓝 0)) :
    NBOptimal (U.lifetime β) R y τ b0 c b := by
  have hRβ := examples_inv hβR
  have hbt : ∀ t, 0 ≤ b t := by
    intro t
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      rw [hfeas.1]
      exact hb0
    · obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
      exact hfeas.2.2.2 n
  set V := fun t => dynastyValue U β R y τ t (b t) with hV
  -- iterate the recursion
  have hiter : ∀ T, V 0 = ∑ t ∈ Finset.range T, β ^ t * U.u (c t) + β ^ T * V T := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [ih, Finset.sum_range_succ]
      simp only [hV]
      rw [hbell T, pow_succ]
      ring
  -- bounds on `V_T(b_T)`
  have hlow : ∀ T, U.u 0 / (1 - β) ≤ V T := fun T =>
    (dynasty_ge_bound U hβ0 hβ1 hβR hy hτ (dynasty_nonempty he T (hbt T))).trans
      (le_csSup (dynasty_bddAbove U hβ0 hβ1 hβR hy hτ T (b T)) ⟨_, _,
        dynasty_nonempty he T (hbt T), rfl⟩)
  have hupp : ∀ T, V T ≤ dynastyBound U β y τ T (b T) := fun T =>
    dynastyValue_le_bound U hβ0 hβ1 hβR hy hτ he T (hbt T)
  have hgeo := tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
  have hes : Summable fun s => β ^ s * (y s - τ s) := by
    have := (hy.sub hτ)
    rw [hRβ] at this
    simpa [mul_sub] using this
  have htail : Tendsto (fun T => β ^ T * ∑' s, β ^ s * (y (T + s) - τ (T + s))) atTop (𝓝 0) := by
    refine (tendsto_sum_nat_add fun s => β ^ s * (y s - τ s)).congr fun T => ?_
    rw [← tsum_mul_left]
    congr 1
    funext s
    rw [add_comm s T, pow_add]
    ring
  have hlowT : Tendsto (fun T => β ^ T * (U.u 0 / (1 - β))) atTop (𝓝 0) := by
    simpa using hgeo.mul_const (U.u 0 / (1 - β))
  have huppT : Tendsto (fun T => β ^ T * dynastyBound U β y τ T (b T)) atTop (𝓝 0) := by
    have h := ((hgeo.mul_const ((U.u 1 - U.du 1) / (1 - β))).add
      ((htvc.add htail).const_mul (U.du 1)))
    simp only [zero_mul, add_zero, mul_zero] at h
    refine h.congr fun T => ?_
    unfold dynastyBound
    ring
  have hVT : Tendsto (fun T => β ^ T * V T) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlowT huppT
      (fun T => mul_le_mul_of_nonneg_left (hlow T) (pow_nonneg hβ0.le T))
      (fun T => mul_le_mul_of_nonneg_left (hupp T) (pow_nonneg hβ0.le T))
  -- the plan attains `V_0(b₀)`
  have hf0 : DynastyFeasible R y τ 0 b0 c b := by
    simpa [DynastyFeasible] using hfeas
  have hfs := (dynasty_summable U hβ0 hβ1 hβR hy hτ hf0).2.1
  have hlim : Tendsto (fun T => ∑ t ∈ Finset.range T, β ^ t * U.u (c t)) atTop (𝓝 (V 0)) := by
    have h := (tendsto_const_nhds (x := V 0)).sub hVT
    rw [sub_zero] at h
    refine h.congr fun T => ?_
    rw [hiter T]
    ring
  have hval : U.lifetime β c = V 0 := tendsto_nhds_unique hfs.hasSum.tendsto_sum_nat hlim
  refine ⟨hfeas, fun c' b' h' => ?_⟩
  have h0' : DynastyFeasible R y τ 0 (b 0) c' b' := by
    rw [hfeas.1]
    simpa [DynastyFeasible] using h'
  rw [hval]
  exact le_csSup (dynasty_bddAbove U hβ0 hβ1 hβR hy hτ 0 (b 0)) ⟨_, _, h0', rfl⟩

/-- **Restricted Ricardian equivalence with an operative bequest motive** (LS, p. 387). Under the
hypotheses of the corrected Proposition 2 (bequests `b̄_{t+1} > 0` at every date in the initial
equilibrium, (10.2.4), (10.3.6), and `b̂_t ≥ 0`), with nonnegative net endowments under the new
taxes and `b₀ ≥ 0`, each generation's choice `(c̄_t, b̂_{t+1})` solves its problem
(10.4.1)–(10.4.2) under the new taxes. -/
theorem linked_generations_ricardian (U : Utility) {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) {y τb τh c b : ℕ → ℝ} {b0 : ℝ} (hy : Summable fun s => R⁻¹ ^ s * y s)
    (hτb : Summable fun s => R⁻¹ ^ s * τb s) (hτh : Summable fun s => R⁻¹ ^ s * τh s)
    (heh : ∀ s, 0 ≤ y s - τh s) (hb0 : 0 ≤ b0)
    (hopt : NBOptimal (U.lifetime β) R y τb b0 c b) (hpos : ∀ t, 0 < b (t + 1))
    (htvc : Tendsto (fun T => R⁻¹ ^ T * b T) atTop (𝓝 0))
    (hpv : ∑' s, R⁻¹ ^ s * τh s = ∑' s, R⁻¹ ^ s * τb s)
    (hbh : ∀ t, 0 ≤ fwdPV R (fun s => c s + τh s - y s) t) (t : ℕ) :
    dynastyValue U β R y τh t (fwdPV R (fun s => c s + τh s - y s) t) =
      U.u (c t) + β * dynastyValue U β R y τh (t + 1) (fwdPV R (fun s => c s + τh s - y s) (t + 1))
    := (linked_generations_optimal U hβ0 hβ1 hβR hy hτh heh hb0
      (proposition_2 U hβ0 hβ1 hβR hy hτb hτh hopt hpos htvc hpv hbh) t).2

end LS.RicardianEquivalence
