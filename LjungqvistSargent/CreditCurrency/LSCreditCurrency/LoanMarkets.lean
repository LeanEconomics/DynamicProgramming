/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCreditCurrency.CompleteMarkets

/-!
# The loan-market interpretation of the Arrow-Debreu equilibrium

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §28.3.4, p. 1176.

Gross one-period returns are `R_t = q_t/q_{t+1}` (so `R_t = β⁻¹` at `q_t = β^t`,
`gov_return_eq`).

* **The government** (`gov_debt_identity`, `gov_pv_iff`, `gov_debt_eq_pv`): with deficits
  `d_t = G_t - τ_t`, a debt sequence `B_{t+1}` satisfying `B_1 = d_0` (that is,
  `R_0 B_0 + d_0 = B_1` with `B_0 = 0`) and `R_{t+1}B_{t+1} + d_{t+1} = B_{t+2}` has
  `q_tB_{t+1} = ∑_{s ≤ t} q_s d_s`; so the present-value budget `∑ q_t d_t = 0` holds iff
  `q_tB_{t+1} → 0`, and then `B_{t+1}` is the present value of the surpluses from `t + 1` on, as
  in the book's definition of `B_1` and `B_2`.
* **Consumers** (`loan_to_ad`, `ad_to_loan`): one-period budgets `c_t + b_t ≤ y_t + R_{t-1}b_{t-1}`
  with `b_{-1} = 0` and the no-Ponzi condition `liminf q_tb_t ≥ 0` imply the Arrow-Debreu budget;
  conversely every Arrow-Debreu-feasible plan is financed by the loans
  `b_t = q_t⁻¹∑_{s ≤ t} q_s(y_s - c_s)`, which satisfy the no-Ponzi condition. Hence
  (`loan_optimal_of_ad`, `ad_implementable`) "the Arrow-Debreu allocation can be implemented
  with a sequence of one-period loan markets".

The no-Ponzi condition is implicit in the book; without it the sequential budget set is larger.
-/

open Filter Topology

namespace LS.CreditCurrency

/-- LS, p. 1176: in the equilibrium of §28.3.2, `R_t = q_{t-1}/q_t = β⁻¹`. -/
theorem gov_return_eq {β : ℝ} (hβ : 0 < β) (t : ℕ) : β ^ t / β ^ (t + 1) = β⁻¹ := by
  rw [pow_succ]
  field_simp

/-- LS, §28.3.4, p. 1176: a debt sequence obeying the one-period government budgets satisfies
`q_tB_{t+1} = ∑_{s ≤ t} q_s d_s`. -/
theorem gov_debt_identity {q d B : ℕ → ℝ} (hq : ∀ t, 0 < q t) (hB1 : B 1 = d 0)
    (hrec : ∀ t, q t / q (t + 1) * B (t + 1) + d (t + 1) = B (t + 2)) (t : ℕ) :
    q t * B (t + 1) = ∑ s ∈ Finset.range (t + 1), q s * d s := by
  induction t with
  | zero => simp [hB1]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih, ← hrec t]
    have := (hq (t + 1)).ne'
    field_simp

/-- LS, §28.3.4, p. 1176: the government's present-value budget holds iff the discounted debt
`q_tB_{t+1}` vanishes in the limit. -/
theorem gov_pv_iff {q d B : ℕ → ℝ} (hq : ∀ t, 0 < q t) (hB1 : B 1 = d 0)
    (hrec : ∀ t, q t / q (t + 1) * B (t + 1) + d (t + 1) = B (t + 2))
    (hs : Summable fun t => q t * d t) :
    ∑' t, q t * d t = 0 ↔ Tendsto (fun t => q t * B (t + 1)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t => q t * B (t + 1)) atTop (𝓝 (∑' t, q t * d t)) := by
    have := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun t => ?_
    simp only [Function.comp_apply]
    exact (gov_debt_identity hq hB1 hrec t).symm
  constructor
  · intro h; rwa [h] at hlim
  · intro h; exact tendsto_nhds_unique hlim h

/-- LS, §28.3.4, p. 1176: when the present-value budget holds, `B_{t+1}` is the present value at
`t` of the surpluses `τ_s - G_s = -d_s` from `t + 1` on (the book's `B_1`, `B_2`, ...). -/
theorem gov_debt_eq_pv {q d B : ℕ → ℝ} (hq : ∀ t, 0 < q t) (hB1 : B 1 = d 0)
    (hrec : ∀ t, q t / q (t + 1) * B (t + 1) + d (t + 1) = B (t + 2))
    (hpv : HasSum (fun t => q t * d t) 0) (t : ℕ) :
    B (t + 1) = ∑' s, q (s + (t + 1)) / q t * (-d (s + (t + 1))) := by
  have h1 := gov_debt_identity hq hB1 hrec t
  have h2 := hpv.summable.sum_add_tsum_nat_add (t + 1)
  rw [hpv.tsum_eq] at h2
  have h3 : ∑' s, q (s + (t + 1)) / q t * (-d (s + (t + 1))) =
      -(∑' s, q (s + (t + 1)) * d (s + (t + 1))) / q t := by
    rw [← tsum_neg, ← tsum_div_const]
    congr 1; funext s; ring
  rw [h3]
  have := (hq t).ne'
  field_simp
  linarith

/-- Sequential one-period loan budgets `c_t + b_t ≤ y_t + R_{t-1}b_{t-1}`, `b_{-1} = 0`
(LS, §28.3.4, p. 1176; Exercise 28.2, p. 1200). -/
def LoanFeasible (y R : ℕ → ℝ) (c b : ℕ → ℝ) : Prop :=
  (∀ t, 0 < c t) ∧ c 0 + b 0 ≤ y 0 ∧ ∀ t, c (t + 1) + b (t + 1) ≤ y (t + 1) + R t * b t

/-- The no-Ponzi condition `liminf q_tb_t ≥ 0`. -/
def NoPonzi (q b : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ T in atTop, -ε ≤ q T * b T

/-- Summing the discounted one-period budgets:
`∑_{s ≤ T} q_s(c_s - y_s) + q_Tb_T ≤ 0` when `q_{t+1}R_t = q_t`. -/
theorem loan_partial {q y R c b : ℕ → ℝ} (hq : ∀ t, 0 < q t) (hR : ∀ t, q (t + 1) * R t = q t)
    (hf : LoanFeasible y R c b) (T : ℕ) :
    ∑ s ∈ Finset.range (T + 1), q s * (c s - y s) + q T * b T ≤ 0 := by
  induction T with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    have := mul_le_mul_of_nonneg_left hf.2.1 (hq 0).le
    nlinarith
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have h := mul_le_mul_of_nonneg_left (hf.2.2 T) (hq (T + 1)).le
    have e : q (T + 1) * (y (T + 1) + R T * b T) = q (T + 1) * y (T + 1) + q T * b T := by
      rw [mul_add, ← mul_assoc, hR T]
    nlinarith

/-- LS, §28.3.4, p. 1176: a sequential loan plan satisfying the no-Ponzi condition satisfies the
Arrow-Debreu budget `∑ q_t c_t ≤ ∑ q_t y_t`. -/
theorem loan_to_ad {q y R c b : ℕ → ℝ} (hq : ∀ t, 0 < q t) (hR : ∀ t, q (t + 1) * R t = q t)
    (hy : ∀ t, 0 ≤ y t) (hsy : Summable fun t => q t * y t) (hf : LoanFeasible y R c b)
    (hnp : NoPonzi q b) :
    Summable (fun t => q t * c t) ∧ ∑' t, q t * c t ≤ ∑' t, q t * y t := by
  have hp : ∀ T, ∑ s ∈ Finset.range (T + 1), q s * c s ≤
      ∑ s ∈ Finset.range (T + 1), q s * y s - q T * b T := by
    intro T
    have := loan_partial hq hR hf T
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    linarith
  have hnn : ∀ t, 0 ≤ q t * c t := fun t => (mul_pos (hq t) (hf.1 t)).le
  have hyle : ∀ n, ∑ s ∈ Finset.range n, q s * y s ≤ ∑' t, q t * y t :=
    fun n => hsy.sum_le_tsum _ (fun t _ => mul_nonneg (hq t).le (hy t))
  have hbd : ∀ n, ∑ s ∈ Finset.range n, q s * c s ≤ ∑' t, q t * y t + 1 := by
    intro n
    obtain ⟨T, hT⟩ := (eventually_ge_atTop n).and (hnp 1 one_pos) |>.exists
    have h1 : ∑ s ∈ Finset.range n, q s * c s ≤ ∑ s ∈ Finset.range (T + 1), q s * c s :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun t _ _ => hnn t)
    linarith [hp T, hyle (T + 1), hT.2]
  have hsc : Summable (fun t => q t * c t) := summable_of_sum_range_le hnn hbd
  refine ⟨hsc, le_of_forall_pos_le_add fun ε hε => ?_⟩
  have hl1 := hsc.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hl2 := (hsy.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add_const ε
  refine le_of_tendsto_of_tendsto hl1 hl2 ?_
  filter_upwards [hnp ε hε] with T hT
  simp only [Function.comp_apply]
  linarith [hp T]

/-- LS, §28.3.4, p. 1176: every Arrow-Debreu-feasible plan is financed by the one-period loans
`b_t = q_t⁻¹ ∑_{s ≤ t} q_s(y_s - c_s)`: the sequential budgets hold with equality and the
no-Ponzi condition holds. -/
theorem ad_to_loan {q y R c : ℕ → ℝ} (hq : ∀ t, 0 < q t) (hR : ∀ t, q (t + 1) * R t = q t)
    (hc : ∀ t, 0 < c t) (hsc : Summable fun t => q t * c t) (hsy : Summable fun t => q t * y t)
    (hW : ∑' t, q t * c t ≤ ∑' t, q t * y t) :
    LoanFeasible y R c (fun T => (∑ s ∈ Finset.range (T + 1), q s * (y s - c s)) / q T) ∧
      NoPonzi q (fun T => (∑ s ∈ Finset.range (T + 1), q s * (y s - c s)) / q T) := by
  refine ⟨⟨hc, ?_, fun t => ?_⟩, fun ε hε => ?_⟩
  · have := (hq 0).ne'
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    field_simp
    linarith
  · have h1 := (hq (t + 1)).ne'
    have h2 := (hq t).ne'
    have hR' : R t = q t / q (t + 1) := by field_simp; linarith [hR t]
    dsimp only
    rw [Finset.sum_range_succ, hR']
    field_simp
    ring_nf
    linarith
  · have hs : Summable fun t => q t * (y t - c t) := by
      simp only [mul_sub]; exact hsy.sub hsc
    have hpos : 0 ≤ ∑' t, q t * (y t - c t) := by
      simp only [mul_sub]; rw [hsy.tsum_sub hsc]; linarith
    have hl := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hev := hl.eventually (Ioi_mem_nhds (by linarith : ∑' t, q t * (y t - c t) - ε <
      ∑' t, q t * (y t - c t)))
    filter_upwards [hev] with T hT
    simp only [Function.comp_apply] at hT
    have := (hq T).ne'
    rw [mul_div_cancel₀ _ this]
    linarith

/-- Optimality in the economy with one-period loans and the no-Ponzi condition. -/
def LoanOptimal (U : Utility) (β : ℝ) (y R q : ℕ → ℝ) (c b : ℕ → ℝ) : Prop :=
  LoanFeasible y R c b ∧ NoPonzi q b ∧ Summable (disc U β c) ∧
    ∀ c' b', LoanFeasible y R c' b' → NoPonzi q b' → Summable (disc U β c') →
      ∑' t, disc U β c' t ≤ ∑' t, disc U β c t

/-- LS, §28.3.4, p. 1176: an Arrow-Debreu optimum financed by one-period loans is optimal in the
loan economy. -/
theorem loan_optimal_of_ad (U : Utility) {β : ℝ} {q y R c b : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hR : ∀ t, q (t + 1) * R t = q t) (hy : ∀ t, 0 ≤ y t) (hsy : Summable fun t => q t * y t)
    (had : ADOptimal U β q (∑' t, q t * y t) c) (hf : LoanFeasible y R c b)
    (hnp : NoPonzi q b) : LoanOptimal U β y R q c b := by
  refine ⟨hf, hnp, had.2.2.2.1, fun c' b' hf' hnp' hs' => ?_⟩
  obtain ⟨h1, h2⟩ := loan_to_ad hq hR hy hsy hf' hnp'
  exact had.2.2.2.2 c' hf'.1 h1 h2 hs'

/-- LS, §28.3.4, p. 1176: "The Arrow-Debreu allocation in this economy can be implemented with a
sequence of one-period loan markets": the equilibrium consumption `1/(1 + β)` of the odd agent is
financed by loans at `R_t = β⁻¹` and is optimal in the loan economy. -/
theorem ad_implementable (U : Utility) {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    ∃ b, LoanOptimal U β yo (fun _ => β⁻¹) (fun t => β ^ t) (fun _ => 1 / (1 + β)) b := by
  have hq : ∀ t, (0 : ℝ) < β ^ t := fun t => pow_pos h0 t
  have hR : ∀ t, β ^ (t + 1) * β⁻¹ = β ^ t := fun t => by
    rw [pow_succ]; field_simp
  have hy : ∀ t, 0 ≤ yo t := fun t => by unfold yo per2; split_ifs <;> norm_num
  have hsy := (ad_value_odd h0.le h1).summable
  have had := (definition_1_equilibrium U h0 h1).1
  obtain ⟨hf, hnp⟩ := ad_to_loan hq hR (c := fun _ => 1 / (1 + β)) (fun _ => by positivity)
    had.2.1 hsy had.2.2.1
  exact ⟨_, loan_optimal_of_ad U hq hR hy hsy had hf hnp⟩

end LS.CreditCurrency
