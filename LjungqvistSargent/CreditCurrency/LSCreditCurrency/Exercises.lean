/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCreditCurrency.LoanMarkets
import LSCreditCurrency.TwoMoney
import LSCreditCurrency.CommodityMoney

/-!
# Exercises of Chapter 28

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., Exercises 28.1-28.11,
pp. 1200-1206. All eleven exercises are analytic.

* 28.1 (`exercise_28_1`): with period-three endowments the Arrow-Debreu equilibrium is
  `q_t = β^t`, `c^o = (1 + β)/(1 + β + β²)`, `c^e = β²/(1 + β + β²)`.
* 28.2 (`exercise_28_2_b`, `exercise_28_2_c`): one-period loans at `R = β⁻¹` implement the
  Arrow-Debreu allocation, which is Pareto optimal.
* 28.3 (`exercise_28_3_b`): tree prices `a^j_t = ∑_{s>t} β^{s-t}y^j_s`, constant portfolios, and
  the Arrow-Debreu allocation (short sales excluded).
* 28.4 (`exercise_28_4`): proportional transfers `(z - 1)m_{t-1}`: `p_t = zp_{t-1}`, and the
  allocation is the zero-inflation one for every `z`, so agents are indifferent across `z`.
* 28.5 (`exercise_28_5`): no equilibrium of the class (28.4.3) with `1 + τ < β`.
* 28.6 (`exercise_28_6`, `exercise_28_6_alpha_one`): log utility and initial split `α`: an
  equilibrium stationary from `t = 1` with `p₀ = H(1 + β(1 - α))/β`, `p = H(1 + β)/β`; for
  `α = 1` the even agents cannot consume at `t = 0`, so no equilibrium with positive consumption.
* 28.7 (`exercise_28_7_a`, `exercise_28_7_b`, `exercise_28_7_b_dominates`, `exercise_28_7_c`):
  autarky with storage, the fiat-money equilibrium that dominates it, and for `δ = 1` a continuum
  of stationary price levels.
* 28.8 (`exercise_28_8`, `exercise_28_8_iff`, `exercise_28_8_price_mono`): altered endowments.
* 28.9 (`exercise_28_9_b`, `exercise_28_9_c`, `exercise_28_9_c_printed`, `exercise_28_9_c_price`,
  `exercise_28_9_ef_eqm`, `exercise_28_9_e`, `exercise_28_9_e_printed`, `exercise_28_9_f`): inside
  money. **Corrections**: the printed initial debts are reversed (odd agents must owe `F` at
  `t = 0`; with the printed ones no stationary equilibrium exists), and under the printed limit
  `b_t ≥ -F/R` the rate reaches `β⁻¹` at `F = 1/(2(1 + β))`, not at `β/(1 + β)`. Part (d) is
  `exercise_28_9_c` at `F = (1 - c₀)/2`, where real balances `1 - c₀ - 2F` vanish.
* 28.10 (`exercise_28_10`): the time-0 return `r ∈ (x + F, 1)` on currency and loans.
* 28.11 (`exercise_28_11`, `exercise_28_11_quantity_theory_fails`): the real-bills experiment;
  the price level does not depend on `Δ`.

Tools: `upd_optimal` (plans that are period-two from `t = 1`), `hh_budget_binds` (optimal plans
exhaust their budgets), `split_optimal2`, `unused_optimal2`, `inside_odd_single`,
`inside_even_single`.
-/

open Filter Topology

namespace LS.CreditCurrency

variable (U : Utility) {β : ℝ}

/-- A plan that is period-two from `t = 1` on, with its own date-0 values (consumption, holdings,
return and bound), is optimal when it meets its budgets and Euler conditions. -/
theorem upd_optimal (h0 : 0 ≤ β) (h1 : β < 1) {Y0 Y1 C0 C1 A0 A1 Rb Lb c00 a00 R0 L0 w : ℝ}
    (hC0 : 0 < C0) (hC1 : 0 < C1) (hc00 : 0 < c00) (hA0 : Lb ≤ A0) (hA1 : Lb ≤ A1)
    (ha00 : L0 ≤ a00) (hw : c00 + a00 = Y0 + w) (hb10 : C1 + A1 = Y1 + R0 * a00)
    (hb0 : C0 + A0 = Y0 + Rb * A1) (hb1 : C1 + A1 = Y1 + Rb * A0)
    (he00 : β * R0 * U.du C1 ≤ U.du c00) (hs00 : L0 < a00 → β * R0 * U.du C1 = U.du c00)
    (he0 : β * Rb * U.du C1 ≤ U.du C0) (hs0 : Lb < A0 → β * Rb * U.du C1 = U.du C0)
    (he1 : β * Rb * U.du C0 ≤ U.du C1) (hs1 : Lb < A1 → β * Rb * U.du C0 = U.du C1) :
    Optimal U β (per2 Y0 Y1) (Function.update (fun _ => Rb) 0 R0)
      (Function.update (fun _ => Lb) 0 L0) w (Function.update (per2 C0 C1) 0 c00)
      (Function.update (per2 A0 A1) 0 a00) := by
  set c := Function.update (per2 C0 C1) 0 c00 with hc
  set a := Function.update (per2 A0 A1) 0 a00 with ha
  set R := Function.update (fun _ : ℕ => Rb) 0 R0 with hR
  set L := Function.update (fun _ : ℕ => Lb) 0 L0 with hL
  have c0 : c 0 = c00 := by rw [hc, Function.update_self]
  have cs : ∀ t, c (t + 1) = per2 C0 C1 (t + 1) := fun t => by
    rw [hc, Function.update_of_ne (by omega)]
  have a0 : a 0 = a00 := by rw [ha, Function.update_self]
  have as : ∀ t, a (t + 1) = per2 A0 A1 (t + 1) := fun t => by
    rw [ha, Function.update_of_ne (by omega)]
  have R0' : R 0 = R0 := by rw [hR, Function.update_self]
  have Rs : ∀ t, R (t + 1) = Rb := fun t => by rw [hR, Function.update_of_ne (by omega)]
  have L0' : L 0 = L0 := by rw [hL, Function.update_self]
  have Ls : ∀ t, L (t + 1) = Lb := fun t => by rw [hL, Function.update_of_ne (by omega)]
  have hpos : ∀ t, 0 < c t := fun t => by
    rcases t with _ | t
    · rw [c0]; exact hc00
    · rw [cs]; unfold per2; split_ifs <;> assumption
  have hLa : ∀ t, L t ≤ a t := fun t => by
    rcases t with _ | t
    · rw [L0', a0]; exact ha00
    · rw [Ls, as]; unfold per2; split_ifs <;> assumption
  have hstep : ∀ t, c (t + 1) + a (t + 1) = per2 Y0 Y1 (t + 1) + R t * a t := by
    intro t
    rcases t with _ | t
    · rw [cs, as, R0', a0]; simp only [zero_add, per2_succ, per2_zero]; exact hb10
    · rw [cs, as, Rs, as]; simp only [per2_succ]; unfold per2; split_ifs <;> linarith
  have hb00 : c 0 + a 0 = per2 Y0 Y1 0 + w := by rw [c0, a0, per2_zero]; exact hw
  have hf : Feasible (per2 Y0 Y1) R L w c a := ⟨hpos, hLa, hb00.le, fun t => (hstep t).le⟩
  have hsum : Summable (disc U β c) := by
    have h := (hasSum_disc_per2 U h0 h1 C0 C1).update 0 (β ^ 0 * U.u c00)
    refine h.summable.congr fun t => ?_
    rcases t with _ | t
    · simp [disc, c0]
    · rw [Function.update_of_ne (by omega)]; simp only [disc, cs]
  refine hh_optimal_of_euler U h0 hf hb00 hstep (fun t => ?_) (fun t ht => ?_) ?_ hsum
  · rcases t with _ | t
    · rw [R0', c0, cs, per2_succ, per2_zero]; exact he00
    · rw [Rs, cs, cs]; simp only [per2_succ]; unfold per2; split_ifs <;> assumption
  · rcases t with _ | t
    · rw [L0', a0] at ht; rw [R0', c0, cs, per2_succ, per2_zero]; exact hs00 ht
    · rw [Ls, as] at ht; rw [Rs, cs, cs]; simp only [per2_succ] at ht ⊢; unfold per2 at ht ⊢
      split_ifs at ht ⊢
      · exact hs1 ht
      · exact hs0 ht
  · refine tvc_of_bounded h0 h1 (K := |U.du c00 * (a00 - L0)| + |U.du C0 * (A0 - Lb)| +
      |U.du C1 * (A1 - Lb)|) fun t => ?_
    have := abs_nonneg (U.du c00 * (a00 - L0))
    have := abs_nonneg (U.du C0 * (A0 - Lb))
    have := abs_nonneg (U.du C1 * (A1 - Lb))
    rcases t with _ | t
    · rw [c0, a0, L0']; linarith
    · rw [cs, as, Ls]; simp only [per2_succ]; unfold per2; split_ifs <;> linarith

/-- An optimal plan exhausts its budget at every date (utility is strictly increasing). -/
theorem hh_budget_binds {y R L : ℕ → ℝ} {w : ℝ} {c a : ℕ → ℝ} (hβ : 0 < β)
    (ho : Optimal U β y R L w c a) :
    c 0 + a 0 = y 0 + w ∧ ∀ t, c (t + 1) + a (t + 1) = y (t + 1) + R t * a t := by
  have hf := ho.1
  have key : ∀ s : ℕ, ∀ d : ℝ, 0 < d → Feasible y R L w (Function.update c s (c s + d)) a →
      False := by
    intro s d hd hf'
    have hsum := ho.2.1.hasSum.update s (β ^ s * U.u (c s + d))
    have hdisc : Function.update (disc U β c) s (β ^ s * U.u (c s + d)) =
        disc U β (Function.update c s (c s + d)) := by
      funext t
      by_cases h : t = s
      · subst h; simp [disc]
      · rw [Function.update_of_ne h]; simp [disc, Function.update_of_ne h]
    rw [hdisc] at hsum
    have hle := ho.2.2 _ a hf' hsum.summable
    rw [hsum.tsum_eq] at hle
    have hinc := U.u_lt (hf.1 s) (by linarith : c s < c s + d)
    have hbs := pow_pos hβ s
    have : disc U β c s = β ^ s * U.u (c s) := rfl
    nlinarith
  refine ⟨?_, fun t => ?_⟩
  · by_contra hne
    have hlt : c 0 + a 0 < y 0 + w := lt_of_le_of_ne hf.2.2.1 hne
    refine key 0 (y 0 + w - (c 0 + a 0)) (by linarith) ⟨fun s => ?_, hf.2.1, ?_, fun s => ?_⟩
    · by_cases h : s = 0
      · subst h; rw [Function.update_self]; linarith [hf.1 0]
      · rw [Function.update_of_ne h]; exact hf.1 s
    · rw [Function.update_self]; linarith
    · rw [Function.update_of_ne (by omega)]; exact hf.2.2.2 s
  · by_contra hne
    have hlt := lt_of_le_of_ne (hf.2.2.2 t) hne
    refine key (t + 1) (y (t + 1) + R t * a t - (c (t + 1) + a (t + 1))) (by linarith)
      ⟨fun s => ?_, hf.2.1, ?_, fun s => ?_⟩
    · by_cases h : s = t + 1
      · subst h; rw [Function.update_self]; linarith [hf.1 (t + 1)]
      · rw [Function.update_of_ne h]; exact hf.1 s
    · rw [Function.update_of_ne (by omega)]; exact hf.2.2.1
    · by_cases h : s = t
      · subst h; rw [Function.update_self]; linarith
      · rw [Function.update_of_ne (by omega)]; exact hf.2.2.2 s

omit U in
/-- With equal returns, two holdings respecting their own bounds whose total is a feasible
one-asset plan form a feasible two-asset plan. -/
theorem feasible2_of_agg' {y R₁ R₂ L₁ L₂ : ℕ → ℝ} {w : ℝ} (hR : ∀ t, R₂ t = R₁ t)
    {c a₁ a₂ : ℕ → ℝ} (h : Feasible y R₁ (fun t => L₁ t + L₂ t) w c (fun t => a₁ t + a₂ t))
    (h1 : ∀ t, L₁ t ≤ a₁ t) (h2 : ∀ t, L₂ t ≤ a₂ t) :
    Feasible2 y R₁ R₂ L₁ L₂ w c a₁ a₂ := by
  obtain ⟨hc, -, h0, hs⟩ := h
  refine ⟨hc, h1, h2, by linarith, fun t => ?_⟩
  have := hs t
  rw [hR t]
  linarith

/-- The odd endowment of Exercise 28.1, `1, 1, 0, 1, 1, 0, ...`. -/
noncomputable def yo3 (t : ℕ) : ℝ := if t % 3 = 2 then 0 else 1

/-- The even endowment of Exercise 28.1, `0, 0, 1, 0, 0, 1, ...`. -/
noncomputable def ye3 (t : ℕ) : ℝ := if t % 3 = 2 then 1 else 0

/-- `∑ β^t ye3 t = β²/(1 - β³)`. -/
theorem hasSum_ye3 (h0 : 0 ≤ β) (h1 : β < 1) :
    HasSum (fun t => β ^ t * ye3 t) (β ^ 2 / (1 - β ^ 3)) := by
  have hb3 : β ^ 3 < 1 := by
    have : β ^ 3 ≤ β := by nlinarith [pow_le_one₀ h0 h1.le (n := 2)]
    linarith
  have hg := (hasSum_geometric_of_lt_one (pow_nonneg h0 3) hb3).mul_left (β ^ 2)
  have hinj : Function.Injective (fun k : ℕ => 3 * k + 2) := fun a b h => by simp at h; omega
  rw [← hinj.hasSum_iff]
  · have e : ((fun t => β ^ t * ye3 t) ∘ fun k : ℕ => 3 * k + 2) =
        fun k => β ^ 2 * (β ^ 3) ^ k := by
      funext k
      simp only [Function.comp_apply, ye3, show (3 * k + 2) % 3 = 2 by omega, ↓reduceIte,
        mul_one]
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [e, div_eq_mul_inv]
    exact hg
  · intro t ht
    simp only [ye3]
    split_ifs with h
    · exact absurd ⟨t / 3, by simp; omega⟩ ht
    · ring

/-- `∑ β^t yo3 t = (1 + β)/(1 - β³)`. -/
theorem hasSum_yo3 (h0 : 0 ≤ β) (h1 : β < 1) :
    HasSum (fun t => β ^ t * yo3 t) ((1 + β) / (1 - β ^ 3)) := by
  have hg := hasSum_geometric_of_lt_one h0 h1
  have h3 := (hg.sub (hasSum_ye3 h0 h1))
  have e : (fun t => β ^ t - β ^ t * ye3 t) = fun t => β ^ t * yo3 t := by
    funext t; simp only [ye3, yo3]; split_ifs <;> ring
  rw [e] at h3
  convert h3 using 1
  have hb : (1 : ℝ) - β ≠ 0 := by linarith
  have hb3 : (1 : ℝ) - β ^ 3 = (1 - β) * (1 + β + β ^ 2) := by ring
  have hq : (0 : ℝ) < 1 + β + β ^ 2 := by positivity
  rw [hb3]
  field_simp
  ring

/-- LS, Exercise 28.1, p. 1200: with endowments `1, 1, 0, ...` and `0, 0, 1, ...`, the prices
`q_t = β^t` with `c^o = (1 + β)/(1 + β + β²)` and `c^e = β²/(1 + β + β²)` are an Arrow-Debreu
equilibrium. -/
theorem exercise_28_1 (h0 : 0 < β) (h1 : β < 1) :
    ADOptimal U β (fun t => β ^ t) (∑' t, β ^ t * yo3 t) (fun _ => (1 + β) / (1 + β + β ^ 2)) ∧
      ADOptimal U β (fun t => β ^ t) (∑' t, β ^ t * ye3 t)
        (fun _ => β ^ 2 / (1 + β + β ^ 2)) ∧
      (1 + β) / (1 + β + β ^ 2) + β ^ 2 / (1 + β + β ^ 2) = 1 := by
  have hq : (0 : ℝ) < 1 + β + β ^ 2 := by positivity
  have hb : (1 : ℝ) - β ≠ 0 := by linarith
  have hb3 : (1 : ℝ) - β ^ 3 = (1 - β) * (1 + β + β ^ 2) := by ring
  refine ⟨?_, ?_, by field_simp⟩
  · rw [(hasSum_yo3 h0.le h1).tsum_eq]
    refine ad_optimal_of_foc U h0.le (μ := U.du ((1 + β) / (1 + β + β ^ 2)))
      (U.du_pos _ (by positivity)) (fun _ => by positivity) (fun t => by ring)
      (hasSum_const h0.le h1 _).summable ?_ (hasSum_disc_const U h0.le h1 _).summable
    rw [(hasSum_const h0.le h1 _).tsum_eq, hb3]
    field_simp
  · rw [(hasSum_ye3 h0.le h1).tsum_eq]
    refine ad_optimal_of_foc U h0.le (μ := U.du (β ^ 2 / (1 + β + β ^ 2)))
      (U.du_pos _ (by positivity)) (fun _ => by positivity) (fun t => by ring)
      (hasSum_const h0.le h1 _).summable ?_ (hasSum_disc_const U h0.le h1 _).summable
    rw [(hasSum_const h0.le h1 _).tsum_eq, hb3]
    field_simp

/-- LS, Exercise 28.2(a), p. 1201: a competitive equilibrium with one-period consumption loans
(Arrow-Debreu prices `q_t` with `q_{t+1}R_t = q_t`, optimal plans under the no-Ponzi condition,
and clearing of goods and loans). -/
def LoanEquilibrium (U : Utility) (β : ℝ) (R q co ce bo be : ℕ → ℝ) : Prop :=
  (∀ t, 0 < q t) ∧ (∀ t, q (t + 1) * R t = q t) ∧ LoanOptimal U β yo R q co bo ∧
    LoanOptimal U β ye R q ce be ∧ (∀ t, co t + ce t = 1) ∧ ∀ t, bo t + be t = 0

/-- LS, Exercise 28.2(b), p. 1201: `R_t = β⁻¹`, `c^o = 1/(1 + β)`, `c^e = β/(1 + β)`, with the
odd agents lending `β/(1 + β)` at even dates and nothing at odd dates, is an equilibrium with
one-period loans. -/
theorem exercise_28_2_b (h0 : 0 < β) (h1 : β < 1) :
    LoanEquilibrium U β (fun _ => β⁻¹) (fun t => β ^ t) (fun _ => 1 / (1 + β))
      (fun _ => β / (1 + β)) (per2 (β / (1 + β)) 0) (per2 (-(β / (1 + β))) 0) := by
  have hq : ∀ t, (0 : ℝ) < β ^ t := fun t => pow_pos h0 t
  have hR : ∀ t, β ^ (t + 1) * β⁻¹ = β ^ t := fun t => by rw [pow_succ]; field_simp
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hE := definition_1_equilibrium U h0 h1
  have hyo : ∀ t, 0 ≤ yo t := fun t => by unfold yo per2; split_ifs <;> norm_num
  have hye : ∀ t, 0 ≤ ye t := fun t => by unfold ye per2; split_ifs <;> norm_num
  have np : ∀ A : ℝ, NoPonzi (fun t => β ^ t) (per2 A 0) := by
    intro A ε hε
    have hl := tvc_of_bounded h0.le h1 (f := per2 A 0) (K := |A|) (fun t => by
      unfold per2; split_ifs <;> simp)
    filter_upwards [hl.eventually (Ioi_mem_nhds (by linarith : -ε < 0))] with T hT
    exact le_of_lt hT
  have fo : LoanFeasible yo (fun _ => β⁻¹) (fun _ => 1 / (1 + β)) (per2 (β / (1 + β)) 0) := by
    refine ⟨fun _ => by positivity, by simp [yo]; field_simp; ring_nf; rfl, fun t => ?_⟩
    simp only [yo, per2_succ]; unfold per2; split_ifs
    · field_simp; ring_nf; rfl
    · field_simp; linarith
  have fe : LoanFeasible ye (fun _ => β⁻¹) (fun _ => β / (1 + β))
      (per2 (-(β / (1 + β))) 0) := by
    refine ⟨fun _ => by positivity, by simp [ye], fun t => ?_⟩
    simp only [ye, per2_succ]; unfold per2; split_ifs
    · field_simp; ring_nf; rfl
    · field_simp; linarith
  refine ⟨hq, hR, ?_, ?_, fun t => by field_simp, fun t => by unfold per2; split_ifs <;> ring⟩
  · exact loan_optimal_of_ad U hq hR hyo (ad_value_odd h0.le h1).summable hE.1 fo (np _)
  · exact loan_optimal_of_ad U hq hR hye (ad_value_even h0.le h1).summable hE.2.1 fe (np _)

/-- LS, Exercise 28.2(c), p. 1201: the loan-market allocation is the Arrow-Debreu allocation of
§28.3.2, and it is Pareto optimal. -/
theorem exercise_28_2_c (h0 : 0 < β) (h1 : β < 1) {co ce : ℕ → ℝ} (hf : ParetoFeasible co ce)
    (hso : Summable (disc U β co)) (hse : Summable (disc U β ce))
    (ho : U.u (1 / (1 + β)) / (1 - β) ≤ ∑' t, disc U β co t)
    (he : U.u (β / (1 + β)) / (1 - β) ≤ ∑' t, disc U β ce t) :
    ∑' t, disc U β co t = U.u (1 / (1 + β)) / (1 - β) ∧
      ∑' t, disc U β ce t = U.u (β / (1 + β)) / (1 - β) :=
  ad_pareto_optimal U h0 h1 hf hso hse ho he

/-- LS, Exercise 28.3(a), p. 1201: the stock-market budgets
`c_t + a^o_ts^o_t + a^e_ts^e_t ≤ (a^o_t + y^o_t)s^o_{t-1} + (a^e_t + y^e_t)s^e_{t-1}` with
nonnegative share holdings (short sales excluded). -/
def StockFeasible (ao ae : ℕ → ℝ) (soi sei : ℝ) (c so se : ℕ → ℝ) : Prop :=
  (∀ t, 0 < c t) ∧ (∀ t, 0 ≤ so t) ∧ (∀ t, 0 ≤ se t) ∧
    c 0 + ao 0 * so 0 + ae 0 * se 0 ≤ (ao 0 + yo 0) * soi + (ae 0 + ye 0) * sei ∧
    ∀ t, c (t + 1) + ao (t + 1) * so (t + 1) + ae (t + 1) * se (t + 1) ≤
      (ao (t + 1) + yo (t + 1)) * so t + (ae (t + 1) + ye (t + 1)) * se t

/-- Optimality in the stock-market economy. -/
def StockOptimal (U : Utility) (β : ℝ) (ao ae : ℕ → ℝ) (soi sei : ℝ) (c so se : ℕ → ℝ) :
    Prop :=
  StockFeasible ao ae soi sei c so se ∧ Summable (disc U β c) ∧
    ∀ c' so' se', StockFeasible ao ae soi sei c' so' se' → Summable (disc U β c') →
      ∑' t, disc U β c' t ≤ ∑' t, disc U β c t

/-- With tree prices `q_ta^j_t = q_{t+1}(a^j_{t+1} + y^j_{t+1})`, every stock-market plan meets
the Arrow-Debreu budget with wealth `(a^o_0 + y^o_0)s^o_{-1} + (a^e_0 + y^e_0)s^e_{-1}`. -/
theorem stock_to_ad {q ao ae : ℕ → ℝ} {soi sei : ℝ} {c so se : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hq0 : q 0 = 1) (hao : ∀ t, 0 ≤ ao t) (hae : ∀ t, 0 ≤ ae t)
    (hpo : ∀ t, q t * ao t = q (t + 1) * (ao (t + 1) + yo (t + 1)))
    (hpe : ∀ t, q t * ae t = q (t + 1) * (ae (t + 1) + ye (t + 1)))
    (hf : StockFeasible ao ae soi sei c so se) :
    Summable (fun t => q t * c t) ∧
      ∑' t, q t * c t ≤ (ao 0 + yo 0) * soi + (ae 0 + ye 0) * sei := by
  obtain ⟨hc, hso, hse, h0, hs⟩ := hf
  have hyo : ∀ t, 0 ≤ yo t := fun t => by unfold yo per2; split_ifs <;> norm_num
  have hye : ∀ t, 0 ≤ ye t := fun t => by unfold ye per2; split_ifs <;> norm_num
  have hVn : ∀ t, 0 ≤ (ao (t + 1) + yo (t + 1)) * so t + (ae (t + 1) + ye (t + 1)) * se t :=
    fun t => add_nonneg (mul_nonneg (add_nonneg (hao _) (hyo _)) (hso t))
      (mul_nonneg (add_nonneg (hae _) (hye _)) (hse t))
  have key : ∀ T, ∑ s ∈ Finset.range (T + 1), q s * c s + q (T + 1) *
      ((ao (T + 1) + yo (T + 1)) * so T + (ae (T + 1) + ye (T + 1)) * se T) ≤
      (ao 0 + yo 0) * soi + (ae 0 + ye 0) * sei := by
    intro T
    induction T with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, hq0, one_mul]
      have e1 := hpo 0
      have e2 := hpe 0
      rw [hq0, one_mul, zero_add] at e1 e2
      have k : q 1 * ((ao 1 + yo 1) * so 0 + (ae 1 + ye 1) * se 0) =
          ao 0 * so 0 + ae 0 * se 0 := by rw [e1, e2]; ring
      linarith
    | succ T ih =>
      rw [Finset.sum_range_succ]
      have h := mul_le_mul_of_nonneg_left (hs T) (hq (T + 1)).le
      have e1 := hpo (T + 1)
      have e2 := hpe (T + 1)
      have k : q (T + 1 + 1) * ((ao (T + 1 + 1) + yo (T + 1 + 1)) * so (T + 1) +
          (ae (T + 1 + 1) + ye (T + 1 + 1)) * se (T + 1)) =
          q (T + 1) * ao (T + 1) * so (T + 1) + q (T + 1) * ae (T + 1) * se (T + 1) := by
        linear_combination (-(so (T + 1))) * e1 - (se (T + 1)) * e2
      have h' : q (T + 1) * (c (T + 1) + ao (T + 1) * so (T + 1) + ae (T + 1) * se (T + 1)) =
          q (T + 1) * c (T + 1) + q (T + 1) * ao (T + 1) * so (T + 1) +
            q (T + 1) * ae (T + 1) * se (T + 1) := by ring
      linarith
  have hbd : ∀ n, ∑ s ∈ Finset.range n, q s * c s ≤ (ao 0 + yo 0) * soi + (ae 0 + ye 0) * sei := by
    intro n
    have h1 : ∑ s ∈ Finset.range n, q s * c s ≤ ∑ s ∈ Finset.range (n + 1), q s * c s :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun t _ _ => (mul_pos (hq t) (hc t)).le)
    have h2 := mul_nonneg (hq (n + 1)).le (hVn n)
    linarith [key n]
  have hnn : ∀ t, 0 ≤ q t * c t := fun t => (mul_pos (hq t) (hc t)).le
  have hsum := summable_of_sum_range_le hnn hbd
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hbd⟩

/-- LS, Exercise 28.3(b)-(c), p. 1201: with tree prices
`a^o = (β²/(1 - β²), β/(1 - β²), ...)` and `a^e = (β/(1 - β²), β²/(1 - β²), ...)`, the odd agents
holding the constant share `1/(1 + β)` of each tree and the even agents `β/(1 + β)` is an
equilibrium of the stock-market economy, and its allocation is the Arrow-Debreu allocation. -/
theorem exercise_28_3_b (h0 : 0 < β) (h1 : β < 1) :
    StockOptimal U β (per2 (β ^ 2 / (1 - β ^ 2)) (β / (1 - β ^ 2)))
        (per2 (β / (1 - β ^ 2)) (β ^ 2 / (1 - β ^ 2))) 1 0 (fun _ => 1 / (1 + β))
        (fun _ => 1 / (1 + β)) (fun _ => 1 / (1 + β)) ∧
      StockOptimal U β (per2 (β ^ 2 / (1 - β ^ 2)) (β / (1 - β ^ 2)))
        (per2 (β / (1 - β ^ 2)) (β ^ 2 / (1 - β ^ 2))) 0 1 (fun _ => β / (1 + β))
        (fun _ => β / (1 + β)) (fun _ => β / (1 + β)) ∧
      1 / (1 + β) + β / (1 + β) = 1 := by
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hb2 : (0 : ℝ) < 1 - β ^ 2 := by nlinarith
  have hb1 : (1 : ℝ) - β ≠ 0 := by linarith
  set ao := per2 (β ^ 2 / (1 - β ^ 2)) (β / (1 - β ^ 2)) with hao
  set ae := per2 (β / (1 - β ^ 2)) (β ^ 2 / (1 - β ^ 2)) with hae
  have hq : ∀ t, (0 : ℝ) < β ^ t := fun t => pow_pos h0 t
  have aon : ∀ t, 0 ≤ ao t := fun t => by rw [hao]; unfold per2; split_ifs <;> positivity
  have aen : ∀ t, 0 ≤ ae t := fun t => by rw [hae]; unfold per2; split_ifs <;> positivity
  have hpo : ∀ t, β ^ t * ao t = β ^ (t + 1) * (ao (t + 1) + yo (t + 1)) := fun t => by
    rw [hao]; simp only [yo, per2_succ, pow_succ]; unfold per2; split_ifs
    · field_simp; ring
    · field_simp; ring
  have hpe : ∀ t, β ^ t * ae t = β ^ (t + 1) * (ae (t + 1) + ye (t + 1)) := fun t => by
    rw [hae]; simp only [ye, per2_succ, pow_succ]; unfold per2; split_ifs
    · field_simp; ring
    · field_simp; ring
  have hE := definition_1_equilibrium U h0 h1
  have hsum : ∀ t, ao t + ae t = β / (1 - β) := fun t => by
    rw [hao, hae]; unfold per2
    have : (1 : ℝ) - β ^ 2 = (1 - β) * (1 + β) := by ring
    split_ifs
    · rw [this]; field_simp; ring
    · rw [this]; field_simp
  have hyy := yo_add_ye
  have stock : ∀ (θ soi sei : ℝ), 0 < θ → θ / (1 - β) = (ao 0 + yo 0) * soi + (ae 0 + ye 0) * sei →
      StockFeasible ao ae soi sei (fun _ => θ) (fun _ => θ) (fun _ => θ) := by
    intro θ soi sei hθ hw
    refine ⟨fun _ => hθ, fun _ => hθ.le, fun _ => hθ.le, ?_, fun t => ?_⟩
    · rw [← hw]
      have := hsum 0
      have e : θ + ao 0 * θ + ae 0 * θ = θ * (1 + (ao 0 + ae 0)) := by ring
      rw [e, this]; field_simp; ring_nf; rfl
    · have := hsum (t + 1)
      have := hyy (t + 1)
      nlinarith
  refine ⟨⟨stock _ 1 0 (by positivity) ?_, hE.1.2.2.2.1, fun c' so' se' hf hs => ?_⟩,
    ⟨stock _ 0 1 (by positivity) ?_, hE.2.1.2.2.2.1, fun c' so' se' hf hs => ?_⟩,
    by field_simp⟩
  · rw [hao, hae]; simp only [per2_zero, yo, ye]
    have : (1 : ℝ) - β ^ 2 = (1 - β) * (1 + β) := by ring
    rw [this]; field_simp; ring
  · obtain ⟨h2, h3⟩ := stock_to_ad hq (by simp) aon aen hpo hpe hf
    refine hE.1.2.2.2.2 c' hf.1 h2 ?_ hs
    rw [(ad_value_odd h0.le h1).tsum_eq]
    have e : (ao 0 + yo 0) * 1 + (ae 0 + ye 0) * 0 = 1 / (1 - β ^ 2) := by
      rw [hao]; simp only [per2_zero, yo]; field_simp; ring
    linarith
  · rw [hao, hae]; simp only [per2_zero, yo, ye]
    have : (1 : ℝ) - β ^ 2 = (1 - β) * (1 + β) := by ring
    rw [this]; field_simp; ring
  · obtain ⟨h2, h3⟩ := stock_to_ad hq (by simp) aon aen hpo hpe hf
    refine hE.2.1.2.2.2.2 c' hf.1 h2 ?_ hs
    rw [(ad_value_even h0.le h1).tsum_eq]
    have e : (ao 0 + yo 0) * 0 + (ae 0 + ye 0) * 1 = β / (1 - β ^ 2) := by
      rw [hae]; simp only [per2_zero, ye]; ring
    linarith

/-- LS, Exercise 28.4(a)-(b), p. 1202: with `M_t = zM_{t-1}` and transfers `(z - 1)m^h_{t-1}`
proportional to holdings, for every `z > 0` the periodic allocation (28.4.3) with `c₀` the root of
(28.4.4), `p_t = z^tp₀`, `p₀ = zM_{-1}/(N(1 - c₀))`, is an equilibrium: the real return on money
is `zp_t/p_{t+1} = 1`, so the allocation, and each type's utility, do not depend on `z`. -/
theorem exercise_28_4 (h0 : 0 < β) (h1 : β < 1) {c₀ MN z : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hMN : 0 < MN) (hz : 0 < z) :
    (∀ t, 0 < z ^ t * (z * MN / (1 - c₀))) ∧
      NominalOptimal U β (fun t => z ^ t * (z * MN / (1 - c₀))) yo (fun _ => 0) z 0
        (per2 c₀ (1 - c₀)) (fun t => per2 1 0 t * (z ^ (t + 1) * MN)) ∧
      NominalOptimal U β (fun t => z ^ t * (z * MN / (1 - c₀))) ye (fun _ => 0) z MN
        (per2 (1 - c₀) c₀) (fun t => per2 0 1 t * (z ^ (t + 1) * MN)) ∧
      (∀ t, per2 c₀ (1 - c₀) t + per2 (1 - c₀) c₀ t = 1) ∧
      ∀ t, per2 1 0 t * (z ^ (t + 1) * MN) + per2 0 1 t * (z ^ (t + 1) * MN) =
        z ^ (t + 1) * MN := by
  have hc1' : 0 < 1 - c₀ := by linarith
  set p₀ := z * MN / (1 - c₀) with hp₀
  have hp0 : 0 < p₀ := by positivity
  have hp : ∀ t, 0 < z ^ t * p₀ := fun t => by positivity
  have hret : (fun t : ℕ => z * (z ^ t * p₀) / (z ^ (t + 1) * p₀)) = fun _ => 1 := by
    funext t; rw [pow_succ]; have := (pow_pos hz t).ne'; field_simp
  have hhold : ∀ A B : ℝ, (fun t => per2 A B t * (z ^ (t + 1) * MN) / (z ^ t * p₀)) =
      per2 (A * (1 - c₀)) (B * (1 - c₀)) := by
    intro A B; funext t; rw [pow_succ, hp₀]; have := (pow_pos hz t).ne'
    unfold per2; split_ifs <;> field_simp
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  refine ⟨hp, ?_, ?_, fun t => by unfold per2; split_ifs <;> ring,
    fun t => by unfold per2; split_ifs <;> ring⟩
  · rw [nominalOptimal_iff U hp, real_income_zero, hret, hhold]
    simp only [one_mul, zero_mul, mul_zero, zero_div]
    unfold yo
    exact per2_optimal U h0.le h1 hc0 hc1' hc1'.le le_rfl (by ring) (by ring) (by ring)
      (by nlinarith) (fun _ => by linarith) (by nlinarith) (fun h => absurd h (lt_irrefl 0))
  · rw [nominalOptimal_iff U hp, real_income_zero, hret, hhold]
    simp only [one_mul, zero_mul, pow_zero]
    unfold ye
    exact per2_optimal U h0.le h1 hc1' hc0 le_rfl hc1'.le (by rw [hp₀]; field_simp; ring)
      (by ring) (by ring) (by nlinarith) (fun h => absurd h (lt_irrefl 0)) (by nlinarith)
      (fun _ => by linarith)

/-- LS, Exercise 28.5, p. 1202: if `1 + τ < β` there is no equilibrium with an allocation of the
class (28.4.3), prices `p_t = (1 + τ)^tp₀`, and odd agents holding money at `t = 0`. -/
theorem exercise_28_5 (h0 : 0 < β) {τ c₀ MN p₀ : ℝ} (hτ : 0 < 1 + τ) (hlt : 1 + τ < β)
    {mo me : ℕ → ℝ} (hmo : 0 < mo 0) :
    ¬ FriedmanEqm U β τ MN (fun t => (1 + τ) ^ t * p₀) (per2 c₀ (1 - c₀)) (per2 (1 - c₀) c₀)
      mo me 0 MN := fun hE => by
  have := (friedman_necessary U h0 hτ hE hmo).2.2
  linarith

/-- LS, Exercise 28.6, p. 1202-1203: with log utility and initial currency `αH` for odd and
`(1 - α)H` for even agents, `α ∈ [0, 1)`, there is an equilibrium that is stationary from `t = 1`:
`c₀ = 1/(1 + β)`, `p_t = H(1 + β)/β` for `t ≥ 1`, `p₀ = H(1 + β(1 - α))/β`,
`c^o_0 = 1/(1 + β(1 - α))` and `c^e_0 = β(1 - α)/(1 + β(1 - α))`. -/
theorem exercise_28_6 (h0 : 0 < β) (h1 : β < 1) {α H : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hH : 0 < H) :
    Definition3 logUtility β H
      (Function.update (fun _ => H * (1 + β) / β) 0 (H * (1 + β * (1 - α)) / β))
      (Function.update (per2 (1 / (1 + β)) (1 - 1 / (1 + β))) 0 (1 / (1 + β * (1 - α))))
      (Function.update (per2 (1 - 1 / (1 + β)) (1 / (1 + β))) 0
        (β * (1 - α) / (1 + β * (1 - α))))
      (per2 H 0) (per2 0 H) (α * H) ((1 - α) * H) := by
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hα' : 0 < 1 - α := by linarith
  have hd : (0 : ℝ) < 1 + β * (1 - α) := by positivity
  set P := H * (1 + β) / β with hP
  set p₀ := H * (1 + β * (1 - α)) / β with hp₀
  have hPp : 0 < P := by positivity
  have hp0 : 0 < p₀ := by positivity
  set p := Function.update (fun _ : ℕ => P) 0 p₀ with hpd
  have hp : ∀ t, 0 < p t := fun t => by
    rcases t with _ | t
    · rw [hpd, Function.update_self]; exact hp0
    · rw [hpd, Function.update_of_ne (by omega)]; exact hPp
  set c₀ := 1 / (1 + β) with hc₀
  have hc1 : 1 - c₀ = β / (1 + β) := by rw [hc₀]; field_simp; ring
  have hc0p : 0 < c₀ := by positivity
  have hc1p : 0 < 1 - c₀ := by rw [hc1]; positivity
  have hdu : ∀ x, logUtility.du x = x⁻¹ := fun x => rfl
  have hret : (fun t => (1 : ℝ) * p t / p (t + 1)) =
      Function.update (fun _ => (1 : ℝ)) 0 (p₀ / P) := by
    funext t
    rcases t with _ | t
    · rw [hpd, Function.update_self, Function.update_of_ne (by omega), Function.update_self]; ring
    · rw [hpd, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]; field_simp
  have hhold : ∀ A B : ℝ, (fun t => per2 A B t / p t) =
      Function.update (per2 (A / P) (B / P)) 0 (A / p₀) := by
    intro A B; funext t
    rcases t with _ | t
    · rw [hpd, Function.update_self, Function.update_self, per2_zero]
    · rw [hpd, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      unfold per2; split_ifs <;> rfl
  have hL : Function.update (fun _ : ℕ => (0 : ℝ)) 0 0 = fun _ => 0 := Function.update_eq_self _ _
  have hHP : H / P = 1 - c₀ := by rw [hc1, hP]; field_simp
  have hp0P : p₀ / P = (1 + β * (1 - α)) / (1 + β) := by rw [hp₀, hP]; field_simp
  have hA : logUtility.du c₀ = 1 + β := by rw [hdu, hc₀, one_div, inv_inv]
  have hB : logUtility.du (1 - c₀) = (1 + β) / β := by rw [hdu, hc1, inv_div]
  have hCo : logUtility.du (1 / (1 + β * (1 - α))) = 1 + β * (1 - α) := by
    rw [hdu, one_div, inv_inv]
  have hCe : logUtility.du (β * (1 - α) / (1 + β * (1 - α))) =
      (1 + β * (1 - α)) / (β * (1 - α)) := by rw [hdu, inv_div]
  have hβ2 : β * (1 + β) ≤ (1 + β) / β := by
    rw [le_div_iff₀ h0]
    have : β ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ 1 + β)]
  have hp0ne := hp0.ne'
  have hw : p 0 = p₀ := by rw [hpd, Function.update_self]
  refine ⟨hp, ?_, ?_, fun t => ?_, fun t => by unfold per2; split_ifs <;> ring, by ring⟩
  · rw [nominalOptimal_iff logUtility hp, real_income_zero, hret, hhold, ← hL]
    unfold yo
    rw [hHP, show (0 : ℝ) / P = 0 by simp, hw]
    have e00 : β * (p₀ / P) * logUtility.du (1 - c₀) =
        logUtility.du (1 / (1 + β * (1 - α))) := by
      rw [hB, hCo, hp0P]; field_simp
    have e0 : β * 1 * logUtility.du (1 - c₀) = logUtility.du c₀ := by
      rw [hA, hB]; field_simp
    refine upd_optimal logUtility h0.le h1 hc0p hc1p (by positivity) hc1p.le le_rfl
      (by positivity) ?_ ?_ (by ring) (by ring) e00.le (fun _ => e00) e0.le (fun _ => e0) ?_
      (fun h => absurd h (lt_irrefl 0))
    · rw [hp₀]; field_simp; ring
    · rw [show p₀ / P * (H / p₀) = H / P by field_simp, hHP]; ring
    · rw [hA, hB, mul_one]; exact hβ2
  · rw [nominalOptimal_iff logUtility hp, real_income_zero, hret, hhold, ← hL]
    unfold ye
    rw [hHP, show (0 : ℝ) / P = 0 by simp, hw, show (0 : ℝ) / p₀ = 0 by simp]
    have e0 : β * 1 * logUtility.du (1 - c₀) = logUtility.du c₀ := by
      rw [hA, hB]; field_simp
    have hd2 : β ^ 2 * (1 - α) ≤ 1 := by nlinarith
    refine upd_optimal logUtility h0.le h1 hc1p hc0p (by positivity) le_rfl hc1p.le le_rfl
      ?_ (by ring) (by ring) (by ring) ?_ (fun h => absurd h (lt_irrefl 0)) ?_
      (fun h => absurd h (lt_irrefl 0)) e0.le (fun _ => e0)
    · rw [hp₀]; field_simp; ring
    · rw [hA, hCe, hp0P, le_div_iff₀ (by positivity)]
      have e : β * ((1 + β * (1 - α)) / (1 + β)) * (1 + β) * (β * (1 - α)) =
          (β ^ 2 * (1 - α)) * (1 + β * (1 - α)) := by field_simp
      rw [e]
      nlinarith
    · rw [hA, hB, mul_one]; exact hβ2
  · rcases t with _ | t
    · simp only [Function.update_self]; field_simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      unfold per2; split_ifs <;> ring

/-- LS, Exercise 28.6, **correction**: for `α = 1` the even agents hold neither goods nor currency
at `t = 0`, so no plan with positive consumption is feasible for them (with log utility their
utility is `-∞`); the existence claim holds for `α ∈ [0, 1)` only. -/
theorem exercise_28_6_alpha_one {p c m : ℕ → ℝ} (hp : 0 < p 0) :
    ¬ NominalFeasible p ye (fun _ => 0) 1 ((1 - 1) * 0) c m := by
  rintro ⟨hc, hm, h0, -⟩
  have := mul_pos hp (hc 0)
  simp only [ye, per2_zero, mul_zero, add_zero, sub_self] at h0
  linarith [hm 0]

/-- Splitting a one-asset optimum into a nonnegative first asset and a second asset with bound
`L₂` and the same return. -/
theorem split_optimal2 {y R L₂ : ℕ → ℝ} {w : ℝ} {c a₁ a₂ : ℕ → ℝ}
    (ho : Optimal U β y R L₂ w c (fun t => a₁ t + a₂ t)) (h1 : ∀ t, 0 ≤ a₁ t)
    (h2 : ∀ t, L₂ t ≤ a₂ t) : Optimal2 U β y R R (fun _ => 0) L₂ w c a₁ a₂ := by
  have hL : (fun t => (fun _ => (0 : ℝ)) t + L₂ t) = L₂ := by funext t; simp
  have ho' : Optimal U β y R (fun t => (fun _ => (0 : ℝ)) t + L₂ t) w c
      (fun t => a₁ t + a₂ t) := by rw [hL]; exact ho
  exact optimal2_of_optimal U (fun _ => rfl) (feasible2_of_agg' (fun _ => rfl) ho'.1 h1 h2) ho'

/-- Adding a dominated nonnegative asset (storage at `R₂ ≤ R₁`) that is not used. -/
theorem unused_optimal2 {y R₁ R₂ : ℕ → ℝ} {w : ℝ} {c a : ℕ → ℝ} (hR : ∀ t, R₂ t ≤ R₁ t)
    (ho : Optimal U β y R₁ (fun _ => 0) w c a) :
    Optimal2 U β y R₁ R₂ (fun _ => 0) (fun _ => 0) w c a (fun _ => 0) := by
  have e : (fun t => a t + (fun _ => (0 : ℝ)) t) = a := by funext t; simp
  have hf : Feasible2 y R₁ R₂ (fun _ => 0) (fun _ => 0) w c a (fun _ => 0) := by
    obtain ⟨h1, h2, h3, h4⟩ := ho.1
    exact ⟨h1, h2, fun _ => le_rfl, by simpa using h3, fun t => by simpa using h4 t⟩
  exact optimal2_of_optimal_le U hR (fun _ => le_rfl) hf (by rw [e]; exact ho)

/-- Log utility: the turnpike root is `c₀ = 1/(1 + β)`, with `u'(c₀) = 1 + β` and
`u'(1 - c₀) = (1 + β)/β`. -/
theorem log_root (h0 : 0 < β) :
    logUtility.du (1 / (1 + β)) = β * logUtility.du (1 - 1 / (1 + β)) ∧
      logUtility.du (1 / (1 + β)) = 1 + β ∧ logUtility.du (1 - 1 / (1 + β)) = (1 + β) / β := by
  have hb : (1 : ℝ) + β ≠ 0 := by linarith
  have e : 1 - 1 / (1 + β) = β / (1 + β) := by field_simp; ring
  have hdu : ∀ x, logUtility.du x = x⁻¹ := fun x => rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hdu, hdu, e, one_div, inv_inv, inv_div]; field_simp
  · rw [hdu, one_div, inv_inv]
  · rw [hdu, e, inv_div]

/-- The log-utility consumption pair `(a, b)` with `a + b < 1` is strictly worse than
`(1/(1 + β), β/(1 + β))`: `log a + β log b < log c₀ + β log (1 - c₀)`. -/
theorem log_pair_lt (h0 : 0 < β) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    Real.log a + β * Real.log b < Real.log (1 / (1 + β)) + β * Real.log (1 - 1 / (1 + β)) := by
  have hb1 : (0 : ℝ) < 1 + β := by linarith
  have e : 1 - 1 / (1 + β) = β / (1 + β) := by field_simp; ring
  rw [e]
  have l1 := Real.log_le_sub_one_of_pos (by positivity : 0 < a / (1 / (1 + β)))
  have l2 := Real.log_le_sub_one_of_pos (by positivity : 0 < b / (β / (1 + β)))
  rw [Real.log_div ha.ne' (by positivity)] at l1
  rw [Real.log_div hb.ne' (by positivity)] at l2
  have e1 : a / (1 / (1 + β)) = a * (1 + β) := by field_simp
  have e2 : b / (β / (1 + β)) = b * (1 + β) / β := by field_simp
  rw [e1] at l1
  rw [e2] at l2
  have l3 := mul_le_mul_of_nonneg_left l2 h0.le
  have e3 : β * (b * (1 + β) / β - 1) = b * (1 + β) - β := by field_simp
  rw [e3] at l3
  nlinarith

/-- LS, Exercise 28.7(a), p. 1204: autarky with storage at rate `δ`, log utility and endowments
`(1 - ε, ε, ...)`: for `ε(1 + βδ) < βδ` the odd agents store `k = 1 - ε - c_a` at even dates,
consuming `c_a = (δ(1 - ε) + ε)/(δ(1 + β))` and `c_b = βδc_a`; the even agents consume `ε` at
`t = 0` and then follow the same pattern. Total storage is `k` each period. -/
theorem exercise_28_7_a (h0 : 0 < β) (h1 : β < 1) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε : ε * (1 + β * δ) < β * δ) :
    Optimal logUtility β (per2 (1 - ε) ε) (fun _ => δ) (fun _ => 0) 0
        (per2 ((δ * (1 - ε) + ε) / (δ * (1 + β))) (β * δ * ((δ * (1 - ε) + ε) / (δ * (1 + β)))))
        (per2 (1 - ε - (δ * (1 - ε) + ε) / (δ * (1 + β))) 0) ∧
      Optimal logUtility β (per2 ε (1 - ε)) (fun _ => δ) (fun _ => 0) 0
        (Function.update (per2 (β * δ * ((δ * (1 - ε) + ε) / (δ * (1 + β))))
          ((δ * (1 - ε) + ε) / (δ * (1 + β)))) 0 ε)
        (per2 0 (1 - ε - (δ * (1 - ε) + ε) / (δ * (1 + β)))) := by
  set ca := (δ * (1 - ε) + ε) / (δ * (1 + β)) with hca
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hca0 : 0 < ca := by
    rw [hca]; have : 0 < δ * (1 - ε) + ε := by nlinarith
    positivity
  have hε1 : ε < 1 := by
    by_contra h
    have := not_lt.1 h
    nlinarith [mul_pos h0 hδ0]
  have hk : 0 < 1 - ε - ca := by
    rw [hca, sub_pos, div_lt_iff₀ (by positivity)]; nlinarith
  have hcb : β * δ * ca = ε + δ * (1 - ε - ca) := by
    rw [hca]; field_simp; ring
  have hcb0 : 0 < β * δ * ca := by positivity
  have hdu : ∀ x, logUtility.du x = x⁻¹ := fun x => rfl
  have e0 : β * δ * logUtility.du (β * δ * ca) = logUtility.du ca := by
    rw [hdu, hdu]; field_simp
  have hbd : β * δ < 1 := by nlinarith
  have e1 : β * δ * logUtility.du ca ≤ logUtility.du (β * δ * ca) := by
    rw [hdu, hdu, mul_inv]
    have h2 : 1 ≤ (β * δ)⁻¹ := (one_le_inv₀ (by positivity)).2 hbd.le
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_pos.2 hca0).le
  refine ⟨per2_optimal logUtility h0.le h1 hca0 hcb0 hk.le le_rfl (by ring) (by ring)
    (by linarith) e0.le (fun _ => e0) e1 (fun h => absurd h (lt_irrefl 0)), ?_⟩
  have hR : Function.update (fun _ : ℕ => δ) 0 δ = fun _ => δ := Function.update_eq_self _ _
  have hL : Function.update (fun _ : ℕ => (0 : ℝ)) 0 0 = fun _ => 0 :=
    Function.update_eq_self _ _
  have hA : Function.update (per2 0 (1 - ε - ca)) 0 0 = per2 0 (1 - ε - ca) := by
    rw [← per2_zero 0 (1 - ε - ca)]; exact Function.update_eq_self _ _
  rw [← hR, ← hL, ← hA]
  have he00 : β * δ * logUtility.du ca ≤ logUtility.du ε := by
    rw [hdu, hdu, show β * δ * ca⁻¹ = (β * δ) / ca by ring, div_le_iff₀ hca0,
      inv_mul_eq_div, le_div_iff₀ hε0]
    rw [hca, le_div_iff₀ (by positivity)]
    set D := δ + β * δ ^ 2 + β ^ 2 * δ ^ 2 - 1 with hD
    have hb2 : β ^ 2 * δ ^ 2 < 1 := by nlinarith
    rcases le_or_gt D 0 with hd | hd
    · nlinarith
    · have k1 : ε * (1 + β * δ) * D ≤ β * δ * D := mul_le_mul_of_nonneg_right hε.le hd.le
      nlinarith
  exact upd_optimal logUtility h0.le h1 hcb0 hca0 hε0 le_rfl hk.le le_rfl (by ring)
    (by ring) (by linarith) (by ring) he00 (fun h => absurd h (lt_irrefl 0)) e1
    (fun h => absurd h (lt_irrefl 0)) e0.le (fun _ => e0)

/-- LS, Exercise 28.7(b), p. 1204: with fiat money, for `ε < β/(1 + β)` the stationary allocation
`(1/(1 + β), β/(1 + β), ...)` with real balances `x = 1 - ε - 1/(1 + β)` and no storage is optimal
for both types when both money (return `1`) and storage (return `δ < 1`) are available. -/
theorem exercise_28_7_b (h0 : 0 < β) (h1 : β < 1) {δ ε : ℝ} (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hε : ε < 1 - 1 / (1 + β)) :
    Optimal2 logUtility β (per2 (1 - ε) ε) (fun _ => 1) (fun _ => δ) (fun _ => 0) (fun _ => 0) 0
        (per2 (1 / (1 + β)) (1 - 1 / (1 + β))) (per2 (1 - ε - 1 / (1 + β)) 0) (fun _ => 0) ∧
      Optimal2 logUtility β (per2 ε (1 - ε)) (fun _ => 1) (fun _ => δ) (fun _ => 0) (fun _ => 0)
        (1 - ε - 1 / (1 + β)) (per2 (1 - 1 / (1 + β)) (1 / (1 + β)))
        (per2 0 (1 - ε - 1 / (1 + β))) (fun _ => 0) := by
  obtain ⟨hr, hA, hB⟩ := log_root h0
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hc0 : (0 : ℝ) < 1 / (1 + β) := by positivity
  have hc1 : (0 : ℝ) < 1 - 1 / (1 + β) := by linarith
  have hx : 0 < 1 - ε - 1 / (1 + β) := by linarith
  have e0 : β * 1 * logUtility.du (1 - 1 / (1 + β)) = logUtility.du (1 / (1 + β)) := by
    rw [hr]; ring
  have e1 : β * 1 * logUtility.du (1 / (1 + β)) ≤ logUtility.du (1 - 1 / (1 + β)) := by
    rw [hA, hB, mul_one, le_div_iff₀ h0]
    have : β ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hb.le]
  refine ⟨unused_optimal2 logUtility (fun _ => hδ1) ?_, unused_optimal2 logUtility
    (fun _ => hδ1) ?_⟩
  · exact per2_optimal logUtility h0.le h1 hc0 hc1 hx.le le_rfl (by ring) (by ring)
      (by ring) e0.le (fun _ => e0) e1 (fun h => absurd h (lt_irrefl 0))
  · exact per2_optimal logUtility h0.le h1 hc1 hc0 le_rfl hx.le (by ring) (by ring)
      (by ring) e1 (fun h => absurd h (lt_irrefl 0)) e0.le (fun _ => e0)

/-- LS, Exercise 28.7(b), p. 1204: the fiat-money allocation Pareto-dominates autarky: both types
are strictly better off. -/
theorem exercise_28_7_b_dominates (h0 : 0 < β) (h1 : β < 1) {δ ε : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hε0 : 0 < ε) (hε : ε * (1 + β * δ) < β * δ) (hε' : ε < 1 - 1 / (1 + β)) :
    ∑' t, disc logUtility β (per2 ((δ * (1 - ε) + ε) / (δ * (1 + β)))
        (β * δ * ((δ * (1 - ε) + ε) / (δ * (1 + β))))) t <
      ∑' t, disc logUtility β (per2 (1 / (1 + β)) (1 - 1 / (1 + β))) t ∧
    ∑' t, disc logUtility β (Function.update (per2 (β * δ * ((δ * (1 - ε) + ε) / (δ * (1 + β))))
        ((δ * (1 - ε) + ε) / (δ * (1 + β)))) 0 ε) t <
      ∑' t, disc logUtility β (per2 (1 - 1 / (1 + β)) (1 / (1 + β))) t := by
  set ca := (δ * (1 - ε) + ε) / (δ * (1 + β)) with hca
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hca0 : 0 < ca := by
    rw [hca]; have : 0 < δ * (1 - ε) + ε := by nlinarith
    positivity
  have hcb0 : 0 < β * δ * ca := by positivity
  have hsum : ca + β * δ * ca < 1 := by
    have : ca * (1 + β * δ) < 1 := by
      rw [hca, div_mul_eq_mul_div, div_lt_one (by positivity)]; nlinarith
    linarith
  have hb2 : (0 : ℝ) < 1 - β ^ 2 := by nlinarith
  have hlp := log_pair_lt h0 hca0 hcb0 hsum
  have hc1 : (0 : ℝ) < 1 - 1 / (1 + β) := by linarith
  have e : 1 - (1 - 1 / (1 + β)) = 1 / (1 + β) := by ring
  refine ⟨?_, ?_⟩
  · rw [(hasSum_disc_per2 logUtility h0.le h1 _ _).tsum_eq,
      (hasSum_disc_per2 logUtility h0.le h1 _ _).tsum_eq]
    exact div_lt_div_of_pos_right hlp hb2
  · have hu := (hasSum_disc_per2 logUtility h0.le h1 (β * δ * ca) ca).update 0
      (β ^ 0 * logUtility.u ε)
    have hd : Function.update (disc logUtility β (per2 (β * δ * ca) ca)) 0
        (β ^ 0 * logUtility.u ε) =
          disc logUtility β (Function.update (per2 (β * δ * ca) ca) 0 ε) := by
      funext t; rcases t with _ | t
      · simp [disc]
      · rw [Function.update_of_ne (by omega)]; simp only [disc]
        rw [Function.update_of_ne (by omega)]
    rw [hd] at hu
    rw [hu.tsum_eq, (hasSum_disc_per2 logUtility h0.le h1 _ _).tsum_eq]
    simp only [disc, per2_zero, pow_zero, one_mul]
    have hlog : logUtility.u ε < logUtility.u (1 - 1 / (1 + β)) :=
      logUtility.u_lt hε0 hε'
    have key : (logUtility.u (1 - 1 / (1 + β)) + β * logUtility.u (1 / (1 + β))) /
        (1 - β ^ 2) = logUtility.u (1 - 1 / (1 + β)) + β * ((logUtility.u (1 / (1 + β)) +
          β * logUtility.u (1 - 1 / (1 + β))) / (1 - β ^ 2)) := by
      field_simp; ring
    have key2 : logUtility.u ε - logUtility.u (β * δ * ca) +
        (logUtility.u (β * δ * ca) + β * logUtility.u ca) / (1 - β ^ 2) =
        logUtility.u ε + β * ((logUtility.u ca + β * logUtility.u (β * δ * ca)) /
          (1 - β ^ 2)) := by
      field_simp; ring
    rw [key, key2]
    have : (logUtility.u ca + β * logUtility.u (β * δ * ca)) / (1 - β ^ 2) <
        (logUtility.u (1 / (1 + β)) + β * logUtility.u (1 - 1 / (1 + β))) / (1 - β ^ 2) :=
      div_lt_div_of_pos_right hlp hb2
    nlinarith


/-- LS, Exercise 28.7(c), p. 1204: with `δ = 1` money and storage have the same return, and for
every real value `m ∈ (0, x]` of the money stock, `x = 1 - ε - 1/(1 + β)`, there is an
equilibrium stationary from `t = 1`, with price level `M/(Nm)`: odd agents save `x` at even dates,
`m` in money and `x - m` in storage; the even agents consume `ε + m` at `t = 0`. So there is a
continuum of eventually stationary equilibrium price levels and allocations. -/
theorem exercise_28_7_c (h0 : 0 < β) (h1 : β < 1) {ε m : ℝ} (hε0 : 0 < ε)
    (hm0 : 0 < m) (hmx : m ≤ 1 - ε - 1 / (1 + β)) :
    Optimal2 logUtility β (per2 (1 - ε) ε) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) 0
        (per2 (1 / (1 + β)) (1 - 1 / (1 + β))) (per2 m 0)
        (per2 (1 - ε - 1 / (1 + β) - m) 0) ∧
      Optimal2 logUtility β (per2 ε (1 - ε)) (fun _ => 1) (fun _ => 1) (fun _ => 0)
        (fun _ => 0) m (Function.update (per2 (1 - 1 / (1 + β)) (1 / (1 + β))) 0 (ε + m))
        (per2 0 m) (per2 0 (1 - ε - 1 / (1 + β) - m)) ∧
      1 / (1 + β) + (ε + m) + (1 - ε - 1 / (1 + β) - m) = 1 := by
  obtain ⟨hr, hA, hB⟩ := log_root h0
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hc0 : (0 : ℝ) < 1 / (1 + β) := by positivity
  have hc1 : (0 : ℝ) < 1 - 1 / (1 + β) := by
    have : 1 / (1 + β) < 1 := by rw [div_lt_one hb]; linarith
    linarith
  set x := 1 - ε - 1 / (1 + β) with hx
  have hx0 : 0 < x := lt_of_lt_of_le hm0 hmx
  have e0 : β * 1 * logUtility.du (1 - 1 / (1 + β)) = logUtility.du (1 / (1 + β)) := by
    rw [hr]; ring
  have e1 : β * 1 * logUtility.du (1 / (1 + β)) ≤ logUtility.du (1 - 1 / (1 + β)) := by
    rw [hA, hB, mul_one, le_div_iff₀ h0]
    have : β ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hb.le]
  have hodd : Optimal logUtility β (per2 (1 - ε) ε) (fun _ => 1) (fun _ => 0) 0
      (per2 (1 / (1 + β)) (1 - 1 / (1 + β))) (per2 x 0) :=
    per2_optimal logUtility h0.le h1 hc0 hc1 hx0.le le_rfl (by ring) (by ring)
      (by ring) e0.le (fun _ => e0) e1 (fun h => absurd h (lt_irrefl 0))
  have heven' : Optimal logUtility β (per2 ε (1 - ε)) (Function.update (fun _ => 1) 0 1)
      (Function.update (fun _ => 0) 0 0) m
      (Function.update (per2 (1 - 1 / (1 + β)) (1 / (1 + β))) 0 (ε + m))
      (Function.update (per2 0 x) 0 0) := by
    have he00 : β * 1 * logUtility.du (1 / (1 + β)) ≤ logUtility.du (ε + m) := by
      have := logUtility.du_le (by linarith : (0 : ℝ) < ε + m)
        (by linarith : ε + m ≤ 1 - 1 / (1 + β))
      linarith
    exact upd_optimal logUtility h0.le h1 hc1 hc0 (by linarith) le_rfl hx0.le le_rfl
      (by ring) (by ring) (by ring) (by ring) he00 (fun h => absurd h (lt_irrefl 0)) e1
      (fun h => absurd h (lt_irrefl 0)) e0.le (fun _ => e0)
  have hR : Function.update (fun _ : ℕ => (1 : ℝ)) 0 1 = fun _ => 1 :=
    Function.update_eq_self _ _
  have hL : Function.update (fun _ : ℕ => (0 : ℝ)) 0 0 = fun _ => 0 :=
    Function.update_eq_self _ _
  have hA0 : Function.update (per2 0 x) 0 0 = per2 0 x := by
    rw [← per2_zero 0 x]; exact Function.update_eq_self _ _
  rw [hR, hL, hA0] at heven'
  refine ⟨split_optimal2 logUtility ?_ (fun t => by unfold per2; split_ifs <;> linarith)
    (fun t => by unfold per2; split_ifs <;> linarith),
    split_optimal2 logUtility ?_ (fun t => by unfold per2; split_ifs <;> linarith)
    (fun t => by unfold per2; split_ifs <;> linarith), by ring⟩
  · have e : (fun t => per2 m 0 t + per2 (x - m) 0 t) = per2 x 0 := by
      funext t; unfold per2; split_ifs <;> ring
    rw [e]; exact hodd
  · have e : (fun t => per2 0 m t + per2 0 (x - m) t) = per2 0 x := by
      funext t; unfold per2; split_ifs <;> ring
    rw [e]; exact heven'

/-- LS, Exercise 28.8, p. 1204: with endowments `(1 - F, F, ...)` and `(F, 1 - F, ...)`,
`0 < F < 1 - c₀`, the allocation (28.4.3) with the same `c₀` and the constant price level
`p = M/(N(1 - F - c₀))` is an equilibrium. -/
theorem exercise_28_8 (h0 : 0 < β) (h1 : β < 1) {c₀ F MN : ℝ} (hc0 : 0 < c₀)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hF0 : 0 < F) (hF : F < 1 - c₀) (hMN : 0 < MN) :
    NominalOptimal U β (fun _ => MN / (1 - F - c₀)) (per2 (1 - F) F) (fun _ => 0) 1 0
        (per2 c₀ (1 - c₀)) (per2 MN 0) ∧
      NominalOptimal U β (fun _ => MN / (1 - F - c₀)) (per2 F (1 - F)) (fun _ => 0) 1 MN
        (per2 (1 - c₀) c₀) (per2 0 MN) ∧
      (∀ t, per2 c₀ (1 - c₀) t + per2 (1 - c₀) c₀ t = 1) ∧ ∀ t, per2 MN 0 t + per2 0 MN t = MN := by
  have hc1' : 0 < 1 - c₀ := by linarith
  have hx : 0 < 1 - F - c₀ := by linarith
  have hp : 0 < MN / (1 - F - c₀) := div_pos hMN hx
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  refine ⟨?_, ?_, fun t => by unfold per2; split_ifs <;> ring,
    fun t => by unfold per2; split_ifs <;> ring⟩
  · rw [nominalOptimal_iff U (fun _ => hp), real_income_zero, real_return_const hp]
    have : (fun t => per2 MN 0 t / (MN / (1 - F - c₀))) = per2 (1 - F - c₀) 0 := by
      funext t; unfold per2; split_ifs
      · field_simp
      · simp
    rw [this, show (1 : ℝ) * 0 / (MN / (1 - F - c₀)) = 0 by ring]
    exact per2_optimal U h0.le h1 hc0 hc1' hx.le le_rfl (by ring) (by ring) (by ring)
      (by nlinarith) (fun _ => by linarith) (by nlinarith) (fun h => absurd h (lt_irrefl 0))
  · rw [nominalOptimal_iff U (fun _ => hp), real_income_zero, real_return_const hp]
    have : (fun t => per2 0 MN t / (MN / (1 - F - c₀))) = per2 0 (1 - F - c₀) := by
      funext t; unfold per2; split_ifs
      · simp
      · field_simp
    rw [this, show (1 : ℝ) * MN / (MN / (1 - F - c₀)) = 1 - F - c₀ by field_simp]
    exact per2_optimal U h0.le h1 hc1' hc0 le_rfl hx.le (by ring) (by ring) (by ring)
      (by nlinarith) (fun h => absurd h (lt_irrefl 0)) (by nlinarith) (fun _ => by linarith)

/-- LS, Exercise 28.8, p. 1204: a stationary equilibrium with valued currency (constant price
level, odd agents holding money at `t = 0`) requires `F < 1 - c₀`. -/
theorem exercise_28_8_iff {c₀ F p : ℝ} {c m : ℕ → ℝ} (hp : 0 < p) (hc : c 0 = c₀)
    (hf : NominalFeasible (fun _ => p) (per2 (1 - F) F) (fun _ => 0) 1 0 c m) (hm : 0 < m 0) :
    F < 1 - c₀ := by
  have h := hf.2.2.1
  simp only [per2_zero, mul_zero, add_zero, hc] at h
  nlinarith

/-- LS, Exercise 28.8, p. 1204: the price level `M/(N(1 - F - c₀))` rises with `F`, while the
allocation does not depend on `F`. -/
theorem exercise_28_8_price_mono {c₀ F₁ F₂ MN : ℝ} (hMN : 0 < MN) (h12 : F₁ < F₂)
    (h2 : F₂ < 1 - c₀) : MN / (1 - F₁ - c₀) < MN / (1 - F₂ - c₀) :=
  div_lt_div_of_pos_left hMN (by linarith) (by linarith)

/-- LS, Exercise 28.9(b), p. 1205: if currency is held and private loans are interior, the two
first-order conditions give equal real returns. -/
theorem exercise_28_9_b {Rm Rb D D' : ℝ} (hβ : 0 < β) (hD' : 0 < D')
    (hm : β * Rm * D' = D) (hb : β * Rb * D' = D) : Rm = Rb := by
  have : β * D' * (Rm - Rb) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (by positivity)
  · linarith

/-- LS, Exercise 28.9(c)-(d), p. 1205 (with the corrected initial debts: each odd agent owes `F`
and each even agent is owed `F` at `t = 0`): for `0 < F ≤ (1 - c₀)/2`, the allocation (28.4.3)
with constant price level, `R = 1`, real balances `x = 1 - c₀ - 2F` held by whoever has just
received goods, and the agent without goods borrowing `F` (at the limit) is an equilibrium. -/
theorem exercise_28_9_c (h0 : 0 < β) (h1 : β < 1) {c₀ F : ℝ} (hc0 : 0 < c₀)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hF0 : 0 < F) (hF : 2 * F ≤ 1 - c₀) :
    Optimal2 U β yo (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => -F) (-F)
        (per2 c₀ (1 - c₀)) (per2 (1 - c₀ - 2 * F) 0) (per2 F (-F)) ∧
      Optimal2 U β ye (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => -F)
        (1 - c₀ - 2 * F + F) (per2 (1 - c₀) c₀) (per2 0 (1 - c₀ - 2 * F)) (per2 (-F) F) ∧
      (∀ t, per2 F (-F) t + per2 (-F) F t = 0) ∧
      ∀ t, per2 (1 - c₀ - 2 * F) 0 t + per2 0 (1 - c₀ - 2 * F) t = 1 - c₀ - 2 * F := by
  have hc1' : 0 < 1 - c₀ := by linarith
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  have hx : 0 ≤ 1 - c₀ - 2 * F := by linarith
  have e0 : β * 1 * U.du (1 - c₀) = U.du c₀ := by rw [hc]; ring
  have e1 : β * 1 * U.du c₀ ≤ U.du (1 - c₀) := by nlinarith
  have hodd : Optimal U β (per2 1 0) (fun _ => 1) (fun _ => -F) (-F) (per2 c₀ (1 - c₀))
      (per2 (1 - c₀ - 2 * F + F) (-F)) :=
    per2_optimal U h0.le h1 hc0 hc1' (by linarith) le_rfl (by ring) (by ring) (by ring)
      e0.le (fun _ => e0) e1 (fun h => absurd h (lt_irrefl _))
  have heven : Optimal U β (per2 0 1) (fun _ => 1) (fun _ => -F) (1 - c₀ - 2 * F + F)
      (per2 (1 - c₀) c₀) (per2 (-F) (1 - c₀ - 2 * F + F)) :=
    per2_optimal U h0.le h1 hc1' hc0 le_rfl (by linarith) (by ring) (by ring) (by ring) e1
      (fun h => absurd h (lt_irrefl _)) e0.le (fun _ => e0)
  refine ⟨split_optimal2 U ?_ (fun t => by unfold per2; split_ifs <;> linarith)
    (fun t => by unfold per2; split_ifs <;> linarith),
    split_optimal2 U ?_ (fun t => by unfold per2; split_ifs <;> linarith)
    (fun t => by unfold per2; split_ifs <;> linarith),
    fun t => by unfold per2; split_ifs <;> ring, fun t => by unfold per2; split_ifs <;> ring⟩
  · have e : (fun t => per2 (1 - c₀ - 2 * F) 0 t + per2 F (-F) t) =
        per2 (1 - c₀ - 2 * F + F) (-F) := by
      funext t; unfold per2; split_ifs <;> ring
    rw [e]; unfold yo; exact hodd
  · have e : (fun t => per2 0 (1 - c₀ - 2 * F) t + per2 (-F) F t) =
        per2 (-F) (1 - c₀ - 2 * F + F) := by
      funext t; unfold per2; split_ifs <;> ring
    rw [e]; unfold ye; exact heven

/-- LS, Exercise 28.9(c), p. 1205: the price level `p = M/(N(1 - c₀ - 2F))` rises with `F`
(inside money substitutes for currency), and the allocation is the `F = 0` allocation. -/
theorem exercise_28_9_c_price {c₀ F₁ F₂ MN : ℝ} (hMN : 0 < MN) (h12 : F₁ < F₂)
    (h2 : 2 * F₂ < 1 - c₀) : MN / (1 - c₀ - 2 * F₁) < MN / (1 - c₀ - 2 * F₂) :=
  div_lt_div_of_pos_left hMN (by linarith) (by linarith)

/-- LS, Exercise 28.9(c), **correction**: with the printed initial condition (each odd agent is
*owed* `F` at `t = 0`) there is no stationary equilibrium of the form (28.4.3) with valued currency
and `R = 1`, whatever the bond positions `(B₁, B₂)`: budgets at `t = 0` and `t = 2` would force
`B₂ = F > -F`, and then the first-order conditions at `t = 0` and `t = 1` would both hold with
equality, which is impossible for `β < 1`. -/
theorem exercise_28_9_c_printed (h0 : 0 < β) (h1 : β < 1) {c₀ F x B₁ B₂ : ℝ} (hF : 0 < F)
    (hx : 0 < x) :
    ¬ Optimal2 U β yo (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => -F) F
      (per2 c₀ (1 - c₀)) (per2 x 0) (per2 B₁ B₂) := by
  intro ho
  have hs := optimal_of_optimal2 U (fun _ => rfl) ho
  obtain ⟨hb0, hbs⟩ := hh_budget_binds U h0 hs
  have hc0 : 0 < c₀ := by simpa using ho.1.1 0
  have hc1 : 0 < 1 - c₀ := by simpa [per2_succ] using ho.1.1 1
  have hB1 : -F ≤ B₁ := by simpa using ho.1.2.2.1 0
  have b0 : c₀ + (x + B₁) = 1 + F := by simpa [yo] using hb0
  have b2 : c₀ + (x + B₁) = 1 + B₂ := by
    have := hbs 1; simp [yo, per2_succ] at this; linarith
  have hB2 : B₂ = F := by linarith
  have eu0 := hh_euler_eq_of_optimal U h0 hs 0 (by simp; linarith)
  have eu1 := hh_euler_eq_of_optimal U h0 hs 1 (by simp [per2_succ]; linarith)
  simp only [per2_zero, per2_succ, zero_add, mul_one] at eu0 eu1
  have hu := U.du_pos c₀ hc0
  have hb : β * β < 1 := by nlinarith
  rw [← eu0] at eu1
  nlinarith

/-- LS, Exercise 28.9(e)-(f), p. 1205: a stationary equilibrium without valued currency under the
printed borrowing limit `b_t ≥ -F/R`: if `βR ≤ 1`, `F > 0`, `c_r = 1 - F - F/R > 0` and the lender's
first-order condition `u'(c_r) = βRu'(c_p)` holds with `c_p = F + F/R`, then the agent with goods
lends `F/R`, the agent without goods borrows to the limit, and the plans are optimal (initial
claims at their stationary values: odd agents owe `F` at `t = 0`). -/
theorem exercise_28_9_ef_eqm (h0 : 0 < β) (h1 : β < 1) {F R : ℝ} (hF : 0 < F) (hR : 0 < R)
    (hβR : β * R ≤ 1) (hcr : 0 < 1 - F - F / R)
    (heq : U.du (1 - F - F / R) = β * R * U.du (F + F / R)) :
    Optimal U β yo (fun _ => R) (fun _ => -(F / R)) (-F) (per2 (1 - F - F / R) (F + F / R))
        (per2 (F / R) (-(F / R))) ∧
      Optimal U β ye (fun _ => R) (fun _ => -(F / R)) F (per2 (F + F / R) (1 - F - F / R))
        (per2 (-(F / R)) (F / R)) := by
  have hFR : 0 < F / R := div_pos hF hR
  have hcp : 0 < F + F / R := by linarith
  have hu := U.du_pos _ hcr
  have hu' := U.du_pos _ hcp
  have hRF : R * (F / R) = F := by field_simp
  have e0 : β * R * U.du (F + F / R) = U.du (1 - F - F / R) := heq.symm
  have e1 : β * R * U.du (1 - F - F / R) ≤ U.du (F + F / R) := by
    rw [heq]
    have : β * R * (β * R) ≤ 1 := by nlinarith [mul_pos h0 hR]
    nlinarith [mul_pos h0 hR]
  constructor
  · unfold yo
    exact per2_optimal U h0.le h1 hcr hcp (by linarith) le_rfl (by ring)
      (by rw [mul_neg, hRF]; ring) (by rw [hRF]; ring) e0.le (fun _ => e0) e1
      (fun h => absurd h (lt_irrefl _))
  · unfold ye
    exact per2_optimal U h0.le h1 hcp hcr le_rfl (by linarith) (by ring)
      (by rw [hRF]; ring) (by rw [mul_neg, hRF]; ring) e1 (fun h => absurd h (lt_irrefl _))
      e0.le (fun _ => e0)

/-- LS, Exercise 28.9(f), p. 1205: for `(1 - c₀)/2 ≤ F ≤ 1/(2(1 + β))` there is a stationary
equilibrium without valued currency whose real interest rate `R ∈ [1, β⁻¹]` solves
`u'(1 - F - F/R) = βRu'(F + F/R)`, with `R ∈ (1, β⁻¹)` when `F` is strictly inside the interval.
(The printed upper end `β/(1 + β)` does not match the printed limit `b_t ≥ -F/R`; under it the
rate reaches `β⁻¹` at `F = 1/(2(1 + β))`.) -/
theorem exercise_28_9_f (h0 : 0 < β) (h1 : β < 1) {c₀ F : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hlo : 1 - c₀ ≤ 2 * F) (hhi : F * (2 * (1 + β)) ≤ 1) :
    ∃ R, 1 ≤ R ∧ R ≤ β⁻¹ ∧ U.du (1 - F - F / R) = β * R * U.du (F + F / R) ∧
      (1 - c₀ < 2 * F → F * (2 * (1 + β)) < 1 → 1 < R ∧ R < β⁻¹) := by
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hF : 0 < F := by linarith
  have hhalf := U.root_gt_half h1 hc0 hc1 hc
  have hbi : 1 ≤ β⁻¹ := (one_le_inv₀ h0).2 h1.le
  have h2F : 2 * F < 1 := by nlinarith [mul_pos hF h0]
  set h : ℝ → ℝ := fun R => U.du (1 - F - F / R) - β * R * U.du (F + F / R) with hh
  have hpos : ∀ R, 1 ≤ R → 0 < 1 - F - F / R := by
    intro R hR
    have : F / R ≤ F := div_le_self hF.le hR
    nlinarith
  have hcont : ContinuousOn h (Set.Icc 1 β⁻¹) := by
    have hR0 : ∀ R ∈ Set.Icc (1 : ℝ) β⁻¹, R ≠ 0 := fun R hR => by linarith [hR.1]
    have c1 : ContinuousOn (fun R : ℝ => U.du (1 - F - F / R)) (Set.Icc 1 β⁻¹) :=
      U.du_cont.comp (continuousOn_const.sub (continuousOn_const.div continuousOn_id hR0))
        fun R hR => Set.mem_Ioi.2 (hpos R hR.1)
    have hm2 : Set.MapsTo (fun R : ℝ => F + F / R) (Set.Icc 1 β⁻¹) (Set.Ioi 0) := by
      intro R hR
      have := div_pos hF (by linarith [hR.1] : (0 : ℝ) < R)
      exact Set.mem_Ioi.2 (by simp only; linarith)
    have c2 : ContinuousOn (fun R : ℝ => U.du (F + F / R)) (Set.Icc 1 β⁻¹) :=
      U.du_cont.comp (continuousOn_const.add (continuousOn_const.div continuousOn_id hR0)) hm2
    exact c1.sub ((continuousOn_const.mul continuousOn_id).mul c2)
  have h1v : 0 ≤ h 1 := by
    simp only [hh, div_one, mul_one]
    have a1 : U.du c₀ ≤ U.du (1 - F - F) := U.du_le (by linarith) (by linarith)
    have a2 : U.du (F + F) ≤ U.du (1 - c₀) := U.du_le (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left a2 h0.le
    linarith
  have hβv : h β⁻¹ ≤ 0 := by
    simp only [hh, div_inv_eq_mul, mul_inv_cancel₀ h0.ne']
    have : F + F * β ≤ 1 - F - F * β := by nlinarith
    have := U.du_le (by positivity) this
    simp only [one_mul]
    linarith
  obtain ⟨R, hR, hRe⟩ := intermediate_value_Icc' hbi hcont ⟨hβv, h1v⟩
  refine ⟨R, hR.1, hR.2, by simp only [hh] at hRe; linarith, fun hl hh' => ⟨?_, ?_⟩⟩
  · rcases hR.1.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      rw [← h'] at hRe
      simp only [hh, div_one, mul_one] at hRe
      have a1 : U.du c₀ < U.du (1 - F - F) := U.du_lt (by linarith) (by linarith)
      have a2 : U.du (F + F) < U.du (1 - c₀) := U.du_lt (by linarith) (by linarith)
      have := mul_lt_mul_of_pos_left a2 h0
      linarith
  · rcases hR.2.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      rw [h'] at hRe
      simp only [hh, div_inv_eq_mul, mul_inv_cancel₀ h0.ne', one_mul] at hRe
      have : F + F * β < 1 - F - F * β := by nlinarith
      have := U.du_lt (by positivity) this
      linarith

/-- LS, Exercise 28.9(e), p. 1205: once `F ≥ 1/(2(1 + β))` the borrowing limit is slack: the
stationary equilibrium without valued currency has `R = β⁻¹` and the Pareto-optimal allocation
`(1/2, 1/2)`, with loans `β/(2(1 + β))` (initial claims at their stationary values). For the
printed `F = β/(1 + β)` this applies when `β ≥ 1/2`. -/
theorem exercise_28_9_e (h0 : 0 < β) (h1 : β < 1) {F : ℝ} (hF : 1 ≤ F * (2 * (1 + β))) :
    Optimal U β yo (fun _ => β⁻¹) (fun _ => -(β * F)) (-(1 / (2 * (1 + β)))) (fun _ => 1 / 2)
        (per2 (β / (2 * (1 + β))) (-(β / (2 * (1 + β))))) ∧
      Optimal U β ye (fun _ => β⁻¹) (fun _ => -(β * F)) (1 / (2 * (1 + β))) (fun _ => 1 / 2)
        (per2 (-(β / (2 * (1 + β)))) (β / (2 * (1 + β)))) := by
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hX : β / (2 * (1 + β)) ≤ β * F := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hc : (fun _ : ℕ => (1 : ℝ) / 2) = per2 (1 / 2) (1 / 2) := by
    funext t; unfold per2; split_ifs <;> rfl
  have e : β * β⁻¹ * U.du (1 / 2) = U.du (1 / 2) := by rw [mul_inv_cancel₀ h0.ne', one_mul]
  have k1 : β⁻¹ * (β / (2 * (1 + β))) = 1 / (2 * (1 + β)) := by field_simp
  have hX0 : 0 ≤ β / (2 * (1 + β)) := by positivity
  have hFp : 0 < F := by
    by_contra h
    have := not_lt.1 h
    nlinarith
  have hβF : 0 ≤ β * F := by positivity
  rw [hc]
  constructor
  · unfold yo
    exact per2_optimal U h0.le h1 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (by field_simp; ring) (by rw [mul_neg, k1]; field_simp; ring) (by rw [k1]; field_simp; ring)
      e.le (fun _ => e) e.le (fun _ => e)
  · unfold ye
    exact per2_optimal U h0.le h1 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (by field_simp; ring) (by rw [k1]; field_simp; ring) (by rw [mul_neg, k1]; field_simp; ring)
      e.le (fun _ => e) e.le (fun _ => e)

/-- LS, Exercise 28.9(e), p. 1205: the printed value `F = β/(1 + β)` is the even agents' borrowing
in the Arrow-Debreu loan equilibrium (Exercise 28.2), but that loan violates the printed limit
`b_t ≥ -F/R` at `R = β⁻¹`: it requires repaying `R · β/(1 + β) = 1/(1 + β) > F`. -/
theorem exercise_28_9_e_printed (h0 : 0 < β) (h1 : β < 1) :
    β⁻¹ * (β / (1 + β)) = 1 / (1 + β) ∧ β / (1 + β) < 1 / (1 + β) := by
  have hb : (0 : ℝ) < 1 + β := by linarith
  refine ⟨by field_simp, div_lt_div_of_pos_right h1 hb⟩

/-- The aggregate (money plus bonds) plan of an odd agent in the inside-money economy with `R = 1`
and borrowing limit `F`: hold `1 - c₀ - F` at even dates, `-F` at odd dates. -/
theorem inside_odd_single (h0 : 0 < β) (h1 : β < 1) {c₀ F : ℝ} (hc0 : 0 < c₀)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hF0 : 0 < F) (hF : 2 * F ≤ 1 - c₀) :
    Optimal U β yo (fun _ => 1) (fun _ => -F) (-F) (per2 c₀ (1 - c₀))
      (per2 (1 - c₀ - F) (-F)) := by
  have hc1' : 0 < 1 - c₀ := by linarith
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  have e0 : β * 1 * U.du (1 - c₀) = U.du c₀ := by rw [hc]; ring
  have e1 : β * 1 * U.du c₀ ≤ U.du (1 - c₀) := by nlinarith
  unfold yo
  exact per2_optimal U h0.le h1 hc0 hc1' (by linarith) le_rfl (by ring) (by ring) (by ring)
    e0.le (fun _ => e0) e1 (fun h => absurd h (lt_irrefl _))

/-- The aggregate plan of an even agent in the inside-money economy. -/
theorem inside_even_single (h0 : 0 < β) (h1 : β < 1) {c₀ F : ℝ} (hc0 : 0 < c₀)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hF0 : 0 < F) (hF : 2 * F ≤ 1 - c₀) :
    Optimal U β ye (fun _ => 1) (fun _ => -F) (1 - c₀ - F) (per2 (1 - c₀) c₀)
      (per2 (-F) (1 - c₀ - F)) := by
  have hc1' : 0 < 1 - c₀ := by linarith
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  have e0 : β * 1 * U.du (1 - c₀) = U.du c₀ := by rw [hc]; ring
  have e1 : β * 1 * U.du c₀ ≤ U.du (1 - c₀) := by nlinarith
  unfold ye
  exact per2_optimal U h0.le h1 hc1' hc0 le_rfl (by linarith) (by ring) (by ring) (by ring) e1
    (fun h => absurd h (lt_irrefl _)) e0.le (fun _ => e0)

/-- LS, Exercise 28.10, p. 1205-1206: with no initial debts and currency `M/N` held by the even
agents, and the tail from `t = 1` of Exercise 28.9(c) (`R_t = 1`, real balances
`x = 1 - c₀ - 2F`), the time-0 return `r = p₀/p₁` on currency and loans solves
`u'(1 - (x + F)/r) = βru'(1 - c₀)`; it lies in `(x + F, 1)`, so `p₀ = rp < p`, and the odd agents
consume `c^o_0 = 1 - (x + F)/r > c₀` at `t = 0` while lending `F/r` and buying all the currency.
These plans are optimal for both types (the even agents borrow to the limit `F/r` at `t = 0`). -/
theorem exercise_28_10 (h0 : 0 < β) (h1 : β < 1) {c₀ F : ℝ} (hc0 : 0 < c₀)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hF0 : 0 < F) (hF : 2 * F < 1 - c₀) :
    ∃ r, 1 - c₀ - F < r ∧ r < 1 ∧
      U.du (1 - (1 - c₀ - F) / r) = β * r * U.du (1 - c₀) ∧ c₀ < 1 - (1 - c₀ - F) / r ∧
      Optimal2 U β yo (Function.update (fun _ => 1) 0 r) (Function.update (fun _ => 1) 0 r)
        (fun _ => 0) (Function.update (fun _ => -F) 0 (-F / r)) 0
        (Function.update (per2 c₀ (1 - c₀)) 0 (1 - (1 - c₀ - F) / r))
        (Function.update (per2 (1 - c₀ - 2 * F) 0) 0 ((1 - c₀ - 2 * F) / r))
        (Function.update (per2 F (-F)) 0 (F / r)) ∧
      Optimal2 U β ye (Function.update (fun _ => 1) 0 r) (Function.update (fun _ => 1) 0 r)
        (fun _ => 0) (Function.update (fun _ => -F) 0 (-F / r)) ((1 - c₀ - 2 * F) / r)
        (Function.update (per2 (1 - c₀) c₀) 0 ((1 - c₀ - F) / r))
        (per2 0 (1 - c₀ - 2 * F)) (Function.update (per2 (-F) F) 0 (-F / r)) ∧
      (1 - (1 - c₀ - F) / r) + (1 - c₀ - F) / r = 1 := by
  set X := 1 - c₀ - F with hX
  have hc1' : 0 < 1 - c₀ := by linarith
  have hX0 : 0 < X := by linarith
  have hX1 : X < 1 - c₀ := by linarith
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  have hhalf := U.root_gt_half h1 hc0 (by linarith) hc
  -- the time-0 return
  obtain ⟨z, hz0, hzle, hz⟩ := U.exists_du_gt (by linarith : (0 : ℝ) < 1 - X)
    (β * U.du (1 - c₀))
  have hzc : z < c₀ := by
    rw [← hc] at hz
    by_contra h
    exact absurd (U.du_le hc0 (not_lt.1 h)) (not_le.2 hz)
  set rlo := X / (1 - z) with hrlo
  have hz1 : 0 < 1 - z := by linarith
  have hrlo1 : rlo < 1 := by rw [hrlo, div_lt_one hz1]; linarith
  have hrloX : X < rlo := by
    rw [hrlo, lt_div_iff₀ hz1]; nlinarith
  have hrlo0 : 0 < rlo := by linarith
  set φ : ℝ → ℝ := fun r => U.du (1 - X / r) - β * r * U.du (1 - c₀) with hφ
  have hpos : ∀ r, rlo ≤ r → z ≤ 1 - X / r := by
    intro r hr
    have : X / r ≤ X / rlo := div_le_div_of_nonneg_left hX0.le hrlo0 hr
    have e : X / rlo = 1 - z := by rw [hrlo]; field_simp
    linarith
  have hcont : ContinuousOn φ (Set.Icc rlo 1) := by
    have hr0 : ∀ r ∈ Set.Icc rlo 1, r ≠ 0 := fun r hr => by linarith [hr.1]
    have hm : Set.MapsTo (fun r : ℝ => 1 - X / r) (Set.Icc rlo 1) (Set.Ioi 0) :=
      fun r hr => Set.mem_Ioi.2 (lt_of_lt_of_le hz0 (hpos r hr.1))
    exact (U.du_cont.comp (continuousOn_const.sub (continuousOn_const.div continuousOn_id hr0))
      hm).sub ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
  have hφ1 : φ 1 < 0 := by
    simp only [hφ, div_one, mul_one]
    have : U.du (1 - X) < U.du c₀ := U.du_lt hc0 (by rw [hX]; linarith)
    linarith
  have hφlo : 0 < φ rlo := by
    simp only [hφ]
    have e : 1 - X / rlo = z := by rw [hrlo]; field_simp; ring
    rw [e]
    have : β * rlo * U.du (1 - c₀) < β * U.du (1 - c₀) := by
      have := mul_lt_mul_of_pos_left hrlo1 (mul_pos h0 hu')
      nlinarith
    linarith
  obtain ⟨r, hr, hre⟩ := intermediate_value_Icc' hrlo1.le hcont ⟨hφ1.le, hφlo.le⟩
  have hr1 : r < 1 := by
    rcases hr.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hre; linarith
  have hr0 : 0 < r := by linarith [hr.1]
  have hrX : X < r := lt_of_lt_of_le hrloX hr.1
  have hroot : U.du (1 - X / r) = β * r * U.du (1 - c₀) := by simp only [hφ] at hre; linarith
  have hco0 : 0 < 1 - X / r := lt_of_lt_of_le hz0 (hpos r hr.1)
  have hcgt : c₀ < 1 - X / r := by
    rw [← U.du_lt_iff hco0 hc0, hroot, hc]
    have := mul_lt_mul_of_pos_left hr1 (mul_pos h0 hu')
    nlinarith
  have hrX' : r * (X / r) = X := by field_simp
  have hrF : r * (-F / r) = -F := by field_simp
  -- odd agents
  have e0 : β * 1 * U.du (1 - c₀) = U.du c₀ := by rw [hc]; ring
  have e1 : β * 1 * U.du c₀ ≤ U.du (1 - c₀) := by nlinarith
  have hodd := upd_optimal U h0.le h1 (Y0 := 1) (Y1 := 0) (Rb := 1) (Lb := -F) (w := 0)
    (R0 := r) (L0 := -F / r) (C0 := c₀) (C1 := 1 - c₀) (A0 := X) (A1 := -F)
    (c00 := 1 - X / r) (a00 := X / r) hc0 hc1' hco0 (by linarith : -F ≤ X) le_rfl
    (by rw [div_le_div_iff_of_pos_right hr0]; linarith) (by ring)
    (by rw [hrX', hX]; ring) (by rw [hX]; ring) (by rw [hX]; ring) hroot.symm.le
    (fun _ => hroot.symm) e0.le (fun _ => e0) e1 (fun h => absurd h (lt_irrefl _))
  -- even agents
  have hXr : X / r < 1 - c₀ := by linarith
  have he00 : β * r * U.du c₀ ≤ U.du (X / r) := by
    have a1 : U.du (1 - c₀) < U.du (X / r) := U.du_lt (by positivity) hXr
    have a2 : U.du c₀ < U.du (1 - c₀) := U.du_lt hc1' (by linarith)
    have a3 : β * r < 1 := by nlinarith
    nlinarith
  have heven := upd_optimal U h0.le h1 (Y0 := 0) (Y1 := 1) (Rb := 1) (Lb := -F)
    (w := (1 - c₀ - 2 * F) / r) (R0 := r) (L0 := -F / r) (C0 := 1 - c₀) (C1 := c₀)
    (A0 := -F) (A1 := X) (c00 := X / r) (a00 := -F / r) hc1' hc0 (by positivity : 0 < X / r)
    le_rfl (by linarith : -F ≤ X) le_rfl (by rw [hX]; field_simp; ring)
    (by rw [hrF, hX]; ring) (by rw [hX]; ring) (by rw [hX]; ring) he00
    (fun h => absurd h (lt_irrefl _)) e1 (fun h => absurd h (lt_irrefl _)) e0.le (fun _ => e0)
  refine ⟨r, hrX, hr1, hroot, hcgt, ?_, ?_, by ring⟩
  · refine split_optimal2 U ?_ (fun t => ?_) (fun t => ?_)
    · have e : (fun t => Function.update (per2 (1 - c₀ - 2 * F) 0) 0 ((1 - c₀ - 2 * F) / r) t +
          Function.update (per2 F (-F)) 0 (F / r) t) =
          Function.update (per2 X (-F)) 0 (X / r) := by
        funext t; rcases t with _ | t
        · simp only [Function.update_self]; rw [hX]; field_simp; ring
        · simp only [Function.update_of_ne (show t + 1 ≠ 0 by omega)]
          unfold per2; split_ifs <;> ring
      rw [e]; unfold yo; exact hodd
    · rcases t with _ | t
      · simp only [Function.update_self]; exact div_nonneg (by linarith) hr0.le
      · simp only [Function.update_of_ne (show t + 1 ≠ 0 by omega)]
        unfold per2; split_ifs <;> linarith
    · rcases t with _ | t
      · simp only [Function.update_self]
        rw [div_le_div_iff_of_pos_right hr0]; linarith
      · simp only [Function.update_of_ne (show t + 1 ≠ 0 by omega)]
        unfold per2; split_ifs <;> linarith
  · refine split_optimal2 U ?_ (fun t => ?_) (fun t => ?_)
    · have e : (fun t => per2 0 (1 - c₀ - 2 * F) t +
          Function.update (per2 (-F) F) 0 (-F / r) t) =
          Function.update (per2 (-F) X) 0 (-F / r) := by
        funext t; rcases t with _ | t
        · simp only [Function.update_self, per2_zero, zero_add]
        · simp only [Function.update_of_ne (show t + 1 ≠ 0 by omega)]
          unfold per2; split_ifs <;> ring
      rw [e]; unfold ye; exact heven
    · unfold per2; split_ifs <;> linarith
    · rcases t with _ | t
      · simp only [Function.update_self, le_refl]
      · simp only [Function.update_of_ne (show t + 1 ≠ 0 by omega)]
        unfold per2; split_ifs <;> linarith

/-- LS, Exercise 28.11(a)-(b), p. 1206 (with the corrected initial debts of Exercise 28.9): when
the government issues `M̄ - M = pΔ` to buy `Δ ∈ (0, F)` of the even agents' IOUs and then keeps
the currency stock constant (net interest is zero at `R = 1`), the allocation (28.4.3) with the
constant price level `p = M/(N(1 - c₀ - 2F))` is an equilibrium: the odd agents hold currency
`x + Δ` and lend `F - Δ`, and the bond market clears with the government's `Δ`. The price level
does not depend on `Δ`. -/
theorem exercise_28_11 (h0 : 0 < β) (h1 : β < 1) {c₀ F Δ MN : ℝ} (hc0 : 0 < c₀)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hF0 : 0 < F) (hF : 2 * F < 1 - c₀) (hΔ0 : 0 < Δ)
    (hΔ : Δ < F) (hMN : 0 < MN) :
    Optimal2 U β yo (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => -F) (-F)
        (per2 c₀ (1 - c₀)) (per2 (1 - c₀ - 2 * F + Δ) 0) (per2 (F - Δ) (-F)) ∧
      Optimal2 U β ye (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => -F) (1 - c₀ - F)
        (per2 (1 - c₀) c₀) (per2 0 (1 - c₀ - 2 * F + Δ)) (per2 (-F) (F - Δ)) ∧
      (∀ t, per2 (F - Δ) (-F) t + per2 (-F) (F - Δ) t + Δ = 0) ∧
      (MN + MN / (1 - c₀ - 2 * F) * Δ) / (MN / (1 - c₀ - 2 * F)) = 1 - c₀ - 2 * F + Δ ∧
      (MN + MN / (1 - c₀ - 2 * F) * Δ - MN) / (MN / (1 - c₀ - 2 * F)) = Δ := by
  have hx : 0 < 1 - c₀ - 2 * F := by linarith
  have hodd := inside_odd_single U h0 h1 hc0 hc hF0 hF.le
  have heven := inside_even_single U h0 h1 hc0 hc hF0 hF.le
  have hp : 0 < MN / (1 - c₀ - 2 * F) := div_pos hMN hx
  refine ⟨split_optimal2 U ?_ (fun t => by unfold per2; split_ifs <;> linarith)
    (fun t => by unfold per2; split_ifs <;> linarith),
    split_optimal2 U ?_ (fun t => by unfold per2; split_ifs <;> linarith)
    (fun t => by unfold per2; split_ifs <;> linarith),
    fun t => by unfold per2; split_ifs <;> ring, by field_simp, by field_simp; ring⟩
  · have e : (fun t => per2 (1 - c₀ - 2 * F + Δ) 0 t + per2 (F - Δ) (-F) t) =
        per2 (1 - c₀ - F) (-F) := by
      funext t; unfold per2; split_ifs <;> ring
    rw [e]; exact hodd
  · have e : (fun t => per2 0 (1 - c₀ - 2 * F + Δ) t + per2 (-F) (F - Δ) t) =
        per2 (-F) (1 - c₀ - F) := by
      funext t; unfold per2; split_ifs <;> ring
    rw [e]; exact heven

/-- LS, Exercise 28.11(c), p. 1206: the quantity theory fails: a larger open-market purchase `Δ`
raises the currency stock `M̄ = M + pΔ` while leaving the price level `p` unchanged, so `p/M̄` is
not constant across economies. -/
theorem exercise_28_11_quantity_theory_fails {c₀ F Δ₁ Δ₂ MN : ℝ} (hMN : 0 < MN)
    (hx : 2 * F < 1 - c₀) (hΔ : 0 ≤ Δ₁) (h12 : Δ₁ < Δ₂) :
    MN + MN / (1 - c₀ - 2 * F) * Δ₁ < MN + MN / (1 - c₀ - 2 * F) * Δ₂ ∧
      MN / (1 - c₀ - 2 * F) / (MN + MN / (1 - c₀ - 2 * F) * Δ₁) ≠
        MN / (1 - c₀ - 2 * F) / (MN + MN / (1 - c₀ - 2 * F) * Δ₂) := by
  have hp : 0 < MN / (1 - c₀ - 2 * F) := div_pos hMN (by linarith)
  have hlt : MN + MN / (1 - c₀ - 2 * F) * Δ₁ < MN + MN / (1 - c₀ - 2 * F) * Δ₂ := by
    have := mul_lt_mul_of_pos_left h12 hp; linarith
  have h1 : 0 < MN + MN / (1 - c₀ - 2 * F) * Δ₁ := by positivity
  refine ⟨hlt, fun heq => ?_⟩
  rw [div_eq_div_iff h1.ne' (by linarith)] at heq
  have := mul_lt_mul_of_pos_left hlt hp
  linarith

end LS.CreditCurrency
