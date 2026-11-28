/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCreditCurrency.CompleteMarkets

/-!
# A monetary economy and Townsend's turnpike

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §28.4-28.5,
pp. 1177-1181.

Loan markets are shut and the even agents start with `M/N` units of fiat currency.

* `per2_optimal`: the workhorse verification theorem. A period-two plan with constant return
  `R̄` and constant asset bound `L̄` that meets its budgets and the period-two Euler conditions
  is optimal (from `hh_optimal_of_euler`; the transversality condition holds because the plan is
  bounded).
* `eq_28_4_4`: (28.4.4) `u'(c₀) = βu'(1 - c₀)` has a unique root, and `c₀ ∈ (.5, 1)`;
  `eq_28_4_5`: the price level `p = M/(N(1 - c₀))`.
* `definition_3_equilibrium`: the stationary allocation (28.4.3) with constant price level
  (28.4.5) and money passed from the agent without goods to the agent with goods is a
  competitive equilibrium in the sense of **Definition 3**. Conversely
  (`definition_3_necessary`), any equilibrium of the form (28.4.3) with a constant price level in
  which odd agents hold money at `t = 0` has `c₀` solving (28.4.4), the price level (28.4.5),
  and the even agents holding no money at `t = 0`.
* `fig_28_4_1_slopes`: the slopes `-1` and `-1/β²` of the indifference curves in Figure 28.4.1.
* `periodic_dominated`, `monetary_not_pareto`: the monetary allocation is not Pareto optimal;
  the constant allocation `x = (c₀ + β(1 - c₀))/(1 + β)` makes both types strictly better off.
* §28.5: along Townsend's turnpike, the endowment of an east- or west-heading agent is the
  odd or even sequence (`turnpike_endowment_east`, `turnpike_endowment_west`), and agents who
  meet once never meet again (`turnpike_never_meet_again`), so no IOU between them can be
  collected.
-/

open Filter Topology

namespace LS.CreditCurrency

variable (U : Utility) {β : ℝ}

/-- A period-two plan with constant return `R̄` and constant lower bound `L̄` that meets the
budgets with equality and the period-two Euler conditions with complementary slackness is
optimal. -/
theorem per2_optimal (h0 : 0 ≤ β) (h1 : β < 1) {Y0 Y1 C0 C1 A0 A1 Rb Lb w : ℝ}
    (hC0 : 0 < C0) (hC1 : 0 < C1) (hA0 : Lb ≤ A0) (hA1 : Lb ≤ A1)
    (hw : C0 + A0 = Y0 + w) (hb0 : C0 + A0 = Y0 + Rb * A1) (hb1 : C1 + A1 = Y1 + Rb * A0)
    (he0 : β * Rb * U.du C1 ≤ U.du C0) (hs0 : Lb < A0 → β * Rb * U.du C1 = U.du C0)
    (he1 : β * Rb * U.du C0 ≤ U.du C1) (hs1 : Lb < A1 → β * Rb * U.du C0 = U.du C1) :
    Optimal U β (per2 Y0 Y1) (fun _ => Rb) (fun _ => Lb) w (per2 C0 C1) (per2 A0 A1) := by
  have hpos : ∀ t, 0 < per2 C0 C1 t := fun t => by unfold per2; split_ifs <;> assumption
  have hL : ∀ t, Lb ≤ per2 A0 A1 t := fun t => by unfold per2; split_ifs <;> assumption
  have hstep : ∀ t, per2 C0 C1 (t + 1) + per2 A0 A1 (t + 1) =
      per2 Y0 Y1 (t + 1) + Rb * per2 A0 A1 t := by
    intro t
    simp only [per2_succ]
    unfold per2
    split_ifs <;> linarith
  have hf : Feasible (per2 Y0 Y1) (fun _ => Rb) (fun _ => Lb) w (per2 C0 C1) (per2 A0 A1) :=
    ⟨hpos, hL, by simp only [per2_zero]; linarith, fun t => (hstep t).le⟩
  refine hh_optimal_of_euler U h0 hf (by simp only [per2_zero]; linarith) hstep
    (fun t => ?_) (fun t => ?_) ?_ (hasSum_disc_per2 U h0 h1 C0 C1).summable
  · simp only [per2_succ]; unfold per2; split_ifs <;> assumption
  · simp only [per2_succ]; unfold per2; split_ifs <;> assumption
  · refine tvc_of_bounded h0 h1 (K := |U.du C0 * (A0 - Lb)| + |U.du C1 * (A1 - Lb)|)
      fun t => ?_
    unfold per2
    split_ifs
    · linarith [abs_nonneg (U.du C1 * (A1 - Lb))]
    · linarith [abs_nonneg (U.du C0 * (A0 - Lb))]

/-- LS, (28.4.4), p. 1178: `β - u'(c₀)/u'(1 - c₀) = 0` has exactly one root in `(0, 1)`, and
"because `β < 1`, it follows that `c₀ ∈ (.5, 1)`". -/
theorem eq_28_4_4 (h0 : 0 < β) (h1 : β < 1) :
    ∃ c₀, (1 / 2 < c₀ ∧ c₀ < 1 ∧ β - U.du c₀ / U.du (1 - c₀) = 0) ∧
      ∀ c, 0 < c → c < 1 → β - U.du c / U.du (1 - c) = 0 → c = c₀ := by
  obtain ⟨c₀, hc0, hc1, hc⟩ := U.exists_root (κ := β) h0 one_pos
  have hd : ∀ c, c < 1 → 0 < U.du (1 - c) := fun c hc => U.du_pos _ (by linarith)
  have key : ∀ c, c < 1 → (β - U.du c / U.du (1 - c) = 0 ↔ U.du c = β * U.du (1 - c)) := by
    intro c hc
    have := (hd c hc).ne'
    constructor <;> intro h
    · field_simp at h; linarith
    · rw [h]; field_simp; ring
  refine ⟨c₀, ⟨by linarith [U.root_gt_half h1 hc0 hc1 hc], hc1, (key c₀ hc1).2 hc⟩,
    fun c hc0' hc1' h => U.root_unique h0 hc0' hc1' hc0 hc1 ((key c hc1').1 h) hc⟩

/-- LS, (28.4.5), p. 1178: the odd agent's time-0 budget `pc₀ + M/N = p` gives
`p = M/(N(1 - c₀))`. -/
theorem eq_28_4_5 {p c₀ MN : ℝ} (hc : c₀ < 1) (h : p * c₀ + MN = p * 1) : p = MN / (1 - c₀) := by
  have : 1 - c₀ ≠ 0 := by linarith
  field_simp
  linarith

/-- LS, Definition 3, p. 1178: a competitive equilibrium of the monetary economy: positive
(finite) price levels, optimal plans for both types given initial money holdings, and market
clearing for goods and money (`MN = M/N`). -/
def Definition3 (U : Utility) (β MN : ℝ) (p co ce mo me : ℕ → ℝ) (moi mei : ℝ) : Prop :=
  (∀ t, 0 < p t) ∧ NominalOptimal U β p yo (fun _ => 0) 1 moi co mo ∧
    NominalOptimal U β p ye (fun _ => 0) 1 mei ce me ∧ (∀ t, co t + ce t = 1) ∧
    (∀ t, mo t + me t = MN) ∧ moi + mei = MN

/-- Real income of a household receiving no transfers. -/
theorem real_income_zero (p y : ℕ → ℝ) : (fun t => y t + (fun _ => (0 : ℝ)) t / p t) = y := by
  funext t; simp

/-- The real return on money at a constant price level is one. -/
theorem real_return_const {p : ℝ} (hp : 0 < p) :
    (fun t : ℕ => (1 : ℝ) * (fun _ => p) t / (fun _ => p) (t + 1)) = fun _ => 1 := by
  funext t; field_simp

/-- LS, (28.4.3)-(28.4.5), p. 1178: the stationary allocation
`c^o = (c₀, 1 - c₀, ...)`, `c^e = (1 - c₀, c₀, ...)` with `c₀` the root of (28.4.4), the constant
price level `p = M/(N(1 - c₀))` and money held by whoever has just received goods is a
competitive equilibrium (Definition 3). -/
theorem definition_3_equilibrium (h0 : 0 < β) (h1 : β < 1) {c₀ MN : ℝ} (hc0 : 0 < c₀)
    (hc1 : c₀ < 1) (hc : U.du c₀ = β * U.du (1 - c₀)) (hMN : 0 < MN) :
    Definition3 U β MN (fun _ => MN / (1 - c₀)) (per2 c₀ (1 - c₀)) (per2 (1 - c₀) c₀)
      (per2 MN 0) (per2 0 MN) 0 MN := by
  have hc1' : 0 < 1 - c₀ := by linarith
  have hp : 0 < MN / (1 - c₀) := div_pos hMN hc1'
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  have hβ2 : β * (β * U.du (1 - c₀)) ≤ U.du (1 - c₀) := by nlinarith
  refine ⟨fun _ => hp, ?_, ?_, fun t => ?_, fun t => ?_, by ring⟩
  · rw [nominalOptimal_iff U (fun _ => hp), real_income_zero, real_return_const hp]
    have : (fun t => per2 MN 0 t / (MN / (1 - c₀))) = per2 (1 - c₀) 0 := by
      funext t; unfold per2; split_ifs
      · field_simp
      · simp
    rw [this, show (1 : ℝ) * 0 / (MN / (1 - c₀)) = 0 by ring]
    exact per2_optimal U h0.le h1 hc0 hc1' hc1'.le le_rfl (by ring) (by ring) (by ring)
      (by nlinarith) (fun _ => by linarith) (by nlinarith) (fun h => absurd h (lt_irrefl 0))
  · rw [nominalOptimal_iff U (fun _ => hp), real_income_zero, real_return_const hp]
    have : (fun t => per2 0 MN t / (MN / (1 - c₀))) = per2 0 (1 - c₀) := by
      funext t; unfold per2; split_ifs
      · simp
      · field_simp
    rw [this, show (1 : ℝ) * MN / (MN / (1 - c₀)) = 1 - c₀ by field_simp]
    exact per2_optimal U h0.le h1 hc1' hc0 le_rfl hc1'.le (by ring) (by ring) (by ring)
      (by nlinarith) (fun h => absurd h (lt_irrefl 0)) (by nlinarith) (fun _ => by linarith)
  · unfold per2; split_ifs <;> ring
  · unfold per2; split_ifs <;> ring

/-- LS, (28.4.3)-(28.4.5), p. 1178 (necessity): in any competitive equilibrium of the form
(28.4.3) with a constant price level `p` in which the odd agents hold money at `t = 0`, `c₀`
solves (28.4.4), the even agents hold no money at `t = 0`, and `p = M/(N(1 - c₀))`. -/
theorem definition_3_necessary (h0 : 0 < β) (h1 : β < 1) {c₀ MN p : ℝ} {mo me : ℕ → ℝ}
    (hE : Definition3 U β MN (fun _ => p) (per2 c₀ (1 - c₀)) (per2 (1 - c₀) c₀) mo me 0 MN)
    (hmo : 0 < mo 0) :
    U.du c₀ = β * U.du (1 - c₀) ∧ me 0 = 0 ∧ p = MN / (1 - c₀) := by
  obtain ⟨hp, ho, he, -, hm, -⟩ := hE
  have hp0 := hp 0
  have ho' := (nominalOptimal_iff U hp).1 ho
  have he' := (nominalOptimal_iff U hp).1 he
  have hc0 : 0 < c₀ := by simpa using ho.1.1 0
  have hc1 : 0 < 1 - c₀ := by simpa using he.1.1 0
  have eo := hh_euler_eq_of_optimal U h0 ho' 0 (by simpa using div_pos hmo hp0)
  have hR : (1 : ℝ) * p / p = 1 := by field_simp
  simp only [hR, mul_one, per2_zero, zero_add, per2_succ] at eo
  have euler : U.du c₀ = β * U.du (1 - c₀) := eo.symm
  have hme : me 0 = 0 := by
    rcases (he.1.2.1 0).lt_or_eq with h | h
    · have ee := hh_euler_eq_of_optimal U h0 he' 0 (by simpa using div_pos h hp0)
      simp only [hR, mul_one, per2_zero, zero_add, per2_succ] at ee
      have hu' := U.du_pos (1 - c₀) hc1
      have hb : β * β < 1 := by nlinarith
      rw [euler] at ee
      nlinarith [mul_pos (sub_pos.2 hb) hu']
    · exact h.symm
  refine ⟨euler, hme, ?_⟩
  have b1 := ho.1.2.2.1
  have b2 := he.1.2.2.1
  have hmo0 : mo 0 = MN := by linarith [hm 0]
  simp only [per2_zero, yo, ye, mul_zero, mul_one, add_zero, zero_add] at b1 b2
  rw [hme] at b2
  have : p * (1 - c₀) = MN := by linarith
  have hne : 1 - c₀ ≠ 0 := hc1.ne'
  field_simp
  linarith

/-- LS, Figure 28.4.1, p. 1179: at the stationary equilibrium the indifference curve through `X`
has slope `-u'(c₀)/(βu'(1 - c₀)) = -1`, and through `Y` slope `-u'(1 - c₀)/(βu'(c₀)) = -1/β²`. -/
theorem fig_28_4_1_slopes (h0 : 0 < β) {c₀ : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β * U.du (1 - c₀)) :
    -U.du c₀ / (β * U.du (1 - c₀)) = -1 ∧ -U.du (1 - c₀) / (β * U.du c₀) = -1 / β ^ 2 := by
  have hu := (U.du_pos _ (by linarith : (0 : ℝ) < 1 - c₀)).ne'
  have := (U.du_pos _ hc0).ne'
  constructor
  · rw [hc]; field_simp
  · rw [hc]; field_simp

/-- A period-two profile `(A, B, A, B, ...)` with `A ≠ B` is strictly worse than the constant
`(A + βB)/(1 + β)`: `(u(A) + βu(B))/(1 - β²) < u((A + βB)/(1 + β))/(1 - β)`. -/
theorem periodic_dominated (h0 : 0 < β) (h1 : β < 1) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAB : A ≠ B) : (U.u A + β * U.u B) / (1 - β ^ 2) < U.u ((A + β * B) / (1 + β)) / (1 - β) := by
  have hj := U.jensen_two h0 hA hB hAB
  have hb1 : 0 < 1 - β := by linarith
  have hb2 : 1 - β ^ 2 = (1 - β) * (1 + β) := by ring
  rw [hb2, div_lt_div_iff₀ (by positivity) hb1]
  nlinarith

/-- LS, p. 1178: "this equilibrium allocation is not Pareto optimal": the constant allocation
`x = (c₀ + β(1 - c₀))/(1 + β)` for odd agents and `1 - x` for even agents is feasible and gives
both types strictly higher utility than the stationary monetary allocation. -/
theorem monetary_not_pareto (h0 : 0 < β) (h1 : β < 1) {c₀ : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β * U.du (1 - c₀)) :
    (U.u c₀ + β * U.u (1 - c₀)) / (1 - β ^ 2) <
        U.u ((c₀ + β * (1 - c₀)) / (1 + β)) / (1 - β) ∧
      (U.u (1 - c₀) + β * U.u c₀) / (1 - β ^ 2) <
        U.u (1 - (c₀ + β * (1 - c₀)) / (1 + β)) / (1 - β) := by
  have hhalf := U.root_gt_half h1 hc0 hc1 hc
  have hne : c₀ ≠ 1 - c₀ := by intro h; linarith
  have e : 1 - (c₀ + β * (1 - c₀)) / (1 + β) = ((1 - c₀) + β * c₀) / (1 + β) := by
    field_simp; ring
  refine ⟨periodic_dominated U h0 h1 hc0 (by linarith) hne, ?_⟩
  rw [e]
  exact periodic_dominated U h0 h1 (by linarith) hc0 (Ne.symm hne)

/-- The endowment of a good at trading post `n`: one unit at even posts for east-heading agents
(LS, §28.5, p. 1180). -/
noncomputable def eastEndowment (n : ℤ) : ℝ := if Even n then 1 else 0

/-- One unit at odd posts for west-heading agents (LS, §28.5, p. 1180). -/
noncomputable def westEndowment (n : ℤ) : ℝ := if Even n then 0 else 1

/-- LS, §28.5, pp. 1180-1181: an east-heading agent who starts at an even post (type `o`) is at
post `n₀ + t` at `t` and receives the odd agents' endowment `1, 0, 1, 0, ...`; one who starts at
an odd post (type `e`) receives `0, 1, 0, 1, ...`. -/
theorem turnpike_endowment_east (n₀ : ℤ) (t : ℕ) :
    eastEndowment (n₀ + t) = if Even n₀ then yo t else ye t := by
  unfold eastEndowment yo ye per2
  rcases Int.even_or_odd n₀ with h | h <;> rcases Nat.even_or_odd t with ht | ht
  · simp [h, ht, h.add (Int.even_coe_nat t |>.2 ht)]
  · have : ¬ Even (n₀ + t) := Int.not_even_iff_odd.2 (h.add_odd (by exact_mod_cast ht))
    simp [h, Nat.not_even_iff_odd.2 ht, this]
  · have : ¬ Even (n₀ + t) := Int.not_even_iff_odd.2 (h.add_even (by exact_mod_cast ht))
    simp [Int.not_even_iff_odd.2 h, ht, this]
  · have : Even (n₀ + t) := h.add_odd (by exact_mod_cast ht)
    simp [Int.not_even_iff_odd.2 h, Nat.not_even_iff_odd.2 ht, this]

/-- LS, §28.5, pp. 1180-1181: a west-heading agent who starts at an odd post (type `o`) is at
post `n₀ - t` at `t` and receives `1, 0, 1, 0, ...`; one who starts at an even post (type `e`)
receives `0, 1, 0, 1, ...`. -/
theorem turnpike_endowment_west (n₀ : ℤ) (t : ℕ) :
    westEndowment (n₀ - t) = if Even n₀ then ye t else yo t := by
  unfold westEndowment yo ye per2
  rcases Int.even_or_odd n₀ with h | h <;> rcases Nat.even_or_odd t with ht | ht
  · simp [h, ht, h.sub (Int.even_coe_nat t |>.2 ht)]
  · have : ¬ Even (n₀ - t) := Int.not_even_iff_odd.2 (h.sub_odd (by exact_mod_cast ht))
    simp [h, Nat.not_even_iff_odd.2 ht, this]
  · have : ¬ Even (n₀ - t) := Int.not_even_iff_odd.2 (h.sub_even (by exact_mod_cast ht))
    simp [Int.not_even_iff_odd.2 h, ht, this]
  · have : Even (n₀ - t) := h.sub_odd (by exact_mod_cast ht)
    simp [Int.not_even_iff_odd.2 h, Nat.not_even_iff_odd.2 ht, this]

/-- LS, §28.5, pp. 1180-1181: an east-heading agent (at `n₁ + t`) and a west-heading agent (at
`n₂ - t`) who share a trading post at date `t` share no trading post at any other date, so an
IOU between them can never be collected. -/
theorem turnpike_never_meet_again {n₁ n₂ : ℤ} {t t' : ℕ} (hmeet : n₁ + t = n₂ - t)
    (hagain : n₁ + t' = n₂ - t') : t' = t := by
  have : (2 : ℤ) * t' = 2 * t := by linarith
  exact_mod_cast (mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) this)

end LS.CreditCurrency
