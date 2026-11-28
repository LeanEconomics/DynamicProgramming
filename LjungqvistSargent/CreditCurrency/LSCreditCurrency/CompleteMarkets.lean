/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCreditCurrency.Household

/-!
# Complete markets: Pareto optima, Arrow-Debreu equilibrium, the Ricardian proposition

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §28.3.1-28.3.3,
pp. 1172-1176.

* **Pareto problem** (§28.3.1): for a weight `θ ∈ (0,1)` the first-order condition (28.3.3)
  `u'(c^o)/u'(1 - c^o) = (1 - θ)/θ` has a unique root `c^o(θ)` (`eq_28_3_3_exists`), every
  allocation meeting it each period is constant at `c^o(θ)` (`eq_28_3_3`), and the constant
  allocation maximises the weighted welfare (28.3.1) subject to (28.3.2)
  (`pareto_weighted_max`, strictly against any other allocation `pareto_weighted_strict`), so
  no feasible allocation Pareto-dominates it (`pareto_optimal_const`).
* **Arrow-Debreu equilibrium** (§28.3.2, Definition 1): the household first-order conditions
  are sufficient (`ad_optimal_of_foc`, strictly `ad_strict`); a constant allocation meeting them
  forces `q_t = q_0 β^t` (`eq_28_3_4`); the budget values `1/(1 - β²)`, `β/(1 - β²)` and
  `c/(1 - β)` give (28.3.5) (`eq_28_3_5`); `definition_1_equilibrium` verifies the equilibrium,
  the household optimum is unique (`ad_unique`), and the equilibrium allocation is Pareto optimal
  (`ad_pareto_optimal`).
* **Ricardian proposition** (§28.3.3, Definition 2): with lump-sum taxes the equilibrium
  allocation is `c^i = c^i_0 - τ^i(1 - β)` (`ricardian_allocation`), and the equilibrium is
  invariant to any retiming of taxes that keeps each agent's present value
  (`ricardian_proposition`).

Departure: the book writes the resource constraint of Definition 2 as `N(c^o + c^e) + G = N`
while the government budget sums taxes over the two types without `N`; the two are consistent
only with `G` measured per pair of households, which is the normalisation used here.
-/

open Filter Topology

namespace LS.CreditCurrency

variable (U : Utility) {β : ℝ}

/-- A feasible allocation for the Pareto problem (28.3.2): positive consumptions adding to at
most one (LS, p. 1173). -/
def ParetoFeasible (co ce : ℕ → ℝ) : Prop := ∀ t, 0 < co t ∧ 0 < ce t ∧ co t + ce t ≤ 1

/-- The discounted value of a constant consumption stream: `u(c)/(1 - β)`. -/
theorem hasSum_disc_const {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (c : ℝ) :
    HasSum (disc U β fun _ => c) (U.u c / (1 - β)) := hasSum_const h0 h1 _

/-- LS, (28.3.3), p. 1173 (existence): for `θ ∈ (0,1)` the first-order condition
`θu'(c) = (1 - θ)u'(1 - c)` has a root `c^o(θ) ∈ (0,1)`. -/
theorem eq_28_3_3_exists {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ c, 0 < c ∧ c < 1 ∧ θ * U.du c = (1 - θ) * U.du (1 - c) := by
  obtain ⟨c, hc0, hc1, hc⟩ := U.exists_root (κ := (1 - θ) / θ) (div_pos (by linarith) h0) one_pos
  refine ⟨c, hc0, hc1, ?_⟩
  rw [hc]
  field_simp

/-- LS, (28.3.3), p. 1173: an allocation with `c^e_t = 1 - c^o_t` that meets the first-order
condition `θu'(c^o_t) - (1 - θ)u'(c^e_t) = 0` every period is constant, equal to `c^o(θ)`. -/
theorem eq_28_3_3 {θ c : ℝ} (h0 : 0 < θ) (hc0 : 0 < c) (hc1 : c < 1)
    (hc : θ * U.du c = (1 - θ) * U.du (1 - c)) {co : ℕ → ℝ} (hco0 : ∀ t, 0 < co t)
    (hco1 : ∀ t, co t < 1) (hfoc : ∀ t, θ * U.du (co t) - (1 - θ) * U.du (1 - co t) = 0) :
    ∀ t, co t = c := by
  intro t
  have hk : 0 < (1 - θ) / θ ∨ (1 - θ) / θ ≤ 0 := lt_or_ge 0 _
  have e1 : U.du (co t) = (1 - θ) / θ * U.du (1 - co t) := by
    field_simp; linarith [hfoc t]
  have e2 : U.du c = (1 - θ) / θ * U.du (1 - c) := by
    field_simp; linarith
  rcases hk with hk | hk
  · exact U.root_unique hk (hco0 t) (hco1 t) hc0 hc1 e1 e2
  · have := U.du_pos _ (hco0 t)
    have := U.du_pos (1 - co t) (by linarith [hco1 t])
    nlinarith

/-- The pointwise step of the Pareto problem: at the root `c^o(θ)`, the weighted period utility
`θu(x) + (1 - θ)u(z)` with `x + z ≤ 1` is at most `θu(c) + (1 - θ)u(1 - c)`, strictly unless
`x = c`. -/
theorem pareto_pointwise {θ c x z : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hc : θ * U.du c = (1 - θ) * U.du (1 - c)) (hx : 0 < x) (hz : 0 < z) (hxz : x + z ≤ 1) :
    θ * U.u x + (1 - θ) * U.u z ≤ θ * U.u c + (1 - θ) * U.u (1 - c) ∧
      (x ≠ c → θ * U.u x + (1 - θ) * U.u z < θ * U.u c + (1 - θ) * U.u (1 - c)) := by
  have t1 := U.tangent hc0 hx
  have t2 := U.tangent (by linarith : (0 : ℝ) < 1 - c) hz
  have hd := U.du_pos c hc0
  have hθ : 0 < 1 - θ := by linarith
  have h3 : θ * U.u x + (1 - θ) * U.u z ≤ θ * U.u c + (1 - θ) * U.u (1 - c) +
      θ * U.du c * (x + z - 1) := by nlinarith
  have h4 : θ * U.du c * (x + z - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  refine ⟨by linarith, fun hne => ?_⟩
  have t1' := U.tangent_strict hc0 hx (Ne.symm hne)
  have h5 : θ * U.u x + (1 - θ) * U.u z < θ * U.u c + (1 - θ) * U.u (1 - c) +
      θ * U.du c * (x + z - 1) := by nlinarith
  linarith

/-- LS, (28.3.1)-(28.3.3), p. 1173: the constant allocation `(c^o(θ), 1 - c^o(θ))` maximises the
weighted welfare `θ∑β^t u(c^o_t) + (1 - θ)∑β^t u(c^e_t)` over feasible allocations. -/
theorem pareto_weighted_max (h0 : 0 ≤ β) (h1 : β < 1) {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hc0 : 0 < c) (hc1 : c < 1) (hc : θ * U.du c = (1 - θ) * U.du (1 - c))
    {co ce : ℕ → ℝ} (hf : ParetoFeasible co ce) (hso : Summable (disc U β co))
    (hse : Summable (disc U β ce)) :
    θ * ∑' t, disc U β co t + (1 - θ) * ∑' t, disc U β ce t ≤
      θ * (U.u c / (1 - β)) + (1 - θ) * (U.u (1 - c) / (1 - β)) := by
  have hA := ((hasSum_disc_const U h0 h1 c).mul_left θ).add
    ((hasSum_disc_const U h0 h1 (1 - c)).mul_left (1 - θ))
  have hB := (hso.hasSum.mul_left θ).add (hse.hasSum.mul_left (1 - θ))
  refine hasSum_le (fun t => ?_) hB hA
  have hp := (pareto_pointwise U hθ0 hθ1 hc0 hc1 hc (hf t).1 (hf t).2.1 (hf t).2.2).1
  simp only [disc]
  have hb := pow_nonneg h0 t
  nlinarith

/-- The Pareto problem, strictly: an allocation that differs from `c^o(θ)` at some date has
strictly lower weighted welfare. -/
theorem pareto_weighted_strict (h0 : 0 < β) (h1 : β < 1) {θ c : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hc0 : 0 < c) (hc1 : c < 1) (hc : θ * U.du c = (1 - θ) * U.du (1 - c))
    {co ce : ℕ → ℝ} (hf : ParetoFeasible co ce) (hso : Summable (disc U β co))
    (hse : Summable (disc U β ce)) {s : ℕ} (hs : co s ≠ c) :
    θ * ∑' t, disc U β co t + (1 - θ) * ∑' t, disc U β ce t <
      θ * (U.u c / (1 - β)) + (1 - θ) * (U.u (1 - c) / (1 - β)) := by
  have hA := ((hasSum_disc_const U h0.le h1 c).mul_left θ).add
    ((hasSum_disc_const U h0.le h1 (1 - c)).mul_left (1 - θ))
  have hB := (hso.hasSum.mul_left θ).add (hse.hasSum.mul_left (1 - θ))
  refine hasSum_lt (f := fun t => θ * disc U β co t + (1 - θ) * disc U β ce t)
    (g := fun t => θ * disc U β (fun _ => c) t + (1 - θ) * disc U β (fun _ => 1 - c) t)
    (i := s) (fun t => ?_) ?_ hB hA
  · have hp := (pareto_pointwise U hθ0 hθ1 hc0 hc1 hc (hf t).1 (hf t).2.1 (hf t).2.2).1
    simp only [disc]
    have hb := pow_nonneg h0.le t
    nlinarith
  · have hp := (pareto_pointwise U hθ0 hθ1 hc0 hc1 hc (hf s).1 (hf s).2.1 (hf s).2.2).2 hs
    simp only [disc]
    have hb := pow_pos h0 s
    nlinarith

/-- LS, §28.3.1, p. 1173: the constant allocation `(c^o(θ), 1 - c^o(θ))` is Pareto optimal: no
feasible allocation makes both types at least as well off and one strictly better off. -/
theorem pareto_optimal_const (h0 : 0 ≤ β) (h1 : β < 1) {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hc0 : 0 < c) (hc1 : c < 1) (hc : θ * U.du c = (1 - θ) * U.du (1 - c))
    {co ce : ℕ → ℝ} (hf : ParetoFeasible co ce) (hso : Summable (disc U β co))
    (hse : Summable (disc U β ce)) (ho : U.u c / (1 - β) ≤ ∑' t, disc U β co t)
    (he : U.u (1 - c) / (1 - β) ≤ ∑' t, disc U β ce t) :
    ∑' t, disc U β co t = U.u c / (1 - β) ∧ ∑' t, disc U β ce t = U.u (1 - c) / (1 - β) := by
  have hw := pareto_weighted_max U h0 h1 hθ0 hθ1 hc0 hc1 hc hf hso hse
  have hθ' : 0 < 1 - θ := by linarith
  constructor
  · by_contra hne
    have := lt_of_le_of_ne ho (Ne.symm hne)
    nlinarith
  · by_contra hne
    have := lt_of_le_of_ne he (Ne.symm hne)
    nlinarith

/-- Arrow-Debreu optimality of a consumption plan at prices `q` and wealth `W` (LS, §28.3.2,
p. 1173): positive consumption, the budget `∑ q_t c_t ≤ W`, and no budget-feasible plan with
summable utility does better. -/
def ADOptimal (U : Utility) (β : ℝ) (q : ℕ → ℝ) (W : ℝ) (c : ℕ → ℝ) : Prop :=
  (∀ t, 0 < c t) ∧ Summable (fun t => q t * c t) ∧ ∑' t, q t * c t ≤ W ∧
    Summable (disc U β c) ∧ ∀ c' : ℕ → ℝ, (∀ t, 0 < c' t) → Summable (fun t => q t * c' t) →
      ∑' t, q t * c' t ≤ W → Summable (disc U β c') → ∑' t, disc U β c' t ≤ ∑' t, disc U β c t

/-- LS, §28.3.2, pp. 1173-1174 (sufficiency): the first-order conditions
`β^t u'(c_t) = μq_t` with `μ > 0` and the budget at equality make `c` optimal. -/
theorem ad_optimal_of_foc (h0 : 0 ≤ β) {q c : ℕ → ℝ} {μ W : ℝ} (hμ : 0 < μ)
    (hc : ∀ t, 0 < c t) (hfoc : ∀ t, β ^ t * U.du (c t) = μ * q t)
    (hq : Summable (fun t => q t * c t)) (hW : ∑' t, q t * c t = W)
    (hs : Summable (disc U β c)) : ADOptimal U β q W c := by
  refine ⟨hc, hq, hW.le, hs, fun c' hc' hq' hW' hs' => ?_⟩
  have hpt : ∀ t, disc U β c' t ≤ disc U β c t + μ * (q t * c' t - q t * c t) := by
    intro t
    have h1 := U.tangent (hc t) (hc' t)
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg h0 t)
    simp only [disc]
    have : β ^ t * (U.du (c t) * (c' t - c t)) = μ * (q t * c' t - q t * c t) := by
      rw [← mul_assoc, hfoc t]; ring
    linarith
  have hR : Summable (fun t => disc U β c t + μ * (q t * c' t - q t * c t)) :=
    hs.add ((hq'.sub hq).mul_left μ)
  have := hs'.tsum_le_tsum hpt hR
  rw [hs.tsum_add ((hq'.sub hq).mul_left μ), tsum_mul_left, hq'.tsum_sub hq] at this
  have : μ * (∑' t, q t * c' t - ∑' t, q t * c t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hμ.le (by linarith)
  linarith

/-- LS, §28.3.2 (uniqueness): under the first-order conditions, every other budget-feasible plan
is strictly worse. -/
theorem ad_strict (h0 : 0 < β) {q c : ℕ → ℝ} {μ W : ℝ} (hμ : 0 < μ)
    (hc : ∀ t, 0 < c t) (hfoc : ∀ t, β ^ t * U.du (c t) = μ * q t)
    (hq : Summable (fun t => q t * c t)) (hW : ∑' t, q t * c t = W)
    (hs : Summable (disc U β c)) {c' : ℕ → ℝ} (hc' : ∀ t, 0 < c' t)
    (hq' : Summable (fun t => q t * c' t)) (hW' : ∑' t, q t * c' t ≤ W)
    (hs' : Summable (disc U β c')) {s : ℕ} (hne : c' s ≠ c s) :
    ∑' t, disc U β c' t < ∑' t, disc U β c t := by
  have key : ∀ t, β ^ t * (U.du (c t) * (c' t - c t)) = μ * (q t * c' t - q t * c t) := by
    intro t; rw [← mul_assoc, hfoc t]; ring
  have hpt : ∀ t, disc U β c' t ≤ disc U β c t + μ * (q t * c' t - q t * c t) := by
    intro t
    have h2 := mul_le_mul_of_nonneg_left (U.tangent (hc t) (hc' t)) (pow_nonneg h0.le t)
    simp only [disc]
    linarith [key t]
  have hlt : disc U β c' s < disc U β c s + μ * (q s * c' s - q s * c s) := by
    have h2 := mul_lt_mul_of_pos_left (U.tangent_strict (hc s) (hc' s) (Ne.symm hne))
      (pow_pos h0 s)
    simp only [disc]
    linarith [key s]
  have hR : Summable (fun t => disc U β c t + μ * (q t * c' t - q t * c t)) :=
    hs.add ((hq'.sub hq).mul_left μ)
  have := hs'.tsum_lt_tsum hpt hlt hR
  rw [hs.tsum_add ((hq'.sub hq).mul_left μ), tsum_mul_left, hq'.tsum_sub hq] at this
  have : μ * (∑' t, q t * c' t - ∑' t, q t * c t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hμ.le (by linarith)
  linarith

omit U in
/-- LS, (28.3.4), p. 1174: if a constant allocation `c̄` meets the first-order conditions
`β^t u'(c̄) = μ q_t` then `q_t = q_0 β^t`. -/
theorem eq_28_3_4 {q : ℕ → ℝ} {d μ : ℝ} (hμ : 0 < μ) (hfoc : ∀ t, β ^ t * d = μ * q t) :
    ∀ t, q t = q 0 * β ^ t := by
  intro t
  have h0 := hfoc 0
  have ht := hfoc t
  simp only [pow_zero, one_mul] at h0
  apply mul_left_cancel₀ hμ.ne'
  rw [← ht, h0]
  ring

omit U in
/-- LS, p. 1174: at the prices (28.3.4) the odd agent's endowment is worth `1/(1 - β²)` ... -/
theorem ad_value_odd (h0 : 0 ≤ β) (h1 : β < 1) :
    HasSum (fun t => β ^ t * yo t) (1 / (1 - β ^ 2)) := by
  have := hasSum_per2 h0 h1 1 0
  simpa [yo] using this

omit U in
/-- ... and the even agent's is worth `β/(1 - β²)` (LS, p. 1174). -/
theorem ad_value_even (h0 : 0 ≤ β) (h1 : β < 1) :
    HasSum (fun t => β ^ t * ye t) (β / (1 - β ^ 2)) := by
  have := hasSum_per2 h0 h1 0 1
  simpa [ye] using this

omit U in
/-- LS, (28.3.5), p. 1174: a constant consumption `c` exhausts the odd agent's budget,
`c/(1 - β) = 1/(1 - β²)`, iff `c = 1/(1 + β)`, and the even agent's, `c/(1 - β) = β/(1 - β²)`,
iff `c = β/(1 + β)`. -/
theorem eq_28_3_5 (h0 : 0 ≤ β) (h1 : β < 1) (c : ℝ) :
    (c / (1 - β) = 1 / (1 - β ^ 2) ↔ c = 1 / (1 + β)) ∧
      (c / (1 - β) = β / (1 - β ^ 2) ↔ c = β / (1 + β)) := by
  have hb : 1 - β ≠ 0 := by linarith
  have hb' : 1 + β ≠ 0 := by linarith
  have hb2 : 1 - β ^ 2 = (1 - β) * (1 + β) := by ring
  rw [hb2]
  constructor <;> constructor <;> intro h
  · field_simp at h ⊢; linarith
  · rw [h]; field_simp
  · field_simp at h ⊢; linarith
  · rw [h]; field_simp

/-- LS, Definition 1, p. 1174: a competitive equilibrium is a price sequence and an allocation
such that each type's plan is optimal at its endowment's value and markets clear. -/
def Definition1 (U : Utility) (β : ℝ) (q co ce : ℕ → ℝ) : Prop :=
  ADOptimal U β q (∑' t, q t * yo t) co ∧ ADOptimal U β q (∑' t, q t * ye t) ce ∧
    ∀ t, co t + ce t = 1

/-- LS, (28.3.4)-(28.3.5), pp. 1174-1175: the prices `q_t = β^t` with the constant allocations
`c^o = 1/(1 + β)`, `c^e = β/(1 + β)` are a competitive equilibrium. -/
theorem definition_1_equilibrium (h0 : 0 < β) (h1 : β < 1) :
    Definition1 U β (fun t => β ^ t) (fun _ => 1 / (1 + β)) (fun _ => β / (1 + β)) := by
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hb2 : (1 : ℝ) - β ^ 2 ≠ 0 := by nlinarith
  have hb1 : (1 : ℝ) - β ≠ 0 := by linarith
  refine ⟨?_, ?_, fun t => by field_simp⟩
  · rw [(ad_value_odd h0.le h1).tsum_eq]
    refine ad_optimal_of_foc U h0.le (μ := U.du (1 / (1 + β))) (U.du_pos _ (by positivity))
      (fun _ => by positivity) (fun t => by ring) (hasSum_const h0.le h1 _).summable ?_
      (hasSum_disc_const U h0.le h1 _).summable
    rw [(hasSum_const h0.le h1 _).tsum_eq, (eq_28_3_5 h0.le h1 _).1.2 rfl]
  · rw [(ad_value_even h0.le h1).tsum_eq]
    refine ad_optimal_of_foc U h0.le (μ := U.du (β / (1 + β))) (U.du_pos _ (by positivity))
      (fun _ => by positivity) (fun t => by ring) (hasSum_const h0.le h1 _).summable ?_
      (hasSum_disc_const U h0.le h1 _).summable
    rw [(hasSum_const h0.le h1 _).tsum_eq, (eq_28_3_5 h0.le h1 _).2.2 rfl]

/-- LS, §28.3.2, p. 1174 (uniqueness of the household optimum): at the prices `q_t = β^t`, the
odd household's only optimal plan is the constant `1/(1 + β)`. -/
theorem ad_unique (h0 : 0 < β) (h1 : β < 1) {c : ℕ → ℝ}
    (hc : ADOptimal U β (fun t => β ^ t) (∑' t, β ^ t * yo t) c) : ∀ t, c t = 1 / (1 + β) := by
  have hE := (definition_1_equilibrium U h0 h1).1
  have hb : (0 : ℝ) < 1 + β := by linarith
  by_contra hne
  obtain ⟨s, hs⟩ := not_forall.1 hne
  have hval := (ad_value_odd h0.le h1).tsum_eq
  have h3 := ad_strict U h0 (μ := U.du (1 / (1 + β))) (U.du_pos _ (by positivity))
    (c := fun _ => 1 / (1 + β)) (q := fun t => β ^ t) (fun _ => by positivity) (fun t => by ring)
    (hasSum_const h0.le h1 _).summable
    (by rw [(hasSum_const h0.le h1 _).tsum_eq, (eq_28_3_5 h0.le h1 _).1.2 rfl, hval])
    (hasSum_disc_const U h0.le h1 _).summable hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hs
  have h4 := hc.2.2.2.2 _ hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.1
  linarith

/-- LS, p. 1175: "the competitive equilibrium allocation corresponds to a particular Pareto
optimal allocation": with the weight `θ = u'(c^e)/(u'(c^o) + u'(c^e))` the equilibrium
allocation meets (28.3.3), so no feasible allocation Pareto-dominates it. -/
theorem ad_pareto_optimal (h0 : 0 < β) (h1 : β < 1) {co ce : ℕ → ℝ} (hf : ParetoFeasible co ce)
    (hso : Summable (disc U β co)) (hse : Summable (disc U β ce))
    (ho : U.u (1 / (1 + β)) / (1 - β) ≤ ∑' t, disc U β co t)
    (he : U.u (β / (1 + β)) / (1 - β) ≤ ∑' t, disc U β ce t) :
    ∑' t, disc U β co t = U.u (1 / (1 + β)) / (1 - β) ∧
      ∑' t, disc U β ce t = U.u (β / (1 + β)) / (1 - β) := by
  have hb : (0 : ℝ) < 1 + β := by linarith
  have e1 : 1 - 1 / (1 + β) = β / (1 + β) := by field_simp; ring
  set a := U.du (1 / (1 + β))
  set b := U.du (β / (1 + β))
  have ha : 0 < a := U.du_pos _ (by positivity)
  have hb' : 0 < b := U.du_pos _ (by positivity)
  have hθ0 : 0 < b / (a + b) := by positivity
  have hθ1 : b / (a + b) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hfoc : b / (a + b) * U.du (1 / (1 + β)) = (1 - b / (a + b)) * U.du (1 - 1 / (1 + β)) := by
    rw [e1]; field_simp; ring
  have := pareto_optimal_const U h0.le h1 hθ0 hθ1 (by positivity)
    (by rw [div_lt_one hb]; linarith) hfoc hf hso hse ho (by rwa [e1])
  rwa [e1] at this

/-- LS, Definition 2, p. 1175: a competitive equilibrium with lump-sum taxes `τ^i_t` and
government purchases `G_t` (per pair of households): optimal plans at after-tax wealth, the
government's present-value budget, and market clearing. -/
def Definition2 (U : Utility) (β : ℝ) (q τo τe G co ce : ℕ → ℝ) : Prop :=
  ADOptimal U β q (∑' t, q t * (yo t - τo t)) co ∧
    ADOptimal U β q (∑' t, q t * (ye t - τe t)) ce ∧
    ∑' t, q t * G t = ∑' t, q t * τo t + ∑' t, q t * τe t ∧ ∀ t, co t + ce t + G t = 1

/-- LS, §28.3.3, p. 1175: with `q_t = β^t`, constant purchases `G` and taxes whose present
values `τ^o, τ^e` satisfy the government budget `τ^o + τ^e = G/(1 - β)`, the allocations
`c^o = 1/(1 + β) - τ^o(1 - β)` and `c^e = β/(1 + β) - τ^e(1 - β)` (when positive) are an
equilibrium. -/
theorem ricardian_allocation (h0 : 0 < β) (h1 : β < 1) {τo τe : ℕ → ℝ} {Po Pe G : ℝ}
    (hτo : HasSum (fun t => β ^ t * τo t) Po) (hτe : HasSum (fun t => β ^ t * τe t) Pe)
    (hgov : G / (1 - β) = Po + Pe) (hco : 0 < 1 / (1 + β) - Po * (1 - β))
    (hce : 0 < β / (1 + β) - Pe * (1 - β)) :
    Definition2 U β (fun t => β ^ t) τo τe (fun _ => G) (fun _ => 1 / (1 + β) - Po * (1 - β))
      (fun _ => β / (1 + β) - Pe * (1 - β)) := by
  have hb : (0 : ℝ) < 1 + β := by linarith
  have hb1 : (1 : ℝ) - β ≠ 0 := by linarith
  have hb2 : (1 : ℝ) - β ^ 2 ≠ 0 := by nlinarith
  have wo : ∑' t, β ^ t * (yo t - τo t) = 1 / (1 - β ^ 2) - Po := by
    simp only [mul_sub]
    exact ((ad_value_odd h0.le h1).sub hτo).tsum_eq
  have we : ∑' t, β ^ t * (ye t - τe t) = β / (1 - β ^ 2) - Pe := by
    simp only [mul_sub]
    exact ((ad_value_even h0.le h1).sub hτe).tsum_eq
  refine ⟨?_, ?_, ?_, fun t => ?_⟩
  · rw [wo]
    refine ad_optimal_of_foc U h0.le (μ := U.du (1 / (1 + β) - Po * (1 - β)))
      (U.du_pos _ hco) (fun _ => hco) (fun t => by ring) (hasSum_const h0.le h1 _).summable ?_
      (hasSum_disc_const U h0.le h1 _).summable
    rw [(hasSum_const h0.le h1 _).tsum_eq]
    field_simp
    ring
  · rw [we]
    refine ad_optimal_of_foc U h0.le (μ := U.du (β / (1 + β) - Pe * (1 - β)))
      (U.du_pos _ hce) (fun _ => hce) (fun t => by ring) (hasSum_const h0.le h1 _).summable ?_
      (hasSum_disc_const U h0.le h1 _).summable
    rw [(hasSum_const h0.le h1 _).tsum_eq]
    field_simp
    ring
  · rw [(hasSum_const h0.le h1 G).tsum_eq, hτo.tsum_eq, hτe.tsum_eq, hgov]
  · have : G = (Po + Pe) * (1 - β) := by field_simp at hgov; linarith
    rw [this]
    field_simp
    ring

/-- LS, Ricardian Proposition, p. 1176: an equilibrium is invariant to changes in the timing of
tax collections that leave each agent's present value of taxes unaltered. -/
theorem ricardian_proposition {q τo τe τo' τe' G co ce : ℕ → ℝ}
    (hE : Definition2 U β q τo τe G co ce) (hyo : Summable fun t => q t * yo t)
    (hye : Summable fun t => q t * ye t) (ho : Summable fun t => q t * τo t)
    (he : Summable fun t => q t * τe t) (ho' : Summable fun t => q t * τo' t)
    (he' : Summable fun t => q t * τe' t)
    (hPo : ∑' t, q t * τo' t = ∑' t, q t * τo t) (hPe : ∑' t, q t * τe' t = ∑' t, q t * τe t) :
    Definition2 U β q τo' τe' G co ce := by
  have k : ∀ (y τ τ' : ℕ → ℝ), Summable (fun t => q t * y t) → Summable (fun t => q t * τ t) →
      Summable (fun t => q t * τ' t) → ∑' t, q t * τ' t = ∑' t, q t * τ t →
      ∑' t, q t * (y t - τ' t) = ∑' t, q t * (y t - τ t) := by
    intro y τ τ' hy hτ hτ' h
    simp only [mul_sub]
    rw [hy.tsum_sub hτ', hy.tsum_sub hτ, h]
  obtain ⟨h1, h2, h3, h4⟩ := hE
  refine ⟨?_, ?_, ?_, h4⟩
  · rwa [k yo τo τo' hyo ho ho' hPo]
  · rwa [k ye τe τe' hye he he' hPe]
  · rw [hPo, hPe]; exact h3

end LS.CreditCurrency
