/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCreditCurrency.InflationaryFinance

/-!
# A two-money model and exchange-rate indeterminacy

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §28.9, pp. 1193-1195.

Two governments issue currencies, `M_{it} - M_{i,t-1} = p_{it}G_{it}` (28.9.1); households may
hold both. All money quantities are per `N`.

* `eq_28_9_2`: if some household holds both currencies every period, the two first-order
  conditions at equality force a constant exchange rate `p_{1t} = ep_{2t}` (28.9.2).
* `twoFeasible_iff`, `twoOptimal_iff`: the two-currency budgets are a two-asset problem in real
  balances `m_{jt}/p_{jt}` with returns `p_{jt}/p_{j,t+1}`; with a constant exchange rate the
  returns coincide and (Household) the problem aggregates into one asset, world real balances.
* `eq_28_9_3`: adding the time-0 government budgets gives
  `(M_{1,-1} + eM_{2,-1})/(Np_{10}) = 1 - c₀ - g` when world real balances are `1 - c₀`.
* `definition_5_equilibrium`: for **every** exchange rate `e > 0`, the allocation (28.7.3) with
  `(c₀, R)` solving (28.7.4)-(28.7.5) (`g = g₁ + g₂`), `p_{1t} = p_{10}/R^t`, `p_{2t} = p_{1t}/e`,
  `p_{10}` from (28.9.3) and money supplies from (28.9.1) is a competitive equilibrium with two
  valued fiat currencies (**Definition 5**).
* `exchange_rate_indeterminacy`: the **Exchange Rate Indeterminacy Proposition**: given an
  equilibrium of this form with exchange rate `e`, for every `ê > 0` there is an equilibrium with
  the same consumption allocation, exchange rate `ê`, and price level
  `p̂_{10} = p_{10}(M_{1,-1} + êM_{2,-1})/(M_{1,-1} + eM_{2,-1})`.
-/

open Filter Topology

namespace LS.CreditCurrency

variable (U : Utility) {β : ℝ}

/-- LS, (28.9.2), p. 1193, with footnote 5: if `βu'(c_{t+1})/p_{j,t+1} = u'(c_t)/p_{jt}` for
both currencies `j = 1, 2` and all `t`, then `p_{1t} = ep_{2t}` with `e = p_{10}/p_{20}`. -/
theorem eq_28_9_2 {D p1 p2 : ℕ → ℝ} (hD : ∀ t, 0 < D t) (hp1 : ∀ t, 0 < p1 t)
    (hp2 : ∀ t, 0 < p2 t) (h1 : ∀ t, β * D (t + 1) / p1 (t + 1) = D t / p1 t)
    (h2 : ∀ t, β * D (t + 1) / p2 (t + 1) = D t / p2 t) :
    ∀ t, p1 t = p1 0 / p2 0 * p2 t := by
  have step : ∀ t, p1 (t + 1) / p2 (t + 1) = p1 t / p2 t := by
    intro t
    have a := h1 t
    have b := h2 t
    have := (hp1 t).ne'; have := (hp2 t).ne'; have := (hp1 (t + 1)).ne'
    have := (hp2 (t + 1)).ne'; have := (hD t).ne'; have := (hD (t + 1)).ne'
    rw [div_eq_div_iff (by positivity) (by positivity)] at a b
    rw [div_eq_div_iff (by positivity) (by positivity)]
    apply mul_left_cancel₀ (hD t).ne'
    linear_combination (-(p2 t)) * a + (p1 t) * b
  have hc : ∀ t, p1 t / p2 t = p1 0 / p2 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [step t, ih]
  intro t
  have := (hp2 t).ne'
  rw [← hc t]
  field_simp

/-- The two-currency budgets of household `h` (LS, p. 1193), with prices `p_{1t}, p_{2t}` and
initial holdings `m_{1,-1}, m_{2,-1}`. -/
def TwoFeasible (p1 p2 y : ℕ → ℝ) (m1i m2i : ℝ) (c m1 m2 : ℕ → ℝ) : Prop :=
  (∀ t, 0 < c t) ∧ (∀ t, 0 ≤ m1 t) ∧ (∀ t, 0 ≤ m2 t) ∧
    c 0 + m1 0 / p1 0 + m2 0 / p2 0 ≤ y 0 + m1i / p1 0 + m2i / p2 0 ∧
    ∀ t, c (t + 1) + m1 (t + 1) / p1 (t + 1) + m2 (t + 1) / p2 (t + 1) ≤
      y (t + 1) + m1 t / p1 (t + 1) + m2 t / p2 (t + 1)

/-- Optimality for the two-currency household problem (LS, p. 1193). -/
def TwoOptimal (U : Utility) (β : ℝ) (p1 p2 y : ℕ → ℝ) (m1i m2i : ℝ) (c m1 m2 : ℕ → ℝ) :
    Prop :=
  TwoFeasible p1 p2 y m1i m2i c m1 m2 ∧ Summable (disc U β c) ∧
    ∀ c' m1' m2', TwoFeasible p1 p2 y m1i m2i c' m1' m2' → Summable (disc U β c') →
      ∑' t, disc U β c' t ≤ ∑' t, disc U β c t

omit U in
/-- The two-currency budgets in real balances `m_{jt}/p_{jt}` with returns `p_{jt}/p_{j,t+1}`. -/
theorem twoFeasible_iff {p1 p2 y : ℕ → ℝ} (hp1 : ∀ t, 0 < p1 t) (hp2 : ∀ t, 0 < p2 t)
    {m1i m2i : ℝ} {c m1 m2 : ℕ → ℝ} :
    TwoFeasible p1 p2 y m1i m2i c m1 m2 ↔ Feasible2 y (fun t => p1 t / p1 (t + 1))
      (fun t => p2 t / p2 (t + 1)) (fun _ => 0) (fun _ => 0) (m1i / p1 0 + m2i / p2 0) c
      (fun t => m1 t / p1 t) (fun t => m2 t / p2 t) := by
  have k1 : ∀ t, p1 t / p1 (t + 1) * (m1 t / p1 t) = m1 t / p1 (t + 1) := fun t => by
    have := (hp1 t).ne'; have := (hp1 (t + 1)).ne'; field_simp
  have k2 : ∀ t, p2 t / p2 (t + 1) * (m2 t / p2 t) = m2 t / p2 (t + 1) := fun t => by
    have := (hp2 t).ne'; have := (hp2 (t + 1)).ne'; field_simp
  unfold TwoFeasible Feasible2
  simp only [k1, k2, ← add_assoc]
  have n1 : ∀ t, (0 ≤ m1 t / p1 t ↔ 0 ≤ m1 t) := fun t =>
    ⟨fun h => by
      have := mul_nonneg h (hp1 t).le; rwa [div_mul_cancel₀ _ (hp1 t).ne'] at this,
     fun h => div_nonneg h (hp1 t).le⟩
  have n2 : ∀ t, (0 ≤ m2 t / p2 t ↔ 0 ≤ m2 t) := fun t =>
    ⟨fun h => by
      have := mul_nonneg h (hp2 t).le; rwa [div_mul_cancel₀ _ (hp2 t).ne'] at this,
     fun h => div_nonneg h (hp2 t).le⟩
  simp only [n1, n2]

/-- Optimality in the two-currency problem is two-asset optimality in real balances. -/
theorem twoOptimal_iff {p1 p2 y : ℕ → ℝ} (hp1 : ∀ t, 0 < p1 t) (hp2 : ∀ t, 0 < p2 t)
    {m1i m2i : ℝ} {c m1 m2 : ℕ → ℝ} :
    TwoOptimal U β p1 p2 y m1i m2i c m1 m2 ↔ Optimal2 U β y (fun t => p1 t / p1 (t + 1))
      (fun t => p2 t / p2 (t + 1)) (fun _ => 0) (fun _ => 0) (m1i / p1 0 + m2i / p2 0) c
      (fun t => m1 t / p1 t) (fun t => m2 t / p2 t) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(twoFeasible_iff hp1 hp2).1 h1, h2, fun c' a1 a2 hf hs => ?_⟩
    refine h3 c' (fun t => p1 t * a1 t) (fun t => p2 t * a2 t) ?_ hs
    rw [twoFeasible_iff hp1 hp2]
    have e1 : (fun t => p1 t * a1 t / p1 t) = a1 := by
      funext t; have := (hp1 t).ne'; field_simp
    have e2 : (fun t => p2 t * a2 t / p2 t) = a2 := by
      funext t; have := (hp2 t).ne'; field_simp
    rw [e1, e2]; exact hf
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(twoFeasible_iff hp1 hp2).2 h1, h2, fun c' m1' m2' hf hs =>
      h3 c' _ _ ((twoFeasible_iff hp1 hp2).1 hf) hs⟩

omit U in
/-- With equal returns, two nonnegative holdings whose total is a feasible one-asset plan form a
feasible two-asset plan. -/
theorem feasible2_of_agg {y R₁ R₂ : ℕ → ℝ} {w : ℝ} (hR : ∀ t, R₂ t = R₁ t) {c a₁ a₂ : ℕ → ℝ}
    (h : Feasible y R₁ (fun _ => 0) w c (fun t => a₁ t + a₂ t)) (h1 : ∀ t, 0 ≤ a₁ t)
    (h2 : ∀ t, 0 ≤ a₂ t) : Feasible2 y R₁ R₂ (fun _ => 0) (fun _ => 0) w c a₁ a₂ := by
  obtain ⟨hc, -, h0, hs⟩ := h
  refine ⟨hc, h1, h2, by linarith, fun t => ?_⟩
  have := hs t
  rw [hR t]
  linarith

omit U in
/-- LS, (28.9.3), p. 1195: adding the time-0 budgets (28.9.1) of the two governments with
`p_{10} = ep_{20}` gives `M₁₀/p₁₀ + M₂₀/p₂₀ = (M_{1,-1} + eM_{2,-1})/p₁₀ + g₁ + g₂`; with world
real balances `1 - c₀` this is (28.9.3). -/
theorem eq_28_9_3 {M10 M20 M1i M2i p10 p20 g1 g2 e c₀ : ℝ} (hp1 : 0 < p10) (hp2 : 0 < p20)
    (he : p10 = e * p20) (h1 : M10 - M1i = p10 * g1) (h2 : M20 - M2i = p20 * g2)
    (hw : M10 / p10 + M20 / p20 = 1 - c₀) :
    M10 / p10 + M20 / p20 = (M1i + e * M2i) / p10 + (g1 + g2) ∧
      (M1i + e * M2i) / p10 = 1 - c₀ - (g1 + g2) := by
  have he0 : 0 < e := by
    have : e = p10 / p20 := by field_simp; linarith
    rw [this]; positivity
  have k : M10 / p10 + M20 / p20 = (M1i + e * M2i) / p10 + (g1 + g2) := by
    have := hp1.ne'; have := hp2.ne'; have := he0.ne'
    rw [show M10 = M1i + p10 * g1 by linarith, show M20 = M2i + p20 * g2 by linarith, he]
    field_simp
    ring
  exact ⟨k, by linarith⟩

/-- LS, Definition 5, p. 1194 (per `N`): a competitive equilibrium with two valued fiat
currencies. -/
def Definition5 (U : Utility) (β g1 g2 M1i M2i : ℝ) (p1 p2 M1 M2 co ce m1o m1e m2o m2e : ℕ → ℝ)
    (m1oi m1ei m2oi m2ei : ℝ) : Prop :=
  (∀ t, 0 < p1 t) ∧ (∀ t, 0 < p2 t) ∧ TwoOptimal U β p1 p2 yo m1oi m2oi co m1o m2o ∧
    TwoOptimal U β p1 p2 ye m1ei m2ei ce m1e m2e ∧
    (M1 0 - M1i = p1 0 * g1 ∧ ∀ t, M1 (t + 1) - M1 t = p1 (t + 1) * g1) ∧
    (M2 0 - M2i = p2 0 * g2 ∧ ∀ t, M2 (t + 1) - M2 t = p2 (t + 1) * g2) ∧
    (∀ t, co t + ce t + (g1 + g2) = 1) ∧ (∀ t, m1o t + m1e t = M1 t) ∧
    (∀ t, m2o t + m2e t = M2 t) ∧ m1oi + m1ei = M1i ∧ m2oi + m2ei = M2i

/-- The currency supply generated by (28.9.1): `M_t = M_{-1} + g∑_{s ≤ t} p_s`. -/
noncomputable def moneySupply (Mi g : ℝ) (p : ℕ → ℝ) (t : ℕ) : ℝ :=
  Mi + g * ∑ s ∈ Finset.range (t + 1), p s

/-- The supply (28.9.1) satisfies the government budgets. -/
theorem moneySupply_budget (Mi g : ℝ) (p : ℕ → ℝ) :
    moneySupply Mi g p 0 - Mi = p 0 * g ∧
      ∀ t, moneySupply Mi g p (t + 1) - moneySupply Mi g p t = p (t + 1) * g := by
  unfold moneySupply
  refine ⟨by simp; ring, fun t => ?_⟩
  rw [Finset.sum_range_succ]
  ring

/-- LS, pp. 1194-1195: with `p_{1t} = p_{10}/R^t`, `p_{2t} = p_{1t}/e`, the supplies (28.9.1),
(28.7.5) and (28.9.3), world real balances are constant at `1 - c₀`:
`M_{1t} + eM_{2t} = (1 - c₀)p_{1t}`. -/
theorem world_money {c₀ g1 g2 R e M1i M2i p10 : ℝ} (hR : 0 < R) (he : 0 < e)
    (h5 : (1 - c₀) * R = 1 - c₀ - (g1 + g2)) (h3 : M1i + e * M2i = (1 - c₀ - (g1 + g2)) * p10)
    (t : ℕ) :
    moneySupply M1i g1 (fun t => p10 / R ^ t) t +
        e * moneySupply M2i g2 (fun t => p10 / R ^ t / e) t = (1 - c₀) * (p10 / R ^ t) := by
  induction t with
  | zero =>
    unfold moneySupply
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, div_one]
    have := he.ne'
    field_simp
    nlinarith
  | succ t ih =>
    unfold moneySupply at ih ⊢
    rw [Finset.sum_range_succ (fun s => p10 / R ^ s) (t + 1),
      Finset.sum_range_succ (fun s => p10 / R ^ s / e) (t + 1)]
    have := he.ne'
    have hRt := (pow_pos hR t).ne'
    have key : M1i + g1 * ∑ s ∈ Finset.range (t + 1), p10 / R ^ s +
        e * (M2i + g2 * ∑ s ∈ Finset.range (t + 1), p10 / R ^ s / e) =
        (1 - c₀) * (p10 / R ^ t) := ih
    have e1 : M1i + g1 * (∑ s ∈ Finset.range (t + 1), p10 / R ^ s + p10 / R ^ (t + 1)) +
        e * (M2i + g2 * (∑ s ∈ Finset.range (t + 1), p10 / R ^ s / e +
          p10 / R ^ (t + 1) / e)) =
        (M1i + g1 * ∑ s ∈ Finset.range (t + 1), p10 / R ^ s +
          e * (M2i + g2 * ∑ s ∈ Finset.range (t + 1), p10 / R ^ s / e)) +
          (g1 + g2) * (p10 / R ^ (t + 1)) := by
      field_simp; ring
    rw [e1, key, pow_succ]
    have e2 : (1 - c₀) * (p10 / R ^ t) + (g1 + g2) * (p10 / (R ^ t * R)) =
        p10 / (R ^ t * R) * ((1 - c₀) * R + (g1 + g2)) := by
      have := hR.ne'; field_simp
    rw [e2, h5]
    ring

/-- LS, §28.9, pp. 1194-1195: for every exchange rate `e > 0`, the allocation (28.7.3) with
`(c₀, R)` solving (28.7.4)-(28.7.5) for `g = g₁ + g₂`, the price levels `p_{1t} = p_{10}/R^t`,
`p_{2t} = p_{1t}/e` with `p_{10} = (M_{1,-1} + eM_{2,-1})/(1 - c₀ - g)` (28.9.3), the supplies
(28.9.1), and all currency held by whoever has just received goods is a competitive equilibrium
with two valued fiat currencies (Definition 5). -/
theorem definition_5_equilibrium (h0 : 0 < β) (h1 : β < 1) {c₀ g1 g2 R e M1i M2i : ℝ}
    (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hg : 0 < g1 + g2) (hc0 : 0 < c₀) (hcg : c₀ + (g1 + g2) < 1)
    (h5 : R = (1 - c₀ - (g1 + g2)) / (1 - c₀))
    (h4 : U.du c₀ = β * R * U.du (1 - c₀ - (g1 + g2))) (he : 0 < e) (hM1 : 0 ≤ M1i)
    (hM2 : 0 ≤ M2i) (hM : 0 < M1i + e * M2i) :
    Definition5 U β g1 g2 M1i M2i
      (fun t => (M1i + e * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t)
      (fun t => (M1i + e * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t / e)
      (moneySupply M1i g1 (fun t => (M1i + e * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t))
      (moneySupply M2i g2 (fun t => (M1i + e * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t / e))
      (per2 c₀ (1 - c₀ - (g1 + g2))) (per2 (1 - c₀ - (g1 + g2)) c₀)
      (fun t => per2 1 0 t *
        moneySupply M1i g1 (fun t => (M1i + e * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t) t)
      (fun t => per2 0 1 t *
        moneySupply M1i g1 (fun t => (M1i + e * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t) t)
      (fun t => per2 1 0 t *
        moneySupply M2i g2 (fun t => (M1i + e * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t / e) t)
      (fun t => per2 0 1 t *
        moneySupply M2i g2 (fun t => (M1i + e * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t / e) t)
      0 M1i 0 M2i := by
  set g := g1 + g2 with hgdef
  have hc1 : 0 < 1 - c₀ := by linarith
  have hcg' : 0 < 1 - c₀ - g := by linarith
  have hR0 : 0 < R := by rw [h5]; positivity
  have hR1 : R < 1 := by rw [h5, div_lt_one hc1]; linarith
  have hRc : (1 - c₀) * R = 1 - c₀ - g := by rw [h5]; field_simp
  set p10 := (M1i + e * M2i) / (1 - c₀ - g) with hp10
  have hp10' : 0 < p10 := by positivity
  set p1 : ℕ → ℝ := fun t => p10 / R ^ t with hp1d
  set p2 : ℕ → ℝ := fun t => p10 / R ^ t / e with hp2d
  have hp1 : ∀ t, 0 < p1 t := fun t => by simp only [hp1d]; positivity
  have hp2 : ∀ t, 0 < p2 t := fun t => by simp only [hp2d]; positivity
  set M1 := moneySupply M1i g1 p1 with hM1d
  set M2 := moneySupply M2i g2 p2 with hM2d
  have h3 : M1i + e * M2i = (1 - c₀ - g) * p10 := by rw [hp10]; field_simp
  have hW : ∀ t, M1 t / p1 t + M2 t / p2 t = 1 - c₀ := by
    intro t
    have hw := world_money hR0 he hRc h3 t
    have hP : p1 t ≠ 0 := (hp1 t).ne'
    have hP2 : p2 t = p1 t / e := rfl
    have hw' : M1 t + e * M2 t = (1 - c₀) * p1 t := hw
    have he' := he.ne'
    have k : M1 t / p1 t + M2 t / p2 t = (M1 t + e * M2 t) / p1 t := by
      rw [hP2]; field_simp
    rw [k, hw']
    field_simp
  have hM1n : ∀ t, 0 ≤ M1 t := fun t => by
    simp only [hM1d, moneySupply]
    exact add_nonneg hM1 (mul_nonneg hg1 (Finset.sum_nonneg fun s _ => (hp1 s).le))
  have hM2n : ∀ t, 0 ≤ M2 t := fun t => by
    simp only [hM2d, moneySupply]
    exact add_nonneg hM2 (mul_nonneg hg2 (Finset.sum_nonneg fun s _ => (hp2 s).le))
  have hR12 : ∀ t, p2 t / p2 (t + 1) = p1 t / p1 (t + 1) := fun t => by
    simp only [hp1d, hp2d]; have := he.ne'; field_simp
  have hRet : (fun t => p1 t / p1 (t + 1)) = fun _ => R := by
    funext t; simp only [hp1d]; rw [pow_succ]; have := (pow_pos hR0 t).ne'; field_simp
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos _ hcg'
  have e0 : β * R * U.du (1 - c₀ - g) = U.du c₀ := h4.symm
  have e1 : β * R * U.du c₀ ≤ U.du (1 - c₀ - g) := by
    rw [h4]
    have hβR : β * R < 1 := by nlinarith
    have hβR0 : 0 < β * R := mul_pos h0 hR0
    have : β * R * (β * R) < 1 := by nlinarith
    nlinarith
  have hsplit : ∀ (A B : ℝ) (t : ℕ), per2 A B t * M1 t / p1 t + per2 A B t * M2 t / p2 t =
      per2 (A * (1 - c₀)) (B * (1 - c₀)) t := by
    intro A B t
    have := hW t
    rw [mul_div_assoc, mul_div_assoc, ← mul_add, this]
    unfold per2; split_ifs <;> rfl
  have hw0 : (M1i / p1 0 + M2i / p2 0) = 1 - c₀ - g := by
    simp only [hp1d, hp2d, pow_zero, div_one]
    have := he.ne'
    rw [hp10]
    field_simp
  have hL : (fun t : ℕ => (fun _ => (0 : ℝ)) t + (fun _ => (0 : ℝ)) t) = fun _ => 0 := by
    funext t; simp
  have hper : ∀ t, 0 ≤ per2 1 0 t := fun t => by unfold per2; split_ifs <;> norm_num
  have hper' : ∀ t, 0 ≤ per2 0 1 t := fun t => by unfold per2; split_ifs <;> norm_num
  have hodd : Optimal U β yo (fun t => p1 t / p1 (t + 1)) (fun _ => 0) (0 / p1 0 + 0 / p2 0)
      (per2 c₀ (1 - c₀ - g)) (fun t => per2 1 0 t * M1 t / p1 t + per2 1 0 t * M2 t / p2 t) := by
    have e : (fun t => per2 1 0 t * M1 t / p1 t + per2 1 0 t * M2 t / p2 t) =
        per2 (1 - c₀) 0 := by
      funext t; rw [hsplit]; simp
    rw [e, hRet, show (0 : ℝ) / p1 0 + 0 / p2 0 = 0 by simp]
    unfold yo
    exact per2_optimal U h0.le h1 hc0 hcg' hc1.le le_rfl (by ring) (by ring)
      (by linarith [hRc]) e0.le (fun _ => e0) e1 (fun h => absurd h (lt_irrefl 0))
  have heven : Optimal U β ye (fun t => p1 t / p1 (t + 1)) (fun _ => 0)
      (M1i / p1 0 + M2i / p2 0) (per2 (1 - c₀ - g) c₀)
      (fun t => per2 0 1 t * M1 t / p1 t + per2 0 1 t * M2 t / p2 t) := by
    have e : (fun t => per2 0 1 t * M1 t / p1 t + per2 0 1 t * M2 t / p2 t) =
        per2 0 (1 - c₀) := by
      funext t; rw [hsplit]; simp
    rw [e, hRet, hw0]
    unfold ye
    exact per2_optimal U h0.le h1 hcg' hc0 le_rfl hc1.le (by ring) (by linarith [hRc])
      (by ring) e1 (fun h => absurd h (lt_irrefl 0)) e0.le (fun _ => e0)
  refine ⟨hp1, hp2, ?_, ?_, moneySupply_budget _ _ _, moneySupply_budget _ _ _,
    fun t => ?_, fun t => ?_, fun t => ?_, by ring, by ring⟩
  · rw [twoOptimal_iff U hp1 hp2]
    have hf := feasible2_of_agg hR12 hodd.1
      (fun t => div_nonneg (mul_nonneg (hper t) (hM1n t)) (hp1 t).le)
      (fun t => div_nonneg (mul_nonneg (hper t) (hM2n t)) (hp2 t).le)
    refine optimal2_of_optimal U hR12 hf ?_
    rw [hL]
    exact hodd
  · rw [twoOptimal_iff U hp1 hp2]
    have hf := feasible2_of_agg hR12 heven.1
      (fun t => div_nonneg (mul_nonneg (hper' t) (hM1n t)) (hp1 t).le)
      (fun t => div_nonneg (mul_nonneg (hper' t) (hM2n t)) (hp2 t).le)
    refine optimal2_of_optimal U hR12 hf ?_
    rw [hL]
    exact heven
  · unfold per2; split_ifs <;> ring
  · dsimp only; unfold per2; split_ifs <;> ring
  · dsimp only; unfold per2; split_ifs <;> ring

/-- LS, **Exchange Rate Indeterminacy Proposition**, p. 1195: given the initial currency stocks,
held by the even agents, an equilibrium exists for **every** constant exchange rate `ê > 0`
(Definition 5), with the same consumption allocation; its country-1 price level is
`p̂₁₀ = p₁₀(M_{1,-1} + êM_{2,-1})/(M_{1,-1} + eM_{2,-1})`, where `p₁₀` is the price level at any
other exchange rate `e`. -/
theorem exchange_rate_indeterminacy (h0 : 0 < β) (h1 : β < 1) {c₀ g1 g2 R e M1i M2i : ℝ}
    (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hg : 0 < g1 + g2) (hc0 : 0 < c₀) (hcg : c₀ + (g1 + g2) < 1)
    (h5 : R = (1 - c₀ - (g1 + g2)) / (1 - c₀))
    (h4 : U.du c₀ = β * R * U.du (1 - c₀ - (g1 + g2))) (hM1 : 0 ≤ M1i) (hM2 : 0 ≤ M2i)
    (hM : 0 < M1i + e * M2i) :
    ∀ ê, 0 < ê → 0 < M1i + ê * M2i →
      Definition5 U β g1 g2 M1i M2i
        (fun t => (M1i + ê * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t)
        (fun t => (M1i + ê * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t / ê)
        (moneySupply M1i g1 (fun t => (M1i + ê * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t))
        (moneySupply M2i g2 (fun t => (M1i + ê * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t / ê))
        (per2 c₀ (1 - c₀ - (g1 + g2))) (per2 (1 - c₀ - (g1 + g2)) c₀)
        (fun t => per2 1 0 t *
          moneySupply M1i g1 (fun t => (M1i + ê * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t) t)
        (fun t => per2 0 1 t *
          moneySupply M1i g1 (fun t => (M1i + ê * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t) t)
        (fun t => per2 1 0 t *
          moneySupply M2i g2 (fun t => (M1i + ê * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t / ê) t)
        (fun t => per2 0 1 t *
          moneySupply M2i g2 (fun t => (M1i + ê * M2i) / (1 - c₀ - (g1 + g2)) / R ^ t / ê) t)
        0 M1i 0 M2i ∧
      (M1i + ê * M2i) / (1 - c₀ - (g1 + g2)) =
        (M1i + e * M2i) / (1 - c₀ - (g1 + g2)) * ((M1i + ê * M2i) / (M1i + e * M2i)) := by
  intro ê hê hM'
  refine ⟨definition_5_equilibrium U h0 h1 hg1 hg2 hg hc0 hcg h5 h4 hê hM1 hM2 hM', ?_⟩
  have : 1 - c₀ - (g1 + g2) ≠ 0 := by linarith
  have h2 : M1i + M2i * e ≠ 0 := by rw [mul_comm]; exact hM.ne'
  field_simp

end LS.CreditCurrency
