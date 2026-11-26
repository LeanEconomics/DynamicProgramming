/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOverlappingGenerations.Examples

/-!
# Sequential trading with fiat money

LS, §§9.3–9.4, pp. 342–345 (Samuelson 1958). At date 1 the old hold `M > 0` units of
unbacked currency; each young agent buys currency `m ≥ 0` at price `1/pₜ` and spends it when old.

**Convention for `pₜ = +∞`.** We write the economy in terms of the *value of money*
`νₜ = 1/pₜ ≥ 0` (goods per unit of currency). Valued fiat money (`pₜ < +∞`) is `νₜ > 0`
(`lsMonetary`); the book's nonmonetary equilibrium `pₜ = +∞` is `νₜ = 0`. With `ν ≡ 0` currency
buys nothing and the equilibrium is autarky (`ls_nonmonetary_equilibrium`).

Results.
* The budget constraints (9.4.1)–(9.4.3) imply (9.4.4) (`eq_9_4_4`); with `m ≥ 0` the attainable
  set is (9.4.4) intersected with `cᵢⁱ ≤ yᵢⁱ` (`ls_money_budget_iff`); (9.4.4) with
  `p_{i+1}/pᵢ = q_{i+1}⁰/qᵢ⁰` is generation `i`'s part of (9.2.1) (`ls_9_4_4_iff_9_2_1`).
* `lsMoneyEquilibrium`: each young agent optimally holds the whole stock `M`; the allocation is
  feasible with no goods thrown away (`ls_money_feasible`).
* With `u` concave and increasing, an interior money holding is optimal iff the bundle is optimal
  in the time-0 problem at prices `qᵢ = pᵢ` (`ls_moneyOpt_iff_householdOpt`).
* Log utility, endowment `(w₁, w₂)`: the saving function `s(α) = ½(w₁ − αw₂)` (`ls_log_money_opt`);
  monetary equilibria are exactly the positive solutions of (9.4.7) (`ls_log_monetary_iff`,
  `eq_9_4_7`); these are `pₜ = 2M/(w₁(1 − w₂/w₁)) + c(w₁/w₂)ᵗ`, `c ≥ 0` (`eq_9_4_8`); `c = 0` is the
  unique stationary one (`ls_9_4_8_stationary`); `c > 0` gives uniformly higher prices and
  `1/pₜ → 0` (`ls_9_4_8_higher`).
* **Equivalence of equilibria** (§9.4.2): a time-0 equilibrium with `c₁¹ < y₁¹` is a monetary
  equilibrium with the same allocation for `i ≥ 1` (`ls_prop_T0_to_money`); conversely a monetary
  equilibrium is a time-0 equilibrium once the initial old receive the transfer `y₁¹ − c₁¹`
  (`ls_prop_money_to_T0`; the book leaves this proof to the reader).

Note: the book writes the positive solutions of (9.4.7) as (9.4.8) "for any scalar `c > 0`" and
then calls `c = 0` the stationary one; the set of positive solutions is `c ≥ 0`.
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- LS, (9.4.1)–(9.4.2), p. 342, in value-of-money form: holding `m` units of currency, bought at
value `ν₁` and sold at value `ν₂`. -/
def lsMoneyBudget (ν₁ ν₂ e₁ e₂ c₁ c₂ m : ℝ) : Prop :=
  0 ≤ m ∧ c₁ + ν₁ * m ≤ e₁ ∧ c₂ ≤ ν₂ * m + e₂

/-- LS, (9.4.4), p. 343: (9.4.1)–(9.4.3) with `ν = 1/p` imply
`cᵢⁱ + c_{i+1}ⁱ(p_{i+1}/pᵢ) ≤ yᵢⁱ + y_{i+1}ⁱ(p_{i+1}/pᵢ)`. -/
theorem eq_9_4_4 {p₁ p₂ e₁ e₂ c₁ c₂ m : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (h : lsMoneyBudget p₁⁻¹ p₂⁻¹ e₁ e₂ c₁ c₂ m) : c₁ + c₂ * (p₂ / p₁) ≤ e₁ + e₂ * (p₂ / p₁) := by
  obtain ⟨-, h1, h2⟩ := h
  have : c₂ * (p₂ / p₁) ≤ (p₂⁻¹ * m + e₂) * (p₂ / p₁) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have e : (p₂⁻¹ * m + e₂) * (p₂ / p₁) = p₁⁻¹ * m + e₂ * (p₂ / p₁) := by field_simp
  linarith

/-- LS, p. 343: the bundles attainable with some `m ≥ 0` are those satisfying (9.4.4) and
`cᵢⁱ ≤ yᵢⁱ` (no borrowing). -/
theorem ls_money_budget_iff {p₁ p₂ e₁ e₂ c₁ c₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    (∃ m, lsMoneyBudget p₁⁻¹ p₂⁻¹ e₁ e₂ c₁ c₂ m) ↔
      c₁ ≤ e₁ ∧ c₁ + c₂ * (p₂ / p₁) ≤ e₁ + e₂ * (p₂ / p₁) := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨?_, eq_9_4_4 hp₁ hp₂ hm⟩
    have := hm.2.1
    have : 0 ≤ p₁⁻¹ * m := mul_nonneg (by positivity) hm.1
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨p₁ * (e₁ - c₁), mul_nonneg hp₁.le (by linarith), by field_simp; linarith, ?_⟩
    have h3 : c₂ * (p₂ / p₁) ≤ (e₁ - c₁) + e₂ * (p₂ / p₁) := by linarith
    have h4 : c₂ ≤ ((e₁ - c₁) + e₂ * (p₂ / p₁)) * (p₁ / p₂) := by
      have h5 := mul_le_mul_of_nonneg_right h3 (div_pos hp₁ hp₂).le
      have e : c₂ * (p₂ / p₁) * (p₁ / p₂) = c₂ := by field_simp
      linarith
    calc c₂ ≤ ((e₁ - c₁) + e₂ * (p₂ / p₁)) * (p₁ / p₂) := h4
      _ = p₂⁻¹ * (p₁ * (e₁ - c₁)) + e₂ := by field_simp

/-- LS, p. 343: with `p_{i+1}/pᵢ = q_{i+1}⁰/qᵢ⁰`, (9.4.4) is generation `i`'s budget (9.2.1). -/
theorem ls_9_4_4_iff_9_2_1 {p₁ p₂ q₁ q₂ e₁ e₂ c₁ c₂ : ℝ} (hq₁ : 0 < q₁)
    (hpq : p₂ / p₁ = q₂ / q₁) :
    c₁ + c₂ * (p₂ / p₁) ≤ e₁ + e₂ * (p₂ / p₁) ↔ q₁ * c₁ + q₂ * c₂ ≤ q₁ * e₁ + q₂ * e₂ := by
  rw [hpq, ← mul_le_mul_iff_of_pos_left hq₁]
  have e1 : q₁ * (c₁ + c₂ * (q₂ / q₁)) = q₁ * c₁ + q₂ * c₂ := by field_simp
  have e2 : q₁ * (e₁ + e₂ * (q₂ / q₁)) = q₁ * e₁ + q₂ * e₂ := by field_simp
  rw [e1, e2]

/-- LS, p. 342: holding `m` units of currency is optimal for a young agent with endowment
`(e₁, e₂)` when currency is worth `ν₁` today and `ν₂` tomorrow (consumption kept positive). -/
def lsMoneyOpt (u : ℝ → ℝ) (ν₁ ν₂ e₁ e₂ m : ℝ) : Prop :=
  0 ≤ m ∧ 0 < e₁ - ν₁ * m ∧ 0 < e₂ + ν₂ * m ∧
    ∀ m', 0 ≤ m' → 0 < e₁ - ν₁ * m' → 0 < e₂ + ν₂ * m' →
      u (e₁ - ν₁ * m') + u (e₂ + ν₂ * m') ≤ u (e₁ - ν₁ * m) + u (e₂ + ν₂ * m)

/-- LS, §9.4, p. 343: an equilibrium of the fiat money economy, with `νₜ = 1/pₜ ≥ 0`: every
young agent optimally holds the whole stock `M`, consuming `cᵢⁱ = yᵢⁱ − νᵢM`,
`c_{i+1}ⁱ = y_{i+1}ⁱ + ν_{i+1}M`; the initial old consume `y₁⁰ + ν₁M`. -/
def lsMoneyEquilibrium (u : ℝ → ℝ) (yy yo : ℕ → ℝ) (M : ℝ) (ν cy co : ℕ → ℝ) : Prop :=
  (∀ t ≥ 1, 0 ≤ ν t) ∧ co 1 = yo 1 + ν 1 * M ∧
    ∀ i ≥ 1, lsMoneyOpt u (ν i) (ν (i + 1)) (yy i) (yo (i + 1)) M ∧
      cy i = yy i - ν i * M ∧ co (i + 1) = yo (i + 1) + ν (i + 1) * M

/-- LS, p. 343: fiat money is valued at every date, `pₜ = 1/νₜ < +∞`. -/
def lsMonetary (ν : ℕ → ℝ) : Prop := ∀ t ≥ 1, 0 < ν t

/-- LS, p. 344: a money equilibrium allocation is feasible and wastes nothing:
`cₜᵗ + cₜ^{t−1} = yₜᵗ + yₜ^{t−1}` for every `t ≥ 1`. -/
theorem ls_money_feasible {u : ℝ → ℝ} {yy yo ν cy co : ℕ → ℝ} {M : ℝ}
    (he : lsMoneyEquilibrium u yy yo M ν cy co) : ∀ t ≥ 1, cy t + co t = yy t + yo t := by
  intro t ht
  obtain ⟨-, hco1, h⟩ := he
  rcases Nat.lt_or_ge t 2 with h2 | h2
  · obtain rfl : t = 1 := by omega
    rw [(h 1 le_rfl).2.1, hco1]; ring
  · obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
    rw [(h (i + 1) (by omega)).2.1, (h i (by omega)).2.2]; ring

/-- **The nonmonetary equilibrium** (LS, p. 343: `pₜ = +∞`, i.e. `νₜ = 0`). With worthless
currency every holding gives the endowment, and autarky is an equilibrium. -/
theorem ls_nonmonetary_equilibrium {u : ℝ → ℝ} {yy yo : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hyy : ∀ t, 0 < yy t) (hyo : ∀ t, 0 < yo t) :
    lsMoneyEquilibrium u yy yo M (fun _ => 0) yy yo := by
  refine ⟨fun _ _ => le_rfl, by simp, fun i _ => ⟨⟨hM, by simpa using hyy i, by simpa using hyo _,
    fun m' _ _ _ => by simp⟩, by simp, by simp⟩⟩

/-- **Interior money holdings solve the time-0 problem** (LS, §9.4.2, p. 344). With `u` concave
and strictly increasing on `(0, ∞)`, `ν₁, ν₂ > 0` and `m > 0`: holding `m` is optimal iff the
bundle `(e₁ − ν₁m, e₂ + ν₂m)` is optimal in the time-0 problem at prices `(1/ν₁, 1/ν₂)`. -/
theorem ls_moneyOpt_iff_householdOpt {u : ℝ → ℝ} {ν₁ ν₂ e₁ e₂ m : ℝ}
    (hc : ConcaveOn ℝ (Set.Ioi 0) u) (hu : StrictMonoOn u (Set.Ioi 0)) (hν₁ : 0 < ν₁)
    (hν₂ : 0 < ν₂) (hm : 0 < m) :
    lsMoneyOpt u ν₁ ν₂ e₁ e₂ m ↔
      lsHouseholdOpt u ν₁⁻¹ ν₂⁻¹ e₁ e₂ (e₁ - ν₁ * m) (e₂ + ν₂ * m) := by
  have hline : ∀ m' : ℝ, ν₁⁻¹ * (e₁ - ν₁ * m') + ν₂⁻¹ * (e₂ + ν₂ * m') =
      ν₁⁻¹ * e₁ + ν₂⁻¹ * e₂ := fun m' => by field_simp; ring
  constructor
  · rintro ⟨-, hx, hy, hopt⟩
    refine ⟨hx, hy, (hline m).le, fun x' y' hx' hy' hb' => ?_⟩
    by_contra hlt
    push Not at hlt
    -- a bundle `(x'', y'')` with `x'' < e₁`, affordable, and strictly better than the optimum
    obtain ⟨x'', y'', hx'', hy'', hxe, hb'', hU⟩ : ∃ x'' y'', 0 < x'' ∧ 0 < y'' ∧ x'' < e₁ ∧
        ν₁⁻¹ * x'' + ν₂⁻¹ * y'' ≤ ν₁⁻¹ * e₁ + ν₂⁻¹ * e₂ ∧
        u (e₁ - ν₁ * m) + u (e₂ + ν₂ * m) < u x'' + u y'' := by
      rcases lt_or_ge x' e₁ with hxe | hxe
      · exact ⟨x', y', hx', hy', hxe, hb', hlt⟩
      · set x := e₁ - ν₁ * m
        set y := e₂ + ν₂ * m
        have hxm : x < e₁ := by have := mul_pos hν₁ hm; simp only [x]; linarith
        set l := (e₁ - x) / (2 * (x' - x)) with hl
        have hl0 : 0 < l := div_pos (by linarith) (by linarith)
        have hl1 : l < 1 := by rw [hl, div_lt_one (by linarith)]; linarith
        have cx := hc.2 (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hx') (by linarith : (0 : ℝ) ≤ 1 - l)
          hl0.le (by ring)
        have cy := hc.2 (Set.mem_Ioi.2 hy) (Set.mem_Ioi.2 hy') (by linarith : (0 : ℝ) ≤ 1 - l)
          hl0.le (by ring)
        simp only [smul_eq_mul] at cx cy
        refine ⟨(1 - l) * x + l * x', (1 - l) * y + l * y', by nlinarith, by nlinarith, ?_, ?_, ?_⟩
        · have hne : x' - x ≠ 0 := by linarith
          have : l * (x' - x) = (e₁ - x) / 2 := by rw [hl]; field_simp
          nlinarith
        · have h1 := hline m
          nlinarith [mul_le_mul_of_nonneg_left hb' hl0.le]
        · nlinarith
    -- convert it into a money holding
    have hm'' : 0 < (e₁ - x'') / ν₁ := div_pos (by linarith) hν₁
    have hy3 : y'' ≤ e₂ + ν₂ * ((e₁ - x'') / ν₁) := by
      have : ν₂⁻¹ * y'' ≤ ν₂⁻¹ * (e₂ + ν₂ * ((e₁ - x'') / ν₁)) := by
        have e : ν₂⁻¹ * (e₂ + ν₂ * ((e₁ - x'') / ν₁)) = ν₂⁻¹ * e₂ + ν₁⁻¹ * (e₁ - x'') := by
          field_simp
        rw [e]; linarith
      exact le_of_mul_le_mul_left this (by positivity)
    have hx3 : e₁ - ν₁ * ((e₁ - x'') / ν₁) = x'' := by field_simp; ring
    have h4 := hopt _ hm''.le (by rw [hx3]; exact hx'') (by linarith)
    rw [hx3] at h4
    have h5 : u y'' ≤ u (e₂ + ν₂ * ((e₁ - x'') / ν₁)) :=
      hu.monotoneOn (Set.mem_Ioi.2 hy'') (Set.mem_Ioi.2 (by linarith)) hy3
    linarith
  · rintro ⟨hx, hy, -, hopt⟩
    exact ⟨hm.le, hx, hy, fun m' _ hx' hy' => hopt _ _ hx' hy' (hline m').le⟩

/-- **The log saving function** (LS, (9.4.5), p. 344). With log utility, `ν₁, ν₂ > 0` and
`m > 0`: holding `m` is optimal iff real balances equal saving, `ν₁m = ½(e₁ − αe₂)` with
`α = ν₁/ν₂ = p_{i+1}/pᵢ`. -/
theorem ls_log_money_opt {ν₁ ν₂ e₁ e₂ m : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hm : 0 < m)
    (he₂ : 0 < e₂) :
    lsMoneyOpt Real.log ν₁ ν₂ e₁ e₂ m ↔ ν₁ * m = (e₁ - ν₁ / ν₂ * e₂) / 2 := by
  rw [ls_moneyOpt_iff_householdOpt ls_log_hyps.1.concaveOn
    (ls_strictMonoOn_of_deriv ls_log_hyps.2.1 ls_log_hyps.2.2) hν₁ hν₂ hm,
    ls_log_household (inv_pos.2 hν₁) (inv_pos.2 hν₂)]
  have hr : ν₂⁻¹ / ν₁⁻¹ = ν₁ / ν₂ := by field_simp
  rw [hr]
  constructor
  · rintro ⟨-, -, h1, -⟩
    linarith
  · intro h
    have hx : e₁ - ν₁ * m = (e₁ + ν₁ / ν₂ * e₂) / 2 := by linarith
    refine ⟨?_, by have := mul_pos hν₂ hm; linarith, hx, ?_⟩
    · rw [hx]
      have := mul_pos hν₁ hm
      have : 0 < ν₁ / ν₂ * e₂ := by positivity
      linarith
    · rw [hx]
      have : ν₂ * m = ν₂ / ν₁ * (ν₁ * m) := by field_simp
      rw [this, h]
      field_simp
      ring

/-- LS, (9.4.6a)–(9.4.7), p. 344: for `pₜ, p_{t+1} > 0`, `M/pₜ = ½(w₁ − w₂p_{t+1}/pₜ)` iff
`pₜ = 2M/w₁ + (w₂/w₁)p_{t+1}`. -/
theorem eq_9_4_7 {M w₁ w₂ p₁ p₂ : ℝ} (hw₁ : 0 < w₁) (hp₁ : 0 < p₁) :
    M / p₁ = (w₁ - p₂ / p₁ * w₂) / 2 ↔ p₁ = 2 * M / w₁ + w₂ / w₁ * p₂ := by
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    have h' : p₁ * w₁ = 2 * M + w₂ * p₂ := by rw [h]; field_simp
    field_simp
    linarith

/-- **Monetary equilibria of the log economy** (LS, (9.4.6)–(9.4.7), p. 344). With endowment
`(w₁, w₂)`, `w₁, w₂ > 0`, and `M > 0`, positive prices `p` with `ν = 1/p` and the allocation
`cᵢⁱ = w₁ − M/pᵢ`, `c_{t}^{t−1} = w₂ + M/pₜ` form a monetary equilibrium iff `p` solves (9.4.7). -/
theorem ls_log_monetary_iff {M w₁ w₂ : ℝ} {p : ℕ → ℝ} (hM : 0 < M) (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂) (hp : ∀ t ≥ 1, 0 < p t) :
    lsMoneyEquilibrium Real.log (fun _ => w₁) (fun _ => w₂) M (fun t => (p t)⁻¹)
        (fun i => w₁ - (p i)⁻¹ * M) (fun t => w₂ + (p t)⁻¹ * M) ↔
      ∀ t ≥ 1, p t = 2 * M / w₁ + w₂ / w₁ * p (t + 1) := by
  constructor
  · rintro ⟨-, -, h⟩ t ht
    have h1 := (ls_log_money_opt (inv_pos.2 (hp t ht)) (inv_pos.2 (hp (t + 1) (by omega))) hM
      hw₂).1 (h t ht).1
    refine (eq_9_4_7 hw₁ (hp t ht)).1 ?_
    have e : (p t)⁻¹ / (p (t + 1))⁻¹ = p (t + 1) / p t := by field_simp
    rw [e] at h1
    rw [div_eq_inv_mul]
    exact h1
  · intro h
    refine ⟨fun t ht => (inv_pos.2 (hp t ht)).le, rfl, fun i hi => ⟨?_, rfl, rfl⟩⟩
    have hpi := hp i hi
    have hpi1 := hp (i + 1) (by omega)
    refine (ls_log_money_opt (inv_pos.2 hpi) (inv_pos.2 hpi1) hM hw₂).2 ?_
    have e : (p i)⁻¹ / (p (i + 1))⁻¹ = p (i + 1) / p i := by field_simp
    rw [e, ← div_eq_inv_mul]
    exact (eq_9_4_7 hw₁ hpi).2 (h i hi)

/-- **(9.4.8): all positive solutions** (LS, p. 344). For `w₁ > w₂ > 0`, `M > 0`, a sequence is a
positive solution of (9.4.7) iff `pₜ = 2M/(w₁(1 − w₂/w₁)) + c(w₁/w₂)ᵗ` for some `c ≥ 0`. -/
theorem eq_9_4_8 {M w₁ w₂ : ℝ} {p : ℕ → ℝ} (hM : 0 < M) (hw : w₂ < w₁) (hw₂ : 0 < w₂) :
    ((∀ t ≥ 1, 0 < p t) ∧ ∀ t ≥ 1, p t = 2 * M / w₁ + w₂ / w₁ * p (t + 1)) ↔
      ∃ c, 0 ≤ c ∧ ∀ t ≥ 1, p t = 2 * M / (w₁ * (1 - w₂ / w₁)) + c * (w₁ / w₂) ^ t := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  set P := 2 * M / (w₁ * (1 - w₂ / w₁)) with hP
  have hP' : P = 2 * M / (w₁ - w₂) := by rw [hP]; congr 1; field_simp
  have hPpos : 0 < P := by rw [hP']; exact div_pos (by positivity) (by linarith)
  have hne : w₁ - w₂ ≠ 0 := by linarith
  have hfix : P = 2 * M / w₁ + w₂ / w₁ * P := by
    rw [hP']; field_simp; ring
  have hρ : 1 < w₁ / w₂ := by rw [one_lt_div hw₂]; exact hw
  constructor
  · rintro ⟨hpos, hrec⟩
    refine ⟨(p 1 - P) * (w₂ / w₁), ?_, ?_⟩
    · by_contra hneg
      push Not at hneg
      -- `pₜ − P = (p₁ − P)(w₁/w₂)^{t−1} → −∞`
      have key : ∀ k, p (k + 1) - P = (p 1 - P) * (w₁ / w₂) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have h1 := hrec (k + 1) (by omega)
          have : p (k + 1 + 1) - P = w₁ / w₂ * (p (k + 1) - P) := by
            rw [h1] at ih ⊢
            field_simp at hfix ⊢
            nlinarith
          rw [this, ih, pow_succ]; ring
      have hd : p 1 - P < 0 := by
        have : 0 < w₂ / w₁ := by positivity
        by_contra h; push Not at h; nlinarith
      have hev := (tendsto_pow_atTop_atTop_of_one_lt hρ).eventually_gt_atTop (P / (P - p 1))
      obtain ⟨k, hk⟩ := hev.exists
      have h2 := key k
      have h3 := hpos (k + 1) (by omega)
      rw [div_lt_iff₀ (by linarith)] at hk
      nlinarith
    · intro t ht
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      induction k with
      | zero =>
        have : w₂ / w₁ * (w₁ / w₂) ^ (0 + 1) = 1 := by rw [zero_add, pow_one]; field_simp
        rw [mul_assoc, this]; ring
      | succ k ih =>
        have h1 := hrec (k + 1) (by omega)
        have ih' := ih (by omega)
        have e : p (k + 1 + 1) = w₁ / w₂ * (p (k + 1) - 2 * M / w₁) := by
          rw [h1]; field_simp; ring
        have h2 : 2 * M / w₁ = P - w₂ / w₁ * P := by linarith
        have hρ1 : w₁ / w₂ * (w₂ / w₁) = 1 := by field_simp
        rw [e, ih', h2]
        calc w₁ / w₂ * (P + (p 1 - P) * (w₂ / w₁) * (w₁ / w₂) ^ (k + 1) - (P - w₂ / w₁ * P))
            = (w₁ / w₂ * (w₂ / w₁)) * P +
                (p 1 - P) * (w₂ / w₁) * ((w₁ / w₂) ^ (k + 1) * (w₁ / w₂)) := by ring
          _ = P + (p 1 - P) * (w₂ / w₁) * (w₁ / w₂) ^ (k + 1 + 1) := by
            rw [hρ1, ← pow_succ]; ring
  · rintro ⟨c, hc, h⟩
    refine ⟨fun t ht => by rw [h t ht]; positivity, fun t ht => ?_⟩
    rw [h t ht, h (t + 1) (by omega), pow_succ]
    have : w₂ / w₁ * (c * ((w₁ / w₂) ^ t * (w₁ / w₂))) = c * (w₁ / w₂) ^ t := by
      field_simp
    linarith [hfix]

/-- LS, p. 344: `c = 0` is the unique stationary solution of (9.4.7):
a constant positive solution equals `2M/(w₁ − w₂)`. -/
theorem ls_9_4_8_stationary {M w₁ w₂ p : ℝ} (hw : w₂ < w₁) (hw₂ : 0 < w₂)
    (h : p = 2 * M / w₁ + w₂ / w₁ * p) : p = 2 * M / (w₁ * (1 - w₂ / w₁)) := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  have : w₁ * (1 - w₂ / w₁) = w₁ - w₂ := by field_simp
  rw [this, eq_div_iff (by linarith)]
  field_simp at h
  linarith

/-- LS, p. 344: solutions with `c > 0` have uniformly higher price levels than the stationary one,
and the value of currency `1/pₜ` tends to zero. -/
theorem ls_9_4_8_higher {M w₁ w₂ c : ℝ} (hM : 0 < M) (hw : w₂ < w₁) (hw₂ : 0 < w₂)
    (hc : 0 < c) :
    (∀ t : ℕ, 2 * M / (w₁ * (1 - w₂ / w₁)) <
        2 * M / (w₁ * (1 - w₂ / w₁)) + c * (w₁ / w₂) ^ t) ∧
      Tendsto (fun t : ℕ => (2 * M / (w₁ * (1 - w₂ / w₁)) + c * (w₁ / w₂) ^ t)⁻¹) atTop (𝓝 0) := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  have hρ : 1 < w₁ / w₂ := by rw [one_lt_div hw₂]; exact hw
  have hP : 0 < 2 * M / (w₁ * (1 - w₂ / w₁)) := by
    have : 0 < 1 - w₂ / w₁ := by rw [sub_pos, div_lt_one hw₁]; exact hw
    positivity
  refine ⟨fun t => by
    have := mul_pos hc (pow_pos (div_pos hw₁ hw₂) t)
    linarith, ?_⟩
  apply Tendsto.inv_tendsto_atTop
  exact tendsto_atTop_add_const_left _ _
    ((tendsto_pow_atTop_atTop_of_one_lt hρ).const_mul_atTop hc)

/-- **Proposition (time 0 ⇒ money)** (LS, §9.4.2, p. 344). Let `(q, c)` be a time-0 equilibrium
with `u` strictly increasing and `c₁¹ < y₁¹`, and `M > 0`. With `pᵢ = (M/(y₁¹ − c₁¹))qᵢ/q₁`
(value `νᵢ = 1/pᵢ`) the allocation is a monetary equilibrium for `i ≥ 1`; the initial old
consume `y₁⁰ + (y₁¹ − c₁¹)`. -/
theorem ls_prop_T0_to_money {u : ℝ → ℝ} {yy yo q cy co : ℕ → ℝ} {M : ℝ}
    (hu : StrictMonoOn u (Set.Ioi 0)) (hM : 0 < M)
    (he : lsT0Equilibrium u yy yo q cy co 0) (h1 : cy 1 < yy 1) :
    lsMonetary (fun t => (yy 1 - cy 1) * q 1 / (M * q t)) ∧
      lsMoneyEquilibrium u yy yo M (fun t => (yy 1 - cy 1) * q 1 / (M * q t)) cy
        (fun t => if t ≤ 1 then yo 1 + (yy 1 - cy 1) else co t) := by
  obtain ⟨hq, hco1, hopt, hmkt, -⟩ := he
  have hbind : ∀ i ≥ 1, q i * cy i + q (i + 1) * co (i + 1) = q i * yy i + q (i + 1) * yo (i + 1) :=
    fun i hi => ls_budget_binds hu (hq i hi) (hopt i hi)
  set K := q 1 * (yy 1 - cy 1) with hK
  -- the value of saving is the same for every generation
  have hsave : ∀ i ≥ 1, q i * (yy i - cy i) = K := by
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 := hbind (k + 1) (by omega)
      have h2 := hmkt (k + 1 + 1) (by omega)
      rw [← ih (by omega)]
      linear_combination h1 - q (k + 1 + 1) * h2
  set ν := fun t => (yy 1 - cy 1) * q 1 / (M * q t) with hν
  have hνpos : ∀ t ≥ 1, 0 < ν t := fun t ht =>
    div_pos (mul_pos (by linarith) (hq 1 le_rfl)) (mul_pos hM (hq t ht))
  have hνM : ∀ t ≥ 1, ν t * M = K / q t := fun t ht => by
    simp only [hν, hK]; field_simp [(hq t ht).ne']
  refine ⟨hνpos, fun t ht => (hνpos t ht).le, ?_, fun i hi => ?_⟩
  · simp only [le_refl, ↓reduceIte]
    rw [hνM 1 le_rfl, hK]; field_simp [(hq 1 le_rfl).ne']
  · have hcy : cy i = yy i - ν i * M := by
      rw [hνM i hi, ← hsave i hi]; field_simp [(hq i hi).ne']; ring
    have hco : co (i + 1) = yo (i + 1) + ν (i + 1) * M := by
      rw [hνM (i + 1) (by omega), ← hsave i hi]
      have := hbind i hi
      field_simp [(hq (i + 1) (by omega)).ne']
      linarith
    simp only [show ¬ (i + 1 ≤ 1) by omega, ↓reduceIte]
    refine ⟨⟨hM.le, by rw [← hcy]; exact (hopt i hi).1, by rw [← hco]; exact (hopt i hi).2.1,
      fun m' _ hx hy => ?_⟩, hcy, hco⟩
    rw [← hcy, ← hco]
    refine (hopt i hi).2.2.2 _ _ hx hy ?_
    have e1 : q i * (ν i * m') = K / M * m' := by
      rw [show q i * (ν i * m') = q i * (ν i * M) / M * m' by field_simp, hνM i hi]
      field_simp [(hq i hi).ne']
    have e2 : q (i + 1) * (ν (i + 1) * m') = K / M * m' := by
      rw [show q (i + 1) * (ν (i + 1) * m') = q (i + 1) * (ν (i + 1) * M) / M * m' by field_simp,
        hνM (i + 1) (by omega)]
      field_simp [(hq (i + 1) (by omega)).ne']
    nlinarith

/-- **Proposition (money ⇒ time 0)** (LS, §9.4.2, p. 345; the book leaves the proof to the
reader). With `u` concave and strictly increasing, a monetary equilibrium (`ν > 0`, `M > 0`) is a
time-0 equilibrium at prices `qₜ⁰ = pₜ = 1/νₜ` once the clearinghouse transfers
`y₁¹ − c₁¹ = ν₁M` to the initial old; the date-1 market then clears exactly. -/
theorem ls_prop_money_to_T0 {u : ℝ → ℝ} {yy yo ν cy co : ℕ → ℝ} {M : ℝ}
    (hc : ConcaveOn ℝ (Set.Ioi 0) u) (hu : StrictMonoOn u (Set.Ioi 0)) (hM : 0 < M)
    (hν : lsMonetary ν) (he : lsMoneyEquilibrium u yy yo M ν cy co) :
    lsT0Equilibrium u yy yo (fun t => (ν t)⁻¹) cy co (yy 1 - cy 1) ∧ yy 1 - cy 1 = ν 1 * M := by
  obtain ⟨-, hco1, h⟩ := he
  have hT : yy 1 - cy 1 = ν 1 * M := by rw [(h 1 le_rfl).2.1]; ring
  have hfeas := ls_money_feasible ⟨fun t ht => (hν t ht).le, hco1, h⟩
  refine ⟨⟨fun t ht => inv_pos.2 (hν t ht), by rw [hco1, hT], fun i hi => ?_,
    fun t ht => hfeas t (by omega), (hfeas 1 le_rfl).le⟩, hT⟩
  obtain ⟨hopt, hcy, hco⟩ := h i hi
  rw [hcy, hco]
  exact (ls_moneyOpt_iff_householdOpt hc hu (hν i hi) (hν (i + 1) (by omega)) hM).1 hopt

end LS.OverlappingGenerations
