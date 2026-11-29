/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOverlappingGenerations.Exercises2

/-!
# Exercises 9.4 and 9.5: log utility with population growth

LS, Exercises 9.4–9.5, p. 368. `Nₜ = N₀nᵗ` young are born at `t`, each endowed with `(w₁, w₂)`,
`0 < w₂ < w₁`, log utility; the initial old hold the currency stock `M`, so each young agent at
`t` holds `M/Nₜ` (`lsEx94Equilibrium`, with value of currency `νₜ = 1/pₜ`).

* 9.4(a), 9.5(a): currency without value (`ν ≡ 0`) is an equilibrium (autarky); its interest rate,
  at which the log saving `½(w₁ − w₂/R)` is zero, is `R = w₂/w₁` (`exercise_9_4_a`).
* 9.4(b): for `n ≥ 1` the stationary equilibrium has real balances per young
  `½(w₁ − w₂/n)`, return on currency `n`, and the price level falling at rate `n`
  (`exercise_9_4_b`).
* 9.5(b)–(c): with `Pₜ = Nₜpₜ`, the equilibrium condition is (9.4.7) with `w₂/n` in place of
  `w₂` (`ls_ex95_step`). If `w₂ < nw₁` the equilibria are `Pₜ = P* + c(nw₁/w₂)ᵗ`, `c ≥ 0`
  (`exercise_9_5_c`); if `nw₁ ≤ w₂` there is none (`exercise_9_5_c_none`, from
  `ls_ex_947_none`).
* 9.5(d): the return on currency `ν_{t+1}/νₜ` equals `n` in the stationary equilibrium and tends
  to the autarky rate `w₂/w₁` in every equilibrium with `c > 0` (`exercise_9_5_d`).
* 9.5(e): the equilibria **are** Pareto ranked: a lower `c` raises every generation's return
  above `w₂/w₁`, where utility is increasing in the return (`ls_ex_log_value_mono`), and raises
  the initial old's consumption (`exercise_9_5_e`); the stationary equilibrium is best.
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- LS, Exercises 9.4–9.5, p. 368: an equilibrium of the log economy with population
`Nₜ = N₀nᵗ`: values of currency `νₜ ≥ 0` at which each young agent optimally holds `M/Nₜ`. -/
def lsEx94Equilibrium (w₁ w₂ M N₀ n : ℝ) (ν : ℕ → ℝ) : Prop :=
  (∀ t ≥ 1, 0 ≤ ν t) ∧ ∀ t ≥ 1, lsMoneyOpt Real.log (ν t) (ν (t + 1)) w₁ w₂ (M / (N₀ * n ^ t))

/-- **Exercise 9.4(a)** (LS, p. 368). With `w₁, w₂ > 0` and `M/Nₜ ≥ 0`, worthless currency is an
equilibrium (every agent consumes the endowment); at gross interest `R > 0` the log saving
`½(w₁ − w₂/R)` is zero iff `R = w₂/w₁`, the autarky interest rate. -/
theorem exercise_9_4_a {w₁ w₂ M N₀ n R : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hM : 0 ≤ M)
    (hN₀ : 0 < N₀) (hn : 0 < n) (hR : 0 < R) :
    lsEx94Equilibrium w₁ w₂ M N₀ n (fun _ => 0) ∧ (w₁ / 2 - w₂ / (2 * R) = 0 ↔ R = w₂ / w₁) := by
  refine ⟨⟨fun _ _ => le_rfl, fun t _ => ⟨div_nonneg hM (by positivity), by simpa using hw₁,
    by simpa using hw₂, fun _ _ _ _ => by simp⟩⟩, ?_⟩
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp; ring

/-- **The equilibrium condition with growth** (LS, Exercise 9.5, p. 368). For `pₜ, p_{t+1} > 0`,
holding `M/Nₜ` at values `1/pₜ, 1/p_{t+1}` is optimal iff `Pₜ = Nₜpₜ` satisfies
`Pₜ = 2M/w₁ + ((w₂/n)/w₁)P_{t+1}`. -/
theorem ls_ex95_step {w₁ w₂ M N₀ n a b : ℝ} {t : ℕ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hM : 0 < M)
    (hN₀ : 0 < N₀) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) :
    lsMoneyOpt Real.log a⁻¹ b⁻¹ w₁ w₂ (M / (N₀ * n ^ t)) ↔
      N₀ * n ^ t * a = 2 * M / w₁ + w₂ / n / w₁ * (N₀ * n ^ (t + 1) * b) := by
  have hNt : 0 < N₀ * n ^ t := by positivity
  rw [ls_log_money_opt (inv_pos.2 ha) (inv_pos.2 hb) (div_pos hM hNt) hw₂,
    ← eq_9_4_7 hw₁ (by positivity : 0 < N₀ * n ^ t * a)]
  have e1 : a⁻¹ * (M / (N₀ * n ^ t)) = M / (N₀ * n ^ t * a) := by field_simp
  have e2 : a⁻¹ / b⁻¹ * w₂ = N₀ * n ^ (t + 1) * b / (N₀ * n ^ t * a) * (w₂ / n) := by
    rw [pow_succ]; field_simp
  rw [e1, e2]

/-- **Exercise 9.4(b): the stationary monetary equilibrium** (LS, p. 368). For `n ≥ 1`,
`0 < w₂ < w₁`, `M, N₀ > 0`: the value of currency `νₜ = xNₜ/M` with constant real balances per
young `x = ½(w₁ − w₂/n) > 0` is an equilibrium; its return on currency is `ν_{t+1}/νₜ = n`. -/
theorem exercise_9_4_b {w₁ w₂ M N₀ n : ℝ} (hw₂ : 0 < w₂) (hw : w₂ < w₁) (hM : 0 < M)
    (hN₀ : 0 < N₀) (hn : 1 ≤ n) :
    0 < (w₁ - w₂ / n) / 2 ∧
      lsEx94Equilibrium w₁ w₂ M N₀ n (fun t => (w₁ - w₂ / n) / 2 * (N₀ * n ^ t) / M) ∧
      ∀ t, (w₁ - w₂ / n) / 2 * (N₀ * n ^ (t + 1)) / M /
        ((w₁ - w₂ / n) / 2 * (N₀ * n ^ t) / M) = n := by
  have hn0 : 0 < n := by linarith
  have hw₁ : 0 < w₁ := hw₂.trans hw
  have hx : 0 < (w₁ - w₂ / n) / 2 := by
    have : w₂ / n ≤ w₂ := div_le_self hw₂.le hn
    linarith
  have hne : w₁ * n - w₂ ≠ 0 := by nlinarith
  refine ⟨hx, ⟨fun t _ => by positivity, fun t _ => ?_⟩, fun t => ?_⟩
  · have hν : ∀ k : ℕ, 0 < (w₁ - w₂ / n) / 2 * (N₀ * n ^ k) / M := fun k => by positivity
    have hm : 0 < M / (N₀ * n ^ t) := by positivity
    rw [ls_log_money_opt (hν t) (hν (t + 1)) hm hw₂]
    have e1 : (w₁ - w₂ / n) / 2 * (N₀ * n ^ t) / M * (M / (N₀ * n ^ t)) = (w₁ - w₂ / n) / 2 := by
      field_simp
    have e2 : (w₁ - w₂ / n) / 2 * (N₀ * n ^ t) / M / ((w₁ - w₂ / n) / 2 * (N₀ * n ^ (t + 1)) / M)
        = 1 / n := by
      rw [pow_succ]; field_simp
    rw [e1, e2]
    ring
  · rw [pow_succ]
    field_simp

/-- **No positive solution of (9.4.7) when `w₂ ≥ w₁`** (LS, Exercises 9.5, 9.9, 9.10). For `M > 0`
and `0 < w₁ ≤ w₂`, no sequence with `Pₜ > 0` (`t ≥ 1`) solves `Pₜ = 2M/w₁ + (w₂/w₁)P_{t+1}`. -/
theorem ls_ex_947_none {M w₁ w₂ : ℝ} {P : ℕ → ℝ} (hM : 0 < M) (hw₁ : 0 < w₁) (hw : w₁ ≤ w₂)
    (hpos : ∀ t ≥ 1, 0 < P t) (hrec : ∀ t ≥ 1, P t = 2 * M / w₁ + w₂ / w₁ * P (t + 1)) :
    False := by
  have hw₂ : 0 < w₂ := hw₁.trans_le hw
  have hρ : 1 ≤ w₂ / w₁ := by rw [le_div_iff₀ hw₁]; linarith
  -- each step lowers `P` by at least `2M/w₁`
  have hdrop : ∀ k : ℕ, P (k + 1) ≤ P 1 - k * (2 * M / w₁) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hrec (k + 1) (by omega)
      have h2 := hpos (k + 1 + 1) (by omega)
      have : P (k + 1 + 1) ≤ w₂ / w₁ * P (k + 1 + 1) := by nlinarith
      push_cast
      linarith
  have hd : 0 < 2 * M / w₁ := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (P 1 / (2 * M / w₁))
  rw [div_lt_iff₀ hd] at hk
  have := hdrop k
  have := hpos (k + 1) (by omega)
  linarith

/-- **Exercise 9.5(c): all equilibria with valued currency** (LS, p. 368). For `M, N₀, n > 0` and
`0 < w₂ < nw₁`, positive prices `p` are an equilibrium iff `Pₜ = N₀nᵗpₜ` equals
`2M/(w₁(1 − (w₂/n)/w₁)) + c(w₁/(w₂/n))ᵗ` for some `c ≥ 0`. -/
theorem exercise_9_5_c {w₁ w₂ M N₀ n : ℝ} {p : ℕ → ℝ} (hw₂ : 0 < w₂) (hM : 0 < M)
    (hN₀ : 0 < N₀) (hn : 0 < n) (hw : w₂ / n < w₁) (hp : ∀ t ≥ 1, 0 < p t) :
    lsEx94Equilibrium w₁ w₂ M N₀ n (fun t => (p t)⁻¹) ↔
      ∃ c, 0 ≤ c ∧ ∀ t ≥ 1, N₀ * n ^ t * p t =
        2 * M / (w₁ * (1 - w₂ / n / w₁)) + c * (w₁ / (w₂ / n)) ^ t := by
  have hw₂n : 0 < w₂ / n := div_pos hw₂ hn
  have hw₁ : 0 < w₁ := hw₂n.trans hw
  rw [← eq_9_4_8 (p := fun t => N₀ * n ^ t * p t) hM hw hw₂n]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun t ht => by have := hp t ht; positivity, fun t ht => ?_⟩
    exact (ls_ex95_step hw₁ hw₂ hM hN₀ hn (hp t ht) (hp (t + 1) (by omega))).1 (h t ht)
  · rintro ⟨-, h⟩
    exact ⟨fun t ht => (inv_pos.2 (hp t ht)).le, fun t ht =>
      (ls_ex95_step hw₁ hw₂ hM hN₀ hn (hp t ht) (hp (t + 1) (by omega))).2 (h t ht)⟩

/-- **Exercise 9.5(c): no valued currency when `nw₁ ≤ w₂`** (LS, p. 368). -/
theorem exercise_9_5_c_none {w₁ w₂ M N₀ n : ℝ} {p : ℕ → ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hM : 0 < M) (hN₀ : 0 < N₀) (hn : 0 < n) (hw : w₁ ≤ w₂ / n) (hp : ∀ t ≥ 1, 0 < p t) :
    ¬ lsEx94Equilibrium w₁ w₂ M N₀ n (fun t => (p t)⁻¹) := by
  rintro ⟨-, h⟩
  exact ls_ex_947_none (P := fun t => N₀ * n ^ t * p t) hM hw₁ hw
    (fun t ht => by have := hp t ht; positivity) fun t ht =>
      (ls_ex95_step hw₁ hw₂ hM hN₀ hn (hp t ht) (hp (t + 1) (by omega))).1 (h t ht)

/-- **Exercise 9.5(d): limiting returns** (LS, p. 368). Along `Pₜ = P + cρᵗ` with `ρ = nw₁/w₂ > 1`
(so `ρ = w₁/(w₂/n)`), the return on currency is `ν_{t+1}/νₜ = pₜ/p_{t+1} = nPₜ/P_{t+1}`. It is
`n` for `c = 0` and tends to the autarky interest rate `n/ρ = w₂/w₁` for every `c > 0`. -/
theorem exercise_9_5_d {w₁ w₂ n P c : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hn : 0 < n)
    (hρ : 1 < n * w₁ / w₂) (hP : 0 < P) (hc : 0 < c) :
    (∀ t : ℕ, n * ((P + 0 * (n * w₁ / w₂) ^ t) / (P + 0 * (n * w₁ / w₂) ^ (t + 1))) = n) ∧
      Tendsto (fun t : ℕ => n * ((P + c * (n * w₁ / w₂) ^ t) /
        (P + c * (n * w₁ / w₂) ^ (t + 1)))) atTop (𝓝 (w₂ / w₁)) := by
  refine ⟨fun t => by rw [zero_mul, zero_mul, add_zero, div_self hP.ne', mul_one], ?_⟩
  have key : ∀ ρ : ℝ, 1 < ρ → Tendsto (fun t : ℕ => n * ((P + c * ρ ^ t) /
      (P + c * ρ ^ (t + 1)))) atTop (𝓝 (n * ((0 + c) / (0 + c * ρ)))) := by
    intro ρ hρ1
    have hρ0 : 0 < ρ := by linarith
    have e : ∀ t : ℕ, n * ((P + c * ρ ^ t) / (P + c * ρ ^ (t + 1))) =
        n * ((P * (1 / ρ) ^ t + c) / (P * (1 / ρ) ^ t + c * ρ)) := by
      intro t
      have : 0 < ρ ^ t := pow_pos hρ0 t
      rw [one_div_pow, pow_succ]
      field_simp
    simp only [e]
    have h0 : Tendsto (fun t : ℕ => P * (1 / ρ) ^ t) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / ρ)
        ((div_lt_one hρ0).2 hρ1)
      simpa using this.const_mul P
    exact ((h0.add tendsto_const_nhds).div (h0.add tendsto_const_nhds)
      (by positivity)).const_mul n
  have hlim : n * ((0 + c) / (0 + c * (n * w₁ / w₂))) = w₂ / w₁ := by field_simp; ring
  rw [← hlim]
  exact key _ hρ

/-- **Utility rises with the return** (LS, Exercise 9.5(e)). With log utility and endowment
`(w₁, w₂)`, the optimum at gross return `R` is `c₁ = ½(w₁ + w₂/R)`, `c₂ = Rc₁`; for
`w₂/w₁ ≤ R < R'` (nonnegative saving) the utility at `R` is strictly below that at `R'`. -/
theorem ls_ex_log_value_mono {w₁ w₂ R R' : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hR : w₂ / w₁ ≤ R)
    (hRR : R < R') :
    Real.log ((w₁ + w₂ / R) / 2) + Real.log (R * ((w₁ + w₂ / R) / 2)) <
      Real.log ((w₁ + w₂ / R') / 2) + Real.log (R' * ((w₁ + w₂ / R') / 2)) := by
  have hR0 : 0 < R := (div_pos hw₂ hw₁).trans_le hR
  have hR'0 : 0 < R' := hR0.trans hRR
  rw [← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_lt_log (by positivity)
  have hRw : w₂ ≤ R * w₁ := by rwa [div_le_iff₀ hw₁] at hR
  have e : ∀ r, 0 < r → (w₁ + w₂ / r) / 2 * (r * ((w₁ + w₂ / r) / 2)) =
      (r * w₁ + w₂) ^ 2 / (4 * r) := fun r hr => by field_simp; ring
  rw [e R hR0, e R' hR'0, div_lt_div_iff₀ (by positivity) (by positivity)]
  -- `R(R'w₁ + w₂)² − R'(Rw₁ + w₂)² = (R' − R)(RR'w₁² − w₂²)`
  have key : (R * w₁ + w₂) ^ 2 * (4 * R') < (R' * w₁ + w₂) ^ 2 * (4 * R) ↔
      0 < (R' - R) * (R * R' * w₁ ^ 2 - w₂ ^ 2) := by
    constructor <;> intro h <;> nlinarith
  rw [key]
  apply mul_pos (by linarith)
  have : w₂ * w₂ < (R * w₁) * (R' * w₁) :=
    mul_lt_mul' hRw (by nlinarith) hw₂.le (by positivity)
  nlinarith

/-- **Exercise 9.5(e): the Pareto ranking** (LS, p. 369). For `0 < w₂ < w₁`, `n, M, N₀ > 0` with
`ρ = nw₁/w₂ > 1`, `P = 2M/(w₁(1 − (w₂/n)/w₁))` and `0 ≤ c < c'`: generation `t`'s return
`Rₜ(k) = nPₜ(k)/P_{t+1}(k)`, `Pₜ(k) = P + kρᵗ`, is higher under `c`, both exceed `w₂/w₁`, so
every generation is strictly better off under `c`; so are the initial old, who consume
`w₂ + M/(N₀p₁) = w₂ + nM/P₁`. The stationary equilibrium `c = 0` Pareto dominates all others. -/
theorem exercise_9_5_e {w₁ w₂ n M c c' : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hn : 0 < n)
    (hM : 0 < M) (hρ : 1 < n * w₁ / w₂) (hc : 0 ≤ c) (hcc : c < c') :
    let ρ := n * w₁ / w₂
    let P := 2 * M / (w₁ * (1 - w₂ / n / w₁))
    let R := fun (k : ℝ) (t : ℕ) => n * ((P + k * ρ ^ t) / (P + k * ρ ^ (t + 1)))
    let U := fun r : ℝ => Real.log ((w₁ + w₂ / r) / 2) + Real.log (r * ((w₁ + w₂ / r) / 2))
    (∀ t, w₂ / w₁ < R c' t ∧ R c' t < R c t ∧ U (R c' t) < U (R c t)) ∧
      w₂ + n * M / (P + c' * ρ ^ 1) < w₂ + n * M / (P + c * ρ ^ 1) := by
  intro ρ P R U
  have hρ0 : 0 < ρ := by linarith
  have hwn : w₂ / n < w₁ := by
    rw [div_lt_iff₀ hn]; rw [lt_div_iff₀ hw₂] at hρ; linarith
  have hP : 0 < P := by
    have : 0 < 1 - w₂ / n / w₁ := by rw [sub_pos, div_lt_one hw₁]; exact hwn
    positivity
  have hc' : 0 < c' := hc.trans_lt hcc
  have h1 := fun t => ls_ex_return_order hP hρ hc hcc t
  have h2 := fun t => ls_ex_return_order hP hρ hc'.le (lt_add_one c') t
  have hlow : n * (1 / ρ) = w₂ / w₁ := by simp only [ρ]; field_simp
  refine ⟨fun t => ?_, ?_⟩
  · have a1 : w₂ / w₁ < R c' t := by
      rw [← hlow]; exact mul_lt_mul_of_pos_left (h2 t).2 hn
    have a2 : R c' t < R c t := mul_lt_mul_of_pos_left (h1 t).1 hn
    exact ⟨a1, a2, ls_ex_log_value_mono hw₁ hw₂ a1.le a2⟩
  · have : n * M / (P + c' * ρ ^ 1) < n * M / (P + c * ρ ^ 1) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
    linarith

end LS.OverlappingGenerations
