/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOverlappingGenerations.Money
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Slope

/-!
# Optimality and the existence of monetary equilibria (Wallace 1980)

LS, §9.7, pp. 351–358. Population `Nₜ = nN_{t−1}`, endowment `(y₁, y₂)` when young and old,
money `Mₜ = zM_{t−1}` with lump-sum transfers to the old, utility `u(c₁, c₂)` with marginal rate
of substitution `θ = u₁/u₂`, `θ_aut = θ(y₁, y₂)`.

**Hypotheses and departures.** For a general `u` we work with the two objects the book's proofs
use, as explicit hypotheses with a proved log-utility instance:
* the MRS `θ`, strictly decreasing in `c₁` and strictly increasing in `c₂` (the book derives the
  inequality in (9.7.4) from normality of both goods; we assume this monotonicity), continuous,
  and `θ(c₁, y₂) → ∞` as `c₁ → 0`; a monetary equilibrium (`lsWallaceMonetary`) is defined by its
  first-order characterisation (9.7.4)–(9.7.5) in real balances `m̂ₜ`; for log utility the
  first-order condition is equivalent to household optimality (`ls_wallace_log_foc`);
* for optimality, the indifference curve `c₂ = h(c₁)` through a stationary bundle `b`, strictly
  convex with slope `−θ(b)` at `b` (the book's `h'' > 0`, `h' = −θ`).

Results.
* (9.7.5) (`eq_9_7_5`); the inequality in (9.7.4) (`eq_9_7_4_ineq`); (9.7.6) (`eq_9_7_6`).
* **Proposition 1**: a monetary equilibrium exists iff `θ_aut z < n` (`ls_wallace_existence`);
  the stationary `m̂` is unique (`ls_wallace_mhat_unique`). Our necessity proof needs no case
  split: `m̂_{t+1}/m̂ₜ` is bounded below by `zθ(y₁ − m̂₁, y₂ + nm̂₁)/n > 1`.
* (9.7.9) with `f` strictly increasing, positive, `f → 0` (`eq_9_7_9`); (9.7.10)–(9.7.12)
  (`eq_9_7_12`); (9.7.15)–(9.7.17) (`eq_9_7_15`, `eq_9_7_17`).
* The stationary optimality criterion: with `b` on the feasibility line and `θ(b)` the slope of
  its indifference curve, the stationary allocation `b` (initial old `b₂`) is Pareto optimal iff
  `θ(b) ≥ n` (`ls_wallace_stationary_optimal_iff`).
* **Proposition 2**: autarky is optimal iff `θ_aut ≥ n` (`ls_wallace_autarky_optimal_iff`).
* **Proposition 3**: given `θ_aut z < n`, the `m̂` equilibrium is optimal iff `z ≤ 1`
  (`ls_wallace_mhat_optimal_iff`). (The book proves necessity by revealed preference against the
  best point of (9.7.15); we use the same perturbation as in Proposition 2's necessity.)
* Log utility: all hypotheses hold (`ls_log_theta_hyps`, `ls_log_indiff`); the propositions read
  `y₂z < ny₁`, `y₂/y₁ ≥ n`, `z ≤ 1` (`ls_wallace_log_existence`, `ls_wallace_log_optimal_iff`);
  Wallace's remarks (p. 357): optimal with inflation (`ls_wallace_example_inflation`), nonoptimal
  with constant prices (`ls_wallace_example_constant_prices`), and with `z = 1` a monetary
  equilibrium exists iff autarky is nonoptimal (`ls_wallace_log_z_one`).
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- LS, (9.7.5), p. 352: with `M_{t+1} = zMₜ`, `N_{t+1} = nNₜ` and `m̂ₜ = Mₜ/(Nₜpₜ)`,
`pₜ/p_{t+1} = (n/z)(m̂_{t+1}/m̂ₜ)`. -/
theorem eq_9_7_5 {z n M₀ N₀ p₀ p₁ : ℝ} (hz : 0 < z) (hn : 0 < n) (hM : 0 < M₀) (hN : 0 < N₀)
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) :
    p₀ / p₁ = n * ((z * M₀) / ((n * N₀) * p₁)) / (z * (M₀ / (N₀ * p₀))) := by
  field_simp

/-- LS, (9.7.4), p. 352: a monetary equilibrium in real balances `m̂ₜ ∈ (0, y₁)`: the first-order
condition `θ(y₁ − m̂ₜ, y₂ + nm̂_{t+1}) = pₜ/p_{t+1}` with the return (9.7.5). -/
def lsWallaceMonetary (θ : ℝ → ℝ → ℝ) (n z y₁ y₂ : ℝ) (m : ℕ → ℝ) : Prop :=
  (∀ t ≥ 1, 0 < m t ∧ m t < y₁) ∧
    ∀ t ≥ 1, θ (y₁ - m t) (y₂ + n * m (t + 1)) = n * m (t + 1) / (z * m t)

/-- **The inequality in (9.7.4)** (LS, p. 352). If `θ` decreases in `c₁` and increases in `c₂`,
any `c₁ < y₁`, `c₂ > y₂` has `θ(c₁, c₂) > θ_aut`. -/
theorem eq_9_7_4_ineq {θ : ℝ → ℝ → ℝ} {y₁ y₂ c₁ c₂ : ℝ}
    (hθ1 : ∀ a a' b, 0 < a → a < a' → 0 < b → θ a' b < θ a b)
    (hθ2 : ∀ a b b', 0 < a → 0 < b → b < b' → θ a b < θ a b') (hy₂ : 0 < y₂)
    (h1 : 0 < c₁) (h1' : c₁ < y₁) (h2 : y₂ < c₂) : θ y₁ y₂ < θ c₁ c₂ :=
  (hθ2 y₁ y₂ c₂ (h1.trans h1') hy₂ h2).trans (hθ1 c₁ y₁ c₂ h1 h1' (hy₂.trans h2))

/-- Weak monotonicity of `θ` from the strict hypotheses. -/
theorem ls_theta_mono {θ : ℝ → ℝ → ℝ} (hθ1 : ∀ a a' b, 0 < a → a < a' → 0 < b → θ a' b < θ a b)
    (hθ2 : ∀ a b b', 0 < a → 0 < b → b < b' → θ a b < θ a b') {a a' b b' : ℝ} (ha : 0 < a)
    (haa : a ≤ a') (hb : 0 < b) (hbb : b ≤ b') : θ a' b ≤ θ a b' := by
  have h1 : θ a' b ≤ θ a b := by
    rcases eq_or_lt_of_le haa with h | h
    · rw [h]
    · exact (hθ1 a a' b ha h hb).le
  have h2 : θ a b ≤ θ a b' := by
    rcases eq_or_lt_of_le hbb with h | h
    · rw [h]
    · exact (hθ2 a b b' ha hb h).le
  exact h1.trans h2

/-- **(9.7.6)** (LS, p. 352). In a monetary equilibrium `m̂_{t+1}/m̂ₜ > zθ_aut/n`. -/
theorem eq_9_7_6 {θ : ℝ → ℝ → ℝ} {n z y₁ y₂ : ℝ} {m : ℕ → ℝ}
    (hθ1 : ∀ a a' b, 0 < a → a < a' → 0 < b → θ a' b < θ a b)
    (hθ2 : ∀ a b b', 0 < a → 0 < b → b < b' → θ a b < θ a b') (hn : 0 < n) (hz : 0 < z)
    (hy₂ : 0 < y₂) (he : lsWallaceMonetary θ n z y₁ y₂ m) :
    ∀ t ≥ 1, z * θ y₁ y₂ / n < m (t + 1) / m t := by
  intro t ht
  obtain ⟨hm, hfoc⟩ := he
  have hmt := hm t ht
  have hmt1 := hm (t + 1) (by omega)
  have hi := eq_9_7_4_ineq (y₁ := y₁) (y₂ := y₂) (c₁ := y₁ - m t) (c₂ := y₂ + n * m (t + 1))
    hθ1 hθ2 hy₂
    (by linarith [hmt.2]) (by linarith [hmt.1]) (by nlinarith [hmt1.1])
  rw [hfoc t ht, lt_div_iff₀ (mul_pos hz hmt.1)] at hi
  rw [div_lt_div_iff₀ hn hmt.1]
  linarith

/-- **Proposition 1, necessity** (LS, pp. 352–353). If a monetary equilibrium exists then
`θ_aut z < n`. -/
theorem ls_wallace_necessity {θ : ℝ → ℝ → ℝ} {n z y₁ y₂ : ℝ} {m : ℕ → ℝ}
    (hθ1 : ∀ a a' b, 0 < a → a < a' → 0 < b → θ a' b < θ a b)
    (hθ2 : ∀ a b b', 0 < a → 0 < b → b < b' → θ a b < θ a b') (hn : 0 < n) (hz : 0 < z)
    (hy₂ : 0 < y₂) (he : lsWallaceMonetary θ n z y₁ y₂ m) : θ y₁ y₂ * z < n := by
  by_contra hge
  push Not at hge
  obtain ⟨hm, hfoc⟩ := he
  have h6 := eq_9_7_6 hθ1 hθ2 hn hz hy₂ ⟨hm, hfoc⟩
  have hge1 : 1 ≤ z * θ y₁ y₂ / n := by rw [le_div_iff₀ hn]; linarith
  -- real balances increase
  have hinc : ∀ t ≥ 1, m t < m (t + 1) := fun t ht => by
    have := h6 t ht
    have hmt := (hm t ht).1
    rw [lt_div_iff₀ hmt] at this
    nlinarith
  have hge_m1 : ∀ k, m 1 ≤ m (k + 1) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hinc (k + 1) (by omega)).le
  -- a uniform growth factor `ρ > 1`
  have hm1 := hm 1 le_rfl
  set K := θ (y₁ - m 1) (y₂ + n * m 1) with hK
  have hKa : θ y₁ y₂ < K := eq_9_7_4_ineq hθ1 hθ2 hy₂ (by linarith) (by linarith)
    (by nlinarith)
  set ρ := z * K / n with hρ
  have hρ1 : 1 < ρ := by
    rw [hρ, lt_div_iff₀ hn]; nlinarith
  have hstep : ∀ k, ρ * m (k + 1) ≤ m (k + 1 + 1) := by
    intro k
    have hmk := hm (k + 1) (by omega)
    have hθk : K ≤ θ (y₁ - m (k + 1)) (y₂ + n * m (k + 1 + 1)) := by
      refine ls_theta_mono hθ1 hθ2 (by linarith [hmk.2]) (by linarith [hge_m1 k]) (by nlinarith)
        ?_
      have := hge_m1 (k + 1)
      nlinarith
    rw [hfoc (k + 1) (by omega)] at hθk
    rw [le_div_iff₀ (mul_pos hz hmk.1)] at hθk
    rw [hρ]
    have : z * K / n * m (k + 1) = (K * (z * m (k + 1))) / n := by ring
    rw [this, div_le_iff₀ hn]
    linarith
  have hpow : ∀ k, ρ ^ k * m 1 ≤ m (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc ρ ^ (k + 1) * m 1 = ρ * (ρ ^ k * m 1) := by ring
        _ ≤ ρ * m (k + 1) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ m (k + 1 + 1) := hstep k
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hρ1).eventually_gt_atTop
    (y₁ / m 1)).exists
  rw [div_lt_iff₀ hm1.1] at hk
  linarith [hpow k, (hm (k + 1) (by omega)).2]

/-- **Proposition 1, sufficiency: the `m̂` equilibrium** (LS, p. 353). If `θ_aut z < n`, there is
`m̂ ∈ (0, y₁)` with `θ(y₁ − m̂, y₂ + nm̂) = n/z`, and constant real balances `m̂` form a monetary
equilibrium. -/
theorem ls_wallace_sufficiency {θ : ℝ → ℝ → ℝ} {n z y₁ y₂ : ℝ}
    (hθ2 : ∀ a b b', 0 < a → 0 < b → b < b' → θ a b < θ a b') (hn : 0 < n) (hz : 0 < z)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hcont : ContinuousOn (fun x => θ (y₁ - x) (y₂ + n * x)) (Set.Ico 0 y₁))
    (hinf : ∀ K, ∃ δ > 0, ∀ c, 0 < c → c < δ → K < θ c y₂) (h : θ y₁ y₂ * z < n) :
    ∃ mh, 0 < mh ∧ mh < y₁ ∧ θ (y₁ - mh) (y₂ + n * mh) = n / z ∧
      lsWallaceMonetary θ n z y₁ y₂ (fun _ => mh) := by
  obtain ⟨δ, hδ, hK⟩ := hinf (n / z)
  set c := min δ y₁ / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcδ : c < δ := by have := min_le_left δ y₁; rw [hc]; linarith
  have hcy : c < y₁ := by have := min_le_right δ y₁; rw [hc]; linarith
  set x₁ := y₁ - c
  have hx₁ : 0 ≤ x₁ := by simp only [x₁]; linarith
  have hθx₁ : n / z < θ (y₁ - x₁) (y₂ + n * x₁) := by
    have h1 := hK c hc0 hcδ
    have e : y₁ - x₁ = c := by simp only [x₁]; ring
    rw [e]
    rcases eq_or_lt_of_le (show y₂ ≤ y₂ + n * x₁ by nlinarith) with h2 | h2
    · rw [← h2]; exact h1
    · exact h1.trans (hθ2 c y₂ _ hc0 hy₂ h2)
  have hθ0 : θ (y₁ - 0) (y₂ + n * 0) < n / z := by
    simp only [sub_zero, mul_zero, add_zero]
    rw [lt_div_iff₀ hz]; exact h
  have hivt := intermediate_value_Icc hx₁ (hcont.mono (fun x hx => ⟨hx.1, by
    simp only [x₁] at hx; linarith [hx.2]⟩))
  obtain ⟨mh, ⟨hm0, hm1⟩, hmh⟩ := hivt ⟨hθ0.le, hθx₁.le⟩
  simp only at hmh
  have hmh0 : 0 < mh := by
    rcases eq_or_lt_of_le hm0 with h0 | h0
    · rw [← h0] at hmh; linarith
    · exact h0
  have hmy : mh < y₁ := by simp only [x₁] at hm1; linarith
  refine ⟨mh, hmh0, hmy, hmh, fun t _ => ⟨hmh0, hmy⟩, fun t _ => ?_⟩
  simp only
  rw [hmh]
  field_simp

/-- **Proposition 1** (LS, p. 352). Under the hypotheses on `θ`, a monetary equilibrium exists iff
`θ_aut z < n`. -/
theorem ls_wallace_existence {θ : ℝ → ℝ → ℝ} {n z y₁ y₂ : ℝ}
    (hθ1 : ∀ a a' b, 0 < a → a < a' → 0 < b → θ a' b < θ a b)
    (hθ2 : ∀ a b b', 0 < a → 0 < b → b < b' → θ a b < θ a b') (hn : 0 < n) (hz : 0 < z)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hcont : ContinuousOn (fun x => θ (y₁ - x) (y₂ + n * x)) (Set.Ico 0 y₁))
    (hinf : ∀ K, ∃ δ > 0, ∀ c, 0 < c → c < δ → K < θ c y₂) :
    (∃ m, lsWallaceMonetary θ n z y₁ y₂ m) ↔ θ y₁ y₂ * z < n := by
  constructor
  · rintro ⟨m, hm⟩; exact ls_wallace_necessity hθ1 hθ2 hn hz hy₂ hm
  · intro h
    obtain ⟨mh, -, -, -, hm⟩ := ls_wallace_sufficiency hθ2 hn hz hy₁ hy₂ hcont hinf h
    exact ⟨_, hm⟩

/-- LS, p. 353: the MRS is strictly increasing in `m̂` along the feasibility line, so the
stationary `m̂` is unique. -/
theorem ls_wallace_mhat_unique {θ : ℝ → ℝ → ℝ} {n y₁ y₂ m₁ m₂ v : ℝ}
    (hθ1 : ∀ a a' b, 0 < a → a < a' → 0 < b → θ a' b < θ a b)
    (hθ2 : ∀ a b b', 0 < a → 0 < b → b < b' → θ a b < θ a b') (hn : 0 < n) (hy₂ : 0 < y₂)
    (h1 : 0 < m₁ ∧ m₁ < y₁) (h2 : 0 < m₂ ∧ m₂ < y₁)
    (e1 : θ (y₁ - m₁) (y₂ + n * m₁) = v) (e2 : θ (y₁ - m₂) (y₂ + n * m₂) = v) : m₁ = m₂ := by
  have key : ∀ a b, 0 < a → a < b → b < y₁ → θ (y₁ - a) (y₂ + n * a) < θ (y₁ - b) (y₂ + n * b) :=
    fun a b ha hab hb => (hθ1 (y₁ - b) (y₁ - a) (y₂ + n * a) (by linarith) (by linarith)
      (by nlinarith)).trans (hθ2 _ _ _ (by linarith) (by nlinarith) (by nlinarith))
  rcases lt_trichotomy m₁ m₂ with h | h | h
  · have := key _ _ h1.1 h h2.2; linarith
  · exact h
  · have := key _ _ h2.1 h h1.2; linarith

/-- LS, (9.7.7), p. 354: feasibility `nc_tᵗ + c_t^{t−1} ≤ ny₁ + y₂` with positive consumption;
`c₀` is the initial old's consumption, `(c₁ t, c₂ t)` generation `t`'s. -/
def lsWFeasible (n y₁ y₂ c₀ : ℝ) (c₁ c₂ : ℕ → ℝ) : Prop :=
  0 < c₀ ∧ (∀ t ≥ 1, 0 < c₁ t ∧ 0 < c₂ t) ∧ n * c₁ 1 + c₀ ≤ n * y₁ + y₂ ∧
    ∀ t ≥ 1, n * c₁ (t + 1) + c₂ t ≤ n * y₁ + y₂

/-- LS, p. 354: Pareto optimality (the initial old's welfare is increasing in `c₁⁰`). -/
def lsWParetoOptimal (u : ℝ → ℝ → ℝ) (n y₁ y₂ c₀ : ℝ) (c₁ c₂ : ℕ → ℝ) : Prop :=
  lsWFeasible n y₁ y₂ c₀ c₁ c₂ ∧
    ¬ ∃ d₀ d₁ d₂, lsWFeasible n y₁ y₂ d₀ d₁ d₂ ∧ c₀ ≤ d₀ ∧
      (∀ t ≥ 1, u (c₁ t) (c₂ t) ≤ u (d₁ t) (d₂ t)) ∧
      (c₀ < d₀ ∨ ∃ t ≥ 1, u (c₁ t) (c₂ t) < u (d₁ t) (d₂ t))

/-- LS, (9.7.15), p. 356: stationary feasibility `nc₁ + c₂ ≤ ny₁ + y₂` is
`c₁ + c₂/n ≤ y₁ + y₂/n`. -/
theorem eq_9_7_15 {n y₁ y₂ c₁ c₂ : ℝ} (hn : 0 < n) :
    n * c₁ + c₂ ≤ n * y₁ + y₂ ↔ c₁ + c₂ / n ≤ y₁ + y₂ / n := by
  constructor
  · intro h
    have : c₁ + c₂ / n = (n * c₁ + c₂) / n := by field_simp
    rw [this, div_le_iff₀ hn]
    have : (y₁ + y₂ / n) * n = n * y₁ + y₂ := by field_simp
    linarith
  · intro h
    have h' := mul_le_mul_of_nonneg_left h hn.le
    have e1 : n * (c₁ + c₂ / n) = n * c₁ + c₂ := by field_simp
    have e2 : n * (y₁ + y₂ / n) = n * y₁ + y₂ := by field_simp
    linarith

/-- **(9.7.16)–(9.7.17)** (LS, pp. 356–357). Consolidating (9.7.1)–(9.7.2) with real balances
`x = mₜᵗ/pₜ`, the stationary return `pₜ/p_{t+1} = n/z`, `zMₜ = M_{t+1}`, `N_{t+1} = nNₜ` and
`M_{t+1}/(p_{t+1}N_{t+1}) = m̂` gives `c₁ + (z/n)c₂ ≤ y₁ + (z/n)y₂ + (z − 1)m̂`. -/
theorem eq_9_7_17 {n z y₁ y₂ c₁ c₂ x Mt Nt pt1 mh : ℝ} (hn : 0 < n) (hz : 0 < z)
    (hN : 0 < Nt) (hp : 0 < pt1) (h1 : c₁ + x ≤ y₁)
    (h2 : c₂ ≤ y₂ + x * (n / z) + (z - 1) * Mt / (Nt * pt1))
    (hm : z * Mt / (pt1 * (n * Nt)) = mh) :
    c₁ + z / n * c₂ ≤ y₁ + z / n * y₂ + z / n * ((z - 1) * Mt / (Nt * pt1)) ∧
      c₁ + z / n * c₂ ≤ y₁ + z / n * y₂ + (z - 1) * mh := by
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ z / n)
  have e : z / n * (x * (n / z)) = x := by field_simp
  have h16 : c₁ + z / n * c₂ ≤ y₁ + z / n * y₂ + z / n * ((z - 1) * Mt / (Nt * pt1)) := by
    nlinarith
  refine ⟨h16, ?_⟩
  have e2 : z / n * ((z - 1) * Mt / (Nt * pt1)) = (z - 1) * mh := by
    rw [← hm]; field_simp
  linarith

/-- The tangent inequality for a strictly convex indifference curve: for `0 < c < b₁`,
`h(c) > b₂ + θ(b₁ − c)` when `h(b₁) = b₂`, `h'(b₁) = −θ`. -/
theorem ls_indiff_tangent {h : ℝ → ℝ} {b₁ b₂ θb c : ℝ} (hconv : StrictConvexOn ℝ (Set.Ioi 0) h)
    (hd : HasDerivAt h (-θb) b₁) (hhb : h b₁ = b₂) (hc : 0 < c) (hcb : c < b₁) :
    b₂ + θb * (b₁ - c) < h c := by
  have := hconv.slope_lt_of_hasDerivAt (Set.mem_Ioi.2 hc) (Set.mem_Ioi.2 (hc.trans hcb)) hcb hd
  rw [slope_def_field, hhb, div_lt_iff₀ (by linarith)] at this
  linarith

/-- **(9.7.9)** (LS, p. 355). With `f(e) = (h(b₁ − e) − h(b₁))/e + h'(b₁)`:
`h(c₁) = h(b₁) + (b₁ − c₁)[−h'(b₁) + f(b₁ − c₁)]` for `c₁ ≠ b₁`; `f` is strictly increasing and
positive on `(0, b₁)`, and `f(e) → 0` as `e → 0⁺` (the book's `f(0) = 0`). -/
theorem eq_9_7_9 {h : ℝ → ℝ} {b₁ b₂ θb : ℝ} (hb₁ : 0 < b₁)
    (hconv : StrictConvexOn ℝ (Set.Ioi 0) h) (hd : HasDerivAt h (-θb) b₁) (hhb : h b₁ = b₂) :
    (∀ c, c ≠ b₁ → h c = h b₁ + (b₁ - c) * (-(-θb) + ((h (b₁ - (b₁ - c)) - b₂) /
        (b₁ - c) - θb))) ∧
      StrictMonoOn (fun e => (h (b₁ - e) - b₂) / e - θb) (Set.Ioo 0 b₁) ∧
      (∀ e ∈ Set.Ioo 0 b₁, 0 < (h (b₁ - e) - b₂) / e - θb) ∧
      Tendsto (fun e => (h (b₁ - e) - b₂) / e - θb) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun c hc => ?_, fun e he e' he' hee => ?_, fun e he => ?_, ?_⟩
  · have : b₁ - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
    rw [sub_sub_cancel, hhb]
    field_simp
    ring
  · simp only
    have h1 := hconv.secant_strict_mono (a := b₁) (x := b₁ - e') (y := b₁ - e)
      (Set.mem_Ioi.2 hb₁) (Set.mem_Ioi.2 (by linarith [he'.2])) (Set.mem_Ioi.2 (by linarith [he.2]))
      (by linarith [he'.1]) (by linarith [he.1]) (by linarith)
    rw [hhb, show b₁ - e' - b₁ = -e' by ring, show b₁ - e - b₁ = -e by ring, div_neg, div_neg]
      at h1
    linarith
  · have := ls_indiff_tangent hconv hd hhb (show 0 < b₁ - e by linarith [he.2])
      (by linarith [he.1])
    rw [sub_pos, lt_div_iff₀ he.1]
    linarith
  · have hs := hasDerivAt_iff_tendsto_slope.1 hd
    have hmap : Tendsto (fun e : ℝ => b₁ - e) (𝓝[>] 0) (𝓝[≠] b₁) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Tendsto (fun e : ℝ => b₁ - e) (𝓝 0) (𝓝 b₁) := by
          simpa using (tendsto_const_nhds (x := b₁)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with e he
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_self]
        exact ne_of_gt he
    have h2 := (hs.comp hmap).neg.sub_const θb
    simp only [neg_neg, sub_self] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    simp only [Function.comp, slope_def_field, hhb, show b₁ - e - b₁ = -e by ring, div_neg,
      neg_neg]

/-- **(9.7.10)–(9.7.12)** (LS, p. 355). If generation `t` is no worse off than at `b`
(`h(c₁) ≤ c₂`) and the date-`(t+1)` feasibility holds, `ε = b₁ − c₁ ∈ (0, b₁)` and
`ε' = b₁ − c₁'`, then `nε' ≥ ε[θ + f(ε)]`. -/
theorem eq_9_7_12 {h : ℝ → ℝ} {n y₁ y₂ b₁ b₂ θb c₁ c₂ c₁' : ℝ}
    (hline : n * b₁ + b₂ = n * y₁ + y₂) (hε : 0 < b₁ - c₁) (hU : h c₁ ≤ c₂)
    (hf : n * c₁' + c₂ ≤ n * y₁ + y₂) :
    (b₁ - c₁) * (θb + ((h (b₁ - (b₁ - c₁)) - b₂) / (b₁ - c₁) - θb)) ≤ n * (b₁ - c₁') := by
  rw [sub_sub_cancel]
  have : (b₁ - c₁) * (θb + ((h c₁ - b₂) / (b₁ - c₁) - θb)) = h c₁ - b₂ := by
    field_simp; ring
  rw [this]
  linarith

/-- **The stationary optimality criterion** (LS, pp. 354–357). Let `b = (b₁, b₂) > 0` lie on the
feasibility line, `h` its indifference curve (strictly convex, `h(b₁) = b₂`, slope `−θ_b < 0`).
Then the stationary allocation `b` (the initial old consuming `b₂`) is Pareto optimal iff
`θ_b ≥ n`. -/
theorem ls_wallace_stationary_optimal_iff {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    {n y₁ y₂ b₁ b₂ θb : ℝ} (hn : 0 < n) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hline : n * b₁ + b₂ = n * y₁ + y₂)
    (hh1 : ∀ c₁ c₂, 0 < c₁ → 0 < c₂ → (u b₁ b₂ ≤ u c₁ c₂ ↔ h c₁ ≤ c₂))
    (hh2 : ∀ c₁, 0 < c₁ → 0 < h c₁ → u c₁ (h c₁) = u b₁ b₂) (hhb : h b₁ = b₂)
    (hconv : StrictConvexOn ℝ (Set.Ioi 0) h) (hd : HasDerivAt h (-θb) b₁) (hθb : 0 < θb) :
    lsWParetoOptimal u n y₁ y₂ b₂ (fun _ => b₁) (fun _ => b₂) ↔ n ≤ θb := by
  have hfeas : lsWFeasible n y₁ y₂ b₂ (fun _ => b₁) (fun _ => b₂) :=
    ⟨hb₂, fun _ _ => ⟨hb₁, hb₂⟩, hline.le, fun _ _ => hline.le⟩
  have htan : ∀ c, 0 < c → c ≤ b₁ → b₂ + θb * (b₁ - c) ≤ h c := fun c hc hcb => by
    rcases eq_or_lt_of_le hcb with h' | h'
    · rw [h', hhb]; simp
    · exact (ls_indiff_tangent hconv hd hhb hc h').le
  constructor
  · -- necessity: if `θ_b < n`, move along the indifference curve
    intro hPO
    by_contra hlt
    push Not at hlt
    have hs := hasDerivAt_iff_tendsto_slope.1 hd
    have hev : ∀ᶠ x in 𝓝[≠] b₁, -n < slope h b₁ x := hs.eventually (lt_mem_nhds (by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    set e := min δ b₁ / 2 with he_def
    have he0 : 0 < e := by positivity
    have heδ : e < δ := by have := min_le_left δ b₁; rw [he_def]; linarith
    have heb : e < b₁ := by have := min_le_right δ b₁; rw [he_def]; linarith
    have hd1 : dist (b₁ - e) b₁ < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith : b₁ - e - b₁ < 0)]; linarith
    have hne : b₁ - e ∈ ({b₁}ᶜ : Set ℝ) := by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; intro h'; linarith
    have hsl := hball hd1 hne
    rw [slope_def_field, hhb, show b₁ - e - b₁ = -e by ring, div_neg, neg_lt_neg_iff,
      div_lt_iff₀ he0] at hsl
    have hc2 : 0 < h (b₁ - e) := by
      have := htan (b₁ - e) (by linarith) (by linarith)
      nlinarith
    have hne0 : 0 < n * e := mul_pos hn he0
    apply hPO.2
    refine ⟨b₂ + n * e, fun _ => b₁ - e, fun _ => h (b₁ - e), ⟨by positivity,
      fun _ _ => ⟨by linarith, hc2⟩, by linarith, fun _ _ => by linarith⟩, by linarith,
      fun t _ => ?_, Or.inl (by linarith)⟩
    simp only
    rw [hh2 _ (by linarith) hc2]
  · -- sufficiency: a dominating allocation would need unbounded `ε`
    intro hle
    refine ⟨hfeas, ?_⟩
    rintro ⟨d₀, d₁, d₂, ⟨hd₀, hpos, hf1, hft⟩, h0, hU, hstrict⟩
    simp only at h0 hU hstrict
    set ε : ℕ → ℝ := fun t => b₁ - d₁ t with hε
    have hεlt : ∀ t ≥ 1, ε t < b₁ := fun t ht => by simp only [hε]; linarith [(hpos t ht).1]
    have hgen : ∀ t ≥ 1, h (d₁ t) ≤ d₂ t :=
      fun t ht => (hh1 _ _ (hpos t ht).1 (hpos t ht).2).1 (hU t ht)
    have hnext : ∀ t ≥ 1, d₂ t - b₂ ≤ n * ε (t + 1) := fun t ht => by
      simp only [hε]; linarith [hft t ht]
    have hfirst : d₀ - b₂ ≤ n * ε 1 := by simp only [hε]; linarith
    have hstep : ∀ t ≥ 1, 0 ≤ ε t → θb * ε t ≤ n * ε (t + 1) := fun t ht h0' => by
      have := htan (d₁ t) (hpos t ht).1 (by simp only [hε] at h0'; linarith)
      have := hgen t ht
      have := hnext t ht
      simp only [hε] at *
      linarith
    have hnn : ∀ k, 0 ≤ ε (k + 1) := by
      intro k
      induction k with
      | zero =>
        have : 0 ≤ n * ε 1 := by linarith
        exact nonneg_of_mul_nonneg_right (by linarith) hn
      | succ k ih =>
        have := hstep (k + 1) (by omega) ih
        exact nonneg_of_mul_nonneg_right (by nlinarith) hn
    have hmono : ∀ k, ε (k + 1) ≤ ε (k + 1 + 1) := fun k => by
      have := hstep (k + 1) (by omega) (hnn k)
      have : n * ε (k + 1) ≤ θb * ε (k + 1) := mul_le_mul_of_nonneg_right hle (hnn k)
      nlinarith
    -- some `ε_s > 0`
    obtain ⟨s, hs⟩ : ∃ s, 0 < ε (s + 1) := by
      rcases hstrict with h0' | ⟨t, ht, hlt⟩
      · have : 0 < n * ε 1 := by linarith
        exact ⟨0, pos_of_mul_pos_right this hn.le⟩
      · have hgt : h (d₁ t) < d₂ t := by
          rcases eq_or_lt_of_le (hgen t ht) with he | he
          · exfalso
            have := hh2 (d₁ t) (hpos t ht).1 (he ▸ (hpos t ht).2)
            rw [he] at this
            linarith
          · exact he
        obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
        refine ⟨k + 1, ?_⟩
        have hk0 : 0 ≤ b₁ - d₁ (k + 1) := hnn k
        have h1 := htan (d₁ (k + 1)) (hpos (k + 1) ht).1 (by linarith)
        have h2 : d₂ (k + 1) - b₂ ≤ n * (b₁ - d₁ (k + 1 + 1)) := hnext (k + 1) ht
        have h3 : 0 ≤ θb * (b₁ - d₁ (k + 1)) := mul_nonneg hθb.le hk0
        have : 0 < n * (b₁ - d₁ (k + 1 + 1)) := by linarith
        exact pos_of_mul_pos_right this hn.le
    -- geometric growth from `s` on
    have hge_s : ∀ k, ε (s + 1) ≤ ε (s + 1 + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => exact ih.trans (by rw [show s + 1 + (k + 1) = s + k + 1 + 1 by ring,
          show s + 1 + k = s + k + 1 by ring]; exact hmono (s + k))
    set es := ε (s + 1)
    have hesb : es < b₁ := hεlt (s + 1) (by omega)
    set F := (h (b₁ - es) - b₂) / es with hF
    have hFθ : θb < F := by
      have := ls_indiff_tangent hconv hd hhb (show 0 < b₁ - es by linarith) (by linarith)
      rw [hF, lt_div_iff₀ hs]; linarith
    have hFmono : ∀ e, es ≤ e → e < b₁ → F ≤ (h (b₁ - e) - b₂) / e := fun e hse heb => by
      rcases eq_or_lt_of_le hse with h' | h'
      · rw [hF, h']
      · have h1 := hconv.secant_strict_mono (a := b₁) (x := b₁ - e) (y := b₁ - es)
          (Set.mem_Ioi.2 hb₁) (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith))
          (by linarith) (by linarith) (by linarith)
        rw [hhb, show b₁ - e - b₁ = -e by ring, show b₁ - es - b₁ = -es by ring, div_neg,
          div_neg] at h1
        rw [hF]; linarith
    set ρ := F / n with hρ
    have hρ1 : 1 < ρ := by rw [hρ, lt_div_iff₀ hn]; linarith
    have hgrow : ∀ k, ρ * ε (s + 1 + k) ≤ ε (s + 1 + k + 1) := by
      intro k
      have hek := hge_s k
      have hlt := hεlt (s + 1 + k) (by omega)
      have hepos : 0 < ε (s + 1 + k) := hs.trans_le hek
      have h1 := hFmono _ hek hlt
      have h2 := hgen (s + 1 + k) (by omega)
      have h3 := hnext (s + 1 + k) (by omega)
      have e1 : b₁ - ε (s + 1 + k) = d₁ (s + 1 + k) := by simp only [hε]; ring
      rw [e1, le_div_iff₀ hepos] at h1
      rw [hρ, div_mul_eq_mul_div, div_le_iff₀ hn]
      nlinarith
    have hpow : ∀ k, ρ ^ k * es ≤ ε (s + 1 + k) := by
      intro k
      induction k with
      | zero => simp [es]
      | succ k ih =>
        calc ρ ^ (k + 1) * es = ρ * (ρ ^ k * es) := by ring
          _ ≤ ρ * ε (s + 1 + k) := mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ ε (s + 1 + k + 1) := hgrow k
          _ = ε (s + 1 + (k + 1)) := by ring_nf
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hρ1).eventually_gt_atTop
      (b₁ / es)).exists
    rw [div_lt_iff₀ hs] at hk
    linarith [hpow k, hεlt (s + 1 + k) (by omega)]

/-- **Proposition 2** (LS, p. 354). Autarky (`c = (y₁, y₂)`, initial old `y₂`) is Pareto optimal
iff `θ_aut ≥ n`, `θ_aut` the slope of the indifference curve through the endowment. -/
theorem ls_wallace_autarky_optimal_iff {u : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {n y₁ y₂ θa : ℝ}
    (hn : 0 < n) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hh1 : ∀ c₁ c₂, 0 < c₁ → 0 < c₂ → (u y₁ y₂ ≤ u c₁ c₂ ↔ h c₁ ≤ c₂))
    (hh2 : ∀ c₁, 0 < c₁ → 0 < h c₁ → u c₁ (h c₁) = u y₁ y₂) (hhb : h y₁ = y₂)
    (hconv : StrictConvexOn ℝ (Set.Ioi 0) h) (hd : HasDerivAt h (-θa) y₁) (hθa : 0 < θa) :
    lsWParetoOptimal u n y₁ y₂ y₂ (fun _ => y₁) (fun _ => y₂) ↔ n ≤ θa :=
  ls_wallace_stationary_optimal_iff hn hy₁ hy₂ rfl hh1 hh2 hhb hconv hd hθa

/-- **Proposition 3** (LS, p. 356). Let `m̂ ∈ (0, y₁)` be the stationary monetary equilibrium,
`θ(ĉ) = n/z` at `ĉ = (y₁ − m̂, y₂ + nm̂)` (the initial old consume `y₂ + nm̂`), and `h` the
indifference curve through `ĉ` with slope `−θ(ĉ)`. Then the `m̂` equilibrium is Pareto optimal iff
`z ≤ 1`. -/
theorem ls_wallace_mhat_optimal_iff {u : ℝ → ℝ → ℝ} {θ : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    {n z y₁ y₂ mh : ℝ} (hn : 0 < n) (hz : 0 < z) (hy₂ : 0 < y₂) (hm0 : 0 < mh) (hm1 : mh < y₁)
    (hfoc : θ (y₁ - mh) (y₂ + n * mh) = n / z)
    (hh1 : ∀ c₁ c₂, 0 < c₁ → 0 < c₂ →
      (u (y₁ - mh) (y₂ + n * mh) ≤ u c₁ c₂ ↔ h c₁ ≤ c₂))
    (hh2 : ∀ c₁, 0 < c₁ → 0 < h c₁ → u c₁ (h c₁) = u (y₁ - mh) (y₂ + n * mh))
    (hhb : h (y₁ - mh) = y₂ + n * mh) (hconv : StrictConvexOn ℝ (Set.Ioi 0) h)
    (hd : HasDerivAt h (-θ (y₁ - mh) (y₂ + n * mh)) (y₁ - mh)) :
    lsWParetoOptimal u n y₁ y₂ (y₂ + n * mh) (fun _ => y₁ - mh) (fun _ => y₂ + n * mh) ↔
      z ≤ 1 := by
  rw [hfoc] at hd
  rw [ls_wallace_stationary_optimal_iff hn (by linarith) (by positivity) (by ring) hh1 hh2 hhb
    hconv hd (by positivity), le_div_iff₀ hz]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Log utility: the MRS hypotheses** (LS, p. 351). `θ(c₁, c₂) = c₂/c₁` decreases in `c₁`,
increases in `c₂`, is continuous along the feasibility line on `[0, y₁)`, and tends to `∞` as
`c₁ → 0`. -/
theorem ls_log_theta_hyps {n y₁ y₂ : ℝ} (hy₂ : 0 < y₂) :
    (∀ a a' b : ℝ, 0 < a → a < a' → 0 < b → b / a' < b / a) ∧
      (∀ a b b' : ℝ, 0 < a → 0 < b → b < b' → b / a < b' / a) ∧
      ContinuousOn (fun x => (y₂ + n * x) / (y₁ - x)) (Set.Ico 0 y₁) ∧
      ∀ K, ∃ δ > 0, ∀ c, 0 < c → c < δ → K < y₂ / c := by
  refine ⟨fun a a' b ha haa hb => div_lt_div_of_pos_left hb ha haa,
    fun a b b' ha _ hbb => div_lt_div_of_pos_right hbb ha, ?_, fun K => ?_⟩
  · apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx; exact (sub_pos.2 hx.2).ne'
  · refine ⟨y₂ / (|K| + 1), by positivity, fun c hc hcδ => ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hcδ
    rw [lt_div_iff₀ hc]
    have : K ≤ |K| := le_abs_self K
    nlinarith [abs_nonneg K]

/-- **Log utility: the indifference curve** through `b > 0` is `h(c) = b₁b₂/c`, strictly convex
with slope `−b₂/b₁ = −θ(b)` at `b₁`. -/
theorem ls_log_indiff {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    (∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ →
      (Real.log b₁ + Real.log b₂ ≤ Real.log c₁ + Real.log c₂ ↔ b₁ * b₂ / c₁ ≤ c₂)) ∧
      (∀ c₁ : ℝ, 0 < c₁ → 0 < b₁ * b₂ / c₁ →
        Real.log c₁ + Real.log (b₁ * b₂ / c₁) = Real.log b₁ + Real.log b₂) ∧
      b₁ * b₂ / b₁ = b₂ ∧ StrictConvexOn ℝ (Set.Ioi 0) (fun c => b₁ * b₂ / c) ∧
      HasDerivAt (fun c => b₁ * b₂ / c) (-(b₂ / b₁)) b₁ := by
  have hK : 0 < b₁ * b₂ := mul_pos hb₁ hb₂
  refine ⟨fun c₁ c₂ h1 h2 => ?_, fun c₁ h1 _ => ?_, by field_simp, ?_, ?_⟩
  · rw [← Real.log_mul hb₁.ne' hb₂.ne', ← Real.log_mul h1.ne' h2.ne',
      Real.log_le_log_iff hK (mul_pos h1 h2), div_le_iff₀ h1, mul_comm c₂]
  · rw [← Real.log_mul h1.ne' (by positivity), ← Real.log_mul hb₁.ne' hb₂.ne']
    congr 1; field_simp
  · refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    simp only [Set.mem_Ioi, smul_eq_mul] at *
    have hxy' : 0 < (x - y) ^ 2 := by positivity
    rw [show a * (b₁ * b₂ / x) + b * (b₁ * b₂ / y) = b₁ * b₂ * (a / x + b / y) by ring,
      show b₁ * b₂ / (a * x + b * y) = b₁ * b₂ * (1 / (a * x + b * y)) by ring]
    apply mul_lt_mul_of_pos_left _ hK
    have hs : 0 < a * x + b * y := by positivity
    rw [div_lt_iff₀ hs]
    have : (a / x + b / y) * (a * x + b * y) = a ^ 2 + b ^ 2 + a * b * (x / y + y / x) := by
      field_simp; ring
    rw [this]
    have : 2 < x / y + y / x := by
      rw [div_add_div _ _ hy.ne' hx.ne', lt_div_iff₀ (by positivity)]
      nlinarith
    have hab2 : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
    nlinarith [mul_pos ha hb]
  · have := (hasDerivAt_inv hb₁.ne').const_mul (b₁ * b₂)
    convert this using 1
    · ext c; simp [div_eq_mul_inv]
    · field_simp

/-- **Log utility: the stationary criterion** (LS, pp. 354–357). For `u = ln c₁ + ln c₂`, a
positive stationary bundle on the feasibility line is Pareto optimal iff `b₂/b₁ ≥ n`. -/
theorem ls_wallace_log_optimal_iff {n y₁ y₂ b₁ b₂ : ℝ} (hn : 0 < n) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hline : n * b₁ + b₂ = n * y₁ + y₂) :
    lsWParetoOptimal (fun c₁ c₂ => Real.log c₁ + Real.log c₂) n y₁ y₂ b₂ (fun _ => b₁)
      (fun _ => b₂) ↔ n ≤ b₂ / b₁ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ls_log_indiff hb₁ hb₂
  exact ls_wallace_stationary_optimal_iff hn hb₁ hb₂ hline h1 h2 h3 h4 h5 (by positivity)

/-- **Proposition 1 for log utility** (LS, p. 352): a monetary equilibrium exists iff
`(y₂/y₁)z < n`. -/
theorem ls_wallace_log_existence {n z y₁ y₂ : ℝ} (hn : 0 < n) (hz : 0 < z) (hy₁ : 0 < y₁)
    (hy₂ : 0 < y₂) :
    (∃ m, lsWallaceMonetary (fun c₁ c₂ => c₂ / c₁) n z y₁ y₂ m) ↔ y₂ / y₁ * z < n := by
  obtain ⟨h1, h2, h3, h4⟩ := ls_log_theta_hyps (n := n) (y₁ := y₁) hy₂
  exact ls_wallace_existence h1 h2 hn hz hy₁ hy₂ h3 h4

/-- **The log first-order condition** (LS, (9.7.4), p. 352). For log utility, gross return
`R = pₜ/p_{t+1} > 0`, transfer `τ` with `y₂ + τ > 0`, and real balances `x > 0`: holding `x` is
optimal (over `x' ≥ 0`) iff `θ(y₁ − x, y₂ + τ + Rx) = R`. -/
theorem ls_wallace_log_foc {y₁ y₂ τ R x : ℝ} (hR : 0 < R) (hx : 0 < x) (hτ : 0 < y₂ + τ)
    (hc : 0 < y₁ - x) :
    lsMoneyOpt Real.log 1 R y₁ (y₂ + τ) x ↔ (y₂ + τ + R * x) / (y₁ - x) = R := by
  rw [ls_log_money_opt one_pos hR hx hτ, div_eq_iff hc.ne']
  constructor
  · intro h; field_simp at h; linarith
  · intro h; field_simp; linarith

/-- **Wallace's first remark** (LS, p. 357): an optimal monetary equilibrium with positive
inflation. Log utility, `y = (1, ¼)`, `n = ½`, `z = ¾` (`θ_aut < n < z ≤ 1`): `m̂ = 5/14` is the
stationary equilibrium, it is Pareto optimal, and `p_{t+1}/pₜ = z/n = 3/2 > 1`. -/
theorem ls_wallace_example_inflation :
    lsWallaceMonetary (fun c₁ c₂ => c₂ / c₁) (1 / 2) (3 / 4) 1 (1 / 4) (fun _ => 5 / 14) ∧
      lsWParetoOptimal (fun c₁ c₂ => Real.log c₁ + Real.log c₂) (1 / 2) 1 (1 / 4)
        (1 / 4 + 1 / 2 * (5 / 14)) (fun _ => 1 - 5 / 14) (fun _ => 1 / 4 + 1 / 2 * (5 / 14)) ∧
      (1 : ℝ) < (3 / 4) / (1 / 2) ∧ (1 / 4 : ℝ) / 1 < 1 / 2 ∧ (1 / 2 : ℝ) < 3 / 4 := by
  refine ⟨⟨fun _ _ => by norm_num, fun _ _ => by norm_num⟩,
    (ls_wallace_log_optimal_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
      (by norm_num), by norm_num, by norm_num, by norm_num⟩

/-- **Wallace's second remark** (LS, p. 357): a nonoptimal monetary equilibrium with a constant
price level. Log utility, `y = (1, ½)`, `z = n = 2 > 1 > θ_aut`: `m̂ = 1/6` is the stationary
equilibrium, `pₜ/p_{t+1} = n/z = 1`, and it is not Pareto optimal. -/
theorem ls_wallace_example_constant_prices :
    lsWallaceMonetary (fun c₁ c₂ => c₂ / c₁) 2 2 1 (1 / 2) (fun _ => 1 / 6) ∧
      ¬ lsWParetoOptimal (fun c₁ c₂ => Real.log c₁ + Real.log c₂) 2 1 (1 / 2)
        (1 / 2 + 2 * (1 / 6)) (fun _ => 1 - 1 / 6) (fun _ => 1 / 2 + 2 * (1 / 6)) ∧
      (2 : ℝ) / 2 = 1 := by
  refine ⟨⟨fun _ _ => by norm_num, fun _ _ => by norm_num⟩, ?_, by norm_num⟩
  rw [ls_wallace_log_optimal_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- **With `z = 1`** (LS, p. 356; log utility): a monetary equilibrium exists iff the
nonmonetary equilibrium (autarky) is not Pareto optimal. -/
theorem ls_wallace_log_z_one {n y₁ y₂ : ℝ} (hn : 0 < n) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    (∃ m, lsWallaceMonetary (fun c₁ c₂ => c₂ / c₁) n 1 y₁ y₂ m) ↔
      ¬ lsWParetoOptimal (fun c₁ c₂ => Real.log c₁ + Real.log c₂) n y₁ y₂ y₂ (fun _ => y₁)
        (fun _ => y₂) := by
  rw [ls_wallace_log_existence hn one_pos hy₁ hy₂,
    ls_wallace_log_optimal_iff hn hy₁ hy₂ rfl, mul_one, not_le]

/-- **With `z ≤ 1`** (LS, p. 357; log utility): whenever autarky is nonoptimal, the stationary
`m̂` equilibrium exists and is Pareto optimal. -/
theorem ls_wallace_log_z_le_one {n z y₁ y₂ : ℝ} (hn : 0 < n) (hz : 0 < z) (hz1 : z ≤ 1)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hna : ¬ lsWParetoOptimal (fun c₁ c₂ => Real.log c₁ + Real.log c₂) n y₁ y₂ y₂
      (fun _ => y₁) (fun _ => y₂)) :
    ∃ mh, 0 < mh ∧ mh < y₁ ∧ lsWallaceMonetary (fun c₁ c₂ => c₂ / c₁) n z y₁ y₂ (fun _ => mh) ∧
      lsWParetoOptimal (fun c₁ c₂ => Real.log c₁ + Real.log c₂) n y₁ y₂ (y₂ + n * mh)
        (fun _ => y₁ - mh) (fun _ => y₂ + n * mh) := by
  rw [ls_wallace_log_optimal_iff hn hy₁ hy₂ rfl, not_le] at hna
  obtain ⟨h1, h2, h3, h4⟩ := ls_log_theta_hyps (n := n) (y₁ := y₁) hy₂
  have hex : y₂ / y₁ * z < n := by
    have : y₂ / y₁ * z ≤ y₂ / y₁ := mul_le_of_le_one_right (by positivity) hz1
    linarith
  obtain ⟨mh, hm0, hm1, hfoc, hm⟩ := ls_wallace_sufficiency h2 hn hz hy₁ hy₂ h3 h4 hex
  refine ⟨mh, hm0, hm1, hm, ?_⟩
  rw [ls_wallace_log_optimal_iff hn (by linarith) (by positivity) (by ring), hfoc,
    le_div_iff₀ hz]
  nlinarith

end LS.OverlappingGenerations
