/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOverlappingGenerations.Money
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Equivalent setups: money, indexed bonds, time-0 debt

LS, §9.6, pp. 348–351. One young agent per date, endowment `(yₜᵗ, y_{t+1}ᵗ)`, government purchases
`gₜ`.

* Money-financed deficits (`lsMoneyFinanced`, (9.6.1)) and bond-financed deficits
  (`lsBondFinanced`, (9.6.2)). Setting `Bₜ = M_{t−1}/pₜ`, `Rₜ = pₜ/p_{t+1}` turns a money
  equilibrium into a bond equilibrium with the same allocation (`ls_money_to_bonds`; for `u`
  concave and increasing, so that the unrestricted bond choice agrees with the `M̃ ≥ 0` choice).
* Time-0 version: the saving problem with `qₜ⁰/q_{t+1}⁰ = Rₜ` is the bond problem
  (`ls_bondOpt_iff_saveOpt`); (9.6.4) is (9.6.2b) multiplied by `qₜ⁰` (`eq_9_6_4`); solving it
  forward with `q_{1+T}⁰B_{1+T} → 0` gives (9.6.3) (`eq_9_6_3`), so `Σ qₜ⁰gₜ > 0` forces
  `B₁ᵍ < 0` (`ls_9_6_3_neg`).
* Growth (§9.6.2): with `Nₜ = nN_{t−1}`, the money budget becomes (9.6.5) (`eq_9_6_5`); a steady
  state with `g = 0` has `R = n` (`ls_growth_steady_state`); the bond budget becomes
  `B_{t+1}/Rₜ = n⁻¹Bₜ + gₜ − τₜᵗ − n⁻¹τₜ^{t−1}` (`ls_bond_growth`).
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- LS, (9.6.1), p. 348: an equilibrium with money-financed deficits: positive `Mₜ, pₜ`, each
`Mₜ` optimal for the young (holding `M̃ ≥ 0`), and `Mₜ − M_{t−1} = pₜgₜ` from `M₀`. -/
def lsMoneyFinanced (u : ℝ → ℝ) (yy yo g M p : ℕ → ℝ) : Prop :=
  0 < M 0 ∧ (∀ t ≥ 1, 0 < p t ∧ 0 < M t) ∧
    (∀ t ≥ 1, lsMoneyOpt u (p t)⁻¹ (p (t + 1))⁻¹ (yy t) (yo (t + 1)) (M t)) ∧
    ∀ t ≥ 1, M t - M (t - 1) = p t * g t

/-- LS, (9.6.2a), p. 349: `B` maximises `u(e₁ − B̃/R) + u(e₂ + B̃)` over all `B̃` (consumption
kept positive). -/
def lsBondOpt (u : ℝ → ℝ) (R e₁ e₂ B : ℝ) : Prop :=
  0 < e₁ - B / R ∧ 0 < e₂ + B ∧
    ∀ B', 0 < e₁ - B' / R → 0 < e₂ + B' →
      u (e₁ - B' / R) + u (e₂ + B') ≤ u (e₁ - B / R) + u (e₂ + B)

/-- LS, (9.6.2), p. 349: an equilibrium with bond-financed deficits: `B₁ ≥ 0`, `Rₜ > 0`, each
`B_{t+1}` optimal, and `B_{t+1}/Rₜ = Bₜ + gₜ`. -/
def lsBondFinanced (u : ℝ → ℝ) (yy yo g B R : ℕ → ℝ) : Prop :=
  0 ≤ B 1 ∧ (∀ t ≥ 1, 0 < R t) ∧ (∀ t ≥ 1, lsBondOpt u (R t) (yy t) (yo (t + 1)) (B (t + 1))) ∧
    ∀ t ≥ 1, B (t + 1) / R t = B t + g t

/-- **Money-financed ⇒ bond-financed** (LS, p. 349). With `u` concave and strictly increasing,
`Bₜ = M_{t−1}/pₜ` and `Rₜ = pₜ/p_{t+1}` turn a money equilibrium into a bond equilibrium with the
same consumption: `yₜᵗ − B_{t+1}/Rₜ = yₜᵗ − Mₜ/pₜ`, `y_{t+1}ᵗ + B_{t+1} = y_{t+1}ᵗ + Mₜ/p_{t+1}`. -/
theorem ls_money_to_bonds {u : ℝ → ℝ} {yy yo g M p : ℕ → ℝ}
    (hc : ConcaveOn ℝ (Set.Ioi 0) u) (hu : StrictMonoOn u (Set.Ioi 0))
    (he : lsMoneyFinanced u yy yo g M p) :
    lsBondFinanced u yy yo g (fun t => M (t - 1) / p t) (fun t => p t / p (t + 1)) ∧
      ∀ t ≥ 1, yy t - M t / p (t + 1) / (p t / p (t + 1)) = yy t - (p t)⁻¹ * M t ∧
        yo (t + 1) + M t / p (t + 1) = yo (t + 1) + (p (t + 1))⁻¹ * M t := by
  obtain ⟨hM0, hpos, hopt, hb⟩ := he
  have hB : ∀ t ≥ 1, M t / p (t + 1) / (p t / p (t + 1)) = (p t)⁻¹ * M t := fun t ht => by
    have := (hpos t ht).1
    have := (hpos (t + 1) (by omega)).1
    field_simp
  refine ⟨⟨?_, fun t ht => div_pos (hpos t ht).1 (hpos (t + 1) (by omega)).1, fun t ht => ?_,
    fun t ht => ?_⟩, fun t ht => ⟨by rw [hB t ht], by rw [div_eq_inv_mul]⟩⟩
  · simp only [Nat.sub_self]; exact div_nonneg hM0.le (hpos 1 le_rfl).1.le
  · simp only [Nat.add_sub_cancel]
    have hp := (hpos t ht).1
    have hp1 := (hpos (t + 1) (by omega)).1
    have h0 := (ls_moneyOpt_iff_householdOpt hc hu (inv_pos.2 hp) (inv_pos.2 hp1)
      (hpos t ht).2).1 (hopt t ht)
    obtain ⟨hx, hy, -, hmax⟩ := h0
    rw [inv_inv, inv_inv] at hmax
    refine ⟨by rw [hB t ht]; exact hx, by rw [div_eq_inv_mul]; exact hy, fun B' h1 h2 => ?_⟩
    have e2 : M t / p (t + 1) = (p (t + 1))⁻¹ * M t := div_eq_inv_mul _ _
    rw [hB t ht, e2]
    refine hmax _ _ h1 h2 ?_
    have : p t * (B' / (p t / p (t + 1))) = p (t + 1) * B' := by field_simp
    nlinarith
  · simp only [Nat.add_sub_cancel]
    rw [hB t ht]
    have := hb t ht
    have hp := (hpos t ht).1
    field_simp
    linarith

/-- LS, p. 349: the time-0 saving problem `max u(yₜ − s̃) + u(y_{t+1} + Rs̃)` with
`R = qₜ⁰/q_{t+1}⁰`. -/
def lsSaveOpt (u : ℝ → ℝ) (R e₁ e₂ s : ℝ) : Prop :=
  0 < e₁ - s ∧ 0 < e₂ + R * s ∧
    ∀ s', 0 < e₁ - s' → 0 < e₂ + R * s' →
      u (e₁ - s') + u (e₂ + R * s') ≤ u (e₁ - s) + u (e₂ + R * s)

/-- LS, p. 349: the time-0 condition (a) is the bond condition (9.6.2a) under `s = B/R`. -/
theorem ls_bondOpt_iff_saveOpt {u : ℝ → ℝ} {R e₁ e₂ B : ℝ} (hR : 0 < R) :
    lsBondOpt u R e₁ e₂ B ↔ lsSaveOpt u R e₁ e₂ (B / R) := by
  have e : ∀ x, R * (x / R) = x := fun x => by field_simp
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by rw [e]; exact h2, fun s' h4 h5 => ?_⟩
    rw [e]
    have := h3 (R * s') (by rwa [mul_div_cancel_left₀ _ hR.ne']) h5
    rwa [mul_div_cancel_left₀ _ hR.ne'] at this
  · rintro ⟨h1, h2, h3⟩
    rw [e] at h2 h3
    exact ⟨h1, h2, fun B' h4 h5 => by
      have := h3 (B' / R) h4 (by rw [e]; exact h5)
      rwa [e] at this⟩

/-- LS, (9.6.4), p. 350: with `Rₜ = qₜ⁰/q_{t+1}⁰`, `q_{t+1}⁰B_{t+1} = qₜ⁰Bₜ + qₜ⁰gₜ` is (9.6.2b). -/
theorem eq_9_6_4 {q₀ q₁ B₀ B₁ g : ℝ} (hq₀ : 0 < q₀) :
    q₁ * B₁ = q₀ * B₀ + q₀ * g ↔ B₁ / (q₀ / q₁) = B₀ + g := by
  constructor
  · intro h; field_simp; linarith
  · intro h; field_simp at h; linarith

/-- **(9.6.3) from (9.6.4)** (LS, p. 350). If `q_{t+1}⁰B_{t+1} = qₜ⁰Bₜ + qₜ⁰gₜ` for all `t ≥ 1`,
`Σₜ qₜ⁰gₜ` converges and `q_{1+T}⁰B_{1+T} → 0`, then `q₁⁰B₁ᵍ + Σ_{t≥1} qₜ⁰gₜ = 0`. -/
theorem eq_9_6_3 {q B g : ℕ → ℝ} (h : ∀ t ≥ 1, q (t + 1) * B (t + 1) = q t * B t + q t * g t)
    (hs : Summable fun t => q (t + 1) * g (t + 1))
    (htv : Tendsto (fun T => q (1 + T) * B (1 + T)) atTop (𝓝 0)) :
    q 1 * B 1 + ∑' t, q (t + 1) * g (t + 1) = 0 := by
  have tel : ∀ T, q (1 + T) * B (1 + T) =
      q 1 * B 1 + ∑ t ∈ Finset.range T, q (t + 1) * g (t + 1) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, show 1 + (T + 1) = (1 + T) + 1 by ring, h (1 + T) (by omega),
        ih, show 1 + T = T + 1 by ring]
      ring
  have h2 : Tendsto (fun T => q 1 * B 1 + ∑ t ∈ Finset.range T, q (t + 1) * g (t + 1)) atTop
      (𝓝 (q 1 * B 1 + ∑' t, q (t + 1) * g (t + 1))) :=
    tendsto_const_nhds.add hs.hasSum.tendsto_sum_nat
  simp only [← tel] at h2
  exact tendsto_nhds_unique h2 htv

/-- LS, p. 350: when `Σₜ qₜ⁰gₜ > 0`, (9.6.3) forces `B₁ᵍ < 0`. -/
theorem ls_9_6_3_neg {q₁ B₁ S : ℝ} (hq : 0 < q₁) (h : q₁ * B₁ + S = 0) (hS : 0 < S) : B₁ < 0 := by
  by_contra hB
  push Not at hB
  nlinarith

/-- **(9.6.5)** (LS, p. 350). With `Nₜ = nN_{t−1} > 0` and prices positive, the aggregate money
budget `NₜMₜ − N_{t−1}M_{t−1} = Nₜpₜg` is `(Mₜ/p_{t+1})(p_{t+1}/pₜ) = n⁻¹M_{t−1}/pₜ + g`. -/
theorem eq_9_6_5 {N₀ N₁ n M₀ M₁ p₁ p₂ g : ℝ} (hN₀ : 0 < N₀) (hn : 0 < n) (hN : N₁ = n * N₀)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    N₁ * M₁ - N₀ * M₀ = N₁ * p₁ * g ↔ M₁ / p₂ * (p₂ / p₁) = n⁻¹ * M₀ / p₁ + g := by
  subst hN
  constructor
  · intro h; field_simp; nlinarith
  · intro h
    field_simp at h
    have : n * N₀ * M₁ - N₀ * M₀ = n * N₀ * p₁ * g ↔ N₀ * (n * M₁ - M₀ - n * p₁ * g) = 0 := by
      constructor <;> intro h' <;> linarith
    rw [this]
    have h3 : n * M₁ - M₀ - n * p₁ * g = 0 := by linarith
    rw [h3, mul_zero]

/-- LS, p. 350: in a steady state of (9.6.5) with `g = 0` and constant positive real balances
`m = Mₜ/pₜ`, the gross return `R = p_{t−1}/pₜ` equals `n`. -/
theorem ls_growth_steady_state {n m R : ℝ} (hm : 0 < m) (hn : 0 < n)
    (h : m = n⁻¹ * (m * R) + 0) : R = n := by
  field_simp at h
  nlinarith

/-- **Bond budget with growth and taxes** (LS, p. 350). With aggregate debt `D_t = N_{t−1}Bₜ`,
`Nₜ = nN_{t−1}`, the budget `D_{t+1}/Rₜ = Dₜ + Nₜgₜ − Nₜτₜᵗ − N_{t−1}τₜ^{t−1}` is
`B_{t+1}/Rₜ = n⁻¹Bₜ + gₜ − τₜᵗ − n⁻¹τₜ^{t−1}` (`τ = 0` gives the untaxed case). -/
theorem ls_bond_growth {N₀ n B₀ B₁ R g τy τo : ℝ} (hN₀ : 0 < N₀) (hn : 0 < n) :
    n * N₀ * B₁ / R = N₀ * B₀ + n * N₀ * g - n * N₀ * τy - N₀ * τo ↔
      B₁ / R = n⁻¹ * B₀ + g - τy - n⁻¹ * τo := by
  have hk : 0 < n * N₀ := mul_pos hn hN₀
  constructor
  · intro h
    have : B₁ / R = (n * N₀ * B₁ / R) / (n * N₀) := by field_simp
    rw [this, h]; field_simp
  · intro h
    have : n * N₀ * B₁ / R = n * N₀ * (B₁ / R) := by ring
    rw [this, h]; field_simp

end LS.OverlappingGenerations
