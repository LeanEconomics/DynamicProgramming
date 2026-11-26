/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOverlappingGenerations.EquivalentSetups

/-!
# Within-generation heterogeneity and the real bills doctrine

LS, §9.8, pp. 359–364 (Sargent and Wallace 1982, Smith 1988). Each generation has `J` groups of
`Nⱼ` agents with endowments `(w₁(j), w₂(j))` and log utility; consumption loans are allowed, so
saving may be negative.

* The log saving function `f(R, j) = ½(w₁(j) − w₂(j)/R)` (`ls_het_saving_log`); lenders
  `(α, 0)` save `α/2`, borrowers `(0, β)` save `−β/(2R)` (`ls_het_example_savings`).
* Nonmonetary equilibrium: aggregate saving zero; in the two-group example
  `R = N₂β/(N₁α)` (`ls_het_nonmonetary_log`).
* Stationary monetary equilibrium (9.8.1): a positive price level exists iff
  `Σⱼ Nⱼf(1, j) > 0`, and then `p = H/Σⱼ Nⱼf(1, j)` (`eq_9_8_1`); the two-group form
  `½N₁α = ½N₂β/R + H/p` (`ls_het_9_8_1_log`).
* Nonstationary equilibria (§9.8.3): the two-group equilibrium condition is (9.4.7) with
  `w₁ = N₁α`, `w₂ = N₂β`, `M = H` (`ls_het_9_4_7`); if a stationary equilibrium exists
  (`N₁α > N₂β`) the positive solutions are `p* + c(N₁α/(N₂β))ᵗ`, `c ≥ 0`, all but `c = 0` with
  the real value of currency `H/pₜ → 0` (`ls_het_continuum`). (The book leaves this to the reader.)
* **The real bills doctrine** (§9.8.4): (9.8.2) with `L₀ = 0` gives `Lₜ = (Hₜ − H₀)/pₜ` (9.8.5)
  (`eq_9_8_5`); (9.8.3) is (9.8.4) (`eq_9_8_4`) and, given (9.8.2), equivalent to (9.8.6)
  (`ls_real_bills_irrelevance`): open market operations in private IOUs are irrelevant.

Note: the proposition speaks of "positive sequences `{Lₜ, Hₜ}_{t=0}^∞`", but `L₀ = 0`; the
formal statement needs only (9.8.2) and `L₀ = 0`.
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- **The log saving function with borrowing** (LS, p. 359). For `R > 0` and a saving `s` with
positive consumption `(e₁ − s, e₂ + Rs)`, `s` is optimal (over all real `s'`) iff
`s = ½(e₁ − e₂/R)`. -/
theorem ls_het_saving_log {R e₁ e₂ s : ℝ} (hR : 0 < R) (h1 : 0 < e₁ - s) (h2 : 0 < e₂ + R * s) :
    lsSaveOpt Real.log R e₁ e₂ s ↔ s = e₁ / 2 - e₂ / (2 * R) := by
  set W := e₁ + R⁻¹ * e₂ with hW
  have hα : 0 < R⁻¹ := inv_pos.2 hR
  have hline : ∀ s', (e₁ - s') + R⁻¹ * (e₂ + R * s') = W := fun s' => by
    rw [hW]; field_simp; ring
  have hW0 : 0 < W := by
    rw [← hline s]; have : 0 < R⁻¹ * (e₂ + R * s) := mul_pos hα h2; linarith
  -- the global optimum on `x + R⁻¹y ≤ W`
  have hstar := (ls_log_argmax_iff (W := W) hα (x := W / 2) (y := W / (2 * R⁻¹))
    (by positivity) (by positivity) (by field_simp; linarith)).2 ⟨rfl, rfl⟩
  constructor
  · rintro ⟨-, -, hopt⟩
    have hs' : W / (2 * R⁻¹) = e₂ + R * (e₁ - W / 2) := by
      rw [hW]; field_simp; ring
    have h3 := hopt (e₁ - W / 2) (by rw [sub_sub_cancel]; positivity)
      (by rw [← hs']; positivity)
    rw [sub_sub_cancel, ← hs'] at h3
    have hall : ∀ x' y', 0 < x' → 0 < y' → x' + R⁻¹ * y' ≤ W →
        Real.log x' + Real.log y' ≤ Real.log (e₁ - s) + Real.log (e₂ + R * s) :=
      fun x' y' hx' hy' hb' => (hstar x' y' hx' hy' hb').trans h3
    have := ((ls_log_argmax_iff hα h1 h2 (hline s).le).1 hall).1
    rw [hW] at this
    field_simp at this ⊢
    linarith
  · intro hs
    have hx : e₁ - s = W / 2 := by rw [hs, hW]; field_simp; ring
    have hy : e₂ + R * s = W / (2 * R⁻¹) := by rw [hs, hW]; field_simp; ring
    refine ⟨h1, h2, fun s' h1' h2' => ?_⟩
    rw [hx, hy]
    exact hstar _ _ h1' h2' (hline s').le

/-- LS, p. 360: lenders `(α, 0)` save `α/2`; borrowers `(0, β)` save `−β/(2R)`. -/
theorem ls_het_example_savings (α β R : ℝ) :
    α / 2 - 0 / (2 * R) = α / 2 ∧ 0 / 2 - β / (2 * R) = -(β / (2 * R)) := by
  constructor <;> ring

/-- **The nonmonetary equilibrium of the two-group example** (LS, §9.8.1, p. 360). Aggregate
saving `N₁α/2 − N₂β/(2R) = 0` iff `R = N₂β/(N₁α)`. -/
theorem ls_het_nonmonetary_log {N₁ N₂ α β R : ℝ} (hN₁ : 0 < N₁) (hα : 0 < α) (hR : 0 < R) :
    N₁ * (α / 2) + N₂ * (-(β / (2 * R))) = 0 ↔ R = N₂ * β / (N₁ * α) := by
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h
    have e : N₂ * β = R * (N₁ * α) := by rw [h]; field_simp
    have e2 : N₂ * (-(β / (2 * R))) = -(N₂ * β) / (2 * R) := by ring
    rw [e2, e]; field_simp; ring

/-- **(9.8.1)** (LS, p. 361). With currency `H > 0` and stationary aggregate saving
`S = Σⱼ Nⱼf(1, j)`, a positive price level with `S = H/p` exists iff `S > 0`, and it is
`p = H/S`. -/
theorem eq_9_8_1 {S H : ℝ} (hH : 0 < H) :
    ((∃ p, 0 < p ∧ S = H / p) ↔ 0 < S) ∧ ∀ p, 0 < p → S = H / p → p = H / S := by
  refine ⟨⟨fun ⟨p, hp, h⟩ => h ▸ div_pos hH hp, fun h => ⟨H / S, div_pos hH h, by
    field_simp⟩⟩, fun p hp h => ?_⟩
  rw [h]; field_simp

/-- LS, p. 361: for the two-group log economy the aggregate saving is `½(N₁α − N₂β/R)`, and the
equilibrium condition `Σⱼ Nⱼf(R, j) = H/p` reads `½N₁α = ½N₂β/R + H/p`. -/
theorem ls_het_9_8_1_log {N₁ N₂ α β R H p : ℝ} :
    N₁ * (α / 2 - 0 / (2 * R)) + N₂ * (0 / 2 - β / (2 * R)) = (N₁ * α - N₂ * β / R) / 2 ∧
      ((N₁ * α - N₂ * β / R) / 2 = H / p ↔ N₁ * α / 2 = N₂ * β / R / 2 + H / p) := by
  refine ⟨by ring, ?_⟩
  constructor <;> intro h <;> linarith

/-- LS, §9.8.3, p. 362: for prices `pₜ, p_{t+1} > 0` the two-group equilibrium condition
`½(N₁α − N₂βp_{t+1}/pₜ) = H/pₜ` is (9.4.7) with `w₁ = N₁α`, `w₂ = N₂β`, `M = H`. -/
theorem ls_het_9_4_7 {N₁ N₂ α β H p₁ p₂ : ℝ} (hw : 0 < N₁ * α) (hp₁ : 0 < p₁) :
    (N₁ * α - N₂ * β * (p₂ / p₁)) / 2 = H / p₁ ↔
      p₁ = 2 * H / (N₁ * α) + N₂ * β / (N₁ * α) * p₂ := by
  rw [← eq_9_4_7 (M := H) (w₂ := N₂ * β) (p₂ := p₂) hw hp₁]
  have e : (N₁ * α - N₂ * β * (p₂ / p₁)) / 2 = (N₁ * α - p₂ / p₁ * (N₂ * β)) / 2 := by ring
  rw [e, eq_comm]

/-- **The continuum of nonstationary equilibria** (LS, §9.8.3, p. 362). If `N₁α > N₂β > 0` and
`H > 0`, positive price sequences solving the two-group equilibrium condition are exactly
`pₜ = 2H/(N₁α(1 − N₂β/(N₁α))) + c(N₁α/(N₂β))ᵗ` with `c ≥ 0`; for `c > 0` the real value of
currency `H/pₜ` tends to zero. -/
theorem ls_het_continuum {N₁ N₂ α β H : ℝ} {p : ℕ → ℝ} (hH : 0 < H) (hw : N₂ * β < N₁ * α)
    (hw₂ : 0 < N₂ * β) :
    (((∀ t ≥ 1, 0 < p t) ∧
        ∀ t ≥ 1, (N₁ * α - N₂ * β * (p (t + 1) / p t)) / 2 = H / p t) ↔
      ∃ c, 0 ≤ c ∧ ∀ t ≥ 1,
        p t = 2 * H / (N₁ * α * (1 - N₂ * β / (N₁ * α))) + c * (N₁ * α / (N₂ * β)) ^ t) ∧
      ∀ c, 0 < c → Tendsto (fun t : ℕ =>
        H / (2 * H / (N₁ * α * (1 - N₂ * β / (N₁ * α))) + c * (N₁ * α / (N₂ * β)) ^ t)) atTop
        (𝓝 0) := by
  have hw₁ : 0 < N₁ * α := hw₂.trans hw
  refine ⟨?_, fun c hc => ?_⟩
  · rw [← eq_9_4_8 hH hw hw₂]
    constructor
    · rintro ⟨hp, h⟩
      exact ⟨hp, fun t ht => (ls_het_9_4_7 hw₁ (hp t ht)).1 (h t ht)⟩
    · rintro ⟨hp, h⟩
      exact ⟨hp, fun t ht => (ls_het_9_4_7 hw₁ (hp t ht)).2 (h t ht)⟩
  · have := (ls_9_4_8_higher hH hw hw₂ hc).2
    simpa [div_eq_mul_inv] using this.const_mul H

/-- **(9.8.5)** (LS, p. 363). If `Lₜ = R_{t−1}L_{t−1} + (Hₜ − H_{t−1})/pₜ` with
`R_{t−1} = p_{t−1}/pₜ`, `pₜ > 0` for `t ≥ 1`, and `L₀ = 0`, then `Lₜ = (Hₜ − H₀)/pₜ`. -/
theorem eq_9_8_5 {L H p : ℕ → ℝ} (hp : ∀ t ≥ 1, 0 < p t) (hL0 : L 0 = 0)
    (h : ∀ t ≥ 1, L t = p (t - 1) / p t * L (t - 1) + (H t - H (t - 1)) / p t) :
    ∀ t ≥ 1, L t = (H t - H 0) / p t := by
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  induction k with
  | zero => rw [h 1 le_rfl]; simp [hL0]
  | succ k ih =>
    rw [h (k + 1 + 1) (by omega), Nat.add_sub_cancel, ih (by omega)]
    have := hp (k + 1) (by omega)
    have := hp (k + 1 + 1) (by omega)
    field_simp
    ring

/-- **(9.8.3) ⇔ (9.8.4)** (LS, p. 363): `H_{t−1}/pₜ + (Hₜ − H_{t−1})/pₜ = Hₜ/pₜ`. -/
theorem eq_9_8_4 {S L H₀ H₁ p : ℝ} :
    S + L = H₀ / p + (H₁ - H₀) / p ↔ S + L = H₁ / p := by
  have : H₀ / p + (H₁ - H₀) / p = H₁ / p := by ring
  rw [this]

/-- **Irrelevance of open market operations** (LS, pp. 363–364). Let `(L, H)` satisfy (9.8.2)
with `L₀ = 0` at positive prices `p`. Then at each `t ≥ 1` the loan-market condition (9.8.3),
`Sₜ + Lₜ = H_{t−1}/pₜ + (Hₜ − H_{t−1})/pₜ`, holds iff (9.8.6) `Sₜ = H₀/pₜ` holds: the
equilibrium condition of the economy without open market operations, whatever the sequence `L`. -/
theorem ls_real_bills_irrelevance {L H p S : ℕ → ℝ} (hp : ∀ t ≥ 1, 0 < p t) (hL0 : L 0 = 0)
    (h : ∀ t ≥ 1, L t = p (t - 1) / p t * L (t - 1) + (H t - H (t - 1)) / p t) :
    ∀ t ≥ 1, (S t + L t = H (t - 1) / p t + (H t - H (t - 1)) / p t ↔ S t = H 0 / p t) := by
  intro t ht
  rw [eq_9_8_4, eq_9_8_5 hp hL0 h t ht]
  constructor
  · intro h'; have : (H t - H 0) / p t = H t / p t - H 0 / p t := by ring
    linarith
  · intro h'; rw [h']; ring

end LS.OverlappingGenerations
