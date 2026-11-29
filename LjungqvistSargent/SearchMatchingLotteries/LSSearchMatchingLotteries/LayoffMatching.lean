/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchMatchingLotteries.Matching
import LSSearchMatchingLotteries.LayoffLottery

/-!
# A matching model with layoff taxes, and Mortensen–Pissarides two-tier wages

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.7.3,
pp. 1245-1248.

* (29.7.22): given `S̃ = ∫S dG` and `U`, the match surplus has the reservation form
  `S(p) = max{(p − (1 − β)U + β(1 − ξ)S̃)/(1 − βξ), −τ}` (`eq_29_7_22`).
* The Nash products (29.7.23)-(29.7.24) and their sharing rules (29.7.25)-(29.7.26)
  (`eq_29_7_25`, `eq_29_7_26`); the outside values (29.7.27)-(29.7.28) and free entry
  (29.7.29)-(29.7.30).
* (29.7.31)-(29.7.33): the wage `wₐ(p)` and the Mortensen–Pissarides two-tier wages
  `w₁ = wₐ − βφτ`, `w₊ = wₐ + rβφτ` (`eq_29_7_32`, `mp_two_tier`).
* The present-value equivalence: for every job of `k + 1` periods and every productivity path,
  the present value of the two-tier wages is that of `wₐ` minus `β^{k+1}φτ`, which is exactly the
  worker's share `φτ` of the layoff tax that the Nash product (29.7.23) assigns to him at the
  separation (`φSₐ = −φτ`); the firm's present values agree as well (`mp_pv_worker`,
  `mp_pv_firm`, `mp_separation_shares`).
-/


namespace LS.SearchMatchingLotteries

open Filter Topology

/-- LS, (29.7.22), p. 1245: for each `p`, given `U` and `S̃ = ∫S dG`,
`S(p) + U = max{p + β[ξS(p) + (1 − ξ)S̃ + U], U − τ}` has the unique solution
`S(p) = max{(p − (1 − β)U + β(1 − ξ)S̃)/(1 − βξ), −τ}`. -/
theorem eq_29_7_22 {β ξ τ U St p : ℝ} (hβ0 : 0 ≤ β) (hξ0 : 0 ≤ ξ) (hβξ : β * ξ < 1) :
    ∀ S, S + U = max (p + β * (ξ * S + (1 - ξ) * St + U)) (U - τ) ↔
      S = max ((p - (1 - β) * U + β * (1 - ξ) * St) / (1 - β * ξ)) (-τ) := by
  intro S
  have key := eq_29_7_1 (τ := τ) (mul_nonneg hβ0 hξ0) hβξ (p - (1 - β) * U + β * (1 - ξ) * St)
  have e : ∀ S, (S + U = max (p + β * (ξ * S + (1 - ξ) * St + U)) (U - τ) ↔
      S = max (p - (1 - β) * U + β * (1 - ξ) * St + β * ξ * S) (-τ)) := by
    intro S
    have : max (p + β * (ξ * S + (1 - ξ) * St + U)) (U - τ) =
        max (p - (1 - β) * U + β * (1 - ξ) * St + β * ξ * S) (-τ) + U := by
      rw [← max_add_add_right]; ring_nf
    rw [this]
    constructor <;> intro h <;> linarith
  rw [e S]
  exact ⟨key.2 S, fun h ↦ by rw [h]; exact key.1⟩

/-- LS, (29.7.25), p. 1245: maximising the Nash product (29.7.23),
`(Eₐ − Uₐ)^φJₐ^{1−φ}` subject to `Eₐ − Uₐ + Jₐ = Sₐ > 0`, gives `Eₐ − Uₐ = φSₐ`,
`Jₐ = (1 − φ)Sₐ` ((29.3.10)). -/
theorem eq_29_7_25 {φ S : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hS : 0 < S) {eu j : ℝ} (h0 : 0 ≤ eu)
    (hj : 0 ≤ j) (hs : eu + j = S)
    (hmax : ∀ eu' j', 0 ≤ eu' → 0 ≤ j' → eu' + j' = S → eu' ^ φ * j' ^ (1 - φ) ≤
      eu ^ φ * j ^ (1 - φ)) : eu = φ * S ∧ j = (1 - φ) * S := by
  have h := eq_29_3_10 hφ0 hφ1 hS
  have hle := h.1 eu j h0 hj hs
  have hge := hmax (φ * S) ((1 - φ) * S) (by positivity) (by nlinarith) (by ring)
  exact h.2 eu j h0 hj hs (le_antisymm hle hge)

/-- LS, (29.7.26), p. 1245: with Saint-Paul's threat point (29.7.24),
`(E_b − U_b)^φ(J_b + τ)^{1−φ}` subject to `E_b − U_b + J_b = S_b`, `S_b + τ > 0`, the
maximiser is `E_b − U_b = φ(S_b + τ)`, `J_b = (1 − φ)S_b − φτ`. -/
theorem eq_29_7_26 {φ S τ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hS : 0 < S + τ) {eu j : ℝ}
    (h0 : 0 ≤ eu) (hj : 0 ≤ j + τ) (hs : eu + j = S)
    (hmax : ∀ eu' j', 0 ≤ eu' → 0 ≤ j' + τ → eu' + j' = S →
      eu' ^ φ * (j' + τ) ^ (1 - φ) ≤ eu ^ φ * (j + τ) ^ (1 - φ)) :
    eu = φ * (S + τ) ∧ j = (1 - φ) * S - φ * τ := by
  have h := eq_29_3_10 hφ0 hφ1 hS
  have hs' : eu + (j + τ) = S + τ := by linarith
  have hle := h.1 eu (j + τ) h0 hj hs'
  have hge := hmax (φ * (S + τ)) ((1 - φ) * (S + τ) - τ) (by positivity) (by nlinarith)
    (by ring)
  rw [sub_add_cancel] at hge
  have := h.2 eu (j + τ) h0 hj hs' (le_antisymm hle hge)
  exact ⟨this.1, by linarith [this.2]⟩

/-- LS, (29.7.27)-(29.7.28), p. 1245: the value of unemployment
`U = z + β{θq(θ)E(p₀) + [1 − θq(θ)]U}` with the sharing rule `E(p₀) − U = φX` (`X = Sₐ(p₀)` for
(29.7.23), `X = S_b(p₀) + τ` for (29.7.24)) is `U = z + β[θq(θ)φX + U]`. -/
theorem eq_29_7_27 {z β f E U φ X : ℝ} (h : U = z + β * (f * E + (1 - f) * U))
    (hE : E - U = φ * X) : U = z + β * (f * (φ * X) + U) := by
  rw [← hE]; linear_combination h

/-- LS, (29.7.29)-(29.7.30), p. 1246: free entry, `0 = −c + βq(θ)J(p₀)`, gives
`(1 − φ)Sₐ(p₀) = c/(βq(θ))` and `(1 − φ)S_b(p₀) − φτ = c/(βq(θ))` from the respective sharing
rules. -/
theorem eq_29_7_29 {c β q φ Sa Sb τ Ja Jb : ℝ} (hβ : 0 < β) (hq : 0 < q)
    (ha : (0 : ℝ) = -c + β * (q * Ja + (1 - q) * 0))
    (hb : (0 : ℝ) = -c + β * (q * Jb + (1 - q) * 0))
    (hJa : Ja = (1 - φ) * Sa) (hJb : Jb = (1 - φ) * Sb - φ * τ) :
    (1 - φ) * Sa = c / (β * q) ∧ (1 - φ) * Sb - φ * τ = c / (β * q) :=
  ⟨hJa ▸ eq_29_3_5 hβ hq ha, hJb ▸ eq_29_3_5 hβ hq hb⟩

/-- LS, (29.7.31)-(29.7.32), p. 1247: with `Jₐ = (1 − φ)Sₐ` (29.7.25), the firm's value (29.7.31)
`Jₐ(p) = p − wₐ(p) + β[ξJₐ(p) + (1 − ξ)J̃ₐ]` gives
`wₐ(p) = p − (1 − φ)Sₐ(p) + β[ξ(1 − φ)Sₐ(p) + (1 − ξ)(1 − φ)S̃ₐ]`. -/
theorem eq_29_7_32 {p w β ξ φ S St J Jt : ℝ} (h31 : J = p - w + β * (ξ * J + (1 - ξ) * Jt))
    (hJ : J = (1 - φ) * S) (hJt : Jt = (1 - φ) * St) :
    w = p - (1 - φ) * S + β * (ξ * ((1 - φ) * S) + (1 - ξ) * ((1 - φ) * St)) := by
  rw [hJ, hJt] at h31; linarith

/-- LS, (29.7.33) and p. 1248: with `J₁ = (1 − φ)Sₐ`, `J₊ = (1 − φ)Sₐ − φτ` (and
`J̃₊ = (1 − φ)S̃ₐ − φτ`, `G` a probability distribution), the first-period and later wages
`w₁ = p − J₁ + β[ξJ₊ + (1 − ξ)J̃₊]`, `w₊ = p − J₊ + β[ξJ₊ + (1 − ξ)J̃₊]` are
`w₁ = wₐ − βφτ` and `w₊ = wₐ + rβφτ`, `r = β⁻¹ − 1`. -/
theorem mp_two_tier {p β ξ φ τ S St wa w1 wp : ℝ} (hβ : β ≠ 0)
    (ha : wa = p - (1 - φ) * S + β * (ξ * ((1 - φ) * S) + (1 - ξ) * ((1 - φ) * St)))
    (h1 : w1 = p - (1 - φ) * S + β * (ξ * ((1 - φ) * S - φ * τ) +
      (1 - ξ) * ((1 - φ) * St - φ * τ)))
    (hp : wp = p - ((1 - φ) * S - φ * τ) + β * (ξ * ((1 - φ) * S - φ * τ) +
      (1 - ξ) * ((1 - φ) * St - φ * τ))) :
    w1 = wa - β * φ * τ ∧ wp = wa + (β⁻¹ - 1) * β * φ * τ := by
  refine ⟨by rw [h1, ha]; ring, ?_⟩
  rw [hp, ha]
  field_simp
  ring

/-- LS, p. 1248, **present value of the two-tier wages** (worker): along any productivity path,
for a job lasting `k + 1` periods, the wages `w₁ = wₐ − βφτ` then `w₊ = wₐ + rβφτ` have present
value `∑ₜβᵗwₐ,ₜ − β^{k+1}φτ`: the "bond" `βφτ` posted at hiring returns its net interest `rβφτ`
each period and its principal is the worker's share `φτ` of the layoff tax at separation. -/
theorem mp_pv_worker {β φ τ : ℝ} (hβ : β ≠ 0) (wa : ℕ → ℝ) (k : ℕ) :
    (wa 0 - β * φ * τ) + ∑ t ∈ Finset.range k, β ^ (t + 1) * (wa (t + 1) +
        (β⁻¹ - 1) * β * φ * τ) =
      ∑ t ∈ Finset.range (k + 1), β ^ t * wa t - β ^ (k + 1) * (φ * τ) := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ _ (k + 1)]
      field_simp
      ring

/-- LS, p. 1248: at a separation the surplus is `Sₐ = −τ`; the Nash product (29.7.23) gives the
worker `Eₐ − Uₐ = φSₐ = −φτ` and the firm `Jₐ = −(1 − φ)τ`, while after the first period the
Mortensen–Pissarides firm bears the whole tax, `J₊ = (1 − φ)Sₐ − φτ = −τ`, and the worker gets
`φ(Sₐ + τ) = 0`. -/
theorem mp_separation_shares {φ τ : ℝ} :
    φ * -τ = -(φ * τ) ∧ (1 - φ) * -τ = -((1 - φ) * τ) ∧ (1 - φ) * -τ - φ * τ = -τ ∧
      φ * (-τ + τ) = 0 := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- LS, p. 1248, **present value of the firm's surplus**: with output `pₜ`, the firm's present
value under the two-tier wages, paying the full tax `τ` at separation, equals its present value
under `wₐ`, paying its share `(1 − φ)τ`: "the same equilibrium allocation is supported". -/
theorem mp_pv_firm {β φ τ : ℝ} (hβ : β ≠ 0) (pr wa : ℕ → ℝ) (k : ℕ) :
    (pr 0 - (wa 0 - β * φ * τ)) + ∑ t ∈ Finset.range k, β ^ (t + 1) *
        (pr (t + 1) - (wa (t + 1) + (β⁻¹ - 1) * β * φ * τ)) - β ^ (k + 1) * τ =
      ∑ t ∈ Finset.range (k + 1), β ^ t * (pr t - wa t) - β ^ (k + 1) * ((1 - φ) * τ) := by
  have hw := mp_pv_worker (φ := φ) (τ := τ) hβ wa k
  have hsplit : ∀ m : ℕ, ∑ t ∈ Finset.range m, β ^ (t + 1) *
      (pr (t + 1) - (wa (t + 1) + (β⁻¹ - 1) * β * φ * τ)) =
      ∑ t ∈ Finset.range m, β ^ (t + 1) * pr (t + 1) - ∑ t ∈ Finset.range m, β ^ (t + 1) *
        (wa (t + 1) + (β⁻¹ - 1) * β * φ * τ) := by
    intro m; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hsplit2 : ∑ t ∈ Finset.range (k + 1), β ^ t * (pr t - wa t) =
      ∑ t ∈ Finset.range (k + 1), β ^ t * pr t - ∑ t ∈ Finset.range (k + 1), β ^ t * wa t := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hpr : ∑ t ∈ Finset.range (k + 1), β ^ t * pr t =
      pr 0 + ∑ t ∈ Finset.range k, β ^ (t + 1) * pr (t + 1) := by
    rw [Finset.sum_range_succ']; simp; ring
  rw [hsplit, hsplit2, hpr]
  linear_combination -hw

end LS.SearchMatchingLotteries
