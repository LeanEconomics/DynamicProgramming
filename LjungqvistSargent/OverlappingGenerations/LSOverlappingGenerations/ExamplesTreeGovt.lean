/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOverlappingGenerations.Examples
import Mathlib.Analysis.Real.Sqrt

/-!
# Examples 3 (a Lucas tree) and 4 (government purchases), log utility

LS, §9.2.4, Examples 3 and 4, pp. 338–340. Log utility and endowment (9.2.4). The equilibrium
interest factors satisfy (9.2.7), `αᵢ = (1 + 2D)/ε − (ε⁻¹ − 1)/α_{i−1}`, with `D = d` (tree) or
`D = −g` (government); stationary `α` solve `εα² − (1 + 2D)α + (1 − ε) = 0`
(`ls_stationary_quad`). Root counting for quadratics: `ls_quad_two_roots`, `ls_quad_one_root`,
`ls_quad_no_root`. A general sufficiency result: any positive solution of (9.2.7) meeting the
date-1 constraint is an equilibrium (`ls_log_equilibrium_of_alpha`).

* **Example 3.** For `d > 0` the stationary equation has roots `0 < r < 1 < s` (`ls_tree_roots`).
  In an equilibrium (`lsTreeEquilibrium`: the initial old own the tree, wealth
  `q₁⁰ε + dΣₜqₜ⁰`, which must be finite) `αᵢ = r` for all `i` (`ls_tree_unique`): `α₁ > r` drives
  `αᵢ → s > 1`, so `qₜ⁰` does not vanish and the old's wealth is infinite; `α₁ < r` makes some
  `αᵢ ≤ 0`. The stationary `α = r` is an equilibrium (`ls_tree_exists`). The tree's price is
  `p = d/(R − 1)`, `R = 1/r`, with `(p + d)/p = R` (`ls_tree_price`).
* **Example 4.** With `g > 0` every positive stationary `α` exceeds `1`
  (`ls_govt_stationary_gt_one`); there are two, `1 < r < s`, iff
  `g < (√(1 − ε) − √ε)²/2` (`ls_govt_threshold`, `ls_govt_two`); one at equality
  (`ls_govt_peak_unique`); none above (`ls_govt_none`). Every `α₁ ∈ [r, s]` starts an equilibrium
  (`ls_govt_continuum`), and every equilibrium with `α₁ > r` converges to `s`, the
  higher-`α` stationary equilibrium (`ls_govt_converge`).

**Corrections.**
1. (p. 339) "p = Σ_{t=1}^∞ qₜ⁰d, … p = d/(R − 1)": with the normalisation `q₁⁰ = 1` of
   equilibrium L, `Σ_{t≥1} qₜ⁰d = dR/(R − 1) = p + d` is the cum-dividend value; the
   ex-dividend price is `p = Σ_{t≥2} qₜ⁰d/q₁⁰ = d/(R − 1)` (`ls_tree_price`). (The printed
   formula holds if prices are normalised by `q₁⁰ = α`.)
2. (p. 340) "Now there are two stationary equilibria with α > 1" holds only for
   `g < (√(1 − ε) − √ε)²/2`; at equality there is exactly one (`ls_govt_peak_unique`), above it
   none (`ls_govt_none`). This is the Laffer-curve peak of §9.5.1.
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- **Two roots.** For `a, b, c > 0` with `b² > 4ac`, `ax² − bx + c = 0` has exactly the roots
`r = (b − √Δ)/(2a) < s = (b + √Δ)/(2a)`, both positive, with `r + s = b/a`, `rs = c/a`. -/
theorem ls_quad_two_roots {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hΔ : 4 * a * c < b ^ 2) :
    0 < (b - √(b ^ 2 - 4 * a * c)) / (2 * a) ∧
      (b - √(b ^ 2 - 4 * a * c)) / (2 * a) < (b + √(b ^ 2 - 4 * a * c)) / (2 * a) ∧
      (b - √(b ^ 2 - 4 * a * c)) / (2 * a) + (b + √(b ^ 2 - 4 * a * c)) / (2 * a) = b / a ∧
      (b - √(b ^ 2 - 4 * a * c)) / (2 * a) * ((b + √(b ^ 2 - 4 * a * c)) / (2 * a)) = c / a ∧
      ∀ x, a * x ^ 2 - b * x + c = 0 ↔
        x = (b - √(b ^ 2 - 4 * a * c)) / (2 * a) ∨ x = (b + √(b ^ 2 - 4 * a * c)) / (2 * a) := by
  set S := √(b ^ 2 - 4 * a * c) with hS
  have hS2 : S ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt (by linarith)
  have hS0 : 0 < S := Real.sqrt_pos.2 (by linarith)
  have hSb : S < b := by nlinarith
  have hsum : (b - S) / (2 * a) + (b + S) / (2 * a) = b / a := by field_simp; ring
  have hprod : (b - S) / (2 * a) * ((b + S) / (2 * a)) = c / a := by
    field_simp; nlinarith
  refine ⟨div_pos (by linarith) (by positivity), div_lt_div_of_pos_right (by linarith)
    (by positivity), hsum, hprod, fun x => ?_⟩
  have hfac : a * x ^ 2 - b * x + c = a * ((x - (b - S) / (2 * a)) * (x - (b + S) / (2 * a))) := by
    have e1 : (b - S) / (2 * a) + (b + S) / (2 * a) = b / a := hsum
    have e2 := hprod
    have : (x - (b - S) / (2 * a)) * (x - (b + S) / (2 * a)) =
        x ^ 2 - ((b - S) / (2 * a) + (b + S) / (2 * a)) * x +
          (b - S) / (2 * a) * ((b + S) / (2 * a)) := by ring
    rw [this, e1, e2]; field_simp
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [ha.ne']

/-- **One root.** For `a > 0` and `b² = 4ac`, `ax² − bx + c = 0` iff `x = b/(2a)`. -/
theorem ls_quad_one_root {a b c : ℝ} (ha : 0 < a) (hΔ : b ^ 2 = 4 * a * c) (x : ℝ) :
    a * x ^ 2 - b * x + c = 0 ↔ x = b / (2 * a) := by
  have e : a * x ^ 2 - b * x + c = a * (x - b / (2 * a)) ^ 2 := by
    have hc : c = b ^ 2 / (4 * a) := by field_simp; linarith
    rw [hc]; field_simp; ring
  rw [e, mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  simp [ha.ne']

/-- **No root.** For `a > 0` and `b² < 4ac`, `ax² − bx + c > 0`. -/
theorem ls_quad_no_root {a b c : ℝ} (ha : 0 < a) (hΔ : b ^ 2 < 4 * a * c) (x : ℝ) :
    0 < a * x ^ 2 - b * x + c := by
  have e : a * x ^ 2 - b * x + c = a * (x - b / (2 * a)) ^ 2 + (4 * a * c - b ^ 2) / (4 * a) := by
    field_simp; ring
  rw [e]
  have : 0 < (4 * a * c - b ^ 2) / (4 * a) := div_pos (by linarith) (by positivity)
  have : 0 ≤ a * (x - b / (2 * a)) ^ 2 := by positivity
  linarith

/-- LS, (9.2.7), p. 340: the tree's interest-factor recursion is (9.2.8) with supply `1 + d`. -/
theorem eq_9_2_7 {ε d a b : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    (1 - ε + a * ε) / (2 * a) + (1 - ε + b * ε) / 2 = 1 + d ↔
      b = (1 + 2 * d) / ε - (ε⁻¹ - 1) / a :=
  eq_9_2_8_iff hε ha

/-- LS, pp. 339–340: `α ≠ 0` is a stationary solution of (9.2.7) iff
`εα² − (1 + 2D)α + (1 − ε) = 0`. -/
theorem ls_stationary_quad {ε D α : ℝ} (hε : 0 < ε) (hα : α ≠ 0) :
    α = (1 + 2 * D) / ε - (ε⁻¹ - 1) / α ↔ ε * α ^ 2 - (1 + 2 * D) * α + (1 - ε) = 0 := by
  constructor
  · intro h
    have h' := congrArg (fun z => z * (ε * α)) h
    field_simp at h'
    linarith
  · intro h
    field_simp
    linarith

/-- (9.2.7) in Möbius form: if `r + s = (1 + 2D)/ε` and `rs = ε⁻¹ − 1`, the map is `lsMob r s`. -/
theorem ls_recursion_mob {ε D r s a : ℝ} (hsum : r + s = (1 + 2 * D) / ε)
    (hprod : r * s = ε⁻¹ - 1) : (1 + 2 * D) / ε - (ε⁻¹ - 1) / a = lsMob r s a := by
  unfold lsMob; rw [hsum, hprod]

/-- **Sufficiency for the log economies** (LS, pp. 337–340). Any `α` with `αᵢ > 0`, solving
(9.2.7) with supply shifter `D`, and meeting `½(1 − ε + α₁ε) + ε + T ≤ 1 + D`, gives an
equilibrium with prices `lsPricesOf α` and the offer-curve allocation. -/
theorem ls_log_equilibrium_of_alpha {ε T D : ℝ} {α : ℕ → ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hpos : ∀ i ≥ 1, 0 < α i)
    (hrec : ∀ i ≥ 1, α (i + 1) = (1 + 2 * D) / ε - (ε⁻¹ - 1) / α i)
    (h1 : (1 - ε + α 1 * ε) / 2 + ε + T ≤ 1 + D) :
    lsT0EquilibriumD Real.log (lsYoungEndow ε) (lsOldEndow ε) (lsPricesOf α)
      (fun i => (1 - ε + α i * ε) / 2)
      (fun t => if t ≤ 1 then ε + T else (1 - ε + α (t - 1) * ε) / 2 / α (t - 1)) T D := by
  obtain ⟨hq, hqα⟩ := ls_pricesOf_alpha hpos
  rw [ls_log_equilibrium_iff hε hε1]
  refine ⟨hq, by simp, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [hqα i hi]
    refine ⟨rfl, ?_⟩
    simp only [show ¬ (i + 1 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
  · rw [hqα (i + 1) (by omega), hqα i hi, hrec i hi]
  · rw [hqα 1 le_rfl]; exact h1

/-- **Example 3: the stationary roots** (LS, p. 339). For `d > 0`, `0 < ε < ½`, the equation
`εα² − (1 + 2d)α + (1 − ε) = 0` has roots `0 < r < 1 < s` with `r + s = (1 + 2d)/ε`,
`rs = ε⁻¹ − 1`, and no others. -/
theorem ls_tree_roots {ε d : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hd : 0 < d) :
    ∃ r s, 0 < r ∧ r < 1 ∧ 1 < s ∧ r + s = (1 + 2 * d) / ε ∧ r * s = ε⁻¹ - 1 ∧
      ∀ x, ε * x ^ 2 - (1 + 2 * d) * x + (1 - ε) = 0 ↔ x = r ∨ x = s := by
  obtain ⟨h0, hlt, hsum, hprod, hroots⟩ := ls_quad_two_roots (a := ε) (b := 1 + 2 * d)
    (c := 1 - ε) hε (by linarith) (by linarith) (by nlinarith)
  set r := (1 + 2 * d - √((1 + 2 * d) ^ 2 - 4 * ε * (1 - ε))) / (2 * ε)
  set s := (1 + 2 * d + √((1 + 2 * d) ^ 2 - 4 * ε * (1 - ε))) / (2 * ε)
  have hf1 : (1 - r) * (1 - s) < 0 := by
    have e : ε * ((1 - r) * (1 - s)) = ε * 1 ^ 2 - (1 + 2 * d) * 1 + (1 - ε) := by
      have : (1 - r) * (1 - s) = 1 - (r + s) + r * s := by ring
      rw [this, hsum, hprod]; field_simp
    have : ε * ((1 - r) * (1 - s)) < 0 := by rw [e]; linarith
    rcases mul_neg_iff.1 this with h | h
    · exact h.2
    · exact absurd h.1 (not_lt.2 hε.le)
  have hr1 : r < 1 := by
    rcases (mul_neg_iff.1 hf1) with h | h
    · nlinarith [h.1, h.2]
    · linarith [h.1]
  have hs1 : 1 < s := by
    rcases (mul_neg_iff.1 hf1) with h | h
    · linarith [h.2]
    · linarith [h.1, h.2]
  refine ⟨r, s, h0, hr1, hs1, hsum, ?_, hroots⟩
  rw [hprod]; field_simp

/-- LS, Example 3, p. 338: the economy with a Lucas tree paying `d` at every `t ≥ 1`, owned by the
initial old: their wealth `q₁⁰ε + dΣₜqₜ⁰` must be finite and they consume `ε + dΣₜqₜ⁰/q₁⁰`;
the date-`t` supply is `1 + d`. -/
def lsTreeEquilibrium (ε d : ℝ) (q cy co : ℕ → ℝ) : Prop :=
  Summable (fun t => q (t + 1)) ∧
    lsT0EquilibriumD Real.log (lsYoungEndow ε) (lsOldEndow ε) q cy co
      (d * (∑' t, q (t + 1)) / q 1) d

/-- **Example 3: uniqueness** (LS, p. 339). With the roots `0 < r < 1 < s`, every tree equilibrium
has `αᵢ = r` for all `i ≥ 1`: it is stationary with `α < 1`. -/
theorem ls_tree_unique {ε d r s : ℝ} {q cy co : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hr : 0 < r) (hrs : r < 1) (hs : 1 < s) (hsum : r + s = (1 + 2 * d) / ε)
    (hprod : r * s = ε⁻¹ - 1) (he : lsTreeEquilibrium ε d q cy co) :
    ∀ i ≥ 1, lsAlpha q i = r := by
  obtain ⟨hsumq, he⟩ := he
  obtain ⟨hq, -, -, hrec, -⟩ := (ls_log_equilibrium_iff hε (by linarith)).1 he
  have hm : ∀ k, lsAlpha q (k + 1 + 1) = lsMob r s (lsAlpha q (k + 1)) := fun k => by
    rw [hrec (k + 1) (by omega), ls_recursion_mob hsum hprod]
  have hpos : ∀ i ≥ 1, 0 < lsAlpha q i := fun i hi => div_pos (hq (i + 1) (by omega)) (hq i hi)
  have hα1 : lsAlpha q 1 = r := by
    rcases lt_trichotomy (lsAlpha q 1) r with h | h | h
    · obtain ⟨k, hk⟩ := ls_mob_hits_nonpos (a := fun k => lsAlpha q (k + 1)) hr (hrs.trans hs)
        hm h
      exact absurd (hpos (k + 1) (by omega)) (not_lt.2 hk)
    · exact h
    · exfalso
      have ht := ls_mob_tendsto (a := fun k => lsAlpha q (k + 1)) hr (hrs.trans hs) hm h
      obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds hs))
      have hgrow : ∀ k, q (N + 1) ≤ q (N + 1 + k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hqk := hq (N + 1 + k) (by omega)
          have h1 := hN (N + k) (by omega)
          have e : q (N + 1 + (k + 1)) = q (N + 1 + k) * lsAlpha q (N + k + 1) := by
            unfold lsAlpha
            rw [show N + k + 1 = N + 1 + k by ring, show N + 1 + (k + 1) = N + 1 + k + 1 by ring]
            field_simp
          rw [e]
          nlinarith
      have h0 := hsumq.tendsto_atTop_zero
      have hqN := hq (N + 1) (by omega)
      have hev : ∀ᶠ k in atTop, q (k + 1) < q (N + 1) := h0.eventually (gt_mem_nhds hqN)
      obtain ⟨k, hk⟩ := (hev.and (eventually_ge_atTop N)).exists
      have := hgrow (k - N)
      rw [show N + 1 + (k - N) = k + 1 by omega] at this
      linarith [hk.1]
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact ls_mob_const (a := fun k => lsAlpha q (k + 1)) hr.ne' hm hα1 k

/-- **Example 3: existence** (LS, p. 339). If `0 < r < 1` solves `εr² − (1 + 2d)r + (1 − ε) = 0`,
the stationary `α = r` (prices `qₜ⁰ = r^{t−1}`), the offer curve, and `c₁⁰ = ε + d/(1 − r)` form a
tree equilibrium; the date-1 market clears exactly. -/
theorem ls_tree_exists {ε d r : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hr : 0 < r) (hr1 : r < 1)
    (hquad : ε * r ^ 2 - (1 + 2 * d) * r + (1 - ε) = 0) :
    lsTreeEquilibrium ε d (lsPricesOf fun _ => r) (fun _ => (1 - ε + r * ε) / 2)
      (fun t => if t ≤ 1 then ε + d / (1 - r) else (1 - ε + r * ε) / 2 / r) := by
  have hq : ∀ t, lsPricesOf (fun _ => r) (t + 1) = r ^ t := fun t => by
    simp [lsPricesOf]
  have hsum : HasSum (fun t => lsPricesOf (fun _ => r) (t + 1)) (1 - r)⁻¹ := by
    simp only [hq]; exact hasSum_geometric_of_lt_one hr.le hr1
  have hT : d * (∑' t, lsPricesOf (fun _ => r) (t + 1)) / lsPricesOf (fun _ => r) 1 =
      d / (1 - r) := by
    rw [hsum.tsum_eq, hq 0, pow_zero, div_one, div_eq_mul_inv]
  refine ⟨hsum.summable, ?_⟩
  rw [hT]
  have hrec : ∀ i ≥ 1, (fun _ : ℕ => r) (i + 1) = (1 + 2 * d) / ε - (ε⁻¹ - 1) / r := fun i _ =>
    (ls_stationary_quad hε hr.ne').2 hquad
  have h1 : (1 - ε + r * ε) / 2 + ε + d / (1 - r) ≤ 1 + d := by
    have h1r : 0 < 1 - r := by linarith
    rw [← sub_nonneg]
    have e : 1 + d - ((1 - ε + r * ε) / 2 + ε + d / (1 - r)) =
        (2 * (1 - r) * (1 + d) - (1 - r) * (1 - ε + r * ε) - 2 * (1 - r) * ε - 2 * d) /
          (2 * (1 - r)) := by field_simp; ring
    rw [e]
    apply div_nonneg _ (by positivity)
    nlinarith
  have := ls_log_equilibrium_of_alpha (α := fun _ => r) (T := d / (1 - r)) hε (by linarith)
    (fun _ _ => hr) hrec h1
  simpa using this

/-- **The price of the tree** (LS, p. 339; correction). With `q₁⁰ = 1`, `qₜ⁰ = r^{t−1}`,
`R = 1/r > 1`: the ex-dividend price `p = Σ_{t≥2} qₜ⁰d = d/(R − 1)`, `(p + d)/p = R`; the printed
`Σ_{t≥1} qₜ⁰d` equals `dR/(R − 1) = p + d`. -/
theorem ls_tree_price {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (hr1 : r < 1) :
    (∑' t : ℕ, r ^ (t + 1) * d) = d / (1 / r - 1) ∧
      (d / (1 / r - 1) + d) / (d / (1 / r - 1)) = 1 / r ∧
      (∑' t : ℕ, r ^ t * d) = d / (1 / r - 1) + d := by
  have hR : 0 < 1 / r - 1 := by rw [sub_pos, one_lt_div hr]; exact hr1
  have g1 : (∑' t : ℕ, r ^ t * d) = d / (1 - r) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hr.le hr1]; field_simp
  have g2 : (∑' t : ℕ, r ^ (t + 1) * d) = r * d / (1 - r) := by
    simp only [pow_succ]
    rw [show (fun t : ℕ => r ^ t * r * d) = fun t => r ^ t * (r * d) by ext; ring,
      tsum_mul_right, tsum_geometric_of_lt_one hr.le hr1]
    field_simp
  have h1r : (1 : ℝ) - r ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [g2]; field_simp
  · field_simp; ring
  · rw [g1]; field_simp; ring_nf

/-- **Example 4: stationary `α` exceed one** (LS, p. 340). With `g > 0` and `0 < ε < ½`, every
positive root of `εα² − (1 − 2g)α + (1 − ε) = 0` satisfies `α > 1`. -/
theorem ls_govt_stationary_gt_one {ε g α : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hg : 0 < g)
    (hα : 0 < α) (h : ε * α ^ 2 - (1 + 2 * (-g)) * α + (1 - ε) = 0) : 1 < α := by
  by_contra hle
  push Not at hle
  have : 0 < (1 - α) * (1 - ε - ε * α) + 2 * g * α := by
    have h1 : 0 ≤ (1 - α) * (1 - ε - ε * α) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  nlinarith

/-- **Example 4: the threshold** (LS, p. 340). For `0 < ε < ½`:
`1 − 2g > 0 ∧ (1 − 2g)² > 4ε(1 − ε)` iff `g < (√(1 − ε) − √ε)²/2`. -/
theorem ls_govt_threshold {ε g : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    (0 < 1 - 2 * g ∧ 4 * ε * (1 - ε) < (1 - 2 * g) ^ 2) ↔
      g < (√(1 - ε) - √ε) ^ 2 / 2 := by
  have h1 : √(1 - ε) ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
  have h2 : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  set S := √(1 - ε) * √ε with hS
  have hS0 : 0 ≤ S := by positivity
  have hS2 : S ^ 2 = ε * (1 - ε) := by rw [hS, mul_pow, h1, h2]; ring
  have e : (√(1 - ε) - √ε) ^ 2 / 2 = (1 - 2 * S) / 2 := by
    have : (√(1 - ε) - √ε) ^ 2 = √(1 - ε) ^ 2 + √ε ^ 2 - 2 * S := by rw [hS]; ring
    rw [this, h1, h2]; ring
  rw [e]
  constructor
  · rintro ⟨hp, hq⟩
    have : 2 * S < 1 - 2 * g := by nlinarith
    linarith
  · intro h
    have h3 : 2 * S < 1 - 2 * g := by linarith
    exact ⟨by linarith, by nlinarith⟩

/-- **Example 4: two stationary equilibria** (LS, p. 340). For `0 < g` below the threshold there
are exactly two positive stationary `α`, `1 < r < s`, with `r + s = (1 − 2g)/ε`,
`rs = ε⁻¹ − 1`. -/
theorem ls_govt_two {ε g : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hg : 0 < g)
    (hth : g < (√(1 - ε) - √ε) ^ 2 / 2) :
    ∃ r s, 1 < r ∧ r < s ∧ r + s = (1 + 2 * (-g)) / ε ∧ r * s = ε⁻¹ - 1 ∧
      ∀ x, ε * x ^ 2 - (1 + 2 * (-g)) * x + (1 - ε) = 0 ↔ x = r ∨ x = s := by
  obtain ⟨hp, hΔ⟩ := (ls_govt_threshold hε hε2).2 hth
  have hb : 1 + 2 * (-g) = 1 - 2 * g := by ring
  rw [hb]
  obtain ⟨h0, hlt, hsum, hprod, hroots⟩ := ls_quad_two_roots (a := ε) (b := 1 - 2 * g)
    (c := 1 - ε) hε hp (by linarith) (by linarith)
  refine ⟨_, _, ?_, hlt, hsum, by rw [hprod]; field_simp, hroots⟩
  refine ls_govt_stationary_gt_one hε hε2 hg h0 ?_
  rw [hb]; exact (hroots _).2 (Or.inl rfl)

/-- **Example 4 at the peak: one stationary equilibrium** (LS, p. 340; correction). At
`g = (√(1 − ε) − √ε)²/2`, `α = (1 − 2g)/(2ε)` is the only stationary solution. -/
theorem ls_govt_peak_unique {ε g : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hg : g = (√(1 - ε) - √ε) ^ 2 / 2) (x : ℝ) :
    ε * x ^ 2 - (1 + 2 * (-g)) * x + (1 - ε) = 0 ↔ x = (1 + 2 * (-g)) / (2 * ε) := by
  have h1 : √(1 - ε) ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
  have h2 : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hΔ : (1 + 2 * (-g)) ^ 2 = 4 * ε * (1 - ε) := by
    have e : 1 + 2 * (-g) = 2 * (√(1 - ε) * √ε) := by
      rw [hg]
      have : (√(1 - ε) - √ε) ^ 2 = √(1 - ε) ^ 2 + √ε ^ 2 - 2 * (√(1 - ε) * √ε) := by ring
      rw [this, h1, h2]; ring
    rw [e, mul_pow, mul_pow, h1, h2]; ring
  exact ls_quad_one_root hε hΔ x

/-- **Example 4 above the peak: no stationary equilibrium** (LS, p. 340; correction). For
`g > (√(1 − ε) − √ε)²/2` there is no positive stationary `α`. -/
theorem ls_govt_none {ε g : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hg : (√(1 - ε) - √ε) ^ 2 / 2 < g) (x : ℝ) (hx : 0 < x) :
    ε * x ^ 2 - (1 + 2 * (-g)) * x + (1 - ε) ≠ 0 := by
  have h1 : √(1 - ε) ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
  have h2 : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  set S := √(1 - ε) * √ε with hS
  have hS0 : 0 ≤ S := by positivity
  have hS2 : S ^ 2 = ε * (1 - ε) := by rw [hS, mul_pow, h1, h2]; ring
  have e : (√(1 - ε) - √ε) ^ 2 / 2 = (1 - 2 * S) / 2 := by
    have : (√(1 - ε) - √ε) ^ 2 = √(1 - ε) ^ 2 + √ε ^ 2 - 2 * S := by rw [hS]; ring
    rw [this, h1, h2]; ring
  rw [e] at hg
  have hb : 1 - 2 * g < 2 * S := by linarith
  rcases le_or_gt (1 - 2 * g) 0 with hneg | hpos
  · have : 0 < ε * x ^ 2 - (1 + 2 * (-g)) * x + (1 - ε) := by nlinarith
    exact this.ne'
  · have hΔ : (1 + 2 * (-g)) ^ 2 < 4 * ε * (1 - ε) := by nlinarith
    exact (ls_quad_no_root hε hΔ x).ne'

/-- **Example 4: the continuum** (LS, p. 340). With the stationary roots `1 < r < s`, every
`α₁ ∈ [r, s]` and (9.2.7) with `D = −g` start an equilibrium (`T = 0`). -/
theorem ls_govt_continuum {ε g r s : ℝ} {α : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hr : 1 < r) (hrs : r < s) (hsum : r + s = (1 + 2 * (-g)) / ε) (hprod : r * s = ε⁻¹ - 1)
    (hrec : ∀ i ≥ 1, α (i + 1) = (1 + 2 * (-g)) / ε - (ε⁻¹ - 1) / α i)
    (h1 : r ≤ α 1) (h2 : α 1 ≤ s) :
    lsT0EquilibriumD Real.log (lsYoungEndow ε) (lsOldEndow ε) (lsPricesOf α)
      (fun i => (1 - ε + α i * ε) / 2)
      (fun t => if t ≤ 1 then ε + 0 else (1 - ε + α (t - 1) * ε) / 2 / α (t - 1)) 0 (-g) := by
  have hr0 : 0 < r := by linarith
  have hm : ∀ k, α (k + 1 + 1) = lsMob r s (α (k + 1)) := fun k => by
    rw [hrec (k + 1) (by omega), ls_recursion_mob hsum hprod]
  have hb : ∀ k, r ≤ α (k + 1) := by
    rcases eq_or_lt_of_le h1 with h | h
    · exact fun k => (ls_mob_const (a := fun k => α (k + 1)) hr0.ne' hm h.symm k).ge
    · exact fun k => (ls_mob_between (a := fun k => α (k + 1)) hr0 hrs hm h h2 k).1.le
  have hpos : ∀ i ≥ 1, 0 < α i := fun i hi => by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    linarith [hb k]
  refine ls_log_equilibrium_of_alpha hε (by linarith) hpos hrec ?_
  have hsε : s * ε = 1 - 2 * g - r * ε := by
    have := congrArg (· * ε) hsum
    field_simp at this
    linarith
  nlinarith

/-- **Example 4: convergence to the higher-`α` equilibrium** (LS, p. 340). In any equilibrium with
`α₁ > r`, `αᵢ → s`. -/
theorem ls_govt_converge {ε g r s T : ℝ} {q cy co : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hr : 0 < r) (hrs : r < s) (hsum : r + s = (1 + 2 * (-g)) / ε) (hprod : r * s = ε⁻¹ - 1)
    (he : lsT0EquilibriumD Real.log (lsYoungEndow ε) (lsOldEndow ε) q cy co T (-g))
    (h1 : r < lsAlpha q 1) : Tendsto (lsAlpha q) atTop (𝓝 s) := by
  obtain ⟨-, -, -, hrec, -⟩ := (ls_log_equilibrium_iff hε (by linarith)).1 he
  have hm : ∀ k, lsAlpha q (k + 1 + 1) = lsMob r s (lsAlpha q (k + 1)) := fun k => by
    rw [hrec (k + 1) (by omega), ls_recursion_mob hsum hprod]
  exact (tendsto_add_atTop_iff_nat 1).1 (ls_mob_tendsto hr hrs hm h1)

end LS.OverlappingGenerations
