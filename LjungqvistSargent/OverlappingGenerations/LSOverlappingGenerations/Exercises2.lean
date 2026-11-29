/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOverlappingGenerations.Heterogeneity
import LSOverlappingGenerations.ExamplesTreeGovt

/-!
# Exercises 9.2 (two types) and 9.3 (fiat money and a tree)

LS, Exercises 9.2–9.3, pp. 367–368.

**Exercise 9.2.** Half of each generation is endowed with `(w₁, 0)` ("lenders", type A), half
with `(0, w₂)` ("borrowers", type B), `0 < w₂ < w₁`, log utility; currency `M` per head. All
quantities are per head of the generation.
* (a) Saving functions `s_A(R) = w₁/2`, `s_B(R) = −w₂/(2R)` (`exercise_9_2_a`).
* (b) The unique equilibrium without valued currency has `R = w₂/w₁`, and every young agent
  consumes `(w₁/2, w₂/2)` (`exercise_9_2_b`).
* (c)–(d) `lsEx92Equilibrium`; the equilibria with valued currency are exactly
  `pₜ = 4M/(w₁ − w₂) + c(w₁/w₂)ᵗ`, `c ≥ 0` (`exercise_9_2_d`).
* (e) The unique stationary one is `p = 4M/(w₁ − w₂)` (`exercise_9_2_e`).
* (f) The equilibria are **not** Pareto ranked: a lower `c` gives a higher return
  `Rₜ = pₜ/p_{t+1}` at every date (`ls_ex_return_order`), which every lender and the initial
  money holders strictly prefer and every borrower strictly dislikes; the nonmonetary equilibrium
  (`R = w₂/w₁`, below every monetary return) is the borrowers' favourite (`exercise_9_2_f`).

**Exercise 9.3.** (a) With a tree paying `d > 0` forever there is no equilibrium with valued
fiat currency, whatever the preferences (`exercise_9_3_a`): if both assets are held their
returns are equal, real balances grow at that return and stay below the young's endowment, so
the tree's price relative to real balances, `aₜ/mₜ = a_{t+1}/m_{t+1} + d/m_{t+1}`, would exceed
every multiple of `d/W`. (b) Without fiat currency, with log utility and `w₁ + w₂ = 1`, the
economy is Example 3: a unique equilibrium, stationary with interest factor `R = 1/r > 1`
(`exercise_9_3_b`). (c) is an optional numerical illustration (not formalised).

Departure: in 9.3(b) we take log utility (Exercise 9.1's `γ = 1`) and normalise
`w₁ + w₂ = 1`, as in Example 3.
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- **Exercise 9.2(a): saving functions** (LS, p. 367). At gross return `R > 0` (with consumption
loans), a lender `(w₁, 0)` optimally saves `w₁/2` and a borrower `(0, w₂)` optimally saves
`−w₂/(2R)` (whenever the candidate keeps consumption positive). -/
theorem exercise_9_2_a {R w₁ w₂ s : ℝ} (hR : 0 < R) :
    (0 < w₁ - s → 0 < 0 + R * s → (lsSaveOpt Real.log R w₁ 0 s ↔ s = w₁ / 2)) ∧
      (0 < 0 - s → 0 < w₂ + R * s → (lsSaveOpt Real.log R 0 w₂ s ↔ s = -(w₂ / (2 * R)))) := by
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [ls_het_saving_log hR h1 h2]; simp
  · rw [ls_het_saving_log hR h1 h2]; ring_nf

/-- **Exercise 9.2(b): the equilibrium without valued currency** (LS, p. 367). Per head, the loan
market clears, `½(w₁/2) + ½(−w₂/(2R)) = 0`, iff `R = w₂/w₁`; there every young agent consumes
`(w₁/2, w₂/2)`: the lender `(w₁ − w₁/2, R·w₁/2)`, the borrower `(w₂/(2R), w₂ − w₂/2)`. -/
theorem exercise_9_2_b {R w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hR : 0 < R) :
    ((1 / 2 : ℝ) * (w₁ / 2) + 1 / 2 * (-(w₂ / (2 * R))) = 0 ↔ R = w₂ / w₁) ∧
      (R = w₂ / w₁ → R * (w₁ / 2) = w₂ / 2 ∧ w₂ / (2 * R) = w₁ / 2) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [ls_het_nonmonetary_log (by norm_num) hw₁ hR]
    constructor <;> intro h <;> [rw [h]; rw [h]] <;> field_simp
  · rw [h]; constructor <;> field_simp

/-- LS, Exercise 9.2(c), p. 367: an equilibrium with valued fiat currency: positive prices, and at
each `t ≥ 1` optimal savings `s_A, s_B` of the two types at the return `Rₜ = pₜ/p_{t+1}` whose
per-head sum equals real balances `M/pₜ`. -/
def lsEx92Equilibrium (w₁ w₂ M : ℝ) (p sA sB : ℕ → ℝ) : Prop :=
  (∀ t ≥ 1, 0 < p t) ∧ ∀ t ≥ 1,
    lsSaveOpt Real.log (p t / p (t + 1)) w₁ 0 (sA t) ∧
      lsSaveOpt Real.log (p t / p (t + 1)) 0 w₂ (sB t) ∧ (sA t + sB t) / 2 = M / p t

/-- **Exercise 9.2(d): all equilibria with valued currency** (LS, p. 367). For `M > 0`,
`0 < w₂ < w₁`: positive prices `p` support an equilibrium (with the optimal savings) iff
`pₜ = 4M/(w₁ − w₂) + c(w₁/w₂)ᵗ` for some `c ≥ 0`. -/
theorem exercise_9_2_d {w₁ w₂ M : ℝ} {p : ℕ → ℝ} (hM : 0 < M) (hw₂ : 0 < w₂) (hw : w₂ < w₁) :
    (∃ sA sB, lsEx92Equilibrium w₁ w₂ M p sA sB) ↔
      ∃ c, 0 ≤ c ∧ ∀ t ≥ 1, p t = 4 * M / (w₁ - w₂) + c * (w₁ / w₂) ^ t := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  have hconst : 2 * (2 * M) / (w₁ * (1 - w₂ / w₁)) = 4 * M / (w₁ - w₂) := by
    have : w₁ * (1 - w₂ / w₁) = w₁ - w₂ := by field_simp
    rw [this]; ring
  have h2M : (0 : ℝ) < 2 * M := by positivity
  -- the per-date market condition is (9.4.7) with currency `2M`
  have step : ∀ a b : ℝ, 0 < a → 0 < b →
      ((w₁ / 2 + -(w₂ / (2 * (a / b)))) / 2 = M / a ↔ a = 2 * (2 * M) / w₁ + w₂ / w₁ * b) := by
    intro a b ha hb
    rw [← eq_9_4_7 hw₁ ha]
    constructor <;> intro h <;> field_simp at h ⊢ <;> linarith
  rw [← hconst, ← eq_9_4_8 h2M hw hw₂]
  constructor
  · rintro ⟨sA, sB, hp, h⟩
    refine ⟨hp, fun t ht => ?_⟩
    obtain ⟨hA, hB, hm⟩ := h t ht
    have hR : 0 < p t / p (t + 1) := div_pos (hp t ht) (hp (t + 1) (by omega))
    have eA := ((exercise_9_2_a (w₂ := w₂) hR).1 hA.1 hA.2.1).1 hA
    have eB := ((exercise_9_2_a (w₁ := w₁) hR).2 hB.1 hB.2.1).1 hB
    rw [eA, eB] at hm
    exact (step _ _ (hp t ht) (hp (t + 1) (by omega))).1 hm
  · rintro ⟨hp, h⟩
    refine ⟨fun _ => w₁ / 2, fun t => -(w₂ / (2 * (p t / p (t + 1)))), hp, fun t ht => ?_⟩
    have hpt := hp t ht
    have hpt1 := hp (t + 1) (by omega)
    have hR : 0 < p t / p (t + 1) := div_pos hpt hpt1
    refine ⟨((exercise_9_2_a (w₂ := w₂) hR).1 (by linarith) (by positivity)).2 rfl,
      ((exercise_9_2_a (w₁ := w₁) hR).2 (by
        have : 0 < w₂ / (2 * (p t / p (t + 1))) := by positivity
        linarith) (by field_simp; linarith)).2 rfl,
      (step _ _ hpt hpt1).2 (h t ht)⟩

/-- **Exercise 9.2(e): the unique stationary equilibrium** (LS, p. 367). A constant price level
`p > 0` solves the equilibrium condition `p = 4M/w₁ + (w₂/w₁)p` iff `p = 4M/(w₁ − w₂)`. -/
theorem exercise_9_2_e {w₁ w₂ M p : ℝ} (hw₂ : 0 < w₂) (hw : w₂ < w₁) :
    p = 2 * (2 * M) / w₁ + w₂ / w₁ * p ↔ p = 4 * M / (w₁ - w₂) := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  have hne : w₁ - w₂ ≠ 0 := by linarith
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp; ring

/-- **The return ordering** (Exercises 9.2(f), 9.5(e)). For `P > 0`, `ρ > 1` and `0 ≤ c < c'`,
the gross return `pₜ/p_{t+1}` along `pₜ = P + cρᵗ` exceeds that along `P + c'ρᵗ`, and every such
return exceeds `1/ρ`. -/
theorem ls_ex_return_order {P ρ c c' : ℝ} (hP : 0 < P) (hρ : 1 < ρ) (hc : 0 ≤ c) (hcc : c < c')
    (t : ℕ) :
    (P + c' * ρ ^ t) / (P + c' * ρ ^ (t + 1)) < (P + c * ρ ^ t) / (P + c * ρ ^ (t + 1)) ∧
      1 / ρ < (P + c * ρ ^ t) / (P + c * ρ ^ (t + 1)) := by
  have hρ0 : 0 < ρ := by linarith
  have ht : 0 < ρ ^ t := pow_pos hρ0 t
  have ht1 : ρ ^ t < ρ ^ (t + 1) := pow_lt_pow_right₀ hρ (by omega)
  have hc' : 0 < c' := hc.trans_lt hcc
  have d1 : 0 < P + c * ρ ^ (t + 1) := by positivity
  have d2 : 0 < P + c' * ρ ^ (t + 1) := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ d2 d1]
    nlinarith [mul_pos (mul_pos hP (sub_pos.2 hcc)) (sub_pos.2 ht1)]
  · rw [div_lt_div_iff₀ hρ0 d1, pow_succ]
    nlinarith [mul_nonneg hc ht.le]

/-- **Exercise 9.2(f): the Pareto ranking** (LS, p. 367). Along `pₜ = P + cρᵗ` (`P = 4M/(w₁ − w₂)`,
`ρ = w₁/w₂`) a lender consumes `(w₁/2, Rₜw₁/2)` and a borrower `(w₂/(2Rₜ), w₂/2)`,
`Rₜ = pₜ/p_{t+1}`;
the initial money holders consume `M/p₁` on top of their goods. For `0 ≤ c < c'`: every lender
and the initial money holders strictly prefer `c`, every borrower strictly prefers `c'`, and the
nonmonetary return `w₂/w₁` lies below every monetary return. So the equilibria are not Pareto
ranked. -/
theorem exercise_9_2_f {w₁ w₂ M c c' : ℝ} (hM : 0 < M) (hw₂ : 0 < w₂) (hw : w₂ < w₁)
    (hc : 0 ≤ c) (hcc : c < c') :
    let P := 4 * M / (w₁ - w₂)
    let ρ := w₁ / w₂
    let R := fun (k : ℝ) (t : ℕ) => (P + k * ρ ^ t) / (P + k * ρ ^ (t + 1))
    (∀ t, Real.log (w₁ / 2) + Real.log (R c' t * (w₁ / 2)) <
        Real.log (w₁ / 2) + Real.log (R c t * (w₁ / 2))) ∧
      (∀ t, Real.log (w₂ / (2 * R c t)) + Real.log (w₂ / 2) <
        Real.log (w₂ / (2 * R c' t)) + Real.log (w₂ / 2)) ∧
      M / (P + c' * ρ ^ 1) < M / (P + c * ρ ^ 1) ∧ ∀ t, w₂ / w₁ < R c t := by
  intro P ρ R
  have hw₁ : 0 < w₁ := hw₂.trans hw
  have hP : 0 < P := div_pos (by positivity) (by linarith)
  have hρ : 1 < ρ := by rw [one_lt_div hw₂]; exact hw
  have hρ0 : 0 < ρ := by linarith
  have hord := fun t => ls_ex_return_order hP hρ hc hcc t
  have hc' : 0 < c' := hc.trans_lt hcc
  have hRpos : ∀ k, 0 ≤ k → ∀ t, 0 < R k t := fun k hk t => by
    simp only [R]; positivity
  refine ⟨fun t => ?_, fun t => ?_, ?_, fun t => ?_⟩
  · have := Real.log_lt_log (by have := hRpos c' hc'.le t; positivity)
      (mul_lt_mul_of_pos_right (hord t).1 (by positivity : (0 : ℝ) < w₁ / 2))
    linarith
  · have h1 := hRpos c hc t
    have h2 := hRpos c' hc'.le t
    have := Real.log_lt_log (by positivity)
      (div_lt_div_of_pos_left hw₂ (by positivity) (mul_lt_mul_of_pos_left (hord t).1 two_pos))
    linarith
  · apply div_lt_div_of_pos_left hM (by positivity)
    nlinarith
  · have := (hord t).2
    simp only [ρ, one_div_div] at this
    exact this

/-- **Exercise 9.3(a): no equilibrium with valued fiat currency** (LS, p. 368). Let real balances
`mₜ > 0` and the (ex-dividend) tree price `aₜ ≥ 0` both be held, with common gross return `Rₜ`:
currency, a constant stock, gives `m_{t+1} = Rₜmₜ`, the tree gives `aₜRₜ = a_{t+1} + d`, and the
young's total saving `mₜ + aₜ` is at most their endowment `W`. If `d > 0` this is impossible. -/
theorem exercise_9_3_a {d W : ℝ} {m a R : ℕ → ℝ} (hd : 0 < d) (hm : ∀ t, 0 < m t)
    (ha : ∀ t, 0 ≤ a t) (hmR : ∀ t, m (t + 1) = R t * m t) (haR : ∀ t, a t * R t = a (t + 1) + d)
    (hW : ∀ t, m t + a t ≤ W) : False := by
  -- `aₜ/mₜ = a_{t+1}/m_{t+1} + d/m_{t+1}` and `m_{t+1} ≤ W`
  have hW0 : 0 < W := by linarith [hm 0, ha 0, hW 0]
  have hrel : ∀ t, a t / m t = a (t + 1) / m (t + 1) + d / m (t + 1) := by
    intro t
    have h1 := hm t
    have h2 := hm (t + 1)
    have hR : R t = m (t + 1) / m t := by rw [hmR t]; field_simp
    have := haR t
    rw [hR] at this
    field_simp at this ⊢
    linarith
  have hstep : ∀ t, d / W ≤ d / m (t + 1) := fun t =>
    div_le_div_of_nonneg_left hd.le (hm _) (by linarith [ha (t + 1), hW (t + 1)])
  have hbound : ∀ k : ℕ, a 0 / m 0 ≥ k * (d / W) + a k / m k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hrel k] at ih
      have := hstep k
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (a 0 / m 0 / (d / W))
  have h1 := hbound k
  have h2 : 0 ≤ a k / m k := div_nonneg (ha k) (hm k).le
  have hdW : 0 < d / W := div_pos hd hW0
  rw [div_lt_iff₀ hdW] at hk
  linarith

/-- **Exercise 9.3(b): equilibria without valued fiat currency** (LS, p. 368). With log utility,
`0 < w₂ < w₁`, `w₁ + w₂ = 1` and a tree paying `d > 0`, there is `r ∈ (0, 1)` such that the
stationary allocation with interest factor `r` (gross interest `1/r > 1`) is an equilibrium and
every equilibrium has `αᵢ = r` for all `i ≥ 1`: the equilibrium is unique and stationary. -/
theorem exercise_9_3_b {w₁ w₂ d : ℝ} (hw₂ : 0 < w₂) (hw : w₂ < w₁) (hsum : w₁ + w₂ = 1)
    (hd : 0 < d) :
    ∃ r, 0 < r ∧ r < 1 ∧
      lsTreeEquilibrium w₂ d (lsPricesOf fun _ => r) (fun _ => (1 - w₂ + r * w₂) / 2)
        (fun t => if t ≤ 1 then w₂ + d / (1 - r) else (1 - w₂ + r * w₂) / 2 / r) ∧
      ∀ q cy co, lsTreeEquilibrium w₂ d q cy co → ∀ i ≥ 1, lsAlpha q i = r := by
  have hε2 : w₂ < 1 / 2 := by linarith
  obtain ⟨r, s, hr, hr1, hs, hrs, hprod, hroots⟩ := ls_tree_roots hw₂ hε2 hd
  exact ⟨r, hr, hr1, ls_tree_exists hw₂ hε2 hr hr1 ((hroots r).2 (Or.inl rfl)),
    fun q cy co he => ls_tree_unique hw₂ hε2 hr hr1 hs hrs hprod he⟩

end LS.OverlappingGenerations
