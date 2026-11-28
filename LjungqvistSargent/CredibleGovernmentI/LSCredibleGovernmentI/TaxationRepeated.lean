/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCredibleGovernmentI.Taxation
import LSCredibleGovernmentI.Recursive

/-!
# The repeated taxation example

LS, §24.14.4, pp. 1051–1052: the taxation economy of §24.3.1 repeated forever, with the tax
rates restricted to `Y = [0, τ̄]`, `τ̄ = 1 − α − ε < 1 − α`, and `X = [0, 1]` (`taxr_X`, `taxr_Y`,
`taxr_r`, `taxr_C`). The book's parameters are `α = 0.3`, `δ = 0.8`, `τ̄ = 0.6`.

* `taxr_nash_iff`: for `1/2 ≤ τ̄ < 1 − α` the unique Nash equilibrium is `τ = 1/2`
  ("the model exhibits a unique Nash equilibrium with `τ = 0.5`").
* `taxr_V_lower`: every SPE value is at least `v̲ = r(ℓ(τ̄), 1/2) = min_y max_η r(h(y), η)`
  (`r(ℓ, 1/2)` decreases in `ℓ` and `ℓ` increases in `τ`), and `v̲ = max_η r(ℓ(τ̄), η)`.
* `taxr_worst_value`: if `(1 − δ) v^N + δ v̲ ≤ (1 − δ) W^c(τ̄) + δ v^N`, the interval `[v̲, v^N]` is
  self-generating, so it consists of SPE values and `v̲` is the worst SPE value.
* `taxr_book_worst`: at the book's parameters the condition holds, `v̲ = 3/4 + 2 log(17/40)`
  (`≈ −0.9613`) is the worst SPE value, `v^N = W^c(1/2) = 3/5 − 2 log 2` (`≈ −0.7863`), and
  `W^c(τ̄) = 3/4 + log(9/50)`.
* `taxr_book_abreu`: Abreu's value `v_abreu = (1 − δ) W^c(τ̄) + δ v^R` exceeds `v^N` for every
  Ramsey value `v^R` on `[0, τ̄]` ("Abreu's stick-and-carrot strategy fails to attain a value
  lower than the repeated Nash outcome").
* `taxr_nash_reversion_cutoff`: reversion to Nash supports a Ramsey plan `τ^R` iff
  `δ ≥ G/(G + v^R − v^N)` with `G = r(ℓ(τ^R), 1/2) − W^c(τ^R)` the one-shot gain. With the
  section's numbers this cutoff is about `0.2647`, not the printed `0.2194` (a numerical
  recomputation, recorded in the corrections; the decimal is not proved here).
-/

namespace LS.CredibleGovernmentI

open Miao.DynamicGames

/-- Household actions `X = [0, 1]` (leisure). -/
abbrev taxr_X : Type := Set.Icc (0 : ℝ) 1

/-- Government actions `Y = [0, τ̄]` (tax rates). -/
abbrev taxr_Y (τb : ℝ) : Type := Set.Icc (0 : ℝ) τb

/-- The government's return on `X × Y`. -/
noncomputable def taxr_r (α τb : ℝ) (x : taxr_X) (y : taxr_Y τb) : ℝ := tax_r α x y

/-- The competitive equilibria `x = ℓ(τ)`. -/
def taxr_C (α τb : ℝ) : Set (taxr_X × taxr_Y τb) := {q | (q.1 : ℝ) = tax_ell α q.2}

theorem taxr_abs_log_le {α a : ℝ} (hα : 0 < α) (ha : α ≤ a) (ha2 : a ≤ 2) :
    |Real.log a| ≤ 1 + |Real.log α| := by
  have hapos : 0 < a := hα.trans_le ha
  rw [abs_le]
  constructor
  · have := Real.log_le_log hα ha
    linarith [neg_abs_le (Real.log α)]
  · have := Real.log_le_sub_one_of_pos hapos
    linarith [abs_nonneg (Real.log α)]

/-- The return is bounded: `|r| ≤ 3 + 2 |log α|` on `[0, 1] × [0, τ̄]` (`τ̄ ≤ 1`). -/
theorem taxr_abs_le {α τb : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (hτb : τb ≤ 1)
    (x : taxr_X) (y : taxr_Y τb) : |taxr_r α τb x y| ≤ 3 + 2 * |Real.log α| := by
  obtain ⟨x, hx0, hx1⟩ := x
  obtain ⟨y, hy0, hy1⟩ := y
  unfold taxr_r tax_r tax_u
  simp only
  have h1 := taxr_abs_log_le (a := α + (1 - y) * (1 - x)) hα (by nlinarith) (by nlinarith)
  have h2 := taxr_abs_log_le (a := α + y * (1 - x)) hα (by nlinarith) (by nlinarith)
  have h3 : |x| ≤ 1 := abs_le.2 ⟨by linarith, hx1⟩
  calc |x + Real.log (α + (1 - y) * (1 - x)) + Real.log (α + y * (1 - x))|
      ≤ |x| + |Real.log (α + (1 - y) * (1 - x))| + |Real.log (α + y * (1 - x))| :=
        abs_add_three _ _ _
    _ ≤ 3 + 2 * |Real.log α| := by linarith

/-- LS, §24.14.4, p. 1051: with `1/2 ≤ τ̄ < 1 − α`, `(x, τ)` is a Nash equilibrium iff `τ = 1/2`
(and then `x = ℓ(1/2)`). -/
theorem taxr_nash_iff {α τb : ℝ} (hα : 0 < α) (hτb : 1 / 2 ≤ τb) (hτb2 : τb < 1 - α)
    (x : taxr_X) (y : taxr_Y τb) :
    cg_IsNash (taxr_C α τb) (taxr_r α τb) x y ↔ (y : ℝ) = 1 / 2 ∧ (x : ℝ) = tax_ell α (1 / 2) := by
  obtain ⟨x, hx0, hx1⟩ := x
  obtain ⟨y, hy0, hy1⟩ := y
  have hlt : ∀ t, t ≤ τb → tax_ell α t < 1 := fun t ht => tax_ell_lt_one hα (by linarith)
  constructor
  · rintro ⟨hC, hmax⟩
    have hx : x = tax_ell α y := hC
    simp only
    by_contra hne
    have hy : y ≠ 1 / 2 := fun h => hne ⟨h, by rw [hx, h]⟩
    have h1 := ((tax_best_response hα).1 (hx ▸ hlt y hy1) y hy0 (by linarith)).2 hy
    have h2 := hmax ⟨1 / 2, by norm_num, hτb⟩
    unfold taxr_r at h2
    simp only at h2
    linarith
  · rintro ⟨hy, hx⟩
    simp only at hy hx
    subst hy
    refine ⟨hx, fun η => ?_⟩
    obtain ⟨η, hη0, hη1⟩ := η
    unfold taxr_r
    simp only
    rw [hx]
    exact ((tax_best_response hα).1 (hlt _ hτb) η hη0 (by linarith)).1

/-- LS, §24.14.4 and footnote 16: `v̲ = r(ℓ(τ̄), 1/2)` is the government's best one-period return
given `ℓ(τ̄)`, and every SPE value is at least `v̲` (`v̲ = min_y max_η r(h(y), η)`). -/
theorem taxr_V_lower {α τb δ : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (hτb : 1 / 2 ≤ τb)
    (hτb2 : τb < 1 - α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∀ η, 0 ≤ η → η ≤ τb → tax_r α (tax_ell α τb) η ≤ tax_r α (tax_ell α τb) (1 / 2)) ∧
      ∀ v ∈ ls_V δ (taxr_r α τb) (taxr_C α τb), tax_r α (tax_ell α τb) (1 / 2) ≤ v := by
  have hτ1 : τb ≤ 1 := by linarith
  refine ⟨fun η hη0 hη1 => ((tax_best_response hα).1 (tax_ell_lt_one hα hτb2) η hη0
    (by linarith)).1, ?_⟩
  refine rs_V_lower hδ0 hδ1 (taxr_abs_le hα hα2 hτ1) ?_
  rintro ⟨x, hx0, hx1⟩ ⟨y, hy0, hy1⟩ hC
  have hx : x = tax_ell α y := hC
  refine ⟨⟨1 / 2, by norm_num, hτb⟩, ?_⟩
  unfold taxr_r
  simp only
  rw [hx]
  refine tax_r_half_antitone hα hα2 (tax_ell_nonneg hα y) ?_ (tax_ell_le_one hα τb)
  rw [tax_ell_interior (by linarith), tax_ell_interior (by linarith)]
  exact div_le_div_of_nonneg_left hα.le (by linarith) (by linarith)

/-- LS, §24.14.4: if `(1 − δ) v^N + δ v̲ ≤ (1 − δ) W^c(τ̄) + δ v^N`, with `v̲ = r(ℓ(τ̄), 1/2)` and
`v^N = W^c(1/2)`, the interval `[v̲, v^N]` is self-generating: each value is supported either by
the stick `τ̄` or by the Nash tax `1/2`, with `v̲` as the punishment. Hence every value in
`[v̲, v^N]` is an SPE value and `v̲` is the worst SPE value. -/
theorem taxr_worst_value {α τb δ : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (hτb : 1 / 2 ≤ τb)
    (hτb2 : τb < 1 - α) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcov : (1 - δ) * tax_Wc α (1 / 2) + δ * tax_r α (tax_ell α τb) (1 / 2) ≤
      (1 - δ) * tax_Wc α τb + δ * tax_Wc α (1 / 2)) :
    Set.Icc (tax_r α (tax_ell α τb) (1 / 2)) (tax_Wc α (1 / 2)) ⊆
        ls_V δ (taxr_r α τb) (taxr_C α τb) ∧
      IsLeast (ls_V δ (taxr_r α τb) (taxr_C α τb)) (tax_r α (tax_ell α τb) (1 / 2)) := by
  have hτ1 : τb ≤ 1 := by linarith
  set vl := tax_r α (tax_ell α τb) (1 / 2) with hvl
  set vN := tax_Wc α (1 / 2) with hvN
  set Wb := tax_Wc α τb with hWb
  have hM := taxr_abs_le (τb := τb) hα hα2 hτ1
  obtain ⟨hbr, hlow⟩ := taxr_V_lower hα hα2 hτb hτb2 hδ0.le hδ1
  have hWl : Wb ≤ vl := hbr τb (by linarith) le_rfl
  let ys : taxr_Y τb := ⟨τb, by linarith, le_rfl⟩
  let xs : taxr_X := ⟨tax_ell α τb, tax_ell_nonneg hα τb, tax_ell_le_one hα τb⟩
  let yh : taxr_Y τb := ⟨1 / 2, by norm_num, hτb⟩
  let xh : taxr_X := ⟨tax_ell α (1 / 2), tax_ell_nonneg hα _, tax_ell_le_one hα _⟩
  have hsC : (xs, ys) ∈ taxr_C α τb := rfl
  have hhC : (xh, yh) ∈ taxr_C α τb := rfl
  have hNash : ∀ η : taxr_Y τb, taxr_r α τb xh η ≤ vN :=
    fun η => ((taxr_nash_iff hα hτb hτb2 xh yh).2 ⟨rfl, rfl⟩).2 η
  have hstick : ∀ η : taxr_Y τb, taxr_r α τb xs η ≤ vl :=
    fun η => hbr η.1 η.2.1 η.2.2
  have hrs : taxr_r α τb xs ys = Wb := rfl
  have hrh : taxr_r α τb xh yh = vN := rfl
  have h1 : 0 < 1 - δ := by linarith
  have hSG : ls_SelfGenerating δ (taxr_r α τb) (taxr_C α τb) (Set.Icc vl vN) := by
    rintro v ⟨hv0, hv1⟩
    rcases le_or_gt v ((1 - δ) * Wb + δ * vN) with hcase | hcase
    · refine ⟨xs, ys, (v - (1 - δ) * Wb) / δ, vl, ⟨hsC, ⟨?_, ?_⟩, ⟨le_rfl, hv0.trans hv1⟩,
        fun η => ?_⟩, ?_⟩
      · rw [le_div_iff₀ hδ0]; nlinarith
      · rw [div_le_iff₀ hδ0]; linarith
      · rw [hrs, mul_div_cancel₀ _ hδ0.ne']
        have := mul_le_mul_of_nonneg_left (hstick η) h1.le
        linarith
      · rw [hrs, mul_div_cancel₀ _ hδ0.ne']; ring
    · refine ⟨xh, yh, (v - (1 - δ) * vN) / δ, vl, ⟨hhC, ⟨?_, ?_⟩, ⟨le_rfl, hv0.trans hv1⟩,
        fun η => ?_⟩, ?_⟩
      · rw [le_div_iff₀ hδ0]; linarith
      · rw [div_le_iff₀ hδ0]; nlinarith
      · rw [hrh, mul_div_cancel₀ _ hδ0.ne']
        have := mul_le_mul_of_nonneg_left (hNash η) h1.le
        have h2 : δ * vl ≤ v - (1 - δ) * vN := by linarith
        linarith
      · rw [hrh, mul_div_cancel₀ _ hδ0.ne']; ring
  have hb : Bornology.IsBounded (Set.Icc vl vN) := Metric.isBounded_Icc vl vN
  have hsub : Set.Icc vl vN ⊆ ls_V δ (taxr_r α τb) (taxr_C α τb) :=
    hSG.trans (theorem_24_1 hδ0.le hδ1 hM hb hSG)
  refine ⟨hsub, hsub ⟨le_rfl, ?_⟩, hlow⟩
  have := hbr (1 / 2) (by norm_num) hτb
  have e : tax_r α (tax_ell α τb) (1 / 2) ≤ tax_r α (tax_ell α (1 / 2)) (1 / 2) := by
    refine tax_r_half_antitone hα hα2 (tax_ell_nonneg hα _) ?_ (tax_ell_le_one hα τb)
    rw [tax_ell_interior (by linarith), tax_ell_interior (by linarith)]
    exact div_le_div_of_nonneg_left hα.le (by linarith) (by linarith)
  exact e

/-- **The numerical example** (LS, §24.14.4, p. 1051), at `α = 0.3`, `δ = 0.8`, `τ̄ = 0.6`:
`v^N = W^c(1/2) = 3/5 − 2 log 2` (`≈ −0.7863`), `W^c(τ̄) = 3/4 + log(9/50)` (`≈ −0.9648`),
`v̲ = r(ℓ(τ̄), 1/2) = 3/4 + 2 log(17/40)` (`≈ −0.9613`), and `v̲` is the worst SPE value, with every
value in `[v̲, v^N]` an SPE value. -/
theorem taxr_book_worst :
    tax_Wc (3 / 10) (1 / 2) = 3 / 5 - 2 * Real.log 2 ∧
      tax_Wc (3 / 10) (3 / 5) = 3 / 4 + Real.log (9 / 50) ∧
      tax_r (3 / 10) (tax_ell (3 / 10) (3 / 5)) (1 / 2) = 3 / 4 + 2 * Real.log (17 / 40) ∧
      Set.Icc (3 / 4 + 2 * Real.log (17 / 40)) (3 / 5 - 2 * Real.log 2) ⊆
        ls_V (4 / 5) (taxr_r (3 / 10) (3 / 5)) (taxr_C (3 / 10) (3 / 5)) ∧
      IsLeast (ls_V (4 / 5) (taxr_r (3 / 10) (3 / 5)) (taxr_C (3 / 10) (3 / 5)))
        (3 / 4 + 2 * Real.log (17 / 40)) := by
  have hN : tax_Wc (3 / 10) (1 / 2) = 3 / 5 - 2 * Real.log 2 := by
    rw [tax_Wc_interior (by norm_num) (by norm_num) (by norm_num)]
    have e : (3 / 10 : ℝ) + (1 - 2 * (3 / 10)) * (1 / 2) - (1 / 2) ^ 2 = (2 ^ 2)⁻¹ := by norm_num
    rw [e, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hW : tax_Wc (3 / 10) (3 / 5) = 3 / 4 + Real.log (9 / 50) := by
    rw [tax_Wc_interior (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hl : tax_ell (3 / 10) (3 / 5) = 3 / 4 := by
    rw [tax_ell_interior (by norm_num)]; norm_num
  have hv : tax_r (3 / 10) (tax_ell (3 / 10) (3 / 5)) (1 / 2) = 3 / 4 + 2 * Real.log (17 / 40) := by
    rw [hl]
    unfold tax_r tax_u
    norm_num
    ring
  have hcov : (1 - 4 / 5) * tax_Wc (3 / 10) (1 / 2) +
      4 / 5 * tax_r (3 / 10) (tax_ell (3 / 10) (3 / 5)) (1 / 2) ≤
      (1 - 4 / 5) * tax_Wc (3 / 10) (3 / 5) + 4 / 5 * tax_Wc (3 / 10) (1 / 2) := by
    rw [hN, hW, hv]
    have e1 : Real.log (17 / 40) = Real.log (17 / 20) - Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have e2 : Real.log (9 / 50) = Real.log (18 / 25) - 2 * Real.log 2 := by
      rw [show (18 / 25 : ℝ) = 9 / 50 * 2 ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast
      ring
    have b1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17 / 20)
    have b2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 18 / 25)
    rw [e1, e2]
    norm_num at b1 b2 ⊢
    linarith
  obtain ⟨h1, h2⟩ := taxr_worst_value (α := 3 / 10) (τb := 3 / 5) (δ := 4 / 5) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcov
  rw [hN, hv] at h1
  rw [hv] at h2
  exact ⟨hN, hW, hv, h1, h2⟩

/-- LS, §24.14.4, p. 1051: "Abreu's stick-and-carrot strategy fails to attain a value lower than
the repeated Nash outcome". For any Ramsey value `v^R = max_{τ ∈ [0, τ̄]} W^c(τ)`, the
stick-and-carrot value `v_abreu = (1 − δ) W^c(τ̄) + δ v^R` exceeds `v^N` at the book's
parameters. -/
theorem taxr_book_abreu {vR : ℝ} (hR : ∀ τ, 0 ≤ τ → τ ≤ 3 / 5 → tax_Wc (3 / 10) τ ≤ vR) :
    tax_Wc (3 / 10) (1 / 2) < (1 - 4 / 5) * tax_Wc (3 / 10) (3 / 5) + 4 / 5 * vR := by
  have hR3 := hR (3 / 10) (by norm_num) (by norm_num)
  rw [tax_Wc_interior (by norm_num) (by norm_num) (by norm_num)] at hR3
  rw [tax_Wc_interior (by norm_num) (by norm_num) (by norm_num),
    tax_Wc_interior (by norm_num) (by norm_num) (by norm_num)]
  norm_num at hR3 ⊢
  have e : Real.log (9 / 50) + 4 * Real.log (33 / 100) + 10 * Real.log 2 =
      Real.log 2 + Real.log (9 / 50 * (33 / 100) ^ 4 * 2 ^ 9) := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have b1 := Real.one_sub_inv_le_log_of_pos
    (by norm_num : (0 : ℝ) < 9 / 50 * (33 / 100) ^ 4 * 2 ^ 9)
  have b2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have e2 : Real.log (1 / 4) = -2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring
  norm_num at b1 b2
  rw [e2]
  linarith

/-- LS, §24.14.4, p. 1052, the cutoff for Nash reversion. Let `τ^R ∈ [0, τ̄]` maximise `W^c` on
`[0, τ̄]`, with `v^R = W^c(τ^R)`, `v^N = W^c(1/2)`, and one-shot gain
`G = r(ℓ(τ^R), 1/2) − W^c(τ^R)`. Reversion to Nash supports repetition of the Ramsey outcome,
i.e. `(1 − δ) r(ℓ(τ^R), η) + δ v^N ≤ v^R` for all `η ∈ [0, τ̄]`, iff `δ ≥ G/(G + v^R − v^N)`. -/
theorem taxr_nash_reversion_cutoff {α τb δ τR : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hτb : 1 / 2 ≤ τb) (hτb2 : τb < 1 - α) (hδ1 : δ < 1) (hτR0 : 0 ≤ τR) (hτR1 : τR ≤ τb)
    (hmax : ∀ τ, 0 ≤ τ → τ ≤ τb → tax_Wc α τ ≤ tax_Wc α τR) :
    (∀ η, 0 ≤ η → η ≤ τb →
      (1 - δ) * tax_r α (tax_ell α τR) η + δ * tax_Wc α (1 / 2) ≤ tax_Wc α τR) ↔
      (tax_r α (tax_ell α τR) (1 / 2) - tax_Wc α τR) /
        (tax_r α (tax_ell α τR) (1 / 2) - tax_Wc α τR + (tax_Wc α τR - tax_Wc α (1 / 2))) ≤
        δ := by
  let yR : taxr_Y τb := ⟨τR, hτR0, hτR1⟩
  let xR : taxr_X := ⟨tax_ell α τR, tax_ell_nonneg hα τR, tax_ell_le_one hα τR⟩
  have hbr : ∀ η, 0 ≤ η → η ≤ τb → tax_r α (tax_ell α τR) η ≤ tax_r α (tax_ell α τR) (1 / 2) :=
    fun η h0 h1 => ((tax_best_response hα).1 (tax_ell_lt_one hα (by linarith)) η h0
      (by linarith)).1
  have hvR : tax_Wc α (1 / 2) < tax_Wc α τR :=
    (tax_Wc_half_lt hα hα2).trans_le (hmax _ (by linarith) (by linarith))
  have key := rep_trigger_cutoff (r := taxr_r α τb) (δ := δ) (vN := tax_Wc α (1 / 2))
    (G := tax_r α (tax_ell α τR) (1 / 2) - tax_Wc α τR) (xt := xR) (yt := yR) hδ1
    (fun η => by
      have := hbr η.1 η.2.1 η.2.2
      unfold taxr_r tax_Wc; simp only [xR, yR]; linarith)
    ⟨⟨1 / 2, by norm_num, hτb⟩, by unfold taxr_r tax_Wc; simp only [xR, yR]⟩
    (by unfold taxr_r; simp only [xR, yR]; exact hvR)
  have e : taxr_r α τb xR yR = tax_Wc α τR := rfl
  rw [e] at key
  rw [← key]
  constructor
  · intro h η
    exact h η.1 η.2.1 η.2.2
  · intro h η h0 h1
    exact h ⟨η, h0, h1⟩

end LS.CredibleGovernmentI
