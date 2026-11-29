/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAggregateLaborSupply.KrusellBellman

/-!
# Krusell et al.: completing the verification of (31.9.4)

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.9.2,
pp. 1359-1362. "We leave as an exercise for the reader to complete the verification of
conjectured value function (31.9.1)": here it is, for all segments.

* The working value equals `V` on `(a_lim, a^⋆]`: below `a̲` by staying put (work forever,
  `c = w + ra`, `ks_stay_work`), on `[a̲, a^⋆]` by (31.9.5) (`ks_mid_work`); together
  `ks_work_eq`. The leisure value equals `V` on `[a⋆, ∞)`: on `[a⋆, ā]` by (31.9.7)
  (`ks_mid_leisure`), above `ā` by staying put (`c = ra`, `ks_stay_leisure`); together
  `ks_leisure_eq`.
* **Strict preferences**: on `(a_lim, a⋆)` every no-work choice is strictly worse than `V`, and
  on `(a^⋆, ∞)` every work choice is (`ks_strict_work`, `ks_strict_leisure`). So agents
  below `a̲` strictly prefer to work forever and agents above `ā` never to work, and on
  `(a̲, a⋆)` (`(a^⋆, ā)`) agents strictly prefer to work (not to work).
* **(31.9.4)** for `β ≥ 1/2` (`eq_31_9_4`): `V(a)` is the maximum over `n ∈ {0, 1}` and `a′`.
* For `β < 1/2` no choice attains `V(a)` on the nonempty interval `(a^⋆, a⋆)`
  (`ks_beta_needed`): the book's assumption `β > 1/2` cannot be dropped.
-/

namespace LS.AggregateLaborSupply

open Set

variable {β w B : ℝ}

/-- `c*(a) = w/B` only on `[a̲, ā]`. -/
theorem ks_C_eq_mid (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (h : ksC β w B a = w / B) : ksAlo β w B ≤ a ∧ a ≤ ksAhi β w B := by
  have h1β : 0 < 1 - β := by linarith
  have hlo := (ks_fixed (w := w) hβ0 hβ1 hB).1
  have hhi := (ks_fixed (w := w) hβ0 hβ1 hB).2
  constructor
  · by_contra hc; push Not at hc
    rw [(ks_poor hβ0 hβ1 hw hc.le).2] at h
    -- `(1 − β)a/β + w < (1 − β)a̲/β + w = w/B`
    have e : (1 - β) * ksAlo β w B / β + w = w / B := by
      field_simp at hlo ⊢; linarith
    have : (1 - β) * a / β < (1 - β) * ksAlo β w B / β :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hc h1β) hβ0
    linarith
  · by_contra hc; push Not at hc
    rw [(ks_rich hβ0 hβ1 hw hc.le).2] at h
    have e : (1 - β) * ksAhi β w B / β = w / B := by
      field_simp at hhi ⊢; linarith
    have : (1 - β) * ksAhi β w B / β < (1 - β) * a / β :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hc h1β) hβ0
    linarith

/-- If `(1 − β)n + βψ*(a′) = ψ*(a)`, then `c*(a) = (1 − β)(a/β + wn − a′) + βc*(a′)`. -/
theorem ks_C_comb (hβ0 : 0 < β) {a n a' : ℝ}
    (hψ : (1 - β) * n + β * ksPsi β w B a' = ksPsi β w B a) :
    ksC β w B a = (1 - β) * (a / β + w * n - a') + β * ksC β w B a' := by
  simp only [ksC]; rw [← hψ]; field_simp; ring

/-- In the middle region the lottery weight is affine: `ψ*(a) = 1/B − (1 − β)a/(βw)`. -/
theorem ks_mid_psi (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) {a : ℝ} (h1 : ksAlo β w B ≤ a)
    (h2 : a ≤ ksAhi β w B) : ksPsi β w B a = 1 / B - (1 - β) * a / (β * w) := by
  rw [(ks_mid hβ0 hβ1 hw h1 h2).1, ks_raw_eq hβ0 hw]

/-- `a⋆ ≤ ā` and `a̲ ≤ a^⋆` for every `β ∈ (0, 1)`. -/
theorem ks_star_bounds (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) :
    ksAsLo β w B ≤ ksAhi β w B ∧ ksAlo β w B ≤ ksAsHi β w B := by
  have h1β : 0 < 1 - β := by linarith
  have e : ksAhi β w B - ksAlo β w B = β * w / (1 - β) := by
    unfold ksAhi ksAlo; ring
  have : β * w ≤ β * w / (1 - β) := by
    rw [le_div_iff₀ h1β]; nlinarith [mul_pos hβ0 hw]
  unfold ksAsLo ksAsHi
  constructor <;> linarith

/-- **Working forever below `a̲`** (LS p. 1358): for `a ∈ (a_lim, a̲]`, `a′ = a` and
`c = w + ra` attain `V(a)`. -/
theorem ks_stay_work (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (ha : ksAlim β w < a) (h : a ≤ ksAlo β w B) :
    0 < a / β + w * 1 - a ∧
      Real.log (a / β + w * 1 - a) - B * 1 + β * ksV β w B a = ksV β w B a := by
  refine ⟨?_, ks_bellman_eq hβ0 hβ1 hw hB ha ?_ ?_⟩
  · have := ks_C_pos hβ0 hβ1 hw hB ha
    rw [(ks_poor hβ0 hβ1 hw h).2] at this
    have e : a / β + w * 1 - a = (1 - β) * a / β + w := by field_simp; ring
    rw [e]; exact this
  · rw [(ks_poor hβ0 hβ1 hw h).2]; field_simp; ring
  · rw [(ks_poor hβ0 hβ1 hw h).1]; ring

/-- **Working in the middle region** (LS pp. 1360-1361): for `a ∈ [a̲, a^⋆]`,
`a′ = a/β + w − w/B ∈ [a̲, ā]` (31.9.5) and `c = w/B` attain `V(a)`. -/
theorem ks_mid_work (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (h : ksAlo β w B ≤ a) (has : a ≤ ksAsHi β w B) :
    ksAlo β w B ≤ a / β + w - w / B ∧ a / β + w - w / B ≤ ksAhi β w B ∧
      a / β + w * 1 - (a / β + w - w / B) = w / B ∧
      Real.log (a / β + w * 1 - (a / β + w - w / B)) - B * 1 +
        β * ksV β w B (a / β + w - w / B) = ksV β w B a := by
  have hah : a ≤ ksAhi β w B := has.trans (by unfold ksAsHi; nlinarith [mul_pos hβ0 hw])
  have hfx := (ks_fixed (w := w) hβ0 hβ1 hB).1
  have hlo' : ksAlo β w B ≤ a / β + w - w / B := by
    have : ksAlo β w B / β ≤ a / β := div_le_div_of_nonneg_right h hβ0.le
    linarith
  have hhi' : a / β + w - w / B ≤ ksAhi β w B := by
    have := ks_fn12 (w := w) hβ0 hβ1 hB
    have : a / β ≤ ksAsHi β w B / β := div_le_div_of_nonneg_right has hβ0.le
    linarith
  have hlim' : ksAlim β w < a / β + w - w / B := (ks_order_lim hβ0 hβ1 hw hB).trans_le hlo'
  have hc : a / β + w * 1 - (a / β + w - w / B) = w / B := by ring
  refine ⟨hlo', hhi', hc, ks_bellman_eq hβ0 hβ1 hw hB hlim' ?_ ?_⟩
  · rw [hc, (ks_mid hβ0 hβ1 hw hlo' hhi').2]
  · rw [ks_mid_psi hβ0 hβ1 hw hlo' hhi', ks_mid_psi hβ0 hβ1 hw h hah]
    field_simp
    ring

/-- **Leisure in the middle region** (LS pp. 1361-1362): for `a ∈ [a⋆, ā]`,
`a′ = a/β − w/B ∈ [a̲, ā]` (31.9.7) and `c = w/B` attain `V(a)`. -/
theorem ks_mid_leisure (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (has : ksAsLo β w B ≤ a) (h : a ≤ ksAhi β w B) :
    ksAlo β w B ≤ a / β - w / B ∧ a / β - w / B ≤ ksAhi β w B ∧
      a / β + w * 0 - (a / β - w / B) = w / B ∧
      Real.log (a / β + w * 0 - (a / β - w / B)) - B * 0 +
        β * ksV β w B (a / β - w / B) = ksV β w B a := by
  have hlo : ksAlo β w B ≤ a := le_trans (by unfold ksAsLo; nlinarith [mul_pos hβ0 hw]) has
  have hfx := (ks_fixed (w := w) hβ0 hβ1 hB).2
  have hlo' : ksAlo β w B ≤ a / β - w / B := by
    have := ks_fn13 (w := w) hβ0 hβ1 hB
    have : ksAsLo β w B / β ≤ a / β := div_le_div_of_nonneg_right has hβ0.le
    linarith
  have hhi' : a / β - w / B ≤ ksAhi β w B := by
    have : a / β ≤ ksAhi β w B / β := div_le_div_of_nonneg_right h hβ0.le
    linarith
  have hlim' : ksAlim β w < a / β - w / B := (ks_order_lim hβ0 hβ1 hw hB).trans_le hlo'
  have hc : a / β + w * 0 - (a / β - w / B) = w / B := by ring
  refine ⟨hlo', hhi', hc, ks_bellman_eq hβ0 hβ1 hw hB hlim' ?_ ?_⟩
  · rw [hc, (ks_mid hβ0 hβ1 hw hlo' hhi').2]
  · rw [ks_mid_psi hβ0 hβ1 hw hlo' hhi', ks_mid_psi hβ0 hβ1 hw hlo h]
    field_simp
    ring

/-- **Never working above `ā`** (LS pp. 1358-1359): for `a ≥ ā`, `a′ = a` and `c = ra` attain
`V(a)`. -/
theorem ks_stay_leisure (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (h : ksAhi β w B ≤ a) :
    0 < a / β + w * 0 - a ∧
      Real.log (a / β + w * 0 - a) - B * 0 + β * ksV β w B a = ksV β w B a := by
  have hlo : ksAlo β w B ≤ a :=
    ((ks_star_bounds hβ0 hβ1 hw).2.trans (by unfold ksAsHi; nlinarith [mul_pos hβ0 hw])).trans h
  have ha : ksAlim β w < a := (ks_order_lim hβ0 hβ1 hw hB).trans_le hlo
  refine ⟨?_, ks_bellman_eq hβ0 hβ1 hw hB ha ?_ ?_⟩
  · have := ks_C_pos hβ0 hβ1 hw hB ha
    rw [(ks_rich hβ0 hβ1 hw h).2] at this
    have e : a / β + w * 0 - a = (1 - β) * a / β := by field_simp; ring
    rw [e]; exact this
  · rw [(ks_rich hβ0 hβ1 hw h).2]; field_simp; ring
  · rw [(ks_rich hβ0 hβ1 hw h).1]; ring

/-- **The working value equals `V` on `(a_lim, a^⋆]`** (LS pp. 1358 and 1361). -/
theorem ks_work_eq (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (ha : ksAlim β w < a) (has : a ≤ ksAsHi β w B) :
    ∃ a', ksAlim β w < a' ∧ 0 < a / β + w * 1 - a' ∧
      Real.log (a / β + w * 1 - a') - B * 1 + β * ksV β w B a' = ksV β w B a := by
  rcases le_or_gt a (ksAlo β w B) with h | h
  · exact ⟨a, ha, ks_stay_work hβ0 hβ1 hw hB ha h⟩
  · obtain ⟨h1, _, h3, h4⟩ := ks_mid_work hβ0 hβ1 hw hB h.le has
    exact ⟨_, (ks_order_lim hβ0 hβ1 hw hB).trans_le h1, by rw [h3]; positivity, h4⟩

/-- **The leisure value equals `V` on `[a⋆, ∞)`** (LS pp. 1358-1359 and 1362). -/
theorem ks_leisure_eq (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (has : ksAsLo β w B ≤ a) :
    ∃ a', ksAlim β w < a' ∧ 0 < a / β + w * 0 - a' ∧
      Real.log (a / β + w * 0 - a') - B * 0 + β * ksV β w B a' = ksV β w B a := by
  rcases le_or_gt (ksAhi β w B) a with h | h
  · have hlo : ksAlo β w B ≤ a := le_trans (by unfold ksAsLo; nlinarith [mul_pos hβ0 hw]) has
    exact ⟨a, (ks_order_lim hβ0 hβ1 hw hB).trans_le hlo, ks_stay_leisure hβ0 hβ1 hw hB h⟩
  · obtain ⟨h1, _, h3, h4⟩ := ks_mid_leisure hβ0 hβ1 hw hB has h.le
    exact ⟨_, (ks_order_lim hβ0 hβ1 hw hB).trans_le h1, by rw [h3]; positivity, h4⟩

/-- **Strict preference for work below `a⋆`** (LS p. 1362, "the reader can verify"): for
`a ∈ (a_lim, a⋆)`, every no-work choice `a′` is strictly worse than `V(a)`. -/
theorem ks_strict_work (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a a' : ℝ}
    (ha : ksAlim β w < a) (has : a < ksAsLo β w B) (ha' : ksAlim β w < a')
    (hc : 0 < a / β + w * 0 - a') :
    Real.log (a / β + w * 0 - a') - B * 0 + β * ksV β w B a' < ksV β w B a := by
  refine (ks_bellman hβ0 hβ1 hw hB ha ⟨le_rfl, zero_le_one⟩ ha' hc).2 ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨hcc, hψ⟩ := hcon
  have hpsi := ks_psi_mem (β := β) (w := w) (B := B) a'
  have hCa := ks_C_comb (w := w) (B := B) (n := 0) hβ0 hψ
  rw [hcc] at hCa
  have hCa' : ksC β w B a = ksC β w B a' := by rw [hCa]; ring
  rcases le_or_gt a (ksAlo β w B) with h | h
  · -- `ψ*(a) = 1 > β ≥ βψ*(a′)`
    rw [(ks_poor hβ0 hβ1 hw h).1] at hψ
    nlinarith [hpsi.2]
  · have hah : a ≤ ksAhi β w B := has.le.trans (ks_star_bounds hβ0 hβ1 hw).1
    rw [(ks_mid hβ0 hβ1 hw h.le hah).2] at hCa'
    have hmid' := ks_C_eq_mid hβ0 hβ1 hw hB hCa'.symm
    -- `a′ = a/β − w/B < a⋆/β − w/B = a̲`
    have hval : a' = a / β - w / B := by
      have : a / β + w * 0 - a' = w / B := by rw [hcc, ← hCa']
      linarith
    have := ks_fn13 (w := w) hβ0 hβ1 hB
    have : a / β < ksAsLo β w B / β := div_lt_div_of_pos_right has hβ0
    linarith [hmid'.1]

/-- **Strict preference for leisure above `a^⋆`** (LS p. 1362, "the reader can verify"): for
`a > a^⋆`, every work choice `a′` is strictly worse than `V(a)`. -/
theorem ks_strict_leisure (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a a' : ℝ}
    (ha : ksAlim β w < a) (has : ksAsHi β w B < a) (ha' : ksAlim β w < a')
    (hc : 0 < a / β + w * 1 - a') :
    Real.log (a / β + w * 1 - a') - B * 1 + β * ksV β w B a' < ksV β w B a := by
  refine (ks_bellman hβ0 hβ1 hw hB ha ⟨zero_le_one, le_rfl⟩ ha' hc).2 ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨hcc, hψ⟩ := hcon
  have hpsi := ks_psi_mem (β := β) (w := w) (B := B) a'
  have hCa := ks_C_comb (w := w) (B := B) (n := 1) hβ0 hψ
  rw [hcc] at hCa
  have hCa' : ksC β w B a = ksC β w B a' := by rw [hCa]; ring
  rcases le_or_gt (ksAhi β w B) a with h | h
  · -- `ψ*(a) = 0 < 1 − β ≤ (1 − β) + βψ*(a′)`
    rw [(ks_rich hβ0 hβ1 hw h).1] at hψ
    nlinarith [hpsi.1]
  · have hal : ksAlo β w B ≤ a := (ks_star_bounds hβ0 hβ1 hw).2.trans has.le
    rw [(ks_mid hβ0 hβ1 hw hal h.le).2] at hCa'
    have hmid' := ks_C_eq_mid hβ0 hβ1 hw hB hCa'.symm
    -- `a′ = a/β + w − w/B > a^⋆/β + w − w/B = ā`
    have hval : a' = a / β + w - w / B := by
      have : a / β + w * 1 - a' = w / B := by rw [hcc, ← hCa']
      linarith
    have := ks_fn12 (w := w) hβ0 hβ1 hB
    have : ksAsHi β w B / β < a / β := div_lt_div_of_pos_right has hβ0
    linarith [hmid'.2]

/-- **(31.9.4)**, LS p. 1359: for `β ≥ 1/2` the guess `V` solves the Bellman equation on
`(a_lim, ∞)`: no choice `(n ∈ {0, 1}, a′)` beats `V(a)`, and some choice attains it. -/
theorem eq_31_9_4 (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hB : 0 < B) {a : ℝ}
    (ha : ksAlim β w < a) :
    (∀ n ∈ ({0, 1} : Set ℝ), ∀ a', ksAlim β w < a' → 0 < a / β + w * n - a' →
      Real.log (a / β + w * n - a') - B * n + β * ksV β w B a' ≤ ksV β w B a) ∧
    (1 / 2 ≤ β → ∃ n ∈ ({0, 1} : Set ℝ), ∃ a', ksAlim β w < a' ∧ 0 < a / β + w * n - a' ∧
      Real.log (a / β + w * n - a') - B * n + β * ksV β w B a' = ksV β w B a) := by
  refine ⟨fun n hn a' ha' hc => ks_bellman_le hβ0 hβ1 hw hB ha ?_ ha' hc, fun hβ => ?_⟩
  · rcases hn with h | h <;> rw [h]
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  · rcases le_or_gt a (ksAsHi β w B) with h | h
    · obtain ⟨a', h1, h2, h3⟩ := ks_work_eq hβ0 hβ1 hw hB ha h
      exact ⟨1, Or.inr rfl, a', h1, h2, h3⟩
    · have hst : ksAsLo β w B ≤ ksAsHi β w B := by
        unfold ksAsLo ksAsHi ksAlo ksAhi
        have : 0 < 1 - β := by linarith
        have e : β * w / (1 - β) * (1 / B) - β * w - (β * w / (1 - β) * (1 / B - 1) + β * w) =
            β * w * (2 * β - 1) / (1 - β) := by field_simp; ring
        have : 0 ≤ β * w * (2 * β - 1) / (1 - β) := by
          have : 0 ≤ 2 * β - 1 := by linarith
          positivity
        linarith
      obtain ⟨a', h1, h2, h3⟩ := ks_leisure_eq hβ0 hβ1 hw hB (hst.trans h.le)
      exact ⟨0, Or.inl rfl, a', h1, h2, h3⟩

/-- **`β > 1/2` is needed** (LS p. 1362): for `β < 1/2` the interval `(a^⋆, a⋆)` is nonempty and
on it every choice `(n ∈ {0, 1}, a′)` is strictly worse than `V(a)`, so the guess (31.9.1)
does not solve (31.9.4) there. -/
theorem ks_beta_needed (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (hw : 0 < w) (hB : 0 < B) :
    ksAsHi β w B < ksAsLo β w B ∧
    ∀ a, ksAsHi β w B < a → a < ksAsLo β w B → ∀ n ∈ ({0, 1} : Set ℝ), ∀ a',
      ksAlim β w < a' → 0 < a / β + w * n - a' →
        Real.log (a / β + w * n - a') - B * n + β * ksV β w B a' < ksV β w B a := by
  have hβ1' : β < 1 := by linarith
  refine ⟨?_, fun a h1 h2 n hn a' ha' hc => ?_⟩
  · unfold ksAsLo ksAsHi ksAlo ksAhi
    have : 0 < 1 - β := by linarith
    have e : β * w / (1 - β) * (1 / B - 1) + β * w - (β * w / (1 - β) * (1 / B) - β * w) =
        β * w * (1 - 2 * β) / (1 - β) := by field_simp; ring
    have : 0 < β * w * (1 - 2 * β) / (1 - β) := by
      have : 0 < 1 - 2 * β := by linarith
      positivity
    linarith
  · have ha : ksAlim β w < a :=
      (ks_order_lim hβ0 hβ1' hw hB).trans_le ((ks_star_bounds hβ0 hβ1' hw).2.trans h1.le)
    rcases hn with h | h <;> subst h
    · exact ks_strict_work hβ0 hβ1' hw hB ha h2 ha' hc
    · exact ks_strict_leisure hβ0 hβ1' hw hB ha h1 ha' hc

end LS.AggregateLaborSupply
