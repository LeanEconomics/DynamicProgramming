/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOverlappingGenerations.TimeZero
import LSOverlappingGenerations.Mobius

/-!
# Computing equilibria: Examples 2 and 5 (log utility)

LS, §9.2.4, Examples 1, 2 and 5, pp. 337–341. Log utility, endowment (9.2.4) `(1 − ε, ε)`,
`0 < ε < ½`. We allow an aggregate supply shifter `D` (`lsT0EquilibriumD`; `D = d` is the Lucas
tree of Example 3, `D = −g` the government of Example 4, both in `ExamplesTreeGovt`) and write
`αᵢ = q_{i+1}⁰/qᵢ⁰` (`lsAlpha`).

* **Characterisation** (`ls_log_equilibrium_iff`): an equilibrium is exactly a positive price
  sequence whose `αᵢ` satisfy (9.2.8) — equivalently (9.2.9), or (9.2.7) with `D` (`eq_9_2_8_iff`)
  — with the offer curve `cᵢⁱ = ½(1 − ε + αᵢε)`, `c_{i+1}ⁱ = cᵢⁱ/αᵢ`, and the date-1 constraint
  `½(1 − ε + α₁ε) + ε + T ≤ 1 + D`.
* **Example 5.** (9.2.9) is the Möbius map with fixed points `1` and `θ = (1 − ε)/ε`
  (`ls_eq_9_2_9_mob`). Every equilibrium has `αᵢ ≥ 1` (`ls_log_alpha_ge_one`) and
  `α₁ ≤ θ` (`ls_example5_alpha1_le`); conversely every `α₁ ∈ [1, θ]` starts an equilibrium
  (`ls_example5_equilibrium`); for `α₁ > 1`, `αᵢ → θ = u'(ε)/u'(1 − ε)` (`ls_example5_tendsto`,
  `ls_example5_theta_eq`); `αᵢ ≡ 1` is equilibrium H; `1` is unstable and `θ` stable
  (`ls_example5_stability`).
* **Example 2** (endowment `δ` "at `t = +∞`"): the initial old's wealth `q₁ε + δ lim qₜ` requires
  a finite limit (`lsEx2Equilibrium`). Every equilibrium has `qₜ⁰ = q₁⁰` and `δ ≤ ½ − ε`
  (`ls_example2_unique`); for `0 ≤ δ ≤ ½ − ε` it exists (`ls_example2_exists`).

**Corrections.**
1. (p. 341) "α₁ < 1 will not work because (9.2.8) implies that the tail of `{αᵢ}` is an unbounded
   negative sequence" is false: the true reason is that some `αᵢ ≤ 0` (`ls_example5_below_one`);
   with `ε = 1/5`, `α₁ = 19/20` the sequence is `15/19, −1/15, 65, …` and converges to `4`
   (`ls_example5_tail_counterexample`).
2. (p. 341) "So is any `αᵢ` sequence satisfying (9.2.8) and `α₁ ≥ 1`" omits `α₁ ≤ (1 − ε)/ε`:
   for `α₁ > (1 − ε)/ε` the young demand `c₁¹ > 1 − ε`, infeasible at date 1
   (`ls_example5_alpha1_le`, `ls_example5_above_theta`).
3. (p. 337) Example 2 with `δ = 1 − ε` has **no** equilibrium (`ls_example2_printed`): at
   `qₜ⁰ = 1` the initial old would consume `ε + δ = 1`, leaving nothing for the young, who demand
   `½`. The claim holds for `0 ≤ δ ≤ ½ − ε` (`ls_example2_exists`, `ls_example2_unique`).
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- LS, Examples 3–4, pp. 338–340: a time-0 equilibrium in which the date-`t` aggregate supply is
`yₜᵗ + yₜ^{t−1} + D` (`D = d`: the tree's dividend; `D = −g`: government purchases), with
transfer `T` to the initial old and free disposal at `t = 1`. -/
def lsT0EquilibriumD (u : ℝ → ℝ) (yy yo q cy co : ℕ → ℝ) (T D : ℝ) : Prop :=
  (∀ t ≥ 1, 0 < q t) ∧ co 1 = yo 1 + T ∧
    (∀ i ≥ 1, lsHouseholdOpt u (q i) (q (i + 1)) (yy i) (yo (i + 1)) (cy i) (co (i + 1))) ∧
    (∀ t ≥ 2, cy t + co t = yy t + yo t + D) ∧ cy 1 + co 1 ≤ yy 1 + yo 1 + D

/-- With `D = 0`, `lsT0EquilibriumD` is the equilibrium of §9.2. -/
theorem ls_T0_eq_D_zero {u : ℝ → ℝ} {yy yo q cy co : ℕ → ℝ} {T : ℝ} :
    lsT0EquilibriumD u yy yo q cy co T 0 ↔ lsT0Equilibrium u yy yo q cy co T := by
  simp [lsT0EquilibriumD, lsT0Equilibrium]

/-- LS, p. 335: `αᵢ = q_{i+1}⁰/qᵢ⁰`, the reciprocal of the gross interest rate. -/
noncomputable def lsAlpha (q : ℕ → ℝ) (i : ℕ) : ℝ := q (i + 1) / q i

/-- **The log offer curve** (LS, Example 5, p. 340): at prices `(q₁, q₂)`, `α = q₂/q₁`, the
optimum is `c₁ = ½(e₁ + αe₂)`, `c₂ = c₁/α`. -/
theorem ls_log_household {q₁ q₂ e₁ e₂ x y : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    lsHouseholdOpt Real.log q₁ q₂ e₁ e₂ x y ↔
      0 < x ∧ 0 < y ∧ x = (e₁ + q₂ / q₁ * e₂) / 2 ∧ y = x / (q₂ / q₁) := by
  rw [ls_householdOpt_normalise hq₁]
  have hα : 0 < q₂ / q₁ := div_pos hq₂ hq₁
  constructor
  · rintro ⟨hx, hy, hb, hopt⟩
    simp only [one_mul] at hb hopt
    exact ⟨hx, hy, (ls_log_saving hα hx hy hb).1 hopt⟩
  · rintro ⟨hx, hy, h1, h2⟩
    have hb : x + q₂ / q₁ * y = e₁ + q₂ / q₁ * e₂ := by
      rw [h2, mul_div_cancel₀ _ hα.ne', h1]; ring
    refine ⟨hx, hy, by simp only [one_mul]; exact hb.le, ?_⟩
    simp only [one_mul]
    exact (ls_log_saving hα hx hy hb.le).2 ⟨h1, h2⟩

/-- **(9.2.8) ⇔ (9.2.9), and (9.2.7)** (LS, pp. 340, 341). With offer curves, market clearing at
date `i`, `(1 − ε + α_{i−1}ε)/(2α_{i−1}) + ½(1 − ε + αᵢε) = 1 + D`, is equivalent to
`αᵢ = (1 + 2D)/ε − (ε⁻¹ − 1)/α_{i−1}`; `D = 0` is (9.2.8) ⇔ (9.2.9), `D = d` is (9.2.7). -/
theorem eq_9_2_8_iff {ε D a b : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    (1 - ε + a * ε) / (2 * a) + (1 - ε + b * ε) / 2 = 1 + D ↔
      b = (1 + 2 * D) / ε - (ε⁻¹ - 1) / a := by
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- LS, (9.2.9), p. 340: `ε⁻¹ − (ε⁻¹ − 1)/a` is the Möbius map with fixed points `1` and
`θ = (1 − ε)/ε`. -/
theorem ls_eq_9_2_9_mob {ε a : ℝ} (hε : 0 < ε) :
    (1 + 2 * 0) / ε - (ε⁻¹ - 1) / a = lsMob 1 ((1 - ε) / ε) a := by
  unfold lsMob
  have : (ε⁻¹ - 1) = (1 - ε) / ε := by field_simp
  rw [this]
  field_simp
  ring

/-- **Characterisation of the log equilibria** (LS, Example 5, pp. 340–341, with the supply
shifter `D` of Examples 3–4). For `0 < ε < 1`: an equilibrium with transfer `T` is exactly a
positive price sequence and the offer-curve allocation such that the `αᵢ` satisfy
`α_{i+1} = (1 + 2D)/ε − (ε⁻¹ − 1)/αᵢ` for `i ≥ 1` and `½(1 − ε + α₁ε) + ε + T ≤ 1 + D`. -/
theorem ls_log_equilibrium_iff {ε T D : ℝ} {q cy co : ℕ → ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    lsT0EquilibriumD Real.log (lsYoungEndow ε) (lsOldEndow ε) q cy co T D ↔
      (∀ t ≥ 1, 0 < q t) ∧ co 1 = ε + T ∧
        (∀ i ≥ 1, cy i = (1 - ε + lsAlpha q i * ε) / 2 ∧ co (i + 1) = cy i / lsAlpha q i) ∧
        (∀ i ≥ 1, lsAlpha q (i + 1) = (1 + 2 * D) / ε - (ε⁻¹ - 1) / lsAlpha q i) ∧
        (1 - ε + lsAlpha q 1 * ε) / 2 + ε + T ≤ 1 + D := by
  have hαpos : ∀ q : ℕ → ℝ, (∀ t ≥ 1, 0 < q t) → ∀ i ≥ 1, 0 < lsAlpha q i :=
    fun q hq i hi => div_pos (hq (i + 1) (by omega)) (hq i hi)
  constructor
  · rintro ⟨hq, hco, hopt, hmkt, h1⟩
    have hoc : ∀ i ≥ 1, cy i = (1 - ε + lsAlpha q i * ε) / 2 ∧ co (i + 1) = cy i / lsAlpha q i := by
      intro i hi
      obtain ⟨-, -, e1, e2⟩ := (ls_log_household (hq i hi) (hq (i + 1) (by omega))).1 (hopt i hi)
      exact ⟨by rw [e1]; simp [lsYoungEndow, lsOldEndow, lsAlpha], e2⟩
    refine ⟨hq, by simpa [lsOldEndow] using hco, hoc, fun i hi => ?_, ?_⟩
    · have hm := hmkt (i + 1) (by omega)
      rw [(hoc (i + 1) (by omega)).1, (hoc i hi).2, (hoc i hi).1] at hm
      simp only [lsYoungEndow, lsOldEndow] at hm
      refine (eq_9_2_8_iff hε (hαpos q hq i hi)).1 ?_
      have e : (1 - ε + lsAlpha q i * ε) / (2 * lsAlpha q i) =
          (1 - ε + lsAlpha q i * ε) / 2 / lsAlpha q i := by rw [div_div]
      linarith
    · rw [(hoc 1 le_rfl).1, hco] at h1
      simp only [lsYoungEndow, lsOldEndow] at h1
      linarith
  · rintro ⟨hq, hco, hoc, hrec, h1⟩
    refine ⟨hq, by simpa [lsOldEndow] using hco, fun i hi => ?_, fun t ht => ?_, ?_⟩
    · have hα := hαpos q hq i hi
      have hcy : 0 < cy i := by
        rw [(hoc i hi).1]; nlinarith
      refine (ls_log_household (hq i hi) (hq (i + 1) (by omega))).2
        ⟨hcy, by rw [(hoc i hi).2]; positivity, ?_, (hoc i hi).2⟩
      rw [(hoc i hi).1]; simp [lsYoungEndow, lsOldEndow, lsAlpha]
    · obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
      have hi : 1 ≤ i := by omega
      have hm := (eq_9_2_8_iff (D := D) hε (hαpos q hq i hi)).2 (hrec i hi)
      rw [(hoc (i + 1) (by omega)).1, (hoc i hi).2, (hoc i hi).1]
      simp only [lsYoungEndow, lsOldEndow]
      rw [← sub_eq_zero, ← sub_eq_zero.2 hm]
      field_simp; ring
    · rw [(hoc 1 le_rfl).1, hco]
      simp only [lsYoungEndow, lsOldEndow]
      linarith

/-- The `α` sequence shifted to start at index `0`, for the Möbius lemmas. -/
theorem ls_alpha_mob {ε : ℝ} {q : ℕ → ℝ} (hε : 0 < ε)
    (hrec : ∀ i ≥ 1, lsAlpha q (i + 1) = (1 + 2 * 0) / ε - (ε⁻¹ - 1) / lsAlpha q i) :
    ∀ k, lsAlpha q (k + 1 + 1) = lsMob 1 ((1 - ε) / ε) (lsAlpha q (k + 1)) := fun k => by
  rw [hrec (k + 1) (by omega), ls_eq_9_2_9_mob hε]

/-- **Corrected claim of Example 5** (LS, p. 341). If (9.2.9) holds and `α₁ < 1`, some
`αᵢ ≤ 0`: such a sequence cannot be an equilibrium `α` sequence. -/
theorem ls_example5_below_one {ε : ℝ} {α : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hrec : ∀ i ≥ 1, α (i + 1) = ε⁻¹ - (ε⁻¹ - 1) / α i) (h1 : α 1 < 1) :
    ∃ i ≥ 1, α i ≤ 0 := by
  have hθ : 1 < (1 - ε) / ε := by rw [one_lt_div hε]; linarith
  have hm : ∀ k, α (k + 1 + 1) = lsMob 1 ((1 - ε) / ε) (α (k + 1)) := fun k => by
    rw [hrec (k + 1) (by omega), ← ls_eq_9_2_9_mob hε]; ring
  obtain ⟨k, hk⟩ := ls_mob_hits_nonpos (a := fun k => α (k + 1)) one_pos hθ hm h1
  exact ⟨k + 1, by omega, hk⟩

/-- **Every log equilibrium has `αᵢ ≥ 1`** (LS, p. 341). With `D = 0` and any transfer `T`:
`α₁ < 1` would make some `αᵢ ≤ 0`; and `α ≥ 1` is preserved by (9.2.9). -/
theorem ls_log_alpha_ge_one {ε T : ℝ} {q cy co : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (he : lsT0Equilibrium Real.log (lsYoungEndow ε) (lsOldEndow ε) q cy co T) :
    ∀ i ≥ 1, 1 ≤ lsAlpha q i := by
  obtain ⟨hq, -, -, hrec, -⟩ := (ls_log_equilibrium_iff hε (by linarith)).1 (ls_T0_eq_D_zero.2 he)
  have hpos : ∀ i ≥ 1, 0 < lsAlpha q i := fun i hi => div_pos (hq (i + 1) (by omega)) (hq i hi)
  have hθ : 1 < (1 - ε) / ε := by rw [one_lt_div hε]; linarith
  have hm := ls_alpha_mob hε hrec
  have h1 : 1 ≤ lsAlpha q 1 := by
    by_contra h
    push Not at h
    obtain ⟨k, hk⟩ := ls_mob_hits_nonpos (a := fun k => lsAlpha q (k + 1)) one_pos hθ hm h
    exact absurd (hpos (k + 1) (by omega)) (not_lt.2 hk)
  have key : ∀ k, 1 ≤ lsAlpha q (k + 1) := by
    intro k
    induction k with
    | zero => exact h1
    | succ k ih =>
      have hk0 : 0 < lsAlpha q (k + 1) := by linarith
      rw [hm k]
      have := ls_mob_sub_r (r := 1) (s := (1 - ε) / ε) hk0.ne'
      have : 0 ≤ (1 - ε) / ε * (lsAlpha q (k + 1) - 1) / lsAlpha q (k + 1) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) hk0.le
      linarith
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact key k

/-- **The upper bound on `α₁`** (LS, p. 341; correction). With free disposal only at date 1 and
`c₁⁰ = ε`, an equilibrium has `α₁ ≤ θ = (1 − ε)/ε`: otherwise `c₁¹ = ½(1 − ε + α₁ε) > 1 − ε`. -/
theorem ls_example5_alpha1_le {ε : ℝ} {q cy co : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (he : lsT0Equilibrium Real.log (lsYoungEndow ε) (lsOldEndow ε) q cy co 0) :
    lsAlpha q 1 ≤ (1 - ε) / ε := by
  obtain ⟨-, -, -, -, h1⟩ := (ls_log_equilibrium_iff hε (by linarith)).1 (ls_T0_eq_D_zero.2 he)
  rw [le_div_iff₀ hε]
  linarith

/-- LS, p. 341 (correction): a sequence satisfying (9.2.9) with `α₁ > (1 − ε)/ε` (so `α₁ ≥ 1`)
is not an equilibrium. -/
theorem ls_example5_above_theta {ε : ℝ} {q cy co : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (h1 : (1 - ε) / ε < lsAlpha q 1) :
    ¬ lsT0Equilibrium Real.log (lsYoungEndow ε) (lsOldEndow ε) q cy co 0 :=
  fun he => absurd (ls_example5_alpha1_le hε hε2 he) (not_le.2 h1)

/-- Prices built from an `α` sequence: `q₁ = 1`, `q_{t+1} = qₜαₜ`. -/
noncomputable def lsPricesOf (α : ℕ → ℝ) (t : ℕ) : ℝ := ∏ s ∈ Finset.Ico 1 t, α s

/-- `lsPricesOf α` has ratios `α`: `q_{t+1}/qₜ = αₜ` when `α > 0`. -/
theorem ls_pricesOf_alpha {α : ℕ → ℝ} (hα : ∀ s ≥ 1, 0 < α s) :
    (∀ t ≥ 1, 0 < lsPricesOf α t) ∧ ∀ t ≥ 1, lsAlpha (lsPricesOf α) t = α t := by
  have hpos : ∀ t ≥ 1, 0 < lsPricesOf α t := fun t _ =>
    Finset.prod_pos fun s hs => hα s (Finset.mem_Ico.1 hs).1
  refine ⟨hpos, fun t ht => ?_⟩
  unfold lsAlpha
  rw [lsPricesOf, Finset.prod_Ico_succ_top ht, ← lsPricesOf, mul_div_cancel_left₀ _ (hpos t ht).ne']

/-- **Example 5: every `α₁ ∈ [1, θ]` starts an equilibrium** (LS, pp. 337, 341). The sequence
from (9.2.9), prices `lsPricesOf α`, the offer-curve allocation and `c₁⁰ = ε` form an
equilibrium. (`α₁ = 1` gives equilibrium H, `α₁ = θ` equilibrium L.) -/
theorem ls_example5_equilibrium {ε : ℝ} {α : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hrec : ∀ i ≥ 1, α (i + 1) = ε⁻¹ - (ε⁻¹ - 1) / α i) (h1 : 1 ≤ α 1)
    (h2 : α 1 ≤ (1 - ε) / ε) :
    lsT0Equilibrium Real.log (lsYoungEndow ε) (lsOldEndow ε) (lsPricesOf α)
      (fun i => (1 - ε + α i * ε) / 2)
      (fun t => if t ≤ 1 then ε else (1 - ε + α (t - 1) * ε) / 2 / α (t - 1)) 0 := by
  have hm : ∀ k, α (k + 1 + 1) = lsMob 1 ((1 - ε) / ε) (α (k + 1)) := fun k => by
    rw [hrec (k + 1) (by omega), ← ls_eq_9_2_9_mob hε]; ring
  have hθ : 1 < (1 - ε) / ε := by rw [one_lt_div hε]; linarith
  have hge : ∀ k, 1 ≤ α (k + 1) := by
    intro k
    induction k with
    | zero => exact h1
    | succ k ih =>
      have hk0 : 0 < α (k + 1) := by linarith
      rw [hm k]
      have := ls_mob_sub_r (r := 1) (s := (1 - ε) / ε) hk0.ne'
      have : 0 ≤ (1 - ε) / ε * (α (k + 1) - 1) / α (k + 1) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) hk0.le
      linarith
  have hpos : ∀ s ≥ 1, 0 < α s := fun s hs => by
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    linarith [hge k]
  obtain ⟨hq, hqα⟩ := ls_pricesOf_alpha hpos
  rw [← ls_T0_eq_D_zero, ls_log_equilibrium_iff hε (by linarith)]
  refine ⟨hq, by simp, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [hqα i hi]
    refine ⟨rfl, ?_⟩
    simp only [show ¬ (i + 1 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
  · rw [hqα (i + 1) (by omega), hqα i hi, hrec i hi]; ring
  · rw [hqα 1 le_rfl]
    rw [le_div_iff₀ hε] at h2
    linarith

/-- LS, p. 341: for log utility `θ = (1 − ε)/ε = u'(ε)/u'(1 − ε)`. -/
theorem ls_example5_theta_eq {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (1 - ε) / ε = ε⁻¹ / (1 - ε)⁻¹ := by
  have : 1 - ε ≠ 0 := by linarith
  field_simp

/-- **Example 5: convergence to autarky** (LS, pp. 337, 341). In an equilibrium with `α₁ > 1`,
`αᵢ → (1 − ε)/ε`, the interest factor of the autarkic equilibrium L. -/
theorem ls_example5_tendsto {ε T : ℝ} {q cy co : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (he : lsT0Equilibrium Real.log (lsYoungEndow ε) (lsOldEndow ε) q cy co T)
    (h1 : 1 < lsAlpha q 1) : Tendsto (lsAlpha q) atTop (𝓝 ((1 - ε) / ε)) := by
  obtain ⟨-, -, -, hrec, -⟩ := (ls_log_equilibrium_iff hε (by linarith)).1 (ls_T0_eq_D_zero.2 he)
  have hθ : 1 < (1 - ε) / ε := by rw [one_lt_div hε]; linarith
  have := ls_mob_tendsto (a := fun k => lsAlpha q (k + 1)) one_pos hθ (ls_alpha_mob hε hrec) h1
  exact (tendsto_add_atTop_iff_nat 1).1 this

/-- **Example 5: stability** (LS, p. 341). For (9.2.9), the equilibrium `α = 1` is unstable
(`|g(a) − 1| > |a − 1|` for `0 < a < θ`, `a ≠ 1`) and the autarkic `α = θ` is stable
(`|g(a) − θ| < |a − θ|` for `a > 1`, `a ≠ θ`). -/
theorem ls_example5_stability {ε a : ℝ} (hε : 0 < ε) :
    (0 < a → a < (1 - ε) / ε → a ≠ 1 →
      |a - 1| < |ε⁻¹ - (ε⁻¹ - 1) / a - 1|) ∧
    (1 < a → a ≠ (1 - ε) / ε →
      |ε⁻¹ - (ε⁻¹ - 1) / a - (1 - ε) / ε| < |a - (1 - ε) / ε|) := by
  have e : ε⁻¹ - (ε⁻¹ - 1) / a = lsMob 1 ((1 - ε) / ε) a := by
    rw [← ls_eq_9_2_9_mob hε]; ring
  rw [e]
  exact ⟨fun h0 h1 h2 => ls_mob_unstable_r h0 h1 h2, fun h1 h2 => ls_mob_stable_s one_pos h1 h2⟩

/-- **Counterexample to the printed reason** (LS, p. 341). With `ε = 1/5` and `α₁ = 19/20`,
(9.2.9) gives `α₂ = 15/19`, `α₃ = −1/15 < 0`, `α₄ = 65`, after which the sequence converges to
`(1 − ε)/ε = 4`: the tail is neither negative nor unbounded. -/
theorem ls_example5_tail_counterexample {α : ℕ → ℝ}
    (hrec : ∀ i ≥ 1, α (i + 1) = (1 / 5 : ℝ)⁻¹ - ((1 / 5 : ℝ)⁻¹ - 1) / α i)
    (h1 : α 1 = 19 / 20) :
    α 2 = 15 / 19 ∧ α 3 = -1 / 15 ∧ α 4 = 65 ∧ Tendsto α atTop (𝓝 4) := by
  have h2 : α 2 = 15 / 19 := by rw [hrec 1 le_rfl, h1]; norm_num
  have h3 : α 3 = -1 / 15 := by rw [hrec 2 (by norm_num), h2]; norm_num
  have h4 : α 4 = 65 := by rw [hrec 3 (by norm_num), h3]; norm_num
  refine ⟨h2, h3, h4, ?_⟩
  have hm : ∀ k, α (k + 1 + 4) = lsMob 1 4 (α (k + 4)) := fun k => by
    rw [show k + 1 + 4 = (k + 4) + 1 by ring, hrec (k + 4) (by omega)]
    unfold lsMob; norm_num
  have := ls_mob_tendsto (a := fun k => α (k + 4)) one_pos (by norm_num) hm (by
    simp only [zero_add]; rw [h4]; norm_num)
  exact (tendsto_add_atTop_iff_nat 4).1 this

/-- LS, Example 2, p. 337: the economy with `δ` units "at `t = +∞`". The initial old's wealth is
`q₁⁰ε + δ lim qₜ⁰`; an equilibrium requires that limit to exist (finite wealth) and the initial
old to consume `ε + δ L/q₁⁰`. -/
def lsEx2Equilibrium (ε δ : ℝ) (q cy co : ℕ → ℝ) : Prop :=
  ∃ L, Tendsto q atTop (𝓝 L) ∧
    lsT0Equilibrium Real.log (lsYoungEndow ε) (lsOldEndow ε) q cy co (δ * L / q 1)

/-- Prices grow at least geometrically when every `αᵢ ≥ m`: `q_{k+1} ≥ q₁mᵏ`. -/
theorem ls_prices_ge_pow {q : ℕ → ℝ} {m : ℝ} (hm : 0 ≤ m) (hq : ∀ t ≥ 1, 0 < q t)
    (hα : ∀ i ≥ 1, m ≤ lsAlpha q i) : ∀ k, q 1 * m ^ k ≤ q (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hq1 := hq (k + 1) (by omega)
    have e : q (k + 1 + 1) = q (k + 1) * lsAlpha q (k + 1) := by
      unfold lsAlpha; field_simp
    rw [e, pow_succ, ← mul_assoc]
    exact mul_le_mul ih (hα (k + 1) (by omega)) hm hq1.le

/-- **Example 2: the only equilibrium has constant prices** (LS, p. 337, corrected). Every
equilibrium has `qₜ⁰ = q₁⁰` for all `t ≥ 1`, and then necessarily `δ ≤ ½ − ε`. -/
theorem ls_example2_unique {ε δ : ℝ} {q cy co : ℕ → ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (he : lsEx2Equilibrium ε δ q cy co) :
    (∀ t ≥ 1, q t = q 1) ∧ δ ≤ 1 / 2 - ε := by
  obtain ⟨L, hL, he⟩ := he
  have hge := ls_log_alpha_ge_one hε hε2 he
  obtain ⟨hq, hco, -, hrec, h1⟩ := (ls_log_equilibrium_iff hε (by linarith)).1
    (ls_T0_eq_D_zero.2 he)
  have hθ : 1 < (1 - ε) / ε := by rw [one_lt_div hε]; linarith
  have hα1 : lsAlpha q 1 = 1 := by
    by_contra hne
    have hgt : 1 < lsAlpha q 1 := lt_of_le_of_ne (hge 1 le_rfl) (Ne.symm hne)
    have hlow := ls_mob_lower (a := fun k => lsAlpha q (k + 1)) one_pos hθ (ls_alpha_mob hε hrec)
      hgt
    set m := min (lsAlpha q 1) ((1 - ε) / ε)
    have hm1 : 1 < m := lt_min hgt hθ
    have hgrow := ls_prices_ge_pow (by linarith) hq (fun i hi => by
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      exact hlow k)
    have hev1 : ∀ᶠ k in atTop, q (k + 1) < L + 1 :=
      ((tendsto_add_atTop_iff_nat 1).2 hL).eventually (gt_mem_nhds (by linarith))
    have hev2 : ∀ᶠ k : ℕ in atTop, (L + 1) / q 1 < m ^ k :=
      (tendsto_pow_atTop_atTop_of_one_lt hm1).eventually_gt_atTop _
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    have := hgrow k
    rw [div_lt_iff₀ (hq 1 le_rfl)] at hk2
    linarith
  have hc : ∀ k, lsAlpha q (k + 1) = 1 :=
    ls_mob_const one_ne_zero (ls_alpha_mob hε hrec) hα1
  have hconst : ∀ t ≥ 1, q t = q 1 := by
    intro t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have e := hc k
      unfold lsAlpha at e
      rw [div_eq_one_iff_eq (hq (k + 1) (by omega)).ne'] at e
      rw [e, ih (by omega)]
  refine ⟨hconst, ?_⟩
  have hL1 : L = q 1 := by
    have : Tendsto q atTop (𝓝 (q 1)) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun t ht => (hconst t ht).symm⟩)
    exact tendsto_nhds_unique hL this
  rw [hL1, mul_div_cancel_right₀ _ (hq 1 le_rfl).ne', hα1] at h1
  linarith

/-- **Example 2: existence for `δ ≤ ½ − ε`** (LS, p. 337, corrected). `qₜ⁰ = 1`,
`cᵢⁱ = c_{i+1}ⁱ = ½` and `c₁⁰ = ε + δ` is an equilibrium. -/
theorem ls_example2_exists {ε δ : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hδ : δ ≤ 1 / 2 - ε) :
    lsEx2Equilibrium ε δ (fun _ => 1) (fun _ => 1 / 2)
      (fun t => if t ≤ 1 then ε + δ else 1 / 2) := by
  refine ⟨1, tendsto_const_nhds, ?_⟩
  rw [← ls_T0_eq_D_zero, ls_log_equilibrium_iff hε (by linarith)]
  refine ⟨fun _ _ => one_pos, by simp, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp only [lsAlpha, div_one, show ¬ (i + 1 ≤ 1) by omega, ↓reduceIte]
    norm_num
  · simp only [lsAlpha, div_one]; ring
  · simp only [lsAlpha, div_one, mul_one]; linarith

/-- **Example 2 as printed has no equilibrium** (LS, p. 337; correction). With
`δ = 1 − ε` there is no equilibrium: it would need `1 − ε ≤ ½ − ε`. -/
theorem ls_example2_printed {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ¬ ∃ q cy co, lsEx2Equilibrium ε (1 - ε) q cy co := by
  rintro ⟨q, cy, co, he⟩
  have := (ls_example2_unique hε hε2 he).2
  norm_num at this

end LS.OverlappingGenerations
