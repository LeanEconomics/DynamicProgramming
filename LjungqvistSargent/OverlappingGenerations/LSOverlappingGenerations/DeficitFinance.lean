/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOverlappingGenerations.Money
import LSOverlappingGenerations.ExamplesTreeGovt

/-!
# Deficit finance and the inflation-tax Laffer curve

LS, §9.5, pp. 345–348. Constant population; each young agent is endowed with `(w₁, w₂)` and
taxed `(τ₁, τ₂)`; the government prints money to finance the per-capita deficit
`d = g − τ₁ − τ₂`, `Mₜ − M_{t−1} = pₜd` (9.5.1). With `pₜ = +∞` (value of money `0`), (9.5.1)
reads `g = τ₁ + τ₂` (9.5.2) (`eq_9_5_2`).

* `lsDeficitEquilibrium` (the book's definition, p. 346) for a saving function `f`; it implies the
  difference equation (9.5.4) (`eq_9_5_4`), and conversely any solution of (9.5.4) with
  `f(Rₜ) > 0` is an equilibrium (`ls_deficit_of_9_5_4`). Stationary solutions: (9.5.5)
  (`eq_9_5_5`).
* Log utility: `f(R) = ½(w₁ − τ₁) − (w₂ − τ₂)/(2R)` (`eq_9_5_3_log`). Write `a = w₁ − τ₁`,
  `b = w₂ − τ₂`, `a > b > 0`. The Laffer curve `f(R)(1 − R)` has maximum `(√a − √b)²/2`, attained
  only at `R = √b/√a` (`ls_laffer_max`). For `0 < d` below the peak there are exactly two
  stationary `R`, both in `(b/a, 1)` (`ls_laffer_two`); at the peak exactly one
  (`ls_laffer_peak_unique`); above it none (`ls_laffer_none`).
* Dynamics (p. 347): in `uₜ = 1/Rₜ` (9.5.4a) is the Möbius map with fixed points `1/R̄ < 1/R̲`
  (`ls_deficit_log_recursion`). Every positive solution has `R₁ ≤ R̄`; `R₁ = R̄` stays there;
  every `R₁ < R̄` converges to the low-return (high-inflation, "bad Laffer curve") `R̲`
  (`ls_deficit_dynamics`); every `R₁ ∈ [R̲, R̄)` gives a positive solution (`ls_deficit_continuum`).

**Correction** (p. 347). "If there is one solution for equation (9.5.5a), then there are at least
two" fails at the peak of the Laffer curve, `d = (√a − √b)²/2`, where `R = √(b/a)` is the unique
solution (`ls_laffer_peak_unique`); e.g. `a = 4`, `b = 1`, `d = ½`: only `R = ½`
(`ls_laffer_counterexample`). It holds for `0 < d` below the peak.
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- LS, (9.5.2), p. 345: with `pₜ = +∞` (value of money `ν = 0`), the real form
`ν(Mₜ − M_{t−1}) = g − τ₁ − τ₂` of (9.5.1) says `g = τ₁ + τ₂`. -/
theorem eq_9_5_2 {ΔM g τ₁ τ₂ : ℝ} (h : 0 * ΔM = g - τ₁ - τ₂) : g = τ₁ + τ₂ := by
  linarith

/-- LS, (9.5.3), p. 345, log utility: for `R > 0` and saving `s > 0`, `s` maximises
`ln(w₁ − τ₁ − s) + ln(w₂ − τ₂ + Rs)` over `s ≥ 0` iff `s = ½(w₁ − τ₁) − (w₂ − τ₂)/(2R)`. -/
theorem eq_9_5_3_log {a b R s : ℝ} (hb : 0 < b) (hR : 0 < R) (hs : 0 < s) :
    lsMoneyOpt Real.log 1 R a b s ↔ s = a / 2 - b / (2 * R) := by
  rw [ls_log_money_opt one_pos hR hs hb]
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp

/-- LS, p. 346: an equilibrium with valued fiat currency for the saving function `f`: positive
`Mₜ, pₜ` (`t ≥ 1`) with `Mₜ/pₜ = f(Rₜ)`, `Rₜ = pₜ/p_{t+1}`, and (9.5.1), from `M₀`. -/
def lsDeficitEquilibrium (f : ℝ → ℝ) (d M₀ : ℝ) (M p : ℕ → ℝ) : Prop :=
  M 0 = M₀ ∧ (∀ t ≥ 1, 0 < M t ∧ 0 < p t) ∧ (∀ t ≥ 1, M t / p t = f (p t / p (t + 1))) ∧
    ∀ t ≥ 1, M t - M (t - 1) = p t * d

/-- **(9.5.4)** (LS, p. 346). In an equilibrium, `f(R₁) = M₀/p₁ + d` and
`f(Rₜ) = f(R_{t−1})R_{t−1} + d` for `t ≥ 2`. -/
theorem eq_9_5_4 {f : ℝ → ℝ} {d M₀ : ℝ} {M p : ℕ → ℝ}
    (he : lsDeficitEquilibrium f d M₀ M p) :
    f (p 1 / p 2) = M₀ / p 1 + d ∧
      ∀ t ≥ 2, f (p t / p (t + 1)) = f (p (t - 1) / p t) * (p (t - 1) / p t) + d := by
  obtain ⟨hM0, hpos, hf, hb⟩ := he
  refine ⟨?_, fun t ht => ?_⟩
  · rw [← hf 1 le_rfl, ← hM0]
    have := hb 1 le_rfl
    have hp := (hpos 1 le_rfl).2
    simp only [Nat.sub_self] at this
    field_simp
    linarith
  · have hp := (hpos t (by omega)).2
    have hp' := (hpos (t - 1) (by omega)).2
    have hf1 := hf (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega] at hf1
    rw [← hf t (by omega), ← hf1]
    have := hb t (by omega)
    field_simp
    linarith

/-- **Converse of (9.5.4)** (LS, p. 346). Given `p₁ > 0` and `R` with `Rₜ > 0`, `f(Rₜ) > 0`,
`f(R₁) = M₀/p₁ + d` and `f(Rₜ) = f(R_{t−1})R_{t−1} + d`, the prices `p_{t+1} = pₜ/Rₜ` and
`Mₜ = pₜf(Rₜ)` form an equilibrium. -/
theorem ls_deficit_of_9_5_4 {f : ℝ → ℝ} {d M₀ p₁ : ℝ} {R : ℕ → ℝ} (hp₁ : 0 < p₁)
    (hR : ∀ t ≥ 1, 0 < R t) (hfpos : ∀ t ≥ 1, 0 < f (R t)) (h1 : f (R 1) = M₀ / p₁ + d)
    (h2 : ∀ t ≥ 2, f (R t) = f (R (t - 1)) * R (t - 1) + d) :
    lsDeficitEquilibrium f d M₀
      (fun t => if t = 0 then M₀ else p₁ / (∏ s ∈ Finset.Ico 1 t, R s) * f (R t))
      (fun t => p₁ / ∏ s ∈ Finset.Ico 1 t, R s) := by
  have hP : ∀ t, 0 < ∏ s ∈ Finset.Ico 1 t, R s :=
    fun t => Finset.prod_pos fun s hs => hR s (Finset.mem_Ico.1 hs).1
  have hsucc : ∀ t ≥ 1, ∏ s ∈ Finset.Ico 1 (t + 1), R s = (∏ s ∈ Finset.Ico 1 t, R s) * R t :=
    fun t ht => Finset.prod_Ico_succ_top ht _
  refine ⟨by simp, fun t ht => ⟨?_, div_pos hp₁ (hP t)⟩, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [show t ≠ 0 by omega, ↓reduceIte]
    exact mul_pos (div_pos hp₁ (hP t)) (hfpos t ht)
  · simp only [show t ≠ 0 by omega, ↓reduceIte]
    rw [hsucc t ht]
    have := hP t
    have := hR t ht
    field_simp
  · simp only [show t ≠ 0 by omega, ↓reduceIte]
    rcases Nat.lt_or_ge t 2 with h | h
    · obtain rfl : t = 1 := by omega
      simp only [Nat.sub_self, ↓reduceIte, Finset.Ico_self, Finset.prod_empty, div_one]
      rw [h1]; field_simp; ring
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      simp only [Nat.add_sub_cancel, show k ≠ 0 by omega, ↓reduceIte]
      rw [hsucc k (by omega), h2 (k + 1) h, Nat.add_sub_cancel]
      have := hP k
      have := hR k (by omega)
      field_simp
      ring

/-- **(9.5.5)** (LS, p. 347). A constant `Rₜ = R` solves (9.5.4) iff `f(R)(1 − R) = d` and
`f(R) = M₀/p₁ + d`. -/
theorem eq_9_5_5 {f : ℝ → ℝ} {d M₀ p₁ R : ℝ} :
    (f R = M₀ / p₁ + d ∧ f R = f R * R + d) ↔ f R * (1 - R) = d ∧ f R = M₀ / p₁ + d := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by linarith⟩

/-- The log Laffer curve: `½(a − b/R)(1 − R) = ½((√a − √b)² − (√a R − √b)²/R)`. -/
theorem ls_laffer_identity {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 < R) :
    (a / 2 - b / (2 * R)) * (1 - R) =
      ((√a - √b) ^ 2 - (√a * R - √b) ^ 2 / R) / 2 := by
  have h1 : √a ^ 2 = a := Real.sq_sqrt ha
  have h2 : √b ^ 2 = b := Real.sq_sqrt hb
  have key : (a * R - b) * (1 - R) = R * (√a - √b) ^ 2 - (√a * R - √b) ^ 2 := by
    linear_combination (R ^ 2 - R) * h1 + (1 - R) * h2
  calc (a / 2 - b / (2 * R)) * (1 - R) = (a * R - b) * (1 - R) / (2 * R) := by
        field_simp
    _ = (R * (√a - √b) ^ 2 - (√a * R - √b) ^ 2) / (2 * R) := by rw [key]
    _ = ((√a - √b) ^ 2 - (√a * R - √b) ^ 2 / R) / 2 := by field_simp

/-- **The peak of the Laffer curve** (LS, §9.5.1, Figure 9.5.1, p. 347). For log utility,
`f(R)(1 − R) ≤ (√a − √b)²/2` for all `R > 0`, with equality iff `R = √b/√a`. -/
theorem ls_laffer_max {a b R : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hR : 0 < R) :
    (a / 2 - b / (2 * R)) * (1 - R) ≤ (√a - √b) ^ 2 / 2 ∧
      ((a / 2 - b / (2 * R)) * (1 - R) = (√a - √b) ^ 2 / 2 ↔ R = √b / √a) := by
  rw [ls_laffer_identity ha.le hb hR]
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hq : 0 ≤ (√a * R - √b) ^ 2 / R := div_nonneg (sq_nonneg _) hR.le
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    have h0 : (√a * R - √b) ^ 2 / R = 0 := by linarith
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h0
      field_simp; linarith
    · exact absurd h0 hR.ne'
  · intro h
    rw [h]
    field_simp
    ring

/-- (9.5.5a) for log utility: for `R > 0`, `f(R)(1 − R) = d` iff `aR² − (a + b − 2d)R + b = 0`. -/
theorem ls_laffer_quad {a b d R : ℝ} (hR : 0 < R) :
    (a / 2 - b / (2 * R)) * (1 - R) = d ↔ a * R ^ 2 - (a + b - 2 * d) * R + b = 0 := by
  constructor
  · intro h; field_simp at h; linarith
  · intro h; field_simp; linarith

/-- **Two stationary equilibria below the peak** (LS, §9.5.1, p. 347). For `a > b > 0` and
`0 < d < (√a − √b)²/2` there are exactly two positive solutions `R̲ < R̄` of (9.5.5a), both in
`(b/a, 1)` (so `f(R) > 0`: money is valued), with `R̲ + R̄ = (a + b − 2d)/a`, `R̲R̄ = b/a`. -/
theorem ls_laffer_two {a b d : ℝ} (hab : b < a) (hb : 0 < b) (hd : 0 < d)
    (hdp : d < (√a - √b) ^ 2 / 2) :
    ∃ Rl Rh, 0 < Rl ∧ Rl < Rh ∧ Rl + Rh = (a + b - 2 * d) / a ∧ Rl * Rh = b / a ∧
      (∀ R, 0 < R → ((a / 2 - b / (2 * R)) * (1 - R) = d ↔ R = Rl ∨ R = Rh)) ∧
      b / a < Rl ∧ Rh < 1 := by
  have ha : 0 < a := hb.trans hab
  have h1 : √a ^ 2 = a := Real.sq_sqrt ha.le
  have h2 : √b ^ 2 = b := Real.sq_sqrt hb.le
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  have hsa : √b < √a := Real.sqrt_lt_sqrt hb.le hab
  have hpk : (√a - √b) ^ 2 = a + b - 2 * (√a * √b) := by nlinarith
  have hc : 2 * (√a * √b) < a + b - 2 * d := by linarith
  have hΔ : 4 * a * b < (a + b - 2 * d) ^ 2 := by
    have : (2 * (√a * √b)) ^ 2 = 4 * a * b := by rw [mul_pow, mul_pow, h1, h2]; ring
    nlinarith [mul_pos (Real.sqrt_pos.2 ha) hsb]
  obtain ⟨h0, hlt, hsum, hprod, hroots⟩ := ls_quad_two_roots ha
    (by nlinarith [mul_pos (Real.sqrt_pos.2 ha) hsb]) hb hΔ
  set Rl := (a + b - 2 * d - √((a + b - 2 * d) ^ 2 - 4 * a * b)) / (2 * a)
  set Rh := (a + b - 2 * d + √((a + b - 2 * d) ^ 2 - 4 * a * b)) / (2 * a)
  have hroot : ∀ R, 0 < R → ((a / 2 - b / (2 * R)) * (1 - R) = d ↔ R = Rl ∨ R = Rh) :=
    fun R hR => (ls_laffer_quad hR).trans (hroots R)
  -- a positive root with `d > 0` lies in `(b/a, 1)`
  have hin : ∀ R, 0 < R → (a / 2 - b / (2 * R)) * (1 - R) = d → b / a < R ∧ R < 1 := by
    intro R hR h
    have hf : a / 2 - b / (2 * R) = (a * R - b) / (2 * R) := by field_simp
    rw [hf] at h
    have hpos : 0 < (a * R - b) * (1 - R) := by
      have : (a * R - b) / (2 * R) * (1 - R) * (2 * R) = (a * R - b) * (1 - R) := by
        field_simp
      nlinarith
    rcases (mul_pos_iff.1 hpos) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨by rw [div_lt_iff₀ ha]; linarith, by linarith⟩
    · exfalso; nlinarith
  have hRh0 : 0 < Rh := h0.trans hlt
  refine ⟨Rl, Rh, h0, hlt, hsum, hprod, hroot, (hin Rl h0 ((hroot Rl h0).2 (Or.inl rfl))).1,
    (hin Rh hRh0 ((hroot Rh hRh0).2 (Or.inr rfl))).2⟩

/-- **The peak: exactly one stationary equilibrium** (LS, p. 347; correction). At
`d = (√a − √b)²/2` the only positive solution of (9.5.5a) is `R = √b/√a`. -/
theorem ls_laffer_peak_unique {a b R : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hR : 0 < R) :
    (a / 2 - b / (2 * R)) * (1 - R) = (√a - √b) ^ 2 / 2 ↔ R = √b / √a :=
  (ls_laffer_max ha hb hR).2

/-- **Above the peak: no stationary equilibrium** (LS, p. 347). -/
theorem ls_laffer_none {a b d R : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hR : 0 < R)
    (hd : (√a - √b) ^ 2 / 2 < d) : (a / 2 - b / (2 * R)) * (1 - R) ≠ d := by
  have := (ls_laffer_max ha hb hR).1
  intro h; linarith

/-- **Counterexample to "if one solution, then at least two"** (LS, p. 347). With
`w₁ − τ₁ = 4`, `w₂ − τ₂ = 1` and `d = ½`, (9.5.5a) has the single positive solution `R = ½`. -/
theorem ls_laffer_counterexample (R : ℝ) (hR : 0 < R) :
    ((4 : ℝ) / 2 - 1 / (2 * R)) * (1 - R) = 1 / 2 ↔ R = 1 / 2 := by
  have h := ls_laffer_peak_unique (a := 4) (b := 1) (R := R) (by norm_num) (by norm_num) hR
  have e1 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e1, Real.sqrt_one] at h
  norm_num at h ⊢
  exact h

/-- **(9.5.4a) for log utility** (LS, p. 347). For `R_{t−1}, Rₜ > 0`,
`f(Rₜ) = f(R_{t−1})R_{t−1} + d` iff `1/Rₜ = (a + b − 2d)/b − (a/b)R_{t−1}`. -/
theorem ls_deficit_log_recursion {a b d R₀ R₁ : ℝ} (hb : 0 < b) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) :
    a / 2 - b / (2 * R₁) = (a / 2 - b / (2 * R₀)) * R₀ + d ↔
      1 / R₁ = (a + b - 2 * d) / b - a / b * R₀ := by
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h
    have : b / R₁ = a + b - 2 * d - a * R₀ := by
      rw [div_eq_mul_one_div, h]; field_simp
    field_simp
    have e : b = (a + b - 2 * d - a * R₀) * R₁ := by
      field_simp at this; linarith
    nlinarith

/-- **Dynamics of (9.5.4a)** (LS, p. 347). Let `0 < R̲ < R̄` be the stationary solutions
(`R̲ + R̄ = (a + b − 2d)/a`, `R̲R̄ = b/a`) and `R` a positive solution of the log (9.5.4a). Then
`R₁ ≤ R̄`; if `R₁ = R̄` then `Rₜ = R̄` for all `t`; if `R₁ < R̄` then `Rₜ → R̲`. -/
theorem ls_deficit_dynamics {a b d Rl Rh : ℝ} {R : ℕ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < Rl) (hlh : Rl < Rh) (hsum : Rl + Rh = (a + b - 2 * d) / a) (hprod : Rl * Rh = b / a)
    (hpos : ∀ t ≥ 1, 0 < R t)
    (hrec : ∀ t ≥ 1, a / 2 - b / (2 * R (t + 1)) = (a / 2 - b / (2 * R t)) * R t + d) :
    R 1 ≤ Rh ∧ (R 1 = Rh → ∀ t ≥ 1, R t = Rh) ∧ (R 1 < Rh → Tendsto R atTop (𝓝 Rl)) := by
  have hh : 0 < Rh := hl.trans hlh
  -- `uₜ = 1/R_{t+1}` follows the Möbius map with fixed points `1/R̄ < 1/R̲`
  set u : ℕ → ℝ := fun k => 1 / R (k + 1) with hu
  have hr : 0 < 1 / Rh := by positivity
  have hrs : 1 / Rh < 1 / Rl := one_div_lt_one_div_of_lt hl hlh
  have hs2 : 1 / Rh + 1 / Rl = (a + b - 2 * d) / b := by
    have : 1 / Rh + 1 / Rl = (Rl + Rh) / (Rl * Rh) := by field_simp
    rw [this, hsum, hprod]; field_simp
  have hp2 : 1 / Rh * (1 / Rl) = a / b := by
    rw [one_div_mul_one_div, mul_comm Rh, hprod]; field_simp
  have hm : ∀ k, u (k + 1) = lsMob (1 / Rh) (1 / Rl) (u k) := by
    intro k
    have h1 := (ls_deficit_log_recursion hb (hpos (k + 1) (by omega)) (hpos (k + 1 + 1)
      (by omega))).1 (hrec (k + 1) (by omega))
    simp only [hu]
    rw [h1]
    unfold lsMob
    rw [hs2, hp2]
    field_simp
  have hupos : ∀ k, 0 < u k := fun k => by simp only [hu]; exact one_div_pos.2 (hpos _ (by omega))
  have hle : R 1 ≤ Rh := by
    by_contra hgt
    push Not at hgt
    have h0 : u 0 < 1 / Rh := by simp only [hu]; exact one_div_lt_one_div_of_lt hh hgt
    obtain ⟨k, hk⟩ := ls_mob_hits_nonpos hr hrs hm h0
    exact absurd (hupos k) (not_lt.2 hk)
  refine ⟨hle, fun h t ht => ?_, fun h => ?_⟩
  · have h0 : u 0 = 1 / Rh := by simp only [hu]; rw [zero_add, h]
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    have := ls_mob_const hr.ne' hm h0 k
    simp only [hu] at this
    rw [one_div, one_div, inv_inj] at this
    exact this
  · have h0 : 1 / Rh < u 0 := by simp only [hu]; exact one_div_lt_one_div_of_lt (hpos 1 le_rfl) h
    have ht := ls_mob_tendsto hr hrs hm h0
    have ht' : Tendsto (fun k => 1 / u k) atTop (𝓝 (1 / (1 / Rl))) :=
      tendsto_const_nhds.div ht (one_div_pos.2 hl).ne'
    have e : ∀ k, 1 / u k = R (k + 1) := fun k => by simp only [hu]; rw [one_div_one_div]
    simp only [e, one_div_one_div] at ht'
    exact (tendsto_add_atTop_iff_nat 1).1 ht'

/-- **The continuum of solutions** (LS, p. 347). With the stationary solutions `R̲ < R̄` as in
`ls_deficit_dynamics`, every `R₁ ∈ [R̲, R̄)` starts a solution of the log (9.5.4a) that stays in
`[R̲, R̄)`, hence is positive. -/
theorem ls_deficit_continuum {a b d Rl Rh : ℝ} {R : ℕ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < Rl) (hlh : Rl < Rh) (hsum : Rl + Rh = (a + b - 2 * d) / a) (hprod : Rl * Rh = b / a)
    (hrec : ∀ t ≥ 1, 1 / R (t + 1) = (a + b - 2 * d) / b - a / b * R t)
    (h1 : Rl ≤ R 1) (h2 : R 1 < Rh) : ∀ t ≥ 1, Rl ≤ R t ∧ R t < Rh := by
  have hh : 0 < Rh := hl.trans hlh
  set u : ℕ → ℝ := fun k => 1 / R (k + 1) with hu
  have hr : 0 < 1 / Rh := by positivity
  have hrs : 1 / Rh < 1 / Rl := one_div_lt_one_div_of_lt hl hlh
  have hs2 : 1 / Rh + 1 / Rl = (a + b - 2 * d) / b := by
    have : 1 / Rh + 1 / Rl = (Rl + Rh) / (Rl * Rh) := by field_simp
    rw [this, hsum, hprod]; field_simp
  have hp2 : 1 / Rh * (1 / Rl) = a / b := by
    rw [one_div_mul_one_div, mul_comm Rh, hprod]; field_simp
  have key : ∀ k, 1 / Rh < u k ∧ u k ≤ 1 / Rl ∧ 0 < R (k + 1) := by
    intro k
    induction k with
    | zero =>
      have hR1 : 0 < R 1 := hl.trans_le h1
      exact ⟨by simp only [hu]; exact one_div_lt_one_div_of_lt hR1 h2,
        by simp only [hu]; exact one_div_le_one_div_of_le hl h1, hR1⟩
    | succ k ih =>
      have hk0 : 0 < u k := hr.trans ih.1
      have hm : u (k + 1) = lsMob (1 / Rh) (1 / Rl) (u k) := by
        simp only [hu]
        rw [hrec (k + 1) (by omega)]
        unfold lsMob
        rw [hs2, hp2]
        simp only [hu] at hk0 ⊢
        field_simp
      have h3 := ls_mob_sub_s (r := 1 / Rh) (s := 1 / Rl) hk0.ne'
      have h4 := ls_mob_sub_r (r := 1 / Rh) (s := 1 / Rl) hk0.ne'
      have h5 : 1 / Rh * (u k - 1 / Rl) / u k ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith [ih.2.1]))
          hk0.le
      have h6 : 0 < 1 / Rl * (u k - 1 / Rh) / u k :=
        div_pos (mul_pos (hr.trans hrs) (by linarith [ih.1])) hk0
      have hu1 : 1 / Rh < u (k + 1) := by rw [hm]; linarith
      have hu2 : u (k + 1) ≤ 1 / Rl := by rw [hm]; linarith
      have hpos : 0 < R (k + 1 + 1) := by
        have : 0 < u (k + 1) := hr.trans hu1
        simp only [hu] at this
        exact one_div_pos.1 this
      exact ⟨hu1, hu2, hpos⟩
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  obtain ⟨k1, k2, k3⟩ := key k
  simp only [hu] at k1 k2
  refine ⟨?_, ?_⟩
  · rwa [one_div_le_one_div k3 hl] at k2
  · rwa [one_div_lt_one_div hh k3] at k1

end LS.OverlappingGenerations
