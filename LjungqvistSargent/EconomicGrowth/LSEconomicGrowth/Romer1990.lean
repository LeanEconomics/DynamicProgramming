/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSEconomicGrowth.Rebelo

/-!
# Research labour enjoying an externality: Romer (1990)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §15.7.2 (pp. 650–652):
`A_{t+1} − A_t = ηA_t(1 − φ_t)L`.

* Without the externality (`A_{t+1} − A_t = η(1 − φ_t)L ≤ ηL`) no growth factor above one can be
  sustained (`rm90_no_growth_without_externality`); with it, (15.7.9) (`eq_15_7_9`).
* (15.7.10) is (15.6.7b)–(15.6.8) with `φL` for `L` (`eq_15_7_10`); the indifference condition
  gives `φ = R_m/(αηL)` (15.7.11) (`eq_15_7_11`) and the growth factor (15.7.12)
  (`eq_15_7_12`).
* (15.7.13): a solution `R_m ∈ (0, αηL)` exists iff `β(1 + αηL) > 1`, and it is unique
  (`eq_15_7_13`); scale effect (`rm90_scale_effect`).
* **The planner** (beyond the text: "it can also be shown"): in the variables `(M, A)`,
  `M = AZ`, the planner's problem is the two-sector problem of `UzawaLucas` with
  `B = L^{1−α}`, `δ = 1` and `ηL` in place of `A`; its balanced path is optimal
  (`rm90_planner_optimal`), grows at `[β(1 + ηL)]^{1/σ}`, above the laissez-faire rate
  (`rm90_growth_below_optimum`).
* **Correction** (p. 652): "the laissez-faire outcome continues to produce a smaller quantity of
  each input" is false in general: at `α = 1/2`, `β = 9/10`, `η = L = 1`, `σ = 1`,
  `Z_m = 319/12800 > Z_s = 1/80` (`rm90_inputs_printed_false`).
-/

namespace LS.EconomicGrowth

open Filter Topology

/-- LS, p. 650: **without the externality there is no sustained growth.** If
`A_{t+1} − A_t ≤ ηL` (inventions `η(1 − φ_t)L` bounded by `ηL`), no growth factor `γ > 1` can
be sustained: `A_{t+1} ≥ γA_t` for all `t` is impossible when `A₀ > 0`. -/
theorem rm90_no_growth_without_externality {η L γ : ℝ} {A : ℕ → ℝ} (hA0 : 0 < A 0)
    (hγ : 1 < γ) (hbound : ∀ t, A (t + 1) - A t ≤ η * L) : ¬ ∀ t, γ * A t ≤ A (t + 1) := by
  intro hg
  have hgrow : ∀ t, γ ^ t * A 0 ≤ A t := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ]
      nlinarith [hg t]
  have htend : Tendsto (fun t : ℕ => (γ - 1) * (γ ^ t * A 0)) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hγ).atTop_mul_const hA0).const_mul_atTop (by linarith)
  obtain ⟨t, ht⟩ := (htend.eventually (eventually_gt_atTop (η * L))).exists
  have := hg t
  have := hgrow t
  have := hbound t
  nlinarith

/-- LS, (15.7.9), p. 651: with the externality, `A_{t+1}/A_t = 1 + η(1 − φ_t)L`. -/
theorem eq_15_7_9 {η L φ A A' : ℝ} (hA : 0 < A) (h : A' - A = η * A * (1 - φ) * L) :
    A' / A = 1 + η * (1 - φ) * L := by
  rw [div_eq_iff hA.ne']; linarith

/-- LS, (15.7.10), p. 651: with `φL` workers in final goods, the monopolist's quantity and profit
are (15.6.7b) and (15.6.8) with `φL` for `L`; the profit is proportional to `φL`. -/
theorem eq_15_7_10 {α φ L R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < 1 + R) :
    ((1 + R) / α - (1 + R)) * rmZm α (φ * L) R = rmOmegaM α (φ * L) R ∧
      rmOmegaM α (φ * L) R = φ * L * rmOmegaM α 1 R := by
  refine ⟨eq_15_6_8 hα0 hα1 hR, ?_⟩
  simp only [rmOmegaM]
  ring

/-- LS, (15.7.11), p. 651: the indifference condition
`(1 − α)(φL)^{−α}A_tZ_m^α = ηA_tΩ_m(R_m)/R_m` holds iff `φ = R_m/(αηL)`. -/
theorem eq_15_7_11 {α η L φ A R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η) (hL : 0 < L)
    (hφ : 0 < φ) (hA : 0 < A) (hR : 0 < R) :
    (1 - α) * (φ * L) ^ (-α) * A * (rmZm α (φ * L) R) ^ α =
        η * A * rmOmegaM α (φ * L) R / R ↔ φ = R / (α * η * L) := by
  have hR1 : 0 < 1 + R := by linarith
  have hW : 0 < φ * L := mul_pos hφ hL
  have hc : 0 < α / (1 + R) := div_pos hα0 hR1
  have h1α : 0 < 1 - α := by linarith
  set q := (α / (1 + R)) ^ (α / (1 - α)) with hq
  have hqp : 0 < q := Real.rpow_pos_of_pos hc _
  have hZ : (rmZm α (φ * L) R) ^ α * (φ * L) ^ (-α) = α ^ (α / (1 - α)) * q := by
    simp only [rmZm]
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hW.le, mul_assoc,
      ← Real.rpow_add hW, add_neg_cancel, Real.rpow_zero, mul_one, ← Real.rpow_mul
      (by positivity), show α ^ 2 / (1 + R) = α * (α / (1 + R)) by ring,
      Real.mul_rpow hα0.le hc.le, hq]
    congr 2 <;> ring
  have hexp : α ^ (1 / (1 - α)) = α ^ (α / (1 - α)) * α := by
    rw [← Real.rpow_add_one hα0.ne']; congr 1; field_simp; ring
  have hαe : 0 < α ^ (α / (1 - α)) := Real.rpow_pos_of_pos hα0 _
  have hlhs : (1 - α) * (φ * L) ^ (-α) * A * (rmZm α (φ * L) R) ^ α =
      (1 - α) * A * (α ^ (α / (1 - α)) * q) := by rw [← hZ]; ring
  have hrhs : η * A * rmOmegaM α (φ * L) R / R =
      (1 - α) * A * (α ^ (α / (1 - α)) * q) * (α * η * φ * L / R) := by
    simp only [rmOmegaM]; rw [hexp, ← hq]; field_simp
  rw [hlhs, hrhs]
  have hpos : 0 < (1 - α) * A * (α ^ (α / (1 - α)) * q) := by positivity
  constructor
  · intro h
    have : α * η * φ * L / R = 1 := by
      have := mul_left_cancel₀ hpos.ne' (h.symm.trans (mul_one _).symm)
      exact this
    rw [div_eq_one_iff_eq hR.ne'] at this
    rw [eq_div_iff (by positivity)]; linarith
  · intro h
    rw [h]; field_simp

/-- LS, (15.7.12), p. 651: substituting (15.7.11) into (15.7.9),
`A_{t+1}/A_t = 1 + ηL − R_m/α`. -/
theorem eq_15_7_12 {α η L R : ℝ} (hα : 0 < α) (hη : 0 < η) (hL : 0 < L) :
    1 + η * (1 - R / (α * η * L)) * L = 1 + η * L - R / α := by
  field_simp
  ring

/-- LS, (15.7.13), p. 652: with `σ > 0`, `β ∈ (0, 1)` and `αηL > 0`, the equation
`1 + ηL − R/α = [β(1 + R)]^{1/σ}` has a solution `R ∈ (0, αηL)` (positive growth, `φ ∈ (0, 1)`)
iff `β(1 + αηL) > 1`, and at most one solution in `[0, αηL]`. -/
theorem eq_15_7_13 {α η L σ β : ℝ} (hα : 0 < α) (hη : 0 < η) (hL : 0 < L) (hσ : 0 < σ)
    (hβ : 0 < β) (hβ1 : β < 1) :
    ((∃ R, 0 < R ∧ R < α * η * L ∧ 1 + η * L - R / α = (β * (1 + R)) ^ (1 / σ)) ↔
      1 < β * (1 + α * η * L)) ∧
    ∀ R₁ R₂, 0 ≤ R₁ → R₁ ≤ α * η * L → 0 ≤ R₂ → R₂ ≤ α * η * L →
      1 + η * L - R₁ / α = (β * (1 + R₁)) ^ (1 / σ) →
      1 + η * L - R₂ / α = (β * (1 + R₂)) ^ (1 / σ) → R₁ = R₂ := by
  set g : ℝ → ℝ := fun R => (β * (1 + R)) ^ (1 / σ) - (1 + η * L - R / α) with hg
  have he : 0 < 1 / σ := by positivity
  have hmono : StrictMonoOn g (Set.Ici 0) := fun a ha b hb hab => by
    have ha' : (0 : ℝ) ≤ a := ha
    have h1 : (β * (1 + a)) ^ (1 / σ) < (β * (1 + b)) ^ (1 / σ) :=
      Real.rpow_lt_rpow (by positivity) (by nlinarith) he
    have h2 : a / α < b / α := div_lt_div_of_pos_right hab hα
    simp only [hg]
    linarith
  have hcont : ContinuousOn g (Set.Icc 0 (α * η * L)) := fun R hR => by
    have hR0 : (0 : ℝ) ≤ R := hR.1
    refine ContinuousAt.continuousWithinAt ?_
    refine ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).rpow_const
      (Or.inr he.le)).sub ?_
    exact continuousAt_const.sub (continuousAt_id.div_const α)
  have hg0 : g 0 < 0 := by
    simp only [hg, add_zero, mul_one, zero_div, sub_zero]
    have : β ^ (1 / σ) < 1 := Real.rpow_lt_one hβ.le hβ1 he
    nlinarith [mul_pos hη hL]
  have hgtop : g (α * η * L) = (β * (1 + α * η * L)) ^ (1 / σ) - 1 := by
    simp only [hg]; field_simp; ring
  have hroot : ∀ R, (1 + η * L - R / α = (β * (1 + R)) ^ (1 / σ) ↔ g R = 0) := fun R => by
    simp only [hg]; constructor <;> intro h <;> linarith
  refine ⟨⟨fun ⟨R, hR0, hR1, hR⟩ => ?_, fun h => ?_⟩, fun R₁ R₂ h1 _ h2 _ e1 e2 => ?_⟩
  · have hgR : g R = 0 := (hroot R).1 hR
    have hlt : g R < g (α * η * L) := hmono (Set.mem_Ici.2 hR0.le)
      (Set.mem_Ici.2 (by positivity)) hR1
    rw [hgtop, hgR] at hlt
    have : 1 < (β * (1 + α * η * L)) ^ (1 / σ) := by linarith
    exact (spill_growth_pos_iff (by positivity) hσ).1.1 this
  · have htop : 0 < g (α * η * L) := by
      rw [hgtop]
      linarith [(spill_growth_pos_iff (by positivity) hσ).1.2 h]
    obtain ⟨R, hR, hgR⟩ := intermediate_value_Icc (by positivity) hcont ⟨hg0.le, htop.le⟩
    have hR0 : 0 < R := by
      rcases eq_or_lt_of_le hR.1 with e | e
      · rw [← e] at hgR; linarith
      · exact e
    have hR1 : R < α * η * L := by
      rcases eq_or_lt_of_le hR.2 with e | e
      · rw [e] at hgR; linarith
      · exact e
    exact ⟨R, hR0, hR1, (hroot R).2 hgR⟩
  · exact hmono.injOn h1 h2 (((hroot R₁).1 e1).trans ((hroot R₂).1 e2).symm)

/-- LS, p. 652: **scale effect.** If `R_i` solves (15.7.13) at labour force `L_i`, with
`R₂ ≥ 0`, and `L₁ < L₂`, then `R₁ < R₂`. -/
theorem rm90_scale_effect {α η σ β L₁ L₂ R₁ R₂ : ℝ} (hα : 0 < α) (hη : 0 < η) (hσ : 0 < σ)
    (hβ : 0 < β) (hR₂ : 0 ≤ R₂) (hL : L₁ < L₂)
    (h₁ : 1 + η * L₁ - R₁ / α = (β * (1 + R₁)) ^ (1 / σ))
    (h₂ : 1 + η * L₂ - R₂ / α = (β * (1 + R₂)) ^ (1 / σ)) : R₁ < R₂ := by
  by_contra hc
  push Not at hc
  have he : 0 < 1 / σ := by positivity
  have h1 : (β * (1 + R₂)) ^ (1 / σ) ≤ (β * (1 + R₁)) ^ (1 / σ) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) he.le
  have h2 : R₂ / α ≤ R₁ / α := div_le_div_of_nonneg_right hc hα.le
  nlinarith [mul_lt_mul_of_pos_left hL hη]

/-- LS, p. 652 (beyond the text): **the Romer (1990) planner's balanced path is optimal.** In the
variables `(M, A)` (`M = AZ` total intermediates, `A` the variety), with
`φA = ((1 + ηL)A − A′)/(ηL)`, the planner's consumption is `L^{1−α}M^α(φA)^{1−α} − M′`: the
two-sector technology with `B = L^{1−α}`, `δ = 1` and `ηL` for `A`. If `κ > 0` has
`αL^{1−α}κ^α = (1 + ηL)κ` (so `Z = κφ` and `1 + R_s = 1 + ηL`), and `γ ≥ 1` has
`γ^σ = β(1 + ηL)` and `βγ^{1−σ} < 1`, the path `A_t = A₀γᵗ`, `M_t = κφA_t`,
`φ = (1 + ηL − γ)/(ηL)`, is catching-up optimal. -/
theorem rm90_planner_optimal {σ β α η L κ γ A0 : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β) (hα0 : 0 < α)
    (hα1 : α < 1) (hη : 0 < η) (hL : 0 < L) (hκ : 0 < κ)
    (hκeq : α * L ^ (1 - α) * κ ^ α = (η * L + 1) * κ) (hγ1 : 1 ≤ γ)
    (hγσ : γ ^ σ = β * (1 + η * L)) (hfin : β * γ ^ (1 - σ) < 1) (hA0 : 0 < A0) :
    let xs : ℕ → ℝ × ℝ := fun t =>
      (κ * ((1 + η * L - γ) / (η * L) * (A0 * γ ^ t)), A0 * γ ^ t)
    (∀ t, (xs t, xs (t + 1)) ∈ ulG (L ^ (1 - α)) α 1 (η * L)) ∧
      DPExtensions.EulerTransversality.CatchingUp (ulG (L ^ (1 - α)) α 1 (η * L))
        (ulF σ (L ^ (1 - α)) α 1 (η * L)) β xs :=
  ul_bgp_optimal hσ hβ (Real.rpow_pos_of_pos hL _) hα0 hα1 (mul_pos hη hL)
    (by linarith [mul_pos hη hL]) hκ hκeq hγ1 hγσ hfin hA0

/-- LS, p. 652: **laissez-faire growth is below the optimum.** If `R_m < αηL` (`φ_m > 0`), then
`[β(1 + R_m)]^{1/σ} < [β(1 + ηL)]^{1/σ}` (`α < 1`). -/
theorem rm90_growth_below_optimum {α η L σ β R : ℝ} (hα1 : α < 1) (hη : 0 < η) (hL : 0 < L)
    (hσ : 0 < σ) (hβ : 0 < β) (hR : 0 ≤ R) (hRm : R < α * η * L) :
    (β * (1 + R)) ^ (1 / σ) < (β * (1 + η * L)) ^ (1 / σ) := by
  have : α * η * L < η * L := by nlinarith [mul_pos hη hL]
  exact Real.rpow_lt_rpow (by positivity) (by nlinarith) (by positivity)

/-- LS, p. 652, **printed claim false**: "the laissez-faire outcome continues to produce a smaller
quantity of each input". At `α = 1/2`, `β = 9/10`, `η = L = 1`, `σ = 1`: the laissez-faire rate
`R_m = 11/29` solves (15.7.13) in `(0, αηL)`, with `φ_m = 22/29` and
`Z_m = (α²/(1 + R_m))^{1/(1−α)}φ_mL = 319/12800`; the planner's balanced path (`γ = 9/5`,
`φ_s = 1/5`, `κ = 1/16`) is optimal and has `Z_s = κφ_s = 1/80 < Z_m`. -/
theorem rm90_inputs_printed_false :
    (1 + 1 * 1 - (11 / 29 : ℝ) / (1 / 2) = ((9 / 10 : ℝ) * (1 + 11 / 29)) ^ (1 / (1 : ℝ))) ∧
    (0 : ℝ) < 11 / 29 ∧ (11 / 29 : ℝ) < 1 / 2 * 1 * 1 ∧
    (11 / 29 : ℝ) / (1 / 2 * 1 * 1) = 22 / 29 ∧
    rmZm (1 / 2) (22 / 29 * 1) (11 / 29) = 319 / 12800 ∧
    (1 / 2 : ℝ) * (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) * (1 / 16 : ℝ) ^ (1 / 2 : ℝ) =
      (1 * 1 + 1) * (1 / 16) ∧
    (9 / 5 : ℝ) ^ (1 : ℝ) = 9 / 10 * (1 + 1 * 1) ∧
    (1 + 1 * 1 - 9 / 5 : ℝ) / (1 * 1) = 1 / 5 ∧
    (1 / 16 : ℝ) * (1 / 5) = 1 / 80 ∧ (1 / 80 : ℝ) < 319 / 12800 := by
  have hsq : (1 / 16 : ℝ) ^ (1 / 2 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ (2 : ℝ) by norm_num [Real.rpow_two],
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hZ : rmZm (1 / 2) (22 / 29 * 1) (11 / 29) = 319 / 12800 := by
    simp only [rmZm]
    rw [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num, Real.rpow_two]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hZ, ?_, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  rw [hsq, Real.one_rpow]
  norm_num

/-- LS, p. 652: the planner's path in `rm90_inputs_printed_false` is optimal: the parameters
`α = 1/2`, `β = 9/10`, `η = L = 1`, `σ = 1`, `κ = 1/16`, `γ = 9/5` satisfy the hypotheses of
`rm90_planner_optimal`. -/
theorem rm90_inputs_printed_false_optimal {A0 : ℝ} (hA0 : 0 < A0) :
    DPExtensions.EulerTransversality.CatchingUp (ulG ((1 : ℝ) ^ (1 - (1 / 2 : ℝ))) (1 / 2) 1
      (1 * 1)) (ulF 1 ((1 : ℝ) ^ (1 - (1 / 2 : ℝ))) (1 / 2) 1 (1 * 1)) (9 / 10)
      (fun t : ℕ => ((1 / 16 : ℝ) * ((1 + 1 * 1 - 9 / 5) / (1 * 1) * (A0 * (9 / 5) ^ t)),
        A0 * (9 / 5 : ℝ) ^ t)) := by
  have hsq : (1 / 16 : ℝ) ^ (1 / 2 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ (2 : ℝ) by norm_num [Real.rpow_two],
      ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (rm90_planner_optimal (σ := 1) (β := 9 / 10) (α := 1 / 2) (η := 1) (L := 1)
    (κ := 1 / 16) (γ := 9 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [hsq, Real.one_rpow]; norm_num)
    (by norm_num) (by rw [Real.rpow_one]; norm_num)
    (by rw [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero]; norm_num) hA0).2

end LS.EconomicGrowth
