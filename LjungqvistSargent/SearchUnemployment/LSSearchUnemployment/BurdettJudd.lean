/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.McCall

/-!
# An equilibrium price distribution (LS §6.7, pp. 182–187)

Burdett and Judd's noisy search: each round, at cost `c`, a buyer gets one offer with probability
`q` and two with probability `1 − q`, from a price c.d.f. `G`.

* (6.7.1): the lower of two offers has c.d.f. `1 − (1 − G)²` (`bj_min_cdf`), so a round's best
  offer has c.d.f. `H = qG + (1 − q)[1 − (1 − G)²]` (`bjH`), a c.d.f. when `G` is (`eq_6_7_1`).
* (6.7.2)–(6.7.3): `v(p) = min{p, p̃}` solves the Bellman equation iff
  `p̃ = c + ∫ min{p′, p̃} dH` (`eq_6_7_2`), iff `c = ∫ H` (`eq_6_7_3`); with offers below `p̃` this
  is `p̃ = c + Ep` (`bj_ptilde_mean`).
* (6.7.4)–(6.7.5): `q̂ = q/(2 − q)` is the share of offers received by one-offer buyers
  (`eq_6_7_4`); the acceptance probability is `Q(p) = q̂ + (1 − q̂)(1 − G(p))` (`bjQ`).
* (6.7.6)–(6.7.8): with `p̲ = q̂p̃` and `G` of (6.7.7), `G(p̲) = 0`, `G(p̃) = 1`, `G` is
  nondecreasing, continuous and strictly increasing on `[p̲, p̃]` (`eq_6_7_7`), `Q(p) = p̃q̂/p`
  and `pQ(p) = q̂p̃` there (`eq_6_7_8`), and every price in `[p̲, p̃]` maximises expected profit
  (`bj_profit_max`). With `c = ∫_{p̲}^{p̃} H > 0` this is an equilibrium in the sense of the
  Definition on p. 186 (`BJEquilibrium`, `bj_equilibrium`).
* §6.7.5 special cases: `q = 1` collapses the distribution to `p̲ = p̃` (`bj_case_q1`); `q = 0`
  gives `p̲ = 0` and `G = 1` on `(0, p̃]` (`bj_case_q0`); `q ∈ (0, 1)` gives `0 < p̲ < p̃`
  (`bj_case_interior`).
* Footnote 16: if `G` has an atom at `p′ > 0` and `q̂ < 1`, a slightly lower price earns strictly
  more (`footnote_16`), so an equilibrium `G` has no atoms in `(0, p̃)`.

Corrections. Footnote 15 writes `p̃ = c + ∫_{p̃}^B v(p′) dH(p)`; the integral is over all offers
(from `p̲`), as in `eq_6_7_2`. The text's `Ep = ∫_{p̲}^{p̃}(1 − H(p)) dp` holds only for `p̲ = 0`:
in general `Ep = p̲ + ∫_{p̲}^{p̃}(1 − H)` (`bj_mean_formula`, `bj_mean_counterexample`); the
conclusion `p̃ = c + Ep` is right. Special case 3's "`q` strictly in the interior of `[p̲, p̃]`"
should read `q ∈ (0, 1)`.
-/

namespace LS.SearchUnemployment

open MeasureTheory Set

/-- (6.7.1) (LS, p. 184): `Prob{min(p₁, p₂) ≤ p} = 1 − (1 − G(p))²` for independent draws. -/
theorem bj_min_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) :
    (Measure.pi fun _ : Fin 2 => μ).real {x | min (x 0) (x 1) ≤ p} = 1 - (1 - lsCdf μ p) ^ 2 := by
  have hc : {x : Fin 2 → ℝ | min (x 0) (x 1) ≤ p} = (Set.pi univ fun _ => Ioi p)ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_compl_iff, mem_pi, mem_univ, mem_Ioi, true_implies,
      Fin.forall_fin_two, min_le_iff, not_and_or, not_lt]
  have hm : MeasurableSet (Set.pi univ fun _ : Fin 2 => Ioi p) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  rw [hc, probReal_compl_eq_one_sub hm, measureReal_def, Measure.pi_pi]
  have h2 : (μ (Ioi p)).toReal = 1 - lsCdf μ p := by
    have : Ioi p = (Iic p)ᶜ := by ext; simp
    rw [this, ← measureReal_def, probReal_compl_eq_one_sub measurableSet_Iic, lsCdf]
  simp [ENNReal.toReal_mul, h2, sq]

/-- (6.7.1): the c.d.f. of the best offer in a round, `H = qG + (1 − q)[1 − (1 − G)²]`. -/
def bjH (q : ℝ) (G : ℝ → ℝ) (p : ℝ) : ℝ := q * G p + (1 - q) * (1 - (1 - G p) ^ 2)

/-- **(6.7.1)** (LS, p. 184): if `G` is a nondecreasing `[0, 1]`-valued function and
`q ∈ [0, 1]`, so is `H`; `H = 0` where `G = 0` and `H = 1` where `G = 1`. -/
theorem eq_6_7_1 {q : ℝ} (hq : q ∈ Icc 0 1) {G : ℝ → ℝ} (hG : Monotone G)
    (hG01 : ∀ p, G p ∈ Icc 0 1) :
    Monotone (bjH q G) ∧ (∀ p, bjH q G p ∈ Icc 0 1) ∧ (∀ p, G p = 0 → bjH q G p = 0) ∧
      ∀ p, G p = 1 → bjH q G p = 1 := by
  have hq1 : 0 ≤ 1 - q := by linarith [hq.2]
  refine ⟨fun x y hxy => ?_, fun p => ?_, fun p h => by simp [bjH, h], fun p h => by simp [bjH, h]⟩
  · have h1 := hG hxy
    have hx := hG01 x
    have hy := hG01 y
    simp only [bjH]
    have : (1 - (1 - G x) ^ 2) ≤ 1 - (1 - G y) ^ 2 := by nlinarith [hx.2, hy.2]
    nlinarith [mul_le_mul_of_nonneg_left h1 hq.1, mul_le_mul_of_nonneg_left this hq1]
  · have hp := hG01 p
    simp only [bjH]
    constructor
    · nlinarith [hp.1, hp.2, mul_nonneg hq.1 hp.1, mul_nonneg hq1 (by nlinarith [hp.1, hp.2] :
        (0 : ℝ) ≤ 1 - (1 - G p) ^ 2)]
    · nlinarith [hp.1, hp.2, mul_le_mul_of_nonneg_left hp.2 hq.1,
        mul_le_mul_of_nonneg_left (by nlinarith [hp.1] : 1 - (1 - G p) ^ 2 ≤ 1) hq1]

/-- **(6.7.2)** (LS, p. 184): `v(p) = min{p, p̃}` solves `v(p) = min{p, c + ∫ v dH}` for every `p`
iff the reservation price satisfies `p̃ = c + ∫ min{p′, p̃} dH(p′)` (the integral over all
offers; footnote 15's lower limit `p̃` is a misprint). -/
theorem eq_6_7_2 {η : Measure ℝ} {c pt : ℝ} :
    (∀ p, min p pt = min p (c + ∫ x, min x pt ∂η)) ↔ pt = c + ∫ x, min x pt ∂η := by
  constructor
  · intro h
    have := h (max pt (c + ∫ x, min x pt ∂η))
    rwa [min_eq_right (le_max_left _ _), min_eq_right (le_max_right _ _)] at this
  · intro h p
    rw [← h]

/-- **(6.7.3)** (LS, p. 184): for nonnegative prices and `p̃ ≥ 0`,
`p̃ = c + ∫ min{p′, p̃} dH(p′)` iff `c = ∫₀^p̃ H(p) dp`. -/
theorem eq_6_7_3 {η : Measure ℝ} [IsProbabilityMeasure η] (hi : Integrable id η)
    (hnn : ∀ᵐ x ∂η, 0 ≤ x) {c pt : ℝ} (hpt : 0 ≤ pt) :
    pt = c + ∫ x, min x pt ∂η ↔ c = ∫ p in (0)..pt, lsCdf η p := by
  have hpt' : ∀ x : ℝ, min x pt = pt - max (pt - x) 0 := fun x => by
    rcases le_total x pt with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_right (by linarith)]
      ring
  have hI : Integrable (fun x : ℝ => max (pt - x) 0) η :=
    ((integrable_const pt).sub hi).sup (integrable_const 0)
  simp_rw [hpt']
  rw [integral_sub (integrable_const pt) hI, mc_integral_posPart_left hpt hnn]
  simp only [integral_const, probReal_univ, one_smul, mcG]
  constructor <;> intro h <;> linarith

/-- LS, p. 184: if all offers are at most `p̃`, the reservation condition is `p̃ = c + Ep`. -/
theorem bj_ptilde_mean {η : Measure ℝ} {c pt : ℝ} (hle : ∀ᵐ x ∂η, x ≤ pt) :
    pt = c + ∫ x, min x pt ∂η ↔ pt = c + ∫ x, x ∂η := by
  rw [integral_congr_ae (g := fun x => x) (by
    filter_upwards [hle] with x hx using min_eq_left hx)]

/-- Correction (LS, p. 184): for prices in `[p̲, p̃]` with `0 ≤ p̲`,
`Ep = p̲ + ∫_{p̲}^{p̃} [1 − H(p)] dp`. -/
theorem bj_mean_formula {η : Measure ℝ} [IsProbabilityMeasure η] {pl pt : ℝ} (hpl : 0 ≤ pl)
    (hplt : pl ≤ pt) (hs : ∀ᵐ x ∂η, x ∈ Icc pl pt) :
    ∫ x, x ∂η = pl + ∫ p in pl..pt, (1 - lsCdf η p) := by
  have hs0 : ∀ᵐ x ∂η, x ∈ Icc 0 pt := by
    filter_upwards [hs] with x hx using ⟨hpl.trans hx.1, hx.2⟩
  rw [(eq_6_2_2 (hpl.trans hplt) hs0).1]
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun p => 1 - lsCdf η p) volume a b := fun a b =>
    intervalIntegrable_const.sub (mc_lsCdf_intervalIntegrable a b)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 pl) (hI pl pt)]
  congr 1
  have hz : ∀ t, t < pl → lsCdf η t = 0 := fun t ht => by
    rw [lsCdf, measureReal_def, ENNReal.toReal_eq_zero_iff]
    left
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hs] with x hx
    simp only [mem_Iic, not_le]
    linarith [hx.1]
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 : ℝ)) ?_]
  · simp
  · have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ pl := by
      simpa using (Set.countable_singleton pl).measure_zero volume |>
        measure_eq_zero_iff_ae_notMem.1
    filter_upwards [h0] with t ht htI
    rw [uIoc_of_le hpl] at htI
    rw [hz t (lt_of_le_of_ne htI.2 ht), sub_zero]

/-- Correction (LS, p. 184): the printed `Ep = ∫_{p̲}^{p̃} [1 − H(p)] dp` fails for `p̲ > 0`: with a
point mass at `p̲ = p̃ = 1`, `Ep = 1` but the integral is `0`. -/
theorem bj_mean_counterexample :
    ∫ x, x ∂(Measure.dirac (1 : ℝ)) = 1 ∧
      ∫ p in (1 : ℝ)..1, (1 - lsCdf (Measure.dirac (1 : ℝ)) p) = 0 := by
  simp

/-- `q̂ = q/(2 − q)`. -/
noncomputable def bjQhat (q : ℝ) : ℝ := q / (2 - q)

/-- **(6.7.4)** (LS, p. 185): of the `ν(q + 2(1 − q)) = ν(2 − q)` offers, a fraction
`νq/(ν(2 − q)) = q̂` goes to one-offer buyers, and `1 − q̂ = 2(1 − q)/(2 − q)`. -/
theorem eq_6_7_4 {q ν : ℝ} (hν : 0 < ν) (hq : q < 2) :
    ν * q / (ν * (q + 2 * (1 - q))) = bjQhat q ∧ 1 - bjQhat q = 2 * (1 - q) / (2 - q) := by
  have h2 : 2 - q ≠ 0 := (sub_pos.2 hq).ne'
  constructor
  · rw [bjQhat, show q + 2 * (1 - q) = 2 - q by ring, mul_div_mul_left _ _ hν.ne']
  · rw [bjQhat]
    field_simp
    ring

theorem bj_qhat_mem {q : ℝ} (hq : q ∈ Ioo 0 1) : bjQhat q ∈ Ioo 0 1 := by
  have h2 : 0 < 2 - q := by linarith [hq.2]
  rw [bjQhat]
  exact ⟨div_pos hq.1 h2, (div_lt_one h2).2 (by linarith [hq.2])⟩

/-- (6.7.5) (LS, p. 186): the probability that a buyer accepts an offer `p`. -/
noncomputable def bjQ (q : ℝ) (G : ℝ → ℝ) (p : ℝ) : ℝ := bjQhat q + (1 - bjQhat q) * (1 - G p)

/-- Expected profit per customer at price `p`: `pQ(p)`, and `0` above the reservation price. -/
noncomputable def bjProfit (q pt : ℝ) (G : ℝ → ℝ) (p : ℝ) : ℝ := if p ≤ pt then p * bjQ q G p else 0

/-- The formula of (6.7.7) on `[p̲, p̃]`, `1 − (p̃ − p)/p · q̂/(1 − q̂)`. -/
noncomputable def bjF (q pt p : ℝ) : ℝ := 1 - (pt - p) / p * (bjQhat q / (1 - bjQhat q))

/-- (6.7.6)–(6.7.7) (LS, p. 186): the guessed price distribution, with `p̲ = q̂p̃`. -/
noncomputable def bjG (q pt p : ℝ) : ℝ :=
  if p ≤ bjQhat q * pt then 0 else if p ≤ pt then bjF q pt p else 1

theorem bjF_strictMonoOn {q pt : ℝ} (hq : q ∈ Ioo 0 1) (hpt : 0 < pt) :
    StrictMonoOn (bjF q pt) (Ioi 0) := fun x hx y hy hxy => by
  obtain ⟨h0, h1⟩ := bj_qhat_mem hq
  have hk : 0 < bjQhat q / (1 - bjQhat q) := div_pos h0 (by linarith)
  have hx' : (pt - x) / x = pt / x - 1 := by field_simp [(mem_Ioi.1 hx).ne']
  have hy' : (pt - y) / y = pt / y - 1 := by field_simp [(mem_Ioi.1 hy).ne']
  simp only [bjF, hx', hy']
  have : pt / y < pt / x := div_lt_div_of_pos_left hpt hx hxy
  nlinarith

theorem bjF_pl {q pt : ℝ} (hq : q ∈ Ioo 0 1) (hpt : 0 < pt) : bjF q pt (bjQhat q * pt) = 0 := by
  obtain ⟨h0, h1⟩ := bj_qhat_mem hq
  have : 1 - bjQhat q ≠ 0 := by linarith
  rw [bjF]
  field_simp
  ring

theorem bjF_pt (q pt : ℝ) : bjF q pt pt = 1 := by simp [bjF]

/-- **(6.7.7)** (LS, p. 186): for `q ∈ (0, 1)` and `p̃ > 0`, `G(p̲) = 0`, `G(p̃) = 1`, `G` is
nondecreasing with values in `[0, 1]`, strictly increasing and continuous on `[p̲, p̃]`. -/
theorem eq_6_7_7 {q pt : ℝ} (hq : q ∈ Ioo 0 1) (hpt : 0 < pt) :
    bjG q pt (bjQhat q * pt) = 0 ∧ bjG q pt pt = 1 ∧ Monotone (bjG q pt) ∧
      (∀ p, bjG q pt p ∈ Icc 0 1) ∧ StrictMonoOn (bjG q pt) (Icc (bjQhat q * pt) pt) ∧
        ContinuousOn (bjG q pt) (Icc (bjQhat q * pt) pt) := by
  obtain ⟨h0, h1⟩ := bj_qhat_mem hq
  set pl := bjQhat q * pt
  have hpl0 : 0 < pl := mul_pos h0 hpt
  have hplt : pl < pt := by
    have := mul_lt_mul_of_pos_right h1 hpt
    simpa [pl] using this
  have hFm := bjF_strictMonoOn hq hpt
  have hFpl : bjF q pt pl = 0 := bjF_pl hq hpt
  have hFpt := bjF_pt q pt
  have heqOn : EqOn (bjG q pt) (bjF q pt) (Icc pl pt) := fun p hp => by
    rcases eq_or_lt_of_le hp.1 with h | h
    · rw [← h, hFpl]
      simp [bjG, pl]
    · simp [bjG, pl, not_le.2 h, hp.2]
  have hmono : Monotone (bjG q pt) := fun x y hxy => by
    unfold bjG
    by_cases hx1 : x ≤ pl
    · by_cases hy1 : y ≤ pl
      · simp [pl, hx1, hy1]
      · by_cases hy2 : y ≤ pt
        · simp only [pl] at hx1 hy1
          simp only [hx1, hy1, hy2, ↓reduceIte]
          rw [← hFpl]
          exact hFm.monotoneOn (mem_Ioi.2 hpl0) (mem_Ioi.2 (hpl0.trans (not_le.1 hy1)))
            (not_le.1 hy1).le
        · simp only [pl] at hx1 hy1
          simp [hx1, hy1, hy2]
    · have hy1 : ¬ y ≤ pl := fun h => hx1 (hxy.trans h)
      simp only [pl] at hx1 hy1
      by_cases hx2 : x ≤ pt
      · by_cases hy2 : y ≤ pt
        · simp only [hx1, hy1, hx2, hy2, ↓reduceIte]
          exact hFm.monotoneOn (mem_Ioi.2 (hpl0.trans (not_le.1 hx1)))
            (mem_Ioi.2 (hpl0.trans (not_le.1 hy1))) hxy
        · simp only [hx1, hy1, hx2, hy2, ↓reduceIte]
          rw [← hFpt]
          exact hFm.monotoneOn (mem_Ioi.2 (hpl0.trans (not_le.1 hx1))) (mem_Ioi.2 hpt) hx2
      · have hy2 : ¬ y ≤ pt := fun h => hx2 (hxy.trans h)
        simp [hx1, hy1, hx2, hy2]
  have hGpl : bjG q pt pl = 0 := by simp [bjG, pl]
  have hGpt : bjG q pt pt = 1 := by
    rw [heqOn ⟨hplt.le, le_rfl⟩, hFpt]
  refine ⟨hGpl, hGpt, hmono, fun p => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← hGpl]
    rcases le_total p pl with h | h
    · simp [bjG, pl, show p ≤ bjQhat q * pt from h]
    · exact hmono h
  · rw [← hGpt]
    rcases le_total p pt with h | h
    · exact hmono h
    · by_cases hp : p = pt
      · rw [hp]
      · have h' : ¬ p ≤ pt := fun h'' => hp (le_antisymm h'' h)
        have h'' : ¬ p ≤ bjQhat q * pt := fun h3 => h' (h3.trans hplt.le)
        simp [bjG, h', h'', show ¬ pt ≤ bjQhat q * pt from not_le.2 hplt, hFpt]
  · refine (hFm.mono fun p hp => mem_Ioi.2 (hpl0.trans_le hp.1)).congr ?_
    exact fun p hp => (heqOn hp).symm
  · refine ContinuousOn.congr ?_ heqOn
    refine ContinuousOn.sub continuousOn_const (ContinuousOn.mul ?_ continuousOn_const)
    exact (continuousOn_const.sub continuousOn_id).div continuousOn_id fun p hp =>
      (hpl0.trans_le hp.1).ne'

/-- **(6.7.8)** (LS, pp. 186–187): on `[p̲, p̃]`, `Q(p) = p̃q̂/p` and the expected profit per
customer `pQ(p) = q̂p̃` does not depend on `p`. -/
theorem eq_6_7_8 {q pt : ℝ} (hq : q ∈ Ioo 0 1) (hpt : 0 < pt) {p : ℝ}
    (hp : p ∈ Icc (bjQhat q * pt) pt) :
    bjQ q (bjG q pt) p = pt * bjQhat q / p ∧ p * bjQ q (bjG q pt) p = bjQhat q * pt := by
  obtain ⟨h0, h1⟩ := bj_qhat_mem hq
  have hp0 : 0 < p := (mul_pos h0 hpt).trans_le hp.1
  have hG : bjG q pt p = bjF q pt p := by
    rcases eq_or_lt_of_le hp.1 with h | h
    · rw [← h, bjF_pl hq hpt]
      simp [bjG]
    · simp [bjG, not_le.2 h, hp.2]
  have h1' : 1 - bjQhat q ≠ 0 := by linarith
  have hQ : bjQ q (bjG q pt) p = pt * bjQhat q / p := by
    rw [bjQ, hG, bjF]
    field_simp
    ring
  refine ⟨hQ, ?_⟩
  rw [hQ]
  field_simp

/-- LS, p. 187: every price in `[p̲, p̃]` maximises expected profit per customer: below `p̲` all
buyers accept and profit is `p < q̂p̃`, above `p̃` no buyer accepts. -/
theorem bj_profit_max {q pt : ℝ} (hq : q ∈ Ioo 0 1) (hpt : 0 < pt) (p : ℝ) :
    bjProfit q pt (bjG q pt) p ≤ bjQhat q * pt ∧
      (p ∈ Icc (bjQhat q * pt) pt → bjProfit q pt (bjG q pt) p = bjQhat q * pt) := by
  obtain ⟨h0, h1⟩ := bj_qhat_mem hq
  have hpl0 : 0 < bjQhat q * pt := mul_pos h0 hpt
  refine ⟨?_, fun hp => by
    simp only [bjProfit, hp.2, ↓reduceIte]
    exact (eq_6_7_8 hq hpt hp).2⟩
  unfold bjProfit
  split_ifs with hle
  · rcases le_total p (bjQhat q * pt) with h | h
    · have hG : bjG q pt p = 0 := by simp [bjG, h]
      rw [bjQ, hG]
      simp only [sub_zero, mul_one, add_sub_cancel, mul_one]
      linarith
    · exact (eq_6_7_8 hq hpt ⟨h, hle⟩).2.le
  · exact hpl0.le

/-- The Definition on p. 186: an equilibrium of the Burdett–Judd model is a price c.d.f. `G` on
`[p̲, p̃]`, the per-round c.d.f. `H`, and a reservation price `p̃` with (i) `H` given by (6.7.1),
(ii) `c = ∫_{p̲}^{p̃} H`, and (iii) firms indifferent among, and optimising at, all prices in
`[p̲, p̃]`. -/
structure BJEquilibrium (q c pt pl : ℝ) (G H : ℝ → ℝ) : Prop where
  cdf : Monotone G ∧ G pl = 0 ∧ G pt = 1
  eq_H : ∀ p, H p = bjH q G p
  reservation : c = ∫ p in pl..pt, H p
  indifferent : ∀ p ∈ Icc pl pt, ∀ p', bjProfit q pt G p' ≤ bjProfit q pt G p

/-- LS, pp. 186–187 (guess and verify, footnote 17): for `q ∈ (0, 1)` and `p̃ > 0`, the guess
(6.7.6)–(6.7.7) with `c = ∫_{p̲}^{p̃} H` is an equilibrium, and `c > 0`. -/
theorem bj_equilibrium {q pt : ℝ} (hq : q ∈ Ioo 0 1) (hpt : 0 < pt) :
    BJEquilibrium q (∫ p in (bjQhat q * pt)..pt, bjH q (bjG q pt) p) pt (bjQhat q * pt)
        (bjG q pt) (bjH q (bjG q pt)) ∧
      0 < ∫ p in (bjQhat q * pt)..pt, bjH q (bjG q pt) p := by
  obtain ⟨hG0, hG1, hmono, hG01, hstrict, -⟩ := eq_6_7_7 hq hpt
  obtain ⟨h0, h1⟩ := bj_qhat_mem hq
  have hplt : bjQhat q * pt < pt := by
    have := mul_lt_mul_of_pos_right h1 hpt
    simpa using this
  refine ⟨⟨⟨hmono, hG0, hG1⟩, fun _ => rfl, rfl, fun p hp p' => ?_⟩, ?_⟩
  · rw [(bj_profit_max hq hpt p).2 hp]
    exact (bj_profit_max hq hpt p').1
  · have hH := eq_6_7_1 ⟨hq.1.le, hq.2.le⟩ hmono hG01
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hH.1.intervalIntegrable
      (fun p hp => ?_) hplt
    have hGp : 0 < bjG q pt p := by
      rw [← hG0]
      exact hstrict ⟨le_rfl, hplt.le⟩ ⟨hp.1.le, hp.2.le⟩ hp.1
    have hGp1 := (hG01 p).2
    simp only [bjH]
    nlinarith [mul_pos hq.1 hGp, mul_nonneg (by linarith [hq.2] : (0 : ℝ) ≤ 1 - q)
      (by nlinarith : (0 : ℝ) ≤ 1 - (1 - bjG q pt p) ^ 2)]

/-- §6.7.5, case 1 (LS, p. 187): `q = 1` gives `q̂ = 1` and `p̲ = p̃`, a collapsed distribution. -/
theorem bj_case_q1 (pt : ℝ) : bjQhat 1 = 1 ∧ bjQhat 1 * pt = pt := by
  norm_num [bjQhat]

/-- §6.7.5, case 2 (LS, p. 187): `q = 0` gives `q̂ = 0`, `p̲ = 0` and `G = 1` on `(0, p̃]`:
Bertrand pricing at marginal cost. -/
theorem bj_case_q0 (pt : ℝ) : bjQhat 0 = 0 ∧ bjQhat 0 * pt = 0 ∧
    ∀ p ∈ Ioc 0 pt, bjG 0 pt p = 1 := by
  refine ⟨by simp [bjQhat], by simp [bjQhat], fun p hp => ?_⟩
  simp [bjG, bjQhat, not_le.2 hp.1, hp.2, bjF]

/-- §6.7.5, case 3 (LS, p. 187): `q ∈ (0, 1)` gives `q̂ ∈ (0, 1)` and a nondegenerate price
distribution, `0 < p̲ < p̃`. -/
theorem bj_case_interior {q pt : ℝ} (hq : q ∈ Ioo 0 1) (hpt : 0 < pt) :
    bjQhat q ∈ Ioo 0 1 ∧ 0 < bjQhat q * pt ∧ bjQhat q * pt < pt := by
  obtain ⟨h0, h1⟩ := bj_qhat_mem hq
  refine ⟨⟨h0, h1⟩, mul_pos h0 hpt, ?_⟩
  have := mul_lt_mul_of_pos_right h1 hpt
  simpa using this

/-- **Footnote 16** (LS, p. 185): with ties split equally, the profit at `p` against a price
distribution `ν` is `p(q̂ + (1 − q̂)[ν(p, ∞) + ν{p}/2])`. If `ν` has an atom at `p′ > 0` and
`q̂ < 1`, a slightly lower price earns strictly more, so no equilibrium `G` has an atom. -/
theorem footnote_16 {ν : Measure ℝ} [IsProbabilityMeasure ν] {qh p' : ℝ} (hqh0 : 0 ≤ qh)
    (hqh1 : qh < 1) (hp' : 0 < p') (hatom : 0 < ν.real {p'}) :
    ∃ p'' < p', p' * (qh + (1 - qh) * (ν.real (Ioi p') + ν.real {p'} / 2)) <
      p'' * (qh + (1 - qh) * (ν.real (Ioi p'') + ν.real {p''} / 2)) := by
  set A := qh + (1 - qh) * (ν.real (Ioi p') + ν.real {p'} / 2) with hAdef
  set D := (1 - qh) * (ν.real {p'} / 2) with hDdef
  have hD : 0 < D := mul_pos (by linarith) (by linarith)
  have hA : 0 ≤ A := add_nonneg hqh0 (mul_nonneg (by linarith)
    (add_nonneg measureReal_nonneg (div_nonneg measureReal_nonneg (by norm_num))))
  set δ := p' * D / (2 * (A + D))
  have hδ : 0 < δ := div_pos (mul_pos hp' hD) (by linarith)
  have hδp : δ < p' := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  refine ⟨p' - δ, by linarith, ?_⟩
  have hsub : ν.real (Ioi p') + ν.real {p'} ≤ ν.real (Ioi (p' - δ)) := by
    rw [← measureReal_union (Set.disjoint_left.2 fun x hx hx' => by
      simp only [mem_Ioi, mem_singleton_iff] at hx hx'
      linarith) (measurableSet_singleton p')]
    exact measureReal_mono (fun x hx => by
      rcases hx with hx | hx
      · exact mem_Ioi.2 (by simp only [mem_Ioi] at hx; linarith)
      · rw [mem_singleton_iff] at hx
        rw [hx]
        exact mem_Ioi.2 (by linarith))
  have hQ : A + D ≤ qh + (1 - qh) * (ν.real (Ioi (p' - δ)) + ν.real {p' - δ} / 2) := by
    have h2 : 0 ≤ ν.real {p' - δ} / 2 := div_nonneg measureReal_nonneg (by norm_num)
    have : A + D = qh + (1 - qh) * (ν.real (Ioi p') + ν.real {p'}) := by
      rw [hAdef, hDdef]
      ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hsub (by linarith : (0 : ℝ) ≤ 1 - qh),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - qh) h2]
  have key : p' * A < (p' - δ) * (A + D) := by
    have e : δ * (A + D) = p' * D / 2 := by
      simp only [δ]
      field_simp
    nlinarith
  calc p' * A < (p' - δ) * (A + D) := key
    _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by linarith)

end LS.SearchUnemployment
