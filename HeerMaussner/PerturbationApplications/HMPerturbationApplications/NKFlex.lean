/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import AKMMNominalFrictions.Environment

/-!
# The monopolistically competitive economy

HM, §4.6.1, pp. 187–199, and Appendix A.7, pp. 217–218. The final good is the CES aggregate
(4.38) of intermediate goods with markup parameter `θ_Y > 0`, i.e. elasticity
`ε = (1 + θ_Y)/θ_Y`; labour services are bundled in the same way (4.42) with `θ_L`.

* `nk_eps`, `eq_4_38`, `eq_4_40`: the book's exponents in terms of `ε`; the CES aggregate and the
  price index are Galí's `cesAgg` and `priceIndex` with `ε = (1 + θ)/θ`.
* `eq_4_39_41`: on the continuum `[0, 1]`, the demand (4.39) `Y(j) = (P(j)/P)^{−(1+θ)/θ}Y`
  produces `Y`, costs `PY` (zero profit, (4.41)) and is cost minimising (AKMM's `env_ces`); the
  same theorem with `θ_L` gives the labour demand (4.43) and wage index (4.44).
* `appx_7_foc`: Appendix A.7, the pointwise first-order condition
  `PY^{θ/(1+θ)}Y(j)^{−θ/(1+θ)} = P(j)` is equivalent to the demand function (4.39).
* `markup_optimal`, `eq_4_45`, `eq_4_52`: by Bernoulli's inequality the profit
  `(x − m)x^{−(1+θ)/θ}` is maximised at the markup price `x = (1 + θ)m`: the union's wage markup
  (4.45) and the producers' price markup (4.52).
* `eq_4_49_kappa`, `eq_4_50`, `nk_ac_eq_mc`, `eq_4_53`: common capital–labour ratio,
  aggregation, average cost equals marginal cost, and sector profits.
* `eq_4_60a`, `eq_4_60b`, `nk_labour_supply`: the household's first-order conditions for the
  utility (4.59) and the labour supply condition `W/P = L^νC`.
* `nk_resource`: budgets (4.54), (4.57) and profits (4.46), (4.53) give `Y = C + I + G`.
* `eq_4_61a`, `eq_4_61b`, `eq_4_61d`, `eq_4_61i`: the scaled system.
* `eq_4_62a`–`eq_4_62h`: the deterministic stationary equilibrium.
* `eq_4_62h_antitone`, `nk_mpk_strictMono`, `nk_mpl_strictAnti`, **correction** (p. 198): the
  capital–labour ratio is a strictly *decreasing* function of the price markup `θ_Y` (the book
  says increasing); the marginal product of capital increases, that of labour decreases (the
  book says both increase).
* `nk_neutrality`: the Taylor rule (4.61h) and the bond Euler equation (4.61j) are the only
  equations containing `R`, `π` and `ε_R`; for every real path and every path of interest-rate
  shocks they have a solution, so the shocks have no real effects (the neutrality of Figure 4.4).
  Stated for perfect-foresight paths.
-/

namespace HM.PerturbationApplications

open MeasureTheory

/-- HM, (4.38)–(4.40): with `ε = (1 + θ)/θ`, `ε > 1`, `(ε − 1)/ε = 1/(1 + θ)`, `1 − ε = −1/θ`,
`(1 − ε)⁻¹ = −θ`. -/
theorem nk_eps {θ : ℝ} (hθ : 0 < θ) :
    1 < (1 + θ) / θ ∧ ((1 + θ) / θ - 1) / ((1 + θ) / θ) = 1 / (1 + θ) ∧
      1 - (1 + θ) / θ = -(1 / θ) ∧ (1 - (1 + θ) / θ)⁻¹ = -θ := by
  have h1 : (1 : ℝ) + θ ≠ 0 := by linarith
  refine ⟨by rw [lt_div_iff₀ hθ]; linarith, by field_simp; ring, by field_simp; ring, ?_⟩
  rw [show 1 - (1 + θ) / θ = -(1 / θ) by field_simp; ring, inv_neg, one_div, inv_inv]

/-- **(4.38)** (HM, p. 188): the CES aggregate `(∫Y(j)^{1/(1+θ)})^{1+θ}` is Galí's `cesAgg` with
`ε = (1 + θ)/θ`. -/
theorem eq_4_38 {J : Type*} [MeasurableSpace J] (μ : Measure J) {θ : ℝ} (hθ : 0 < θ)
    (y : J → ℝ) :
    Gali.BasicNewKeynesianModel.CES.cesAgg μ ((1 + θ) / θ) y =
      (∫ j, y j ^ (1 / (1 + θ)) ∂μ) ^ (1 + θ) := by
  unfold Gali.BasicNewKeynesianModel.CES.cesAgg
  rw [(nk_eps hθ).2.1, one_div, inv_inv]

/-- **(4.40)** (HM, p. 189): the price index `(∫P(j)^{−1/θ})^{−θ}` is Galí's `priceIndex`. -/
theorem eq_4_40 {J : Type*} [MeasurableSpace J] (μ : Measure J) {θ : ℝ} (hθ : 0 < θ)
    (P : J → ℝ) :
    Gali.BasicNewKeynesianModel.CES.priceIndex μ ((1 + θ) / θ) P =
      (∫ j, P j ^ (-(1 / θ)) ∂μ) ^ (-θ) := by
  unfold Gali.BasicNewKeynesianModel.CES.priceIndex
  rw [(nk_eps hθ).2.2.1, (nk_eps hθ).2.2.2.symm, (nk_eps hθ).2.2.1]

/-- **(4.39)–(4.41)** (HM, p. 189 and Appendix A.7): on `[0, 1]`, with positive prices, every
bundle costs at least `PY` (`Y` its CES aggregate), it costs exactly `PY` iff it is the demand
(4.39) almost everywhere, the demand schedule produces `Y`, and it costs `PY`: the final-good
producer earns no profit (4.41). (AKMM's `env_ces` with `ε = (1 + θ)/θ`; with `θ_L` this is
(4.43)–(4.44).) -/
theorem eq_4_39_41 {θ : ℝ} (hθ : 0 < θ) {Pj : ℝ → ℝ} (hP : ∀ j, 0 < Pj j)
    (hPi : IntegrableOn (fun j => Pj j ^ (1 - (1 + θ) / θ)) (Set.Icc 0 1)) {y : ℝ → ℝ}
    (hy : ∀ j, 0 ≤ y j) (hPy : IntegrableOn (fun j => Pj j * y j) (Set.Icc 0 1)) :
    let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
    Gali.BasicNewKeynesianModel.CES.priceIndex μ ((1 + θ) / θ) Pj *
        Gali.BasicNewKeynesianModel.CES.cesAgg μ ((1 + θ) / θ) y ≤ ∫ j in Set.Icc 0 1, Pj j * y j ∧
      (∀ Y : ℝ, 0 ≤ Y → Gali.BasicNewKeynesianModel.CES.cesAgg μ ((1 + θ) / θ)
        (Gali.BasicNewKeynesianModel.CES.demand μ ((1 + θ) / θ) Pj Y) = Y) ∧
      ∀ Y : ℝ, ∫ j in Set.Icc 0 1,
        Pj j * Gali.BasicNewKeynesianModel.CES.demand μ ((1 + θ) / θ) Pj Y j =
          Gali.BasicNewKeynesianModel.CES.priceIndex μ ((1 + θ) / θ) Pj * Y := by
  obtain ⟨h1, -, h3, h4⟩ := AKMM.NominalFrictions.env_ces (nk_eps hθ).1 hP hPi hy hPy
  exact ⟨h1, h3, h4⟩

/-- Appendix A.7 (HM, p. 217): the bracket of the variational first-order condition vanishes,
`PY^{θ/(1+θ)}Y(j)^{−θ/(1+θ)} = P(j)`, iff `Y(j) = (P(j)/P)^{−(1+θ)/θ}Y` (4.39). (The book writes
`θ_N` for `θ_Y` here.) -/
theorem appx_7_foc {θ P Pj Y Yj : ℝ} (hθ : 0 < θ) (hP : 0 < P) (hPj : 0 < Pj) (hY : 0 < Y)
    (hYj : 0 < Yj) :
    P * Y ^ (θ / (1 + θ)) * Yj ^ (-(θ / (1 + θ))) = Pj ↔
      Yj = (Pj / P) ^ (-((1 + θ) / θ)) * Y := by
  have h1 : (1 : ℝ) + θ ≠ 0 := by linarith
  have hθ' := hθ.ne'
  have hr : P * Y ^ (θ / (1 + θ)) * Yj ^ (-(θ / (1 + θ))) = P * (Yj / Y) ^ (-(θ / (1 + θ))) := by
    rw [Real.div_rpow hYj.le hY.le, Real.rpow_neg hY.le, div_inv_eq_mul]; ring
  rw [hr]
  constructor
  · intro h
    have hq : (Yj / Y) ^ (-(θ / (1 + θ))) = Pj / P := by
      rw [← h]; field_simp
    have : Yj / Y = (Pj / P) ^ (-((1 + θ) / θ)) := by
      rw [← hq, ← Real.rpow_mul (div_pos hYj hY).le,
        show -(θ / (1 + θ)) * -((1 + θ) / θ) = 1 by field_simp, Real.rpow_one]
    rw [← this]; field_simp
  · intro h
    have : Yj / Y = (Pj / P) ^ (-((1 + θ) / θ)) := by rw [h]; field_simp
    rw [this, ← Real.rpow_mul (div_pos hPj hP).le,
      show -((1 + θ) / θ) * -(θ / (1 + θ)) = 1 by field_simp, Real.rpow_one]
    field_simp

/-- The markup lemma behind (4.45) and (4.52): for `θ > 0`, `m > 0`, the profit
`(x − m)x^{−(1+θ)/θ}` over prices `x > 0` is maximised at `x = (1 + θ)m` (Bernoulli's inequality
`s^ε ≥ 1 + ε(s − 1)` for `ε = (1 + θ)/θ ≥ 1`). -/
theorem markup_optimal {θ m x : ℝ} (hθ : 0 < θ) (hm : 0 < m) (hx : 0 < x) :
    (x - m) * x ^ (-((1 + θ) / θ)) ≤ ((1 + θ) * m - m) * ((1 + θ) * m) ^ (-((1 + θ) / θ)) := by
  set ε := (1 + θ) / θ with hε
  set xs := (1 + θ) * m with hxs
  have hxs0 : 0 < xs := by positivity
  set s := x / xs with hs
  have hs0 : 0 < s := div_pos hx hxs0
  have hxeq : x = s * xs := by rw [hs]; field_simp
  have hε1 : 1 ≤ ε := (nk_eps hθ).1.le
  have hbern := one_add_mul_self_le_rpow_one_add (s := s - 1) (by linarith) hε1
  rw [add_sub_cancel] at hbern
  have hpow : x ^ (-ε) = s ^ (-ε) * xs ^ (-ε) := by
    rw [hxeq, Real.mul_rpow hs0.le hxs0.le]
  rw [hpow]
  have hxsp : 0 < xs ^ (-ε) := Real.rpow_pos_of_pos hxs0 _
  have hsp : 0 < s ^ ε := Real.rpow_pos_of_pos hs0 _
  have hsn : s ^ (-ε) = (s ^ ε)⁻¹ := Real.rpow_neg hs0.le ε
  rw [hsn]
  have key : (x - m) * (s ^ ε)⁻¹ ≤ xs - m := by
    rw [mul_inv_le_iff₀ hsp]
    -- x − m = m((1 + θ)s − 1) ≤ θm s^ε  ⟺  1 + ε(s − 1) ≤ s^ε
    have e1 : x - m = m * ((1 + θ) * s - 1) := by rw [hxeq, hxs]; ring
    have e2 : xs - m = θ * m := by rw [hxs]; ring
    have e3 : (1 + θ) * s - 1 = θ * (1 + ε * (s - 1)) := by rw [hε]; field_simp; ring
    rw [e1, e2, e3]
    have := mul_le_mul_of_nonneg_left hbern (mul_nonneg hm.le hθ.le)
    nlinarith [this]
  calc (x - m) * ((s ^ ε)⁻¹ * xs ^ (-ε)) = ((x - m) * (s ^ ε)⁻¹) * xs ^ (-ε) := by ring
    _ ≤ (xs - m) * xs ^ (-ε) := mul_le_mul_of_nonneg_right key hxsp.le

/-- **(4.45)** (HM, p. 190): the union's profit `(W(h) − W)(W(h)/W̃)^{−(1+θ_L)/θ_L}L̃` is
maximised by the wage markup `W(h) = (1 + θ_L)W`. -/
theorem eq_4_45 {θL W Wt Lt Wh : ℝ} (hθ : 0 < θL) (hW : 0 < W) (hWt : 0 < Wt) (hLt : 0 ≤ Lt)
    (hWh : 0 < Wh) :
    (Wh - W) * (Wh / Wt) ^ (-((1 + θL) / θL)) * Lt ≤
      ((1 + θL) * W - W) * ((1 + θL) * W / Wt) ^ (-((1 + θL) / θL)) * Lt := by
  rw [Real.div_rpow hWh.le hWt.le, Real.div_rpow (by positivity) hWt.le]
  have h := markup_optimal hθ hW hWh
  have hc : 0 ≤ (Wt ^ (-((1 + θL) / θL)))⁻¹ * Lt :=
    mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hWt.le _)) hLt
  calc (Wh - W) * (Wh ^ (-((1 + θL) / θL)) / Wt ^ (-((1 + θL) / θL))) * Lt =
      ((Wh - W) * Wh ^ (-((1 + θL) / θL))) * ((Wt ^ (-((1 + θL) / θL)))⁻¹ * Lt) := by ring
    _ ≤ (((1 + θL) * W - W) * ((1 + θL) * W) ^ (-((1 + θL) / θL))) *
        ((Wt ^ (-((1 + θL) / θL)))⁻¹ * Lt) := mul_le_mul_of_nonneg_right h hc
    _ = _ := by ring

/-- **(4.52)** (HM, p. 192): substituting the demand (4.39) into the profit (4.51), the variable
part `(p − mc)p^{−(1+θ_Y)/θ_Y}Y` is maximised by the relative price `p = (1 + θ_Y)mc`. -/
theorem eq_4_52 {θY mc Y p : ℝ} (hθ : 0 < θY) (hmc : 0 < mc) (hY : 0 ≤ Y) (hp : 0 < p) :
    (p - mc) * p ^ (-((1 + θY) / θY)) * Y ≤
      ((1 + θY) * mc - mc) * ((1 + θY) * mc) ^ (-((1 + θY) / θY)) * Y :=
  mul_le_mul_of_nonneg_right (markup_optimal hθ hmc hp) hY

/-- HM, (4.49), p. 191: dividing the cost-minimising conditions, every producer chooses the
capital–labour ratio `κ = K(j)/(AL̃(j)) = (w̃/r)·α/(1 − α)`. -/
theorem eq_4_49_kappa {mc Z α κ wt r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ)
    (hmc : 0 < mc) (hZ : 0 < Z) (ha : wt = mc * (1 - α) * Z * κ ^ α)
    (hb : r = mc * α * Z * κ ^ (α - 1)) : κ = wt / r * (α / (1 - α)) := by
  have h1 : (1 : ℝ) - α ≠ 0 := by linarith
  rw [ha, hb, Real.rpow_sub_one hκ.ne']
  have : 0 < κ ^ α := Real.rpow_pos_of_pos hκ α
  field_simp

/-- **(4.50)** (HM, p. 191): with the common ratio `κ = K/(AL̃)`, aggregate output of the
intermediate sector is `AZκ^αL̃ − AF = ZK^α(AL̃)^{1−α} − AF`. -/
theorem eq_4_50 {Z κ A Lt F α : ℝ} (hκ : 0 < κ) (hA : 0 < A) (hL : 0 < Lt) :
    A * Z * κ ^ α * Lt - A * F = Z * (κ * (A * Lt)) ^ α * (A * Lt) ^ (1 - α) - A * F := by
  rw [Real.mul_rpow hκ.le (mul_pos hA hL).le]
  have h : (A * Lt) ^ α * (A * Lt) ^ (1 - α) = A * Lt := by
    rw [← Real.rpow_add (mul_pos hA hL), add_sub_cancel, Real.rpow_one]
  linear_combination (-(Z * κ ^ α)) * h

/-- HM, (4.50), p. 191, the integral form: `∫(AL̃(j))Zκ^α dj − AF = AZκ^α∫L̃(j)dj − AF`. -/
theorem eq_4_50_integral {Z κ A F α : ℝ} (L : ℝ → ℝ) (hL : IntegrableOn L (Set.Icc (0 : ℝ) 1)) :
    ∫ j in Set.Icc (0 : ℝ) 1, (A * L j * Z * κ ^ α - A * F) =
      A * Z * κ ^ α * (∫ j in Set.Icc (0 : ℝ) 1, L j) - A * F := by
  have h1 : IntegrableOn (fun j => A * L j * Z * κ ^ α) (Set.Icc (0 : ℝ) 1) :=
    ((hL.const_mul A).mul_const Z).mul_const _
  rw [integral_sub h1 (integrable_const _), integral_const, integral_mul_const,
    integral_mul_const, integral_const_mul]
  simp only [measureReal_restrict_apply_univ, Real.volume_real_Icc, sub_zero,
    max_eq_left zero_le_one, smul_eq_mul, one_mul]
  ring

/-- HM, p. 191: with output `Y(j) + F = ZK(j)^α(AL(j))^{1−α}` and the cost-minimising conditions
(4.49), average cost `(w̃AL + rK)/(Y + F)` equals marginal cost. -/
theorem nk_ac_eq_mc {mc Z α K AL wt r : ℝ} (hK : 0 < K) (hAL : 0 < AL) (hZ : 0 < Z)
    (ha : wt = mc * (1 - α) * Z * K ^ α * AL ^ (-α))
    (hb : r = mc * α * Z * K ^ (α - 1) * AL ^ (1 - α)) :
    (wt * AL + r * K) / (Z * K ^ α * AL ^ (1 - α)) = mc := by
  have hY : 0 < Z * K ^ α * AL ^ (1 - α) := by positivity
  rw [div_eq_iff hY.ne', ha, hb]
  have e1 : AL ^ (-α) * AL = AL ^ (1 - α) := by
    rw [show 1 - α = -α + 1 by ring, Real.rpow_add_one hAL.ne']
  have e2 : K ^ (α - 1) * K = K ^ α := by
    rw [Real.rpow_sub_one hK.ne']; field_simp
  linear_combination (mc * (1 - α) * Z * K ^ α) * e1 + (mc * α * Z * AL ^ (1 - α)) * e2

/-- **(4.53)** (HM, p. 192): in the symmetric equilibrium (`P(j) = P`) the profits of the
intermediate sector are `D^Y = Y − mc·ZK^α(AL̃)^{1−α}`, since `w̃AL̃ + rK = mc·ZK^α(AL̃)^{1−α}`. -/
theorem eq_4_53 {Y mc Z α K AL wt r : ℝ} (hK : 0 < K) (hAL : 0 < AL) (hZ : 0 < Z)
    (ha : wt = mc * (1 - α) * Z * K ^ α * AL ^ (-α))
    (hb : r = mc * α * Z * K ^ (α - 1) * AL ^ (1 - α)) :
    Y - (wt * AL + r * K) = Y - mc * (Z * K ^ α * AL ^ (1 - α)) := by
  have hY : 0 < Z * K ^ α * AL ^ (1 - α) := by positivity
  have := nk_ac_eq_mc hK hAL hZ ha hb
  rw [div_eq_iff hY.ne'] at this
  rw [this]

/-- The household's period utility (4.59), `C^{1−η}exp((η − 1)L^{1+ν}/(1 + ν))/(1 − η)`. -/
noncomputable def nkU (η ν C L : ℝ) : ℝ :=
  C ^ (1 - η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) / (1 - η)

/-- **(4.60a)** (HM, p. 194): `Λ = ∂u/∂C = C^{−η}exp((η − 1)L^{1+ν}/(1 + ν))`. -/
theorem eq_4_60a {η ν C L : ℝ} (hη : η ≠ 1) (hC : 0 < C) :
    HasDerivAt (fun x => nkU η ν x L) (C ^ (-η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)))
      C := by
  have h1 : (1 : ℝ) - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hC.ne')).mul_const
    (Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)))).div_const (1 - η)
  convert this using 1
  · rfl
  · rw [show 1 - η - 1 = -η by ring]; field_simp

/-- **(4.60b)** (HM, p. 194): `∂u/∂L = −C^{1−η}exp((η − 1)L^{1+ν}/(1 + ν))L^ν` (for `L > 0`). -/
theorem eq_4_60b {η ν C L : ℝ} (hη : η ≠ 1) (hν : -1 < ν) (hL : 0 < L) :
    HasDerivAt (fun l => nkU η ν C l)
      (-(C ^ (1 - η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) * L ^ ν)) L := by
  have h1 : (1 : ℝ) - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have h2 : (1 : ℝ) + ν ≠ 0 := by linarith
  have hp := ((Real.hasDerivAt_rpow_const (p := 1 + ν) (Or.inl hL.ne')).const_mul
    (η - 1)).div_const (1 + ν)
  have := ((hp.exp).const_mul (C ^ (1 - η))).div_const (1 - η)
  convert this using 1
  · funext l; unfold nkU; ring
  · rw [show 1 + ν - 1 = ν by ring]
    field_simp
    ring

/-- HM, p. 194: (4.60a) and (4.60b) combine into the labour supply condition `W/P = L^νC`. -/
theorem nk_labour_supply {η ν C L Λ w : ℝ} (hC : 0 < C)
    (ha : Λ = C ^ (-η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)))
    (hb : 0 = -(C ^ (1 - η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) * L ^ ν) + Λ * w) :
    w = L ^ ν * C := by
  have hE : 0 < Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) := Real.exp_pos _
  have hc1 : C ^ (1 - η) = C * C ^ (-η) := by
    rw [show 1 - η = 1 + -η by ring, Real.rpow_add hC, Real.rpow_one]
  have hCη : 0 < C ^ (-η) := Real.rpow_pos_of_pos hC _
  rw [ha, hc1] at hb
  have : C ^ (-η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) * (w - L ^ ν * C) = 0 := by
    linear_combination -hb
  have := (mul_eq_zero.mp this).resolve_left (by positivity)
  linarith

/-- HM, p. 195: inserting the union's profit (4.46), the intermediate sector's profit
`D^Y = Y − (W̃/P)L̃ − rK` and the government budget (4.54) into the household's budget (4.57)
(with equality) gives the resource constraint `Y = C + I + G` (with `L = L̃`). -/
theorem nk_resource {C I G Y w wt L rK DL DY Bn B R T P : ℝ}
    (hDL : DL = wt * L - w * L) (hDY : DY = Y - wt * L - rK)
    (hgov : (Bn - B) / P = G + (R - 1) * B / P - T)
    (hhh : C + I + (Bn - B) / P = w * L + DL + rK + DY + (R - 1) * B / P - T) :
    Y = C + I + G := by
  rw [hgov, hDL, hDY] at hhh
  linarith

/-- **(4.61a)** (HM, p. 195): with `C = Ac` and `λ = A^ηΛ`, (4.60a) becomes
`λ = c^{−η}exp((η − 1)L^{1+ν}/(1 + ν))`. -/
theorem eq_4_61a {η ν A c L : ℝ} (hA : 0 < A) (hc : 0 < c) :
    A ^ η * ((A * c) ^ (-η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν))) =
      c ^ (-η) * Real.exp ((η - 1) * L ^ (1 + ν) / (1 + ν)) := by
  rw [Real.mul_rpow hA.le hc.le, Real.rpow_neg hA.le]
  have : 0 < A ^ η := Real.rpow_pos_of_pos hA η
  field_simp

/-- **(4.61b)** (HM, p. 195): with `w = W/(AP)`, `C = Ac`, `W/P = L^νC` becomes `w = cL^ν`. -/
theorem eq_4_61b {A c L ν WP : ℝ} (hA : 0 < A) (h : WP = L ^ ν * (A * c)) :
    WP / A = c * L ^ ν := by
  rw [h]; field_simp

/-- **(4.61d)** (HM, p. 195): with `W̃ = (1 + θ_L)W`, `mc = 1/(1 + θ_Y)`, `K = Ak` and `L̃ = L`,
(4.49a) becomes `(1 + θ_L)w = (1 − α)/(1 + θ_Y)·Zk^αL^{−α}`. -/
theorem eq_4_61d {θL θY α Z A k L w : ℝ} (hA : 0 < A) (hk : 0 < k) (hL : 0 < L)
    (h : (1 + θL) * w = 1 / (1 + θY) * (1 - α) * Z * (A * k) ^ α * (A * L) ^ (-α)) :
    (1 + θL) * w = (1 - α) / (1 + θY) * Z * k ^ α * L ^ (-α) := by
  rw [h, Real.mul_rpow hA.le hk.le, Real.mul_rpow hA.le hL.le, Real.rpow_neg hA.le,
    Real.rpow_neg hL.le]
  have : 0 < A ^ α := Real.rpow_pos_of_pos hA α
  field_simp

/-- **(4.61i)** (HM, p. 195): with `λ_t = A_t^ηΛ_t` and `A_{t+1} = aA_t`, the Euler equation
`Λ_t = βΛ_{t+1}(1 − δ + r_{t+1})` becomes `λ_t = βa^{−η}λ_{t+1}(1 − δ + r_{t+1})` (for realised
paths). -/
theorem eq_4_61i {β δ r a A η Λ0 Λ1 : ℝ} (ha : 0 < a) (hA : 0 < A)
    (h : Λ0 = β * Λ1 * (1 - δ + r)) :
    A ^ η * Λ0 = β * a ^ (-η) * ((a * A) ^ η * Λ1) * (1 - δ + r) := by
  rw [h, Real.mul_rpow ha.le hA.le, Real.rpow_neg ha.le]
  have : 0 < a ^ η := Real.rpow_pos_of_pos ha η
  field_simp

/-- **(4.62a)–(4.62b)** (HM, p. 196): zero profits in the intermediate sector,
`F = (1 − mc)k^αL^{1−α}`, make output `y = k^αL^{1−α} − F = mc·k^αL^{1−α}`. -/
theorem eq_4_62ab {mc kL F y : ℝ} (hF : F = (1 - mc) * kL) (hy : y = kL - F) : y = mc * kL := by
  rw [hy, hF]; ring

/-- **(4.62c)** (HM, p. 196): with `y = mc·k^αL^{1−α}`, (4.61e) `r = α·mc·k^{α−1}L^{1−α}` gives
`r = αy/k`. -/
theorem eq_4_62c {mc α k L y r : ℝ} (hk : 0 < k) (hy : y = mc * (k ^ α * L ^ (1 - α)))
    (hr : r = α * mc * k ^ (α - 1) * L ^ (1 - α)) : r = α * (y / k) := by
  rw [hr, hy, Real.rpow_sub_one hk.ne']
  field_simp

/-- **(4.62d)** (HM, p. 197): the stationary Euler equation `1 = βa^{−η}(1 − δ + αy/k)` gives
`y/k = (a^η − β(1 − δ))/(αβ)`. -/
theorem eq_4_62d {β a η δ α yk : ℝ} (hβ : 0 < β) (ha : 0 < a) (hα : 0 < α)
    (h : 1 = β * a ^ (-η) * (1 - δ + α * yk)) : yk = (a ^ η - β * (1 - δ)) / (α * β) := by
  rw [Real.rpow_neg ha.le] at h
  have : 0 < a ^ η := Real.rpow_pos_of_pos ha η
  field_simp at h
  rw [eq_div_iff (by positivity)]
  linarith

/-- **(4.62e)–(4.62f)** (HM, p. 197): `ak = (1 − δ)k + i` gives `i/k = a − 1 + δ`, and
`y = c + i + γy` gives `c/k = (1 − γ)y/k − i/k`. -/
theorem eq_4_62ef {a δ γ k y c i : ℝ} (hk : k ≠ 0) (hg : a * k = (1 - δ) * k + i)
    (hf : y = c + i + γ * y) : i / k = a - 1 + δ ∧ c / k = (1 - γ) * (y / k) - i / k := by
  constructor
  · rw [div_eq_iff hk]; linarith
  · field_simp; linarith

/-- **(4.62g)** (HM, p. 197): combining (4.61b), (4.61d) and (4.62b),
`(1 + θ_L)cL^ν = (1 − α)y/L`, so `L = [(y/k)/(c/k)·(1 − α)/(1 + θ_L)]^{1/(1+ν)}`. -/
theorem eq_4_62g {θL α ν c y k L : ℝ} (hθ : 0 < θL) (hc : 0 < c) (hk : 0 < k) (hL : 0 < L)
    (hν : 0 ≤ ν) (h : (1 + θL) * (c * L ^ ν) = (1 - α) * y / L) :
    L = ((y / k) / (c / k) * ((1 - α) / (1 + θL))) ^ (1 / (1 + ν)) := by
  have h1 : 0 < 1 + θL := by linarith
  have hLp : L ^ (1 + ν) = (y / k) / (c / k) * ((1 - α) / (1 + θL)) := by
    rw [Real.rpow_add hL, Real.rpow_one]
    field_simp
    field_simp at h
    linarith
  rw [← hLp, ← Real.rpow_mul hL.le, mul_one_div_cancel (by linarith), Real.rpow_one]

/-- **(4.62h)** (HM, p. 197): `y/k = mc·(k/L)^{α−1}` gives `k/L = ((y/k)/mc)^{1/(α−1)}`. -/
theorem eq_4_62h {mc α k L : ℝ} (hα : α < 1) (hmc : 0 < mc) (hk : 0 < k) (hL : 0 < L) :
    k / L = ((mc * (k / L) ^ (α - 1)) / mc) ^ (1 / (α - 1)) := by
  rw [mul_div_cancel_left₀ _ hmc.ne', ← Real.rpow_mul (div_pos hk hL).le,
    mul_one_div_cancel (by linarith), Real.rpow_one]

/-- HM, p. 198, **correction**: with `y/k` independent of `θ_Y` (4.62d) and `mc = 1/(1 + θ_Y)`,
the capital–labour ratio `k/L = ((y/k)(1 + θ_Y))^{1/(α−1)}` is a strictly *decreasing* function
of the price markup (the book: "an increasing function"). -/
theorem eq_4_62h_antitone {α yk : ℝ} (hα : α < 1) (hyk : 0 < yk) :
    StrictAntiOn (fun θY : ℝ => (yk * (1 + θY)) ^ (1 / (α - 1))) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  exact Real.rpow_lt_rpow_of_neg (by positivity) (by nlinarith)
    (div_neg_of_pos_of_neg one_pos (by linarith))

/-- HM, p. 198, **correction**: the marginal product of capital at the steady state,
`α(k/L)^{α−1} = α(y/k)(1 + θ_Y)`, is strictly increasing in `θ_Y`. -/
theorem nk_mpk_strictMono {α yk : ℝ} (hα0 : 0 < α) (hα : α < 1) (hyk : 0 < yk) :
    StrictMonoOn (fun θY : ℝ => α * ((yk * (1 + θY)) ^ (1 / (α - 1))) ^ (α - 1))
      (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  have h1 : (α - 1) ≠ 0 := by linarith
  simp only
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1, Real.rpow_one,
    ← Real.rpow_mul (by positivity), one_div_mul_cancel h1, Real.rpow_one]
  nlinarith [mul_pos (mul_pos hα0 hyk) (sub_pos.mpr hxy)]

/-- HM, p. 198, **correction**: the marginal product of labour at the steady state,
`(1 − α)(k/L)^α`, is strictly *decreasing* in `θ_Y` (the book: increasing). -/
theorem nk_mpl_strictAnti {α yk : ℝ} (hα0 : 0 < α) (hα : α < 1) (hyk : 0 < yk) :
    StrictAntiOn (fun θY : ℝ => (1 - α) * ((yk * (1 + θY)) ^ (1 / (α - 1))) ^ α)
      (Set.Ici 0) := by
  intro x hx y hy hxy
  have hk := eq_4_62h_antitone hα hyk hx hy hxy
  simp only [Set.mem_Ici] at hx hy
  simp only at hk ⊢
  have hb : 0 < yk * (1 + y) := mul_pos hyk (by linarith)
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (Real.rpow_pos_of_pos hb _).le hk hα0)
    (by linarith)

/-- HM, p. 199, **neutrality of interest-rate shocks** (Figure 4.4): in (4.61) only the Taylor rule
(4.61h) and the bond Euler equation (4.61j) contain `R`, `π` and `ε_R`. For every real path
(`λ_t > 0`, `y_t > 0`) and every path of shocks `ε_R`, and from any initial `R₀, π₀ > 0`, these
two equations have a solution `(R_t, π_t)` (perfect foresight). Hence the real allocation is the
same for every path of interest-rate shocks. -/
theorem nk_neutrality {R0 π0 Rbar πbar ybar β a η ϑ1 ϑ2 ϑ3 : ℝ} (hR0 : 0 < R0) (hπ0 : 0 < π0)
    (hRbar : 0 < Rbar) (hπbar : 0 < πbar) (hybar : 0 < ybar) (hβ : 0 < β) (ha : 0 < a)
    (lam y εR : ℕ → ℝ) (hlam : ∀ t, 0 < lam t) (hy : ∀ t, 0 < y t) :
    ∃ R π : ℕ → ℝ, R 0 = R0 ∧ π 0 = π0 ∧ ∀ t,
      R (t + 1) = Rbar ^ (1 - ϑ1) * R t ^ ϑ1 * (π t / πbar) ^ (ϑ2 * (1 - ϑ1)) *
        (y t / ybar) ^ (ϑ3 * (1 - ϑ1)) * Real.exp (εR t) ∧
      lam t = β * a ^ (-η) * lam (t + 1) * R (t + 1) / π (t + 1) := by
  let step : ℕ → ℝ × ℝ → ℝ × ℝ := fun t x =>
    (Rbar ^ (1 - ϑ1) * x.1 ^ ϑ1 * (x.2 / πbar) ^ (ϑ2 * (1 - ϑ1)) *
      (y t / ybar) ^ (ϑ3 * (1 - ϑ1)) * Real.exp (εR t),
     β * a ^ (-η) * lam (t + 1) * (Rbar ^ (1 - ϑ1) * x.1 ^ ϑ1 *
      (x.2 / πbar) ^ (ϑ2 * (1 - ϑ1)) * (y t / ybar) ^ (ϑ3 * (1 - ϑ1)) * Real.exp (εR t)) /
        lam t)
  let seq : ℕ → ℝ × ℝ := fun t => Nat.rec (R0, π0) (fun t x => step t x) t
  have hs : ∀ t, seq (t + 1) = step t (seq t) := fun t => rfl
  have hpos : ∀ t, 0 < (seq t).1 ∧ 0 < (seq t).2 := by
    intro t
    induction t with
    | zero => exact ⟨hR0, hπ0⟩
    | succ t ih =>
      rw [hs t]
      have h1 := ih.1
      have h2 := ih.2
      have h3 := hy t
      have h4 := hlam t
      have h5 := hlam (t + 1)
      dsimp only [step]
      constructor <;> positivity
  refine ⟨fun t => (seq t).1, fun t => (seq t).2, rfl, rfl, fun t => ⟨rfl, ?_⟩⟩
  have hR := (hpos (t + 1)).1
  have hl := hlam t
  have hl1 := hlam (t + 1)
  simp only
  rw [hs t] at hR ⊢
  dsimp only [step] at hR ⊢
  have ha' : 0 < a ^ (-η) := Real.rpow_pos_of_pos ha _
  have h1 := (hpos t).1
  have h2 := (hpos t).2
  have h3 := hy t
  field_simp

end HM.PerturbationApplications
