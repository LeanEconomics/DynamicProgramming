/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSEconomicGrowth.UzawaLucas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
# Research and monopolistic competition: Romer (1987)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §15.6 (pp. 643–648):
`C_t + ∫₀^{A_{t+1}}Z_{t+1}(i)di + (A_{t+1} − A_t)κ = L^{1−α}∫₀^{A_t}Z_t(i)^αdi` (15.6.1).

* **Symmetric allocations** (15.6.2) (`eq_15_6_2`); marginal products (15.6.3)–(15.6.4)
  (`eq_15_6_3_4`).
* **The monopolist** (15.6.5)–(15.6.8): the demand elasticity is `−(1 − α)⁻¹` and the markup rule
  (15.6.6) gives the price `(1 + R)/α` (`eq_15_6_6`); the profit-maximising quantity is
  `Z_m = (α²/(1 + R))^{1/(1−α)}L` (`eq_15_6_7`, a global maximum, from `rm_max`), and the profit
  is `Ω_m(R) = (1 − α)α^{1/(1−α)}(α/(1 + R))^{α/(1−α)}L` (`eq_15_6_8`).
* **Free entry** (15.6.9)–(15.6.10) (`eq_15_6_9`, `eq_15_6_10`), footnote 7 (`fn_7`); `Ω_m` is
  positive, strictly
  decreasing and convex (`rm_omega_props`); `Rκ = Ω_m(R)` has a unique root `R_m > 0`
  (`rm_unique_rate`); positive scale effects (`rm_scale_effect`); growth (15.6.11) and the range of
  inputs growing with consumption (`eq_15_6_11`, `rm_variety_consumption_same_rate`).
* **The planner** (15.6.12)–(15.6.14): the per-input optimum `Z_s` (`eq_15_6_12`); the first-order
  condition (15.6.13) is equivalent to (15.6.14) (`eq_15_6_13_14`); the balanced path is
  catching-up optimal among symmetric allocations, in the variables `(A_t, M_t = A_tZ_t)`
  where the technology `L^{1−α}A^{1−α}M^α` is jointly concave (`rm_planner_optimal`).
* **Comparison**: (15.6.15) (`eq_15_6_15`), `R_s > R_m` (`rm_rs_gt_rm`), and (15.6.16) with
  `Z_m < Z_s` (`eq_15_6_16`).

Departure: the planner is optimised over symmetric allocations `Z_t(i) = Z_t`, the reduction the
book makes in its first step (justified pointwise by `eq_15_6_12`).
-/

namespace LS.EconomicGrowth

open Filter Topology

/-- LS, (15.6.2), p. 643: with `Z_t(i) = Z_t` on `[0, A_t]`, `∫₀^{A}Z di = AZ` and
`L^{1−α}∫₀^{A}Z^α di = L^{1−α}AZ^α`. -/
theorem eq_15_6_2 (A Z L α : ℝ) :
    (∫ _ in (0 : ℝ)..A, Z) = A * Z ∧
      L ^ (1 - α) * (∫ _ in (0 : ℝ)..A, Z ^ α) = L ^ (1 - α) * A * Z ^ α := by
  refine ⟨by simp, ?_⟩
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- LS, (15.6.3)–(15.6.4), p. 644: the wage is the derivative of `L^{1−α}S` in `L`,
`(1 − α)L^{−α}S`, and the price of input `i` is the derivative of `L^{1−α}Z^α` in `Z`,
`αL^{1−α}Z^{α−1}`. -/
theorem eq_15_6_3_4 {α L Z S : ℝ} (hL : 0 < L) (hZ : 0 < Z) :
    HasDerivAt (fun L => L ^ (1 - α) * S) ((1 - α) * L ^ (-α) * S) L ∧
      HasDerivAt (fun Z => L ^ (1 - α) * Z ^ α) (α * L ^ (1 - α) * Z ^ (α - 1)) Z := by
  refine ⟨?_, ?_⟩
  · have := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hL.ne')).mul_const S
    rw [show 1 - α - 1 = -α by ring] at this
    exact this
  · have := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hZ.ne')).const_mul (L ^ (1 - α))
    convert this using 1
    ring

/-- `(c^{1/(1−α)})^{α−1} = c⁻¹` for `c > 0`, `α ≠ 1`. -/
theorem rm_root_pow {α c : ℝ} (hα : α ≠ 1) (hc : 0 < c) :
    (c ^ (1 / (1 - α))) ^ (α - 1) = c⁻¹ := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα)
  rw [← Real.rpow_mul hc.le, show 1 / (1 - α) * (α - 1) = -1 by field_simp; ring,
    Real.rpow_neg_one]

/-- **The per-input maximisation** behind (15.6.7b) and (15.6.12): for `a, b > 0` and
`0 < α < 1`, `Z* = (αa/b)^{1/(1−α)}` satisfies `αaZ*^{α−1} = b` and maximises `aZ^α − bZ` over
`Z ≥ 0`. -/
theorem rm_max {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) (hb : 0 < b) :
    α * a * ((α * a / b) ^ (1 / (1 - α))) ^ (α - 1) = b ∧
      ∀ Z, 0 ≤ Z → a * Z ^ α - b * Z ≤
        a * ((α * a / b) ^ (1 / (1 - α))) ^ α - b * (α * a / b) ^ (1 / (1 - α)) := by
  have hc : 0 < α * a / b := by positivity
  have hfoc : α * a * ((α * a / b) ^ (1 / (1 - α))) ^ (α - 1) = b := by
    rw [rm_root_pow hα1.ne hc]; field_simp
  refine ⟨hfoc, fun Z hZ => ?_⟩
  set Zs := (α * a / b) ^ (1 / (1 - α))
  have hZs : 0 < Zs := Real.rpow_pos_of_pos hc _
  have ht := DPExtensions.EulerTransversality.concave_tangent
    (Real.strictConcaveOn_rpow hα0 hα1).concaveOn (Set.mem_Ici.2 hZs.le) (Set.mem_Ici.2 hZ)
    (Real.hasDerivAt_rpow_const (p := α) (Or.inl hZs.ne'))
  have := mul_le_mul_of_nonneg_left ht ha.le
  nlinarith

/-- `(c·L^{1−α})^{1/(1−α)} = c^{1/(1−α)}L`. -/
theorem rm_root_scale {α c L : ℝ} (hα : α < 1) (hc : 0 ≤ c) (hL : 0 < L) :
    (c * L ^ (1 - α)) ^ (1 / (1 - α)) = c ^ (1 / (1 - α)) * L := by
  rw [Real.mul_rpow hc (Real.rpow_nonneg hL.le _), one_div,
    Real.rpow_rpow_inv hL.le (by linarith)]

/-- `(c^{1/(1−α)}L)^αL^{1−α} = c^{α/(1−α)}L`. -/
theorem rm_output_scale {α c L : ℝ} (hc : 0 ≤ c) (hL : 0 < L) :
    (c ^ (1 / (1 - α)) * L) ^ α * L ^ (1 - α) = c ^ (α / (1 - α)) * L := by
  rw [Real.mul_rpow (Real.rpow_nonneg hc _) hL.le, ← Real.rpow_mul hc, mul_assoc,
    ← Real.rpow_add hL, show α + (1 - α) = 1 by ring, Real.rpow_one, one_div_mul_eq_div]

/-- LS, (15.6.6), p. 644: the inverse demand `p(Z) = αL^{1−α}Z^{α−1}` (15.6.4) has elasticity
`ε = (p′Z/p)⁻¹ = −(1 − α)⁻¹`, and the markup rule `p = (1 + R)/(1 + ε⁻¹)` gives
`p = (1 + R)/α`. -/
theorem eq_15_6_6 {α L Z R : ℝ} (hα0 : 0 < α) (hL : 0 < L) (hZ : 0 < Z) :
    HasDerivAt (fun Z => α * L ^ (1 - α) * Z ^ (α - 1))
        (α * L ^ (1 - α) * ((α - 1) * Z ^ (α - 1 - 1))) Z ∧
      (α * L ^ (1 - α) * ((α - 1) * Z ^ (α - 1 - 1)) * Z /
        (α * L ^ (1 - α) * Z ^ (α - 1)))⁻¹ = -(1 - α)⁻¹ ∧
      (1 + R) / (1 + (-(1 - α)⁻¹)⁻¹) = (1 + R) / α := by
  refine ⟨(Real.hasDerivAt_rpow_const (Or.inl hZ.ne')).const_mul _, ?_, ?_⟩
  · have hZ1 : Z ^ (α - 1 - 1) * Z = Z ^ (α - 1) := by
      rw [← Real.rpow_add_one hZ.ne']; ring_nf
    have hL' : 0 < L ^ (1 - α) := Real.rpow_pos_of_pos hL _
    have hZ' : 0 < Z ^ (α - 1) := Real.rpow_pos_of_pos hZ _
    rw [show α * L ^ (1 - α) * ((α - 1) * Z ^ (α - 1 - 1)) * Z =
      (α - 1) * (α * L ^ (1 - α) * (Z ^ (α - 1 - 1) * Z)) by ring, hZ1]
    field_simp
    rw [show (α - 1) = -(1 - α) by ring, div_neg]
  · rw [inv_neg, inv_inv]; ring_nf

/-- The monopoly quantity `Z_m = (α²/(1 + R))^{1/(1−α)}L` (15.6.7b). -/
noncomputable def rmZm (α L R : ℝ) : ℝ := (α ^ 2 / (1 + R)) ^ (1 / (1 - α)) * L

/-- The planner's quantity `Z_s = (α/(1 + R))^{1/(1−α)}L` (15.6.12). -/
noncomputable def rmZs (α L R : ℝ) : ℝ := (α / (1 + R)) ^ (1 / (1 - α)) * L

/-- The planner's "profit" `Ω_s(R) = (1 − α)(α/(1 + R))^{α/(1−α)}L` (15.6.14). -/
noncomputable def rmOmegaS (α L R : ℝ) : ℝ := (1 - α) * (α / (1 + R)) ^ (α / (1 - α)) * L

/-- The monopoly profit `Ω_m(R) = (1 − α)α^{1/(1−α)}(α/(1 + R))^{α/(1−α)}L` (15.6.8). -/
noncomputable def rmOmegaM (α L R : ℝ) : ℝ :=
  (1 - α) * α ^ (1 / (1 - α)) * (α / (1 + R)) ^ (α / (1 - α)) * L

/-- LS, (15.6.7), p. 645: the profit `[p(Z) − (1 + R)]Z = αL^{1−α}Z^α − (1 + R)Z` is maximised
over `Z ≥ 0` at `Z_m = (α²/(1 + R))^{1/(1−α)}L` (15.6.7b), where the price is
`p = αL^{1−α}Z_m^{α−1} = (1 + R)/α` (15.6.7a). -/
theorem eq_15_6_7 {α L R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) (hR : 0 < 1 + R) :
    α * L ^ (1 - α) * (rmZm α L R) ^ (α - 1) = (1 + R) / α ∧
      ∀ Z, 0 ≤ Z → α * L ^ (1 - α) * Z ^ α - (1 + R) * Z ≤
        α * L ^ (1 - α) * (rmZm α L R) ^ α - (1 + R) * rmZm α L R := by
  have hL' : 0 < L ^ (1 - α) := Real.rpow_pos_of_pos hL _
  obtain ⟨hfoc, hmax⟩ := rm_max hα0 hα1 (mul_pos hα0 hL') hR
  have hZ : (α * (α * L ^ (1 - α)) / (1 + R)) ^ (1 / (1 - α)) = rmZm α L R := by
    rw [rmZm, ← rm_root_scale hα1 (by positivity) hL]
    congr 1
    ring
  rw [hZ] at hfoc hmax
  refine ⟨?_, hmax⟩
  rw [eq_div_iff hα0.ne']
  linarith [hfoc]

/-- LS, (15.6.8), p. 645: the steady-state profit flow `[(1 + R)/α − (1 + R)]Z_m` equals
`Ω_m(R)`. -/
theorem eq_15_6_8 {α L R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < 1 + R) :
    ((1 + R) / α - (1 + R)) * rmZm α L R = rmOmegaM α L R := by
  have hc : 0 < α / (1 + R) := div_pos hα0 hR
  have h1 : (α ^ 2 / (1 + R)) ^ (1 / (1 - α)) =
      α ^ (1 / (1 - α)) * ((α / (1 + R)) ^ (α / (1 - α)) * (α / (1 + R))) := by
    rw [show α ^ 2 / (1 + R) = α * (α / (1 + R)) by ring, Real.mul_rpow hα0.le hc.le]
    congr 1
    rw [← Real.rpow_add_one hc.ne']
    congr 1
    have : (1 - α) ≠ 0 := (sub_pos.2 hα1).ne'
    field_simp
    ring
  rw [rmZm, rmOmegaM, h1]
  field_simp

/-- LS, (15.6.9), p. 645: for `R > 0` the discounted profit stream
`∑_{t≥1}(1 + R)^{−t}Ω` is `Ω/R`. -/
theorem eq_15_6_9 {R Ω : ℝ} (hR : 0 < R) :
    HasSum (fun t : ℕ => ((1 + R)⁻¹) ^ (t + 1) * Ω) (Ω / R) := by
  have h0 : 0 ≤ (1 + R)⁻¹ := by positivity
  have h1 : (1 + R)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have := ((hasSum_geometric_of_lt_one h0 h1).mul_left ((1 + R)⁻¹)).mul_right Ω
  convert this using 1
  · funext t; rw [pow_succ]; ring
  · field_simp
    rw [show 1 + R - 1 = R by ring]
    field_simp

/-- LS, (15.6.10), p. 645: free entry `κ = Ω_m(R)/R` is `Rκ = Ω_m(R)` (`R > 0`). -/
theorem eq_15_6_10 {R κ Ω : ℝ} (hR : 0 < R) : κ = Ω / R ↔ R * κ = Ω := by
  rw [eq_div_iff hR.ne']
  constructor <;> intro h <;> linarith

/-- The map `R ↦ (1 + R)^{−e}`, `e > 0`, is convex on `(−1, ∞)`. -/
theorem rm_rpow_neg_convex {e : ℝ} (he : 0 < e) :
    ConvexOn ℝ (Set.Ioi (-1 : ℝ)) (fun R : ℝ => (1 + R) ^ (-e)) := by
  have hd : ∀ R ∈ Set.Ioi (-1 : ℝ), HasDerivAt (fun R => (1 + R) ^ (-e))
      (-e * (1 + R) ^ (-e - 1)) R := fun R hR => by
    have h1 : (0 : ℝ) < 1 + R := by have : (-1 : ℝ) < R := hR; linarith
    have := ((hasDerivAt_id' R).const_add 1).rpow_const (p := -e) (Or.inl h1.ne')
    convert this using 1
    ring
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi _)
    (fun R hR => (hd R hR).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun R hR => (hd R hR).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    have hx1 : (0 : ℝ) < 1 + x := by have : (-1 : ℝ) < x := hx; linarith
    have := Real.rpow_le_rpow_of_nonpos hx1 (by linarith : 1 + x ≤ 1 + y)
      (by linarith : -e - 1 ≤ 0)
    nlinarith

/-- `(α/(1 + R))^e = α^e(1 + R)^{−e}`. -/
theorem rm_ratio_rpow {α R e : ℝ} (hα : 0 < α) (hR : 0 < 1 + R) :
    (α / (1 + R)) ^ e = α ^ e * (1 + R) ^ (-e) := by
  rw [Real.div_rpow hα.le hR.le, Real.rpow_neg hR.le, div_eq_mul_inv]

/-- LS, p. 645: **the profit function `Ω_m(R)` is positive, strictly decreasing and convex** on
`R > −1` (so is `Ω_s`). -/
theorem rm_omega_props {α L : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) :
    (∀ R, -1 < R → 0 < rmOmegaM α L R) ∧ StrictAntiOn (rmOmegaM α L) (Set.Ioi (-1)) ∧
      ConvexOn ℝ (Set.Ioi (-1)) (rmOmegaM α L) ∧ StrictAntiOn (rmOmegaS α L) (Set.Ioi (-1)) := by
  have he : 0 < α / (1 - α) := div_pos hα0 (by linarith)
  have hC : 0 < (1 - α) * α ^ (1 / (1 - α)) * α ^ (α / (1 - α)) * L := by
    have := Real.rpow_pos_of_pos hα0 (1 / (1 - α))
    have := Real.rpow_pos_of_pos hα0 (α / (1 - α))
    have : 0 < 1 - α := by linarith
    positivity
  have hform : ∀ R, -1 < R → rmOmegaM α L R =
      (1 - α) * α ^ (1 / (1 - α)) * α ^ (α / (1 - α)) * L * (1 + R) ^ (-(α / (1 - α))) :=
    fun R hR => by rw [rmOmegaM, rm_ratio_rpow hα0 (by linarith)]; ring
  have hanti : ∀ x y : ℝ, -1 < x → x < y →
      (1 + y) ^ (-(α / (1 - α))) < (1 + x) ^ (-(α / (1 - α))) := fun x y hx hxy =>
    Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) (by linarith)
  refine ⟨fun R hR => ?_, fun x hx y hy hxy => ?_, ?_, fun x hx y hy hxy => ?_⟩
  · rw [hform R hR]; exact mul_pos hC (Real.rpow_pos_of_pos (by linarith) _)
  · rw [hform x hx, hform y hy]
    exact mul_lt_mul_of_pos_left (hanti x y hx hxy) hC
  · refine ((rm_rpow_neg_convex he).smul hC.le).congr fun R hR => ?_
    rw [hform R hR]; rfl
  · have hx' : (-1 : ℝ) < x := hx
    have hy' : (-1 : ℝ) < y := hy
    have hC' : 0 < (1 - α) * α ^ (α / (1 - α)) * L := by
      have := Real.rpow_pos_of_pos hα0 (α / (1 - α))
      have : 0 < 1 - α := by linarith
      positivity
    simp only [rmOmegaS]
    rw [rm_ratio_rpow hα0 (by linarith), rm_ratio_rpow hα0 (by linarith)]
    have := mul_lt_mul_of_pos_left (hanti x y hx' hxy) hC'
    linarith

/-- LS, p. 645: for `κ > 0` and a positive, strictly decreasing, continuous profit function
`Ω` on `[0, ∞)`, `Rκ = Ω(R)` has a unique root `R > 0`. -/
theorem rm_unique_root {κ : ℝ} {Ω : ℝ → ℝ} (hκ : 0 < κ) (hpos : ∀ R, 0 ≤ R → 0 < Ω R)
    (hanti : StrictAntiOn Ω (Set.Ici 0)) (hcont : ContinuousOn Ω (Set.Ioi 0)) :
    ∃! R, 0 < R ∧ R * κ - Ω R = 0 := by
  refine basics_exists_unique_root (g := fun R => R * κ - Ω R)
    ((continuousOn_id.mul continuousOn_const).sub hcont) ?_ ?_ ?_
  · intro x hx y hy hxy
    have := hanti (Set.mem_Ici.2 (le_of_lt hx)) (Set.mem_Ici.2 (le_of_lt hy)) hxy
    simp only
    nlinarith
  · have h1 := hpos 1 zero_le_one
    refine ⟨min 1 (Ω 1 / (2 * κ)), lt_min one_pos (by positivity), ?_⟩
    have hle : Ω 1 ≤ Ω (min 1 (Ω 1 / (2 * κ))) := by
      rcases eq_or_lt_of_le (min_le_left 1 (Ω 1 / (2 * κ))) with h | h
      · rw [h]
      · exact (hanti (Set.mem_Ici.2 (le_of_lt (lt_min one_pos (by positivity))))
          (Set.mem_Ici.2 zero_le_one) h).le
    have : min 1 (Ω 1 / (2 * κ)) * κ ≤ Ω 1 / 2 := by
      have hm := mul_le_mul_of_nonneg_right (min_le_right 1 (Ω 1 / (2 * κ))) hκ.le
      have e : Ω 1 / (2 * κ) * κ = Ω 1 / 2 := by field_simp
      linarith
    linarith
  · have h0 := hpos 0 le_rfl
    refine ⟨Ω 0 / κ + 1, by positivity, ?_⟩
    have := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by positivity)) (by positivity :
      (0 : ℝ) < Ω 0 / κ + 1)
    have e : (Ω 0 / κ + 1) * κ = Ω 0 + κ := by field_simp
    linarith

/-- LS, p. 645: **the laissez-faire interest rate.** For `κ > 0` there is a unique `R_m > 0` with
`R_mκ = Ω_m(R_m)`. -/
theorem rm_unique_rate {α L κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) (hκ : 0 < κ) :
    ∃! R, 0 < R ∧ R * κ = rmOmegaM α L R := by
  obtain ⟨hp, ha, -, -⟩ := rm_omega_props hα0 hα1 hL
  have hc : ContinuousOn (rmOmegaM α L) (Set.Ioi 0) := fun R hR => by
    have hR' : (0 : ℝ) < 1 + R := by have : (0 : ℝ) < R := hR; linarith
    have h1 : ContinuousAt (fun x : ℝ => α / (1 + x)) R :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) hR'.ne'
    have h2 : ContinuousAt (fun x : ℝ => (α / (1 + x)) ^ (α / (1 - α))) R :=
      h1.rpow_const (Or.inl (div_pos hα0 hR').ne')
    change ContinuousWithinAt
      (fun R => (1 - α) * α ^ (1 / (1 - α)) * (α / (1 + R)) ^ (α / (1 - α)) * L) _ R
    exact ((continuousAt_const.mul h2).mul continuousAt_const).continuousWithinAt
  obtain ⟨R, ⟨hR, h⟩, hu⟩ := rm_unique_root hκ (fun R hR => hp R (by linarith))
    (ha.mono fun x (hx : 0 ≤ x) => show -1 < x by linarith) hc
  exact ⟨R, ⟨hR, by linarith⟩, fun R' hR' => hu R' ⟨hR'.1, by linarith [hR'.2]⟩⟩

/-- LS, footnote 7, p. 645: **no inventions when the technology is unproductive.** If the
free-entry rate `R_m` (`R_mκ = Ω_m(R_m)`) is below `R₀ = β⁻¹ − 1`, then at the interest rate
`R₀` (the rate supported by constant consumption) the discounted profits of a new input fall short
of its cost, `Ω_m(R₀)/R₀ < κ`: nobody invents, the range of inputs stays constant. -/
theorem fn_7 {α L κ Rm R0 : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) (hκ : 0 < κ)
    (hRm : 0 < Rm) (hm : Rm * κ = rmOmegaM α L Rm) (hR : Rm < R0) :
    rmOmegaM α L R0 / R0 < κ := by
  obtain ⟨-, ha, -, -⟩ := rm_omega_props hα0 hα1 hL
  have h1 : rmOmegaM α L R0 < rmOmegaM α L Rm :=
    ha (show -1 < Rm by linarith) (show -1 < R0 by linarith) hR
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- LS, p. 646: **positive scale effects.** If `R_iκ = L_iω(R_i)` with `ω` positive and strictly
decreasing, and `L₁ < L₂`, then `R₁ < R₂` (as `Ω_m(R) = Lω(R)`). -/
theorem rm_scale_effect {ω : ℝ → ℝ} {κ L₁ L₂ R₁ R₂ : ℝ} (hω : ∀ R, 0 < ω R)
    (hanti : StrictAnti ω) (hκ : 0 < κ) (hL₁ : 0 < L₁) (hL : L₁ < L₂)
    (h₁ : R₁ * κ = L₁ * ω R₁) (h₂ : R₂ * κ = L₂ * ω R₂) : R₁ < R₂ := by
  by_contra hc
  push Not at hc
  have h1 : ω R₁ ≤ ω R₂ := hanti.antitone hc
  nlinarith [mul_le_mul_of_nonneg_left h1 hL₁.le, mul_lt_mul_of_pos_right hL (hω R₂),
    mul_le_mul_of_nonneg_right hc hκ.le]

/-- LS, (15.6.11), p. 645, with footnote 7: the Euler equation at the interest rate `R_m` is
`(c_{t+1}/c_t)^σ = β(1 + R_m)`; growth is positive iff `β(1 + R_m) > 1` and nonnegative iff
`1 + R_m ≥ β⁻¹` (the book's condition). -/
theorem eq_15_6_11 {σ β R c c' : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hR : 0 < 1 + R) (hc : 0 < c)
    (hc' : 0 < c') :
    (c ^ (-σ) = β * c' ^ (-σ) * (1 + R) ↔ (c' / c) ^ σ = β * (1 + R)) ∧
      (1 < (β * (1 + R)) ^ (1 / σ) ↔ 1 < β * (1 + R)) ∧
      (1 ≤ (β * (1 + R)) ^ (1 / σ) ↔ β⁻¹ ≤ 1 + R) := by
  refine ⟨eq_15_2_9 hc hc', (spill_growth_pos_iff (by positivity) hσ).1, ?_⟩
  rw [(spill_growth_pos_iff (by positivity) hσ).2, inv_le_iff_one_le_mul₀' hβ]

/-- LS, p. 645: **the range of inputs grows at the rate of consumption.** With a constant
quantity `Z`, (15.6.2) divided by `A_t` shows that a constant `A_{t+1}/A_t = g` makes `C_t/A_t`
constant: `C_{t+1} = gC_t`. -/
theorem rm_variety_consumption_same_rate {α L Z κ g : ℝ} {A C : ℕ → ℝ}
    (hg : ∀ t, A (t + 1) = g * A t)
    (hres : ∀ t, C t + A (t + 1) * Z + (A (t + 1) - A t) * κ = L ^ (1 - α) * A t * Z ^ α) :
    ∀ t, C (t + 1) = g * C t := by
  intro t
  have h1 := hres t
  have h2 := hres (t + 1)
  rw [hg (t + 1)] at h2
  rw [hg t] at h1
  have hc1 : C t = A t * (L ^ (1 - α) * Z ^ α - g * Z - g * κ + κ) := by linarith
  have hc2 : C (t + 1) = A (t + 1) * (L ^ (1 - α) * Z ^ α - g * Z - g * κ + κ) := by linarith
  rw [hc2, hc1, hg t]
  ring

/-- LS, (15.6.12), p. 647: for a social rate `1 + R > 0` the planner's per-input quantity
`Z_s = (α/(1 + R))^{1/(1−α)}L` satisfies `αL^{1−α}Z_s^{α−1} = 1 + R` and maximises
`L^{1−α}Z^α − (1 + R)Z` over `Z ≥ 0`; the maximum is `Ω_s(R)`. -/
theorem eq_15_6_12 {α L R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) (hR : 0 < 1 + R) :
    α * L ^ (1 - α) * (rmZs α L R) ^ (α - 1) = 1 + R ∧
      (∀ Z, 0 ≤ Z → L ^ (1 - α) * Z ^ α - (1 + R) * Z ≤
        L ^ (1 - α) * (rmZs α L R) ^ α - (1 + R) * rmZs α L R) ∧
      L ^ (1 - α) * (rmZs α L R) ^ α - (1 + R) * rmZs α L R = rmOmegaS α L R := by
  have hL' : 0 < L ^ (1 - α) := Real.rpow_pos_of_pos hL _
  obtain ⟨hfoc, hmax⟩ := rm_max hα0 hα1 hL' hR
  have hZ : (α * L ^ (1 - α) / (1 + R)) ^ (1 / (1 - α)) = rmZs α L R := by
    rw [rmZs, ← rm_root_scale hα1 (by positivity) hL]
    congr 1
    ring
  rw [hZ] at hfoc hmax
  refine ⟨hfoc, hmax, ?_⟩
  have hZs : 0 < rmZs α L R := by
    simp only [rmZs]; exact mul_pos (Real.rpow_pos_of_pos (div_pos hα0 hR) _) hL
  have hval : (1 + R) * rmZs α L R = α * (L ^ (1 - α) * (rmZs α L R) ^ α) := by
    rw [← hfoc]
    have : (rmZs α L R) ^ (α - 1) * rmZs α L R = (rmZs α L R) ^ α := by
      rw [← Real.rpow_add_one hZs.ne']; ring_nf
    linear_combination (α * L ^ (1 - α)) * this
  have hout : L ^ (1 - α) * (rmZs α L R) ^ α = (α / (1 + R)) ^ (α / (1 - α)) * L := by
    rw [mul_comm, rmZs, rm_output_scale (div_pos hα0 hR).le hL]
  rw [hval, hout, rmOmegaS]
  ring

/-- LS, (15.6.13)–(15.6.14), p. 647: the planner's first-order condition in `A_{t+1}`,
`(L^{1−α}Z_s^α + κ)/(Z_s + κ) = 1 + R_s`, is equivalent to `R_sκ = Ω_s(R_s)`. -/
theorem eq_15_6_13_14 {α L R κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) (hR : 0 < 1 + R)
    (hκ : 0 < κ) :
    (L ^ (1 - α) * (rmZs α L R) ^ α + κ) / (rmZs α L R + κ) = 1 + R ↔
      R * κ = rmOmegaS α L R := by
  obtain ⟨-, -, hval⟩ := eq_15_6_12 hα0 hα1 hL hR
  have hZs : 0 < rmZs α L R := by
    simp only [rmZs]; exact mul_pos (Real.rpow_pos_of_pos (div_pos hα0 hR) _) hL
  rw [div_eq_iff (by positivity), ← hval]
  constructor <;> intro h <;> linarith

/-- The symmetric planner's feasible set in `(A, M)`, `M = AZ`: positive states and positive
consumption `L^{1−α}A^{1−α}M^α + κA − M′ − κA′`. -/
def rmG (α L κ : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {x | 0 < x.1.1 ∧ 0 < x.1.2 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
    x.2.2 + κ * x.2.1 < L ^ (1 - α) * x.1.2 ^ α * x.1.1 ^ (1 - α) + κ * x.1.1}

/-- The symmetric planner's return `u(L^{1−α}M^αA^{1−α} + κA − M′ − κA′)`. -/
noncomputable def rmF (σ α L κ : ℝ) (x x' : ℝ × ℝ) : ℝ :=
  lsU σ (L ^ (1 - α) * x.2 ^ α * x.1 ^ (1 - α) + κ * x.1 - x'.2 - κ * x'.1)

/-- LS, pp. 647–648: **the planner's balanced path is optimal** (among symmetric allocations).
With `R_s > 0` solving (15.6.14), `Z_s` from (15.6.12), `γ > 0` with `γ^σ = β(1 + R_s)` and
`βγ^{1−σ} < 1`, the path `A_t = A₀γᵗ`, `M_t = Z_sA_t` (so `Z_t(i) = Z_s`) is feasible and
catching-up optimal for `max ∑βᵗu(C_t)` subject to (15.6.2). -/
theorem rm_planner_optimal {σ β α L κ R γ A0 : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β) (hα0 : 0 < α)
    (hα1 : α < 1) (hL : 0 < L) (hκ : 0 < κ) (hR : 0 < R) (h14 : R * κ = rmOmegaS α L R)
    (hγ : 0 < γ) (hγσ : γ ^ σ = β * (1 + R)) (hfin : β * γ ^ (1 - σ) < 1) (hA0 : 0 < A0) :
    let xs : ℕ → ℝ × ℝ := fun t => (A0 * γ ^ t, rmZs α L R * (A0 * γ ^ t))
    (∀ t, (xs t, xs (t + 1)) ∈ rmG α L κ) ∧
      DPExtensions.EulerTransversality.CatchingUp (rmG α L κ) (rmF σ α L κ) β xs := by
  intro xs
  obtain ⟨hγR, hR0, hgs⟩ := basics_gamma_lt hβ hγ hfin hγσ
  have hR1 : 0 < 1 + R := by linarith
  obtain ⟨hfoc, -, hval⟩ := eq_15_6_12 hα0 hα1 hL hR1
  set Z := rmZs α L R with hZdef
  have hZ : 0 < Z := by
    simp only [hZdef, rmZs]; exact mul_pos (Real.rpow_pos_of_pos (div_pos hα0 hR1) _) hL
  set Y := L ^ (1 - α) * Z ^ α with hYdef
  have hY : 0 < Y := mul_pos (Real.rpow_pos_of_pos hL _) (Real.rpow_pos_of_pos hZ _)
  -- the marginal products: `αY/Z = 1 + R` and `(1 − α)Y = Rκ`
  have hmpM : α * Y = (1 + R) * Z := by
    have : Z ^ (α - 1) * Z = Z ^ α := by rw [← Real.rpow_add_one hZ.ne']; ring_nf
    rw [← hfoc, hYdef]; linear_combination (-(α * L ^ (1 - α))) * this
  have hmpA : (1 - α) * Y = R * κ := by rw [h14]; linarith
  set X : ℕ → ℝ := fun t => A0 * γ ^ t with hXdef
  have hX : ∀ t, 0 < X t := fun t => by positivity
  have hXs : ∀ t, X (t + 1) = γ * X t := fun t => by simp only [X, pow_succ]; ring
  have hCD : ∀ t, L ^ (1 - α) * (Z * X t) ^ α * (X t) ^ (1 - α) = Y * X t := fun t => by
    rw [Real.mul_rpow hZ.le (hX t).le, hYdef]
    rw [show L ^ (1 - α) * (Z ^ α * X t ^ α) * X t ^ (1 - α) =
      L ^ (1 - α) * Z ^ α * (X t ^ α * X t ^ (1 - α)) by ring, ← Real.rpow_add (hX t),
      show α + (1 - α) = 1 by ring, Real.rpow_one]
  set cb := Y + κ - γ * (Z + κ) with hcb
  have hcb0 : 0 < cb := by
    have : Y + κ = (1 + R) * (Z + κ) := by linarith
    simp only [hcb]; rw [this]; nlinarith
  have hcons : ∀ t, L ^ (1 - α) * (Z * X t) ^ α * (X t) ^ (1 - α) + κ * X t -
      Z * X (t + 1) - κ * X (t + 1) = cb * X t := fun t => by
    rw [hCD t, hXs t]; simp only [hcb]; ring
  have hcpos : ∀ t, 0 < cb * X t := fun t => mul_pos hcb0 (hX t)
  set m : ℕ → ℝ := fun t => (cb * X t) ^ (-σ) with hm
  have hm1 : ∀ t, m (t + 1) = γ ^ (-σ) * m t := fun t => by
    simp only [hm, hXs t]
    rw [show cb * (γ * X t) = γ * (cb * X t) by ring, Real.mul_rpow hγ.le (hcpos t).le]
  have hmpos : ∀ t, 0 < m t := fun t => Real.rpow_pos_of_pos (hcpos t) _
  set Lm : ℝ × ℝ →ₗ[ℝ] ℝ := κ • LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ with hLm
  have hLapp : ∀ v : ℝ × ℝ, Lm v = κ * v.1 + v.2 := fun v => by
    simp only [hLm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
  refine ⟨fun t => ⟨hX t, mul_pos hZ (hX t), hX (t + 1), mul_pos hZ (hX (t + 1)), ?_⟩, ?_⟩
  · have := hcons t
    simp only [xs]
    rw [show A0 * γ ^ (t + 1) = X (t + 1) from rfl, show A0 * γ ^ t = X t from rfl]
    linarith [hcpos t]
  refine DPExtensions.EulerTransversality.euler_tvc_sufficient hβ.le
    (p := fun t => (m t * (1 + R)) • Lm) (q := fun t => (-m t) • Lm)
    (fun t a b hab => ?_) (fun t v => ?_) (fun x hx t => ?_) ?_ |>.1
  · simp only [LinearMap.smul_apply, smul_eq_mul, hLapp, Prod.fst_sub, Prod.snd_sub, rmF, xs]
    rw [show A0 * γ ^ (t + 1) = X (t + 1) from rfl, show A0 * γ ^ t = X t from rfl, hcons t]
    obtain ⟨ha1, ha2, -, -, hab⟩ := hab
    have hu := basics_lsU_le hσ (hcpos t) (by linarith :
      0 < L ^ (1 - α) * a.2 ^ α * a.1 ^ (1 - α) + κ * a.1 - b.2 - κ * b.1)
    have hcd := basics_cd_supergradient hα0.le hα1.le ha2.le ha1.le (mul_pos hZ (hX t)) (hX t)
    have hYa : L ^ (1 - α) * a.2 ^ α * a.1 ^ (1 - α) ≤ (1 + R) * a.2 + R * κ * a.1 := by
      have hle := mul_le_mul_of_nonneg_left hcd (Real.rpow_pos_of_pos hL (1 - α)).le
      have e : L ^ (1 - α) * ((Z * X t) ^ α * X t ^ (1 - α) *
          (α * (a.2 / (Z * X t)) + (1 - α) * (a.1 / X t))) =
          (1 + R) * a.2 + R * κ * a.1 := by
        rw [← mul_assoc, ← mul_assoc, hCD t]
        have hX0 := (hX t).ne'
        have hZ0 := hZ.ne'
        calc Y * X t * (α * (a.2 / (Z * X t)) + (1 - α) * (a.1 / X t)) =
            (α * Y) * a.2 / Z + ((1 - α) * Y) * a.1 := by field_simp
          _ = _ := by rw [hmpM, hmpA]; field_simp
      calc L ^ (1 - α) * a.2 ^ α * a.1 ^ (1 - α) =
          L ^ (1 - α) * (a.2 ^ α * a.1 ^ (1 - α)) := by ring
        _ ≤ _ := hle
        _ = _ := e
    have hCt : cb * X t = (1 + R) * (Z * X t) + R * κ * X t + κ * X t - Z * X (t + 1) -
        κ * X (t + 1) := by
      rw [← hcons t, hCD t]; linear_combination (X t) * (hmpM + hmpA)
    have hmt : m t = (cb * X t) ^ (-σ) := rfl
    rw [← hmt] at hu
    have key : m t * (L ^ (1 - α) * a.2 ^ α * a.1 ^ (1 - α) + κ * a.1 - b.2 - κ * b.1 -
        cb * X t) ≤ m t * ((1 + R) * (a.2 - Z * X t) + (1 + R) * κ * (a.1 - X t) -
          (b.2 - Z * X (t + 1)) - κ * (b.1 - X (t + 1))) := by
      apply mul_le_mul_of_nonneg_left _ (hmpos t).le
      rw [hCt]; linarith
    nlinarith [hu, key]
  · simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [hm1]
    linear_combination (m t * Lm v) * hgs
  · simp only [LinearMap.smul_apply, smul_eq_mul, hLapp]
    have hxt : 0 < (x t).1 ∧ 0 < (x t).2 := by
      rcases t with _ | t
      · rw [hx.1]; exact ⟨hX 0, mul_pos hZ (hX 0)⟩
      · exact ⟨(hx.2 t).2.2.1, (hx.2 t).2.2.2.1⟩
    exact mul_nonneg (mul_nonneg (hmpos t).le hR0.le) (by nlinarith)
  · simp only [LinearMap.smul_apply, smul_eq_mul, hLapp]
    have hmt : ∀ t, m t = m 0 * (γ ^ (-σ)) ^ t := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [hm1, ih, pow_succ]; ring
    refine (basics_tvc_geometric hβ hγ hR0 hgs hγR
      (m 0 * (1 + R) * (κ * A0 + Z * A0))).congr fun t => ?_
    rw [hmt t]
    simp only [xs, mul_pow]
    ring

/-- LS, (15.6.15), p. 647: `Ω_m(R) = α^{1/(1−α)}Ω_s(R)`. -/
theorem eq_15_6_15 (α L R : ℝ) : rmOmegaM α L R = α ^ (1 / (1 - α)) * rmOmegaS α L R := by
  simp only [rmOmegaM, rmOmegaS]
  ring

/-- LS, p. 647: **the social rate exceeds the laissez-faire rate**, `R_s > R_m`, since
`Ω_s > Ω_m` and both are decreasing. -/
theorem rm_rs_gt_rm {α L κ Rs Rm : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L)
    (hRs : 0 < Rs) (hRm : 0 < Rm) (hs : Rs * κ = rmOmegaS α L Rs)
    (hm : Rm * κ = rmOmegaM α L Rm) : Rm < Rs := by
  obtain ⟨hp, -, -, hanti⟩ := rm_omega_props hα0 hα1 hL
  have hlt : α ^ (1 / (1 - α)) < 1 := Real.rpow_lt_one hα0.le hα1 (by
    have : 0 < 1 - α := by linarith
    positivity)
  have hS : 0 < rmOmegaS α L Rm := by
    have := hp Rm (by linarith)
    rw [eq_15_6_15] at this
    exact pos_of_mul_pos_right this (Real.rpow_nonneg hα0.le _)
  by_contra hc
  push Not at hc
  have h1 : rmOmegaS α L Rm ≤ rmOmegaS α L Rs := by
    rcases eq_or_lt_of_le hc with h | h
    · rw [h]
    · exact (hanti (show -1 < Rs by linarith) (show -1 < Rm by linarith) h).le
  have h2 : rmOmegaM α L Rm < rmOmegaS α L Rm := by
    rw [eq_15_6_15]; nlinarith
  have hκ : 0 < κ := by
    by_contra hk; push Not at hk
    nlinarith [hp Rm (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hc hκ.le]

/-- LS, (15.6.16), p. 648: `Z_m < Z_s ⇔ α(1 + R_s)/(1 + R_m) < 1`, and at the two balanced
growth rates (`R_sκ = Ω_s(R_s)`, `R_mκ = Ω_m(R_m)`) this holds: the laissez-faire supply of each
input falls short of the social optimum. -/
theorem eq_15_6_16 {α L κ Rs Rm : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L)
    (hκ : 0 < κ) (hRs : 0 < Rs) (hRm : 0 < Rm) (hs : Rs * κ = rmOmegaS α L Rs)
    (hm : Rm * κ = rmOmegaM α L Rm) :
    (rmZm α L Rm < rmZs α L Rs ↔ α * (1 + Rs) / (1 + Rm) < 1) ∧
      α * (1 + Rs) / (1 + Rm) < 1 := by
  have he : 0 < 1 / (1 - α) := div_pos one_pos (by linarith)
  have he' : 0 < α / (1 - α) := div_pos hα0 (by linarith)
  have hRs1 : 0 < 1 + Rs := by linarith
  have hRm1 : 0 < 1 + Rm := by linarith
  have hratio : rmZm α L Rm = (α * (1 + Rs) / (1 + Rm)) ^ (1 / (1 - α)) * rmZs α L Rs := by
    simp only [rmZm, rmZs]
    rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 2
    field_simp
  have hZs : 0 < rmZs α L Rs := by
    simp only [rmZs]; exact mul_pos (Real.rpow_pos_of_pos (div_pos hα0 hRs1) _) hL
  refine ⟨?_, ?_⟩
  · rw [hratio]
    constructor
    · intro h
      have h' : (α * (1 + Rs) / (1 + Rm)) ^ (1 / (1 - α)) < 1 := by
        by_contra hc; push Not at hc; nlinarith
      by_contra hc; push Not at hc
      exact absurd h' (not_lt.2 (Real.one_le_rpow hc he.le))
    · intro h
      have := Real.rpow_lt_one (by positivity) h he
      nlinarith
  · by_contra hc
    push Not at hc
    rw [le_div_iff₀ hRm1, one_mul] at hc
    -- `α/(1 + R_s) ≤ α²/(1 + R_m)`, so `Ω_s(R_s) ≤ α^{α/(1−α)}Ω_s(R_m) = Ω_m(R_m)/α`
    have hle : α / (1 + Rs) ≤ α * (α / (1 + Rm)) := by
      rw [div_le_iff₀ hRs1]
      have : α * (α / (1 + Rm)) * (1 + Rs) = α * (α * (1 + Rs)) / (1 + Rm) := by ring
      rw [this, le_div_iff₀ hRm1]
      nlinarith
    have h1 : (α / (1 + Rs)) ^ (α / (1 - α)) ≤
        α ^ (α / (1 - α)) * (α / (1 + Rm)) ^ (α / (1 - α)) := by
      rw [← Real.mul_rpow hα0.le (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hle he'.le
    have hexp : α ^ (1 / (1 - α)) = α ^ (α / (1 - α)) * α := by
      rw [← Real.rpow_add_one hα0.ne']; congr 1
      have : (1 - α) ≠ 0 := (sub_pos.2 hα1).ne'
      field_simp; ring
    have h2 : Rs * κ * α ≤ Rm * κ := by
      rw [hs, hm]
      simp only [rmOmegaS, rmOmegaM]
      rw [hexp]
      have : 0 < 1 - α := by linarith
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 - α) * L * α)
      nlinarith
    have h3 : Rs * α ≤ Rm := by nlinarith
    nlinarith

end LS.EconomicGrowth
