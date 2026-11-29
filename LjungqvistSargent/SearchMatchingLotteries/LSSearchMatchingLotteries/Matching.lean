/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import AKMMFrictionalLaborMarkets.Efficiency
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Diamond–Mortensen–Pissarides matching model

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.3, pp. 1213-1220.

Discrete time, `β = 1/(1 + r)`, vacancy cost `c`, output `y`, leisure `z`, separation rate `s`,
worker bargaining weight `φ ∈ [0, 1)`, and the Cobb–Douglas matching function
`M(u, v) = Auᵅv¹⁻ᵅ` with `q(θ) = M(u, v)/v = Aθ^{−α}` (`cdM`, `cdq`).

* (29.3.1): `q(v/u) = M/v`, `∂M/∂u · u/M = α`, `−q′θ/q = α` (`eq_29_3_1`; the `u`-derivative
  is AKMM's `hosios_cd_partials`).
* §29.3.1: the steady state (29.3.2), free entry (29.3.5)-(29.3.6), the Nash bargain
  (29.3.9)-(29.3.10) with uniqueness (`nash_le`, `nash_eq_iff`, `eq_29_3_10`), the wage
  equations (29.3.11)-(29.3.13) and the tightness equation (29.3.14) (`eq_29_3_2` … `eq_29_3_14`).
  With Cobb–Douglas matching (29.3.14) has exactly one solution `θ > 0` whenever `y > z`
  (`mp_cd_existsUnique`), strictly decreasing in `φ` and strictly increasing in `y`
  (`mp_theta_anti_phi`, `mp_theta_mono_y`).
* §29.3.2: the derivatives of the planner's Lagrangian (29.3.17)-(29.3.18), the stationary
  condition (29.3.19), **Hosios**: equilibrium = optimum iff `φ = α`; `φ > α` gives too few
  vacancies and `φ < α` too many (`mp_hosios`, `mp_hosios_cd`). The two slopes of p. 1217
  (`mp_slope_indiff`, `mp_slope_eq`), the tangency condition (29.3.20) and `φ = α` from it
  (`eq_29_3_20`, `mp_tangency_hosios`).
* §29.3.3: the intermediary's break-even payment (29.3.21), `w̃` and `ỹ − w̃ = φε > 0`
  (`eq_29_3_21`, `mp_wtilde`).
-/


namespace LS.SearchMatchingLotteries

open Filter Topology

/-- The Cobb–Douglas matching function `M(u, v) = Auᵅv¹⁻ᵅ` (LS, (29.3.1), p. 1214). -/
noncomputable def cdM (A α u v : ℝ) : ℝ := A * u ^ α * v ^ (1 - α)

/-- The vacancy-filling probability `q(θ) = Aθ^{−α}` of the Cobb–Douglas matching function. -/
noncomputable def cdq (A α θ : ℝ) : ℝ := A * θ ^ (-α)

/-- LS, (29.3.1), p. 1214: with `M(u, v) = Auᵅv¹⁻ᵅ`, `q(v/u) = M(u, v)/v`, the elasticity of `M`
with respect to `u` is `α` and `−q′(θ)θ/q(θ) = α`. -/
theorem eq_29_3_1 {A α u v θ : ℝ} (hA : 0 < A) (hu : 0 < u) (hv : 0 < v) (hθ : 0 < θ) :
    cdM A α u v / v = cdq A α (v / u) ∧
    HasDerivAt (fun x ↦ cdM A α x v) (A * (α * u ^ (α - 1) * v ^ (1 - α))) u ∧
    A * (α * u ^ (α - 1) * v ^ (1 - α)) * u / cdM A α u v = α ∧
    HasDerivAt (cdq A α) (A * (-α * θ ^ (-α - 1))) θ ∧
    -(A * (-α * θ ^ (-α - 1))) * θ / cdq A α θ = α := by
  have pu := Real.rpow_pos_of_pos hu α
  have pv := Real.rpow_pos_of_pos hv α
  have pθ := Real.rpow_pos_of_pos hθ α
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [cdM, cdq]
    rw [Real.div_rpow hv.le hu.le, Real.rpow_neg hv.le, Real.rpow_neg hu.le,
      Real.rpow_sub hv, Real.rpow_one]
    field_simp
  · have h := (AKMM.FrictionalLaborMarkets.hosios_cd_partials (η := α) hu hv).1.const_mul A
    simpa only [cdM, mul_assoc] using h
  · simp only [cdM]
    rw [Real.rpow_sub_one hu.ne']
    field_simp
  · exact (Real.hasDerivAt_rpow_const (Or.inl hθ.ne')).const_mul A
  · simp only [cdq]
    rw [Real.rpow_sub_one hθ.ne', Real.rpow_neg hθ.le]
    field_simp

/-- LS, (29.3.2), p. 1214: inflows equal outflows, `s(1 − u) = θq(θ)u`, iff
`u = s/(s + θq(θ))`. -/
theorem eq_29_3_2 {s f u : ℝ} (hd : 0 < s + f) : s * (1 - u) = f * u ↔ u = s / (s + f) := by
  rw [eq_div_iff hd.ne']
  constructor <;> intro h <;> linarith

/-- LS, (29.3.5), p. 1215: with zero profits `V = 0`, (29.3.4) gives `J = c/(βq(θ))`. -/
theorem eq_29_3_5 {β c q J : ℝ} (hβ : 0 < β) (hq : 0 < q)
    (h4 : (0 : ℝ) = -c + β * (q * J + (1 - q) * 0)) : J = c / (β * q) := by
  rw [eq_div_iff (by positivity)]
  linarith

/-- LS, (29.3.6), p. 1215: substituting `J = c/(βq)` into (29.3.3) with `V = 0` and
`β = 1/(1 + r)`: `w = y − (r + s)c/q(θ)`. -/
theorem eq_29_3_6 {r s y w c q J : ℝ} (hr : 0 < 1 + r) (hq : 0 < q)
    (h3 : J = y - w + 1 / (1 + r) * (s * 0 + (1 - s) * J)) (h5 : J = c / (1 / (1 + r) * q)) :
    w = y - (r + s) / q * c := by
  rw [h5] at h3
  have hr' := hr.ne'
  field_simp at h3
  have key : c * (r + s) = q * (y - w) := mul_left_cancel₀ hr' (by linear_combination h3)
  have : (r + s) / q * c = y - w := by
    rw [div_mul_eq_mul_div, div_eq_iff hq.ne']; linarith
  linarith

/-- LS, (29.3.9), p. 1215: the Nash product is maximised by the split `(φS, (1 − φ)S)`:
`x^φ(S − x)^{1−φ} ≤ (φS)^φ((1 − φ)S)^{1−φ}` for `0 ≤ x ≤ S` (weighted AM–GM). -/
theorem nash_le {φ S x : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hS : 0 < S) (hx0 : 0 ≤ x)
    (hxS : x ≤ S) : x ^ φ * (S - x) ^ (1 - φ) ≤ (φ * S) ^ φ * ((1 - φ) * S) ^ (1 - φ) := by
  have ha : 0 < φ * S := by positivity
  have hb : 0 < (1 - φ) * S := by nlinarith
  have h1φ : (1 - φ) ≠ 0 := by linarith
  have hxa : φ * S * (x / (φ * S)) = x := by field_simp
  have hyb : (1 - φ) * S * ((S - x) / ((1 - φ) * S)) = S - x := by field_simp
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hφ0.le (by linarith : 0 ≤ 1 - φ)
    (div_nonneg hx0 ha.le) (div_nonneg (by linarith : 0 ≤ S - x) hb.le) (by ring)
  have hsum : φ * (x / (φ * S)) + (1 - φ) * ((S - x) / ((1 - φ) * S)) = 1 := by
    field_simp; ring
  rw [hsum] at hamgm
  calc x ^ φ * (S - x) ^ (1 - φ)
      = (φ * S * (x / (φ * S))) ^ φ * ((1 - φ) * S * ((S - x) / ((1 - φ) * S))) ^ (1 - φ) := by
        rw [hxa, hyb]
    _ = (φ * S) ^ φ * ((1 - φ) * S) ^ (1 - φ) *
          ((x / (φ * S)) ^ φ * ((S - x) / ((1 - φ) * S)) ^ (1 - φ)) := by
        rw [Real.mul_rpow ha.le (div_nonneg hx0 ha.le),
          Real.mul_rpow hb.le (div_nonneg (by linarith : 0 ≤ S - x) hb.le)]
        ring
    _ ≤ (φ * S) ^ φ * ((1 - φ) * S) ^ (1 - φ) * 1 :=
        mul_le_mul_of_nonneg_left hamgm (by positivity)
    _ = _ := mul_one _

/-- LS, (29.3.10), p. 1215: the maximiser of the Nash product is unique: equality in `nash_le`
holds only at `x = φS`. -/
theorem nash_eq_iff {φ S x : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hS : 0 < S) (hx0 : 0 ≤ x)
    (hxS : x ≤ S) :
    x ^ φ * (S - x) ^ (1 - φ) = (φ * S) ^ φ * ((1 - φ) * S) ^ (1 - φ) ↔ x = φ * S := by
  have ha : 0 < φ * S := by positivity
  have hb : 0 < (1 - φ) * S := by nlinarith
  have h1φ : (1 - φ) ≠ 0 := by linarith
  constructor
  · intro h
    set a := x / (φ * S) with ha'
    set b := (S - x) / ((1 - φ) * S) with hb'
    have hxa : φ * S * a = x := by rw [ha']; field_simp
    have hyb : (1 - φ) * S * b = S - x := by rw [hb']; field_simp
    have hsum : φ * a + (1 - φ) * b = 1 := by rw [ha', hb']; field_simp; ring
    have h' : (φ * S * a) ^ φ * ((1 - φ) * S * b) ^ (1 - φ) =
        (φ * S) ^ φ * ((1 - φ) * S) ^ (1 - φ) := by rw [hxa, hyb]; exact h
    rw [Real.mul_rpow ha.le (div_nonneg hx0 ha.le),
      Real.mul_rpow hb.le (div_nonneg (by linarith : 0 ≤ S - x) hb.le)] at h'
    have hpa := Real.rpow_pos_of_pos ha φ
    have hpb := Real.rpow_pos_of_pos hb (1 - φ)
    have h1 : a ^ φ * b ^ (1 - φ) = 1 := by
      have : (φ * S) ^ φ * ((1 - φ) * S) ^ (1 - φ) * (a ^ φ * b ^ (1 - φ)) =
          (φ * S) ^ φ * ((1 - φ) * S) ^ (1 - φ) * 1 := by linear_combination h'
      exact mul_left_cancel₀ (by positivity) this
    have ha0 : 0 ≤ a := div_nonneg hx0 ha.le
    have hb0 : 0 ≤ b := div_nonneg (by linarith) hb.le
    have h1φ' : 0 < 1 - φ := by linarith
    have heq := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos (Finset.univ : Finset (Fin 2))
      ![φ, 1 - φ] ![a, b] (by intro i _; fin_cases i; exacts [hφ0, h1φ'])
      (by simp) (by intro i _; fin_cases i; exacts [ha0, hb0])).1
      (by simp [Fin.prod_univ_two, Fin.sum_univ_two, h1, hsum])
    have hab : a = b := by simpa using heq 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
    have : a = 1 := by rw [← hab] at hsum; linarith
    rw [← hxa, this, mul_one]
  · rintro rfl
    congr 2
    ring

/-- LS, (29.3.10), p. 1215: subject to `S = (E − U) + J` with `E − U, J ≥ 0`, the Nash product
`(E − U)^φJ^{1−φ}` is maximised exactly at `E − U = φS`, `J = (1 − φ)S`. -/
theorem eq_29_3_10 {φ S : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (hS : 0 < S) :
    (∀ eu j, 0 ≤ eu → 0 ≤ j → eu + j = S →
      eu ^ φ * j ^ (1 - φ) ≤ (φ * S) ^ φ * ((1 - φ) * S) ^ (1 - φ)) ∧
    (∀ eu j, 0 ≤ eu → 0 ≤ j → eu + j = S →
      eu ^ φ * j ^ (1 - φ) = (φ * S) ^ φ * ((1 - φ) * S) ^ (1 - φ) →
        eu = φ * S ∧ j = (1 - φ) * S) := by
  refine ⟨fun eu j h0 hj hs ↦ ?_, fun eu j h0 hj hs heq ↦ ?_⟩
  · have : j = S - eu := by linarith
    rw [this]
    exact nash_le hφ0 hφ1 hS h0 (by linarith)
  · have hj' : j = S - eu := by linarith
    rw [hj'] at heq
    have := (nash_eq_iff hφ0 hφ1 hS h0 (by linarith)).1 heq
    exact ⟨this, by rw [hj', this]; ring⟩

/-- LS, (29.3.11), p. 1215: from (29.3.3) with `V = 0`, (29.3.7) and the split (29.3.10),
`w = rU/(1 + r) + φ(y − rU/(1 + r))`. -/
theorem eq_29_3_11 {r s φ y w U E J S : ℝ} (hr : 0 < r) (hs0 : 0 ≤ s)
    (h3 : J = y - w + 1 / (1 + r) * (s * 0 + (1 - s) * J))
    (h7 : E = w + 1 / (1 + r) * (s * U + (1 - s) * E))
    (h10a : E - U = φ * S) (h10b : J = (1 - φ) * S) :
    w = r / (1 + r) * U + φ * (y - r / (1 + r) * U) := by
  have hr1 : (0 : ℝ) < 1 + r := by linarith
  have hk : (0 : ℝ) < r + s := by linarith
  have hE : (E - U) * (r + s) = (1 + r) * w - r * U := by
    field_simp at h7; linear_combination h7
  have hJ : J * (r + s) = (1 + r) * (y - w) := by
    field_simp at h3; linear_combination h3
  have hsplit : (1 - φ) * (E - U) = φ * J := by rw [h10a, h10b]; ring
  have : (1 - φ) * ((1 + r) * w - r * U) = φ * ((1 + r) * (y - w)) := by
    rw [← hE, ← hJ]; linear_combination (r + s) * hsplit
  field_simp
  linear_combination this

/-- LS, (29.3.12), p. 1216: from (29.3.8), the split (29.3.10) and (29.3.5),
`rU/(1 + r) = z + φθc/(1 − φ)`. -/
theorem eq_29_3_12 {r φ z c θ q U E J S : ℝ} (hr : 0 < 1 + r) (hφ1 : φ < 1) (hq : 0 < q)
    (h8 : U = z + 1 / (1 + r) * (θ * q * E + (1 - θ * q) * U))
    (h10a : E - U = φ * S) (h10b : J = (1 - φ) * S) (h5 : J = c / (1 / (1 + r) * q)) :
    r / (1 + r) * U = z + φ * θ * c / (1 - φ) := by
  have h1φ : 0 < 1 - φ := by linarith
  have h1φ' : (1 - φ) ≠ 0 := by linarith
  have hr' := hr.ne'
  have hEU : E - U = φ / (1 - φ) * (c * (1 + r) / q) := by
    rw [h10a, show S = J / (1 - φ) by rw [h10b]; field_simp, h5]
    field_simp
  have h8' : r * U = (1 + r) * z + θ * q * (E - U) := by
    have := h8
    field_simp at this
    linear_combination this
  have key : r * U = (1 + r) * (z + φ * θ * c / (1 - φ)) := by
    rw [h8', hEU]; field_simp
  rw [div_mul_eq_mul_div, key]
  field_simp

/-- LS, (29.3.13), p. 1216: substituting (29.3.12) into (29.3.11), `w = z + φ(y − z + θc)`. -/
theorem eq_29_3_13 {φ y z c θ w a : ℝ} (hφ1 : φ < 1) (h11 : w = a + φ * (y - a))
    (h12 : a = z + φ * θ * c / (1 - φ)) : w = z + φ * (y - z + θ * c) := by
  have : (1 - φ) ≠ 0 := by linarith
  rw [h11, h12]
  field_simp
  ring

/-- LS, (29.3.14), p. 1216: the two wage equations (29.3.6) and (29.3.13) hold together iff
`y − z = (r + s + φθq(θ))c/((1 − φ)q(θ))` (given (29.3.13)). -/
theorem eq_29_3_14 {r s φ y z c θ q w : ℝ} (hφ1 : φ < 1) (hq : 0 < q)
    (h13 : w = z + φ * (y - z + θ * c)) :
    w = y - (r + s) / q * c ↔ y - z = (r + s + φ * θ * q) * c / ((1 - φ) * q) := by
  have : (1 - φ) ≠ 0 := by linarith
  rw [h13, eq_div_iff (by positivity)]
  constructor
  · intro h; field_simp at h; linarith
  · intro h; field_simp; linarith

/-- The Cobb–Douglas right side of (29.3.14):
`(r + s + φθq(θ))c/((1 − φ)q(θ)) = c/(1 − φ) · ((r + s)θᵅ/A + φθ)`. -/
theorem mp_cd_rhs {A α r s φ c θ : ℝ} (hA : 0 < A) (hφ1 : φ < 1) (hθ : 0 < θ) :
    (r + s + φ * θ * cdq A α θ) * c / ((1 - φ) * cdq A α θ) =
      c / (1 - φ) * ((r + s) / A * θ ^ α + φ * θ) := by
  have h1φ : (1 - φ) ≠ 0 := by linarith
  have hp := Real.rpow_pos_of_pos hθ α
  simp only [cdq]
  rw [Real.rpow_neg hθ.le]
  field_simp

/-- The map `θ ↦ c/(1 − φ)((r + s)θᵅ/A + φθ)` is strictly increasing on `θ ≥ 0`. -/
theorem mp_cd_strictMono {A α r s φ c : ℝ} (hA : 0 < A) (hα : 0 < α) (hrs : 0 < r + s)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hc : 0 < c) :
    StrictMonoOn (fun θ ↦ c / (1 - φ) * ((r + s) / A * θ ^ α + φ * θ)) (Set.Ici 0) := by
  intro x hx y _ hxy
  have h1 : x ^ α < y ^ α := Real.rpow_lt_rpow hx hxy hα
  have h1φ : 0 < c / (1 - φ) := div_pos hc (by linarith)
  have h2 : 0 < (r + s) / A := div_pos hrs hA
  have h3 : φ * x ≤ φ * y := mul_le_mul_of_nonneg_left hxy.le hφ0
  have := mul_lt_mul_of_pos_left h1 h2
  exact mul_lt_mul_of_pos_left (by linarith) h1φ

/-- LS, (29.3.14), p. 1216, with Cobb–Douglas matching: if `y > z` there is **exactly one**
equilibrium tightness `θ > 0`. -/
theorem mp_cd_existsUnique {A α r s φ c y z : ℝ} (hA : 0 < A) (hα : 0 < α) (hrs : 0 < r + s)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hc : 0 < c) (hyz : z < y) :
    ∃! θ, 0 < θ ∧ y - z = (r + s + φ * θ * cdq A α θ) * c / ((1 - φ) * cdq A α θ) := by
  set G : ℝ → ℝ := fun θ ↦ c / (1 - φ) * ((r + s) / A * θ ^ α + φ * θ) with hG
  have hmono := mp_cd_strictMono hA hα hrs hφ0 hφ1 hc
  have hG0 : G 0 = 0 := by simp [hG, Real.zero_rpow hα.ne']
  set K := (y - z) * (1 - φ) * A / (c * (r + s)) with hK
  have hK0 : 0 < K := by
    have : 0 < 1 - φ := by linarith
    have : 0 < y - z := by linarith
    positivity
  set T := K ^ α⁻¹ with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos hK0 _
  have hTα : T ^ α = K := Real.rpow_inv_rpow hK0.le hα.ne'
  have hGT : y - z ≤ G T := by
    have h1φ : 0 < 1 - φ := by linarith
    simp only [hG, hTα, hK]
    have : c / (1 - φ) * ((r + s) / A * ((y - z) * (1 - φ) * A / (c * (r + s)))) = y - z := by
      field_simp
    have h2 : 0 ≤ c / (1 - φ) * (φ * T) := by positivity
    nlinarith
  have hcont : ContinuousOn G (Set.Icc 0 T) :=
    (continuous_const.mul ((continuous_const.mul (Real.continuous_rpow_const hα.le)).add
      (continuous_const.mul continuous_id))).continuousOn
  obtain ⟨θ, hθI, hθ⟩ := intermediate_value_Icc hT0.le hcont ⟨by rw [hG0]; linarith, hGT⟩
  have hθ0 : 0 < θ := by
    rcases eq_or_lt_of_le hθI.1 with h | h
    · rw [← h, hG0] at hθ; linarith
    · exact h
  refine ⟨θ, ⟨hθ0, by rw [mp_cd_rhs hA hφ1 hθ0]; exact hθ.symm⟩, fun θ' ⟨hθ', h'⟩ ↦ ?_⟩
  rw [mp_cd_rhs hA hφ1 hθ'] at h'
  exact hmono.injOn (Set.mem_Ici.2 hθ'.le) (Set.mem_Ici.2 hθ0.le) (h'.symm.trans hθ.symm)

/-- LS, p. 1217: for fixed `θ > 0`, the right side of (29.3.14) is strictly increasing in `φ`. -/
theorem mp_rhs_strictMono_phi {r s c θ q φ φ' : ℝ} (hrs : 0 < r + s) (hc : 0 < c)
    (hθ : 0 < θ) (hq : 0 < q) (hφφ' : φ < φ') (hφ'1 : φ' < 1) :
    (r + s + φ * θ * q) * c / ((1 - φ) * q) < (r + s + φ' * θ * q) * c / ((1 - φ') * q) := by
  have h1 : 0 < 1 - φ := by linarith
  have h2 : 0 < 1 - φ' := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < (φ' - φ) * (r + s + θ * q) * c * q := by
    have : 0 < φ' - φ := by linarith
    positivity
  nlinarith

/-- LS, p. 1217: with Cobb–Douglas matching the equilibrium tightness is **strictly decreasing
in the bargaining weight `φ`**. -/
theorem mp_theta_anti_phi {A α r s c y z φ φ' θ θ' : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hrs : 0 < r + s) (hc : 0 < c) (hφ0 : 0 ≤ φ) (hφφ' : φ < φ') (hφ'1 : φ' < 1)
    (hθ : 0 < θ) (hθ' : 0 < θ')
    (h : y - z = (r + s + φ * θ * cdq A α θ) * c / ((1 - φ) * cdq A α θ))
    (h' : y - z = (r + s + φ' * θ' * cdq A α θ') * c / ((1 - φ') * cdq A α θ')) : θ' < θ := by
  by_contra hcon
  have hle : θ ≤ θ' := not_lt.1 hcon
  have hq : 0 < cdq A α θ := mul_pos hA (Real.rpow_pos_of_pos hθ _)
  have h1 := mp_rhs_strictMono_phi hrs hc hθ hq hφφ' hφ'1
  have hmono := (mp_cd_strictMono hA hα hrs (hφ0.trans hφφ'.le) hφ'1 hc).monotoneOn
    (Set.mem_Ici.2 hθ.le) (Set.mem_Ici.2 hθ'.le) hle
  rw [mp_cd_rhs hA hφ'1 hθ] at h1
  rw [mp_cd_rhs hA hφ'1 hθ'] at h'
  linarith

/-- Exercise 29.8(d) and p. 1216: with Cobb–Douglas matching the equilibrium tightness is
**strictly increasing in productivity `y`**. -/
theorem mp_theta_mono_y {A α r s c z φ y y' θ θ' : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hrs : 0 < r + s) (hc : 0 < c) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hθ : 0 < θ) (hθ' : 0 < θ')
    (hyy' : y < y') (h : y - z = (r + s + φ * θ * cdq A α θ) * c / ((1 - φ) * cdq A α θ))
    (h' : y' - z = (r + s + φ * θ' * cdq A α θ') * c / ((1 - φ) * cdq A α θ')) : θ < θ' := by
  rw [mp_cd_rhs hA hφ1 hθ] at h
  rw [mp_cd_rhs hA hφ1 hθ'] at h'
  by_contra hcon
  have := (mp_cd_strictMono hA hα hrs hφ0 hφ1 hc).monotoneOn (Set.mem_Ici.2 hθ'.le)
    (Set.mem_Ici.2 hθ.le) (not_lt.1 hcon)
  linarith

/-- LS, (29.3.16)-(29.3.17), p. 1217: the derivative of the period-`t` Lagrangian term
`βᵗ[yn + z(1 − n) − cv] + λ[(1 − s)n + q(v/(1 − n))v − n′]` with respect to `v` is
`−βᵗc + λ[q′(θ)θ + q(θ)]`, `θ = v/(1 − n)`. -/
theorem eq_29_3_17 {q : ℝ → ℝ} {q' β y z c s lam n n' v : ℝ} (t : ℕ) (hn : n ≠ 1)
    (hq : HasDerivAt q q' (v / (1 - n))) :
    HasDerivAt (fun x ↦ β ^ t * (y * n + z * (1 - n) - c * x) +
        lam * ((1 - s) * n + q (x / (1 - n)) * x - n'))
      (-β ^ t * c + lam * (q' * (v / (1 - n)) + q (v / (1 - n)))) v := by
  have h1n : (1 - n) ≠ 0 := sub_ne_zero.2 (Ne.symm hn)
  have hθ : HasDerivAt (fun x ↦ x / (1 - n)) (1 / (1 - n)) v := (hasDerivAt_id' v).div_const _
  have hprod := (hq.comp v hθ).mul (hasDerivAt_id' v)
  have h1 : HasDerivAt (fun x ↦ β ^ t * (y * n + z * (1 - n) - c * x)) (β ^ t * -(c * 1)) v :=
    (((hasDerivAt_id' v).const_mul c).const_sub (y * n + z * (1 - n))).const_mul (β ^ t)
  have h2 := ((hprod.const_add ((1 - s) * n)).sub_const n').const_mul lam
  refine (h1.add h2).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp

/-- LS, (29.3.18), p. 1217: the derivative with respect to `n_{t+1}` of the terms of the
Lagrangian containing it, `−λ_t n + βᵗ⁺¹[yn + z(1 − n) − cv′] + λ_{t+1}[(1 − s)n +
q(v′/(1 − n))v′ − n″]`, is `−λ_t + βᵗ⁺¹(y − z) + λ_{t+1}[(1 − s) + q′(θ′)θ′²]`,
`θ′ = v′/(1 − n)`. -/
theorem eq_29_3_18 {q : ℝ → ℝ} {q' β y z c s lam lam' n v' n'' : ℝ} (t : ℕ) (hn : n ≠ 1)
    (hq : HasDerivAt q q' (v' / (1 - n))) :
    HasDerivAt (fun m ↦ -lam * m + β ^ (t + 1) * (y * m + z * (1 - m) - c * v') +
        lam' * ((1 - s) * m + q (v' / (1 - m)) * v' - n''))
      (-lam + β ^ (t + 1) * (y - z) + lam' * ((1 - s) + q' * (v' / (1 - n)) ^ 2)) n := by
  have h1n : (1 - n) ≠ 0 := sub_ne_zero.2 (Ne.symm hn)
  have hθ : HasDerivAt (fun m ↦ v' / (1 - m)) (v' / (1 - n) ^ 2) n := by
    have := ((hasDerivAt_id n).const_sub 1).inv h1n
    convert this.const_mul v' using 1
    · funext m; simp [div_eq_mul_inv]
    · simp only [id]; field_simp
  have hqc := (hq.comp n hθ).mul_const v'
  have h1 : HasDerivAt (fun m ↦ -lam * m) (-lam * 1) n := (hasDerivAt_id' n).const_mul (-lam)
  have h2 : HasDerivAt (fun m ↦ β ^ (t + 1) * (y * m + z * (1 - m) - c * v'))
      (β ^ (t + 1) * (y * 1 + z * -1)) n :=
    ((((hasDerivAt_id' n).const_mul y).add (((hasDerivAt_id' n).const_sub 1).const_mul
      z)).sub_const (c * v')).const_mul (β ^ (t + 1))
  have h3 : HasDerivAt (fun m ↦ lam' * ((1 - s) * m + q (v' / (1 - m)) * v' - n''))
      (lam' * ((1 - s) * 1 + q' * (v' / (1 - n) ^ 2) * v')) n :=
    ((((hasDerivAt_id' n).const_mul (1 - s)).add hqc).sub_const n'').const_mul lam'
  refine ((h1.add h2).add h3).congr_deriv ?_
  field_simp
  ring

/-- LS, (29.3.19), p. 1217: at a stationary solution, `λ_t = βᵗλ`, the first-order conditions
(29.3.17)-(29.3.18) with `q′(θ)θ = −αq(θ)` and `β = 1/(1 + r)` give
`y − z = (r + s + αθq(θ))c/((1 − α)q(θ))`. -/
theorem eq_29_3_19 {r s α y z c θ q q' lam : ℝ} (t : ℕ) (hr : 0 < 1 + r) (hα1 : α < 1)
    (hq : 0 < q) (hel : q' * θ = -α * q)
    (h17 : -(1 / (1 + r)) ^ t * c + (1 / (1 + r)) ^ t * lam * (q' * θ + q) = 0)
    (h18 : -((1 / (1 + r)) ^ t * lam) + (1 / (1 + r)) ^ (t + 1) * (y - z) +
      (1 / (1 + r)) ^ (t + 1) * lam * ((1 - s) + q' * θ ^ 2) = 0) :
    y - z = (r + s + α * θ * q) * c / ((1 - α) * q) := by
  have hb : 0 < (1 / (1 + r)) ^ t := by positivity
  set B := (1 / (1 + r)) ^ t with hB
  have hβr : 1 / (1 + r) * (1 + r) = 1 := by field_simp
  have h17' : lam * (1 - α) * q - c = 0 := by
    have : B * (lam * (1 - α) * q - c) = 0 := by linear_combination h17 - B * lam * hel
    exact (mul_eq_zero.1 this).resolve_left hb.ne'
  have h18' : -(1 + r) * lam + (y - z) + lam * ((1 - s) - α * θ * q) = 0 := by
    rw [pow_succ] at h18
    have : B * (1 / (1 + r)) * (-(1 + r) * lam + (y - z) + lam * ((1 - s) - α * θ * q)) = 0 := by
      linear_combination h18 - B * (1 / (1 + r)) * lam * θ * hel - B * lam * hβr
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · exact h
  have h1α : 0 < 1 - α := by linarith
  rw [eq_div_iff (by positivity)]
  linear_combination (1 - α) * q * h18' + (r + s + α * θ * q) * h17'

/-- LS, p. 1217, **Hosios**: if `θ` solves both the equilibrium condition (29.3.14) and the
planner's condition (29.3.19), then `φ = α`. -/
theorem mp_hosios {r s c θ q φ α y z : ℝ} (hrs : 0 < r + s) (hc : 0 < c) (hθ : 0 < θ)
    (hq : 0 < q) (hφ1 : φ < 1) (hα1 : α < 1)
    (he : y - z = (r + s + φ * θ * q) * c / ((1 - φ) * q))
    (hp : y - z = (r + s + α * θ * q) * c / ((1 - α) * q)) : φ = α := by
  rcases lt_trichotomy φ α with h | h | h
  · have := mp_rhs_strictMono_phi hrs hc hθ hq h hα1; linarith
  · exact h
  · have := mp_rhs_strictMono_phi hrs hc hθ hq h hφ1; linarith

/-- LS, p. 1217, **Hosios with Cobb–Douglas matching**: let `θₑ` solve (29.3.14) and `θₚ` solve
(29.3.19). Then `θₑ = θₚ` iff `φ = α`; if `φ > α` the equilibrium has too few vacancies
(`θₑ < θₚ`), and if `φ < α` too many (`θₑ > θₚ`). -/
theorem mp_hosios_cd {A α r s c y z φ θe θp : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hrs : 0 < r + s) (hc : 0 < c) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (he0 : 0 < θe) (hp0 : 0 < θp)
    (he : y - z = (r + s + φ * θe * cdq A α θe) * c / ((1 - φ) * cdq A α θe))
    (hp : y - z = (r + s + α * θp * cdq A α θp) * c / ((1 - α) * cdq A α θp)) :
    (θe = θp ↔ φ = α) ∧ (α < φ → θe < θp) ∧ (φ < α → θp < θe) := by
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h] at he
    exact mp_hosios hrs hc hp0 (mul_pos hA (Real.rpow_pos_of_pos hp0 _)) hφ1 hα1 he hp
  · subst h
    obtain ⟨θ, -, huniq⟩ := mp_cd_existsUnique (y := y) (z := z) hA hα0 hrs hφ0 hφ1 hc (by
      have := mp_cd_rhs (r := r) (s := s) (c := c) hA hφ1 he0 (α := φ)
      have : 0 < c / (1 - φ) * ((r + s) / A * θe ^ φ + φ * θe) := by
        have : 0 < 1 - φ := by linarith
        positivity
      linarith)
    rw [huniq θe ⟨he0, he⟩, huniq θp ⟨hp0, hp⟩]
  · exact mp_theta_anti_phi hA hα0 hrs hc hα0.le h hφ1 hp0 he0 hp he
  · exact mp_theta_anti_phi hA hα0 hrs hc hφ0 h hα1 he0 hp0 he hp

/-- LS, p. 1217: the indifference curves of (29.3.12) in `(φ, θ)` space: on
`z + φθc/(1 − φ) = K`, `θ(φ) = (K − z)(1 − φ)/(φc)` and `∂θ/∂φ = −θ/(φ(1 − φ))`. -/
theorem mp_slope_indiff {K z c φ : ℝ} (hc : c ≠ 0) (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    (∀ ψ, 0 < ψ → ψ < 1 →
      z + ψ * ((K - z) * (1 - ψ) / (ψ * c)) * c / (1 - ψ) = K) ∧
    HasDerivAt (fun ψ ↦ (K - z) * (1 - ψ) / (ψ * c))
      (-((K - z) * (1 - φ) / (φ * c)) / (φ * (1 - φ))) φ := by
  refine ⟨fun ψ h0 h1 ↦ ?_, ?_⟩
  · have : (1 - ψ) ≠ 0 := by linarith
    field_simp
    ring
  · have h1 : (1 - φ) ≠ 0 := by linarith
    have hn : HasDerivAt (fun ψ ↦ (K - z) * (1 - ψ)) ((K - z) * -1) φ :=
      ((hasDerivAt_id' φ).const_sub 1).const_mul (K - z)
    have hd : HasDerivAt (fun ψ ↦ ψ * c) (1 * c) φ := (hasDerivAt_id' φ).mul_const c
    refine (hn.div hd (mul_ne_zero hφ0.ne' hc)).congr_deriv ?_
    field_simp
    ring

/-- LS, p. 1217: the slope of the equilibrium locus (29.3.14) in `(φ, θ)` space by the implicit
function rule: if `θ(φ)` is differentiable and `(r + s)c/q(θ(φ)) + φθ(φ)c − (1 − φ)(y − z) = 0`
near `φ`, then `θ′(φ) = −(y − z + θc)/([φ − (r + s)q′(θ)q(θ)⁻²]c)`. -/
theorem mp_slope_eq {q θf : ℝ → ℝ} {q' θ' r s c y z φ : ℝ}
    (hθ : HasDerivAt θf θ' φ) (hq : HasDerivAt q q' (θf φ)) (hq0 : q (θf φ) ≠ 0)
    (hloc : ∀ᶠ ψ in 𝓝 φ, (r + s) * c / q (θf ψ) + ψ * θf ψ * c - (1 - ψ) * (y - z) = 0)
    (hden : (φ - (r + s) * q' / q (θf φ) ^ 2) * c ≠ 0) :
    θ' = -(y - z + θf φ * c) / ((φ - (r + s) * q' / q (θf φ) ^ 2) * c) := by
  have hcomp : HasDerivAt (fun ψ ↦ (r + s) * c / q (θf ψ) + ψ * θf ψ * c - (1 - ψ) * (y - z))
      ((r + s) * c * (-(q' * θ') / q (θf φ) ^ 2) + (1 * θf φ + φ * θ') * c - (-1) * (y - z))
      φ := by
    have h1 := ((hq.comp φ hθ).inv hq0).const_mul ((r + s) * c)
    have h2 := ((hasDerivAt_id φ).mul hθ).mul_const c
    have h3 := ((hasDerivAt_id φ).const_sub 1).mul_const (y - z)
    convert (h1.add h2).sub h3 using 1
    · funext ψ; simp [div_eq_mul_inv]
    · simp
  have hzero : HasDerivAt (fun ψ ↦ (r + s) * c / q (θf ψ) + ψ * θf ψ * c - (1 - ψ) * (y - z))
      0 φ := (hasDerivAt_const φ (0 : ℝ)).congr_of_eventuallyEq hloc
  have heq := hcomp.unique hzero
  rw [eq_div_iff hden]
  field_simp at heq ⊢
  linear_combination heq

/-- LS, (29.3.20), p. 1218: at a tangency of the two slopes, with `q′(θ) = −αq(θ)/θ`,
`y − z = ((r + s)α/φ + φθq(θ))c/((1 − φ)q(θ))`. -/
theorem eq_29_3_20 {r s c θ q φ α y z : ℝ} (hrs : 0 ≤ r + s) (hc : 0 < c) (hθ : 0 < θ)
    (hq : 0 < q) (hα : 0 ≤ α) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (hslope : -θ / (φ * (1 - φ)) =
      -(y - z + θ * c) / ((φ - (r + s) * (-α * q / θ) / q ^ 2) * c)) :
    y - z = ((r + s) * α / φ + φ * θ * q) * c / ((1 - φ) * q) := by
  have h1φ : 0 < 1 - φ := by linarith
  have hD : φ - (r + s) * (-α * q / θ) / q ^ 2 = φ + (r + s) * α / (θ * q) := by
    field_simp; ring
  rw [hD] at hslope
  have hDpos : 0 < φ + (r + s) * α / (θ * q) := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)] at hslope
  rw [eq_div_iff (by positivity)]
  field_simp at hslope ⊢
  nlinarith [hslope]

/-- LS, p. 1218: if the tangency condition (29.3.20) and the equilibrium condition (29.3.14) hold
at the same `(φ, θ)`, then `φ = α`: the worker strength that maximises the value of being
unemployed is the Hosios value. -/
theorem mp_tangency_hosios {r s c θ q φ α y z : ℝ} (hrs : 0 < r + s) (hc : 0 < c)
    (hq : 0 < q) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (h20 : y - z = ((r + s) * α / φ + φ * θ * q) * c / ((1 - φ) * q))
    (h14 : y - z = (r + s + φ * θ * q) * c / ((1 - φ) * q)) : φ = α := by
  have h1φ : 0 < 1 - φ := by linarith
  rw [h14, div_eq_div_iff (by positivity) (by positivity)] at h20
  field_simp at h20
  have : (r + s) * (φ - α) = 0 := by linear_combination h20
  linarith [(mul_eq_zero.1 this).resolve_left hrs.ne']

/-- LS, (29.3.21), p. 1219: the intermediary breaks even, `c = q(θ)β∑ₜβᵗ(1 − s)ᵗε`, iff
`ε = (r + s)c/q(θ)`, with `β = 1/(1 + r)`. -/
theorem eq_29_3_21 {r s c q ε : ℝ} (hr : 0 < r) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hq : 0 < q) :
    c = q * (1 / (1 + r)) * ∑' t : ℕ, (1 / (1 + r)) ^ t * (1 - s) ^ t * ε ↔
      ε = (r + s) / q * c := by
  have hr1 : (0 : ℝ) < 1 + r := by linarith
  have hρ0 : 0 ≤ 1 / (1 + r) * (1 - s) := by
    have : 0 ≤ 1 - s := by linarith
    positivity
  have hρ1 : 1 / (1 + r) * (1 - s) < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hr1]; linarith
  have hsum : ∑' t : ℕ, (1 / (1 + r)) ^ t * (1 - s) ^ t * ε =
      ε / (1 - 1 / (1 + r) * (1 - s)) := by
    simp_rw [← mul_pow]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hρ0 hρ1]
    ring
  rw [hsum]
  have hk : 0 < r + s := by linarith
  have : 1 - 1 / (1 + r) * (1 - s) = (r + s) / (1 + r) := by field_simp; ring
  rw [this]
  constructor <;> intro h
  · rw [h]; field_simp
  · rw [h]; field_simp

/-- LS, p. 1219: with the intermediary contract, `ỹ = y − ε`, (29.3.12), (29.3.14) and (29.3.21),
the Nash wage `w̃ = rU/(1 + r) + φ(ỹ − rU/(1 + r))` equals `rU/(1 + r) + φ·φ(r + s)c/((1 − φ)q)`,
exceeds the annuity value `rU/(1 + r)` when `φ > 0`, and `ỹ − w̃ = φ(r + s)c/q = φε > 0`. -/
theorem mp_wtilde {r s φ y z c θ q a ε yt wt : ℝ} (hrs : 0 < r + s) (hc : 0 < c) (hq : 0 < q)
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (h12 : a = z + φ * θ * c / (1 - φ))
    (h14 : y - z = (r + s + φ * θ * q) * c / ((1 - φ) * q)) (h21 : ε = (r + s) / q * c)
    (hyt : yt = y - ε) (hwt : wt = a + φ * (yt - a)) :
    wt = a + φ * (φ * (r + s) / ((1 - φ) * q) * c) ∧ a < wt ∧
      yt - wt = φ * (r + s) / q * c ∧ yt - wt = φ * ε ∧ 0 < yt - wt := by
  have h1φ : 0 < 1 - φ := by linarith
  have hya : yt - a = φ * (r + s) / ((1 - φ) * q) * c := by
    rw [hyt, h21, h12]
    have : y = z + (r + s + φ * θ * q) * c / ((1 - φ) * q) := by linarith
    rw [this]
    field_simp
    ring
  have hpos : 0 < φ * (r + s) / ((1 - φ) * q) * c := by positivity
  refine ⟨by rw [hwt, hya], ?_, ?_, ?_, ?_⟩
  · rw [hwt, hya]; nlinarith
  · rw [hwt]
    have : yt - (a + φ * (yt - a)) = (1 - φ) * (yt - a) := by ring
    rw [this, hya]
    field_simp
  · rw [hwt, h21]
    have : yt - (a + φ * (yt - a)) = (1 - φ) * (yt - a) := by ring
    rw [this, hya]
    field_simp
  · rw [hwt]
    have : yt - (a + φ * (yt - a)) = (1 - φ) * (yt - a) := by ring
    rw [this, hya]
    positivity

end LS.SearchMatchingLotteries
