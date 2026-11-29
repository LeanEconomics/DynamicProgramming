/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchMatchingLotteries.Heterogeneous

/-!
# The allocating role of wages: separate markets and wage announcements

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.4.3-29.4.4,
pp. 1224-1227.

Each job type `i` has its own market with tightness `θᵢ` and vacancy-filling probability
`qᵢ = q(θᵢ)`; a worker searches in one market at a time and the value of unemployment `U` is
the same in all of them.

* §29.4.3: (29.4.18)-(29.4.20) (`eq_29_4_18`, `eq_29_4_19`, `eq_29_4_20`); the planner's
  derivative in `uᵢ` and the stationary first-order conditions giving (29.4.21)
  (`sep_u_deriv`, `eq_29_4_21`); `φ = α` iff efficient (`het_separate_hosios`); efficient wages
  differ across markets for identical workers (`sep_wage_diff`).
* §29.4.4 (Moen): (29.4.22), the present value of a vacancy, the first-order condition in `θ̃`
  and (29.4.23) (`eq_29_4_22`, `moen_pv`, `moen_foc`, `eq_29_4_23`); with Cobb–Douglas matching
  the right side of (29.4.23) is strictly decreasing in `θ̃` (`moen_rhs_strictAnti`), so
  `θ̃ = θᵢ` (`moen_unique`).
-/


namespace LS.SearchMatchingLotteries

open Filter Topology

/-- LS, (29.4.18), p. 1224: in market `i`, `wᵢ = φyᵢ + (1 − φ)rU/(1 + r)` ((29.3.11) for that
market). -/
theorem eq_29_4_18 {r s φ y w U E J S : ℝ} (hr : 0 < r) (hs0 : 0 ≤ s)
    (h1 : J = y - w + 1 / (1 + r) * (s * 0 + (1 - s) * J))
    (h3 : E = w + 1 / (1 + r) * (s * U + (1 - s) * E))
    (h10a : E - U = φ * S) (h10b : J = (1 - φ) * S) :
    w = φ * y + (1 - φ) * (r / (1 + r)) * U := by
  rw [eq_29_3_11 hr hs0 h1 h3 h10a h10b]
  ring

/-- LS, (29.4.17) and (29.4.19), p. 1225: with (29.4.17), `U = z + β{θᵢq(θᵢ)Eᵢ + [1 −
θᵢq(θᵢ)]U}`, the split and zero profits, `rU/(1 + r) = z + φθᵢCᵢ′(vᵢ)/(1 − φ)`. -/
theorem eq_29_4_19 {r φ z Cp θ q U E J S : ℝ} (hr : 0 < 1 + r) (hφ1 : φ < 1) (hq : 0 < q)
    (h17 : U = z + 1 / (1 + r) * (θ * q * E + (1 - θ * q) * U))
    (h10a : E - U = φ * S) (h10b : J = (1 - φ) * S) (h5 : J = Cp / (1 / (1 + r) * q)) :
    r / (1 + r) * U = z + φ * θ * Cp / (1 - φ) :=
  eq_29_3_12 hr hφ1 hq h17 h10a h10b h5

/-- LS, (29.4.20), p. 1225: equating (29.4.5) for market `i` with the wage implied by
(29.4.18)-(29.4.19): `yᵢ − z = (r + s + φθᵢq(θᵢ))Cᵢ′/((1 − φ)q(θᵢ))`. -/
theorem eq_29_4_20 {r s φ y z Cp θ q w a : ℝ} (hφ1 : φ < 1) (hq : 0 < q)
    (h5 : w = y - (r + s) / q * Cp) (h18 : w = φ * y + (1 - φ) * a)
    (h19 : a = z + φ * θ * Cp / (1 - φ)) :
    y - z = (r + s + φ * θ * q) * Cp / ((1 - φ) * q) := by
  have h13 := eq_29_3_13 (w := w) (y := y) (a := a) hφ1 (by rw [h18]; ring) h19
  exact (eq_29_3_14 hφ1 hq h13).1 h5

/-- LS, p. 1225: the planner's constraint `n′ = (1 − s)n + q(v/u)v` has derivative
`−q′(θ)θ²` in `u` (`θ = v/u`). -/
theorem sep_u_deriv {q : ℝ → ℝ} {q' u v : ℝ} (hu : u ≠ 0) (hq : HasDerivAt q q' (v / u)) :
    HasDerivAt (fun x ↦ q (v / x) * v) (-q' * (v / u) ^ 2) u := by
  have hθ : HasDerivAt (fun x ↦ v / x) (-(v / u ^ 2)) u := by
    have := (hasDerivAt_inv hu).const_mul v
    refine (this.congr_deriv (by field_simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ ?_)
    simp [div_eq_mul_inv]
  refine ((hq.comp u hθ).mul_const v).congr_deriv ?_
  field_simp

/-- LS, (29.4.21), p. 1225: at a stationary solution (`λₜ = βᵗλ`, `μₜ = βᵗμ`) the planner's
first-order conditions in `vᵢ`, `uᵢ` and `nᵢ`, with multiplier `μ` on `1 = ∑ⱼ(uⱼ + nⱼ)` and
`q′θ = −αq`, give `yᵢ − z = (r + s + αθᵢq(θᵢ))Cᵢ′/((1 − α)q(θᵢ))` and
`μ = λᵢαθᵢq(θᵢ)` in every market. -/
theorem eq_29_4_21 {r s α y z θ q q' Cp lam μ : ℝ} (t : ℕ) (hr : 0 < 1 + r) (hα1 : α < 1)
    (hq : 0 < q) (hel : q' * θ = -α * q)
    (hv : -(1 / (1 + r)) ^ t * Cp + (1 / (1 + r)) ^ t * lam * (q' * θ + q) = 0)
    (hu : (1 / (1 + r)) ^ t * lam * (-q' * θ ^ 2) - (1 / (1 + r)) ^ t * μ = 0)
    (hn : -((1 / (1 + r)) ^ t * lam) + (1 / (1 + r)) ^ (t + 1) * (y - z) +
      (1 / (1 + r)) ^ (t + 1) * lam * (1 - s) - (1 / (1 + r)) ^ (t + 1) * μ = 0) :
    y - z = (r + s + α * θ * q) * Cp / ((1 - α) * q) ∧ μ = lam * α * θ * q := by
  set B := (1 / (1 + r)) ^ t with hB
  have hb : 0 < B := by positivity
  have hμ : μ = lam * α * θ * q := by
    have : B * (μ - lam * α * θ * q) = 0 := by linear_combination -hu - B * lam * θ * hel
    linarith [(mul_eq_zero.1 this).resolve_left hb.ne']
  refine ⟨?_, hμ⟩
  have hβr : 1 / (1 + r) * (1 + r) = 1 := by field_simp
  have hv' : lam * (1 - α) * q - Cp = 0 := by
    have : B * (lam * (1 - α) * q - Cp) = 0 := by linear_combination hv - B * lam * hel
    exact (mul_eq_zero.1 this).resolve_left hb.ne'
  have hn' : -(1 + r) * lam + (y - z) + lam * (1 - s) - μ = 0 := by
    rw [pow_succ] at hn
    have : B * (1 / (1 + r)) * (-(1 + r) * lam + (y - z) + lam * (1 - s) - μ) = 0 := by
      linear_combination hn - B * lam * hβr
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · exact h
  have h1α : 0 < 1 - α := by linarith
  rw [eq_div_iff (by positivity)]
  rw [hμ] at hn'
  linear_combination (1 - α) * q * hn' + (r + s + α * θ * q) * hv'

/-- LS, p. 1225: "the social optimum can be attained with `φ = α` as long as different types of
jobs are sorted into separate markets": (29.4.20) and (29.4.21) hold at the same `(θᵢ, Cᵢ′)` iff
`φ = α`. -/
theorem het_separate_hosios {r s φ α y z θ q Cp : ℝ} (hrs : 0 < r + s) (hC : 0 < Cp)
    (hθ : 0 < θ) (hq : 0 < q) (hφ1 : φ < 1) (hα1 : α < 1)
    (h20 : y - z = (r + s + φ * θ * q) * Cp / ((1 - φ) * q)) :
    y - z = (r + s + α * θ * q) * Cp / ((1 - α) * q) ↔ φ = α :=
  ⟨fun h21 ↦ mp_hosios hrs hC hθ hq hφ1 hα1 h20 h21, fun h ↦ h ▸ h20⟩

/-- LS, p. 1225: socially optimal wages (29.4.18) with `φ = α` differ across markets for ex ante
identical workers: `wᵢ − wⱼ = α(yᵢ − yⱼ) ≠ 0` when `α > 0` and `yᵢ ≠ yⱼ`. -/
theorem sep_wage_diff {α a yi yj wi wj : ℝ} (hα : 0 < α) (hy : yi ≠ yj)
    (hi : wi = α * yi + (1 - α) * a) (hj : wj = α * yj + (1 - α) * a) :
    wi - wj = α * (yi - yj) ∧ wi ≠ wj := by
  have h : wi - wj = α * (yi - yj) := by rw [hi, hj]; ring
  refine ⟨h, fun he ↦ ?_⟩
  rw [he, sub_self] at h
  rcases mul_eq_zero.1 h.symm with h' | h'
  · exact hα.ne' h'
  · exact hy (sub_eq_zero.1 h')

/-- LS, (29.4.22), p. 1226: combining (29.4.3) and (29.4.17) for a market with wage `w̃` and
tightness `θ̃` (`q̃ = q(θ̃)`) that gives the worker the economy-wide `U`:
`w̃ = rU/(1 + r) + (r + s)/(θ̃q̃) [rU/(1 + r) − z]`. -/
theorem eq_29_4_22 {r s z θt qt wt U Et : ℝ} (hr : 0 < 1 + r) (hθq : 0 < θt * qt)
    (h3 : Et = wt + 1 / (1 + r) * (s * U + (1 - s) * Et))
    (h17 : U = z + 1 / (1 + r) * (θt * qt * Et + (1 - θt * qt) * U)) :
    wt = r / (1 + r) * U + (r + s) / (θt * qt) * (r / (1 + r) * U - z) := by
  have := hr.ne'
  have hE : (Et - U) * (r + s) = (1 + r) * wt - r * U := by
    field_simp at h3; linear_combination h3
  have hU : r * U = (1 + r) * z + θt * qt * (Et - U) := by
    field_simp at h17; linear_combination h17
  have hEU : Et - U = (r * U - (1 + r) * z) / (θt * qt) := by
    rw [eq_div_iff hθq.ne']; linarith
  rw [hEU] at hE
  field_simp at hE ⊢
  linear_combination -hE

/-- LS, p. 1226: the present value of posting a type-`i` vacancy for one period in market
`(w̃, θ̃)`: `−Cᵢ′ + q(θ̃)β∑ₜβᵗ(1 − s)ᵗ(yᵢ − w̃) = −Cᵢ′ + q(θ̃)(yᵢ − w̃)/(r + s)`. -/
theorem moen_pv {r s Cp qt y wt : ℝ} (hr : 0 < r) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    -Cp + qt * (1 / (1 + r)) * ∑' t : ℕ, (1 / (1 + r)) ^ t * (1 - s) ^ t * (y - wt) =
      -Cp + qt * (y - wt) / (r + s) := by
  have hr1 : (0 : ℝ) < 1 + r := by linarith
  have hρ0 : 0 ≤ 1 / (1 + r) * (1 - s) := by
    have : 0 ≤ 1 - s := by linarith
    positivity
  have hρ1 : 1 / (1 + r) * (1 - s) < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hr1]; linarith
  have hsum : ∑' t : ℕ, (1 / (1 + r)) ^ t * (1 - s) ^ t * (y - wt) =
      (y - wt) / (1 - 1 / (1 + r) * (1 - s)) := by
    simp_rw [← mul_pow]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hρ0 hρ1]
    ring
  rw [hsum]
  have hk : 0 < r + s := by linarith
  have : 1 - 1 / (1 + r) * (1 - s) = (r + s) / (1 + r) := by field_simp; ring
  rw [this]
  field_simp

/-- LS, p. 1226: substituting (29.4.22) (with `a = rU/(1 + r)`) into the present value gives
`−Cᵢ′ + q(θ̃)(yᵢ − a)/(r + s) − (a − z)/θ̃`, whose derivative in `θ̃` is
`q′(θ̃)yᵢ/(r + s) − z/θ̃² + [1/θ̃² − q′(θ̃)/(r + s)]a`. -/
theorem moen_foc {q : ℝ → ℝ} {q' r s Cp y z a θt : ℝ} (hrs : 0 < r + s) (hθ : θt ≠ 0)
    (hq0 : q θt ≠ 0) (hq : HasDerivAt q q' θt) :
    -Cp + q θt * (y - (a + (r + s) / (θt * q θt) * (a - z))) / (r + s) =
        -Cp + q θt * (y - a) / (r + s) - (a - z) / θt ∧
      HasDerivAt (fun x ↦ -Cp + q x * (y - a) / (r + s) - (a - z) / x)
        (q' * (y / (r + s)) - z / θt ^ 2 + (1 / θt ^ 2 - q' / (r + s)) * a) θt := by
  have := hrs.ne'
  refine ⟨by field_simp; ring, ?_⟩
  have h1 := ((hq.mul_const (y - a)).div_const (r + s)).const_add (-Cp)
  have h2 := (hasDerivAt_inv hθ).const_mul (a - z)
  refine ((h1.sub h2).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  · field_simp; ring
  · simp [div_eq_mul_inv]

/-- LS, (29.4.23), p. 1226: setting the derivative to zero, with `q′(θ̃) = −αq(θ̃)/θ̃` and the
conjectured `rU/(1 + r) = z + αθᵢCᵢ′/(1 − α)` ((29.4.19) with `φ = α`):
`yᵢ − z = (r + s + αθ̃q(θ̃))/((1 − α)q(θ̃)) · (θᵢ/θ̃) Cᵢ′`. -/
theorem eq_29_4_23 {r s α y z a Cp θi θt qt q' : ℝ} (hrs : 0 < r + s) (hα0 : 0 < α)
    (hα1 : α < 1) (hθt : 0 < θt) (hqt : 0 < qt) (hel : q' = -α * qt / θt)
    (ha : a = z + α * θi * Cp / (1 - α))
    (hfoc : q' * (y / (r + s)) - z / θt ^ 2 + (1 / θt ^ 2 - q' / (r + s)) * a = 0) :
    y - z = (r + s + α * θt * qt) / ((1 - α) * qt) * (θi / θt) * Cp := by
  have h1α : 0 < 1 - α := by linarith
  rw [hel, ha] at hfoc
  field_simp at hfoc
  have key : α * (θi * Cp * (r + s + α * θt * qt) - θt * qt * (1 - α) * (y - z)) = 0 := by
    linear_combination hfoc
  have := (mul_eq_zero.1 key).resolve_left hα0.ne'
  field_simp
  linear_combination -this

/-- With Cobb–Douglas matching, `θq(θ) = Aθ^{1−α}`. -/
theorem moen_theta_q {A α θ : ℝ} (hθ : 0 < θ) : θ * cdq A α θ = A * θ ^ (1 - α) := by
  simp only [cdq]
  rw [Real.rpow_sub hθ, Real.rpow_one, Real.rpow_neg hθ.le]
  field_simp

/-- LS, p. 1226: "the right side is strictly decreasing in `θ̃`" (Cobb–Douglas matching,
`Cᵢ′, θᵢ > 0`). -/
theorem moen_rhs_strictAnti {A α r s θi Cp : ℝ} (hA : 0 < A) (hα1 : α < 1) (hrs : 0 < r + s)
    (hθi : 0 < θi) (hC : 0 < Cp) :
    StrictAntiOn (fun θt ↦ (r + s + α * θt * cdq A α θt) / ((1 - α) * cdq A α θt) *
      (θi / θt) * Cp) (Set.Ioi 0) := by
  have h1α : 0 < 1 - α := by linarith
  have hform : ∀ θt, 0 < θt → (r + s + α * θt * cdq A α θt) / ((1 - α) * cdq A α θt) *
      (θi / θt) * Cp = θi * Cp / (1 - α) * ((r + s) / (A * θt ^ (1 - α)) + α) := by
    intro θt hθt
    have hq : 0 < cdq A α θt := mul_pos hA (Real.rpow_pos_of_pos hθt _)
    rw [← moen_theta_q hθt]
    field_simp
  intro x hx y hy hxy
  simp only
  rw [hform x hx, hform y hy]
  have hpx := Real.rpow_pos_of_pos (Set.mem_Ioi.1 hx) (1 - α)
  have hlt : x ^ (1 - α) < y ^ (1 - α) := Real.rpow_lt_rpow (Set.mem_Ioi.1 hx).le hxy h1α
  have : (r + s) / (A * y ^ (1 - α)) < (r + s) / (A * x ^ (1 - α)) :=
    div_lt_div_of_pos_left hrs (by positivity) (mul_lt_mul_of_pos_left hlt hA)
  have hK : 0 < θi * Cp / (1 - α) := by positivity
  nlinarith

/-- LS, p. 1226: with Cobb–Douglas matching, if `θ̃` solves (29.4.23) and `θᵢ` solves (29.4.21),
then `θ̃ = θᵢ`: firms freely announce the optimal wages. -/
theorem moen_unique {A α r s y z θi θt Cp : ℝ} (hA : 0 < A) (hα1 : α < 1) (hrs : 0 < r + s)
    (hθi : 0 < θi) (hθt : 0 < θt) (hC : 0 < Cp)
    (h23 : y - z = (r + s + α * θt * cdq A α θt) / ((1 - α) * cdq A α θt) * (θi / θt) * Cp)
    (h21 : y - z = (r + s + α * θi * cdq A α θi) * Cp / ((1 - α) * cdq A α θi)) :
    θt = θi := by
  have h21' : y - z = (r + s + α * θi * cdq A α θi) / ((1 - α) * cdq A α θi) *
      (θi / θi) * Cp := by
    rw [div_self hθi.ne', mul_one, h21]; ring
  exact (moen_rhs_strictAnti hA hα1 hrs hθi hC).injOn hθt hθi (h23.symm.trans h21')

end LS.SearchMatchingLotteries
