/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISLaborMarket.Statics
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# §1.6: capital

Pissarides, §1.6, pp. 23–26. The firm rents capital `k` per efficiency unit of labour in a perfect
second-hand market; `f` is output per efficiency unit, concave with derivative `f′`.

* `eq_1_27`: `r(J + pk) = pf(k) − δpk − w − λJ` (1.27) is (1.8) with `p` replaced by
  `p[f(k) − (r + δ)k]`, and gives `J = (p[f(k) − (r + δ)k] − w)/(r + λ)`.
* `eq_1_28`: `k > 0` maximises the job value `J(k)` iff `f′(k) = r + δ` (1.28), for concave `f`;
  `capital_mpl`: then `f(k) − (r + δ)k = f(k) − kf′(k)`, the marginal product of an efficiency
  unit of labour (p. 25).
* `eq_1_29`: with `f′` strictly decreasing (`f″ < 0`) the interest rate determines a unique `k`,
  lower at a higher `r`.
* `eq_1_31`: the asset equations with capital and the sharing rule give the wage equation
  `w = (1 − β)z + βp[f(k) − (r + δ)k + cθ]` (1.31) and the job creation condition (1.30).
* `eq_1_29_32`: the system (1.29)–(1.32) is recursive: given `k`, there is a unique
  `(u, θ, w)` solving (1.30)–(1.32) (p. 25).
* `capital_statics_p`: "the parametric effects ... are not altered by the introduction of
  capital" — the productivity effects of `statics_p` hold with capital.
* `capital_aggregates`: aggregate capital `L(1 − u)pk` and output `L(1 − u)pf(k)` (p. 25, with
  constant returns `F(K, pN) = pN f(K/pN)`).

Departure: the book's "product `p` is multiplied by `[f(k) − (r + δ)k]` in all expressions"
(p. 25) applies to output only; the hiring cost stays `pc`, as in (1.30)–(1.31).
-/

namespace Pissarides.LaborMarket

open Filter Topology

/-- Pissarides, (1.27), p. 24: `r(J + pk) = pf(k) − δpk − w − λJ` iff
`rJ = p[f(k) − (r + δ)k] − w − λJ` ((1.8) with `p` replaced by `p[f(k) − (r + δ)k]`, p. 25),
iff `J = (p[f(k) − (r + δ)k] − w)/(r + λ)`. -/
theorem eq_1_27 {r lam δ p w J k fk : ℝ} (hrl : r + lam ≠ 0) :
    (r * (J + p * k) = p * fk - δ * p * k - w - lam * J ↔
      r * J = p * (fk - (r + δ) * k) - w - lam * J) ∧
    (r * (J + p * k) = p * fk - δ * p * k - w - lam * J ↔
      J = (p * (fk - (r + δ) * k) - w) / (r + lam)) := by
  have h1 : r * (J + p * k) = p * fk - δ * p * k - w - lam * J ↔
      r * J = p * (fk - (r + δ) * k) - w - lam * J := by
    constructor <;> intro h <;> linarith
  refine ⟨h1, ?_⟩
  rw [h1, eq_div_iff hrl]
  constructor <;> intro h <;> linarith

/-- Pissarides, (1.28), p. 25: "The maximization of `J` with respect to `k` gives ...
`f′(k) = r + δ`": for `f` concave on `k > 0` with derivative `f′`, `p > 0` and `r + λ > 0`,
`k* > 0` maximises `J(k) = (p[f(k) − (r + δ)k] − w)/(r + λ)` over `k > 0` iff
`f′(k*) = r + δ`. -/
theorem eq_1_28 {f f' : ℝ → ℝ} {r lam δ p w k₀ : ℝ} (hrl : 0 < r + lam) (hp : 0 < p)
    (hconc : ConcaveOn ℝ (Set.Ioi 0) f) (hd : ∀ k > 0, HasDerivAt f (f' k) k) (hk₀ : 0 < k₀) :
    (∀ k > 0, (p * (f k - (r + δ) * k) - w) / (r + lam) ≤
        (p * (f k₀ - (r + δ) * k₀) - w) / (r + lam)) ↔ f' k₀ = r + δ := by
  set g : ℝ → ℝ := fun k => f k - (r + δ) * k with hg
  have hgd : ∀ k > 0, HasDerivAt g (f' k - (r + δ)) k := fun k hk => by
    have h := (hd k hk).sub ((hasDerivAt_id k).const_mul (r + δ))
    simp only [id, mul_one] at h
    exact h
  have hgc : ConcaveOn ℝ (Set.Ioi 0) g := by
    have hl : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun k => (r + δ) * k) :=
      (LinearMap.mul ℝ ℝ (r + δ)).convexOn (convex_Ioi 0)
    exact hconc.sub hl
  have hJ : ∀ k k' : ℝ, (p * g k - w) / (r + lam) ≤ (p * g k' - w) / (r + lam) ↔ g k ≤ g k' := by
    intro k k'
    rw [div_le_div_iff_of_pos_right hrl]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  have hJ' : ∀ k, (p * (f k - (r + δ) * k) - w) / (r + lam) = (p * g k - w) / (r + lam) :=
    fun _ => rfl
  simp only [hJ', hJ]
  constructor
  · intro hmax
    have hloc : IsLocalMax g k₀ := by
      filter_upwards [Ioi_mem_nhds hk₀] with k hk
      exact hmax k hk
    have := hloc.hasDerivAt_eq_zero (hgd k₀ hk₀)
    linarith
  · intro hfoc k hk
    have h0 : HasDerivAt g 0 k₀ := by
      have := hgd k₀ hk₀; rwa [hfoc, sub_self] at this
    rcases lt_trichotomy k k₀ with hlt | heq | hgt
    · have := hgc.le_slope_of_hasDerivAt (Set.mem_Ioi.mpr hk) (Set.mem_Ioi.mpr hk₀) hlt h0
      rw [slope_def_field] at this
      have hpos : 0 < k₀ - k := by linarith
      rw [le_div_iff₀ hpos] at this
      linarith
    · rw [heq]
    · have := hgc.slope_le_of_hasDerivAt (Set.mem_Ioi.mpr hk₀) (Set.mem_Ioi.mpr hk) hgt h0
      rw [slope_def_field] at this
      have hpos : 0 < k - k₀ := by linarith
      rw [div_le_iff₀ hpos] at this
      linarith

/-- Pissarides, p. 25: "with (1.28) holding, the term in the square brackets is the marginal
product of an efficiency unit of labor, `f(k) − kf′(k)`". -/
theorem capital_mpl {r δ k fk f'k : ℝ} (h28 : f'k = r + δ) :
    fk - (r + δ) * k = fk - k * f'k := by
  rw [h28]; ring

/-- Pissarides, (1.29), p. 25: "With knowledge of `r`, equation (1.29) gives the capital-labor
ratio": with `f′` strictly decreasing on `k > 0` (`f″ < 0`) at most one `k > 0` solves
`f′(k) = r + δ`, and a higher interest rate gives a lower `k`. -/
theorem eq_1_29 {f' : ℝ → ℝ} {δ r₁ r₂ k₁ k₂ : ℝ} (hanti : StrictAntiOn f' (Set.Ioi 0))
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (h₁ : f' k₁ = r₁ + δ) (h₂ : f' k₂ = r₂ + δ) :
    (r₁ = r₂ → k₁ = k₂) ∧ (r₁ < r₂ → k₂ < k₁) := by
  refine ⟨fun h => hanti.injOn hk₁ hk₂ (by rw [h₁, h₂, h]), fun h => ?_⟩
  by_contra hc
  have := hanti.antitoneOn hk₁ hk₂ (not_lt.mp hc)
  linarith

/-- Pissarides, (1.30)–(1.31), p. 25: with `y = f(k) − (r + δ)k`, the job value equation
`rJ = py − w − λJ` (the rearranged (1.27)), the worker equations (1.10)–(1.11), free entry
`J = pc/q(θ)` and the sharing rule (1.17) with `V = 0` give the job creation condition
`py − w − (r + λ)pc/q(θ) = 0` (1.30) and the wage equation `w = (1 − β)z + βp[y + cθ]` (1.31):
"the wage bargain is not affected by the introduction of capital". -/
theorem eq_1_31 {r lam β p c z θ qθ y w J W U : ℝ} (hβ1 : β < 1) (hq : 0 < qθ)
    (h27 : r * J = p * y - w - lam * J) (h7 : J = p * c / qθ)
    (h10 : r * U = z + θ * qθ * (W - U)) (h11 : r * W = w + lam * (U - W))
    (h17 : W - U = β * (J + W - 0 - U)) :
    p * y - w - (r + lam) * (p * c) / qθ = 0 ∧ w = (1 - β) * z + β * p * (y + c * θ) := by
  have h15 : r * W = w - lam * (W - U) := by linarith
  have h18 := eq_1_18 h27 h15 h17
  have h19 := eq_1_19 hβ1 hq h10 h17 h7
  have e : (r + lam) * (p * c) / qθ = r * J + lam * J := by rw [h7]; ring
  refine ⟨by linarith, ?_⟩
  have h1β : (1 - β) ≠ 0 := by linarith
  rw [h18, h19]
  field_simp
  ring

/-- Pissarides, (1.29)–(1.32), p. 25: "For given interest rate, the equilibrium system in (1.29)
to (1.32) is recursive": given `k` (from (1.29)) with `y = f(k) − (r + δ)k > 0` and `py > z`,
there is exactly one `(u, θ, w)` with `θ > 0` solving (1.30), (1.31) and (1.32), under the
hypotheses on `q` of `eq_1_21_23`. -/
theorem eq_1_29_32 {q : ℝ → ℝ} {r lam β p z c y : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hp : 0 < p) (hc : 0 < c) (hpz : z < p * y)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃! x : ℝ × ℝ × ℝ, 0 < x.2.1 ∧ x.1 = lam / (lam + x.2.1 * q x.2.1) ∧
      p * y - x.2.2 - (r + lam) * (p * c) / q x.2.1 = 0 ∧
      x.2.2 = (1 - β) * z + β * p * (y + c * x.2.1) := by
  have hK : 0 < p * c := mul_pos hp hc
  have hred : ∀ θ w, q θ ≠ 0 → w = (1 - β) * z + β * p * (y + c * θ) →
      (p * y - w - (r + lam) * (p * c) / q θ = 0 ↔
        equilibrium_gap q r lam β (p * y) z (p * c) θ = 0) := by
    intro θ w hqθ hw
    rw [equilibrium_gap_eq hqθ, hw]
    constructor <;> intro h <;> linarith
  obtain ⟨θ, hθ0, hθ⟩ := equilibrium_theta_exists hrl hβ0 hβ1 hK hpz hq hcont hinada
  refine ⟨(lam / (lam + θ * q θ), θ, (1 - β) * z + β * p * (y + c * θ)),
    ⟨hθ0, rfl, (hred θ _ (hq θ hθ0).ne' rfl).2 hθ, rfl⟩, ?_⟩
  rintro ⟨u', θ', w'⟩ ⟨h0, h1, h2, h3⟩
  simp only at h0 h1 h2 h3
  have hg := (hred θ' w' (hq θ' h0).ne' h3).1 h2
  have he : θ' = θ := equilibrium_theta_unique hrl hβ0.le hK hq hanti h0 hθ0 hg hθ
  subst he
  rw [h1, h3]

/-- Pissarides, p. 25: "The parametric effects described with the aid of figures 1.1 and 1.2 are
not altered by the introduction of capital": with `y = f(k) − (r + δ)k > 0` fixed and `z > 0`, a
higher productivity `p` raises tightness, wages (1.31) and vacancies and lowers unemployment. -/
theorem capital_statics_p {q : ℝ → ℝ} {r lam β z c y p₁ p₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam)
    (hlam : 0 < lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hy : 0 < y) (hp : 0 < p₁)
    (hp12 : p₁ < p₂) (hz : 0 < z) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_gap q r lam β (p₁ * y) z (p₁ * c) θ₁ = 0)
    (h₂ : equilibrium_gap q r lam β (p₂ * y) z (p₂ * c) θ₂ = 0) :
    θ₁ < θ₂ ∧ (1 - β) * z + β * p₁ * (y + c * θ₁) < (1 - β) * z + β * p₂ * (y + c * θ₂) ∧
      matching_ssUnemp q lam θ₂ < matching_ssUnemp q lam θ₁ ∧
      θ₁ * matching_ssUnemp q lam θ₁ < θ₂ * matching_ssUnemp q lam θ₂ := by
  have e : ∀ x : ℝ, x * c = x * y * (c / y) := fun x => by field_simp
  have ew : ∀ x θ : ℝ, β * x * (y + c * θ) = β * (x * y) * (1 + c / y * θ) := fun x θ => by
    field_simp
  rw [e] at h₁ h₂
  have h := statics_p hrl hlam hβ0 hβ1 (div_pos hc hy) (mul_pos hp hy)
    (mul_lt_mul_of_pos_right hp12 hy) hz hq hanti hmono hθ₁ hθ₂ h₁ h₂
  rw [ew, ew]
  exact h

/-- Pissarides, p. 25: "The equilibrium aggregate capital stock in this economy is `L(1 − u)pk`
and equilibrium employment `L(1 − u)`, so aggregate output is `L(1 − u)pf(k)`": with
`N = L(1 − u)`, `k = K/(pN)`, `f(k) = F(k, 1)` and `F` homogeneous of degree one,
`K = L(1 − u)pk` and `F(K, pN) = L(1 − u)pf(k)`. -/
theorem capital_aggregates {F : ℝ → ℝ → ℝ} {L u p K : ℝ}
    (hF : ∀ t a b : ℝ, 0 < t → F (t * a) (t * b) = t * F a b) (hL : 0 < L) (hu : u < 1)
    (hp : 0 < p) :
    K = L * (1 - u) * p * (K / (p * (L * (1 - u)))) ∧
      F K (p * (L * (1 - u))) = L * (1 - u) * p * F (K / (p * (L * (1 - u)))) 1 := by
  have hN : 0 < p * (L * (1 - u)) := mul_pos hp (mul_pos hL (by linarith))
  have h1u : 1 - u ≠ 0 := by linarith
  refine ⟨by field_simp, ?_⟩
  have h := hF (p * (L * (1 - u))) (K / (p * (L * (1 - u)))) 1 hN
  rw [mul_div_cancel₀ K hN.ne', mul_one] at h
  rw [h]; ring

end Pissarides.LaborMarket
