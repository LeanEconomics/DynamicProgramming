/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import NumericalMethods.NIInterpolation

/-!
# Orthogonal polynomials

HM, §13.7, pp. 762–766.

* §13.7.1: `cos θ ‖x‖ ‖y‖ = xᵀy` and orthogonality as a right angle (`orth_cos_angle`,
  `orth_right_angle`); least squares: the normal equations `X′(y − Xb) = 0` and optimality
  (`orth_normal_equations`).
* §13.7.2, continuous least squares for a measure `μ` (a weight `w(x) dx` on `[a, b]` is the case
  `μ = w · Lebesgue`): the objective (13.19) is the quadratic
  `∫f² − 2∑ₖγₖbₖ + ∑ⱼ∑ₖγⱼγₖaⱼₖ` (`orth_ls_expand`); `γ` minimises (13.19) exactly when the
  first-order conditions (13.20) hold (`eq_13_20`); for an orthogonal family (13.21)
  (`OrthFamily`) the solution is `γₖ = bₖ/cₖ` (`eq_13_20_orthogonal`).
* §13.7.4, the three-term recurrence (13.22): any family `φₖ` of exact degree `k`, orthogonal for
  a symmetric bilinear form with `⟨Xp, q⟩ = ⟨p, Xq⟩`, satisfies
  `φₖ₊₂ = (aX + b)φₖ₊₁ − cφₖ` (`eq_13_22`), proved via the facts that `φ₀, …, φₘ` span the
  polynomials of degree `≤ m` (`orth_span`) and `φₖ` is orthogonal to all of lower degree
  (`orth_low`). Instance: the Chebyshev polynomials with the weight `(1 − x²)^{−1/2}`
  (`orth_chebyshev_recurrence`).

Theorem 13.7.1 (Erdős–Turán: interpolation at the zeros of orthogonal polynomials converges in
`L²_w`) is cited from Mason and Handscomb; it is beyond the text and deferred.

Departures: the weight is replaced by a general measure and the book's standing assumption that
the integrals are finite becomes integrability hypotheses. The printed `ẑ = γ₁x + γy` and
`∑ γᵢ ϕₖ` are read as `γ₁x + γ₂y` and `∑ γₖ ϕₖ`.
-/

namespace HM.FunctionApproximation

open Polynomial Finset MeasureTheory

/-- HM, p. 762: `cos θ ‖x‖₂ ‖y‖₂ = xᵀy` for the angle `θ` between `x` and `y`. -/
theorem orth_cos_angle {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    Real.cos (InnerProductGeometry.angle x y) * (‖x‖ * ‖y‖) = inner ℝ x y :=
  InnerProductGeometry.cos_angle_mul_norm_mul_norm x y

/-- HM, p. 762: two vectors are orthogonal, `xᵀy = 0`, exactly when the angle is `90°`. -/
theorem orth_right_angle {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = 0 ↔ InnerProductGeometry.angle x y = Real.pi / 2 :=
  InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two x y

open Matrix in
/-- HM, p. 763: the least-squares estimator `b = (X′X)⁻¹X′y` satisfies the normal equations
`X′(y − Xb) = 0` and minimises the sum of squared residuals. -/
theorem orth_normal_equations {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (h : IsUnit (Φᵀ * Φ).det) :
    Φᵀ.mulVec (y - Φ.mulVec ((Φᵀ * Φ)⁻¹.mulVec (Φᵀ.mulVec y))) = 0 ∧
      ∀ c, Miao.NumericalMethods.ni_ssr Φ y ((Φᵀ * Φ)⁻¹.mulVec (Φᵀ.mulVec y)) ≤
        Miao.NumericalMethods.ni_ssr Φ y c :=
  ⟨Miao.NumericalMethods.ni_normal_equations Φ y h,
    Miao.NumericalMethods.ni_leastSquares_optimal Φ y h⟩

/-- The Gram entries `aⱼₖ = ∫ φⱼ φₖ dμ` of HM (13.20). -/
noncomputable def orthGram {K : ℕ} (μ : Measure ℝ) (φ : Fin (K + 1) → ℝ → ℝ)
    (j k : Fin (K + 1)) : ℝ := ∫ x, φ j x * φ k x ∂μ

/-- The right sides `bₖ = ∫ f φₖ dμ` of HM (13.20). -/
noncomputable def orthRhs {K : ℕ} (μ : Measure ℝ) (f : ℝ → ℝ) (φ : Fin (K + 1) → ℝ → ℝ)
    (k : Fin (K + 1)) : ℝ := ∫ x, f x * φ k x ∂μ

/-- HM, (13.19), p. 764: the weighted sum of squared errors `∫ (f − ∑ₖ γₖφₖ)² dμ`. -/
noncomputable def orthObj {K : ℕ} (μ : Measure ℝ) (f : ℝ → ℝ) (φ : Fin (K + 1) → ℝ → ℝ)
    (γ : Fin (K + 1) → ℝ) : ℝ := ∫ x, (f x - ∑ k, γ k * φ k x) ^ 2 ∂μ

/-- HM, (13.19), p. 764: the objective is the quadratic
`∫ f² dμ − 2 ∑ₖ γₖ bₖ + ∑ⱼ ∑ₖ γⱼ γₖ aⱼₖ`. -/
theorem orth_ls_expand {K : ℕ} {μ : Measure ℝ} {f : ℝ → ℝ} {φ : Fin (K + 1) → ℝ → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) (hfφ : ∀ k, Integrable (fun x => f x * φ k x) μ)
    (hφ : ∀ j k, Integrable (fun x => φ j x * φ k x) μ) (γ : Fin (K + 1) → ℝ) :
    orthObj μ f φ γ = (∫ x, f x ^ 2 ∂μ) - 2 * ∑ k, γ k * orthRhs μ f φ k +
      ∑ j, ∑ k, γ j * γ k * orthGram μ φ j k := by
  have hpt : ∀ x, (f x - ∑ k, γ k * φ k x) ^ 2 = f x ^ 2 - 2 * ∑ k, γ k * (f x * φ k x) +
      ∑ j, ∑ k, γ j * γ k * (φ j x * φ k x) := by
    intro x
    have e1 : f x * ∑ k, γ k * φ k x = ∑ k, γ k * (f x * φ k x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
    have e2 : (∑ k, γ k * φ k x) * (∑ k, γ k * φ k x) =
        ∑ j, ∑ k, γ j * γ k * (φ j x * φ k x) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
    calc (f x - ∑ k, γ k * φ k x) ^ 2
        = f x ^ 2 - 2 * (f x * ∑ k, γ k * φ k x) +
          (∑ k, γ k * φ k x) * (∑ k, γ k * φ k x) := by ring
      _ = _ := by rw [e1, e2]
  have i1 : Integrable (fun x => 2 * ∑ k, γ k * (f x * φ k x)) μ :=
    (integrable_finsetSum _ (fun k _ => (hfφ k).const_mul (γ k))).const_mul 2
  have i2 : Integrable (fun x => ∑ j, ∑ k, γ j * γ k * (φ j x * φ k x)) μ :=
    integrable_finsetSum _ (fun j _ =>
      integrable_finsetSum _ (fun k _ => (hφ j k).const_mul (γ j * γ k)))
  have i3 : Integrable (fun x => f x ^ 2 - 2 * ∑ k, γ k * (f x * φ k x)) μ := hf.sub i1
  unfold orthObj
  simp_rw [hpt]
  have hA : ∑ k, ∫ x, γ k * (f x * φ k x) ∂μ = ∑ k, γ k * orthRhs μ f φ k :=
    Finset.sum_congr rfl (fun k _ => integral_const_mul _ _)
  have hB : ∑ j, ∫ x, ∑ k, γ j * γ k * (φ j x * φ k x) ∂μ =
      ∑ j, ∑ k, γ j * γ k * orthGram μ φ j k := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_finsetSum _ (fun k _ => (hφ j k).const_mul (γ j * γ k))]
    exact Finset.sum_congr rfl (fun k _ => integral_const_mul _ _)
  rw [integral_add i3 i2, integral_sub hf i1, integral_const_mul,
    integral_finsetSum _ (fun k _ => (hfφ k).const_mul (γ k)),
    integral_finsetSum _ (fun j _ =>
      integrable_finsetSum _ (fun k _ => (hφ j k).const_mul (γ j * γ k))), hA, hB]

/-- The change of the objective along `δ`: `I(γ + δ) = I(γ) − 2∑ₖδₖ(bₖ − ∑ⱼγⱼaⱼₖ) + ∑∑δⱼδₖaⱼₖ`. -/
theorem orth_ls_step {K : ℕ} {μ : Measure ℝ} {f : ℝ → ℝ} {φ : Fin (K + 1) → ℝ → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) (hfφ : ∀ k, Integrable (fun x => f x * φ k x) μ)
    (hφ : ∀ j k, Integrable (fun x => φ j x * φ k x) μ) (γ δ : Fin (K + 1) → ℝ) :
    orthObj μ f φ (γ + δ) = orthObj μ f φ γ -
      2 * ∑ k, δ k * (orthRhs μ f φ k - ∑ j, γ j * orthGram μ φ j k) +
      ∑ j, ∑ k, δ j * δ k * orthGram μ φ j k := by
  have hsym : ∀ j k, orthGram μ φ j k = orthGram μ φ k j :=
    fun j k => by unfold orthGram; exact integral_congr_ae (Filter.Eventually.of_forall
      (fun x => mul_comm _ _))
  rw [orth_ls_expand hf hfφ hφ, orth_ls_expand hf hfφ hφ]
  have hcross : ∑ j, ∑ k, (γ + δ) j * (γ + δ) k * orthGram μ φ j k =
      ∑ j, ∑ k, γ j * γ k * orthGram μ φ j k +
      2 * ∑ k, δ k * ∑ j, γ j * orthGram μ φ j k + ∑ j, ∑ k, δ j * δ k * orthGram μ φ j k := by
    have h1 : ∑ j, ∑ k, δ j * γ k * orthGram μ φ j k = ∑ k, δ k * ∑ j, γ j * orthGram μ φ j k :=
      by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hsym j k]; ring
    have h2 : ∑ j, ∑ k, γ j * δ k * orthGram μ φ j k = ∑ k, δ k * ∑ j, γ j * orthGram μ φ j k :=
      by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have hexp : ∑ j, ∑ k, (γ + δ) j * (γ + δ) k * orthGram μ φ j k =
        ∑ j, ∑ k, (γ j * γ k * orthGram μ φ j k + δ j * γ k * orthGram μ φ j k +
          γ j * δ k * orthGram μ φ j k + δ j * δ k * orthGram μ φ j k) :=
      Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by
        simp only [Pi.add_apply]; ring))
    rw [hexp]
    simp only [Finset.sum_add_distrib]
    rw [h1, h2]
    ring
  rw [hcross]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **HM, (13.20)**, p. 764: `γ` minimises the weighted sum of squared errors (13.19) exactly when
the first-order conditions `∫ f φₖ dμ = ∑ⱼ γⱼ ∫ φⱼ φₖ dμ` hold for all `k`. -/
theorem eq_13_20 {K : ℕ} {μ : Measure ℝ} {f : ℝ → ℝ} {φ : Fin (K + 1) → ℝ → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) (hfφ : ∀ k, Integrable (fun x => f x * φ k x) μ)
    (hφ : ∀ j k, Integrable (fun x => φ j x * φ k x) μ) (γ : Fin (K + 1) → ℝ) :
    (∀ γ', orthObj μ f φ γ ≤ orthObj μ f φ γ') ↔
      ∀ k, orthRhs μ f φ k = ∑ j, γ j * orthGram μ φ j k := by
  have hQ : ∀ δ : Fin (K + 1) → ℝ, 0 ≤ ∑ j, ∑ k, δ j * δ k * orthGram μ φ j k := by
    intro δ
    have h0 := orth_ls_expand (f := fun _ => 0) (by simp) (fun k => by simp) hφ δ
    have hnn : 0 ≤ orthObj μ (fun _ => 0) φ δ := integral_nonneg (fun x => sq_nonneg _)
    simp only [orthRhs, zero_mul, integral_zero, mul_zero, Finset.sum_const_zero, sub_zero,
      zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
    linarith
  constructor
  · intro hmin k
    set r := orthRhs μ f φ k - ∑ j, γ j * orthGram μ φ j k with hr
    have hq : ∀ t : ℝ, 0 ≤ orthGram μ φ k k * (t * t) + (-2 * r) * t + 0 := by
      intro t
      have hstep := orth_ls_step hf hfφ hφ γ (Pi.single k t : Fin (K + 1) → ℝ)
      have hle := hmin (γ + (Pi.single k t : Fin (K + 1) → ℝ))
      have hs1 : ∑ i, (Pi.single k t : Fin (K + 1) → ℝ) i *
          (orthRhs μ f φ i - ∑ j, γ j * orthGram μ φ j i) =
          t * r := by
        rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
        simp [hr]
      have hs2 : ∑ i, ∑ l, (Pi.single k t : Fin (K + 1) → ℝ) i *
          (Pi.single k t : Fin (K + 1) → ℝ) l * orthGram μ φ i l =
          t * t * orthGram μ φ k k := by
        rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
        rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
        simp
      rw [hs1, hs2] at hstep
      nlinarith
    have hd := discrim_le_zero hq
    unfold discrim at hd
    have : r ^ 2 ≤ 0 := by nlinarith
    have hr0 : r = 0 := by nlinarith [sq_nonneg r]
    linarith
  · intro hfoc γ'
    have hstep := orth_ls_step hf hfφ hφ γ (γ' - γ)
    simp only [add_sub_cancel] at hstep
    have hz : ∑ k, (γ' - γ) k * (orthRhs μ f φ k - ∑ j, γ j * orthGram μ φ j k) = 0 :=
      Finset.sum_eq_zero (fun k _ => by rw [hfoc k, sub_self, mul_zero])
    rw [hz] at hstep
    linarith [hQ (γ' - γ)]

/-- HM, (13.21), p. 765: the family `φ₀, φ₁, …` is orthogonal for `μ`:
`∫ φₖ φⱼ dμ = 0` for `k ≠ j`. -/
def OrthFamily {K : ℕ} (μ : Measure ℝ) (φ : Fin (K + 1) → ℝ → ℝ) : Prop :=
  ∀ j k, j ≠ k → ∫ x, φ j x * φ k x ∂μ = 0

/-- **HM, p. 765**: for an orthogonal family with `cₖ = ∫ φₖ² dμ ≠ 0`, the first-order conditions
(13.20) give `γₖ = (1/cₖ) ∫ f φₖ dμ`, and this `γ` minimises (13.19). -/
theorem eq_13_20_orthogonal {K : ℕ} {μ : Measure ℝ} {f : ℝ → ℝ} {φ : Fin (K + 1) → ℝ → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) (hfφ : ∀ k, Integrable (fun x => f x * φ k x) μ)
    (hφ : ∀ j k, Integrable (fun x => φ j x * φ k x) μ) (horth : OrthFamily μ φ)
    (hc : ∀ k, orthGram μ φ k k ≠ 0) :
    ∀ γ', orthObj μ f φ (fun k => orthRhs μ f φ k / orthGram μ φ k k) ≤ orthObj μ f φ γ' := by
  rw [eq_13_20 hf hfφ hφ]
  intro k
  rw [Finset.sum_eq_single k (fun j _ hj => by
      rw [show orthGram μ φ j k = 0 from horth j k hj, mul_zero])
    (by simp), div_mul_cancel₀ _ (hc k)]

/-- Every polynomial of degree `≤ m` is a combination of `φ₀, …, φₘ` when `φᵢ` has exact
degree `i`. -/
theorem orth_span {φ : ℕ → ℝ[X]} (hdeg : ∀ k, (φ k).natDegree = k) (hne : ∀ k, φ k ≠ 0) :
    ∀ m (p : ℝ[X]), p.natDegree ≤ m → ∃ d : ℕ → ℝ, p = ∑ i ∈ range (m + 1), C (d i) * φ i := by
  intro m
  induction m with
  | zero =>
    intro p hp
    set c0 := (φ 0).coeff 0 with hc0def
    have h0 : φ 0 = C c0 := eq_C_of_natDegree_eq_zero (hdeg 0)
    have hc0 : c0 ≠ 0 := by
      intro h; apply hne 0; rw [h0, h, C_0]
    refine ⟨fun _ => p.coeff 0 / c0, ?_⟩
    rw [sum_range_one, h0, ← C_mul, div_mul_cancel₀ _ hc0]
    exact eq_C_of_natDegree_le_zero hp
  | succ m ih =>
    intro p hp
    set α := p.coeff (m + 1) / (φ (m + 1)).leadingCoeff with hα
    have hlead : (φ (m + 1)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hne _)
    have hq : (p - C α * φ (m + 1)).natDegree ≤ m := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_sub, coeff_C_mul]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hN) with h | h
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt
          (by rw [hdeg]; omega)]
        ring
      · rw [← h, hα, leadingCoeff, hdeg, div_mul_cancel₀ _ (by rwa [leadingCoeff, hdeg] at hlead)]
        ring
    obtain ⟨d, hd⟩ := ih _ hq
    refine ⟨fun i => if i = m + 1 then α else d i, ?_⟩
    rw [sum_range_succ]
    have hlast : (fun i => if i = m + 1 then α else d i) (m + 1) = α := by simp
    have : ∑ i ∈ range (m + 1), C ((fun i => if i = m + 1 then α else d i) i) * φ i =
        ∑ i ∈ range (m + 1), C (d i) * φ i :=
      sum_congr rfl (fun i hi => by
        simp only [mem_range] at hi
        simp [show i ≠ m + 1 by omega])
    rw [hlast, this, ← hd]
    ring

/-- A polynomial `φₖ` of an orthogonal family of exact degrees is orthogonal to every polynomial
of lower degree. -/
theorem orth_low (B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ) {φ : ℕ → ℝ[X]}
    (hdeg : ∀ k, (φ k).natDegree = k) (hne : ∀ k, φ k ≠ 0)
    (horth : ∀ j k, j ≠ k → B (φ j) (φ k) = 0) (k : ℕ) (p : ℝ[X]) (hp : p.natDegree < k) :
    B (φ k) p = 0 := by
  obtain ⟨d, hd⟩ := orth_span hdeg hne (k - 1) p (by omega)
  rw [hd, map_sum]
  refine sum_eq_zero (fun i hi => ?_)
  rw [← smul_eq_C_mul, map_smul, horth k i (by simp only [mem_range] at hi; omega), smul_zero]

/-- **HM, (13.22)**, p. 766: the three-term recurrence. Let `⟨·, ·⟩` be a symmetric bilinear
form on polynomials with `⟨Xp, q⟩ = ⟨p, Xq⟩` (e.g. `∫ p q w dx`), and `φₖ` polynomials of exact
degree `k`, mutually orthogonal. Then `φₖ₊₂ = (aₖx + bₖ)φₖ₊₁ − cₖφₖ` for some constants. -/
theorem eq_13_22 (B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ) (hsymm : ∀ p q, B p q = B q p)
    (hX : ∀ p q, B (X * p) q = B p (X * q)) {φ : ℕ → ℝ[X]}
    (hdeg : ∀ k, (φ k).natDegree = k) (hne : ∀ k, φ k ≠ 0)
    (horth : ∀ j k, j ≠ k → B (φ j) (φ k) = 0) (hnorm : ∀ k, B (φ k) (φ k) ≠ 0) (k : ℕ) :
    ∃ a b c : ℝ, φ (k + 2) = (C a * X + C b) * φ (k + 1) - C c * φ k := by
  set A := (φ (k + 2)).leadingCoeff / (φ (k + 1)).leadingCoeff with hA
  have hl1 : (φ (k + 1)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hne _)
  set r := φ (k + 2) - C A * (X * φ (k + 1)) with hr
  have hrdeg : r.natDegree ≤ k + 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hr, coeff_sub, coeff_C_mul]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hN) with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega)]
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [coeff_X_mul, coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega)]
      ring
    · rw [← h, show k + 1 + 1 = k + 2 from rfl, coeff_X_mul, hA]
      have e1 : (φ (k + 2)).coeff (k + 2) = (φ (k + 2)).leadingCoeff := by
        rw [leadingCoeff, hdeg]
      have e2 : (φ (k + 1)).coeff (k + 1) = (φ (k + 1)).leadingCoeff := by
        rw [leadingCoeff, hdeg]
      rw [e1, e2, div_mul_cancel₀ _ hl1, sub_self]
  obtain ⟨d, hd⟩ := orth_span hdeg hne (k + 1) r hrdeg
  have hdz : ∀ j < k, d j = 0 := by
    intro j hj
    have h1 : B (φ j) r = d j * B (φ j) (φ j) := by
      rw [hd, map_sum, sum_eq_single j]
      · rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
      · intro i _ hij
        rw [← smul_eq_C_mul, map_smul, horth j i (Ne.symm hij), smul_zero]
      · intro hj'; simp only [mem_range] at hj'; omega
    have h2 : B (φ j) r = 0 := by
      rw [hr, map_sub, horth j (k + 2) (by omega), ← smul_eq_C_mul, map_smul, ← hX, hsymm,
        orth_low B hdeg hne horth (k + 1) _ ?_, smul_zero, sub_zero]
      rw [natDegree_X_mul (hne j), hdeg]; omega
    have := hnorm j
    rw [h2] at h1
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h this
  have hr2 : r = C (d (k + 1)) * φ (k + 1) + C (d k) * φ k := by
    rw [hd, sum_range_succ, sum_range_succ, sum_eq_zero (fun i hi => by
      rw [hdz i (by simp only [mem_range] at hi; omega), C_0, zero_mul])]
    ring
  refine ⟨A, d (k + 1), -d k, ?_⟩
  have : φ (k + 2) = r + C A * (X * φ (k + 1)) := by rw [hr]; ring
  rw [this, hr2, C_neg]
  ring

/-- The Chebyshev inner product `⟨p, q⟩ = ∫₋₁¹ p(x) q(x) (1 − x²)^{−1/2} dx` as a bilinear form
on polynomials. -/
noncomputable def orthChebForm : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q => ∫ x, p.eval x * q.eval x ∂Polynomial.Chebyshev.measureT)
    (fun p p' q => by
      simp only [eval_add, add_mul]
      exact integral_add
        (Polynomial.Chebyshev.integrable_measureT (by fun_prop))
        (Polynomial.Chebyshev.integrable_measureT (by fun_prop)))
    (fun c p q => by
      simp only [eval_smul, smul_eq_mul, mul_assoc]
      exact integral_const_mul _ _)
    (fun p q q' => by
      simp only [eval_add, mul_add]
      exact integral_add
        (Polynomial.Chebyshev.integrable_measureT (by fun_prop))
        (Polynomial.Chebyshev.integrable_measureT (by fun_prop)))
    (fun c p q => by
      simp only [eval_smul, smul_eq_mul, mul_left_comm _ c]
      exact integral_const_mul _ _)

/-- HM, (13.22) and (13.26c), pp. 766–767: the hypotheses of `eq_13_22` hold for the Chebyshev
polynomials and their weight, so they satisfy a three-term recurrence. -/
theorem orth_chebyshev_recurrence (k : ℕ) :
    ∃ a b c : ℝ, Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
      (C a * X + C b) * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) -
        C c * Polynomial.Chebyshev.T ℝ (k : ℤ) := by
  have hdeg : ∀ n : ℕ, (Polynomial.Chebyshev.T ℝ (n : ℤ)).natDegree = n := fun n => by
    rw [Polynomial.Chebyshev.natDegree_T]; simp
  have hne : ∀ n : ℕ, Polynomial.Chebyshev.T ℝ (n : ℤ) ≠ 0 := fun n h => by
    have := Polynomial.Chebyshev.degree_T ℝ (n : ℤ)
    rw [h, degree_zero] at this
    exact WithBot.bot_ne_coe this
  refine eq_13_22 orthChebForm (fun p q => ?_) (fun p q => ?_) hdeg hne (fun j k hjk => ?_)
    (fun n => ?_) k
  · change ∫ x, p.eval x * q.eval x ∂_ = ∫ x, q.eval x * p.eval x ∂_
    simp_rw [mul_comm]
  · change ∫ x, (X * p).eval x * q.eval x ∂_ = ∫ x, p.eval x * (X * q).eval x ∂_
    simp only [eval_mul, eval_X]
    simp_rw [mul_comm _ (p.eval _), mul_assoc]
  · exact Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hjk
  · change ∫ x, _ ∂_ ≠ 0
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, Polynomial.Chebyshev.integral_eval_T_real_mul_self_measureT_zero]
      exact Real.pi_ne_zero
    · rw [Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero (by omega)]
      positivity

end HM.FunctionApproximation
