/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.AffineRiskPrices
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exercises 14.6, 14.7 and 14.14: exponential affine SDFs, CRRA values, affine bond prices

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercises 14.6, 14.7 and
14.14, pp. 615–616, 621.

* Exercise 14.6: for `R' = exp(ν − ½α·α + α·ε')`, `α = α₀ + α_z z`, (a) `E_tR' = exp ν`
  (`exercise_14_6_a`) and (b) `E_t(m'R') = 1` iff `ν = r + α·Λ` (`exercise_14_6_b`, from
  `eq_14_11_8`, `eq_14_11_10`); (d) if log consumption growth is `g₀ + g₁·z + b·ε'` then the CRRA
  discount factor `β(C'/C)^{−γ}` is exponential affine with `Λ = γb`, `Λ_z = 0`,
  `r = −log β + γ(g₀ + g₁·z) − γ²b·b/2` (`exercise_14_6_d`).
* Exercise 14.7: for `c_{t+1} = c_t + µ + σ_cε_{t+1}` (`ex147_path`, `ex147_path_closed`),
  `E_0 C_t^{1−γ} = C_0^{1−γ}A^t` with `A = exp((1 − γ)µ + (1 − γ)²σ_c²/2)`
  (`ex147_moment`); the series (1) converges iff `βA < 1` (`exercise_14_7_a_summable_iff`), and
  then `U₀ = C₀^{1−γ}/((1 − γ)(1 − βA))` (`exercise_14_7_a`), which solves the recursion
  `U_t = C_t^{1−γ}/(1 − γ) + βE_tU_{t+1}` (`exercise_14_7_b`). (`γ = 1` is the log case,
  excluded as in the formula.)
* Exercise 14.14: the recursion for `(Ā_n, B̄_n)` with `Ā₁ = −δ₀`, `B̄₁ = −δ₁` gives
  `p_t(n) = exp(Ā_n + B̄_n·z_t)` (`exercise_14_14`, from `eq_14_11_12`, `affine_price_step`,
  `eq_14_11_13`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]

/-- LS, Exercise 14.6(a), p. 615: `E_tR_{j,t+1} = exp(ν_t(j))` for
`R_{j,t+1} = exp(ν − ½α·α + α·ε')`, `α_t(j) = α₀(j) + α_z(j)z_t`. -/
theorem exercise_14_6_a {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (ν : ℝ) (α₀ z : ι → ℝ)
    (αz : Matrix ι ι ℝ) :
    ∫ ω, Real.exp (ν - (α₀ + αz *ᵥ z) ⬝ᵥ (α₀ + αz *ᵥ z) / 2 +
      (α₀ + αz *ᵥ z) ⬝ᵥ fun k => ε k ω) ∂P = Real.exp ν :=
  eq_14_11_8 hind hlaw ν (α₀ + αz *ᵥ z)

/-- LS, Exercise 14.6(b)–(c), p. 616: `E_t(m_{t+1}R_{j,t+1}) = 1` iff
`ν_t(j) = r_t + α_t(j)·Λ_t` (2): the expected log return exceeds the short rate by the
exposures `α_t(j)` times the risk prices `Λ_t`. -/
theorem exercise_14_6_b {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (δ₀ : ℝ) (δ₁ Λ₀ α₀ z : ι → ℝ)
    (Λz αz : Matrix ι ι ℝ) (ν : ℝ) :
    ∫ ω, Real.exp (affine_logm δ₀ δ₁ Λ₀ Λz z fun k => ε k ω) *
        Real.exp (ν - (α₀ + αz *ᵥ z) ⬝ᵥ (α₀ + αz *ᵥ z) / 2 +
          (α₀ + αz *ᵥ z) ⬝ᵥ fun k => ε k ω) ∂P = 1 ↔
      ν = (δ₀ + δ₁ ⬝ᵥ z) + (α₀ + αz *ᵥ z) ⬝ᵥ (Λ₀ + Λz *ᵥ z) :=
  eq_14_11_10 hind hlaw δ₀ δ₁ Λ₀ Λz z ν (α₀ + αz *ᵥ z)

/-- LS, Exercise 14.6(d), p. 616: if log consumption growth is `g₀ + g₁·z + b·ε'` then
`β(C'/C)^{−γ} = exp(−r − ½Λ·Λ − Λ·ε')` with `Λ = γb` (`Λ_z = 0`) and
`r = δ₀ + δ₁·z`, `δ₀ = −log β + γg₀ − γ²b·b/2`, `δ₁ = γg₁`. -/
theorem exercise_14_6_d {β : ℝ} (hβ : 0 < β) (γ g₀ : ℝ) (g₁ b z e : ι → ℝ) :
    Real.exp (affine_logm (-Real.log β + γ * g₀ - γ ^ 2 * (b ⬝ᵥ b) / 2) (γ • g₁) (γ • b) 0 z e) =
      β * Real.exp (-γ * (g₀ + g₁ ⬝ᵥ z + b ⬝ᵥ e)) := by
  rw [affine_logm, zero_mulVec, add_zero]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← Real.exp_log hβ, ← Real.exp_add, Real.exp_log hβ]
  congr 1
  ring

/-- LS, Exercise 14.7: log consumption `c_{t+1} = c_t + µ + σ_cx_t` from `c₀`. -/
def ex147_path (c₀ μ σ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => c₀
  | n + 1 => ex147_path c₀ μ σ x n + μ + σ * x n

/-- LS, Exercise 14.7: `c_t = c₀ + tµ + σ_c∑_{i<t}x_i`. -/
theorem ex147_path_closed (c₀ μ σ : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    ex147_path c₀ μ σ x t = c₀ + t * μ + σ * ∑ i ∈ Finset.range t, x i := by
  induction t with
  | zero => simp [ex147_path]
  | succ n ih =>
    rw [ex147_path, ih, Finset.sum_range_succ]
    push_cast
    ring

/-- LS, Exercise 14.7(a): `E_0 C_t^{1−γ} = E_0 exp((1 − γ)c_t) = exp((1 − γ)c₀)A^t` with
`A = exp((1 − γ)µ + (1 − γ)²σ_c²/2)`. -/
theorem ex147_moment {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (γ c₀ μ σ : ℝ) (t : ℕ) :
    ∫ ω, Real.exp ((1 - γ) * ex147_path c₀ μ σ (fun i => ξ i ω) t) ∂P =
      Real.exp ((1 - γ) * c₀) * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2) ^ t := by
  have hind' : iIndepFun (fun i : Fin t => ξ i) P := hind.precomp Fin.val_injective
  have h := lognormal_integral_exp_shocks hind' (fun i => hlaw i) ((1 - γ) * (c₀ + t * μ))
    (fun _ : Fin t => (1 - γ) * σ)
  have e : ∀ ω, (1 - γ) * ex147_path c₀ μ σ (fun i => ξ i ω) t =
      (1 - γ) * (c₀ + t * μ) + ∑ i : Fin t, (1 - γ) * σ * ξ i ω := by
    intro ω
    rw [ex147_path_closed, ← Fin.sum_univ_eq_sum_range (fun i => ξ i ω), Finset.mul_sum]
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [h, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- LS, Exercise 14.7(a), p. 616: the series `∑β^tE_0C_t^{1−γ}` converges iff
`β exp((1 − γ)µ + (1 − γ)²σ_c²/2) < 1` (`β ≥ 0`). -/
theorem exercise_14_7_a_summable_iff {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) {β : ℝ} (hβ : 0 ≤ β) (γ c₀ μ σ : ℝ) :
    Summable (fun t : ℕ => β ^ t *
        ∫ ω, Real.exp ((1 - γ) * ex147_path c₀ μ σ (fun i => ξ i ω) t) ∂P) ↔
      β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2) < 1 := by
  simp only [ex147_moment hind hlaw]
  have e : (fun t : ℕ => β ^ t * (Real.exp ((1 - γ) * c₀) *
      Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2) ^ t)) =
      fun t => Real.exp ((1 - γ) * c₀) *
        (β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2)) ^ t := by
    funext t; rw [mul_pow]; ring
  rw [e, summable_mul_left_iff (Real.exp_pos _).ne', summable_geometric_iff_norm_lt_one,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hβ (Real.exp_pos _).le)]

/-- LS, Exercise 14.7(a), p. 616: if `0 ≤ β` and `βA < 1`, then
`U₀ = E_0∑β^tC_t^{1−γ}/(1 − γ) = C₀^{1−γ}/((1 − γ)(1 − βA))`, `A = exp((1 − γ)µ + (1 − γ)²σ_c²/2)`.
-/
theorem exercise_14_7_a {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : γ ≠ 1)
    (c₀ μ σ : ℝ) (hA : β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2) < 1) :
    ∑' t : ℕ, β ^ t *
        ((∫ ω, Real.exp ((1 - γ) * ex147_path c₀ μ σ (fun i => ξ i ω) t) ∂P) / (1 - γ)) =
      Real.exp ((1 - γ) * c₀) /
        ((1 - γ) * (1 - β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2))) := by
  have h1 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  have h2 : (1 - β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2)) ≠ 0 := by linarith
  simp only [ex147_moment hind hlaw]
  have e : (fun t : ℕ => β ^ t * (Real.exp ((1 - γ) * c₀) *
      Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2) ^ t / (1 - γ))) =
      fun t => Real.exp ((1 - γ) * c₀) / (1 - γ) *
        (β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2)) ^ t := by
    funext t; rw [mul_pow]; ring
  rw [e, tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hβ (Real.exp_pos _).le) hA]
  field_simp

/-- LS, Exercise 14.7(b), p. 616: `U(c) = exp((1 − γ)c)/((1 − γ)(1 − βA))` solves the recursion
`U_t = C_t^{1−γ}/(1 − γ) + βE_tU_{t+1}`, `c_{t+1} = c_t + µ + σ_cε_{t+1}`. -/
theorem exercise_14_7_b {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) {β γ : ℝ} (hγ : γ ≠ 1)
    (μ σ c : ℝ) (hA : β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2) ≠ 1) :
    let K := 1 / ((1 - γ) * (1 - β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2)))
    K * Real.exp ((1 - γ) * c) =
      Real.exp ((1 - γ) * c) / (1 - γ) + β * ∫ ω, K * Real.exp ((1 - γ) * (c + μ + σ * ε ω)) ∂P
    := by
  intro K
  have h1 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  have h2 : (1 - β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2)) ≠ 0 :=
    sub_ne_zero.2 (Ne.symm hA)
  have e : (fun ω => K * Real.exp ((1 - γ) * (c + μ + σ * ε ω))) =
      fun ω => K * Real.exp ((1 - γ) * (c + μ) + (1 - γ) * σ * ε ω) := by
    funext ω; congr 2; ring
  rw [e, integral_const_mul, lognormal_integral_exp_affine hε]
  have e2 : Real.exp ((1 - γ) * (c + μ) + ((1 - γ) * σ) ^ 2 / 2) =
      Real.exp ((1 - γ) * c) * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e2]
  simp only [K]
  generalize Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * σ ^ 2 / 2) = A at h2 ⊢
  field_simp
  ring

/-- LS, Exercise 14.14, p. 621: the recursion
`Ā_{n+1} = Ā_n + B̄_n′(µ − CΛ₀) + ½B̄_n′CC′B̄_n − δ₀`, `B̄_{n+1}′ = B̄_n′(φ − CΛ_z) − δ₁′` with
`Ā₁ = −δ₀`, `B̄₁ = −δ₁` computes the bond prices `p_t(n) = exp(Ā_n + B̄_n·z_t)` of §14.11.2. -/
theorem exercise_14_14 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (δ₀ : ℝ) (δ₁ Λ₀ μ : ι → ℝ)
    (φ C Λz : Matrix ι ι ℝ) :
    (affine_Abar δ₀ δ₁ Λ₀ μ φ C Λz 1 = -δ₀ ∧ affine_Abar.affine_Bbar δ₁ φ C Λz 1 = -δ₁) ∧
    (∀ n, affine_Abar δ₀ δ₁ Λ₀ μ φ C Λz (n + 1) = affine_Abar δ₀ δ₁ Λ₀ μ φ C Λz n +
        affine_Abar.affine_Bbar δ₁ φ C Λz n ⬝ᵥ (μ - C *ᵥ Λ₀) +
        affine_Abar.affine_Bbar δ₁ φ C Λz n ⬝ᵥ ((C * Cᵀ) *ᵥ affine_Abar.affine_Bbar δ₁ φ C Λz n)
          / 2 - δ₀) ∧
    (∀ n, affine_Abar.affine_Bbar δ₁ φ C Λz (n + 1) =
        (φ - C * Λz)ᵀ *ᵥ affine_Abar.affine_Bbar δ₁ φ C Λz n - δ₁) ∧
    ∀ n z, affine_price P ε δ₀ δ₁ Λ₀ μ φ C Λz n z =
      Real.exp (affine_Abar δ₀ δ₁ Λ₀ μ φ C Λz n + affine_Abar.affine_Bbar δ₁ φ C Λz n ⬝ᵥ z) :=
  ⟨eq_14_11_12 δ₀ δ₁ Λ₀ μ φ C Λz, fun _ => rfl, fun _ => rfl,
    fun n z => eq_14_11_13 hind hlaw δ₀ δ₁ Λ₀ μ φ C Λz n z⟩

end LS.AssetPricingEmpirics
