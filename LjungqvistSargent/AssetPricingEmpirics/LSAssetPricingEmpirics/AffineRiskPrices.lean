/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.Lognormal
import Mathlib.Data.Matrix.Mul

/-!
# Affine risk prices and the affine term structure

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.11, pp. 591–595.

The state `z ∈ ℝ^ι` follows `z' = µ + φz + Cε'` (14.11.1) with `ε'` a vector of independent
`N(0, 1)` shocks (`ε k`, `k ∈ ι`, under the time-`t` conditional probability `P`); the short rate
is `r = δ₀ + δ₁·z` (14.11.2), the risk prices `λ = λ₀ + λ_z z` (14.11.3), and
`log m' = −r − ½λ·λ − λ·ε'` (14.11.4) (`affine_logm`).

* (14.11.5)–(14.11.6): `E m' = exp(−r)` (`eq_14_11_5`) and
  `std m' = E m' (exp(λ·λ) − 1)^{1/2}` (`eq_14_11_6`).
* (14.11.7)–(14.11.10): a return `R' = exp(ν − ½α·α + α·ε')` has `E R' = exp ν`
  (`eq_14_11_8`) and satisfies `E(m'R') = 1` iff `ν = r + α·λ` (`eq_14_11_10`).
* (14.11.11)–(14.11.17): `p_t(n+1) = E_t(m'p_{t+1}(n))` (`eq_14_11_11`); with
  `(Ā_n, B̄_n)` from (14.11.14)–(14.11.15) (`affine_Abar`, `affine_Bbar`, starting from
  `Ā₀ = 0`, `B̄₀ = 0`, which gives `Ā₁ = −δ₀`, `B̄₁ = −δ₁`: `eq_14_11_12`), one step of the
  pricing recursion maps `exp(Ā_n + B̄_n·z')` to `exp(Ā_{n+1} + B̄_{n+1}·z)`
  (`affine_price_step`), so bond prices are exponential affine (14.11.13) (`eq_14_11_13`) and
  yields are affine, `y(n) = A_n + B_n·z` (14.11.16)–(14.11.17) (`eq_14_11_17`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]

/-- LS, (14.11.4), p. 592: `log m' = −r − ½λ·λ − λ·ε'` with `r = δ₀ + δ₁·z`,
`λ = λ₀ + λ_z z`. -/
noncomputable def affine_logm (δ₀ : ℝ) (δ₁ lam₀ : ι → ℝ) (lamz : Matrix ι ι ℝ) (z e : ι → ℝ) : ℝ :=
  -(δ₀ + δ₁ ⬝ᵥ z) - (lam₀ + lamz *ᵥ z) ⬝ᵥ (lam₀ + lamz *ᵥ z) / 2 - (lam₀ + lamz *ᵥ z) ⬝ᵥ e

/-- The exponential of an affine form in independent standard normal shocks:
`E exp(c + a·ε') = exp(c + ½a·a)`. -/
theorem affine_integral_exp {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (c : ℝ) (a : ι → ℝ) :
    ∫ ω, Real.exp (c + a ⬝ᵥ fun k => ε k ω) ∂P = Real.exp (c + a ⬝ᵥ a / 2) := by
  have h := lognormal_integral_exp_shocks hind hlaw c a
  simp only [dotProduct, ← sq]
  exact h

/-- LS, (14.11.5), p. 592: `E_t m' = exp(−(δ₀ + δ₁·z)) = exp(−r)`. -/
theorem eq_14_11_5 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (δ₀ : ℝ) (δ₁ lam₀ : ι → ℝ)
    (lamz : Matrix ι ι ℝ) (z : ι → ℝ) :
    ∫ ω, Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω) ∂P =
      Real.exp (-(δ₀ + δ₁ ⬝ᵥ z)) := by
  set l := lam₀ + lamz *ᵥ z
  have e : ∀ ω, affine_logm δ₀ δ₁ lam₀ lamz z (fun k => ε k ω) =
      (-(δ₀ + δ₁ ⬝ᵥ z) - l ⬝ᵥ l / 2) + (-l) ⬝ᵥ fun k => ε k ω := by
    intro ω; simp only [affine_logm, neg_dotProduct, l]; ring
  simp only [e]
  rw [affine_integral_exp hind hlaw, neg_dotProduct, dotProduct_neg, neg_neg]
  congr 1
  ring

/-- LS, (14.11.6), p. 592: `std_t m' = E_t m' (exp(λ·λ) − 1)^{1/2}`. -/
theorem eq_14_11_6 [IsProbabilityMeasure P] {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (δ₀ : ℝ) (δ₁ lam₀ : ι → ℝ)
    (lamz : Matrix ι ι ℝ) (z : ι → ℝ) :
    Real.sqrt Var[fun ω => Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω); P] =
      (∫ ω, Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω) ∂P) *
        Real.sqrt (Real.exp ((lam₀ + lamz *ᵥ z) ⬝ᵥ (lam₀ + lamz *ᵥ z)) - 1) := by
  set l := lam₀ + lamz *ᵥ z
  set c := -(δ₀ + δ₁ ⬝ᵥ z) - l ⬝ᵥ l / 2
  have e : ∀ ω, affine_logm δ₀ δ₁ lam₀ lamz z (fun k => ε k ω) = c + (-l) ⬝ᵥ fun k => ε k ω := by
    intro ω; simp only [affine_logm, neg_dotProduct, l, c]; ring
  simp only [e]
  have hm1 := affine_integral_exp hind hlaw c (-l)
  have hm2 := affine_integral_exp hind hlaw (2 * c) ((2 : ℝ) • -l)
  have hdot : ∀ v : ι → ℝ, ((2 : ℝ) • -l) ⬝ᵥ v = 2 * ((-l) ⬝ᵥ v) := fun v => by
    rw [smul_dotProduct, smul_eq_mul]
  have hsq : (fun ω => Real.exp (c + (-l) ⬝ᵥ fun k => ε k ω)) ^ 2 =
      fun ω => Real.exp (2 * c + ((2 : ℝ) • -l) ⬝ᵥ fun k => ε k ω) := by
    funext ω
    simp only [Pi.pow_apply]
    rw [hdot, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hmeas : AEStronglyMeasurable (fun ω => Real.exp (c + (-l) ⬝ᵥ fun k => ε k ω)) P := by
    have : AEMeasurable (fun ω => (-l) ⬝ᵥ fun k => ε k ω) P := by
      simp only [dotProduct]
      exact Finset.aemeasurable_fun_sum _ fun k _ => (hlaw k).aemeasurable.const_mul _
    exact (Real.measurable_exp.comp_aemeasurable (this.const_add c)).aestronglyMeasurable
  have hL : MemLp (fun ω => Real.exp (c + (-l) ⬝ᵥ fun k => ε k ω)) 2 P := by
    refine (memLp_two_iff_integrable_sq hmeas).2 (Integrable.of_integral_ne_zero ?_)
    rw [show (fun ω => Real.exp (c + (-l) ⬝ᵥ fun k => ε k ω) ^ 2) =
      (fun ω => Real.exp (c + (-l) ⬝ᵥ fun k => ε k ω)) ^ 2 from rfl, hsq, hm2]
    exact (Real.exp_pos _).ne'
  have hv : ((2 : ℝ) • -l) ⬝ᵥ ((2 : ℝ) • -l) / 2 = 2 * (l ⬝ᵥ l) := by
    rw [hdot, dotProduct_smul, smul_eq_mul, neg_dotProduct, dotProduct_neg, neg_neg]
    ring
  have hv1 : (-l) ⬝ᵥ (-l) = l ⬝ᵥ l := by rw [neg_dotProduct, dotProduct_neg, neg_neg]
  rw [variance_eq_sub hL, hsq, hm2, hm1, hv, hv1]
  have e2 : ∀ c L : ℝ, Real.exp (2 * c + 2 * L) - Real.exp (c + L / 2) ^ 2 =
      Real.exp (c + L / 2) ^ 2 * (Real.exp L - 1) := by
    intro c L
    rw [← Real.exp_nat_mul, mul_sub, mul_one, ← Real.exp_add]
    congr 1
    congr 1
    push_cast
    ring
  rw [e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

/-- LS, p. 593: the return `R' = exp(ν − ½α·α + α·ε')` (14.11.8) has `E_t R' = exp ν`. -/
theorem eq_14_11_8 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (ν : ℝ) (α : ι → ℝ) :
    ∫ ω, Real.exp (ν - α ⬝ᵥ α / 2 + α ⬝ᵥ fun k => ε k ω) ∂P = Real.exp ν := by
  rw [affine_integral_exp hind hlaw]
  congr 1
  ring

/-- LS, (14.11.10), p. 593: the pricing equation `E_t(m'R') = 1` (14.11.7) holds iff
`ν = r + α·λ`: the expected return is the short rate plus the risk prices times the
exposures. -/
theorem eq_14_11_10 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (δ₀ : ℝ) (δ₁ lam₀ : ι → ℝ)
    (lamz : Matrix ι ι ℝ) (z : ι → ℝ) (ν : ℝ) (α : ι → ℝ) :
    ∫ ω, Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω) *
        Real.exp (ν - α ⬝ᵥ α / 2 + α ⬝ᵥ fun k => ε k ω) ∂P = 1 ↔
      ν = (δ₀ + δ₁ ⬝ᵥ z) + α ⬝ᵥ (lam₀ + lamz *ᵥ z) := by
  set l := lam₀ + lamz *ᵥ z
  have e : ∀ ω, Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω) *
      Real.exp (ν - α ⬝ᵥ α / 2 + α ⬝ᵥ fun k => ε k ω) =
      Real.exp ((-(δ₀ + δ₁ ⬝ᵥ z) - l ⬝ᵥ l / 2 + ν - α ⬝ᵥ α / 2) +
        (α - l) ⬝ᵥ fun k => ε k ω) := by
    intro ω
    rw [← Real.exp_add]
    simp only [affine_logm, sub_dotProduct, l]
    ring_nf
  simp only [e]
  rw [affine_integral_exp hind hlaw, Real.exp_eq_one_iff]
  have hq : (α - l) ⬝ᵥ (α - l) = α ⬝ᵥ α - 2 * (α ⬝ᵥ l) + l ⬝ᵥ l := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm l α]
    ring
  rw [hq]
  constructor <;> intro h <;> linarith

/-- LS, (14.11.11), p. 594: for `p_t(n+1) > 0`, the one-period return
`R' = p_{t+1}(n)/p_t(n+1)` satisfies `E_t(m'R') = 1` iff `p_t(n+1) = E_t(m'p_{t+1}(n))`. -/
theorem eq_14_11_11 {m X : Ω → ℝ} {p : ℝ} (hp : p ≠ 0) :
    ∫ ω, m ω * (X ω / p) ∂P = 1 ↔ p = ∫ ω, m ω * X ω ∂P := by
  have e : (fun ω => m ω * (X ω / p)) = fun ω => (m ω * X ω) / p := by
    funext ω; ring
  rw [e, integral_div, div_eq_one_iff_eq hp, eq_comm]

/-- LS, (14.11.14), p. 594: the constants `Ā_n`, with `Ā₀ = 0`:
`Ā_{n+1} = Ā_n + B̄_n·(µ − Cλ₀) + ½B̄_n·CC′B̄_n − δ₀`. -/
noncomputable def affine_Abar (δ₀ : ℝ) (δ₁ lam₀ μ : ι → ℝ) (φ C lamz : Matrix ι ι ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => affine_Abar δ₀ δ₁ lam₀ μ φ C lamz n +
      affine_Bbar n ⬝ᵥ (μ - C *ᵥ lam₀) +
      affine_Bbar n ⬝ᵥ ((C * Cᵀ) *ᵥ affine_Bbar n) / 2 - δ₀
where
  /-- LS, (14.11.15), p. 594: the loadings `B̄_n`, with `B̄₀ = 0`:
  `B̄_{n+1}′ = B̄_n′(φ − Cλ_z) − δ₁′`. -/
  affine_Bbar : ℕ → ι → ℝ
    | 0 => 0
    | n + 1 => (φ - C * lamz)ᵀ *ᵥ affine_Bbar n - δ₁

/-- LS, (14.11.12) and the initial conditions of (14.11.14)–(14.11.15), p. 594: starting from
`Ā₀ = 0`, `B̄₀ = 0` (the unit payoff `p_t(0) = 1`), the recursion gives `Ā₁ = −δ₀`,
`B̄₁ = −δ₁`. -/
theorem eq_14_11_12 (δ₀ : ℝ) (δ₁ lam₀ μ : ι → ℝ) (φ C lamz : Matrix ι ι ℝ) :
    affine_Abar δ₀ δ₁ lam₀ μ φ C lamz 1 = -δ₀ ∧
      affine_Abar.affine_Bbar δ₁ φ C lamz 1 = -δ₁ := by
  simp [affine_Abar, affine_Abar.affine_Bbar]

/-- The state transition `z' = µ + φz + Cε'` of (14.11.1). -/
def affine_next (μ : ι → ℝ) (φ C : Matrix ι ι ℝ) (z e : ι → ℝ) : ι → ℝ := μ + φ *ᵥ z + C *ᵥ e

/-- LS, (14.11.13)–(14.11.15), p. 594, one step: if `p_{t+1}(n) = exp(Ā_n + B̄_n·z')` then
`E_t(m' p_{t+1}(n)) = exp(Ā_{n+1} + B̄_{n+1}·z)`. -/
theorem affine_price_step {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (δ₀ : ℝ) (δ₁ lam₀ μ : ι → ℝ)
    (φ C lamz : Matrix ι ι ℝ) (n : ℕ) (z : ι → ℝ) :
    ∫ ω, Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω) *
        Real.exp (affine_Abar δ₀ δ₁ lam₀ μ φ C lamz n + affine_Abar.affine_Bbar δ₁ φ C lamz n ⬝ᵥ
          affine_next μ φ C z (fun k => ε k ω)) ∂P =
      Real.exp (affine_Abar δ₀ δ₁ lam₀ μ φ C lamz (n + 1) +
        affine_Abar.affine_Bbar δ₁ φ C lamz (n + 1) ⬝ᵥ z) := by
  set A := affine_Abar δ₀ δ₁ lam₀ μ φ C lamz n
  set B := affine_Abar.affine_Bbar δ₁ φ C lamz n
  set l := lam₀ + lamz *ᵥ z
  have e : ∀ ω, Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω) *
      Real.exp (A + B ⬝ᵥ affine_next μ φ C z (fun k => ε k ω)) =
      Real.exp ((-(δ₀ + δ₁ ⬝ᵥ z) - l ⬝ᵥ l / 2 + A + B ⬝ᵥ (μ + φ *ᵥ z)) +
        (Cᵀ *ᵥ B - l) ⬝ᵥ fun k => ε k ω) := by
    intro ω
    rw [← Real.exp_add]
    congr 1
    simp only [affine_logm, affine_next, dotProduct_add, sub_dotProduct, l]
    rw [mulVec_transpose, ← dotProduct_mulVec]
    ring
  simp only [e]
  rw [affine_integral_exp hind hlaw]
  congr 1
  have hq : (Cᵀ *ᵥ B - l) ⬝ᵥ (Cᵀ *ᵥ B - l) =
      B ⬝ᵥ ((C * Cᵀ) *ᵥ B) - 2 * (B ⬝ᵥ (C *ᵥ l)) + l ⬝ᵥ l := by
    simp only [sub_dotProduct, dotProduct_sub]
    have h1 : (Cᵀ *ᵥ B) ⬝ᵥ (Cᵀ *ᵥ B) = B ⬝ᵥ ((C * Cᵀ) *ᵥ B) := by
      rw [← mulVec_mulVec, dotProduct_mulVec B C (Cᵀ *ᵥ B), ← mulVec_transpose]
    have h2 : (Cᵀ *ᵥ B) ⬝ᵥ l = B ⬝ᵥ (C *ᵥ l) := by
      rw [mulVec_transpose, ← dotProduct_mulVec]
    rw [h1, h2, dotProduct_comm l (Cᵀ *ᵥ B), h2]
    ring
  rw [hq]
  simp only [affine_Abar, affine_Abar.affine_Bbar, A, B, l]
  rw [sub_dotProduct, mulVec_transpose, ← dotProduct_mulVec]
  simp only [sub_mulVec, mulVec_add, dotProduct_add, dotProduct_sub, ← mulVec_mulVec]
  ring

/-- LS, (14.11.11)–(14.11.12): the price `p_t(n)` of a claim to one unit at `t + n` as a
function of the state, defined by `p(0) = 1`, `p(n+1)(z) = E[m'(z) p(n)(z')]`. -/
noncomputable def affine_price (P : Measure Ω) (ε : ι → Ω → ℝ) (δ₀ : ℝ) (δ₁ lam₀ μ : ι → ℝ)
    (φ C lamz : Matrix ι ι ℝ) : ℕ → (ι → ℝ) → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun z => ∫ ω, Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω) *
      affine_price P ε δ₀ δ₁ lam₀ μ φ C lamz n (affine_next μ φ C z fun k => ε k ω) ∂P

/-- LS, (14.11.13), p. 594: bond prices are exponential affine,
`p_t(n) = exp(Ā_n + B̄_n·z_t)` with `(Ā_n, B̄_n)` from (14.11.14)–(14.11.15). -/
theorem eq_14_11_13 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (δ₀ : ℝ) (δ₁ lam₀ μ : ι → ℝ)
    (φ C lamz : Matrix ι ι ℝ) (n : ℕ) (z : ι → ℝ) :
    affine_price P ε δ₀ δ₁ lam₀ μ φ C lamz n z = Real.exp (affine_Abar δ₀ δ₁ lam₀ μ φ C lamz n +
      affine_Abar.affine_Bbar δ₁ φ C lamz n ⬝ᵥ z) := by
  induction n generalizing z with
  | zero => simp [affine_price, affine_Abar, affine_Abar.affine_Bbar]
  | succ n ih =>
    simp only [affine_price, ih]
    exact affine_price_step hind hlaw δ₀ δ₁ lam₀ μ φ C lamz n z

/-- LS, (14.11.16)–(14.11.17), p. 594: the yield `y_t(n) = −log p_t(n)/n` is affine,
`y_t(n) = A_n + B_n·z_t` with `A_n = −Ā_n/n`, `B_n = −B̄_n/n`. -/
theorem eq_14_11_17 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (δ₀ : ℝ) (δ₁ lam₀ μ : ι → ℝ)
    (φ C lamz : Matrix ι ι ℝ) (n : ℕ) (z : ι → ℝ) :
    -Real.log (affine_price P ε δ₀ δ₁ lam₀ μ φ C lamz n z) / n =
      -affine_Abar δ₀ δ₁ lam₀ μ φ C lamz n / n +
        (-(1 / (n : ℝ)) • affine_Abar.affine_Bbar δ₁ φ C lamz n) ⬝ᵥ z := by
  rw [eq_14_11_13 hind hlaw, Real.log_exp, smul_dotProduct, smul_eq_mul]
  ring

end LS.AssetPricingEmpirics
