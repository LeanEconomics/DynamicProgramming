/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMSimulationMethods.SmallOpenEconomy
import HMWeightedResiduals.Residuals
import HMWeightedResiduals.Bases
import HMDifferenceEquations.SampleMoments
import HMNonlinearEquations.Genetic
import NumericalMethods.NIInterpolation
import LimitTheorems.HarrisLLN
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Generalized stochastic simulation (GSS)

HM, §6.3.1–6.3.3, pp. 336–349. The stochastic growth model (6.21) is solved by simulating it
with a parameterised policy, computing Euler residuals along the simulated path and updating
the parameters by least squares.

* (6.22): one policy suffices; consumption and marginal utility determine each other,
  `Λ = C^{−η} ⇔ C = Λ^{−1/η}` (`gss_marginal_utility_policy`), and the resource constraint
  gives `K'` from `C` and conversely (`gss_policy_capital_consumption`).
* (6.23)–(6.24): the complete quadratic basis `x_t = [1, K, z, K², Kz, z²]` and the simulation map
  (`gssBasis`, `gssSim`, `eq_6_24`).
* (6.25)–(6.26): the `m`-node residual `gssResidual`; with one node of weight one it is the
  realised Euler error `er_t` of p. 338 (`gss_one_node_residual`); the Gauss–Hermite rule (6.26) is
  exact for integrands polynomial of degree `< 2m` in the innovation (`eq_6_26`, from Ch 5).
* (6.28): the OLS update minimises the sum of squared errors and solves the normal equations
  (`eq_6_28_optimal`, `eq_6_28_normal`, Miao's least-squares lemmas); if the Euler residuals vanish
  along the simulation, `y = Xb₀` and the update returns `b₀` (`gss_exact_is_fixed_point`).
* (6.29) and (6.31): fixed points of the damped update coincide with those of the undamped one for
  every `ψ ≠ 0` (`eq_6_31_fixed_iff`), and the damped step shrinks the distance to the regression
  estimate by `1 − ψ` (`eq_6_31_step`). No convergence of the iteration is claimed by the book
  ("there is no guarantee that this system is asymptotically stable", p. 344), and none is proved.
* The analytic solution for `η = δ = 1` (p. 340), `K' = αβe^zK^α`, `C = (1 − αβ)e^zK^α`, has zero
  Euler residuals for every quadrature rule with weights summing to one (`gss_analytic_solution`).
* The ratios of Table 6.4 quoted on p. 348 are misstated (`gss_table_6_4_ratios`).
* Counts: `54 = 3·3·3·2` implementations (p. 340); complete monomial bases of sizes `6, 10, 15`
  (`d = 2, 3, 4`, two states) and `21` (`d = 2`, five states) (`gss_basis_counts`); the sigmoid
  network has `4N` parameters, `8` and `16` for `N = 2, 4` (`gss_net_param_count`).
* Simulation length (p. 344): sample moments of a simulated ergodic process converge in
  probability, for an ergodic measure-preserving system (`gss_moments_in_probability`) and for a
  positive Harris chain from every initial state (`gss_harris_in_probability`).
* Normalised regressors have mean zero and unit variance (`gss_normalise`, p. 345).
* Genetic search (initialisation 3, p. 340) is the algorithm of Ch 15 (`HMNonlinearEquations`);
  its only stated property, elitism, carries over (`gss_genetic_elitism`). No convergence claim.
-/

namespace HM.SimulationMethods

open Finset Filter Topology MeasureTheory

/-! ### Policies (6.22) -/

/-- HM, (6.22c), p. 337: the marginal-utility policy and the consumption policy determine each
other: for `C, Λ > 0` and `η > 0`, `Λ = C^{−η}` iff `C = Λ^{−1/η}`. -/
theorem gss_marginal_utility_policy {η C Λ : ℝ} (hη : 0 < η) (hC : 0 < C) (hΛ : 0 < Λ) :
    Λ = C ^ (-η) ↔ C = Λ ^ (-(1 / η)) := by
  constructor <;> intro h
  · rw [h, ← Real.rpow_mul hC.le, show -η * -(1 / η) = 1 by field_simp, Real.rpow_one]
  · rw [h, ← Real.rpow_mul hΛ.le, show -(1 / η) * -η = 1 by field_simp, Real.rpow_one]

/-- HM, (6.22a)–(6.22b) with (6.21a), p. 337: "we need only one of the two functions": the
capital policy `h_K(K, z) = e^zK^α + (1 − δ)K − h_C(K, z)` and the consumption policy determine
each other through the resource constraint. -/
theorem gss_policy_capital_consumption {α δ : ℝ} (hK hC : ℝ → ℝ → ℝ) :
    (∀ K z, hK K z = Real.exp z * K ^ α + (1 - δ) * K - hC K z) ↔
      ∀ K z, hC K z = Real.exp z * K ^ α + (1 - δ) * K - hK K z := by
  constructor <;> intro h K z <;> linarith [h K z]

/-! ### Simulation (6.23)–(6.24) and residuals (6.25)–(6.26) -/

/-- HM, (6.23), p. 337: the complete quadratic basis `x = [1, K, z, K², Kz, z²]`. -/
noncomputable def gssBasis (K z : ℝ) : Fin 6 → ℝ := ![1, K, z, K ^ 2, K * z, z ^ 2]

/-- HM, (6.24), p. 338: the simulated capital path for parameters `b` and shocks `z`:
`K_{t+1} = e^{z_t}K_t^α + (1 − δ)K_t − x_t'b`. -/
noncomputable def gssSim (α δ K0 : ℝ) (b : Fin 6 → ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => Real.exp (z t) * gssSim α δ K0 b z t ^ α + (1 - δ) * gssSim α δ K0 b z t -
      dotProduct (gssBasis (gssSim α δ K0 b z t) (z t)) b

/-- **HM, (6.24)**, p. 338: along the simulation, `C_t = x_t'b` and the resource constraint
(6.21a) `K_{t+1} = e^{z_t}K_t^α + (1 − δ)K_t − C_t` hold. -/
theorem eq_6_24 (α δ K0 : ℝ) (b : Fin 6 → ℝ) (z : ℕ → ℝ) (t : ℕ) :
    gssSim α δ K0 b z (t + 1) = Real.exp (z t) * gssSim α δ K0 b z t ^ α +
      (1 - δ) * gssSim α δ K0 b z t - dotProduct (gssBasis (gssSim α δ K0 b z t) (z t)) b ∧
    dotProduct (gssBasis (gssSim α δ K0 b z t) (z t)) b = b 0 + b 1 * gssSim α δ K0 b z t +
      b 2 * z t + b 3 * gssSim α δ K0 b z t ^ 2 + b 4 * (gssSim α δ K0 b z t * z t) +
      b 5 * z t ^ 2 := by
  refine ⟨rfl, ?_⟩
  simp [gssBasis, dotProduct, Fin.sum_univ_succ]
  ring

/-- HM, (6.25), p. 338: the `m`-node Euler residual `er = 1 − Σⱼ νⱼ β(C'ⱼ/C)^{−η}(1 − δ +
αe^{z'ⱼ}K'^{α−1})`, where `C'ⱼ` is next-period consumption at node `j`. -/
noncomputable def gssResidual {m : ℕ} (α β δ η C K' : ℝ) (ν C' z' : Fin m → ℝ) : ℝ :=
  1 - ∑ j, ν j * β * (C' j / C) ^ (-η) * (1 - δ + α * Real.exp (z' j) * K' ^ (α - 1))

/-- **HM, p. 338**: for `m = 1`, `ε_{t+1,1} = ε_{t+1}` and `ν₁ = 1`, (6.25) is the one-node Monte
Carlo residual `er_t = 1 − β(C_{t+1}/C_t)^{−η}(1 − δ + αe^{z_{t+1}}K_{t+1}^{α−1})`, and it vanishes
iff the realised Euler equation `C_t^{−η} = βC_{t+1}^{−η}(1 − δ + αe^{z_{t+1}}K_{t+1}^{α−1})`
holds (`C_t, C_{t+1} > 0`). -/
theorem gss_one_node_residual {α β δ η C C1 K1 z1 : ℝ} (hC : 0 < C) (hC1 : 0 < C1) :
    gssResidual α β δ η C K1 ![1] ![C1] ![z1] =
        1 - β * (C1 / C) ^ (-η) * (1 - δ + α * Real.exp z1 * K1 ^ (α - 1)) ∧
      (gssResidual α β δ η C K1 ![1] ![C1] ![z1] = 0 ↔
        C ^ (-η) = β * C1 ^ (-η) * (1 - δ + α * Real.exp z1 * K1 ^ (α - 1))) := by
  have h1 : gssResidual α β δ η C K1 ![1] ![C1] ![z1] =
      1 - β * (C1 / C) ^ (-η) * (1 - δ + α * Real.exp z1 * K1 ^ (α - 1)) := by
    simp [gssResidual]
  refine ⟨h1, ?_⟩
  rw [h1, Real.div_rpow hC1.le hC.le]
  have hCη : 0 < C ^ (-η) := Real.rpow_pos_of_pos hC _
  constructor <;> intro h
  · field_simp at h; linarith
  · rw [div_eq_mul_inv]
    have e : β * (C1 ^ (-η) * (C ^ (-η))⁻¹) * (1 - δ + α * Real.exp z1 * K1 ^ (α - 1)) =
        β * C1 ^ (-η) * (1 - δ + α * Real.exp z1 * K1 ^ (α - 1)) * (C ^ (-η))⁻¹ := by ring
    rw [e, ← h, mul_inv_cancel₀ hCη.ne', sub_self]

/-- **HM, (6.26)**, p. 339: the Gauss–Hermite version of the residual uses the nodes
`z_{t+1,j} = ρz_t + √2σxⱼ` and weights `νⱼ/√π`; this computes `E[g(ρz_t + ε)]`,
`ε ∼ N(0, σ²)`, as `π^{−1/2}∫g(ρz_t + √2σy)e^{−y²}dy`, and the rule is exact when `g` is a
polynomial of degree `< 2m` (Ch 5's `res_gauss_hermite`, from (14.31)). -/
theorem eq_6_26 (ρz : ℝ) {σ : ℝ} (hσ : 0 < σ) (g : ℝ → ℝ) {m : ℕ} {ν x : Fin m → ℝ}
    (hG : Miao.NumericalMethods.nqIsGaussRule MeasureTheory.volume
      (fun y => Real.exp (-y ^ 2)) ν x) :
    (∫ e, g e ∂(ProbabilityTheory.gaussianReal ρz (Real.toNNReal (σ ^ 2))) =
      (√Real.pi)⁻¹ * ∫ y, g (√2 * σ * y + ρz) * Real.exp (-y ^ 2)) ∧
    ∀ q : Polynomial ℝ, q.natDegree < 2 * m →
      ∫ e, q.eval e ∂(ProbabilityTheory.gaussianReal ρz (Real.toNNReal (σ ^ 2))) =
        ∑ i, ν i / √Real.pi * q.eval (ρz + √2 * σ * x i) :=
  HM.WeightedResiduals.res_gauss_hermite ρz hσ g hG

/-! ### The update (6.28)–(6.31) -/

open Matrix in
/-- **HM, (6.28)**, p. 339: when `X'X` is invertible, `b₁ = (X'X)^{−1}X'y` minimises the sum of
squared errors `Σ_t (y_t − x_t'b)²` (Miao's `ni_leastSquares_optimal`). -/
theorem eq_6_28_optimal {T n : ℕ} (X : Matrix (Fin T) (Fin n) ℝ) (y : Fin T → ℝ)
    (h : IsUnit (Xᵀ * X).det) (b : Fin n → ℝ) :
    Miao.NumericalMethods.ni_ssr X y ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) ≤
      Miao.NumericalMethods.ni_ssr X y b :=
  Miao.NumericalMethods.ni_leastSquares_optimal X y h b

open Matrix in
/-- HM, (6.28)–(6.29), p. 339–340: the OLS update `b₁` satisfies the normal equations
`X'(y − Xb₁) = 0`; so `b` is a fixed point of the simulation-and-regression map, (6.29)
`0 = b − (X(b)'X(b))^{−1}X(b)'y(b)`, iff the regression errors at `b` are orthogonal to the
regressors, `X(b)'(y(b) − X(b)b) = 0`. -/
theorem eq_6_28_normal {T n : ℕ} (X : Matrix (Fin T) (Fin n) ℝ) (y : Fin T → ℝ)
    (h : IsUnit (Xᵀ * X).det) (b : Fin n → ℝ) :
    Xᵀ *ᵥ (y - X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y))) = 0 ∧
      (b - (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y) = 0 ↔ Xᵀ *ᵥ (y - X *ᵥ b) = 0) := by
  refine ⟨Miao.NumericalMethods.ni_normal_equations X y h, ?_⟩
  have hinv : (Xᵀ * X)⁻¹ * (Xᵀ * X) = 1 := Matrix.nonsing_inv_mul _ h
  have hinv' : (Xᵀ * X) * (Xᵀ * X)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h
  constructor <;> intro hb
  · have hb' : b = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y) := sub_eq_zero.mp hb
    rw [mulVec_sub, mulVec_mulVec, hb', mulVec_mulVec, hinv', one_mulVec, sub_self]
  · rw [mulVec_sub, mulVec_mulVec] at hb
    have : (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ y := (sub_eq_zero.mp hb).symm
    rw [← this, mulVec_mulVec, hinv, one_mulVec, sub_self]

open Matrix in
/-- HM, p. 339: if the Euler residuals vanish along the simulation with `b₀` (`er_t = 0`, so
`y_t = (1 + er_t)C_t = C_t = x_t'b₀`), the OLS update returns `b₀`: an exact solution is a fixed
point of (6.24) + (6.28). -/
theorem gss_exact_is_fixed_point {T n : ℕ} (X : Matrix (Fin T) (Fin n) ℝ) (y : Fin T → ℝ)
    (h : IsUnit (Xᵀ * X).det) (b0 : Fin n → ℝ) (hy : y = X *ᵥ b0) :
    (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y) = b0 := by
  rw [hy, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h,
    one_mulVec]

/-- **HM, (6.31)**, p. 345 (and p. 340): for every `ψ ≠ 0` the damped update
`Γ ↦ ψG(Γ) + (1 − ψ)Γ` has exactly the fixed points of `G`; so damping does not change the
solution of (6.29). -/
theorem eq_6_31_fixed_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (G : E → E) {ψ : ℝ}
    (hψ : ψ ≠ 0) (Γ : E) : ψ • G Γ + (1 - ψ) • Γ = Γ ↔ G Γ = Γ := by
  have e : ψ • G Γ + (1 - ψ) • Γ - Γ = ψ • (G Γ - Γ) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [← sub_eq_zero, e, smul_eq_zero, sub_eq_zero]
  exact or_iff_right hψ

/-- HM, (6.31), p. 345: the damped step `Γ_{s+1} = ψΓ* + (1 − ψ)Γ_s` is a convex combination;
its distance to the regression estimate is `Γ_{s+1} − Γ* = (1 − ψ)(Γ_s − Γ*)`. -/
theorem eq_6_31_step {E : Type*} [AddCommGroup E] [Module ℝ E] (ψ : ℝ) (Γs Γstar : E) :
    ψ • Γstar + (1 - ψ) • Γs - Γstar = (1 - ψ) • (Γs - Γstar) := by
  module

/-! ### The analytic solution for `η = δ = 1` -/

/-- **HM, p. 340** (initialisation 2): for `η = δ = 1` the policies `K' = αβe^zK^α` and
`C = (1 − αβ)e^zK^α` satisfy the resource constraint (6.21a), and the Euler integrand
`β(C'/C)^{−1}αe^{z'}K'^{α−1}` equals `1` at EVERY next-period shock `z'`; hence the residual (6.25)
vanishes for every set of nodes and weights summing to one (in particular for one-node Monte
Carlo and for Gauss–Hermite). -/
theorem gss_analytic_solution {α β K z : ℝ} (hα0 : 0 < α) (hαβ : α * β < 1) (hβ : 0 < β)
    (hK : 0 < K) {m : ℕ} (ν z' : Fin m → ℝ) (hν : ∑ j, ν j = 1) :
    α * β * Real.exp z * K ^ α = Real.exp z * K ^ α + (1 - 1) * K -
        (1 - α * β) * Real.exp z * K ^ α ∧
      gssResidual α β 1 1 ((1 - α * β) * Real.exp z * K ^ α) (α * β * Real.exp z * K ^ α) ν
        (fun j => (1 - α * β) * Real.exp (z' j) * (α * β * Real.exp z * K ^ α) ^ α) z' = 0 := by
  refine ⟨by ring, ?_⟩
  set K' := α * β * Real.exp z * K ^ α with hK'
  have hK'pos : 0 < K' := by positivity
  have hc : 0 < 1 - α * β := by linarith
  have hterm : ∀ j, ν j * β * ((1 - α * β) * Real.exp (z' j) * K' ^ α /
      ((1 - α * β) * Real.exp z * K ^ α)) ^ (-(1 : ℝ)) *
      (1 - 1 + α * Real.exp (z' j) * K' ^ (α - 1)) = ν j := by
    intro j
    rw [Real.rpow_neg_one, Real.rpow_sub hK'pos, Real.rpow_one]
    have h1 : 0 < Real.exp (z' j) := Real.exp_pos _
    have h2 : 0 < K' ^ α := Real.rpow_pos_of_pos hK'pos α
    have h3 : 0 < Real.exp z * K ^ α := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hK α)
    have h4 : K' = α * β * (Real.exp z * K ^ α) := by rw [hK']; ring
    have hc' : 1 - β * α ≠ 0 := by nlinarith
    rw [h4]
    field_simp
    ring
  unfold gssResidual
  rw [sum_congr rfl fun j _ => hterm j, hν, sub_self]

/-! ### Counts -/

/-- HM, p. 340: three methods × three policy functions × three initialisations × two
integration rules give `54` implementations; of the `13` successful ones (Table 6.3) `7 + 1 + 5`
use the three methods. -/
theorem gss_implementation_count : 3 * 3 * 3 * 2 = 54 ∧ 7 + 1 + 5 = 13 := by norm_num

/-- HM, pp. 345–346 and p. 356: complete polynomial bases. In two states the complete basis of
degree `d` has `C(d + 2, 2)` elements, `6, 10, 15` for `d = 2, 3, 4`; in the five states of the
limited participation model the degree-2 basis has `21` elements (Ch 5's `bs_complete_card`). -/
theorem gss_basis_counts :
    (HM.FunctionApproximation.multiComplete 2 2).card = 6 ∧
      (HM.FunctionApproximation.multiComplete 2 3).card = 10 ∧
      (HM.FunctionApproximation.multiComplete 2 4).card = 15 ∧
      (HM.FunctionApproximation.multiComplete 5 2).card = 21 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [(HM.WeightedResiduals.bs_complete_card _ _).1] <;> decide

/-- **Correction, HM p. 348**: "the ratio of the Euler equation residual of the former [the
network with `N = 4`] to the latter [degree `d = 2`] ranges from approximately 2 (`T = 20,000`)
to 0.25 (`T = 10,000`)". From the printed entries of Table 6.4 the ratios are
`1.424/5.613 ∈ (0.25, 0.26)` (`T = 10,000`), `3.227/16.00 ∈ (0.20, 0.21)` (`T = 20,000`) and
`3.570/6.565 ∈ (0.54, 0.55)` (`T = 50,000`); none is near 2. -/
theorem gss_table_6_4_ratios :
    (0.25 : ℝ) < 1.424e-6 / 5.613e-6 ∧ (1.424e-6 : ℝ) / 5.613e-6 < 0.26 ∧
      (0.20 : ℝ) < 3.227e-6 / 1.600e-5 ∧ (3.227e-6 : ℝ) / 1.600e-5 < 0.21 ∧
      (0.54 : ℝ) < 3.570e-6 / 6.565e-6 ∧ (3.570e-6 : ℝ) / 6.565e-6 < 0.55 := by
  norm_num

/-- HM, p. 346: the single-hidden-layer sigmoid network
`ĥ(k, z, γ) = Σ_{i=1}^{N} γ_{0i}/(1 + e^{−(γ_{i1} + γ_{i2}k + γ_{i3}z)})`. -/
noncomputable def gssNet {N : ℕ} (γ : Fin N → Fin 4 → ℝ) (k z : ℝ) : ℝ :=
  ∑ i, γ i 0 / (1 + Real.exp (-(γ i 1 + γ i 2 * k + γ i 3 * z)))

/-- HM, p. 346: the network `gssNet` has `4N` parameters (`γ : Fin N → Fin 4 → ℝ`): `8` for
`N = 2` and `16` for `N = 4`. -/
theorem gss_net_param_count (N : ℕ) :
    Fintype.card (Fin N × Fin 4) = 4 * N ∧ Fintype.card (Fin 2 × Fin 4) = 8 ∧
      Fintype.card (Fin 4 × Fin 4) = 16 := by
  simp [Fintype.card_prod, mul_comm]

/-! ### Simulation length: the law of large numbers (p. 344) -/

/-- **HM, p. 344**: "the first and second moments of time series estimated from this set
converge in probability to those constructed from the measure of the ergodic set". For an
ergodic measure-preserving system `θ` and an integrable `f` (a moment function of the state),
the time average `(1/T)Σ_{t<T} f(θᵗω)` converges in probability to `∫ f dμ` (almost surely, by
`sampleMean_consistent`, hence in probability). -/
theorem gss_moments_in_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θ : Ω → Ω} (hθ : MeasurePreserving θ μ μ)
    (herg : Miao.ErgodicTheory.IsErgodic μ θ) {f : Ω → ℝ} (hfm : Measurable f)
    (hf : Integrable f μ) :
    TendstoInMeasure μ (fun T ω => HM.DifferenceEquations.sampleMean (fun t => f (θ^[t] ω)) T)
      atTop (fun _ => ∫ ω, f ω ∂μ) := by
  refine tendstoInMeasure_of_tendsto_ae (fun T => ?_)
    (HM.DifferenceEquations.sampleMean_consistent hθ herg hfm hf)
  refine Measurable.aestronglyMeasurable ?_
  unfold HM.DifferenceEquations.sampleMean
  exact measurable_const.mul
    (Finset.measurable_sum _ fun t _ => hfm.comp (hθ.measurable.iterate t))

/-- **HM, p. 344, for a positive Harris chain** (Meyn–Tweedie's `lln_of_harris`, Theorem
17.0.1): if the simulated state follows a Harris chain with invariant probability `π`, then for
every `f ∈ L¹(π)` and every initial state `x`, the sample mean `(1/n)Σ_{k=1}^{n} f(Φ_k)`
converges in probability to `∫ f dπ`. -/
theorem gss_harris_in_probability {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] {P : ProbabilityTheory.Kernel X X}
    [ProbabilityTheory.IsMarkovKernel P] {ψ : Measure X}
    (hHar : MeynTweedie.LimitTheorems.IsHarris P ψ) {piM : Measure X} [IsProbabilityMeasure piM]
    (hpiM : MeynTweedie.LimitTheorems.IsInvariant P piM) {f : X → ℝ} (hfm : Measurable f)
    (hfi : Integrable f piM) (x : X) :
    TendstoInMeasure (MeynTweedie.LimitTheorems.pathKernel P x)
      (fun n ω => MeynTweedie.LimitTheorems.pathSum f n ω / n) atTop (fun _ => ∫ y, f y ∂piM) := by
  have := MeynTweedie.LimitTheorems.isMarkovKernel_pathKernel P
  exact tendstoInMeasure_of_tendsto_ae
    (fun n => ((MeynTweedie.LimitTheorems.measurable_pathSum hfm n).div_const _)
      |>.aestronglyMeasurable)
    (MeynTweedie.LimitTheorems.lln_of_harris hHar hpiM hfm hfi x)

/-! ### Regressor normalisation (p. 345) -/

/-- HM, p. 345: normalising a regressor column `v` (`T ≥ 1` observations) by its mean `m` and
standard deviation `s > 0`, `w_t = (v_t − m)/s`, gives a column with mean zero and unit variance. -/
theorem gss_normalise {T : ℕ} (hT : 0 < T) (v : Fin T → ℝ) {s : ℝ} (hs : 0 < s)
    (hvar : (T : ℝ)⁻¹ * ∑ t, (v t - (T : ℝ)⁻¹ * ∑ u, v u) ^ 2 = s ^ 2) :
    (T : ℝ)⁻¹ * ∑ t, (v t - (T : ℝ)⁻¹ * ∑ u, v u) / s = 0 ∧
      (T : ℝ)⁻¹ * ∑ t, ((v t - (T : ℝ)⁻¹ * ∑ u, v u) / s) ^ 2 = 1 := by
  have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  constructor
  · rw [← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · simp_rw [div_pow]
    rw [← sum_div, mul_div_assoc', hvar]
    field_simp

/-! ### Genetic search (initialisation 3, p. 340) -/

/-- HM, p. 340, initialisation by genetic search (Ch 15, `HMNonlinearEquations.Genetic`): with
elitism (the best parameter vector of the old population replaces one member of the new
population), the best fitness, e.g. minus the sum of squared Euler residuals (6.27), never
decreases from one generation to the next. The book makes no convergence claim. -/
theorem gss_genetic_elitism {X : Type*} {n : ℕ} (hn : 0 < n) (ssr : X → ℝ) (P P' : Fin n → X)
    (ib iw : Fin n) (hbest : ∀ i, -ssr (P i) ≤ -ssr (P ib)) :
    univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (fun i => -ssr (P i)) ≤
      univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (fun i => -ssr (Function.update P' iw (P ib) i)) :=
  HM.NonlinearEquations.elitism_best_monotone hn (fun x => -ssr x) P P' ib iw hbest

end HM.SimulationMethods
