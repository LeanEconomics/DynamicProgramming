/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSTimeSeries.DifferenceEquations
import LSTimeSeries.MarkovLLN

/-!
# Exercises 2.1–2.15

Ljungqvist and Sargent (LS), Chapter 2 exercises, pp. 85–93: the analytic parts.

* 2.1: the three path likelihoods by (2.2.15) (`exercise_2_1_a/b/c`).
* 2.2: `P = [[.8, .2], [.4, .6]]` is the unique matrix with the given conditional moments
  (`exercise_2_2_exists`, `exercise_2_2_unique`).
* 2.3: (a) `v = (I − βP)⁻¹u`, `V = Σᵢπ_{0,i}vᵢ` (`exercise_2_3_a`); (b) when `π₀` is stationary,
  `V = π₀·u/(1 − β)` (`exercise_2_3_b`), so the two processes give the same `V` for every
  utility, in particular for `γ = 2.5` and `γ = 4` (`exercise_2_3_b_indifferent`);
  (c)–(e) the likelihoods and posteriors (`exercise_2_3_c`, `exercise_2_3_d`, `exercise_2_3_e`).
* 2.4: (a) the first-order (companion) form (`exercise_2_4_a`); the printed `A` has a unit
  eigenvalue (`exercise_2_4_unit_root`, a correction), whose eigenvector is the mean (Hint 2,
  `exercise_2_4_mean`); (b) stationary variances `52/7`, `208/7` (cases i, ii) and `100/19`
  (case iii) as the unique Yule–Walker solutions (`exercise_2_4_b_i`, `exercise_2_4_b_iii`);
  case v is not stationary (`exercise_2_4_b_v`).
* 2.5: (a) `u(c) = −.5x'(G'G)x` with `G·x = c − 60`, so (2.4.19)–(2.4.20) (`eq_2_4_19_20`) give
  `V₀ = −.5(x₀'νx₀ + σ)` (`exercise_2_5_a`); the printed `A` has a unit eigenvalue
  (`exercise_2_5_unit_root`).
* 2.8: Cagan: the equilibria `p_t = w₀m_t + w₁m_{t−1} + c((1 + α)/α)ᵗ` (`exercise_2_8_a`); every
  equilibrium has this form (`exercise_2_8_b`), one for each `c` (`exercise_2_8_b_continuum`);
  `f ≡ 0` is one (`exercise_2_8_c`); the forward-solution identity and the role of (4)
  (`exercise_2_8_d`, `exercise_2_8_d_bubble`); `α = ρ = 1` (`exercise_2_8_e`).
* 2.9: (a) `f_t(x) = [(MAx)(PAx) + tr(M'P C_tC_t')]/(Mx)` (`exercise_2_9_a`).
* 2.10 (`exercise_2_10`); 2.11 (`exercise_2_11`); 2.12 (`exercise_2_12`).
* 2.13: (a) the transition law (`exercise_2_13_a`) and the eigenvalues `1/β`, `.8`, `.5` with
  the zeros `1.25`, `2` of `1 − 1.3z + .4z²` their reciprocals (`exercise_2_13_a_eig`).
* 2.14: the stationary distributions (`exercise_2_14_a`), ergodic iff `γ ∈ {0, 1}`
  (`exercise_2_14_b`), sample-mean limits `11/6` and `4` (`exercise_2_14_c`).
* 2.15: `S_y(ω) = (2 + 2cos ω)ⁿ(2 − 2cos ω)ᵐ` (`exercise_2_15`, `exercise_2_15_zeros`).

Not formalised: Exercises 2.6 and 2.7 (numerical and Matlab), the numerical parts 2.4(c)–(e),
2.4(b)iv, 2.5(b), 2.9(b) (an econometric procedure), 2.13(b)–(c) (Matlab), the plots of 2.15.
-/

namespace LS.TimeSeries

open Matrix Filter Topology MeasureTheory
open SargentStachurski.MarkovDynamics Miao.PartialInformation

/-! ### Exercise 2.1 -/

/-- The chain of Exercise 2.1. -/
noncomputable def ex1_P : Matrix (Fin 2) (Fin 2) ℝ := !![9 / 10, 1 / 10; 3 / 10, 7 / 10]

/-- LS, Exercise 2.1(a), p. 85: the history `1, 5, 1, 5, 1` has likelihood `.00045`. -/
theorem exercise_2_1_a :
    chain_lik ex1_P ![1 / 2, 1 / 2] (![0, 1, 0, 1, 0] : Fin 5 → Fin 2) = 9 / 20000 := by
  simp [chain_lik, ex1_P, Fin.prod_univ_succ]; norm_num

/-- LS, Exercise 2.1(b), p. 85: the history `1, 1, 1, 1, 1` has likelihood `.5 · .9⁴`. -/
theorem exercise_2_1_b :
    chain_lik ex1_P ![1 / 2, 1 / 2] (![0, 0, 0, 0, 0] : Fin 5 → Fin 2) = 6561 / 20000 := by
  simp [chain_lik, ex1_P, Fin.prod_univ_succ]; norm_num

/-- LS, Exercise 2.1(c), p. 85: the history `5, 5, 5, 5, 5` has likelihood `.5 · .7⁴`. -/
theorem exercise_2_1_c :
    chain_lik ex1_P ![1 / 2, 1 / 2] (![1, 1, 1, 1, 1] : Fin 5 → Fin 2) = 2401 / 20000 := by
  simp [chain_lik, ex1_P, Fin.prod_univ_succ]; norm_num

/-! ### Exercise 2.2 -/

/-- LS, Exercise 2.2, p. 85: `P = [[.8, .2], [.4, .6]]` is a transition matrix with
`E(y'|x) = Py = (1.8, 3.4)` and `E(y'²|x) = Py² = (5.8, 15.4)` for `y = (1, 5)`. -/
theorem exercise_2_2_exists :
    IsMarkov (!![4 / 5, 1 / 5; 2 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (!![4 / 5, 1 / 5; 2 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 5] = ![9 / 5, 17 / 5] ∧
    (!![4 / 5, 1 / 5; 2 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 25] = ![29 / 5, 77 / 5]
    := by
  refine ⟨⟨fun i j => ?_, fun i => ?_⟩, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  · funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- LS, Exercise 2.2, p. 85: the transition matrix is unique: the two conditional moments
determine every entry (no other matrix, stochastic or not, matches them). -/
theorem exercise_2_2_unique (P : Matrix (Fin 2) (Fin 2) ℝ) (h1 : P *ᵥ ![1, 5] = ![9 / 5, 17 / 5])
    (h2 : P *ᵥ ![1, 25] = ![29 / 5, 77 / 5]) : P = !![4 / 5, 1 / 5; 2 / 5, 3 / 5] := by
  have a0 := congrFun h1 0
  have a1 := congrFun h1 1
  have b0 := congrFun h2 0
  have b1 := congrFun h2 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at a0 a1 b0 b1
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

/-! ### Exercise 2.3 -/

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- LS, Exercise 2.3(a), p. 85: `vᵢ = E[Σβᵗu(c_t)|x₀ = eᵢ] = Σₜβᵗ(Pᵗu)ᵢ = ((I − βP)⁻¹u)ᵢ` and
`V = Σₜβᵗ π₀'Pᵗu = Σᵢπ_{0,i}vᵢ`. -/
theorem exercise_2_3_a {P : Matrix S S ℝ} (hP : IsMarkov P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (u π0 : S → ℝ) :
    (∀ i, HasSum (fun t : ℕ => β ^ t * (P ^ t *ᵥ u) i) (((1 - β • P)⁻¹ *ᵥ u) i)) ∧
    HasSum (fun t : ℕ => β ^ t * ((π0 ᵥ* P ^ t) ⬝ᵥ u)) (∑ i, π0 i * ((1 - β • P)⁻¹ *ᵥ u) i) := by
  have hv := fun i => (chain_resolvent hP hβ0 hβ1 u i).2
  refine ⟨hv, ?_⟩
  refine (hasSum_sum fun i (_ : i ∈ Finset.univ) => (hv i).mul_left (π0 i)).congr_fun
    fun t => ?_
  rw [← dotProduct_mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- LS, Exercise 2.3(b), p. 85: if `π₀` is stationary, `V = π₀·u/(1 − β)`. -/
theorem exercise_2_3_b {P : Matrix S S ℝ} (hP : IsMarkov P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (u π0 : S → ℝ) (hπ : π0 ᵥ* P = π0) :
    ∑ i, π0 i * ((1 - β • P)⁻¹ *ᵥ u) i = (π0 ⬝ᵥ u) / (1 - β) := by
  have hpow : ∀ t : ℕ, π0 ᵥ* P ^ t = π0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ← vecMul_vecMul, ih, hπ]
  have h1 := (exercise_2_3_a hP hβ0 hβ1 u π0).2
  simp only [hpow] at h1
  have h2 := (hasSum_geometric_of_lt_one hβ0 hβ1).mul_right (π0 ⬝ᵥ u)
  rw [h1.unique h2, div_eq_inv_mul]

/-- The second process of Exercise 2.3: i.i.d. draws, `P = [[.5, .5], [.5, .5]]`. -/
noncomputable def ex3_P2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => 1 / 2

/-- LS, Exercise 2.3(b), p. 85: under both processes (`P = I` and `P = [[.5, .5], [.5, .5]]`,
`π₀ = (.5, .5)`), `V = (u(1) + u(5))/(2(1 − β))` for every utility vector `u`: the consumer is
indifferent, whatever `γ` (in particular `γ = 2.5` and `γ = 4`). -/
theorem exercise_2_3_b_indifferent {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u : Fin 2 → ℝ) :
    ∑ i, ![1 / 2, 1 / 2] i * ((1 - β • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ u) i =
      (u 0 + u 1) / (2 * (1 - β)) ∧
    ∑ i, ![1 / 2, 1 / 2] i * ((1 - β • ex3_P2)⁻¹ *ᵥ u) i = (u 0 + u 1) / (2 * (1 - β)) := by
  have hb : (1 - β) ≠ 0 := by linarith
  have e : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ⬝ᵥ u / (1 - β) = (u 0 + u 1) / (2 * (1 - β)) := by
    simp [dotProduct, Fin.sum_univ_two]; field_simp
  refine ⟨?_, ?_⟩
  · rw [exercise_2_3_b ⟨fun i j => ?_, fun i => ?_⟩ hβ0 hβ1 u _ (by simp), e]
    · by_cases h : i = j <;> simp [Matrix.one_apply, h]
    · simp [Matrix.one_apply]
  · rw [exercise_2_3_b ⟨fun i j => ?_, fun i => ?_⟩ hβ0 hβ1 u _ ?_, e]
    · funext j; fin_cases j <;> norm_num [ex3_P2, vecMul, dotProduct, Fin.sum_univ_two]
    · norm_num [ex3_P2]
    · norm_num [ex3_P2, Fin.sum_univ_two]

/-- LS, Exercise 2.3(c)–(d), p. 86: the sample of ten 1's has likelihood `.5` under process 1
and `.5¹⁰` under process 2; with equal priors the posterior on process 1 is `512/513`. -/
theorem exercise_2_3_c :
    chain_lik (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 2] (fun _ : Fin 10 => (0 : Fin 2)) =
      1 / 2 ∧
    chain_lik ex3_P2 ![1 / 2, 1 / 2] (fun _ : Fin 10 => (0 : Fin 2)) = (1 / 2) ^ 10 := by
  refine ⟨?_, ?_⟩ <;> norm_num [chain_lik, ex3_P2]

/-- LS, Exercise 2.3(d), p. 86: the posterior `Prob(M₁|data) = 512/513`. -/
theorem exercise_2_3_d :
    (1 / 2 : ℝ) * (1 / 2) / ((1 / 2) * (1 / 2) + (1 / 2) ^ 10 * (1 / 2)) = 512 / 513 := by
  norm_num

/-- LS, Exercise 2.3(e), p. 86: the sample `1, 5, 5, 1, 5, 5, 1, 5, 1, 5` has likelihood `0`
under process 1 (it switches state) and `.5¹⁰` under process 2, so the posterior puts
probability one on process 2. -/
theorem exercise_2_3_e :
    chain_lik (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 2]
      (![0, 1, 1, 0, 1, 1, 0, 1, 0, 1] : Fin 10 → Fin 2) = 0 ∧
    chain_lik ex3_P2 ![1 / 2, 1 / 2] (![0, 1, 1, 0, 1, 1, 0, 1, 0, 1] : Fin 10 → Fin 2) =
      (1 / 2) ^ 10 := by
  refine ⟨?_, ?_⟩
  · simp only [chain_lik]
    rw [Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [Matrix.one_apply]), mul_zero]
  · norm_num [chain_lik, ex3_P2]

/-! ### Exercises 2.4 and 2.5 -/

/-- LS, Exercises 2.4–2.5, pp. 86–88 (correction): a `5 × 5` matrix whose last row is the unit
row `(0, 0, 0, 0, 1)` has `det(A − I) = 0`, i.e. a unit eigenvalue, so the printed claim that
"all of its eigenvalues" are below unity in modulus is false; the constant's eigenvalue must be
excluded (Condition A2). -/
theorem ex4_last_row_unit (A : Matrix (Fin 5) (Fin 5) ℝ)
    (h : ∀ j, A 4 j = if j = 4 then 1 else 0) :
    (A - 1).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero 4 fun j => ?_
  rw [Matrix.sub_apply, h, Matrix.one_apply]
  by_cases hj : (4 : Fin 5) = j
  · subst hj; simp
  · simp [hj, Ne.symm hj]

/-- The state transition matrix of Exercise 2.4, state `(y_t, y_{t−1}, y_{t−2}, y_{t−3}, 1)`. -/
noncomputable def ex4_A (ρ : Fin 4 → ℝ) (α : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![ρ 0, ρ 1, ρ 2, ρ 3, α; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1]

/-- LS, Exercise 2.4(a), p. 86: `x_{t+1} = Ax_t + Cw_{t+1}` with
`x_t = (y_t, y_{t−1}, y_{t−2}, y_{t−3}, 1)` and `C = (c, 0, 0, 0, 0)`. -/
theorem exercise_2_4_a (ρ : Fin 4 → ℝ) (α c w y0 y1 y2 y3 : ℝ) :
    ex4_A ρ α *ᵥ ![y0, y1, y2, y3, 1] + w • ![c, 0, 0, 0, 0] =
      ![α + ρ 0 * y0 + ρ 1 * y1 + ρ 2 * y2 + ρ 3 * y3 + c * w, y0, y1, y2, 1] := by
  funext i
  fin_cases i <;> simp [ex4_A]
  ring

/-- LS, Exercise 2.4, p. 86 (correction): the printed `A` has a unit eigenvalue. -/
theorem exercise_2_4_unit_root (ρ : Fin 4 → ℝ) (α : ℝ) : (ex4_A ρ α - 1).det = 0 :=
  ex4_last_row_unit _ fun j => by fin_cases j <;> simp [ex4_A]

/-- LS, Exercise 2.4, Hint 2, p. 87: with `α = µ(1 − Σⱼρⱼ)`, the mean vector `(µ, µ, µ, µ, 1)` is
the eigenvector of the unit eigenvalue. -/
theorem exercise_2_4_mean (ρ : Fin 4 → ℝ) (μ : ℝ) :
    ex4_A ρ (μ * (1 - ∑ j, ρ j)) *ᵥ ![μ, μ, μ, μ, 1] = ![μ, μ, μ, μ, 1] := by
  funext i
  fin_cases i <;> simp [ex4_A, mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_four]
  ring

/-- LS, Exercise 2.4(b) i–ii, p. 87: for `ρ = (1.2, −.3, 0, 0)` the Yule–Walker equations
(the stationary Lyapunov equation) have the unique solution `γ₀ = 52c²/7`, `γ₁ = 48c²/7`,
`γ₂ = 6c²`: variance `52/7` for `c = 1` and `208/7` for `c = 2` (mean `µ = 10`). -/
theorem exercise_2_4_b_i {c g0 g1 g2 : ℝ} (h0 : g0 = 6 / 5 * g1 - 3 / 10 * g2 + c ^ 2)
    (h1 : g1 = 6 / 5 * g0 - 3 / 10 * g1) (h2 : g2 = 6 / 5 * g1 - 3 / 10 * g0) :
    g0 = 52 / 7 * c ^ 2 ∧ g1 = 48 / 7 * c ^ 2 ∧ g2 = 6 * c ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- LS, Exercise 2.4(b) iii, p. 87: for `ρ = (.9, 0, 0, 0)`, `c = 1`, the stationary variance is
`1/(1 − .81) = 100/19` (mean `µ = 5`). -/
theorem exercise_2_4_b_iii {g0 g1 : ℝ} (h0 : g0 = 9 / 10 * g1 + 1) (h1 : g1 = 9 / 10 * g0) :
    g0 = 100 / 19 := by linarith

/-- LS, Exercise 2.4(b) v, p. 87: for `ρ = (.8, .3, 0, 0)` (so `ρ₁ + ρ₂ = 1.1`) the
characteristic equation `λ² = .8λ + .3` has the root `λ = (4 + √46)/10 > 1`, an eigenvalue of
the companion matrix: no covariance-stationary initial condition exists. -/
theorem exercise_2_4_b_v :
    1 < (4 + Real.sqrt 46) / 10 ∧
    ((4 + Real.sqrt 46) / 10) ^ 2 = 4 / 5 * ((4 + Real.sqrt 46) / 10) + 3 / 10 ∧
    !![4 / 5, 3 / 10; 1, 0] *ᵥ ![(4 + Real.sqrt 46) / 10, 1] =
      ((4 + Real.sqrt 46) / 10) • ![(4 + Real.sqrt 46) / 10, 1] := by
  have hs : Real.sqrt 46 ^ 2 = 46 := Real.sq_sqrt (by norm_num)
  have h6 : 6 < Real.sqrt 46 := by
    rw [show (6 : ℝ) = Real.sqrt 36 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hq : ((4 + Real.sqrt 46) / 10) ^ 2 = 4 / 5 * ((4 + Real.sqrt 46) / 10) + 3 / 10 := by
    nlinarith [hs]
  refine ⟨by linarith, hq, ?_⟩
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · nlinarith [hq]

/-- LS, Exercise 2.5(a), p. 88: with state `x = (c_t, c_{t−1}, z_t, z_{t−1}, 1)` and
`G = (1, 0, 0, 0, −60)`, `G·x = c_t − 60` and `u(c_t) = −.5(c_t − 60)² = −.5x'(G'G)x`; hence
`V₀ = −.5(x₀'νx₀ + σ)` with `ν = G'G + .95A'νA`, `σ = .95(1 − .95)⁻¹tr(νCC')` by (2.4.19)–(2.4.20)
(`eq_2_4_19_20` with `Y = G'G`). -/
theorem exercise_2_5_a (c0 c1 z0 z1 : ℝ) :
    -(1 / 2) * (c0 - 60) ^ 2 =
      -(1 / 2) * (![c0, c1, z0, z1, 1] ⬝ᵥ (vecMulVec ![1, 0, 0, 0, -60] ![1, 0, 0, 0, -60] *ᵥ
        ![c0, c1, z0, z1, 1])) := by
  simp [dotProduct, mulVec, vecMulVec, Fin.sum_univ_five]; ring

/-- The transition matrix of Exercise 2.5. -/
noncomputable def ex5_A (ρ δ γ φ : Fin 2 → ℝ) (αc : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![ρ 0, ρ 1, δ 0, δ 1, αc; 1, 0, 0, 0, 0; γ 0, γ 1, φ 0, φ 1, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1]

/-- LS, Exercise 2.5, p. 88 (correction): the printed `A` has a unit eigenvalue. -/
theorem exercise_2_5_unit_root (ρ δ γ φ : Fin 2 → ℝ) (αc : ℝ) :
    (ex5_A ρ δ γ φ αc - 1).det = 0 :=
  ex4_last_row_unit _ fun j => by fin_cases j <;> simp [ex5_A]

/-! ### Exercise 2.8: Cagan -/

/-- LS, Exercise 2.8(a), p. 90: `p_t = w₀m_t + w₁m_{t−1} + c((1 + α)/α)ᵗ` with `λ = α/(1 + α)`,
`w₀ = 1/(1 − ρλ)`, `w₁ = −ρλ/(1 − ρλ)`; here `m (t + 1)` is `m_t` and `m t` is `m_{t−1}`. -/
noncomputable def ex8_p (α ρ c : ℝ) (m : ℕ → ℝ) (t : ℕ) : ℝ :=
  1 / (1 - ρ * (α / (1 + α))) * m (t + 1) - ρ * (α / (1 + α)) / (1 - ρ * (α / (1 + α))) * m t +
    c * ((1 + α) / α) ^ t

/-- LS, Exercise 2.8(a), p. 90: for money `(1 − L)(1 − ρL)m_t = 0` and `ρα/(1 + α) ≠ 1`, every
`p_t = w₀m_t + w₁m_{t−1} + c((1 + α)/α)ᵗ` satisfies Cagan's equation
`m_t − p_t = −α(p_{t+1} − p_t)`. -/
theorem exercise_2_8_a {α ρ : ℝ} (hα : 0 < α) (h4 : ρ * (α / (1 + α)) ≠ 1) (c : ℝ)
    {m : ℕ → ℝ} (hm : ∀ t, m (t + 2) = (1 + ρ) * m (t + 1) - ρ * m t) (t : ℕ) :
    m (t + 1) - ex8_p α ρ c m t = -α * (ex8_p α ρ c m (t + 1) - ex8_p α ρ c m t) := by
  have h1 : (1 + α) ≠ 0 := by linarith
  have h2 : (1 - ρ * (α / (1 + α))) ≠ 0 := sub_ne_zero.2 (Ne.symm h4)
  have h3 : (1 + α - ρ * α) ≠ 0 := by
    intro h; apply h2; field_simp; linarith
  simp only [ex8_p, pow_succ, show t + 1 + 1 = t + 2 by ring, hm t]
  field_simp
  ring

/-- LS, Exercise 2.8(b), p. 90: every equilibrium has the form of (a), with `c = p₀ − p*₀`. -/
theorem exercise_2_8_b {α ρ : ℝ} (hα : 0 < α) (h4 : ρ * (α / (1 + α)) ≠ 1) {m p : ℕ → ℝ}
    (hm : ∀ t, m (t + 2) = (1 + ρ) * m (t + 1) - ρ * m t)
    (hp : ∀ t, m (t + 1) - p t = -α * (p (t + 1) - p t)) (t : ℕ) :
    p t = ex8_p α ρ (p 0 - ex8_p α ρ 0 m 0) m t := by
  have hα0 : α ≠ 0 := hα.ne'
  have hf : ∀ s, p s - ex8_p α ρ 0 m s = (p 0 - ex8_p α ρ 0 m 0) * ((1 + α) / α) ^ s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have e1 := hp s
      have e2 := exercise_2_8_a hα h4 0 hm s
      rw [pow_succ, ← mul_assoc, ← ih]
      field_simp
      linarith
  have := hf t
  simp only [ex8_p, zero_mul, add_zero] at this ⊢
  linarith

/-- LS, Exercise 2.8(b), p. 90: there is a continuum of equilibria, one for each real `c`. -/
theorem exercise_2_8_b_continuum (α ρ : ℝ) (m : ℕ → ℝ) {c c' : ℝ} (h : c ≠ c') :
    ex8_p α ρ c m 0 ≠ ex8_p α ρ c' m 0 := by
  simp only [ex8_p, pow_zero, mul_one]
  intro e; exact h (by linarith)

/-- LS, Exercise 2.8(c), p. 90: there is an equilibrium with `f_t = 0` for all `t`. -/
theorem exercise_2_8_c {α ρ : ℝ} (hα : 0 < α) (h4 : ρ * (α / (1 + α)) ≠ 1) {m : ℕ → ℝ}
    (hm : ∀ t, m (t + 2) = (1 + ρ) * m (t + 1) - ρ * m t) (t : ℕ) :
    m (t + 1) - ex8_p α ρ 0 m t = -α * (ex8_p α ρ 0 m (t + 1) - ex8_p α ρ 0 m t) :=
  exercise_2_8_a hα h4 0 hm t

/-- LS, Exercise 2.8(d), p. 90: every equilibrium satisfies the forward identity
`p_t = (1 + α)⁻¹Σ_{j<N} λʲm_{t+j} + λᴺp_{t+N}`, `λ = α/(1 + α)`: the forward (fundamental)
solution `w₀m_t + w₁m_{t−1}` is the limit when `λᴺp_{t+N} → 0`, which for the money process
needs `|ρλ| < 1`, condition (4) (which also makes `w₀`, `w₁` well defined). -/
theorem exercise_2_8_d {α : ℝ} (hα : 0 < α) {m p : ℕ → ℝ}
    (hp : ∀ t, m (t + 1) - p t = -α * (p (t + 1) - p t)) (t N : ℕ) :
    p t = (1 + α)⁻¹ * ∑ j ∈ Finset.range N, (α / (1 + α)) ^ j * m (t + 1 + j) +
      (α / (1 + α)) ^ N * p (t + N) := by
  have h1 : (1 + α) ≠ 0 := by linarith
  induction N with
  | zero => simp
  | succ N ih =>
    have e := hp (t + N)
    have key : p (t + N) = (1 + α)⁻¹ * m (t + N + 1) + α / (1 + α) * p (t + N + 1) := by
      field_simp; linarith
    rw [ih, Finset.sum_range_succ, pow_succ, show t + 1 + N = t + N + 1 by ring,
      show t + (N + 1) = t + N + 1 by ring, key]
    ring

/-- LS, Exercise 2.8(d), p. 90: the bubble term never vanishes in the forward identity:
`λᴺ · c((1 + α)/α)^{t+N} = c((1 + α)/α)ᵗ`, so `f ≡ 0` is the unique equilibrium satisfying the
forward (no-bubble) condition `λᴺp_{t+N} → 0` once the fundamental part satisfies it. -/
theorem exercise_2_8_d_bubble {α : ℝ} (hα : 0 < α) (c : ℝ) (t N : ℕ) :
    (α / (1 + α)) ^ N * (c * ((1 + α) / α) ^ (t + N)) = c * ((1 + α) / α) ^ t := by
  have h1 : (1 + α) ≠ 0 := by linarith
  have h2 : α ≠ 0 := hα.ne'
  have h3 : α / (1 + α) * ((1 + α) / α) = 1 := by field_simp
  calc (α / (1 + α)) ^ N * (c * ((1 + α) / α) ^ (t + N))
      = c * ((1 + α) / α) ^ t * (α / (1 + α) * ((1 + α) / α)) ^ N := by
        rw [pow_add, mul_pow]; ring
    _ = c * ((1 + α) / α) ^ t := by rw [h3, one_pow, mul_one]

/-- LS, Exercise 2.8(e), p. 90: for `α = ρ = 1`, the equilibria are
`p_t = 2m_t − m_{t−1} + c2ᵗ`, `c ∈ ℝ`. -/
theorem exercise_2_8_e (c : ℝ) (m : ℕ → ℝ) (t : ℕ) :
    ex8_p 1 1 c m t = 2 * m (t + 1) - m t + c * 2 ^ t := by
  simp only [ex8_p]; norm_num

/-! ### Exercise 2.9 -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

omit [DecidableEq n] in
/-- `x'(MP')x = (M·x)(P·x)`. -/
theorem ex9_quad (M P x : n → ℝ) : x ⬝ᵥ (vecMulVec M P *ᵥ x) = (M ⬝ᵥ x) * (P ⬝ᵥ x) := by
  simp only [dotProduct, mulVec, vecMulVec_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq n] in
/-- LS, Exercise 2.9(a), p. 90: with `x' = Ax + C_tw'`, `E w' = 0`, `E w'w'' = I`, the price of
the payoff `P·x'` under the discount factor `m' = M·x'/M·x` is
`f_t(x) = E[m'p'|x] = [(M·Ax)(P·Ax) + tr(MP' C_tC_t')]/(M·x)`. -/
theorem exercise_2_9_a [IsProbabilityMeasure μ] {w : Ω → k → ℝ} (hw : kf_L2 μ w)
    (hmean : kf_mean μ w = 0) (hvar : var_mom μ w w = 1) (A : Matrix n n ℝ) (C : Matrix n k ℝ)
    (M P x : n → ℝ) :
    ∫ ω, (M ⬝ᵥ (A *ᵥ x + C *ᵥ w ω)) / (M ⬝ᵥ x) * (P ⬝ᵥ (A *ᵥ x + C *ᵥ w ω)) ∂μ =
      ((M ⬝ᵥ (A *ᵥ x)) * (P ⬝ᵥ (A *ᵥ x)) + trace (vecMulVec M P * (C * Cᵀ))) / (M ⬝ᵥ x) := by
  have h := qs_quad_expect hw hmean hvar (A *ᵥ x) C (vecMulVec M P)
  simp only [ex9_quad] at h
  have e : (fun ω => (M ⬝ᵥ (A *ᵥ x + C *ᵥ w ω)) / (M ⬝ᵥ x) * (P ⬝ᵥ (A *ᵥ x + C *ᵥ w ω))) =
      fun ω => (M ⬝ᵥ (A *ᵥ x + C *ᵥ w ω)) * (P ⬝ᵥ (A *ᵥ x + C *ᵥ w ω)) / (M ⬝ᵥ x) := by
    funext ω; ring
  rw [e, integral_div, h]

/-! ### Exercises 2.10–2.12 -/

omit [DecidableEq S] in
/-- LS, Exercise 2.10, p. 91: a convex combination of two stationary distributions is
stationary. -/
theorem exercise_2_10 {P : Matrix S S ℝ} {ψ₁ ψ₂ : S → ℝ} (h₁ : chain_IsStationary P ψ₁)
    (h₂ : chain_IsStationary P ψ₂) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    chain_IsStationary P (α • ψ₁ + (1 - α) • ψ₂) :=
  erg_stationary_convex h₁ h₂ hα0 hα1

/-- LS, Exercise 2.11, p. 91: for `P = [[1, 0, 0], [.2, .5, .3], [0, 0, 1]]` (Example 1),
`π₁ₜ = π₁₀ + .2(1 − .5ᵗ)/(1 − .5)π₂₀`, `π₂ₜ = .5ᵗπ₂₀`, `π₃ₜ = π₃₀ + .3(1 − .5ᵗ)/(1 − .5)π₂₀`. -/
theorem exercise_2_11 (π0 : Fin 3 → ℝ) (t : ℕ) :
    chain_dist chain_P1 π0 t =
      ![π0 0 + 1 / 5 * ((1 - (1 / 2) ^ t) / (1 - 1 / 2)) * π0 1, (1 / 2) ^ t * π0 1,
        π0 2 + 3 / 10 * ((1 - (1 / 2) ^ t) / (1 - 1 / 2)) * π0 1] := by
  induction t with
  | zero =>
    funext i; fin_cases i <;> simp [chain_dist]
  | succ t ih =>
    have e : chain_dist chain_P1 π0 (t + 1) = chain_dist chain_P1 π0 t ᵥ* chain_P1 := by
      simp only [chain_dist, pow_succ, vecMul_vecMul]
    rw [e, ih]
    funext i
    fin_cases i <;> simp [chain_P1, vecMul, dotProduct, Fin.sum_univ_three, pow_succ] <;> ring

/-- LS, Exercise 2.12, p. 91: column `j` of `(P')ᵗ` is the distribution at `t` from the initial
distribution concentrated on state `j`. -/
theorem exercise_2_12 (P : Matrix S S ℝ) (j : S) (t : ℕ) (i : S) :
    chain_dist P (Pi.single j 1) t i = ((Pᵀ) ^ t) i j := by
  simp [chain_dist, vecMul, dotProduct, Pi.single_apply, ← transpose_pow]

/-! ### Exercise 2.13 -/

/-- The transition matrix of Exercise 2.13(a), state `(1, b_t, y_t, y_{t−1})`. -/
noncomputable def ex13_A (β ρ1 ρ2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 30 / β, 1 / β, -1 / β, 0; (1 - ρ1 - ρ2) * 5, 0, ρ1, ρ2; 0, 0, 1, 0]

/-- LS, Exercise 2.13(a), p. 92: with `u_t = c_t − 30`, the budget constraint
`c_t + b_t = βb_{t+1} + y_t` and the income process give the law (2.4.22)
`x_{t+1} = Ax_t + Bu_t + Cw_{t+1}`, `B = (0, β⁻¹, 0, 0)`, `C = (0, 0, .05, 0)`. -/
theorem exercise_2_13_a {β ρ1 ρ2 b b' y y1 y' c w : ℝ} (hβ : β ≠ 0)
    (hbud : c + b = β * b' + y) (hy : y' = (1 - ρ1 - ρ2) * 5 + ρ1 * y + ρ2 * y1 + 1 / 20 * w) :
    ex13_A β ρ1 ρ2 *ᵥ ![1, b, y, y1] + (c - 30) • ![0, 1 / β, 0, 0] + w • ![0, 0, 1 / 20, 0] =
      ![1, b', y', y] := by
  funext i
  fin_cases i <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, ex13_A, one_div, mulVec_cons, one_smul,
      mulVec_empty, add_zero, smul_cons, smul_eq_mul, mul_zero, smul_empty, add_cons, vecHead,
      Fin.isValue, Pi.add_apply, Function.comp_apply, cons_val', cons_val_zero, cons_val_fin_one,
      Pi.smul_apply, vecTail, Fin.succ_zero_eq_one, cons_val_one, Fin.succ_one_eq_two, cons_val,
      Fin.reduceSucc, zero_add, mul_one, empty_add_empty, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk]
  · field_simp; linarith
  · rw [hy]; ring

/-- LS, Exercise 2.13(a), p. 92: `e₂` is an eigenvector of `A` for `1/β`; `.8` and `.5` are the
eigenvalues of the income block `[[1.3, −.4], [1, 0]]`; and the zeros `1.25`, `2` of
`1 − 1.3z + .4z²` are their reciprocals. -/
theorem exercise_2_13_a_eig (β : ℝ) :
    ex13_A β (13 / 10) (-(2 / 5)) *ᵥ ![0, 1, 0, 0] = (1 / β) • ![0, 1, 0, 0] ∧
    (∀ lam ∈ ({4 / 5, 1 / 2} : Set ℝ),
      !![13 / 10, -(2 / 5); 1, 0] *ᵥ ![lam, 1] = lam • ![lam, 1] ∧
      1 - 13 / 10 * lam⁻¹ + 2 / 5 * lam⁻¹ ^ 2 = 0) := by
  refine ⟨?_, ?_⟩
  · funext i; fin_cases i <;> simp [ex13_A, mulVec, dotProduct, Fin.sum_univ_four]
  · intro lam hl
    rcases hl with rfl | rfl
    · refine ⟨?_, by norm_num⟩
      funext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨?_, by norm_num⟩
      funext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Exercise 2.14 -/

/-- The chain of Exercise 2.14. -/
noncomputable def ex14_P : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 1 / 2, 0, 0; 1 / 10, 9 / 10, 0, 0; 0, 0, 9 / 10, 1 / 10; 0, 0, 0, 1]

/-- The stationary distribution `γ[1/6, 5/6, 0, 0] + (1 − γ)[0, 0, 0, 1]`. -/
noncomputable def ex14_ψ (γ : ℝ) : Fin 4 → ℝ := ![γ / 6, 5 * γ / 6, 0, 1 - γ]

/-- LS, Exercise 2.14(a), p. 93: the stationary distributions are exactly
`γ[1/6, 5/6, 0, 0] + (1 − γ)[0, 0, 0, 1]`, `γ ∈ [0, 1]`. -/
theorem exercise_2_14_a (ψ : Fin 4 → ℝ) :
    chain_IsStationary ex14_P ψ ↔ ∃ γ ∈ Set.Icc (0 : ℝ) 1, ψ = ex14_ψ γ := by
  constructor
  · rintro ⟨hd, he⟩
    have h0 := congrFun he 0
    have h2 := congrFun he 2
    have hs := hd.sum_eq_one
    have hn0 := hd.nonneg 0
    have hn3 := hd.nonneg 3
    simp only [vecMul, dotProduct, ex14_P, one_div, Fin.isValue, of_apply, cons_val',
      cons_val_zero, cons_val_fin_one, Fin.sum_univ_four, cons_val_one, cons_val, mul_zero,
      add_zero, zero_add] at h0 h2
    simp only [Fin.sum_univ_four] at hs
    refine ⟨6 * ψ 0, ⟨by linarith, by linarith⟩, ?_⟩
    funext j
    fin_cases j <;> simp [ex14_ψ] <;> linarith
  · rintro ⟨γ, ⟨hγ0, hγ1⟩, rfl⟩
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i <;> simp [ex14_ψ] <;> linarith
    · simp [ex14_ψ, Fin.sum_univ_four]; ring
    · funext j
      fin_cases j <;> simp [ex14_ψ, ex14_P, vecMul, dotProduct, Fin.sum_univ_four] <;> ring

/-- LS, Exercise 2.14(b), p. 93: the chain is ergodic under `ex14_ψ γ` (`γ ∈ [0, 1]`) iff
`γ = 0` or `γ = 1`. -/
theorem exercise_2_14_b {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    erg_IsErgodic ex14_P (ex14_ψ γ) ↔ γ = 0 ∨ γ = 1 := by
  constructor
  · intro h
    by_contra hc
    rw [not_or] at hc
    have hpos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hc.1)
    have hlt : γ < 1 := lt_of_le_of_ne hγ1 hc.2
    have hinv : erg_IsInvariantFn ex14_P (ex14_ψ γ) ![0, 0, 1, 1] := by
      intro i j hi hP
      fin_cases i <;> fin_cases j <;> simp [ex14_P, ex14_ψ] at hP hi ⊢
    have := h _ hinv 0 3 (by simp [ex14_ψ]; linarith) (by simp [ex14_ψ]; linarith)
    simp at this
  · rintro (rfl | rfl)
    · intro y _ i j hi hj
      fin_cases i <;> fin_cases j <;> simp [ex14_ψ] at hi hj ⊢
    · intro y hy i j hi hj
      have h01 : y 1 = y 0 := hy 0 1 (by simp [ex14_ψ]) (by simp [ex14_P])
      fin_cases i <;> fin_cases j <;> simp [ex14_ψ] at hi hj ⊢ <;> linarith

/-- LS, Exercise 2.14(c), p. 93: the possible limits of the sample mean of `y = (1, 2, 3, 4)·x`
are its means under the two ergodic stationary distributions, `11/6` and `4`
(`theorem_2_2_5`). -/
theorem exercise_2_14_c :
    ∑ j, ex14_ψ 1 j * ![1, 2, 3, 4] j = 11 / 6 ∧ ∑ j, ex14_ψ 0 j * ![1, 2, 3, 4] j = 4 := by
  refine ⟨?_, ?_⟩ <;> norm_num [ex14_ψ, Fin.sum_univ_four]

/-! ### Exercise 2.15 -/

/-- LS, Exercise 2.15, p. 93: for Slutsky's filter `h(L) = (1 + L)ⁿ(1 − L)ᵐ`,
`S_y(ω) = |h(e^{−iω})|² = (2 + 2cos ω)ⁿ(2 − 2cos ω)ᵐ`. -/
theorem exercise_2_15 (n m : ℕ) (ω : ℝ) :
    Complex.normSq ((1 + Complex.exp (-(ω * Complex.I))) ^ n *
      (1 - Complex.exp (-(ω * Complex.I))) ^ m) =
      (2 + 2 * Real.cos ω) ^ n * (2 - 2 * Real.cos ω) ^ m := by
  rw [map_mul, map_pow, map_pow, spec_normSq_one_add_exp, spec_normSq_one_sub_exp]

/-- LS, Exercise 2.15(e), p. 93: the spectrum vanishes at `ω = 0` when `m ≥ 1` and at `ω = π`
when `n ≥ 1`. -/
theorem exercise_2_15_zeros (n m : ℕ) :
    (m ≠ 0 → (2 + 2 * Real.cos 0) ^ n * (2 - 2 * Real.cos 0) ^ m = 0) ∧
    (n ≠ 0 → (2 + 2 * Real.cos Real.pi) ^ n * (2 - 2 * Real.cos Real.pi) ^ m = 0) := by
  refine ⟨fun hm => ?_, fun hn => ?_⟩
  · simp [Real.cos_zero, zero_pow hm]
  · simp [Real.cos_pi, zero_pow hn]

end LS.TimeSeries
