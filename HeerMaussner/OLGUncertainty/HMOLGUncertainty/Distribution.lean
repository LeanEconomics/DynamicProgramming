/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMOLGPerfectForesight.Demographics
import HMOLGPerfectForesight.Bequests
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Age shares, the distribution on a grid, bequests and aggregation

Heer and Maußner (HM), §11.2.1, equilibrium items 1–11, (11.15)–(11.23), pp. 636–638; §11.2.2,
(11.27)–(11.31), (11.37) and Steps 5–6, pp. 644–654; §11.3.4, the distribution step, pp. 701–702
and 706–707.

* Age shares: (11.27) and (11.28) are Chapter 10's `ageShare_sum` and `ageShare_recursion`
  (`eq_11_27`, `eq_11_28`); (11.28) follows from (11.29)–(11.30) (`eq_11_28_derivation`, via
  `eq_10_18`).
* The distribution step: `cohortNext` moves the measure of age `s` to age `s + 1` with survival
  `φ^s/(1 + n)`, the Markov chain `Prob(θ′|θ)` and lottery weights `w(ã′, ·)` on the grid
  (the "SET" pseudocode of p. 702). It scales total mass by `φ^s/(1 + n)`
  (`cohortNext_mass`) and, for any policy, preserves the mean of next-period assets exactly
  when the lottery is mean-preserving (`lottery_mean_exact`). The two-point lottery of p. 653 is
  a probability with mean `ã′` (`linLottery_sum`, `linLottery_mean`, `linLottery_nonneg`); an
  instance of the hypotheses is `lottery_instance`. So the remark on p. 702 that the mean is
  exact "only if `k̃′` were a linear function of `k̃`" does not concern the lottery step (it can
  only refer to approximating a continuous distribution by grid masses).
* Newborns (item 11, p. 638, and p. 652): mass `µ¹` at zero wealth (`newborn_mass`); the
  numbers of p. 653 (`p653_example`).
* Bequests (11.21): from Appendix A.10 (Chapter 10's `appendix_10_bequests`) accidental bequests
  in the distribution form are `B̃eq/(1 + g_A) = Σ_{s=1}^{T} Σ (1 − φ^s)ã′f` (`eq_11_21`), summing
  from age 1. The printed sum from `s = 2` omits the bequests of the youngest cohort
  (`eq_11_21_printed_misses_age_one`), which are positive at the book's own numbers
  (`p653_age_one_bequest_pos`) (correction).
* Aggregation: (11.37) `K̃ = Ω̃ − B̃`, and the steady-state form of (11.22) used on p. 654
  (`eq_11_22_steady_state`).
-/

namespace HM.OLGUncertainty

open Finset HM.OLGPerfectForesight

/-! ### Age shares -/

/-- HM, (11.27), p. 644: the normalised cohort shares sum to one (Chapter 10's
`ageShare_sum`). -/
theorem eq_11_27 {φ : ℕ → ℝ} {n : ℝ} {T : ℕ} (hφ : ∀ s, 0 < φ s) (hn : 0 < 1 + n) (hT : 0 < T) :
    ∑ s ∈ range T, ageShare φ n T s = 1 :=
  ageShare_sum hφ hn hT

/-- HM, (11.28), p. 645: `µ^{s+1} = φ^sµ^s/(1 + n)` (Chapter 10's `ageShare_recursion`). -/
theorem eq_11_28 (φ : ℕ → ℝ) (n : ℝ) (T s : ℕ) :
    ageShare φ n T (s + 1) = φ (s + 1) * ageShare φ n T s / (1 + n) :=
  ageShare_recursion φ n T s

/-- HM, (11.28)–(11.30), p. 645: from `N^s_t = φ^{s−1}N^{s−1}_{t−1}` (11.30) and
`N_t = (1 + n)N_{t−1}`, the shares satisfy `µ^s_t = φ^{s−1}µ^{s−1}_{t−1}/(1 + n)`. -/
theorem eq_11_28_derivation {Ns Ns1 N N1 φ n : ℝ} (hN1 : N1 ≠ 0) (hn : 1 + n ≠ 0)
    (h30 : Ns = φ * Ns1) (hpop : N = (1 + n) * N1) : Ns / N = φ * (Ns1 / N1) / (1 + n) :=
  eq_10_18 hN1 hn h30 hpop

/-! ### The distribution step with lotteries -/

variable {E Θ G : Type*} [Fintype E] [Fintype Θ] [Fintype G]

/-- HM, p. 653 and the "SET" pseudocode of p. 702: the measure at age `s + 1` from the measure
`f` at age `s`: `f′(e, θ′, i) = φ^s/(1 + n) Σ_{θ,j} Prob(θ′|θ)f(e, θ, j)w(ã′(e, θ, j), i)`, where
`w(ã′, i)` is the lottery weight that next-period wealth `ã′` puts on grid point `i`. -/
noncomputable def cohortNext (φ n : ℝ) (Pθ : Θ → Θ → ℝ) (pol : E → Θ → G → ℝ) (w : ℝ → G → ℝ)
    (f : E → Θ → G → ℝ) : E → Θ → G → ℝ :=
  fun e θ' i => φ / (1 + n) * ∑ θ, ∑ j, Pθ θ θ' * f e θ j * w (pol e θ j) i

/-- Reordering the four sums of the distribution step. -/
theorem cohort_sum_swap {X : Θ → G → Θ → G → ℝ} :
    ∑ θ', ∑ i, ∑ θ, ∑ j, X θ' i θ j = ∑ θ, ∑ j, ∑ θ', ∑ i, X θ' i θ j := by
  calc ∑ θ', ∑ i, ∑ θ, ∑ j, X θ' i θ j = ∑ θ', ∑ θ, ∑ i, ∑ j, X θ' i θ j :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ θ, ∑ θ', ∑ i, ∑ j, X θ' i θ j := sum_comm
    _ = ∑ θ, ∑ θ', ∑ j, ∑ i, X θ' i θ j :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ θ, ∑ j, ∑ θ', ∑ i, X θ' i θ j := sum_congr rfl fun _ _ => sum_comm

/-- HM, pp. 653 and 702: the step multiplies the total mass by `φ^s/(1 + n)` (rows of the
transition matrix and lottery weights sum to one). -/
theorem cohortNext_mass {φ n : ℝ} {Pθ : Θ → Θ → ℝ} {pol : E → Θ → G → ℝ} {w : ℝ → G → ℝ}
    (hP : ∀ θ, ∑ θ', Pθ θ θ' = 1) (hw : ∀ x, ∑ i, w x i = 1) (f : E → Θ → G → ℝ) :
    ∑ e, ∑ θ', ∑ i, cohortNext φ n Pθ pol w f e θ' i = φ / (1 + n) * ∑ e, ∑ θ, ∑ j, f e θ j := by
  simp only [cohortNext, ← mul_sum]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [cohort_sum_swap (X := fun θ' i θ j => Pθ θ θ' * f e θ j * w (pol e θ j) i)]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun j _ => ?_
  simp only [← mul_sum, ← sum_mul, hw, mul_one, hP, one_mul]

/-- **HM, p. 702 (the lottery is exact for the mean).** If the lottery weights reproduce the
mean, `Σ_i w(x, i)a_i = x`, the next-period distribution has mean assets
`Σ a_i f′ = φ^s/(1 + n) Σ f(e, θ, j)ã′(e, θ, j)` for any policy `ã′`, linear or not. -/
theorem lottery_mean_exact {φ n : ℝ} {Pθ : Θ → Θ → ℝ} {pol : E → Θ → G → ℝ} {w : ℝ → G → ℝ}
    {grid : G → ℝ} (hP : ∀ θ, ∑ θ', Pθ θ θ' = 1) (hwm : ∀ x, ∑ i, w x i * grid i = x)
    (f : E → Θ → G → ℝ) :
    ∑ e, ∑ θ', ∑ i, grid i * cohortNext φ n Pθ pol w f e θ' i
      = φ / (1 + n) * ∑ e, ∑ θ, ∑ j, f e θ j * pol e θ j := by
  simp only [cohortNext, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [cohort_sum_swap (X := fun θ' i θ j => grid i * (φ / (1 + n) *
    (Pθ θ θ' * f e θ j * w (pol e θ j) i)))]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun j _ => ?_
  have h1 : ∀ θ', ∑ i, grid i * (φ / (1 + n) * (Pθ θ θ' * f e θ j * w (pol e θ j) i))
      = φ / (1 + n) * (Pθ θ θ' * f e θ j) * ∑ i, w (pol e θ j) i * grid i := by
    intro θ'
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [h1, hwm]
  have h2 : ∑ θ', φ / (1 + n) * (Pθ θ θ' * f e θ j) * pol e θ j
      = φ / (1 + n) * f e θ j * pol e θ j * ∑ θ', Pθ θ θ' := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [h2, hP]
  ring

/-- HM, p. 653: the two-point lottery between adjacent grid points `a_k < a_{k+1}` puts
`(a_{k+1} − ã′)/(a_{k+1} − a_k)` on `a_k` and `(ã′ − a_k)/(a_{k+1} − a_k)` on `a_{k+1}`. -/
noncomputable def linLottery (ak ak1 x : ℝ) : ℝ × ℝ :=
  ((ak1 - x) / (ak1 - ak), (x - ak) / (ak1 - ak))

/-- The two weights sum to one. -/
theorem linLottery_sum {ak ak1 : ℝ} (h : ak < ak1) (x : ℝ) :
    (linLottery ak ak1 x).1 + (linLottery ak ak1 x).2 = 1 := by
  have : ak1 - ak ≠ 0 := by linarith
  simp only [linLottery]
  field_simp
  ring

/-- The lottery has mean `ã′`. -/
theorem linLottery_mean {ak ak1 : ℝ} (h : ak < ak1) (x : ℝ) :
    (linLottery ak ak1 x).1 * ak + (linLottery ak ak1 x).2 * ak1 = x := by
  have : ak1 - ak ≠ 0 := by linarith
  simp only [linLottery]
  field_simp
  ring

/-- For `ã′ ∈ [a_k, a_{k+1}]` the weights are probabilities. -/
theorem linLottery_nonneg {ak ak1 x : ℝ} (h : ak < ak1) (hx : x ∈ Set.Icc ak ak1) :
    0 ≤ (linLottery ak ak1 x).1 ∧ 0 ≤ (linLottery ak ak1 x).2 := by
  simp only [linLottery]
  exact ⟨div_nonneg (by linarith [hx.2]) (by linarith),
    div_nonneg (by linarith [hx.1]) (by linarith)⟩

/-- An instance of the lottery hypotheses: on the grid `{0, 1}` the weights `(1 − x, x)` sum to
one and have mean `x` (they are the two-point lottery `linLottery 0 1 x`). -/
theorem lottery_instance (x : ℝ) :
    ∑ i : Fin 2, ![1 - x, x] i = 1 ∧ ∑ i : Fin 2, ![1 - x, x] i * ![(0 : ℝ), 1] i = x ∧
      linLottery 0 1 x = (1 - x, x) := by
  refine ⟨by simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two], ?_⟩
  simp [linLottery]

/-- HM, item 11, p. 638, and p. 652: newborns have measure `µ¹ν(θ)π(e)` at zero wealth and none
elsewhere; their total mass is `µ¹` when `Σν = Σπ = 1`. -/
theorem newborn_mass [DecidableEq G] {mu1 : ℝ} {ν : Θ → ℝ} {π : E → ℝ} (g0 : G)
    (hν : ∑ θ, ν θ = 1) (hπ : ∑ e, π e = 1) :
    ∑ e, ∑ θ, ∑ i, (if i = g0 then mu1 * ν θ * π e else 0) = mu1 := by
  simp only [sum_ite_eq', mem_univ, ite_true]
  have h : ∀ e θ, mu1 * ν θ * π e = π e * (mu1 * ν θ) := fun _ _ => by ring
  simp only [h, ← mul_sum, hν, mul_one, ← sum_mul, hπ, one_mul]

/-- HM, pp. 652–653: the worked example: the low-skilled newborn with `θ₄` has measure
`µ¹ν(θ₄)/2 = 0.02118 · 0.2010/2 ≈ 0.00213`; next period's measure is
`0.002129 · φ¹/(1 + n) = 0.002129 · 0.9992/1.00754 ≈ 0.002111`, and `1/(1 + n) ≈ 0.9925`. -/
theorem p653_example :
    0.002128 < (0.02118 : ℝ) * 0.2010 / 2 ∧ (0.02118 : ℝ) * 0.2010 / 2 < 0.00213 ∧
      0.002111 < (0.002129 : ℝ) * 0.9992 / 1.00754 ∧
      (0.002129 : ℝ) * 0.9992 / 1.00754 < 0.0021115 ∧
      0.99251 < (1 : ℝ) / 1.00754 ∧ (1 : ℝ) / 1.00754 < 0.99253 := by
  norm_num

/-! ### Accidental bequests (11.21) -/

variable {X : Type*} [Fintype X]

/-- **HM, (11.21), p. 637, corrected.** Appendix A.10 (Chapter 10's `appendix_10_bequests`,
derived from the budgets, the government budget and the goods market) gives
`B̃eq = (1 + g_A)Σ_{s=1}^{T} µ^s(1 − φ^s)(k̃′^s + b̃′^s)`. If the age-`s` holdings aggregate the
distribution, `µ^s(k̃′^s + b̃′^s) = Σ_x ã′(s, x)f(s, x)`, then
`B̃eq/(1 + g_A) = Σ_{s=1}^{T} Σ_x (1 − φ^s)ã′(s, x)f(s, x)`, summing from age one. -/
theorem eq_11_21 {T : ℕ} {g Beq : ℝ} (hg : 1 + g ≠ 0) {μ φ kn bn : ℕ → ℝ} {f apol : ℕ → X → ℝ}
    (hA10 : Beq = (1 + g) * ∑ s ∈ range T, μ (s + 1) * (1 - φ (s + 1)) * (kn (s + 1) + bn (s + 1)))
    (hagg : ∀ s, μ s * (kn s + bn s) = ∑ x, apol s x * f s x) :
    Beq / (1 + g) = ∑ s ∈ range T, ∑ x, (1 - φ (s + 1)) * apol (s + 1) x * f (s + 1) x := by
  rw [hA10, mul_div_cancel_left₀ _ hg]
  refine sum_congr rfl fun s _ => ?_
  rw [show μ (s + 1) * (1 - φ (s + 1)) * (kn (s + 1) + bn (s + 1))
      = (1 - φ (s + 1)) * (μ (s + 1) * (kn (s + 1) + bn (s + 1))) by ring, hagg, mul_sum]
  exact sum_congr rfl fun x _ => by ring

/-- HM, (11.21), p. 637 (correction): the printed sum starts at `s = 2`; it falls short of the
correct sum by the bequests of the youngest cohort, `(1 − φ¹)Σ_x ã′(1, x)f(1, x)`. -/
theorem eq_11_21_printed_misses_age_one {T : ℕ} (hT : 1 ≤ T) {φ : ℕ → ℝ} {f apol : ℕ → X → ℝ} :
    ∑ s ∈ range T, ∑ x, (1 - φ (s + 1)) * apol (s + 1) x * f (s + 1) x
      = ∑ x, (1 - φ 1) * apol 1 x * f 1 x
        + ∑ s ∈ Ico 1 T, ∑ x, (1 - φ (s + 1)) * apol (s + 1) x * f (s + 1) x := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]

/-- HM, pp. 652–653 (the omitted term is positive at the book's numbers): the age-1 household
with measure `0.002129` saves `ã′ = 0.008365` and survives with `φ¹ = 0.9992`, contributing
`(1 − 0.9992) · 0.008365 · 0.002129 > 0` to bequests. -/
theorem p653_age_one_bequest_pos : 0 < (1 - (0.9992 : ℝ)) * 0.008365 * 0.002129 := by norm_num

/-! ### Aggregation -/

/-- HM, (11.20) and (11.37), p. 654: capital-market clearing `Ω̃ = B̃ + K̃` gives `K̃ = Ω̃ − B̃`. -/
theorem eq_11_37 {Om B K : ℝ} (h : Om = B + K) : K = Om - B := by linarith

/-- HM, (11.22) and p. 654: in the stationary equilibrium (`K̃′ = K̃`), goods-market clearing
reads `Ỹ = C̃ + G̃ + [(1 + n)(1 + g_A) − (1 − δ)]K̃`; by Walras' law it is implied by the other
conditions (Chapter 10's `appendix_10_aggregate_identity`). -/
theorem eq_11_22_steady_state {Y C Gv K K' n g δ : ℝ} (hK : K' = K)
    (h22 : Y = C + Gv + (1 + g) * (1 + n) * K' - (1 - δ) * K) :
    Y = C + Gv + ((1 + n) * (1 + g) - (1 - δ)) * K := by
  rw [h22, hK]; ring

/-- HM, Algorithm 11.2.1, Step 7, pp. 654–655: the damped update `x ↦ 0.2F(x) + 0.8x` of the
aggregates has exactly the fixed points of `F` (the book claims no convergence). -/
theorem algorithm_11_2_1_damped_fixed_iff {F : ℝ → ℝ} {x : ℝ} :
    0.2 * F x + 0.8 * x = x ↔ F x = x := by
  constructor <;> intro h <;> linarith

/-- HM, p. 656: `B̃ = Ω̃ − K̃ = 1.824 − 1.486 = 0.338`, capital is `81.5%` of wealth, and the
demand shares `51.3% + 18.0% + 30.7%` add to one (p. 657). -/
theorem p656_aggregates :
    (1.824 : ℝ) - 1.486 = 0.338 ∧ |(1.486 : ℝ) / 1.824 - 0.815| < 0.001 ∧
      (0.513 : ℝ) + 0.180 + 0.307 = 1 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  rw [abs_lt]; constructor <;> norm_num

end HM.OLGUncertainty
