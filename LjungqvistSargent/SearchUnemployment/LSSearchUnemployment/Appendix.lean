/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.Firing
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# More numerical dynamic programming (LS Appendix 6.A, pp. 201–204)

## 6.A.1 Search with Markov wages

Wages `w̃ᵢ` follow a Markov chain `P` on `n` states and `v = max{w̃/(1 − β), βPv}`.

* The Bellman operator is a `β`-contraction on `ℝⁿ` (`appx_contracting`), so the Bellman
  equation has a unique solution.
* With independent offers (all rows of `P` equal) the policy has the reservation-wage form
  (`appx_iid_reservation`).
* Correction: the text says that restrictions making `w` positively serially correlated give the
  reservation form. They do not, even when the rows of `P` are stochastically monotone: with
  `w̃ = (1, 2, 10)`, `β = 9/10` and rows `δ₁, δ₃, δ₃`, the wage is positively autocorrelated under
  the stationary distribution `(1/2, 0, 1/2)`, yet the worker accepts `w̃₁` and `w̃₃` and rejects
  `w̃₂` (`appx_counterexample`).

## 6.A.2 A Jovanovic model

* (6.A.1): the rows of the tridiagonal `P_t` are probability vectors for `qᵗ ≤ 1/2`
  (`eq_6_A_1`).
* (6.A.2b): `v_{T+1} = max{w̃ + β(1 − λ)v_{T+1} + βλQ, βQ + c}` holds iff
  `v_{T+1} = max{(w̃ + βλQ)/(1 − β(1 − λ)), βQ + c}` (`eq_6_A_2b`).
* Wage distributions: `δ_k` is a probability vector on the accepted wages (`appx_delta`),
  `γ_{k+1} = Σᵢ P_k(i, ·)δ_k(i)` is one too (`appx_gamma`), and the separation probability is
  `Q(j) = Σ_{h<ρ(j)} γ_j(h) = 1 − Σ_{h ≥ ρ(j)} γ_j(h)` (`appx_separation`).

The figures are numerical.
-/

namespace LS.SearchUnemployment

open Finset

variable {n : ℕ}

/-- The Bellman operator `v ↦ max{w̃/(1 − β), βPv}` of 6.A.1. -/
noncomputable def appxT (w : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (β : ℝ) (v : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  max (w i / (1 - β)) (β * ∑ j, P i j * v j)

/-- LS, p. 201: for a stochastic matrix `P`, the Bellman operator is a `β`-contraction. -/
theorem appx_contracting (w : Fin n → ℝ) {P : Fin n → Fin n → ℝ} (hP0 : ∀ i j, 0 ≤ P i j)
    (hP1 : ∀ i, ∑ j, P i j = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith ⟨β, hβ0⟩ (appxT w P β) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun v v' => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun i => ?_
  rw [Real.dist_eq, appxT, appxT]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg hβ0, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ hβ0
  calc |∑ j, (P i j * v j - P i j * v' j)| ≤ ∑ j, |P i j * v j - P i j * v' j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, P i j * dist v v' := Finset.sum_le_sum fun j _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hP0 i j)]
        exact mul_le_mul_of_nonneg_left (by rw [← Real.dist_eq]; exact dist_le_pi_dist v v' j)
          (hP0 i j)
    _ = dist v v' := by rw [← Finset.sum_mul, hP1 i, one_mul]

/-- LS, p. 201: with independent offers, `P(i, ·) = µ` for all `i`, any solution of the Bellman
equation has the reservation-wage form: accept `w̃ᵢ` iff `w̃ᵢ ≥ w̄`. -/
theorem appx_iid_reservation (w : Fin n → ℝ) (μ : Fin n → ℝ) {β : ℝ} (hβ1 : β < 1)
    (v : Fin n → ℝ) :
    ∃ wb, ∀ i, β * ∑ j, μ j * v j ≤ w i / (1 - β) ↔ wb ≤ w i :=
  ⟨(1 - β) * (β * ∑ j, μ j * v j), fun i => by
    rw [le_div_iff₀ (sub_pos.2 hβ1), mul_comm]⟩

/-- The wages, the matrix and the values of the counterexample in `appx_counterexample`. -/
def appxW : Fin 3 → ℝ := ![1, 2, 10]

def appxP : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 0, 1], ![0, 0, 1]]

def appxVex : Fin 3 → ℝ := ![10, 90, 100]

/-- Correction (LS, p. 201): positive serial correlation, even with stochastically monotone rows,
does not give a reservation wage. With `w̃ = (1, 2, 10)`, `β = 9/10` and rows `δ₁, δ₃, δ₃`:
`P` is stochastic with rows increasing in first-order stochastic dominance, `(1/2, 0, 1/2)` is
stationary with `Cov(w_t, w_{t+1}) = 81/4 > 0`, `v = (10, 90, 100)` solves the Bellman equation
(so is its unique solution), and the worker accepts `w̃₁`, rejects `w̃₂` and accepts `w̃₃`; so
no `w̄` makes "accept iff `w̃ᵢ ≥ w̄`" optimal. -/
theorem appx_counterexample :
    (∀ i j, 0 ≤ appxP i j) ∧ (∀ i, ∑ j, appxP i j = 1) ∧
      (∀ k : Fin 3, ∀ i i' : Fin 3, i ≤ i' →
        ∑ j ∈ univ.filter (k ≤ ·), appxP i j ≤ ∑ j ∈ univ.filter (k ≤ ·), appxP i' j) ∧
      StrictMono appxW ∧
      (∀ j, ∑ i, ![1 / 2, 0, 1 / 2] i * appxP i j = ![(1 : ℝ) / 2, 0, 1 / 2] j) ∧
      (∑ i, ![(1 : ℝ) / 2, 0, 1 / 2] i * appxW i * ∑ j, appxP i j * appxW j) -
          (∑ i, ![(1 : ℝ) / 2, 0, 1 / 2] i * appxW i) ^ 2 = 81 / 4 ∧
      appxT appxW appxP (9 / 10) appxVex = appxVex ∧
      (9 / 10 * ∑ j, appxP 0 j * appxVex j ≤ appxW 0 / (1 - 9 / 10)) ∧
      (appxW 1 / (1 - 9 / 10) < 9 / 10 * ∑ j, appxP 1 j * appxVex j) ∧
      (9 / 10 * ∑ j, appxP 2 j * appxVex j ≤ appxW 2 / (1 - 9 / 10)) ∧
      ¬ ∃ wb, ∀ i, (9 / 10 * ∑ j, appxP i j * appxVex j ≤ appxW i / (1 - 9 / 10) ↔
        wb ≤ appxW i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [appxP]
  · intro i
    fin_cases i <;> simp [appxP, Fin.sum_univ_three]
  · intro k i i' h
    fin_cases k <;> fin_cases i <;> fin_cases i' <;>
      simp_all [appxP, Finset.sum_filter, Fin.sum_univ_three, Fin.le_def]
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> norm_num [appxW]
  · intro j
    fin_cases j <;> simp [appxP, Fin.sum_univ_three]
  · simp [appxP, appxW, Fin.sum_univ_three]
    norm_num
  · funext i
    fin_cases i <;> simp [appxT, appxP, appxW, appxVex, Fin.sum_univ_three] <;> norm_num
  · simp [appxP, appxW, appxVex, Fin.sum_univ_three]
    norm_num
  · simp [appxP, appxW, appxVex, Fin.sum_univ_three]
    norm_num
  · simp [appxP, appxW, appxVex, Fin.sum_univ_three]
    norm_num
  · rintro ⟨wb, hwb⟩
    have h0 := (hwb 0).1 (by simp [appxP, appxW, appxVex, Fin.sum_univ_three]; norm_num)
    have h1 : ¬ wb ≤ appxW 1 := fun h => by
      have := (hwb 1).2 h
      simp [appxP, appxW, appxVex, Fin.sum_univ_three] at this
      norm_num at this
    exact h1 (h0.trans (by simp [appxW]))

/-- **(6.A.1)** (LS, p. 202): with `p = qᵗ ∈ [0, 1/2]`, the interior rows `(p, 1 − 2p, p)` and the
end rows `(1 − p, p)` of `P_t` are probability vectors. -/
theorem eq_6_A_1 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    (0 ≤ p ∧ 0 ≤ 1 - 2 * p ∧ p + (1 - 2 * p) + p = 1) ∧ (0 ≤ 1 - p ∧ (1 - p) + p = 1) := by
  refine ⟨⟨h0, by linarith, by ring⟩, ⟨by linarith, by ring⟩⟩

/-- **(6.A.2b)** (LS, p. 202): `x = max{w + β(1 − λ)x + βλQ, βQ + c}` iff
`x = max{(w + βλQ)/(1 − β(1 − λ)), βQ + c}`, for `0 ≤ β < 1` and `0 ≤ λ`. -/
theorem eq_6_A_2b {β lam w Q c x : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam : 0 ≤ lam) :
    x = max (w + β * (1 - lam) * x + β * lam * Q) (β * Q + c) ↔
      x = max ((w + β * lam * Q) / (1 - β * (1 - lam))) (β * Q + c) := by
  rw [← fire_scalar (by nlinarith)]
  constructor <;> intro h <;> refine h.trans ?_ <;> congr 1 <;> ring

/-- The conditional wage distribution `δ(i) = γ(i)/Σ_{h ≥ ρ} γ(h)` on the accepted wages
`i ≥ ρ`. -/
noncomputable def appxDelta (γ : Fin n → ℝ) (ρ : Fin n) (i : Fin n) : ℝ :=
  if ρ ≤ i then γ i / ∑ h ∈ univ.filter (ρ ≤ ·), γ h else 0

/-- LS, p. 203: `δ_k` is a probability vector supported on `i ≥ ρ(k)`. -/
theorem appx_delta {γ : Fin n → ℝ} (hγ : ∀ i, 0 ≤ γ i) {ρ : Fin n}
    (hpos : 0 < ∑ h ∈ univ.filter (ρ ≤ ·), γ h) :
    (∀ i, 0 ≤ appxDelta γ ρ i) ∧ ∑ i, appxDelta γ ρ i = 1 := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold appxDelta
    split_ifs
    · exact div_nonneg (hγ i) hpos.le
    · exact le_rfl
  · have : ∑ i, appxDelta γ ρ i = ∑ i ∈ univ.filter (ρ ≤ ·), γ i /
        ∑ h ∈ univ.filter (ρ ≤ ·), γ h := by
      rw [Finset.sum_filter]
      rfl
    rw [this, ← Finset.sum_div, div_self hpos.ne']

/-- LS, p. 203: `γ_{k+1}(j) = Σᵢ P_k(i, j)δ_k(i)` is a probability vector when `P_k` is
stochastic and `δ_k` is a probability vector. -/
theorem appx_gamma {P : Fin n → Fin n → ℝ} (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1)
    {δ : Fin n → ℝ} (hδ0 : ∀ i, 0 ≤ δ i) (hδ1 : ∑ i, δ i = 1) :
    (∀ j, 0 ≤ ∑ i, P i j * δ i) ∧ ∑ j, ∑ i, P i j * δ i = 1 := by
  refine ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hP0 i j) (hδ0 i), ?_⟩
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hP1, one_mul, hδ1]

/-- LS, p. 204: the probability of separating at tenure `j`,
`Q(j) = Σ_{h<ρ(j)} γ_j(h) = 1 − Σ_{h ≥ ρ(j)} γ_j(h)`. -/
theorem appx_separation {γ : Fin n → ℝ} (hγ1 : ∑ h, γ h = 1) (ρ : Fin n) :
    ∑ h ∈ univ.filter (· < ρ), γ h = 1 - ∑ h ∈ univ.filter (ρ ≤ ·), γ h := by
  rw [← hγ1, ← Finset.sum_filter_add_sum_filter_not univ (· < ρ)]
  have : univ.filter (fun h : Fin n => ¬ h < ρ) = univ.filter (ρ ≤ ·) := by
    ext h
    simp
  rw [this]
  ring

end LS.SearchUnemployment
