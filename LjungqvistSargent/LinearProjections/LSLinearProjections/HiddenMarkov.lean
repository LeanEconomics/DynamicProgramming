/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PartialInformation.HMChain
import Mathlib.Data.Matrix.Mul

/-!
# Hidden Markov models and the nonlinear filter

Ljungqvist and Sargent, Appendix B, §B.2–B.3, pp. 1387–1389. The `N` hidden states are the unit
vectors `eᵢ` (`hm_e i`) and the `M` signals the unit vectors `f_j`; `P` is the transition matrix
(`Pᵢⱼ = Prob(x_{t+1} = eⱼ | x_t = eᵢ)`) and `Q` the `N × M` emission matrix
(`Qᵢⱼ = Prob(y_t = f_j | x_t = eᵢ)`). The algebra is Miao's (`PartialInformation.HMChain`,
`PartialInformation.HMFilter`), imported and restated here in the appendix's notation.

* §B.2: `E[x_{t+1} | x_t] = P′x_t` and the residual `v_{t+1} = x_{t+1} − P′x_t` is a martingale
  difference (`hmm_state_condMean`, `hmm_state_mds`); `E[y_t | x_t] = Q′x_t` and
  `u_t = y_t − Q′x_t` has conditional mean zero (`hmm_obs_condMean`, `hmm_obs_mds`); that
  `Pᵢⱼ` is the conditional probability of the path model (`hmm_markov`).
* Footnote 1: `x x′ = diag x` for a unit vector (`hmm_fn1_unit_outer`),
  `P′x_t (P′x_t)′ = P′ diag(x_t) P` (`hmm_fn1_outer_mean`), the expansion
  `v v′ = diag(P′x) + diag(v) − P′ diag(x) P − P′x v′ − v (P′x)′` (`hmm_fn1_expansion`), and the
  conditional covariances `E[v v′ | x_t] = diag(P′x_t) − P′ diag(x_t) P`,
  `E[u u′ | x_t] = diag(Q′x_t) − Q′ diag(x_t) Q` (`hmm_fn1_state_cov`, `hmm_fn1_obs_cov`).
* §B.3 and footnote 2: the joint predictive `p(ξ_t, η_t | ηᵗ⁻¹) = Σ p(η_t | ξ_t) p(ξ_t | ξ_{t−1})
  p(ξ_{t−1} | ηᵗ⁻¹)` (`hmm_fn2_joint`); the predictive likelihood `p(η_t | ηᵗ⁻¹) = ⟨ρ̃, 1⟩`
  (`hmm_predictive_lik`); Bayes' rule `ρᵢ(t+1) = Σₛ Qᵢⱼ Pₛᵢ ρₛ(t) / Σᵢ Σₛ Qᵢⱼ Pₛᵢ ρₛ(t)`
  (`hmm_bayes_rule`); the recursion `ρ̃(t+1) = diag(Q_j) P′ ρ(t)`, `ρ(t+1) = ρ̃/⟨ρ̃, 1⟩`
  (`hmm_filter_recursion`); `ρ(t)` is a probability vector (`hmm_filter_sum`,
  `hmm_filter_nonneg`).

Departures. Footnote 1 prints the last term of the expansion of `v v′` as `− P′x_t v′_{t+1}
(P′x_t)′`, which is not a well-formed product: it is `− P′x_t v′_{t+1} − v_{t+1}(P′x_t)′`. In
§B.3 `1` is the vector of ones (the text says "the unit vector"). Miao's dates start at `0`, so
the history `η₁, …, η_t` of the text is `ys : Fin (t + 1) → Z` here.
-/

namespace LS.LinearProjections

open Matrix Miao.PartialInformation

variable {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- LS, §B.2, p. 1387: `E[x_{t+1} | x_t] = P′x_t`, for `x_t = eᵢ`. -/
theorem hmm_state_condMean (P : Matrix X X ℝ) (i : X) : hm_condE P i id = Pᵀ *ᵥ hm_e i :=
  eq_10_13 P i

/-- LS, §B.2, p. 1387: the state-space form `x_{t+1} = P′x_t + v_{t+1}` with
`E[v_{t+1} | x_t] = 0` (`v_{t+1}` is a martingale difference), for a stochastic `P`. -/
theorem hmm_state_mds (P : Matrix X X ℝ) (hP : ∀ i, ∑ j, P i j = 1) (i : X) :
    (∀ z : X → ℝ, z = Pᵀ *ᵥ hm_e i + (z - Pᵀ *ᵥ hm_e i)) ∧
      hm_condE P i (fun z => z - Pᵀ *ᵥ hm_e i) = 0 :=
  ⟨fun z => by abel, eq_10_13_mds P hP i⟩

/-- LS, §B.2, p. 1387: `E[y_t | x_t] = Q′x_t`, for `x_t = eᵢ`. -/
theorem hmm_obs_condMean (Q : Matrix X Z ℝ) (i : X) : hm_condE Q i id = Qᵀ *ᵥ hm_e i :=
  eq_10_14 Q i

/-- LS, §B.2, pp. 1387–1388: the observer equation `y_t = Q′x_t + u_t` with
`E[u_t | x_t] = 0`, for a stochastic `Q`. -/
theorem hmm_obs_mds (Q : Matrix X Z ℝ) (hQ : ∀ i, ∑ j, Q i j = 1) (i : X) :
    (∀ z : Z → ℝ, z = Qᵀ *ᵥ hm_e i + (z - Qᵀ *ᵥ hm_e i)) ∧
      hm_condE Q i (fun z => z - Qᵀ *ᵥ hm_e i) = 0 :=
  ⟨fun z => by abel, eq_10_14_mds Q hQ i⟩

omit [Fintype Z] [DecidableEq Z] in
/-- LS, §B.2, p. 1387: `Pᵢⱼ = Prob(x_{t+1} = eⱼ | x_t = eᵢ)` in the path model: the pair law of
`(x_t, x_{t+1})` is the law of `x_t` times `P`. -/
theorem hmm_markov (μ0 : X → ℝ) (P : Matrix X X ℝ) (t : ℕ) (i j : X) :
    hm_pairLaw μ0 P t i j = hm_margLaw μ0 P t i * P i j :=
  hm_markov μ0 P t i j

omit [Fintype X] in
/-- LS, footnote 1, p. 1388: for a unit vector, `x x′ = diag x`. -/
theorem hmm_fn1_unit_outer (j : X) : vecMulVec (hm_e j) (hm_e j) = diagonal (hm_e j) :=
  hm_unit_outer j

/-- LS, footnote 1, p. 1388: `P′x_t (P′x_t)′ = P′ diag(x_t) P` for a unit vector `x_t = eᵢ`. -/
theorem hmm_fn1_outer_mean (P : Matrix X X ℝ) (i : X) :
    vecMulVec (Pᵀ *ᵥ hm_e i) (Pᵀ *ᵥ hm_e i) = Pᵀ * diagonal (hm_e i) * P := by
  rw [hm_transpose_mulVec_e]
  ext k l
  simp only [vecMulVec_apply, mul_apply, transpose_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hm_e]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- LS, footnote 1, p. 1388 (corrected): with `x_{t+1} = eⱼ`, `x_t = eᵢ` and
`v_{t+1} = x_{t+1} − P′x_t`,
`v v′ = diag(P′x_t) + diag(v) − P′ diag(x_t) P − P′x_t v′ − v (P′x_t)′`. The book prints the last
two terms as the ill-formed product `− P′x_t v′_{t+1} (P′x_t)′`. -/
theorem hmm_fn1_expansion (P : Matrix X X ℝ) (i j : X) :
    vecMulVec (hm_e j - Pᵀ *ᵥ hm_e i) (hm_e j - Pᵀ *ᵥ hm_e i) =
      diagonal (Pᵀ *ᵥ hm_e i) + diagonal (hm_e j - Pᵀ *ᵥ hm_e i) - Pᵀ * diagonal (hm_e i) * P -
        vecMulVec (Pᵀ *ᵥ hm_e i) (hm_e j - Pᵀ *ᵥ hm_e i) -
        vecMulVec (hm_e j - Pᵀ *ᵥ hm_e i) (Pᵀ *ᵥ hm_e i) := by
  rw [(hm_vv_expansion j (Pᵀ *ᵥ hm_e i)).2.2, hmm_fn1_outer_mean]
  abel

/-- LS, footnote 1, p. 1388: `E[v_{t+1}v′_{t+1} | x_t] = diag(P′x_t) − P′ diag(x_t) P`, for
`x_t = eᵢ` and a stochastic `P`. -/
theorem hmm_fn1_state_cov (P : Matrix X X ℝ) (hP : ∀ i, ∑ j, P i j = 1) (i : X) :
    hm_condE P i (fun z => vecMulVec (z - Pᵀ *ᵥ hm_e i) (z - Pᵀ *ᵥ hm_e i)) =
      diagonal (Pᵀ *ᵥ hm_e i) - Pᵀ * diagonal (hm_e i) * P :=
  eq_10_13_cov P hP i

/-- LS, footnote 1, p. 1388: `E[u_t u′_t | x_t] = diag(Q′x_t) − Q′ diag(x_t) Q`, for `x_t = eᵢ`
and a stochastic `Q`. -/
theorem hmm_fn1_obs_cov (Q : Matrix X Z ℝ) (hQ : ∀ i, ∑ j, Q i j = 1) (i : X) :
    hm_condE Q i (fun z => vecMulVec (z - Qᵀ *ᵥ hm_e i) (z - Qᵀ *ᵥ hm_e i)) =
      diagonal (Qᵀ *ᵥ hm_e i) - Qᵀ * diagonal (hm_e i) * Q :=
  eq_10_14_cov Q hQ i

/-- LS, §B.3, p. 1389: the unnormalised filter `ρ̃(t + 1) = diag(Q_j) P′ ρ(t)`, where `Q_j` is
the `j`-th column of `Q`. -/
def hmm_rhoTilde (P : Matrix X X ℝ) (Q : X → Z → ℝ) (j : Z) (ρ : X → ℝ) : X → ℝ :=
  diagonal (fun i => Q i j) *ᵥ (Pᵀ *ᵥ ρ)

omit [Fintype Z] [DecidableEq Z] in
/-- The entries of `ρ̃(t + 1)`: `ρ̃ᵢ = Σₛ Qᵢⱼ Pₛᵢ ρₛ(t)`. -/
theorem hmm_rhoTilde_apply (P : Matrix X X ℝ) (Q : X → Z → ℝ) (j : Z) (ρ : X → ℝ) (i : X) :
    hmm_rhoTilde P Q j ρ i = ∑ s, Q i j * P s i * ρ s := by
  unfold hmm_rhoTilde
  rw [mulVec_diagonal]
  simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun s _ => by ring)

omit [Fintype Z] [DecidableEq Z] in
/-- LS, footnote 2, p. 1389: `p(ξ_t, η_t | ηᵗ⁻¹) = Σ_{ξ_{t−1}} p(η_t | ξ_t) p(ξ_t | ξ_{t−1})
p(ξ_{t−1} | ηᵗ⁻¹)`, whenever `p(ηᵗ⁻¹) ≠ 0`: the joint of `x_{t+1} = eᵢ` and `y_{t+1} = f_j`
given the history `ys`, divided out of the likelihood, is `ρ̃ᵢ(t + 1)`. -/
theorem hmm_fn2_joint (μ0 : X → ℝ) (P : Matrix X X ℝ) (Q : X → Z → ℝ) (t : ℕ)
    (ys : Fin (t + 1) → Z) (hl : hm_lik μ0 P Q t ys ≠ 0) (j : Z) (i : X) :
    hm_joint μ0 P Q (t + 1) (Fin.snoc ys j) i / hm_lik μ0 P Q t ys =
      hmm_rhoTilde P Q j (hm_post μ0 P Q t ys) i := by
  rw [hmm_rhoTilde_apply]
  exact hm_bayes_joint μ0 P Q t ys hl j i

omit [Fintype Z] [DecidableEq Z] in
/-- LS, §B.3, p. 1389: the predictive likelihood `p(η_{t+1} = j | ηᵗ) = ⟨ρ̃(t + 1), 1⟩`
(the denominator of Bayes' rule), whenever `p(ηᵗ) ≠ 0`. -/
theorem hmm_predictive_lik (μ0 : X → ℝ) (P : Matrix X X ℝ) (Q : X → Z → ℝ) (t : ℕ)
    (ys : Fin (t + 1) → Z) (hl : hm_lik μ0 P Q t ys ≠ 0) (j : Z) :
    hm_lik μ0 P Q (t + 1) (Fin.snoc ys j) / hm_lik μ0 P Q t ys =
      hmm_rhoTilde P Q j (hm_post μ0 P Q t ys) ⬝ᵥ (fun _ => 1) := by
  simp only [dotProduct, mul_one, ← hmm_fn2_joint μ0 P Q t ys hl j]
  rw [← Finset.sum_div]
  rfl

omit [Fintype Z] [DecidableEq Z] in
/-- LS, §B.3, p. 1389: Bayes' rule, `ρᵢ(t + 1) = Σₛ Qᵢⱼ Pₛᵢ ρₛ(t) / Σᵢ Σₛ Qᵢⱼ Pₛᵢ ρₛ(t)` where
`η_{t+1} = j`, whenever `p(ηᵗ) ≠ 0`. -/
theorem hmm_bayes_rule (μ0 : X → ℝ) (P : Matrix X X ℝ) (Q : X → Z → ℝ) (t : ℕ)
    (ys : Fin (t + 1) → Z) (hl : hm_lik μ0 P Q t ys ≠ 0) (j : Z) (i : X) :
    hm_post μ0 P Q (t + 1) (Fin.snoc ys j) i =
      (∑ s, Q i j * P s i * hm_post μ0 P Q t ys s) /
        ∑ i', ∑ s, Q i' j * P s i' * hm_post μ0 P Q t ys s :=
  hm_bayes μ0 P Q t ys hl j i

omit [Fintype Z] [DecidableEq Z] in
/-- LS, §B.3, p. 1389: the recursion `ρ̃(t + 1) = diag(Q_j) P′ ρ(t)`,
`ρ(t + 1) = ρ̃(t + 1) / ⟨ρ̃(t + 1), 1⟩`, with `1` the vector of ones, whenever `p(ηᵗ) ≠ 0`. -/
theorem hmm_filter_recursion (μ0 : X → ℝ) (P : Matrix X X ℝ) (Q : X → Z → ℝ) (t : ℕ)
    (ys : Fin (t + 1) → Z) (hl : hm_lik μ0 P Q t ys ≠ 0) (j : Z) :
    hm_post μ0 P Q (t + 1) (Fin.snoc ys j) =
      fun i => hmm_rhoTilde P Q j (hm_post μ0 P Q t ys) i /
        (hmm_rhoTilde P Q j (hm_post μ0 P Q t ys) ⬝ᵥ (fun _ => 1)) := by
  funext i
  rw [hm_bayes μ0 P Q t ys hl j i, hmm_rhoTilde_apply]
  simp only [dotProduct, mul_one, hmm_rhoTilde_apply]

omit [Fintype Z] [DecidableEq Z] in
/-- LS, §B.3, p. 1389: `ρ(t)` sums to one whenever `p(ηᵗ) ≠ 0`. -/
theorem hmm_filter_sum (μ0 : X → ℝ) (P : Matrix X X ℝ) (Q : X → Z → ℝ) (t : ℕ)
    (ys : Fin (t + 1) → Z) (hl : hm_lik μ0 P Q t ys ≠ 0) : ∑ i, hm_post μ0 P Q t ys i = 1 :=
  hm_post_sum μ0 P Q t ys hl

omit [Fintype Z] [DecidableEq Z] in
/-- LS, §B.3, p. 1389: `ρ(t)` is nonnegative for a nonnegative prior, `P` and `Q`. -/
theorem hmm_filter_nonneg (μ0 : X → ℝ) (P : Matrix X X ℝ) (Q : X → Z → ℝ)
    (hμ : ∀ i, 0 ≤ μ0 i) (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i y, 0 ≤ Q i y) (t : ℕ)
    (ys : Fin (t + 1) → Z) (i : X) : 0 ≤ hm_post μ0 P Q t ys i :=
  hm_post_nonneg μ0 P Q hμ hP hQ t ys i

end LS.LinearProjections
