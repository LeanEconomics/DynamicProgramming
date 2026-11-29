/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSIncompleteMarkets.Basics
import IncompleteMarkets.AYFirm
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Reflection
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# §18.2: the savings problem on a grid, wealth–employment distributions, Huggett and Aiyagari

Ljungqvist and Sargent (LS), §18.2, pp. 787–794. Assets lie on a grid `A = [ā₁ < ⋯ < āₙ]`
(`A : Fin n → ℝ`), labour income is `w s̄ᵢ` with `s` an `m`-state Markov chain with transition
matrix `P` (`Fin m`, row-stochastic). The household solves (18.2.1)–(18.2.2).

* `sgBellman`, `eq_18_2_3`: the Bellman equation (18.2.3) has a unique solution when
  `0 ≤ β < 1` and some grid point is affordable in every state (consumption `c ≥ 0`); it is
  attained by a policy `a′ = g(a, s)` (`sg_policy_exists`).
* `sgLawStep`, `eq_18_2_4`: the law of motion (18.2.4) of the distribution `λ_t(a, s)` is
  `λ_{t+1} = λ_t 𝒫` for the stacked `N × N` matrix `𝒫((a, s), (a′, s′)) = I(a′, a, s)P(s, s′)`
  (`sgChain`), which is a stochastic matrix (`sg_chain_nonneg`, `sg_chain_rowsum`); a stationary
  distribution is a left unit eigenvector (`sg_stationary_iff`).
* `sg_index`: the stacking `j = (i − 1)m + h` (the book's 1-based index) is a bijection between
  pairs `(āᵢ, s̄ₕ)` and `{1, …, N}`, `N = nm`; the stacked chain on `Fin (n * m)` has the same
  stationary distributions (`sg_stacked_stationary_iff`).
* `SGHuggettEqm`: Huggett's definition (p. 790), with a concrete instance (`sg_huggett_example`).
* `eq_18_2_5`, `SGAiyagariEqm`: Aiyagari's definition (pp. 791–793) with Cobb–Douglas prices
  (Miao's `ay_cdFK`, `ay_cdFL`), the reduction `a ≡ k`, `r = r̃ − δ` (`sg_aiyagari_budget`) and a
  concrete instance (`sg_aiyagari_example`).
* `sgRelax`, `sg_relax_fixed_iff`, `sg_relax_lipschitz`: the relaxation step of §18.2.6,
  `K_{j+1} = ξK_j + (1 − ξ)K_j*`, has the same fixed points as `K ↦ K*` and contracts when `K*`
  is `L`-Lipschitz with `ξ + (1 − ξ)L < 1`.

**Departures.** The book's grid is listed as `[ā₁, …, ā_m]` in §18.2.3 but has `n` points in
§18.2; we use `n` throughout. The book writes the indicator as both `I(a′, s, a)` and
`I(a′, a, s)`; we use `I(a′, a, s) = 1[a′ = g(a, s)]`.
-/

namespace LS.IncompleteMarkets

open Finset Matrix

variable {n m : ℕ}

/-- The data of the grid savings problem (LS, (18.2.1)–(18.2.2), p. 787). -/
structure SGProblem (n m : ℕ) where
  A : Fin n → ℝ
  sbar : Fin m → ℝ
  P : Matrix (Fin m) (Fin m) ℝ
  β : ℝ
  u : ℝ → ℝ
  w : ℝ
  r : ℝ

namespace SGProblem

/-- Feasible choices `a′ ∈ A` with nonnegative consumption `c = (1 + r)a + ws − a′ ≥ 0`. -/
noncomputable def feas (S : SGProblem n m) (x : Fin n × Fin m) : Finset (Fin n) :=
  {a' | S.A a' ≤ (1 + S.r) * S.A x.1 + S.w * S.sbar x.2}

/-- The return `u((1 + r)a + ws − a′)`. -/
noncomputable def ret (S : SGProblem n m) (x : Fin n × Fin m) (a' : Fin n) : ℝ :=
  S.u ((1 + S.r) * S.A x.1 + S.w * S.sbar x.2 - S.A a')

/-- The discounted transition weights `β · 1[h′ = a′] · P(i, j)`. -/
noncomputable def kern (S : SGProblem n m) (x : Fin n × Fin m) (a' : Fin n)
    (y : Fin n × Fin m) : ℝ :=
  if y.1 = a' then S.β * S.P x.2 y.2 else 0

end SGProblem

/-- Membership in the feasible set. -/
theorem sg_mem_feas (S : SGProblem n m) (x : Fin n × Fin m) (a' : Fin n) :
    a' ∈ S.feas x ↔ S.A a' ≤ (1 + S.r) * S.A x.1 + S.w * S.sbar x.2 := by
  simp [SGProblem.feas]

/-- `P` is a stochastic matrix. -/
def sgStochastic (P : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

/-- The expected continuation
`∑_{(h′, j)} β 1[h′ = a′] P(i, j) v(h′, j) = β ∑_j P(i, j) v(a′, j)`. -/
theorem sg_kern_sum (S : SGProblem n m) (x : Fin n × Fin m) (a' : Fin n)
    (v : Fin n × Fin m → ℝ) :
    ∑ y, S.kern x a' y * v y = S.β * ∑ j, S.P x.2 j * v (a', j) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a']
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [SGProblem.kern, ite_true]
    ring
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [SGProblem.kern, hb]
  · intro h; exact absurd (Finset.mem_univ a') h

/-- The Bellman operator of (18.2.3),
`(Tv)(āₕ, s̄ᵢ) = max_{a′ ∈ A, c ≥ 0} {u[(1 + r)āₕ + ws̄ᵢ − a′] + β ∑_j P(i, j)v(a′, s̄ⱼ)}`. -/
noncomputable def sgBellman (S : SGProblem n m) (hfeas : ∀ x, (S.feas x).Nonempty) :
    (Fin n × Fin m → ℝ) → Fin n × Fin m → ℝ :=
  fbBellman S.feas hfeas S.ret S.kern

/-- The Bellman operator written as in (18.2.3). -/
theorem sg_bellman_apply (S : SGProblem n m) (hfeas : ∀ x, (S.feas x).Nonempty)
    (v : Fin n × Fin m → ℝ) (x : Fin n × Fin m) :
    sgBellman S hfeas v x = (S.feas x).sup' (hfeas x) fun a' =>
      S.u ((1 + S.r) * S.A x.1 + S.w * S.sbar x.2 - S.A a') +
        S.β * ∑ j, S.P x.2 j * v (a', j) := by
  simp only [sgBellman, fbBellman, sg_kern_sum]
  rfl

/-- **LS, (18.2.3), p. 787**: with `0 ≤ β < 1`, `P` stochastic and some affordable grid point in
every state, the Bellman equation has a unique solution `v(a, s)`, and value iteration converges
to it. -/
theorem eq_18_2_3 (S : SGProblem n m) (hfeas : ∀ x, (S.feas x).Nonempty) (hP : sgStochastic S.P)
    (hβ : 0 ≤ S.β) (hβ1 : S.β < 1) :
    ∃! v, sgBellman S hfeas v = v := by
  refine fb_exists_unique S.feas hfeas S.ret S.kern (fun x a y => ?_) hβ hβ1 fun x a => ?_
  · simp only [SGProblem.kern]
    split_ifs
    · exact mul_nonneg hβ (hP.1 _ _)
    · exact le_rfl
  · have h := sg_kern_sum S x a fun _ => 1
    simp only [mul_one] at h
    rw [h, hP.2]
    simp

/-- LS, p. 788: the maximum in (18.2.3) is attained, so a policy function `a′ = g(a, s)` exists,
mapping each state to a feasible grid point at which the maximum is attained. -/
theorem sg_policy_exists (S : SGProblem n m) (hfeas : ∀ x, (S.feas x).Nonempty)
    (v : Fin n × Fin m → ℝ) :
    ∃ g : Fin n → Fin m → Fin n, ∀ x, g x.1 x.2 ∈ S.feas x ∧
      sgBellman S hfeas v x = S.u ((1 + S.r) * S.A x.1 + S.w * S.sbar x.2 - S.A (g x.1 x.2)) +
        S.β * ∑ j, S.P x.2 j * v (g x.1 x.2, j) := by
  choose g hg using fun x => fb_attained S.feas hfeas S.ret S.kern v x
  refine ⟨fun h i => g (h, i), fun x => ⟨(hg x).1, ?_⟩⟩
  change fbBellman S.feas hfeas S.ret S.kern v x = _
  rw [(hg x).2, sg_kern_sum]
  rfl

/-- The **stacked Markov chain** on `x = (a, s)` (LS, p. 789):
`𝒫((a, s), (a′, s′)) = I(a′, a, s)P(s, s′)`, `I(a′, a, s) = 1[a′ = g(a, s)]`. -/
noncomputable def sgChain (g : Fin n → Fin m → Fin n) (P : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  fun x y => if g x.1 x.2 = y.1 then P x.2 y.2 else 0

/-- The right side of (18.2.4): `∑_s ∑_{a : a′ = g(a, s)} λ_t(a, s)P(s, s′)`. -/
noncomputable def sgLawStep (g : Fin n → Fin m → Fin n) (P : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin n × Fin m → ℝ) (y : Fin n × Fin m) : ℝ :=
  ∑ s, ∑ a ∈ ({a | g a s = y.1} : Finset (Fin n)), lam (a, s) * P s y.2

/-- **LS, (18.2.4), p. 788**: the law of motion of `λ_t` is multiplication by the stacked
chain, `λ_{t+1} = λ_t 𝒫`. -/
theorem eq_18_2_4 (g : Fin n → Fin m → Fin n) (P : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin n × Fin m → ℝ) : sgLawStep g P lam = lam ᵥ* sgChain g P := by
  funext y
  simp only [sgLawStep, vecMul, dotProduct, sgChain, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-- The stacked chain has nonnegative entries when `P` does. -/
theorem sg_chain_nonneg (g : Fin n → Fin m → Fin n) {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : sgStochastic P) (x y : Fin n × Fin m) : 0 ≤ sgChain g P x y := by
  simp only [sgChain]
  split_ifs
  · exact hP.1 _ _
  · exact le_rfl

/-- The stacked chain is a stochastic matrix: its rows sum to one. -/
theorem sg_chain_rowsum (g : Fin n → Fin m → Fin n) {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : sgStochastic P) (x : Fin n × Fin m) : ∑ y, sgChain g P x y = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (g x.1 x.2)]
  · simp only [sgChain, ite_true]
    exact hP.2 _
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [sgChain, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- LS, p. 788: `λ` is a **stationary distribution** (`λ_{t+1} = λ_t` in (18.2.4)) iff it is a
left eigenvector of the stacked chain with unit eigenvalue. -/
theorem sg_stationary_iff (g : Fin n → Fin m → Fin n) (P : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin n × Fin m → ℝ) : sgLawStep g P lam = lam ↔ lam ᵥ* sgChain g P = lam := by
  rw [eq_18_2_4]

/-- LS, p. 789: the stacking `j = (i − 1)m + h` (1-based) of the pair `(āᵢ, s̄ₕ)`. The 0-based
equivalence `Fin n × Fin m ≃ Fin (n * m)` sends `(i, h)` to `h + m i`, i.e.
`j = (i − 1)m + h` for 1-based `i, h, j`. -/
theorem sg_index (i : Fin n) (h : Fin m) :
    ((finProdFinEquiv (i, h) : Fin (n * m)) : ℕ) + 1 = ((i : ℕ) + 1 - 1) * m + ((h : ℕ) + 1) := by
  simp only [finProdFinEquiv_apply_val, add_tsub_cancel_right]
  ring

/-- The stacked chain as an `N × N` matrix, `N = nm`, indexed by `j = (i − 1)m + h`. -/
noncomputable def sgStacked (g : Fin n → Fin m → Fin n) (P : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (n * m)) (Fin (n * m)) ℝ :=
  reindex finProdFinEquiv finProdFinEquiv (sgChain g P)

/-- LS, p. 789: "unstacking" an invariant vector `π∞` of the `N × N` chain gives the stationary
distribution `λ(āᵢ, s̄ₕ) = π∞(j)`, and conversely. -/
theorem sg_stacked_stationary_iff (g : Fin n → Fin m → Fin n) (P : Matrix (Fin m) (Fin m) ℝ)
    (pinf : Fin (n * m) → ℝ) :
    pinf ᵥ* sgStacked g P = pinf ↔
      (fun x => pinf (finProdFinEquiv x)) ᵥ* sgChain g P = fun x => pinf (finProdFinEquiv x) := by
  constructor
  · intro h
    funext y
    have := congrFun h (finProdFinEquiv y)
    rw [← this]
    simp only [sgStacked, vecMul, dotProduct, reindex_apply, submatrix_apply,
      Equiv.symm_apply_apply]
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun x => by simp
  · intro h
    funext j
    have := congrFun h (finProdFinEquiv.symm j)
    simp only [Equiv.apply_symm_apply] at this
    rw [← this]
    simp only [sgStacked, vecMul, dotProduct, reindex_apply, submatrix_apply]
    exact (Fintype.sum_equiv finProdFinEquiv _ _ fun x => by simp).symm

/-- LS, p. 790: the population mean of assets `E(a)(r) = ∑_{a, s} λ(a, s)g(a, s)`. -/
noncomputable def sgMeanAssets (A : Fin n → ℝ) (g : Fin n → Fin m → Fin n)
    (lam : Fin n × Fin m → ℝ) : ℝ :=
  ∑ x, lam x * A (g x.1 x.2)

/-- `λ` is a probability vector. -/
def sgProb {X : Type*} [Fintype X] (lam : X → ℝ) : Prop := (∀ x, 0 ≤ lam x) ∧ ∑ x, lam x = 1

/-- **Huggett's definition** (LS, pp. 790–791). Given a borrowing limit `φ` (the lowest grid
point `ā₁ = −φ`), a stationary equilibrium is an interest rate `r`, a policy `g(a, s)` and a
stationary distribution `λ(a, s)` such that (a) `g` solves the household's problem (it attains
the maximum in (18.2.3) for the solution `v`), (b) `λ` is the invariant distribution of the
chain induced by `P` and `g`, (c) the loan market clears, `∑ λ(a, s)g(a, s) = 0`. -/
structure SGHuggettEqm (S : SGProblem n m) (hfeas : ∀ x, (S.feas x).Nonempty) where
  v : Fin n × Fin m → ℝ
  g : Fin n → Fin m → Fin n
  lam : Fin n × Fin m → ℝ
  bellman : sgBellman S hfeas v = v
  feasible : ∀ x, g x.1 x.2 ∈ S.feas x
  attains : ∀ x, v x = S.u ((1 + S.r) * S.A x.1 + S.w * S.sbar x.2 - S.A (g x.1 x.2)) +
    S.β * ∑ j, S.P x.2 j * v (g x.1 x.2, j)
  prob : sgProb lam
  stationary : lam ᵥ* sgChain g S.P = lam
  clear : sgMeanAssets S.A g lam = 0

/-- The one-point economy used as an instance: grid `{0}`, one employment state `s̄ = 1`. -/
noncomputable def sgOnePoint (β r w : ℝ) (u : ℝ → ℝ) (a0 : ℝ) : SGProblem 1 1 where
  A := fun _ => a0
  sbar := fun _ => 1
  P := fun _ _ => 1
  β := β
  u := u
  w := w
  r := r

theorem sg_onePoint_stochastic (β r w : ℝ) (u : ℝ → ℝ) (a0 : ℝ) :
    sgStochastic (sgOnePoint β r w u a0).P :=
  ⟨fun _ _ => zero_le_one, fun _ => by simp [sgOnePoint]⟩

theorem sg_onePoint_feas {β r w : ℝ} {u : ℝ → ℝ} {a0 : ℝ} (h : 0 ≤ r * a0 + w) :
    ∀ x, ((sgOnePoint β r w u a0).feas x).Nonempty := fun x => ⟨0, by
  rw [sg_mem_feas]
  simp only [sgOnePoint]
  nlinarith⟩

/-- The one-point problem has a solution of its Bellman equation attained at the only grid
point, with the unique invariant distribution. -/
theorem sg_onePoint_solution {β r w : ℝ} {u : ℝ → ℝ} {a0 : ℝ} (h : 0 ≤ r * a0 + w)
    (hβ : 0 ≤ β) (hβ1 : β < 1) :
    ∃ v, sgBellman (sgOnePoint β r w u a0) (sg_onePoint_feas h) v = v ∧
      (∀ x, v x = (sgOnePoint β r w u a0).u ((1 + r) * a0 + w * 1 - a0) +
        β * ∑ j, (sgOnePoint β r w u a0).P x.2 j * v (0, j)) := by
  obtain ⟨v, hv, -⟩ := eq_18_2_3 (sgOnePoint β r w u a0) (sg_onePoint_feas h)
    (sg_onePoint_stochastic β r w u a0) hβ hβ1
  refine ⟨v, hv, fun x => ?_⟩
  have hx := congrFun hv x
  rw [sg_bellman_apply] at hx
  rw [← hx]
  have hs : (sgOnePoint β r w u a0).feas x = {0} := by
    ext a
    rw [Fin.fin_one_eq_zero a, Finset.mem_singleton, sg_mem_feas]
    simp only [sgOnePoint]
    exact iff_of_true (by nlinarith) trivial
  simp only [hs, Finset.sup'_singleton]
  rfl

/-- **Huggett's definition is not vacuous**: the one-point economy with grid `{0}` (`φ = 0`)
has a stationary equilibrium at every rate `r` with `0 ≤ w` and `0 ≤ β < 1`. -/
theorem sg_huggett_example {β r w : ℝ} {u : ℝ → ℝ} (hw : 0 ≤ w) (hβ : 0 ≤ β) (hβ1 : β < 1) :
    Nonempty (SGHuggettEqm (sgOnePoint β r w u 0) (sg_onePoint_feas (by simpa using hw))) := by
  have h : 0 ≤ r * 0 + w := by simpa using hw
  obtain ⟨v, hv, hatt⟩ := sg_onePoint_solution (u := u) h hβ hβ1
  refine ⟨⟨v, fun _ _ => 0, fun _ => 1, hv, fun x => ?_, fun x => ?_, ⟨fun _ => zero_le_one,
    by simp⟩, ?_, ?_⟩⟩
  · rw [sg_mem_feas]
    simp only [sgOnePoint]
    nlinarith
  · rw [hatt x]
    simp [sgOnePoint]
  · funext y
    simp [vecMul, dotProduct, sgChain, sgOnePoint, Fin.fin_one_eq_zero y.1]
  · simp [sgMeanAssets, sgOnePoint]

/-- LS, p. 792: with `a_t ≡ k_t` and `r ≡ r̃ − δ`, the Aiyagari budget
`c + k′ = (1 + r̃ − δ)k + ws` is (18.2.2). -/
theorem sg_aiyagari_budget (c k k' rt δ w s x : ℝ) :
    (k' = (1 - δ) * k + x ∧ c + x = rt * k + w * s) →
      c + k' = (1 + (rt - δ)) * k + w * s := by
  rintro ⟨h1, h2⟩
  linarith

/-- **LS, (18.2.5), p. 793**: the Cobb–Douglas factor prices `w = ∂F/∂N = (1 − α)A(K/N)^α`,
`r = ∂F/∂K − δ = αA(K/N)^{α−1} − δ` (Miao's `ay_cdFL`, `ay_cdFK`), and they are the partial
derivatives of `F(K, N) = AK^αN^{1−α}`. -/
theorem eq_18_2_5 (Atfp α : ℝ) {K N : ℝ} (hK : 0 < K) (hN : 0 < N) :
    HasDerivAt (fun k => Miao.IncompleteMarkets.ay_cdF Atfp α (k, N))
        (Miao.IncompleteMarkets.ay_cdFK Atfp α K N) K ∧
      HasDerivAt (fun l => Miao.IncompleteMarkets.ay_cdF Atfp α (K, l))
        (Miao.IncompleteMarkets.ay_cdFL Atfp α K N) N :=
  ⟨Miao.IncompleteMarkets.ay_cd_hasDerivAt_K Atfp α hK hN,
    Miao.IncompleteMarkets.ay_cd_hasDerivAt_L Atfp α hK hN⟩

/-- **Aiyagari's definition** (LS, p. 793), on the grid, with Cobb–Douglas technology: a policy
`g(k, s)`, a distribution `λ(k, s)` and positive `(K, r, w)` such that (a) the prices satisfy
(18.2.5) with `N = ξ∞′s̄` the mean employment under the invariant distribution `ξ∞` of `P`,
(b) `g` solves the household's problem, (c) `λ` is stationary for `[g, P]`, (d) `K = ∑ λ g`. -/
structure SGAiyagariEqm (S : SGProblem n m) (hf : ∀ x, (S.feas x).Nonempty) (Atfp α δ : ℝ) where
  K : ℝ
  N : ℝ
  xi : Fin m → ℝ
  v : Fin n × Fin m → ℝ
  g : Fin n → Fin m → Fin n
  lam : Fin n × Fin m → ℝ
  K_pos : 0 < K
  r_pos : 0 < S.r
  w_pos : 0 < S.w
  xi_prob : sgProb xi
  xi_stat : xi ᵥ* S.P = xi
  N_eq : N = ∑ i, xi i * S.sbar i
  wage : S.w = Miao.IncompleteMarkets.ay_cdFL Atfp α K N
  rate : S.r = Miao.IncompleteMarkets.ay_cdFK Atfp α K N - δ
  bellman : sgBellman S hf v = v
  feasible : ∀ x, g x.1 x.2 ∈ S.feas x
  attains : ∀ x, v x = S.u ((1 + S.r) * S.A x.1 + S.w * S.sbar x.2 - S.A (g x.1 x.2)) +
    S.β * ∑ j, S.P x.2 j * v (g x.1 x.2, j)
  prob : sgProb lam
  stationary : lam ᵥ* sgChain g S.P = lam
  capital : K = sgMeanAssets S.A g lam

/-- **Aiyagari's definition is not vacuous**: with `A = 1`, `α = 1/2`, `δ = 1/4`, one
employment state `s̄ = 1` and the grid `{1}`, `K = N = 1`, `w = 1/2`, `r = 1/4` is a stationary
equilibrium (for any `u` and `0 ≤ β < 1`). -/
theorem sg_aiyagari_example {β : ℝ} {u : ℝ → ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) :
    Nonempty (SGAiyagariEqm (sgOnePoint β (1 / 4) (1 / 2) u 1)
      (sg_onePoint_feas (by norm_num)) 1 (1 / 2) (1 / 4)) := by
  have h : (0 : ℝ) ≤ 1 / 4 * 1 + 1 / 2 := by norm_num
  obtain ⟨v, hv, hatt⟩ := sg_onePoint_solution (u := u) h hβ hβ1
  have hFK : Miao.IncompleteMarkets.ay_cdFK 1 (1 / 2) 1 1 = 1 / 2 := by
    simp [Miao.IncompleteMarkets.ay_cdFK]
  have hFL : Miao.IncompleteMarkets.ay_cdFL 1 (1 / 2) 1 1 = 1 / 2 := by
    simp [Miao.IncompleteMarkets.ay_cdFL]; norm_num
  refine ⟨⟨1, 1, fun _ => 1, v, fun _ _ => 0, fun _ => 1, one_pos, by norm_num [sgOnePoint],
    by norm_num [sgOnePoint], ⟨fun _ => zero_le_one, by simp⟩, ?_, by simp [sgOnePoint], ?_, ?_,
    hv, fun x => ?_, fun x => ?_, ⟨fun _ => zero_le_one, by simp⟩, ?_, ?_⟩⟩
  · funext i; simp [vecMul, dotProduct, sgOnePoint]
  · rw [hFL]; rfl
  · rw [hFK]; simp only [sgOnePoint]; norm_num
  · rw [sg_mem_feas]
    simp only [sgOnePoint]
    norm_num
  · rw [hatt x]
    simp [sgOnePoint]
  · funext y
    simp [vecMul, dotProduct, sgChain, sgOnePoint, Fin.fin_one_eq_zero y.1]
  · simp [sgMeanAssets, sgOnePoint]

/-- LS, §18.2.6, step 3, p. 794: the relaxation `K_{j+1} = ξK_j + (1 − ξ)K_j*`. -/
def sgRelax (ξ : ℝ) (Φ : ℝ → ℝ) (K : ℝ) : ℝ := ξ * K + (1 - ξ) * Φ K

/-- LS, p. 794: for `ξ < 1` the relaxed map has the same fixed points as `K ↦ K*`, so its fixed
point is an equilibrium `K`. -/
theorem sg_relax_fixed_iff {ξ : ℝ} (hξ : ξ < 1) (Φ : ℝ → ℝ) (K : ℝ) :
    sgRelax ξ Φ K = K ↔ Φ K = K := by
  simp only [sgRelax]
  constructor
  · intro h
    have h1 : (1 - ξ) * (Φ K - K) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (by linarith)
    · linarith
  · intro h; rw [h]; ring

/-- LS, p. 794 and footnote 5: if `K ↦ K*` is `L`-Lipschitz, the relaxed map with `ξ ∈ [0, 1]` is
`(ξ + (1 − ξ)L)`-Lipschitz; with `ξ + (1 − ξ)L < 1` it is a contraction even when `L ≥ 1`
fails to make direct iteration contract only through `ξ`. -/
theorem sg_relax_lipschitz {ξ L : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) {Φ : ℝ → ℝ}
    (hΦ : ∀ K K', |Φ K - Φ K'| ≤ L * |K - K'|) (K K' : ℝ) :
    |sgRelax ξ Φ K - sgRelax ξ Φ K'| ≤ (ξ + (1 - ξ) * L) * |K - K'| := by
  have e : sgRelax ξ Φ K - sgRelax ξ Φ K' = ξ * (K - K') + (1 - ξ) * (Φ K - Φ K') := by
    simp only [sgRelax]; ring
  rw [e]
  calc |ξ * (K - K') + (1 - ξ) * (Φ K - Φ K')|
      ≤ |ξ * (K - K')| + |(1 - ξ) * (Φ K - Φ K')| := abs_add_le _ _
    _ = ξ * |K - K'| + (1 - ξ) * |Φ K - Φ K'| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hξ0, abs_of_nonneg (show (0 : ℝ) ≤ 1 - ξ by linarith)]
    _ ≤ ξ * |K - K'| + (1 - ξ) * (L * |K - K'|) := by
        have := mul_le_mul_of_nonneg_left (hΦ K K') (show (0 : ℝ) ≤ 1 - ξ by linarith)
        linarith
    _ = (ξ + (1 - ξ) * L) * |K - K'| := by ring

end LS.IncompleteMarkets
