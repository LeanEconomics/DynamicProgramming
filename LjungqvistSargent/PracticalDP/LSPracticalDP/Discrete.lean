/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMValueFunctionIteration.Stochastic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Discrete-state dynamic programming and bookkeeping

LS, §4.2–4.3, pp. 115–118. The savings problem (4.2.1)–(4.2.2) on an asset grid
`A = [a₁ < ⋯ < aₙ]` with an `m`-state Markov labour endowment, its grid Bellman equation (4.2.3),
and the matrix bookkeeping (4.3.1)–(4.3.2) for iterating on it.

The discrete problem is the Heer–Maußner grid MDP `HM.ValueFunctionIteration.stochMDP` on the
states `(aᵢ, s̄ⱼ)`, with the feasible choices `{a_h : c = (r + 1)aᵢ + ws̄ⱼ − a_h ≥ 0}` and the
return `u(c)`. Proved:

* (4.2.3): the value function solves the grid Bellman equation and is its unique solution
  (`eq_4_2_3`, `eq_4_2_3_unique`); iterating on it converges geometrically (`savings_vfi`);
* an optimal grid policy `a′ = g(a, s)` exists, attains the maximum in (4.2.3) and keeps
  consumption nonnegative (`savings_policy_exists`);
* the feasible sets are nonempty when the lowest grid point is affordable from every state, which
  holds for a nonnegative increasing grid with `r ≥ 0` and `ws̄ⱼ ≥ 0` (`savings_affordable_of`,
  and the concrete two-point instance `savingsExample`);
* (4.3.1) and (4.3.2) for general `m`: the row maximum of `Rⱼ + β∑ₗ Pⱼₗ 1vₗ′` and of the stacked
  matrix `[R₁; …; R_m] + β(P ⊗ 1)[v₁′; …; v_m′]` with the Kronecker product (`eq_4_3_1`,
  `eq_4_3_2`); this bookkeeping operator is the Bellman operator of the grid problem in which
  every grid point is a feasible choice (`bookT_eq_T`), so iterating on it converges to the unique
  fixed point (`bookT_iterate_tendsto`, p. 118).

Departures. The book's assumptions `β(1 + r) < 1` and `u` strictly increasing and concave are not
needed for these results. The bookkeeping (4.3.1) maximises over all grid points `h`, ignoring
`c ≥ 0`; it is the Bellman operator (4.2.3) only when every grid point is affordable (or `u` is
extended to negative consumption by a penalty), which is how `bookT_eq_T` states it.
-/

namespace LS.PracticalDP

open Finset Matrix Filter Topology
open SargentStachurski.MarkovDecisionProcesses

/-- LS, §4.2, pp. 115–116: the data of the discrete savings problem (4.2.1)–(4.2.2): the asset
grid `a`, the endowment states `s̄`, the wage `w`, the rate of return `r`, the utility `u`, the
transition matrix `P` of the endowment chain and the discount factor `β ∈ (0, 1)`; the lowest grid
point is affordable from every state, so that every feasible set is nonempty. -/
structure SavingsGrid (n m : ℕ) where
  a : Fin n → ℝ
  sbar : Fin m → ℝ
  w : ℝ
  r : ℝ
  u : ℝ → ℝ
  P : Matrix (Fin m) (Fin m) ℝ
  P_markov : IsMarkov P
  β : ℝ
  β_pos : 0 < β
  β_lt_one : β < 1
  n_pos : 0 < n
  affordable : ∀ i j, a ⟨0, n_pos⟩ ≤ (r + 1) * a i + w * sbar j

namespace SavingsGrid

variable {n m : ℕ} (S : SavingsGrid n m)

/-- Consumption `c = (r + 1)aᵢ + ws̄ⱼ − a_h` when the state is `(aᵢ, s̄ⱼ)` and `a_h` is carried into
the next period, (4.2.2). -/
def cons (i : Fin n) (j : Fin m) (h : Fin n) : ℝ := (S.r + 1) * S.a i + S.w * S.sbar j - S.a h

/-- The feasible choices at `(aᵢ, s̄ⱼ)`: the grid points with `c ≥ 0`, (4.2.2). -/
noncomputable def Γ (s : Fin n × Fin m) : Finset (Fin n) :=
  univ.filter fun h => 0 ≤ S.cons s.1 s.2 h

theorem Γ_nonempty (s : Fin n × Fin m) : (S.Γ s).Nonempty :=
  ⟨⟨0, S.n_pos⟩, by
    simp only [Γ, cons, mem_filter, mem_univ, true_and, sub_nonneg]
    exact S.affordable s.1 s.2⟩

/-- The return `u[(r + 1)aᵢ + ws̄ⱼ − a_h]`. -/
def ret (s : Fin n × Fin m) (h : Fin n) : ℝ := S.u (S.cons s.1 s.2 h)

/-- LS, (4.2.3), p. 116: the discrete savings problem as a grid Markov decision process on the
states `(aᵢ, s̄ⱼ)`. -/
noncomputable def toMDP : MDP (Fin n × Fin m) (Fin n) :=
  HM.ValueFunctionIteration.stochMDP S.Γ S.Γ_nonempty S.ret S.P S.P_markov S.β S.β_pos
    S.β_lt_one

/-- The action value of the savings MDP. -/
theorem B_apply (v : Fin n × Fin m → ℝ) (i : Fin n) (j : Fin m) (h : Fin n) :
    S.toMDP.B v (i, j) h =
      S.u ((S.r + 1) * S.a i + S.w * S.sbar j - S.a h) + S.β * ∑ l, S.P j l * v (h, l) :=
  HM.ValueFunctionIteration.stoch_B_apply S.Γ S.Γ_nonempty S.ret S.P S.P_markov S.β S.β_pos
    S.β_lt_one v i j h

/-- **LS, (4.2.3)**, p. 116: the value function of the discrete savings problem solves
`v(aᵢ, s̄ⱼ) = max_{a_h} {u[(r + 1)aᵢ + ws̄ⱼ − a_h] + β∑ₗ Pⱼₗ v(a_h, s̄ₗ)}`, the maximum over the
grid points with nonnegative consumption. -/
theorem eq_4_2_3 (i : Fin n) (j : Fin m) :
    S.toMDP.vstar (i, j) = (S.Γ (i, j)).sup' (S.Γ_nonempty (i, j)) fun h =>
      S.u ((S.r + 1) * S.a i + S.w * S.sbar j - S.a h) +
        S.β * ∑ l, S.P j l * S.toMDP.vstar (h, l) := by
  have h := congrFun S.toMDP.isFixedPt_T_vstar (i, j)
  rw [← h]
  change (S.Γ (i, j)).sup' _ _ = _
  congr 1
  funext h
  rw [B_apply]

/-- LS, p. 116: the value function is the unique solution of (4.2.3). -/
theorem eq_4_2_3_unique (v : Fin n × Fin m → ℝ)
    (hv : ∀ i j, v (i, j) = (S.Γ (i, j)).sup' (S.Γ_nonempty (i, j)) fun h =>
      S.u ((S.r + 1) * S.a i + S.w * S.sbar j - S.a h) + S.β * ∑ l, S.P j l * v (h, l)) :
    v = S.toMDP.vstar := by
  apply S.toMDP.eq_vstar_of_isFixedPt
  funext s
  change (S.Γ s).sup' _ _ = v s
  rw [hv s.1 s.2]
  congr 1
  funext h
  rw [B_apply]

/-- LS, p. 116 and p. 118: iterating on the Bellman equation (4.2.3) from any `v₀` converges to
the value function, with `‖Tᵏv₀ − v‖ ≤ βᵏ‖v₀ − v‖`. -/
theorem savings_vfi (v₀ : Fin n × Fin m → ℝ) (k : ℕ) :
    Tendsto (fun k : ℕ => S.toMDP.T^[k] v₀) atTop (𝓝 S.toMDP.vstar) ∧
      ‖S.toMDP.T^[k] v₀ - S.toMDP.vstar‖ ≤ S.β ^ k * ‖v₀ - S.toMDP.vstar‖ :=
  ⟨S.toMDP.tendsto_iterate_T v₀, S.toMDP.norm_iterate_T_sub_vstar_le v₀ k⟩

/-- LS, p. 116: an optimal policy function `a′ = g(a, s)` exists; it keeps consumption
nonnegative and attains the maximum in (4.2.3). -/
theorem savings_policy_exists :
    ∃ g : Fin n × Fin m → Fin n, S.toMDP.IsOptimal g ∧
      ∀ i j, 0 ≤ (S.r + 1) * S.a i + S.w * S.sbar j - S.a (g (i, j)) ∧
        S.toMDP.vstar (i, j) = S.u ((S.r + 1) * S.a i + S.w * S.sbar j - S.a (g (i, j))) +
          S.β * ∑ l, S.P j l * S.toMDP.vstar (g (i, j), l) := by
  refine ⟨S.toMDP.greedy S.toMDP.vstar, S.toMDP.isOptimal_greedy_vstar, fun i j => ⟨?_, ?_⟩⟩
  · have hmem : S.toMDP.greedy S.toMDP.vstar (i, j) ∈ S.Γ (i, j) :=
      S.toMDP.greedy_mem S.toMDP.vstar (i, j)
    exact (Finset.mem_filter.1 hmem).2
  · have h := congrFun (S.toMDP.Tσ_eq_T_of_isGreedy (S.toMDP.isGreedy_greedy S.toMDP.vstar))
      (i, j)
    rw [S.toMDP.isFixedPt_T_vstar.eq] at h
    rw [← h]
    exact S.B_apply S.toMDP.vstar i j _

end SavingsGrid

/-- LS, p. 116: the lowest grid point is affordable from every state when the grid is
nonnegative and increasing, `r ≥ 0` and labour income is nonnegative. -/
theorem savings_affordable_of {n m : ℕ} (a : Fin n → ℝ) (sbar : Fin m → ℝ) (w r : ℝ)
    (hn : 0 < n) (ha0 : 0 ≤ a ⟨0, hn⟩) (ha : Monotone a) (hr : 0 ≤ r)
    (hw : ∀ j, 0 ≤ w * sbar j) (i : Fin n) (j : Fin m) :
    a ⟨0, hn⟩ ≤ (r + 1) * a i + w * sbar j := by
  have h1 : a ⟨0, hn⟩ ≤ a i := ha (Fin.mk_le_mk.2 (Nat.zero_le _))
  have h2 : 0 ≤ a i := ha0.trans h1
  nlinarith [hw j]

/-- The two-state unemployment chain `P = [[1/2, 1/2], [1/2, 1/2]]` is stochastic. -/
theorem savings_half_markov :
    IsMarkov (Matrix.of fun _ _ => (1 / 2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ) where
  nonneg _ _ := by simp
  rowsum _ := by simp

/-- A concrete instance (p. 115): the grid `A = [0, 1]`, endowments `s̄ = [0, 1]` (unemployed,
employed), `w = 1`, `r = 0`, `u(c) = c`, `β = 1/2`. -/
noncomputable def savingsExample : SavingsGrid 2 2 where
  a i := i
  sbar j := j
  w := 1
  r := 0
  u c := c
  P := Matrix.of fun _ _ => 1 / 2
  P_markov := savings_half_markov
  β := 1 / 2
  β_pos := by norm_num
  β_lt_one := by norm_num
  n_pos := by norm_num
  affordable i j := by
    simp only [Nat.cast_zero, zero_add, one_mul]
    positivity

/-! ### Bookkeeping (§4.3) -/

/-- LS, p. 117: the "max" operator applied to a matrix returns the vector of its row maxima. -/
noncomputable def rowMax {ι : Type*} {n : ℕ} (hn : 0 < n) (M : Matrix ι (Fin n) ℝ) : ι → ℝ :=
  fun i => univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (M i)

variable {n m : ℕ}

/-- LS, p. 117: the `n × n` matrix `Rⱼ(i, h) = u[(r + 1)aᵢ + ws̄ⱼ − a_h]`. -/
def bookR (u : ℝ → ℝ) (a : Fin n → ℝ) (sbar : Fin m → ℝ) (w r : ℝ) (j : Fin m) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i h => u ((r + 1) * a i + w * sbar j - a h)

/-- LS, p. 117: the operator `T([v₁, …, v_m]) = [tv₁, …, tv_m]` with
`tvⱼ(i) = max_h {Rⱼ(i, h) + β∑ₗ Pⱼₗ vₗ(h)}`. -/
noncomputable def bookT (hn : 0 < n) (u : ℝ → ℝ) (a : Fin n → ℝ) (sbar : Fin m → ℝ)
    (w r β : ℝ) (P : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → Fin n → ℝ) : Fin m → Fin n → ℝ :=
  fun j i => univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ fun h =>
    bookR u a sbar w r j i h + β * ∑ l, P j l * v l h

/-- **LS, (4.3.1)**, p. 117: `tvⱼ = max{Rⱼ + β∑ₗ Pⱼₗ 1vₗ′}`, with `1vₗ′` the `n × n` outer
product of the vector of ones with `vₗ`. -/
theorem eq_4_3_1 (hn : 0 < n) (u : ℝ → ℝ) (a : Fin n → ℝ) (sbar : Fin m → ℝ) (w r β : ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → Fin n → ℝ) (j : Fin m) :
    bookT hn u a sbar w r β P v j =
      rowMax hn (bookR u a sbar w r j +
        ∑ l, (β * P j l) • vecMulVec (fun _ : Fin n => (1 : ℝ)) (v l)) := by
  funext i
  simp only [bookT, rowMax]
  congr 1
  funext h
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, one_mul,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

open Kronecker in
/-- **LS, (4.3.2)**, p. 117: stacking,
`[tv₁; …; tv_m] = max{[R₁; …; R_m] + β(P ⊗ 1)[v₁′; …; v_m′]}`, with `1` the `n × 1` vector of
ones and `⊗` the Kronecker product (fn. 3); rows are indexed by `(j, i)`. -/
theorem eq_4_3_2 (hn : 0 < n) (u : ℝ → ℝ) (a : Fin n → ℝ) (sbar : Fin m → ℝ) (w r β : ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → Fin n → ℝ) (j : Fin m) (i : Fin n) :
    bookT hn u a sbar w r β P v j i =
      rowMax hn ((Matrix.of fun (s : Fin m × Fin n) h => bookR u a sbar w r s.1 s.2 h) +
        β • ((P ⊗ₖ (Matrix.of fun _ _ => 1 : Matrix (Fin n) (Fin 1) ℝ)) *
          Matrix.of fun (t : Fin m × Fin 1) h => v t.1 h)) (j, i) := by
  simp only [bookT, rowMax]
  congr 1
  funext h
  simp only [Matrix.add_apply, of_apply, Matrix.smul_apply, smul_eq_mul, mul_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, mul_one, Fin.sum_univ_one]

/-- LS, p. 117: the bookkeeping operator is the Bellman operator (4.2.3) of the grid problem in
which every grid point is a feasible choice: `T` acting on `vⱼ(i) = v(aᵢ, s̄ⱼ)`. -/
theorem bookT_eq_T (hn : 0 < n) (u : ℝ → ℝ) (a : Fin n → ℝ) (sbar : Fin m → ℝ) (w r : ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (hP : IsMarkov P) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (v : Fin m → Fin n → ℝ) (j : Fin m) (i : Fin n) :
    bookT hn u a sbar w r β P v j i =
      (HM.ValueFunctionIteration.stochMDP (fun _ => univ) (fun _ => ⟨⟨0, hn⟩, mem_univ _⟩)
        (fun s h => bookR u a sbar w r s.2 s.1 h) P hP β hβ0 hβ1).T (fun s => v s.2 s.1)
          (i, j) := by
  simp only [bookT, MDP.T]
  congr 1
  funext h
  exact (HM.ValueFunctionIteration.stoch_B_apply (fun _ => univ)
    (fun _ => ⟨⟨0, hn⟩, mem_univ _⟩) (fun s h => bookR u a sbar w r s.2 s.1 h) P hP β hβ0 hβ1
    (fun s => v s.2 s.1) i j h).symm

/-- LS, p. 118: iterating `[v₁, …, v_m]_{k+1} = T([v₁, …, v_m]_k)` converges to the solution of
the Bellman equation `[v₁, …, v_m] = T([v₁, …, v_m])`, the value function of the grid problem. -/
theorem bookT_iterate_tendsto (hn : 0 < n) (u : ℝ → ℝ) (a : Fin n → ℝ) (sbar : Fin m → ℝ)
    (w r : ℝ) (P : Matrix (Fin m) (Fin m) ℝ) (hP : IsMarkov P) (β : ℝ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (v₀ : Fin m → Fin n → ℝ) :
    Tendsto (fun k : ℕ => (bookT hn u a sbar w r β P)^[k] v₀) atTop
      (𝓝 fun j i => (HM.ValueFunctionIteration.stochMDP (fun _ => univ)
        (fun _ => ⟨⟨0, hn⟩, mem_univ _⟩) (fun s h => bookR u a sbar w r s.2 s.1 h) P hP β hβ0
          hβ1).vstar (i, j)) := by
  set M := HM.ValueFunctionIteration.stochMDP (fun _ => univ) (fun _ => ⟨⟨0, hn⟩, mem_univ _⟩)
    (fun s h => bookR u a sbar w r s.2 s.1 h) P hP β hβ0 hβ1 with hM
  set e : (Fin m → Fin n → ℝ) → (Fin n × Fin m → ℝ) := fun v s => v s.2 s.1 with he
  set e' : (Fin n × Fin m → ℝ) → (Fin m → Fin n → ℝ) := fun v j i => v (i, j) with he'
  have hsemi : ∀ v, bookT hn u a sbar w r β P v = e' (M.T (e v)) := by
    intro v
    funext j i
    exact bookT_eq_T hn u a sbar w r P hP β hβ0 hβ1 v j i
  have hit : ∀ k v, (bookT hn u a sbar w r β P)^[k] v = e' (M.T^[k] (e v)) := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply', ih, hsemi, Function.iterate_succ_apply']
  simp only [hit]
  have hcont : Continuous e' := by
    refine continuous_pi fun j => continuous_pi fun i => continuous_apply (i, j)
  exact (hcont.tendsto _).comp (M.tendsto_iterate_T (e v₀))

end LS.PracticalDP
