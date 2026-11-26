import HMValueFunctionIteration.Stochastic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import StochasticDiscounting.Valuation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import HMFunctionApproximation.ChebyshevRegression
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Howard's policy improvement algorithm and its implementation

LS, §4.4–4.5.1, pp. 118–121. A finite Markov decision process (Sargent–Stachurski
`MarkovDecisionProcesses.MDP`) on `N` states: the set `M` of stochastic matrices of the book is
the set `{P_σ}` of transition matrices of the feasible policies `σ`, with one-period return
`c_P = r_σ`. Proved:

* (4.4.1): `v = max_{P ∈ M} {c_P + βPv}` at the value function (`eq_4_4_1`); with
  `B = T − I`, the Bellman equation is `Bv = 0` (`eq_4_4_2`);
* (4.4.3), (4.4.5): `(I − βPₙ)v_{Pₙ} = c_{Pₙ}` and `v_{Pₙ} = (I − βPₙ)⁻¹c_{Pₙ}` (`eq_4_4_3`,
  `eq_4_4_5`);
* (4.4.4): a feasible `P_{n+1}` solves `c_{P_{n+1}} + (βP_{n+1} − I)v = Bv` iff it is greedy for
  `v` (`eq_4_4_4`);
* (4.4.6): `v_{P_{n+1}} = v_{Pₙ} + (I − βP_{n+1})⁻¹Bv_{Pₙ}` (`eq_4_4_6`, for any `v`);
* the Newton interpretation (Puterman–Brumelle; fn. 4): `βP_{n+1} − I` is a subgradient of `B`
  at `v` (`howard_subgradient`) and `v_{P_{n+1}} = v − (βP_{n+1} − I)⁻¹Bv` is the Newton step
  (`howard_newton`); the algorithm improves monotonically, stops only at an optimum, and reaches
  the value function after finitely many steps (`howard_improve`, `howard_stop`,
  `howard_terminates`);
* §4.5 for the savings problem: the selection matrices `Jⱼ`, the returns (4.5.1), the block
  matrix `[Pⱼₗ Jⱼ]` is stochastic (`howard_blockP_isMarkov`), the value of using a policy forever
  solves the displayed system and is given by (4.5.2) (`howard_policy_system`, `eq_4_5_2`);
* §4.5.1, modified policy iteration as the book describes it (iterate `k + 1` times on the
  Bellman equation, evaluate the resulting policy forever, repeat): every step improves at least
  as much as `k + 1` Bellman iterations, the iterates increase to the value function at the rate
  `β^{k+1}` per step, and a fixed point of the scheme is the value function
  (`howard_mpi_step_ge`, `howard_mpi_rate`, `howard_mpi_converges`, `howard_mpi_stop`).

Departures. The book says policy iteration is Newton's method "for finding the zero of
`Bv = v`"; it finds the zero of `Bv`, i.e. `Bv = 0` (`eq_4_4_2`). On p. 120 the policy is written
`a′ = g(k, s)`; it is `g(a, s)`. "Putterman" is Puterman.
-/

namespace LS.PracticalDP

open Finset Matrix Filter Topology
open SargentStachurski.MarkovDecisionProcesses

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] (M : MDP X A)

/-- LS, p. 118: the operator `B = T − I`, `Bv = max_{P ∈ M} {c_P + βPv} − v`. -/
noncomputable def howardB (v : X → ℝ) : X → ℝ := M.T v - v

/-- If `H` is invertible and `Hx = y` then `x = H⁻¹y`. -/
theorem howard_eq_inv_mulVec {H : Matrix X X ℝ} (hH : IsUnit H) {x y : X → ℝ}
    (hxy : H *ᵥ x = y) : x = H⁻¹ *ᵥ y := by
  rw [← hxy, mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hH),
    one_mulVec]

/-- **LS, (4.4.1)**, p. 118: the value function solves `v = max_{P ∈ M} {c_P + βPv}`: it is the
greatest element of `{c_P + βPv : P ∈ M}`, `M = {P_σ : σ feasible}`, `c_{P_σ} = r_σ`. -/
theorem eq_4_4_1 :
    IsGreatest (Set.range fun σ : M.Policy => M.rσ σ.1 + M.β • (M.Pσ σ.1 *ᵥ M.vstar))
      M.vstar := by
  have h := M.isGreatest_T M.vstar
  rw [M.isFixedPt_T_vstar.eq] at h
  simpa only [M.Tσ_eq] using h

/-- **LS, (4.4.2)**, p. 118: in terms of `B = T − I` the Bellman equation is `Bv = 0`; its unique
solution is the value function. -/
theorem eq_4_4_2 (v : X → ℝ) : howardB M v = 0 ↔ v = M.vstar := by
  constructor
  · intro h
    exact M.eq_vstar_of_isFixedPt (sub_eq_zero.1 h)
  · intro h
    rw [h, howardB, M.isFixedPt_T_vstar.eq, sub_self]

omit [DecidableEq A] in
/-- **LS, (4.4.3)**, p. 119: the value of using `Pₙ = P_σ` forever solves
`(I − βPₙ)v_{Pₙ} = c_{Pₙ}`. -/
theorem eq_4_4_3 (σ : X → A) : (1 - M.β • M.Pσ σ) *ᵥ M.vσ σ = M.rσ σ := by
  have h := M.vσ_eq σ
  rw [sub_mulVec, one_mulVec, smul_mulVec]
  exact sub_eq_of_eq_add h

omit [DecidableEq A] in
/-- **LS, (4.4.5)**, p. 119: `v_{Pₙ} = (I − βPₙ)⁻¹c_{Pₙ}`. -/
theorem eq_4_4_5 (σ : X → A) : M.vσ σ = (1 - M.β • M.Pσ σ)⁻¹ *ᵥ M.rσ σ :=
  M.vσ_eq_inv σ

omit [DecidableEq A] in
/-- **LS, (4.4.4)**, p. 119: a feasible `P_{n+1} = P_σ'` solves
`c_{P_{n+1}} + (βP_{n+1} − I)v = Bv` iff `σ'` is greedy for `v`, i.e. solves the two-period
problem with terminal value `v`. -/
theorem eq_4_4_4 (v : X → ℝ) {σ' : X → A} (hσ' : M.IsFeasible σ') :
    M.IsGreedy v σ' ↔ M.rσ σ' + (M.β • M.Pσ σ' - 1) *ᵥ v = M.T v - v := by
  rw [M.isGreedy_iff_Tσ_eq_T v ⟨σ', hσ'⟩, M.Tσ_eq, sub_mulVec, one_mulVec, smul_mulVec,
    ← add_sub_assoc]
  exact ⟨fun h => by rw [h], fun h => sub_left_injective h⟩

omit [DecidableEq A] in
/-- **LS, (4.4.6)**, p. 119: if `P_{n+1} = P_σ'` is greedy for `v` then
`v_{P_{n+1}} = v + (I − βP_{n+1})⁻¹Bv`; with `v = v_{Pₙ}` this is (4.4.6). -/
theorem eq_4_4_6 {v : X → ℝ} {σ' : X → A} (hσ' : M.IsGreedy v σ') :
    M.vσ σ' = v + (1 - M.β • M.Pσ σ')⁻¹ *ᵥ howardB M v := by
  have hH := M.isUnit_one_sub_smul_Pσ σ'
  have h4 := (eq_4_4_4 M v hσ'.1).1 hσ'
  have h3 := eq_4_4_3 M σ'
  have hx : (1 - M.β • M.Pσ σ') *ᵥ (M.vσ σ' - v) = howardB M v := by
    rw [mulVec_sub, h3, howardB, ← h4, sub_mulVec, one_mulVec, sub_mulVec, one_mulVec]
    abel
  rw [← howard_eq_inv_mulVec hH hx]
  abel

omit [DecidableEq A] in
/-- LS, p. 119: `βP_{n+1} − I` is the gradient of `B` at `v` in the sense of a subgradient: for a
`v`-greedy `P_{n+1} = P_σ'`, `Bu ≥ Bv + (βP_{n+1} − I)(u − v)` for every `u`. -/
theorem howard_subgradient {v : X → ℝ} {σ' : X → A} (hσ' : M.IsGreedy v σ') (u : X → ℝ) :
    howardB M v + (M.β • M.Pσ σ' - 1) *ᵥ (u - v) ≤ howardB M u := by
  have h := M.subgradient_of_isGreedy hσ' u
  intro x
  have hx := h x
  simp only [howardB, sub_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at hx ⊢
  linarith

omit [DecidableEq A] in
/-- LS, p. 119 and fn. 4 (Puterman–Brumelle): policy iteration is Newton's method for `Bv = 0`:
with the derivative `G′(v) = βP_{n+1} − I` along a `v`-greedy `P_{n+1}`, the Newton step
`v − G′(v)⁻¹Bv` is `v_{P_{n+1}}`. -/
theorem howard_newton {v : X → ℝ} {σ' : X → A} (hσ' : M.IsGreedy v σ') :
    v - (M.β • M.Pσ σ' - 1)⁻¹ *ᵥ howardB M v = M.vσ σ' := by
  have hH : IsUnit (M.β • M.Pσ σ' - 1) := by
    have h := (M.isUnit_one_sub_smul_Pσ σ').neg
    rwa [neg_sub] at h
  have h4 := (eq_4_4_4 M v hσ'.1).1 hσ'
  have h3 := eq_4_4_3 M σ'
  have hx : (M.β • M.Pσ σ' - 1) *ᵥ (v - M.vσ σ') = howardB M v := by
    rw [howardB, ← h4]
    have h3' : (M.β • M.Pσ σ' - 1) *ᵥ M.vσ σ' = -M.rσ σ' := by
      rw [← neg_sub, neg_mulVec, h3]
    rw [mulVec_sub, h3']
    abel
  rw [← howard_eq_inv_mulVec hH hx]
  abel

omit [DecidableEq X] [DecidableEq A] in
/-- LS, p. 119: the policy improvement step improves: if `P_{n+1}` is greedy for `v_{Pₙ}` then
`v_{Pₙ} ≤ v_{P_{n+1}}`. -/
theorem howard_improve {σ σ' : X → A} (hσ : M.IsFeasible σ) (hσ' : M.IsGreedy (M.vσ σ) σ') :
    M.vσ σ ≤ M.vσ σ' :=
  M.vσ_le_vσ_of_isGreedy hσ hσ'

/-- LS, p. 119: if the improvement step returns the same value, `v_{P_{n+1}} = v_{Pₙ}`, then
`Bv_{Pₙ} = 0` and `P_{n+1}` is optimal. -/
theorem howard_stop {σ σ' : X → A} (hσ' : M.IsGreedy (M.vσ σ) σ')
    (heq : M.vσ σ' = M.vσ σ) : howardB M (M.vσ σ) = 0 ∧ M.IsOptimal σ' := by
  have hopt := M.isOptimal_of_hpi_fixed hσ' heq
  refine ⟨(eq_4_4_2 M _).2 ?_, hopt⟩
  rw [← heq]
  exact hopt.2

/-- LS, p. 120, Step 3 ("iterate to convergence"): from any feasible initial policy, the values
of policy iteration equal the value function after finitely many steps. -/
theorem howard_terminates (σ₀ : (HM.ValueFunctionIteration.toFiniteMDP M).Pol) :
    ∃ K, ∀ k, K ≤ k →
      (HM.ValueFunctionIteration.toFiniteMDP M).toPolicyModel.piValue σ₀ k = M.vstar :=
  HM.ValueFunctionIteration.pi_terminates M σ₀

/-! ### Numerical implementation for the savings problem (§4.5) -/

variable {n m : ℕ}

/-- LS, p. 120: the selection matrix `Jⱼ(a, a′) = 1` if `g(a, s̄ⱼ) = a′` and `0` otherwise. -/
def howardJ (g : Fin n × Fin m → Fin n) (j : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i h => if g (i, j) = h then 1 else 0

/-- LS, (4.5.1), p. 120: the returns `rⱼ(a) = u[(r + 1)a + ws̄ⱼ − g(a, s̄ⱼ)]`, stacked over `j`. -/
def howardR (S : SavingsGrid n m) (g : Fin n × Fin m → Fin n) : Fin m × Fin n → ℝ :=
  fun s => S.u ((S.r + 1) * S.a s.2 + S.w * S.sbar s.1 - S.a (g (s.2, s.1)))

/-- LS, (4.5.2), p. 120: the block matrix `[Pⱼₗ Jⱼ]`, with rows `(j, a)` and columns `(l, a′)`. -/
def howardBlockP (S : SavingsGrid n m) (g : Fin n × Fin m → Fin n) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.of fun s t => S.P s.1 t.1 * howardJ g s.1 s.2 t.2

/-- LS, p. 120: the block matrix `[Pⱼₗ Jⱼ]` is stochastic. -/
theorem howard_blockP_isMarkov (S : SavingsGrid n m) (g : Fin n × Fin m → Fin n) :
    IsMarkov (howardBlockP S g) where
  nonneg s t := by
    simp only [howardBlockP, howardJ, of_apply]
    split_ifs
    · rw [mul_one]; exact S.P_markov.nonneg _ _
    · rw [mul_zero]
  rowsum s := by
    simp only [howardBlockP, howardJ, of_apply, Fintype.sum_prod_type, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
    exact S.P_markov.rowsum s.1

/-- The block matrix applied to a stacked vector: `([Pⱼₗ Jⱼ]v)(j, a) = ∑ₗ Pⱼₗ vₗ(g(a, s̄ⱼ))`. -/
theorem howard_blockP_mulVec (S : SavingsGrid n m) (g : Fin n × Fin m → Fin n)
    (v : Fin m × Fin n → ℝ) (j : Fin m) (i : Fin n) :
    (howardBlockP S g *ᵥ v) (j, i) = ∑ l, S.P j l * v (l, g (i, j)) := by
  simp only [mulVec, dotProduct, howardBlockP, howardJ, of_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

/-- The policy operator of the savings MDP: `(P_g v)(a, s̄ⱼ) = ∑ₗ Pⱼₗ v(g(a, s̄ⱼ), s̄ₗ)`. -/
theorem howard_savings_Pσ_mulVec (S : SavingsGrid n m) (g : Fin n × Fin m → Fin n)
    (v : Fin n × Fin m → ℝ) (i : Fin n) (j : Fin m) :
    (S.toMDP.Pσ g *ᵥ v) (i, j) = ∑ l, S.P j l * v (g (i, j), l) := by
  simp only [mulVec, dotProduct, MDP.Pσ, SavingsGrid.toMDP, HM.ValueFunctionIteration.stochMDP,
    of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (g (i, j))]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- LS, p. 120: the value `[v₁, …, v_m]` of using `g` forever, `vⱼ(aᵢ) = v_g(aᵢ, s̄ⱼ)`, obeys
`[v₁; …; v_m] = [r₁; …; r_m] + β[Pⱼₗ Jⱼ][v₁; …; v_m]`. -/
theorem howard_policy_system (S : SavingsGrid n m) (g : Fin n × Fin m → Fin n) :
    (fun s : Fin m × Fin n => S.toMDP.vσ g (s.2, s.1)) =
      howardR S g + S.β • (howardBlockP S g *ᵥ fun s => S.toMDP.vσ g (s.2, s.1)) := by
  funext s
  obtain ⟨j, i⟩ := s
  have h := congrFun (S.toMDP.vσ_eq g) (i, j)
  rw [h]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, howard_savings_Pσ_mulVec,
    howard_blockP_mulVec]
  rfl

/-- **LS, (4.5.2)**, p. 120: `I − β[Pⱼₗ Jⱼ]` is invertible and the value of using `g` forever is
`[v₁; …; v_m] = (I − β[Pⱼₗ Jⱼ])⁻¹[r₁; …; r_m]`. -/
theorem eq_4_5_2 (S : SavingsGrid n m) (g : Fin n × Fin m → Fin n) :
    IsUnit (1 - S.β • howardBlockP S g) ∧
      (fun s : Fin m × Fin n => S.toMDP.vσ g (s.2, s.1)) =
        (1 - S.β • howardBlockP S g)⁻¹ *ᵥ howardR S g :=
  ⟨HM.ValueFunctionIteration.pi_isUnit (howard_blockP_isMarkov S g) S.β_pos.le S.β_lt_one,
    (HM.ValueFunctionIteration.eq_7_3 (howard_blockP_isMarkov S g) S.β_pos.le S.β_lt_one _ _).1
      (howard_policy_system S g)⟩

/-! ### Modified policy iteration (§4.5.1) -/

/-- LS, §4.5.1, p. 121: one round of modified policy iteration from `v`: iterate `k + 1` times on
the Bellman equation (the policy found at the last iteration is greedy for `T^k v`) and evaluate
that policy forever with (4.5.2). -/
noncomputable def howardMPIStep (k : ℕ) (v : X → ℝ) : X → ℝ :=
  M.vσ (M.greedy (M.T^[k] v))

/-- LS, §4.5.1: the iterates of modified policy iteration from `w₀`. -/
noncomputable def howardMPI (k : ℕ) (w₀ : X → ℝ) : ℕ → X → ℝ
  | 0 => w₀
  | j + 1 => howardMPIStep M k (howardMPI k w₀ j)

omit [DecidableEq X] [DecidableEq A] in
/-- If `w ≤ Tw` then the Bellman iterates of `w` increase: `Tʲw ≤ Tʲ⁺¹w`. -/
theorem howard_iterate_T_le_succ {w : X → ℝ} (hw : w ≤ M.T w) (j : ℕ) :
    M.T^[j] w ≤ M.T^[j + 1] w := by
  induction j with
  | zero => simpa using hw
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' M.T (j + 1)]
    exact M.T_monotone ih

/-- LS, §4.5.1: from the value `w = v_σ` of a feasible policy, one round of modified policy
iteration does at least as well as `k + 1` Bellman iterations and no better than the value
function: `T^{k+1}w ≤ w′ ≤ v*`; moreover `w ≤ w′`. -/
theorem howard_mpi_step_ge (k : ℕ) {σ : X → A} (hσ : M.IsFeasible σ) :
    M.T^[k + 1] (M.vσ σ) ≤ howardMPIStep M k (M.vσ σ) ∧
      howardMPIStep M k (M.vσ σ) ≤ M.vstar ∧ M.vσ σ ≤ howardMPIStep M k (M.vσ σ) := by
  set w := M.vσ σ with hw
  have hwT : w ≤ M.T w := by
    calc w = M.Tσ σ w := (M.isFixedPt_vσ σ).eq.symm
      _ ≤ M.T w := M.Tσ_le_T ⟨σ, hσ⟩ w
  set u := M.T^[k] w with hu
  set σ' := M.greedy u with hσ'
  have hTσ' : M.Tσ σ' u = M.T u := M.Tσ_eq_T_of_isGreedy (M.isGreedy_greedy u)
  have huT : u ≤ M.Tσ σ' u := by
    rw [hTσ', hu, ← Function.iterate_succ_apply' M.T k w]
    exact howard_iterate_T_le_succ M hwT k
  have hle : M.Tσ σ' u ≤ M.vσ σ' :=
    le_fixedPt_of_le_apply (M.Tσ_monotone σ') (M.Tσ_monotone σ' huT)
      (M.tendsto_iterate_Tσ σ' _)
  have h1 : M.T^[k + 1] w ≤ howardMPIStep M k w := by
    change M.T^[k + 1] w ≤ M.vσ σ'
    rw [Function.iterate_succ_apply', ← hu, ← hTσ']
    exact hle
  have hwk : ∀ j, w ≤ M.T^[j] w := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (howard_iterate_T_le_succ M hwT j)
  exact ⟨h1, M.vσ_le_vstar ⟨σ', M.greedy_mem u⟩, (hwk (k + 1)).trans h1⟩

omit [DecidableEq X] in
/-- If `a ≤ b ≤ v*` pointwise then `‖b − v*‖ ≤ ‖a − v*‖`. -/
theorem howard_norm_sub_le_of_le {a b c : X → ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ‖b - c‖ ≤ ‖a - c‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x => ?_
  refine le_trans ?_ (norm_le_pi_norm (a - c) x)
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonpos (by linarith [hbc x]), abs_of_nonpos (by linarith [hab x, hbc x])]
  linarith [hab x]

/-- LS, §4.5.1: from the value of a feasible policy, one round of modified policy iteration
contracts the distance to the value function by `β^{k+1}`. -/
theorem howard_mpi_rate (k : ℕ) {σ : X → A} (hσ : M.IsFeasible σ) :
    ‖howardMPIStep M k (M.vσ σ) - M.vstar‖ ≤ M.β ^ (k + 1) * ‖M.vσ σ - M.vstar‖ := by
  obtain ⟨h1, h2, -⟩ := howard_mpi_step_ge M k hσ
  exact (howard_norm_sub_le_of_le h1 h2).trans (M.norm_iterate_T_sub_vstar_le _ _)

omit [DecidableEq X] [DecidableEq A] in
/-- Every iterate of modified policy iteration from the value of a feasible policy is again the
value of a feasible policy. -/
theorem howard_mpi_isValue (k : ℕ) {σ₀ : X → A} (hσ₀ : M.IsFeasible σ₀) (j : ℕ) :
    ∃ σ : X → A, M.IsFeasible σ ∧ howardMPI M k (M.vσ σ₀) j = M.vσ σ := by
  induction j with
  | zero => exact ⟨σ₀, hσ₀, rfl⟩
  | succ j ih =>
    obtain ⟨σ, -, hσ⟩ := ih
    refine ⟨M.greedy (M.T^[k] (M.vσ σ)), M.greedy_mem _, ?_⟩
    change howardMPIStep M k (howardMPI M k (M.vσ σ₀) j) = _
    rw [hσ]
    rfl

/-- LS, §4.5.1, p. 121: modified policy iteration from the value of a feasible policy increases
monotonically and converges to the value function, with
`‖wⱼ − v*‖ ≤ β^{(k+1)j}‖w₀ − v*‖`. -/
theorem howard_mpi_converges (k : ℕ) {σ₀ : X → A} (hσ₀ : M.IsFeasible σ₀) :
    (∀ j, howardMPI M k (M.vσ σ₀) j ≤ howardMPI M k (M.vσ σ₀) (j + 1)) ∧
      (∀ j, ‖howardMPI M k (M.vσ σ₀) j - M.vstar‖ ≤
        (M.β ^ (k + 1)) ^ j * ‖M.vσ σ₀ - M.vstar‖) ∧
      Tendsto (howardMPI M k (M.vσ σ₀)) atTop (𝓝 M.vstar) := by
  have hmono : ∀ j, howardMPI M k (M.vσ σ₀) j ≤ howardMPI M k (M.vσ σ₀) (j + 1) := by
    intro j
    obtain ⟨σ, hσ, hj⟩ := howard_mpi_isValue M k hσ₀ j
    change howardMPI M k (M.vσ σ₀) j ≤ howardMPIStep M k (howardMPI M k (M.vσ σ₀) j)
    rw [hj]
    exact (howard_mpi_step_ge M k hσ).2.2
  have hrate : ∀ j, ‖howardMPI M k (M.vσ σ₀) j - M.vstar‖ ≤
      (M.β ^ (k + 1)) ^ j * ‖M.vσ σ₀ - M.vstar‖ := by
    intro j
    induction j with
    | zero => simp [howardMPI]
    | succ j ih =>
      obtain ⟨σ, hσ, hj⟩ := howard_mpi_isValue M k hσ₀ j
      have hstep : ‖howardMPI M k (M.vσ σ₀) (j + 1) - M.vstar‖ ≤
          M.β ^ (k + 1) * ‖howardMPI M k (M.vσ σ₀) j - M.vstar‖ := by
        change ‖howardMPIStep M k (howardMPI M k (M.vσ σ₀) j) - M.vstar‖ ≤ _
        rw [hj]
        exact howard_mpi_rate M k hσ
      have hb : 0 ≤ M.β ^ (k + 1) := pow_nonneg M.β_pos.le _
      calc ‖howardMPI M k (M.vσ σ₀) (j + 1) - M.vstar‖
          ≤ M.β ^ (k + 1) * ‖howardMPI M k (M.vσ σ₀) j - M.vstar‖ := hstep
        _ ≤ M.β ^ (k + 1) * ((M.β ^ (k + 1)) ^ j * ‖M.vσ σ₀ - M.vstar‖) :=
          mul_le_mul_of_nonneg_left ih hb
        _ = (M.β ^ (k + 1)) ^ (j + 1) * ‖M.vσ σ₀ - M.vstar‖ := by ring
  refine ⟨hmono, hrate, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun j : ℕ => (M.β ^ (k + 1)) ^ j * ‖M.vσ σ₀ - M.vstar‖) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg M.β_pos.le (k + 1))
      (pow_lt_one₀ M.β_pos.le M.β_lt_one (Nat.succ_ne_zero k))
    simpa using h.mul_const ‖M.vσ σ₀ - M.vstar‖
  exact squeeze_zero (fun j => norm_nonneg _) hrate hlim

/-- LS, §4.5.1, "until the decision rule converges": if a round of modified policy iteration
returns the value it started from, that value is the value function. -/
theorem howard_mpi_stop (k : ℕ) {σ : X → A} (hσ : M.IsFeasible σ)
    (hfix : howardMPIStep M k (M.vσ σ) = M.vσ σ) : M.vσ σ = M.vstar := by
  have h := howard_mpi_rate M k hσ
  rw [hfix] at h
  have hb : M.β ^ (k + 1) < 1 := pow_lt_one₀ M.β_pos.le M.β_lt_one (Nat.succ_ne_zero k)
  have h0 : ‖M.vσ σ - M.vstar‖ = 0 := by nlinarith [norm_nonneg (M.vσ σ - M.vstar)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

end LS.PracticalDP

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Sample Bellman equations

LS, §4.6, pp. 121–124. Growth rates `λ` follow an `n`-state Markov chain with transition matrix
`P`, `c_{t+1} = λ_{t+1}c_t`, and `u(c) = c^{1−γ}/(1 − γ)` (`γ ≠ 1`). Expectations over paths are
the book's sums over all paths `λ₁, …, λ_t` of growth rates (4.6.7). Proved:

* the path sums are matrix powers: `∑_paths ∏ₖ π(λₖ|λₖ₋₁)g(λₖ) = ((P diag g)ᵗ 1)(λ₀)`
  (`sb_pathSum_eq`); hence (4.6.7) `E₀cₜ = c₀((P diag λ)ᵗ1)(λ₀)` (`eq_4_6_7`) and, for i.i.d.
  growth, (4.6.8) `E₀cₜ = c₀(Eλ)ᵗ` (`eq_4_6_8`);
* Example 1: the guess `V(c, λ) = u(c)w(λ)` solves (4.6.2) iff `w` solves (4.6.3) (`eq_4_6_3`);
  when `ρ(βP diag(λ^{1−γ})) < 1`, (4.6.3) has the unique solution
  `w = [I − βP diag(λ^{1−γ})]⁻¹1` (`eq_4_6_3_solution`), `w ≥ 1` (`sb_w_ge_one`), and the
  discounted expected utility (4.6.1), computed path by path, equals `u(c₀)w(λ₀)`
  (`eq_4_6_1`); `β max λⱼ^{1−γ} < 1` suffices (`sb_specRad_lt_one`);
* Example 2: the risk-sensitive operator (4.6.5) `R(V) = (2/σ)log E exp(σV/2)`, `σ < 0`, is
  monotone, satisfies `R(V + c) = R(V) + c`, lies below `E` (Jensen) and tends to `E` as
  `σ ↑ 0` (`sb_R_monotone`, `sb_R_add_const`, `sb_R_le_expect`, `sb_R_tendsto`); so the
  recursion (4.6.4) on a finite state space, `V = h + βR(V)`, is a `β`-contraction with a unique
  solution reached by iteration from any start (`eq_4_6_4`): the method the book leaves to the
  reader;
* Example 3, the cost of business cycles with i.i.d. growth: `w ≡ 1/(1 − βEλ^{1−γ})`
  (`sb_iid_w`), `∑ₜ βᵗu(E₀cₜ) = u(c₀)/(1 − β(Eλ)^{1−γ})` (`sb_iid_rhs`), so (4.6.6) holds iff
  `(1 + Ω)^{1−γ} = (1 − βEλ^{1−γ})/(1 − β(Eλ)^{1−γ})` (`eq_4_6_6_iid`), which has a solution
  (`sb_omega_exists`), and every solution has `Ω ≥ 0` for `γ > 0` (`sb_omega_nonneg`), by
  Jensen's inequality for `x^{1−γ}` (`sb_jensen_rpow_neg`, `sb_jensen_rpow_le`).

Departures. The book's solution `w = [1 − βP diag(λ^{1−γ})]⁻¹1` has the identity matrix in place
of the printed `1`, and needs `ρ(βP diag(λ^{1−γ})) < 1`, which the text does not state. The
book's recursion (4.6.4) has the continuous state `(c, λ)`; we prove the contraction on a finite
state space with a given one-period return `h`.
-/

namespace LS.PracticalDP

open Finset Matrix Filter Topology
open SargentStachurski.StochasticDiscounting

variable {n : ℕ}

/-- LS, (4.6.7), p. 123: the sum over all paths `λ₁, …, λ_t` from `λ₀ = λ̄ᵢ` of
`∏ₖ π(λₖ|λₖ₋₁)g(λₖ)`. -/
def sbPathSum (P : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (t : ℕ) (i : Fin n) : ℝ :=
  ∑ x : Fin t → Fin n, ∏ k : Fin t,
    P ((Fin.cons i x : Fin (t + 1) → Fin n) k.castSucc) (x k) * g (x k)

/-- The path sum over `t + 1` periods conditions on the first step. -/
theorem sb_pathSum_succ (P : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (t : ℕ) (i : Fin n) :
    sbPathSum P g (t + 1) i = ∑ j, P i j * g j * sbPathSum P g t j := by
  unfold sbPathSum
  rw [← (Fin.consEquiv fun _ : Fin (t + 1) => Fin n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]

/-- LS, (4.6.7): the path sum is a matrix power, `((P diag g)ᵗ 1)(λ̄ᵢ)`. -/
theorem sb_pathSum_eq (P : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (t : ℕ) (i : Fin n) :
    sbPathSum P g t i = ((P * diagonal g) ^ t *ᵥ fun _ => (1 : ℝ)) i := by
  induction t generalizing i with
  | zero => simp [sbPathSum]
  | succ t ih =>
    rw [sb_pathSum_succ, pow_succ', ← mulVec_mulVec, ← mulVec_mulVec]
    simp only [mulVec, dotProduct, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih j]
    simp only [mulVec, dotProduct]
    ring

/-- **LS, (4.6.7)**, p. 123: `E₀cₜ = c₀∑_{λₜ, …, λ₁} λₜ⋯λ₁ π(λₜ|λₜ₋₁)⋯π(λ₁|λ₀)`, which is
`c₀((P diag λ)ᵗ1)(λ₀)`. -/
theorem eq_4_6_7 (P : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (c₀ : ℝ) (t : ℕ)
    (i : Fin n) :
    c₀ * ∑ x : Fin t → Fin n, (∏ k, lam (x k)) *
        ∏ k : Fin t, P ((Fin.cons i x : Fin (t + 1) → Fin n) k.castSucc) (x k) =
      c₀ * ((P * diagonal lam) ^ t *ᵥ fun _ => (1 : ℝ)) i := by
  rw [← sb_pathSum_eq]
  unfold sbPathSum
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => mul_comm _ _

/-- With i.i.d. growth (`Pᵢⱼ = qⱼ`), `((P diag g)ᵗ1)(λ̄ᵢ) = (∑ⱼ qⱼgⱼ)ᵗ`. -/
theorem sb_iid_pow_mulVec {P : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    (hP : ∀ i j, P i j = q j) (g : Fin n → ℝ) (t : ℕ) (i : Fin n) :
    ((P * diagonal g) ^ t *ᵥ fun _ => (1 : ℝ)) i = (∑ j, q j * g j) ^ t := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    have hw : ((P * diagonal g) ^ t *ᵥ fun _ => (1 : ℝ)) = fun _ => (∑ j, q j * g j) ^ t :=
      funext ih
    rw [pow_succ', ← mulVec_mulVec, hw, pow_succ, Finset.mul_sum]
    simp only [mulVec, dotProduct, mul_apply, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', mem_univ, ↓reduceIte, hP]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- **LS, (4.6.8)**, p. 123: with i.i.d. growth rates, `E₀cₜ = c₀(Eλ)ᵗ`. -/
theorem eq_4_6_8 {P : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ} (hP : ∀ i j, P i j = q j)
    (lam : Fin n → ℝ) (c₀ : ℝ) (t : ℕ) (i : Fin n) :
    c₀ * ∑ x : Fin t → Fin n, (∏ k, lam (x k)) *
        ∏ k : Fin t, P ((Fin.cons i x : Fin (t + 1) → Fin n) k.castSucc) (x k) =
      c₀ * (∑ j, q j * lam j) ^ t := by
  rw [eq_4_6_7, sb_iid_pow_mulVec hP]

/-! ### Example 1: expected utility (§4.6.1) -/

/-- LS, p. 121: CRRA utility `u(c) = c^{1−γ}/(1 − γ)`. -/
noncomputable def sbU (γ c : ℝ) : ℝ := c ^ (1 - γ) / (1 - γ)

/-- Homogeneity: `u(λc) = λ^{1−γ}u(c)` for `λ, c ≥ 0`. -/
theorem sb_U_mul (γ : ℝ) {lam c : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) :
    sbU γ (lam * c) = lam ^ (1 - γ) * sbU γ c := by
  unfold sbU
  rw [Real.mul_rpow hlam hc, mul_div_assoc]

/-- The matrix `L = βP diag(d)` applied to `w`: `(Lw)ᵢ = β∑ⱼ Pᵢⱼdⱼwⱼ`. -/
theorem sb_L_mulVec (P : Matrix (Fin n) (Fin n) ℝ) (d w : Fin n → ℝ) (β : ℝ) (i : Fin n) :
    ((β • (P * diagonal d)) *ᵥ w) i = β * ∑ j, P i j * (d j * w j) := by
  simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, mul_apply, diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **LS, (4.6.3)**, p. 121, guess and verify: for `γ ≠ 1` and growth rates `λⱼ > 0`, the guess
`V(c, λᵢ) = u(c)wᵢ` solves (4.6.2), `V(c, λᵢ) = u(c) + β∑ⱼ Pᵢⱼ V(λⱼc, λⱼ)` for all `c > 0`, iff
`wᵢ = 1 + β∑ⱼ Pᵢⱼλⱼ^{1−γ}wⱼ`. -/
theorem eq_4_6_3 (P : Matrix (Fin n) (Fin n) ℝ) {γ : ℝ} (hγ : γ ≠ 1) {lam : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) (β : ℝ) (w : Fin n → ℝ) :
    (∀ c > 0, ∀ i, sbU γ c * w i = sbU γ c + β * ∑ j, P i j * (sbU γ (lam j * c) * w j)) ↔
      ∀ i, w i = 1 + β * ∑ j, P i j * (lam j ^ (1 - γ) * w j) := by
  have hkey : ∀ c > 0, ∀ i, sbU γ c * w i - (sbU γ c + β * ∑ j, P i j * (sbU γ (lam j * c) *
      w j)) = sbU γ c * (w i - (1 + β * ∑ j, P i j * (lam j ^ (1 - γ) * w j))) := by
    intro c hc i
    simp only [sb_U_mul γ (hlam _).le hc.le, mul_sub, mul_add, mul_one, Finset.mul_sum]
    have : ∀ j, sbU γ c * (β * (P i j * (lam j ^ (1 - γ) * w j))) =
        β * (P i j * (lam j ^ (1 - γ) * sbU γ c * w j)) := fun j => by ring
    simp only [this, ← Finset.mul_sum]
  constructor
  · intro h i
    have h1 := hkey 1 one_pos i
    rw [h 1 one_pos i, sub_self] at h1
    have hU : sbU γ 1 ≠ 0 := by
      unfold sbU
      rw [Real.one_rpow]
      exact one_div_ne_zero (sub_ne_zero.2 (Ne.symm hγ))
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left hU)
  · intro h c hc i
    have h1 := hkey c hc i
    rw [← h i, sub_self, mul_zero] at h1
    exact sub_eq_zero.1 h1

variable [Nonempty (Fin n)]

/-- LS, p. 122: when `ρ(βP diag(d)) < 1` (here `dⱼ = λⱼ^{1−γ}`), (4.6.3) has exactly one
solution, `w = [I − βP diag(d)]⁻¹1`; the book prints the scalar `1` for the identity `I`. -/
theorem eq_4_6_3_solution (P : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (β : ℝ)
    (hρ : specRad (β • (P * diagonal d)) < 1) (w : Fin n → ℝ) :
    (∀ i, w i = 1 + β * ∑ j, P i j * (d j * w j)) ↔
      w = (1 - β • (P * diagonal d))⁻¹ *ᵥ fun _ => (1 : ℝ) := by
  rw [← eq_add_mulVec_iff hρ, funext_iff]
  simp only [Pi.add_apply, sb_L_mulVec]

omit [Nonempty (Fin n)] in
/-- A sufficient condition for `ρ(βP diag(d)) < 1` (LS, p. 122): `P` stochastic, `0 ≤ dⱼ ≤ D`
and `βD < 1`, since the spectral radius is at most the largest row sum. -/
theorem sb_specRad_lt_one {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkov P) {d : Fin n → ℝ}
    {D β : ℝ} (hd0 : ∀ j, 0 ≤ d j) (hdD : ∀ j, d j ≤ D) (hβ : 0 ≤ β) (hβD : β * D < 1) :
    specRad (β • (P * diagonal d)) < 1 := by
  rcases isEmpty_or_nonempty (Fin n) with hX | hX
  · have : specRad (β • (P * diagonal d)) = 0 := by
      have h0 : β • (P * diagonal d) = 0 := Subsingleton.elim _ _
      rw [h0]
      unfold specRad
      simp [Subsingleton.elim (complexify (0 : Matrix (Fin n) (Fin n) ℝ)) 0]
    rw [this]
    exact one_pos
  · obtain ⟨j₀⟩ := hX
    have : Nonempty (Fin n) := ⟨j₀⟩
    have hD : 0 ≤ D := (hd0 j₀).trans (hdD j₀)
    refine lt_of_le_of_lt ((specRad_le_norm _).trans ?_) hβD
    refine norm_le_of_rowsum_abs_le _ (mul_nonneg hβ hD) fun i => ?_
    have hrow : ∀ j, |(β • (P * diagonal d)) i j| = β * (P i j * d j) := by
      intro j
      simp only [Matrix.smul_apply, smul_eq_mul, mul_diagonal]
      exact abs_of_nonneg (mul_nonneg hβ (mul_nonneg (hP.nonneg i j) (hd0 j)))
    simp only [hrow, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hβ
    calc ∑ j, P i j * d j ≤ ∑ j, P i j * D :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdD j) (hP.nonneg i j)
      _ = D := by rw [← Finset.sum_mul, hP.rowsum, one_mul]

/-- LS, p. 122: the solution of (4.6.3) is at least one in every state:
`w = ∑ₜ (βP diag(d))ᵗ1 ≥ 1` for `d ≥ 0`, `β ≥ 0`. -/
theorem sb_w_ge_one {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkov P) {d : Fin n → ℝ} {β : ℝ}
    (hd0 : ∀ j, 0 ≤ d j) (hβ : 0 ≤ β) (hρ : specRad (β • (P * diagonal d)) < 1) (i : Fin n) :
    1 ≤ ((1 - β • (P * diagonal d))⁻¹ *ᵥ fun _ => (1 : ℝ)) i := by
  set L := β • (P * diagonal d) with hL
  have hL0 : ∀ a b, 0 ≤ L a b := by
    intro a b
    simp only [hL, Matrix.smul_apply, smul_eq_mul, mul_diagonal]
    exact mul_nonneg hβ (mul_nonneg (hP.nonneg a b) (hd0 b))
  have hs := summable_pow_mulVec hρ fun _ => (1 : ℝ)
  have hsi : Summable fun t : ℕ => (L ^ t *ᵥ fun _ => (1 : ℝ)) i := Pi.summable.1 hs i
  have hnn : ∀ t : ℕ, 0 ≤ (L ^ t *ᵥ fun _ => (1 : ℝ)) i := by
    intro t
    simp only [mulVec, dotProduct, mul_one]
    exact Finset.sum_nonneg fun j _ => pow_nonneg_entries hL0 t i j
  rw [inv_mulVec_eq_tsum hρ, Pi.tsum_apply hs, hsi.tsum_eq_zero_add]
  have h0 : (L ^ 0 *ᵥ fun _ => (1 : ℝ)) i = 1 := by simp
  rw [h0]
  have h1 : 0 ≤ ∑' t : ℕ, (L ^ (t + 1) *ᵥ fun _ => (1 : ℝ)) i :=
    tsum_nonneg fun t => hnn (t + 1)
  linarith

/-- **LS, (4.6.1)**, p. 121: discounted expected utility, computed as the sum over all growth
paths, equals `u(c₀)w(λ₀)` with `w = [I − βP diag(λ^{1−γ})]⁻¹1`, when `c₀ > 0`, `λⱼ > 0` and
`ρ(βP diag(λ^{1−γ})) < 1`. -/
theorem eq_4_6_1 (P : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) {lam : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) {c₀ : ℝ} (hc₀ : 0 < c₀) (β : ℝ)
    (hρ : specRad (β • (P * diagonal fun j => lam j ^ (1 - γ))) < 1) (i : Fin n) :
    HasSum (fun t : ℕ => β ^ t * ∑ x : Fin t → Fin n,
        (∏ k : Fin t, P ((Fin.cons i x : Fin (t + 1) → Fin n) k.castSucc) (x k)) *
          sbU γ (c₀ * ∏ k, lam (x k)))
      (sbU γ c₀ * ((1 - β • (P * diagonal fun j => lam j ^ (1 - γ)))⁻¹ *ᵥ
        fun _ => (1 : ℝ)) i) := by
  set d : Fin n → ℝ := fun j => lam j ^ (1 - γ) with hd
  set L := β • (P * diagonal d) with hL
  have hterm : ∀ t : ℕ, β ^ t * ∑ x : Fin t → Fin n,
      (∏ k : Fin t, P ((Fin.cons i x : Fin (t + 1) → Fin n) k.castSucc) (x k)) *
        sbU γ (c₀ * ∏ k, lam (x k)) = sbU γ c₀ * (L ^ t *ᵥ fun _ => (1 : ℝ)) i := by
    intro t
    have hpath : ∑ x : Fin t → Fin n,
        (∏ k : Fin t, P ((Fin.cons i x : Fin (t + 1) → Fin n) k.castSucc) (x k)) *
          sbU γ (c₀ * ∏ k, lam (x k)) = sbU γ c₀ * sbPathSum P d t i := by
      unfold sbPathSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hprod : 0 ≤ ∏ k, lam (x k) := Finset.prod_nonneg fun k _ => (hlam _).le
      rw [mul_comm c₀, sb_U_mul γ hprod hc₀.le,
        ← Real.finsetProd_rpow _ _ (fun k _ => (hlam _).le), Finset.prod_mul_distrib]
      ring
    rw [hpath, sb_pathSum_eq, hL, smul_pow, smul_mulVec, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [hterm]
  have hs := summable_pow_mulVec hρ fun _ => (1 : ℝ)
  have hsi : Summable fun t : ℕ => (L ^ t *ᵥ fun _ => (1 : ℝ)) i := Pi.summable.1 hs i
  rw [inv_mulVec_eq_tsum hρ, Pi.tsum_apply hs]
  exact hsi.hasSum.mul_left (sbU γ c₀)

/-! ### Example 2: risk-sensitive preferences (§4.6.2) -/

/-- **LS, (4.6.5)**, p. 122: the risk-sensitive operator
`R(V)(λ̄ᵢ) = (2/σ) log ∑ⱼ Pᵢⱼ exp(σVⱼ/2)`. -/
noncomputable def sbR (P : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (V : Fin n → ℝ) : Fin n → ℝ :=
  fun i => 2 / σ * Real.log (∑ j, P i j * Real.exp (σ * V j / 2))

omit [Nonempty (Fin n)] in
/-- Jensen's inequality for `exp`: `exp(∑ⱼ Pᵢⱼxⱼ) ≤ ∑ⱼ Pᵢⱼ exp xⱼ`. -/
theorem sb_jensen_exp {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkov P) (x : Fin n → ℝ)
    (i : Fin n) : Real.exp (∑ j, P i j * x j) ≤ ∑ j, P i j * Real.exp (x j) := by
  have h := convexOn_exp.map_sum_le (t := univ) (w := fun j => P i j) (p := x)
    (fun j _ => hP.nonneg i j) (hP.rowsum i) (fun j _ => Set.mem_univ _)
  simpa only [smul_eq_mul] using h

omit [Nonempty (Fin n)] in
/-- The expectation inside the logarithm of (4.6.5) is positive. -/
theorem sb_R_sum_pos {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkov P) (σ : ℝ)
    (V : Fin n → ℝ) (i : Fin n) : 0 < ∑ j, P i j * Real.exp (σ * V j / 2) :=
  (Real.exp_pos _).trans_le (sb_jensen_exp hP _ i)

omit [Nonempty (Fin n)] in
/-- LS, p. 122: for `σ < 0`, `R` is monotone. -/
theorem sb_R_monotone {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkov P) {σ : ℝ} (hσ : σ < 0) :
    Monotone (sbR P σ) := by
  intro V W hVW i
  have hS : ∑ j, P i j * Real.exp (σ * W j / 2) ≤ ∑ j, P i j * Real.exp (σ * V j / 2) := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hP.nonneg i j)
    have h := mul_le_mul_of_nonpos_left (hVW j) hσ.le
    exact Real.exp_le_exp.2 (by linarith)
  have hlog := Real.log_le_log (sb_R_sum_pos hP σ W i) hS
  have h2 : 2 / σ < 0 := div_neg_of_pos_of_neg two_pos hσ
  exact mul_le_mul_of_nonpos_left hlog h2.le

omit [Nonempty (Fin n)] in
/-- LS, p. 122: `R(V + c) = R(V) + c` for constants `c` (`σ ≠ 0`). -/
theorem sb_R_add_const {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkov P) {σ : ℝ} (hσ : σ ≠ 0)
    (V : Fin n → ℝ) (c : ℝ) : sbR P σ (V + fun _ => c) = sbR P σ V + fun _ => c := by
  funext i
  have hS := sb_R_sum_pos hP σ V i
  have hsplit : ∑ j, P i j * Real.exp (σ * (V j + c) / 2) =
      (∑ j, P i j * Real.exp (σ * V j / 2)) * Real.exp (σ * c / 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show σ * (V j + c) / 2 = σ * V j / 2 + σ * c / 2 by ring, Real.exp_add]
    ring
  simp only [sbR, Pi.add_apply]
  rw [hsplit, Real.log_mul hS.ne' (Real.exp_pos _).ne', Real.log_exp, mul_add]
  have hc : 2 / σ * (σ * c / 2) = c := by field_simp
  rw [hc]

omit [Nonempty (Fin n)] in
/-- LS, p. 122: for `σ < 0`, `R(V) ≤ E V` (Jensen's inequality): risk sensitivity lowers the
certainty equivalent. -/
theorem sb_R_le_expect {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkov P) {σ : ℝ} (hσ : σ < 0)
    (V : Fin n → ℝ) (i : Fin n) : sbR P σ V i ≤ ∑ j, P i j * V j := by
  have hJ := sb_jensen_exp hP (fun j => σ * V j / 2) i
  have hS := sb_R_sum_pos hP σ V i
  have hlog : ∑ j, P i j * (σ * V j / 2) ≤ Real.log (∑ j, P i j * Real.exp (σ * V j / 2)) :=
    (Real.le_log_iff_exp_le hS).2 hJ
  have h2 : 2 / σ < 0 := div_neg_of_pos_of_neg two_pos hσ
  have hmul := mul_le_mul_of_nonpos_left hlog h2.le
  have hσ0 : σ ≠ 0 := hσ.ne
  have heq : 2 / σ * ∑ j, P i j * (σ * V j / 2) = ∑ j, P i j * V j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  change 2 / σ * Real.log (∑ j, P i j * Real.exp (σ * V j / 2)) ≤ _
  linarith

omit [Nonempty (Fin n)] in
/-- LS, p. 122: as `σ ↑ 0`, `R(V) → E V`, so (4.6.4) reduces to the expected-utility
recursion (4.6.2). -/
theorem sb_R_tendsto {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkov P) (V : Fin n → ℝ)
    (i : Fin n) : Tendsto (fun σ => sbR P σ V i) (𝓝[<] 0) (𝓝 (∑ j, P i j * V j)) := by
  set S : ℝ → ℝ := fun σ => ∑ j, P i j * Real.exp (σ * V j / 2) with hSdef
  have hterm : ∀ j, HasDerivAt (fun σ : ℝ => P i j * Real.exp (σ * V j / 2))
      (P i j * (V j / 2)) 0 := by
    intro j
    have h1 : HasDerivAt (fun σ : ℝ => σ * V j / 2) (V j / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (V j)).div_const 2
    have h2 := h1.exp.const_mul (P i j)
    simpa using h2
  have hS : HasDerivAt S (∑ j, P i j * (V j / 2)) 0 := by
    have h := HasDerivAt.fun_sum (u := univ) fun j _ => hterm j
    simpa [hSdef] using h
  have hS0 : S 0 = 1 := by simp [hSdef, hP.rowsum]
  have hlog := hS.log (by rw [hS0]; exact one_ne_zero)
  rw [hS0, div_one] at hlog
  have hlim := hlog.tendsto_slope_zero_left.const_mul 2
  have heq : 2 * ∑ j, P i j * (V j / 2) = ∑ j, P i j * V j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [heq] at hlim
  refine hlim.congr fun σ => ?_
  rw [zero_add, hS0, Real.log_one, sub_zero, smul_eq_mul]
  simp only [sbR, hSdef]
  ring

/-- LS, (4.6.4), p. 122: the risk-sensitive recursion `V = h + βR(V)` on a finite state space,
with one-period return `h`. -/
noncomputable def sbRiskT (P : Matrix (Fin n) (Fin n) ℝ) (σ β : ℝ) (h V : Fin n → ℝ) :
    Fin n → ℝ :=
  h + β • sbR P σ V

omit [Nonempty (Fin n)] in
/-- **LS, (4.6.4)**, p. 122, the method left to the reader: for `σ < 0` and `0 ≤ β < 1` the
operator `V ↦ h + βR(V)` is a `β`-contraction (Blackwell: `R` is monotone and shifts constants);
so (4.6.4) has a unique solution, reached by iterating from any initial `V`. -/
theorem eq_4_6_4 {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkov P) {σ : ℝ} (hσ : σ < 0)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : Fin n → ℝ) :
    IsContractionOn (sbRiskT P σ β h) Set.univ β ∧ GloballyStable (sbRiskT P σ β h) := by
  have hc : IsContractionOn (sbRiskT P σ β h) Set.univ β := by
    refine isContractionOn_of_blackwell hβ0 hβ1 ?_ ?_
    · intro V W hVW i
      simp only [sbRiskT, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := sb_R_monotone hP hσ hVW i
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left this hβ0)
    · intro u c _ i
      simp only [sbRiskT, sb_R_add_const hP hσ.ne, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact le_of_eq (by ring)
  exact ⟨hc, hc.globallyStable_univ⟩

/-! ### Example 3: costs of business cycles (§4.6.3) -/

/-- **LS, (4.6.6)**, p. 123, left side: `E₀∑ₜ βᵗu[(1 + Ω)cₜ] = u[(1 + Ω)c₀]w(λ₀)`. -/
theorem eq_4_6_6_lhs (P : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) {lam : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) {c₀ Ω : ℝ} (hc₀ : 0 < c₀) (hΩ : 0 < 1 + Ω) (β : ℝ)
    (hρ : specRad (β • (P * diagonal fun j => lam j ^ (1 - γ))) < 1) (i : Fin n) :
    HasSum (fun t : ℕ => β ^ t * ∑ x : Fin t → Fin n,
        (∏ k : Fin t, P ((Fin.cons i x : Fin (t + 1) → Fin n) k.castSucc) (x k)) *
          sbU γ ((1 + Ω) * (c₀ * ∏ k, lam (x k))))
      (sbU γ ((1 + Ω) * c₀) * ((1 - β • (P * diagonal fun j => lam j ^ (1 - γ)))⁻¹ *ᵥ
        fun _ => (1 : ℝ)) i) := by
  simpa only [mul_assoc] using eq_4_6_1 P γ hlam (mul_pos hΩ hc₀) β hρ i

/-- With i.i.d. growth, `ρ(βP diag(d)) = β∑ⱼ qⱼdⱼ`. -/
theorem sb_iid_specRad {P : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ} (hP : ∀ i j, P i j = q j)
    (hq : ∀ j, 0 ≤ q j) {d : Fin n → ℝ} (hd : ∀ j, 0 ≤ d j) {β : ℝ} (hβ : 0 ≤ β) :
    specRad (β • (P * diagonal d)) = β * ∑ j, q j * d j := by
  refine specRad_eq_of_rowsum_eq _ (fun a b => ?_)
    (mul_nonneg hβ (Finset.sum_nonneg fun j _ => mul_nonneg (hq j) (hd j))) fun a => ?_
  · simp only [Matrix.smul_apply, smul_eq_mul, mul_diagonal, hP]
    exact mul_nonneg hβ (mul_nonneg (hq b) (hd b))
  · simp only [Matrix.smul_apply, smul_eq_mul, mul_diagonal, hP, Finset.mul_sum]

/-- LS, p. 123: with i.i.d. growth (`Pᵢⱼ = qⱼ`) and `βEλ^{1−γ} < 1`, the solution of (4.6.3) is
the constant `w = 1/(1 − βEλ^{1−γ})`. -/
theorem sb_iid_w {P : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ} (hP : ∀ i j, P i j = q j)
    (hq : ∀ j, 0 ≤ q j) {d : Fin n → ℝ} (hd : ∀ j, 0 ≤ d j) {β : ℝ} (hβ : 0 ≤ β)
    (hA : β * ∑ j, q j * d j < 1) (i : Fin n) :
    ((1 - β • (P * diagonal d))⁻¹ *ᵥ fun _ => (1 : ℝ)) i = 1 / (1 - β * ∑ j, q j * d j) := by
  have hρ : specRad (β • (P * diagonal d)) < 1 := by rw [sb_iid_specRad hP hq hd hβ]; exact hA
  have hne : 1 - β * ∑ j, q j * d j ≠ 0 := by linarith
  have hsol := (eq_4_6_3_solution P d β hρ fun _ => 1 / (1 - β * ∑ j, q j * d j)).1 (by
    intro a
    have hs : ∑ j, P a j * (d j * (1 / (1 - β * ∑ j, q j * d j))) =
        (∑ j, q j * d j) * (1 / (1 - β * ∑ j, q j * d j)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hP]
      ring
    rw [hs]
    field_simp
    ring)
  exact (congrFun hsol i).symm

omit [Nonempty (Fin n)] in
/-- **LS, (4.6.6)**, p. 123, right side under (4.6.8): with `E₀cₜ = c₀mᵗ`, `m = Eλ > 0`,
`∑ₜ βᵗu(c₀mᵗ) = u(c₀)/(1 − βm^{1−γ})` when `βm^{1−γ} < 1`. -/
theorem sb_iid_rhs (γ : ℝ) {m c₀ β : ℝ} (hm : 0 < m) (hc₀ : 0 < c₀) (hβ : 0 ≤ β)
    (hβm : β * m ^ (1 - γ) < 1) :
    HasSum (fun t : ℕ => β ^ t * sbU γ (c₀ * m ^ t)) (sbU γ c₀ / (1 - β * m ^ (1 - γ))) := by
  have hterm : ∀ t : ℕ, β ^ t * sbU γ (c₀ * m ^ t) = sbU γ c₀ * (β * m ^ (1 - γ)) ^ t := by
    intro t
    rw [mul_comm c₀, sb_U_mul γ (pow_nonneg hm.le t) hc₀.le, ← Real.rpow_natCast m t,
      ← Real.rpow_mul hm.le, mul_comm (t : ℝ), Real.rpow_mul hm.le, Real.rpow_natCast,
      mul_pow]
    ring
  simp only [hterm]
  rw [div_eq_mul_inv]
  exact (hasSum_geometric_of_lt_one (mul_nonneg hβ (Real.rpow_nonneg hm.le _)) hβm).mul_left _

omit [Nonempty (Fin n)] in
/-- **LS, (4.6.6)**, p. 123, the equation for `Ω` with i.i.d. growth: writing
`A = Eλ^{1−γ}` and `B = (Eλ)^{1−γ}`, `u[(1 + Ω)c₀]/(1 − βA) = u(c₀)/(1 − βB)` iff
`(1 + Ω)^{1−γ} = (1 − βA)/(1 − βB)`. -/
theorem eq_4_6_6_iid {γ : ℝ} (hγ : γ ≠ 1) {c₀ Ω A B β : ℝ} (hc₀ : 0 < c₀) (hΩ : 0 < 1 + Ω)
    (hA : β * A < 1) (hB : β * B < 1) :
    sbU γ ((1 + Ω) * c₀) * (1 / (1 - β * A)) = sbU γ c₀ / (1 - β * B) ↔
      (1 + Ω) ^ (1 - γ) = (1 - β * A) / (1 - β * B) := by
  have ha : 1 - β * A ≠ 0 := by linarith
  have hb : 1 - β * B ≠ 0 := by linarith
  have hU : sbU γ c₀ ≠ 0 := by
    unfold sbU
    exact div_ne_zero (Real.rpow_pos_of_pos hc₀ _).ne' (sub_ne_zero.2 (Ne.symm hγ))
  rw [sb_U_mul γ hΩ.le hc₀.le, mul_one_div, div_eq_div_iff ha hb, eq_div_iff hb]
  constructor
  · intro h
    apply mul_left_cancel₀ hU
    linear_combination h
  · intro h
    linear_combination sbU γ c₀ * h

omit [Nonempty (Fin n)] in
/-- LS, p. 123: the equation for `Ω` has the solution `Ω = [(1 − βA)/(1 − βB)]^{1/(1−γ)} − 1`. -/
theorem sb_omega_exists {γ r : ℝ} (hγ : γ ≠ 1) (hr : 0 < r) :
    0 < 1 + (r ^ (1 - γ)⁻¹ - 1) ∧ (1 + (r ^ (1 - γ)⁻¹ - 1)) ^ (1 - γ) = r := by
  rw [add_sub_cancel]
  exact ⟨Real.rpow_pos_of_pos hr _, Real.rpow_inv_rpow hr.le (sub_ne_zero.2 (Ne.symm hγ))⟩

omit [Nonempty (Fin n)] in
/-- The tangent-line inequality for `y^p`, `p < 0`: `1 + p(y − 1) ≤ y^p` (from the weighted
AM–GM inequality). -/
theorem sb_tangent_neg {p y : ℝ} (hp : p < 0) (hy : 0 < y) : 1 + p * (y - 1) ≤ y ^ p := by
  have h1p : 0 < 1 - p := by linarith
  have hw₁ : 0 ≤ 1 / (1 - p) := by positivity
  have hw₂ : 0 ≤ -p / (1 - p) := div_nonneg (by linarith) h1p.le
  have hw : 1 / (1 - p) + -p / (1 - p) = 1 := by field_simp; ring
  have h := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ (Real.rpow_nonneg hy.le p) hy.le hw
  have hl : (y ^ p) ^ (1 / (1 - p)) * y ^ (-p / (1 - p)) = 1 := by
    rw [← Real.rpow_mul hy.le, ← Real.rpow_add hy]
    have : p * (1 / (1 - p)) + -p / (1 - p) = 0 := by field_simp; ring
    rw [this, Real.rpow_zero]
  rw [hl] at h
  have h2 : 1 / (1 - p) * y ^ p + -p / (1 - p) * y = (y ^ p - p * y) / (1 - p) := by
    field_simp
    ring
  rw [h2, le_div_iff₀ h1p] at h
  linarith

omit [Nonempty (Fin n)] in
/-- The tangent-line inequality for `y^p`, `0 ≤ p ≤ 1`: `y^p ≤ 1 + p(y − 1)`. -/
theorem sb_tangent_le {p y : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hy : 0 ≤ y) :
    y ^ p ≤ 1 + p * (y - 1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hp0 (by linarith : 0 ≤ 1 - p) hy
    zero_le_one (by ring : p + (1 - p) = 1)
  rw [Real.one_rpow, mul_one] at h
  linarith

omit [Nonempty (Fin n)] in
/-- A positive mean: `∑ⱼ qⱼxⱼ > 0` for weights summing to one and `x > 0`. -/
theorem sb_mean_pos {q x : Fin n → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (hx : ∀ j, 0 < x j) : 0 < ∑ j, q j * x j := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < q j := by
    by_contra hcon
    have hz : ∀ j, q j = 0 := fun j => le_antisymm (not_lt.1 fun h => hcon ⟨j, h⟩) (hq0 j)
    simp [hz] at hq1
  exact (mul_pos hj (hx j)).trans_le (Finset.single_le_sum
    (f := fun j => q j * x j) (fun j _ => mul_nonneg (hq0 j) (hx j).le) (mem_univ j))

omit [Nonempty (Fin n)] in
/-- The mean of the tangent line is one: `∑ⱼ qⱼ(1 + p(xⱼ/μ − 1)) = 1` for `μ = ∑ⱼ qⱼxⱼ`. -/
theorem sb_tangent_mean {q x : Fin n → ℝ} (hq1 : ∑ j, q j = 1) {μ : ℝ} (hμ : 0 < μ)
    (hμdef : μ = ∑ j, q j * x j) (p : ℝ) : ∑ j, q j * (1 + p * (x j / μ - 1)) = 1 := by
  have h : ∀ j, q j * (1 + p * (x j / μ - 1)) = (1 - p) * q j + p / μ * (q j * x j) := by
    intro j
    field_simp
    ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hq1, ← hμdef, div_mul_cancel₀ p hμ.ne']
  ring

omit [Nonempty (Fin n)] in
/-- Jensen's inequality for `x^p`, `p < 0` (convex): `(∑ⱼ qⱼxⱼ)^p ≤ ∑ⱼ qⱼxⱼ^p`. -/
theorem sb_jensen_rpow_neg {q x : Fin n → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (hx : ∀ j, 0 < x j) {p : ℝ} (hp : p < 0) :
    (∑ j, q j * x j) ^ p ≤ ∑ j, q j * x j ^ p := by
  set μ := ∑ j, q j * x j with hμdef
  have hμ : 0 < μ := sb_mean_pos hq0 hq1 hx
  have hxj : ∀ j, x j ^ p = μ ^ p * (x j / μ) ^ p := by
    intro j
    rw [← Real.mul_rpow hμ.le (div_pos (hx j) hμ).le, mul_div_cancel₀ _ hμ.ne']
  calc μ ^ p = μ ^ p * ∑ j, q j * (1 + p * (x j / μ - 1)) := by
        rw [sb_tangent_mean hq1 hμ hμdef, mul_one]
    _ ≤ μ ^ p * ∑ j, q j * (x j / μ) ^ p :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (sb_tangent_neg hp (div_pos (hx j) hμ)) (hq0 j)) (Real.rpow_nonneg hμ.le p)
    _ = ∑ j, q j * x j ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hxj]
        ring

omit [Nonempty (Fin n)] in
/-- Jensen's inequality for `x^p`, `0 ≤ p ≤ 1` (concave): `∑ⱼ qⱼxⱼ^p ≤ (∑ⱼ qⱼxⱼ)^p`. -/
theorem sb_jensen_rpow_le {q x : Fin n → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (hx : ∀ j, 0 < x j) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ j, q j * x j ^ p ≤ (∑ j, q j * x j) ^ p := by
  set μ := ∑ j, q j * x j with hμdef
  have hμ : 0 < μ := sb_mean_pos hq0 hq1 hx
  have hxj : ∀ j, x j ^ p = μ ^ p * (x j / μ) ^ p := by
    intro j
    rw [← Real.mul_rpow hμ.le (div_pos (hx j) hμ).le, mul_div_cancel₀ _ hμ.ne']
  calc ∑ j, q j * x j ^ p = μ ^ p * ∑ j, q j * (x j / μ) ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hxj]
        ring
    _ ≤ μ ^ p * ∑ j, q j * (1 + p * (x j / μ - 1)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (sb_tangent_le hp0 hp1 (div_pos (hx j) hμ).le) (hq0 j)) (Real.rpow_nonneg hμ.le p)
    _ = μ ^ p := by rw [sb_tangent_mean hq1 hμ hμdef, mul_one]

omit [Nonempty (Fin n)] in
/-- LS, p. 123: with i.i.d. growth and `γ > 0`, `γ ≠ 1`, every solution of the equation for
`Ω` has `Ω ≥ 0`: a consumer prefers the mean path to the random one (Jensen). -/
theorem sb_omega_nonneg {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) {q lam : Fin n → ℝ}
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) (hlam : ∀ j, 0 < lam j) {β Ω : ℝ} (hβ : 0 ≤ β)
    (hB : β * (∑ j, q j * lam j) ^ (1 - γ) < 1) (hΩ : 0 < 1 + Ω)
    (heq : (1 + Ω) ^ (1 - γ) =
      (1 - β * ∑ j, q j * lam j ^ (1 - γ)) / (1 - β * (∑ j, q j * lam j) ^ (1 - γ))) :
    0 ≤ Ω := by
  by_contra hneg
  have hlt1 : 1 + Ω < 1 := by linarith [not_le.1 hneg]
  have hbpos : 0 < 1 - β * (∑ j, q j * lam j) ^ (1 - γ) := by linarith
  rcases lt_or_gt_of_ne hγ1 with hlt | hgt
  · have hJ := sb_jensen_rpow_le hq0 hq1 hlam (p := 1 - γ) (by linarith) (by linarith)
    have hr : 1 ≤ (1 - β * ∑ j, q j * lam j ^ (1 - γ)) /
        (1 - β * (∑ j, q j * lam j) ^ (1 - γ)) := by
      rw [one_le_div hbpos]
      linarith [mul_le_mul_of_nonneg_left hJ hβ]
    have hl := Real.rpow_lt_one hΩ.le hlt1 (by linarith : 0 < 1 - γ)
    linarith
  · have hJ := sb_jensen_rpow_neg hq0 hq1 hlam (p := 1 - γ) (by linarith)
    have hr : (1 - β * ∑ j, q j * lam j ^ (1 - γ)) /
        (1 - β * (∑ j, q j * lam j) ^ (1 - γ)) ≤ 1 := by
      rw [div_le_one hbpos]
      linarith [mul_le_mul_of_nonneg_left hJ hβ]
    have hl := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hΩ hlt1 (by linarith : 1 - γ < 0)
    linarith

end LS.PracticalDP

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Polynomial approximations

LS, §4.7, pp. 124–128: iterating on the Hopenhayn–Nicolini Bellman equation (4.7.1) with a
Chebyshev-polynomial approximation of the cost function. Proved:

* (4.7.2): consumption `c = u⁻¹[max(0, V + a − β{p(a)Vᵉ + [1 − p(a)]Vᵘ})]` delivers the promised
  value `V` whenever the bracket is nonnegative, and at least `V` otherwise (`eq_4_7_2`);
* (4.7.3) with the corrected `p(a) = 1 − exp(−ra)`: `p(a) ∈ [0, 1)`, `p′(a) = re^{−ra}`
  (`pn_p_mem`, `pn_p_hasDerivAt`); effort `a = max{0, log[rβ(Vᵉ − Vᵘ)]/r}` maximises
  `−a + β{p(a)Vᵉ + [1 − p(a)]Vᵘ}` over `a ≥ 0` (`eq_4_7_3`), satisfies the first-order condition
  `βp′(a)(Vᵉ − Vᵘ) = 1` when interior (`pn_effort_foc`), and is positive iff
  `Vᵘ < Vᵉ − 1/(βp′(0))`, the bound of step 1 (`pn_effort_pos_iff`); with the printed
  `p(a) = 1 − exp(ra)`, `p(a) < 0` for every `a > 0` (`pn_printed_p_neg`);
* (4.7.4): `Tₙ(x) = cos(n cos⁻¹x)` on `[−1, 1]` (`eq_4_7_4`), but not on all of `ℝ` as printed
  (`pn_eq_4_7_4_counterexample`);
* (4.7.6): the nodes `x_k = cos((2k − 1)π/(2m))`, `k = 1, …, m`, are exactly the zeros of `T_m`
  (`eq_4_7_6`) and lie in `[−1, 1]`, so the change of scale of step 4 maps them into
  `[V̲ᵘ, V̄ᵘ]` (`pn_step4`); `x_k` is not in general a zero of the `k`th polynomial `T_k`
  (`pn_node_not_kth_zero`);
* (4.7.7): with `m ≥ n + 1` nodes the coefficients `cⱼ = ∑ₖ f(x_k)Tⱼ(x_k)/∑ₖ Tⱼ(x_k)²` are the
  least-squares coefficients (`eq_4_7_7`), by discrete orthogonality (`pn_ls_orth`).

Departures. The book prints `p(a) = 1 − exp(ra)`; it must be `1 − exp(−ra)`. It states (4.7.4) for
`x ∈ ℝ`; it holds on `[−1, 1]`. It calls `x_k` "the zero of the `k`th Chebyshev polynomial"; the
`x_k` are the `m` zeros of `T_m`. Typographical slips in the algorithm of §4.7.3 (`V_rmaut`,
`cⱼ = 0, …, n`, the minimisation node in step 7, `C_{j+1}` in step 8) are recorded in the
corrections; the algorithm itself makes no convergence claim and is not formalised.
-/

namespace LS.PracticalDP

open Finset Polynomial.Chebyshev

/-! ### The Hopenhayn–Nicolini model (§4.7) -/

/-- **LS, (4.7.2)**, p. 124: with a right inverse `u⁻¹` of `u` on `[0, ∞)`, consumption
`c = u⁻¹[max(0, K)]`, `K = V + a − β{pVᵉ + (1 − p)Vᵘ}`, delivers at least the promised value,
`u(c) − a + β{pVᵉ + (1 − p)Vᵘ} ≥ V`, with equality when `K ≥ 0`. -/
theorem eq_4_7_2 (u uinv : ℝ → ℝ) (hu : ∀ y, 0 ≤ y → u (uinv y) = y)
    (V a pa Ve Vu β : ℝ) :
    V ≤ u (uinv (max 0 (V + a - β * (pa * Ve + (1 - pa) * Vu)))) - a +
        β * (pa * Ve + (1 - pa) * Vu) ∧
      (0 ≤ V + a - β * (pa * Ve + (1 - pa) * Vu) →
        u (uinv (max 0 (V + a - β * (pa * Ve + (1 - pa) * Vu)))) - a +
          β * (pa * Ve + (1 - pa) * Vu) = V) := by
  rw [hu _ (le_max_left _ _)]
  refine ⟨?_, fun hK => ?_⟩
  · linarith [le_max_right 0 (V + a - β * (pa * Ve + (1 - pa) * Vu))]
  · rw [max_eq_right hK]
    ring

/-- LS, p. 125, corrected: the job-finding probability `p(a) = 1 − exp(−ra)`. -/
noncomputable def pnP (r a : ℝ) : ℝ := 1 - Real.exp (-(r * a))

/-- LS, p. 125: for `r, a ≥ 0`, `p(a) ∈ [0, 1)`. -/
theorem pn_p_mem {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) : 0 ≤ pnP r a ∧ pnP r a < 1 := by
  unfold pnP
  refine ⟨?_, by linarith [Real.exp_pos (-(r * a))]⟩
  have : Real.exp (-(r * a)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  linarith

/-- LS, p. 125: `p′(a) = re^{−ra}`; in particular `p′(0) = r`. -/
theorem pn_p_hasDerivAt (r a : ℝ) : HasDerivAt (pnP r) (r * Real.exp (-(r * a))) a := by
  have h1 : HasDerivAt (fun a : ℝ => -(r * a)) (-r) a := by
    simpa [neg_mul] using (hasDerivAt_id a).const_mul (-r)
  have h2 := (h1.exp).const_sub 1
  have hp : pnP r = fun x => 1 - Real.exp (-(r * x)) := rfl
  rw [hp]
  convert h2 using 1
  ring

/-- LS, p. 125, the printed `p(a) = 1 − exp(ra)` with `r > 0` is negative for every `a > 0`, so
it is not a probability. -/
theorem pn_printed_p_neg {r a : ℝ} (hr : 0 < r) (ha : 0 < a) : 1 - Real.exp (r * a) < 0 := by
  have : 1 < Real.exp (r * a) := Real.one_lt_exp_iff.2 (mul_pos hr ha)
  linarith

/-- LS, (4.7.3), p. 125: the effort `a = max{0, log[rβ(Vᵉ − Vᵘ)]/r}`. -/
noncomputable def pnEffort (r β Ve Vu : ℝ) : ℝ := max 0 (Real.log (r * β * (Ve - Vu)) / r)

/-- **LS, (4.7.3)**, p. 125: with `p(a) = 1 − e^{−ra}`, `r, β > 0` and `Vᵉ > Vᵘ`, the effort
`a* = max{0, log[rβ(Vᵉ − Vᵘ)]/r}` maximises the worker's objective
`−a + β{p(a)Vᵉ + [1 − p(a)]Vᵘ}` over `a ≥ 0`. -/
theorem eq_4_7_3 {r β Ve Vu : ℝ} (hr : 0 < r) (hβ : 0 < β) (hV : Vu < Ve) {a : ℝ}
    (ha : 0 ≤ a) :
    0 ≤ pnEffort r β Ve Vu ∧
      -a + β * (pnP r a * Ve + (1 - pnP r a) * Vu) ≤
        -pnEffort r β Ve Vu + β * (pnP r (pnEffort r β Ve Vu) * Ve +
          (1 - pnP r (pnEffort r β Ve Vu)) * Vu) := by
  refine ⟨le_max_left _ _, ?_⟩
  set Δ := Ve - Vu with hΔ
  have hΔ0 : 0 < Δ := by linarith
  have hx : 0 < r * β * Δ := by positivity
  have hobj : ∀ b, -b + β * (pnP r b * Ve + (1 - pnP r b) * Vu) =
      β * Vu + β * Δ - β * Δ * Real.exp (-(r * b)) - b := by
    intro b
    simp only [pnP, hΔ]
    ring
  rw [hobj, hobj]
  rcases le_or_gt 1 (r * β * Δ) with h1 | h1
  · have hlog : 0 ≤ Real.log (r * β * Δ) := Real.log_nonneg h1
    have hE : pnEffort r β Ve Vu = Real.log (r * β * Δ) / r :=
      max_eq_right (div_nonneg hlog hr.le)
    rw [hE]
    set e := Real.log (r * β * Δ) / r with he
    have hexp : Real.exp (-(r * e)) = (r * β * Δ)⁻¹ := by
      rw [he, mul_div_cancel₀ _ hr.ne', Real.exp_neg, Real.exp_log hx]
    have hkey : β * Δ * Real.exp (-(r * a)) =
        r⁻¹ * Real.exp (r * (e - a)) := by
      have : Real.exp (-(r * a)) = Real.exp (-(r * e)) * Real.exp (r * (e - a)) := by
        rw [← Real.exp_add]
        ring_nf
      rw [this, hexp]
      field_simp
    have hlin := Real.add_one_le_exp (r * (e - a))
    have hb : β * Δ * Real.exp (-(r * e)) = r⁻¹ := by
      rw [hexp]
      field_simp
    have hmul : r⁻¹ * (r * (e - a) + 1) ≤ r⁻¹ * Real.exp (r * (e - a)) :=
      mul_le_mul_of_nonneg_left hlin (inv_nonneg.2 hr.le)
    have hsimp : r⁻¹ * (r * (e - a) + 1) = e - a + r⁻¹ := by
      field_simp
    rw [hb]
    linarith
  · have hlog : Real.log (r * β * Δ) < 0 := Real.log_neg hx h1
    have hE : pnEffort r β Ve Vu = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg hlog.le hr.le)
    rw [hE]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    have hlin := Real.add_one_le_exp (-(r * a))
    have hbd : 0 ≤ β * Δ := by positivity
    have h2 : β * Δ * (-(r * a) + 1) ≤ β * Δ * Real.exp (-(r * a)) :=
      mul_le_mul_of_nonneg_left hlin hbd
    have h3 : r * β * Δ * a ≤ a := by nlinarith
    nlinarith

/-- LS, p. 125: at an interior effort the first-order condition `βp′(a)(Vᵉ − Vᵘ) = 1` holds. -/
theorem pn_effort_foc {r β Ve Vu : ℝ} (hr : 0 < r) (hβ : 0 < β) (h1 : 1 < r * β * (Ve - Vu)) :
    0 < pnEffort r β Ve Vu ∧
      β * (r * Real.exp (-(r * pnEffort r β Ve Vu))) * (Ve - Vu) = 1 := by
  have hx : 0 < r * β * (Ve - Vu) := by linarith
  have hlog : 0 < Real.log (r * β * (Ve - Vu)) := Real.log_pos h1
  have hE : pnEffort r β Ve Vu = Real.log (r * β * (Ve - Vu)) / r :=
    max_eq_right (div_nonneg hlog.le hr.le)
  refine ⟨by rw [hE]; exact div_pos hlog hr, ?_⟩
  rw [hE, mul_div_cancel₀ _ hr.ne', Real.exp_neg, Real.exp_log hx]
  have : r * β * (Ve - Vu) ≠ 0 := hx.ne'
  have hd : Ve - Vu ≠ 0 := by
    intro h
    rw [h, mul_zero] at hx
    exact lt_irrefl _ hx
  field_simp

/-- LS, p. 127, step 1: effort is positive iff `Vᵘ < V̄ᵘ = Vᵉ − 1/(βp′(0))`, with `p′(0) = r`. -/
theorem pn_effort_pos_iff {r β Ve Vu : ℝ} (hr : 0 < r) (hβ : 0 < β) (hV : Vu < Ve) :
    0 < pnEffort r β Ve Vu ↔ Vu < Ve - 1 / (β * r) := by
  have hx : 0 < r * β * (Ve - Vu) := mul_pos (mul_pos hr hβ) (by linarith)
  have hbr : 0 < β * r := mul_pos hβ hr
  unfold pnEffort
  rw [lt_max_iff, lt_div_iff₀ hr, zero_mul, Real.log_pos_iff hx.le]
  simp only [lt_self_iff_false, false_or]
  rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hbr]
  constructor <;> intro h <;> nlinarith

/-! ### Chebyshev polynomials (§4.7.2) -/

/-- **LS, (4.7.4)**, p. 126: `Tₙ(x) = cos(n cos⁻¹x)` for `x ∈ [−1, 1]`. -/
theorem eq_4_7_4 (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (T ℝ n).eval x = Real.cos (n * Real.arccos x) :=
  HM.FunctionApproximation.eq_13_25 n hx

/-- LS, p. 126: (4.7.4) fails off `[−1, 1]`, although the book states it for `x ∈ ℝ`:
`T₁(2) = 2` but `cos(1 · cos⁻¹2) = 1`. -/
theorem pn_eq_4_7_4_counterexample :
    (T ℝ 1).eval 2 ≠ Real.cos (((1 : ℕ) : ℝ) * Real.arccos 2) := by
  rw [Real.arccos_eq_zero.2 (by norm_num), mul_zero, Real.cos_zero, T_one, Polynomial.eval_X]
  norm_num

/-- **LS, (4.7.6)**, p. 126: the points `x_k = cos((2k − 1)π/(2m))`, `k = 1, …, m`, are exactly
the zeros of `T_m`. -/
theorem eq_4_7_6 (m : ℕ) (x : ℝ) :
    (T ℝ m).eval x = 0 ↔ ∃ k ∈ Finset.Icc 1 m, x = Real.cos ((2 * k - 1) * Real.pi / (2 * m)) :=
  HM.FunctionApproximation.eq_13_29 m x

/-- LS, p. 126: contrary to the text, `x_k` is not in general a zero of the `k`th Chebyshev
polynomial: for `m = 2`, `x₁ = cos(π/4)` but `T₁(x₁) = √2/2 ≠ 0`. -/
theorem pn_node_not_kth_zero :
    (T ℝ 1).eval (Real.cos ((2 * 1 - 1) * Real.pi / (2 * 2))) ≠ 0 := by
  rw [T_one, Polynomial.eval_X, show (2 * 1 - 1) * Real.pi / (2 * 2) = Real.pi / 4 by ring,
    Real.cos_pi_div_four]
  positivity

/-- LS, p. 127, steps 3–4: the `m` nodes lie in `[−1, 1]` and the change of scale
`ξ(z) = V̲ + (1 + z)(V̄ − V̲)/2` maps them into `[V̲ᵘ, V̄ᵘ]`. -/
theorem pn_step4 {lo hi : ℝ} (hlh : lo < hi) (m : ℕ) (k : Fin m) :
    HM.FunctionApproximation.chebZ m k ∈ Set.Icc (-1 : ℝ) 1 ∧
      HM.FunctionApproximation.chebXi lo hi (HM.FunctionApproximation.chebZ m k) ∈
        Set.Icc lo hi := by
  have hz : HM.FunctionApproximation.chebZ m k ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  exact ⟨hz, (HM.FunctionApproximation.eq_13_28 hlh).1 hz⟩

/-- Least squares with an orthogonal basis on finitely many nodes: if `∑ₖ φᵢ(k)φⱼ(k) = 0` for
`i ≠ j` and `∑ₖ φⱼ(k)² ≠ 0`, then `cⱼ = ∑ₖ yₖφⱼ(k)/∑ₖ φⱼ(k)²` minimise
`∑ₖ (yₖ − ∑ⱼ cⱼφⱼ(k))²`. -/
theorem pn_ls_orth {m N : ℕ} (φ : Fin N → Fin m → ℝ)
    (horth : ∀ i j, i ≠ j → ∑ k, φ i k * φ j k = 0) (hnorm : ∀ j, ∑ k, φ j k ^ 2 ≠ 0)
    (y : Fin m → ℝ) (c : Fin N → ℝ) :
    ∑ k, (y k - ∑ j, (∑ l, y l * φ j l) / (∑ l, φ j l ^ 2) * φ j k) ^ 2 ≤
      ∑ k, (y k - ∑ j, c j * φ j k) ^ 2 := by
  set cs : Fin N → ℝ := fun j => (∑ l, y l * φ j l) / (∑ l, φ j l ^ 2) with hcs
  set e : Fin m → ℝ := fun k => y k - ∑ j, cs j * φ j k with he
  have hsplit : ∀ i j, ∑ k, cs j * φ j k * φ i k = cs j * ∑ k, φ j k * φ i k := by
    intro i j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have horthe : ∀ i, ∑ k, e k * φ i k = 0 := by
    intro i
    simp only [he, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun k j => cs j * φ j k * φ i k)]
    rw [Finset.sum_eq_single i (fun j _ hji => by rw [hsplit, horth j i hji, mul_zero])
      (fun h => absurd (mem_univ i) h), hsplit]
    have hsq : ∑ k, φ i k * φ i k = ∑ k, φ i k ^ 2 :=
      Finset.sum_congr rfl fun k _ => (sq (φ i k)).symm
    rw [hsq, hcs]
    simp only
    rw [div_mul_cancel₀ _ (hnorm i), sub_self]
  set g : Fin m → ℝ := fun k => ∑ j, (cs j - c j) * φ j k with hg
  have hdec : ∀ k, y k - ∑ j, c j * φ j k = e k + g k := by
    intro k
    simp only [he, hg, sub_mul, Finset.sum_sub_distrib]
    ring
  have hcross : ∑ k, e k * g k = 0 := by
    simp only [hg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ∑ k, e k * ((cs j - c j) * φ j k) = (cs j - c j) * ∑ k, e k * φ j k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, horthe, mul_zero]
  have hexp : ∑ k, (y k - ∑ j, c j * φ j k) ^ 2 =
      ∑ k, e k ^ 2 + 2 * ∑ k, e k * g k + ∑ k, g k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hdec]; ring
  rw [hexp, hcross]
  have : 0 ≤ ∑ k, g k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  change ∑ k, e k ^ 2 ≤ _
  linarith

/-- **LS, (4.7.7)**, p. 126: given `f` at the `m ≥ n + 1` zeros `x_k` of `T_m`
(`chebZ m k = x_{k+1}`), the coefficients `cⱼ = ∑ₖ f(x_k)Tⱼ(x_k)/∑ₖ Tⱼ(x_k)²`, `j = 0, …, n`,
are the least-squares coefficients of the approximator (4.7.5): they minimise
`∑ₖ (f(x_k) − ∑ⱼ cⱼTⱼ(x_k))²`. -/
theorem eq_4_7_7 {n m : ℕ} (hnm : n + 1 ≤ m) (f : ℝ → ℝ) (c : Fin (n + 1) → ℝ) :
    ∑ k : Fin m, (f (HM.FunctionApproximation.chebZ m k) -
        ∑ j : Fin (n + 1), (∑ l : Fin m, f (HM.FunctionApproximation.chebZ m l) *
          (T ℝ (j : ℕ)).eval (HM.FunctionApproximation.chebZ m l)) /
          (∑ l : Fin m, (T ℝ (j : ℕ)).eval (HM.FunctionApproximation.chebZ m l) ^ 2) *
          (T ℝ (j : ℕ)).eval (HM.FunctionApproximation.chebZ m k)) ^ 2 ≤
      ∑ k : Fin m, (f (HM.FunctionApproximation.chebZ m k) -
        ∑ j : Fin (n + 1), c j * (T ℝ (j : ℕ)).eval (HM.FunctionApproximation.chebZ m k)) ^ 2 := by
  refine pn_ls_orth (fun (j : Fin (n + 1)) k => (T ℝ (j : ℕ)).eval
    (HM.FunctionApproximation.chebZ m k)) (fun i j hij => ?_) (fun j => ?_)
    (fun k => f (HM.FunctionApproximation.chebZ m k)) c
  · rw [HM.FunctionApproximation.cheb_orth_fin (by omega) (by omega)]
    simp [Fin.val_ne_of_ne hij]
  · have hsq : ∑ k : Fin m, (T ℝ (j : ℕ)).eval (HM.FunctionApproximation.chebZ m k) ^ 2 =
        ∑ k : Fin m, (T ℝ (j : ℕ)).eval (HM.FunctionApproximation.chebZ m k) *
          (T ℝ (j : ℕ)).eval (HM.FunctionApproximation.chebZ m k) :=
      Finset.sum_congr rfl fun k _ => sq _
    rw [hsq, HM.FunctionApproximation.cheb_orth_fin (by omega) (by omega)]
    have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    split_ifs
    · exact absurd rfl ‹_›
    · exact hm.ne'
    · exact (half_pos hm).ne'

end LS.PracticalDP

set_option linter.style.longLine false
#print axioms LS.PracticalDP.SavingsGrid
#print axioms LS.PracticalDP.SavingsGrid.mk
#print axioms LS.PracticalDP.SavingsGrid.a
#print axioms LS.PracticalDP.SavingsGrid.sbar
#print axioms LS.PracticalDP.SavingsGrid.w
#print axioms LS.PracticalDP.SavingsGrid.r
#print axioms LS.PracticalDP.SavingsGrid.u
#print axioms LS.PracticalDP.SavingsGrid.P
#print axioms LS.PracticalDP.SavingsGrid.P_markov
#print axioms LS.PracticalDP.SavingsGrid.β
#print axioms LS.PracticalDP.SavingsGrid.β_pos
#print axioms LS.PracticalDP.SavingsGrid.β_lt_one
#print axioms LS.PracticalDP.SavingsGrid.n_pos
#print axioms LS.PracticalDP.SavingsGrid.affordable
#print axioms LS.PracticalDP.SavingsGrid.cons
#print axioms LS.PracticalDP.SavingsGrid.Γ
#print axioms LS.PracticalDP.SavingsGrid.Γ_nonempty
#print axioms LS.PracticalDP.SavingsGrid.ret
#print axioms LS.PracticalDP.SavingsGrid.toMDP
#print axioms LS.PracticalDP.SavingsGrid.B_apply
#print axioms LS.PracticalDP.SavingsGrid.eq_4_2_3
#print axioms LS.PracticalDP.SavingsGrid.eq_4_2_3_unique
#print axioms LS.PracticalDP.SavingsGrid.savings_vfi
#print axioms LS.PracticalDP.SavingsGrid.savings_policy_exists
#print axioms LS.PracticalDP.savings_affordable_of
#print axioms LS.PracticalDP.savings_half_markov
#print axioms LS.PracticalDP.savingsExample
#print axioms LS.PracticalDP.rowMax
#print axioms LS.PracticalDP.bookR
#print axioms LS.PracticalDP.bookT
#print axioms LS.PracticalDP.eq_4_3_1
#print axioms LS.PracticalDP.eq_4_3_2
#print axioms LS.PracticalDP.bookT_eq_T
#print axioms LS.PracticalDP.bookT_iterate_tendsto
#print axioms LS.PracticalDP.howardB
#print axioms LS.PracticalDP.howard_eq_inv_mulVec
#print axioms LS.PracticalDP.eq_4_4_1
#print axioms LS.PracticalDP.eq_4_4_2
#print axioms LS.PracticalDP.eq_4_4_3
#print axioms LS.PracticalDP.eq_4_4_5
#print axioms LS.PracticalDP.eq_4_4_4
#print axioms LS.PracticalDP.eq_4_4_6
#print axioms LS.PracticalDP.howard_subgradient
#print axioms LS.PracticalDP.howard_newton
#print axioms LS.PracticalDP.howard_improve
#print axioms LS.PracticalDP.howard_stop
#print axioms LS.PracticalDP.howard_terminates
#print axioms LS.PracticalDP.howardJ
#print axioms LS.PracticalDP.howardR
#print axioms LS.PracticalDP.howardBlockP
#print axioms LS.PracticalDP.howard_blockP_isMarkov
#print axioms LS.PracticalDP.howard_blockP_mulVec
#print axioms LS.PracticalDP.howard_savings_Pσ_mulVec
#print axioms LS.PracticalDP.howard_policy_system
#print axioms LS.PracticalDP.eq_4_5_2
#print axioms LS.PracticalDP.howardMPIStep
#print axioms LS.PracticalDP.howardMPI
#print axioms LS.PracticalDP.howard_iterate_T_le_succ
#print axioms LS.PracticalDP.howard_mpi_step_ge
#print axioms LS.PracticalDP.howard_norm_sub_le_of_le
#print axioms LS.PracticalDP.howard_mpi_rate
#print axioms LS.PracticalDP.howard_mpi_isValue
#print axioms LS.PracticalDP.howard_mpi_converges
#print axioms LS.PracticalDP.howard_mpi_stop
#print axioms LS.PracticalDP.sbPathSum
#print axioms LS.PracticalDP.sb_pathSum_succ
#print axioms LS.PracticalDP.sb_pathSum_eq
#print axioms LS.PracticalDP.eq_4_6_7
#print axioms LS.PracticalDP.sb_iid_pow_mulVec
#print axioms LS.PracticalDP.eq_4_6_8
#print axioms LS.PracticalDP.sbU
#print axioms LS.PracticalDP.sb_U_mul
#print axioms LS.PracticalDP.sb_L_mulVec
#print axioms LS.PracticalDP.eq_4_6_3
#print axioms LS.PracticalDP.eq_4_6_3_solution
#print axioms LS.PracticalDP.sb_specRad_lt_one
#print axioms LS.PracticalDP.sb_w_ge_one
#print axioms LS.PracticalDP.eq_4_6_1
#print axioms LS.PracticalDP.sbR
#print axioms LS.PracticalDP.sb_jensen_exp
#print axioms LS.PracticalDP.sb_R_sum_pos
#print axioms LS.PracticalDP.sb_R_monotone
#print axioms LS.PracticalDP.sb_R_add_const
#print axioms LS.PracticalDP.sb_R_le_expect
#print axioms LS.PracticalDP.sb_R_tendsto
#print axioms LS.PracticalDP.sbRiskT
#print axioms LS.PracticalDP.eq_4_6_4
#print axioms LS.PracticalDP.eq_4_6_6_lhs
#print axioms LS.PracticalDP.sb_iid_specRad
#print axioms LS.PracticalDP.sb_iid_w
#print axioms LS.PracticalDP.sb_iid_rhs
#print axioms LS.PracticalDP.eq_4_6_6_iid
#print axioms LS.PracticalDP.sb_omega_exists
#print axioms LS.PracticalDP.sb_tangent_neg
#print axioms LS.PracticalDP.sb_tangent_le
#print axioms LS.PracticalDP.sb_mean_pos
#print axioms LS.PracticalDP.sb_tangent_mean
#print axioms LS.PracticalDP.sb_jensen_rpow_neg
#print axioms LS.PracticalDP.sb_jensen_rpow_le
#print axioms LS.PracticalDP.sb_omega_nonneg
#print axioms LS.PracticalDP.eq_4_7_2
#print axioms LS.PracticalDP.pnP
#print axioms LS.PracticalDP.pn_p_mem
#print axioms LS.PracticalDP.pn_p_hasDerivAt
#print axioms LS.PracticalDP.pn_printed_p_neg
#print axioms LS.PracticalDP.pnEffort
#print axioms LS.PracticalDP.eq_4_7_3
#print axioms LS.PracticalDP.pn_effort_foc
#print axioms LS.PracticalDP.pn_effort_pos_iff
#print axioms LS.PracticalDP.eq_4_7_4
#print axioms LS.PracticalDP.pn_eq_4_7_4_counterexample
#print axioms LS.PracticalDP.eq_4_7_6
#print axioms LS.PracticalDP.pn_node_not_kth_zero
#print axioms LS.PracticalDP.pn_step4
#print axioms LS.PracticalDP.pn_ls_orth
#print axioms LS.PracticalDP.eq_4_7_7
