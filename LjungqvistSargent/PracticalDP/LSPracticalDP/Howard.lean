/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSPracticalDP.Discrete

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
