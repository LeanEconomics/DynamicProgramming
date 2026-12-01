/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYFiniteStateMFG.Backward

/-!
# Finite-state mean field models: generators, Lagrangian, Hamiltonian, laws and costs

Tool project beyond the text of Bensoussan, Frehse and Yam (2013). The finite-state
continuous-time counterpart of the data (2.1), p. 7, and of the objects of Sections 2.2 and 3.1:

* a **controlled generator** `Q(x, m, v)`: in state `x`, facing the population law `m` and using
  the action `v`, the agent jumps to `y ≠ x` at rate `Q x m v y ≥ 0`, with `∑_y Q x m v y = 0`
  (the drift `g(x, m, v)` with `A` of (3.2) in the diffusion model); a running cost
  `f(x, m, v)` and a terminal cost `h(x, m)` (`fsm_Model`);
* the generator of a feedback `v : X → V` against the law `m` (`fsm_gen`, an intensity matrix:
  `fsm_gen_isIntensity`), and along a flow `m̄(t)` and a time-dependent feedback (`fsm_genPath`);
* the Lagrangian (3.5) `L(x, m, v, q) = f(x, m, v) + ∑_y Q(x, m, v)(y) q(y)` (`fsm_lag`) and
  the Hamiltonian (3.6) `H(x, m, q) = inf_v L(x, m, v, q)` (`fsm_ham`), with (3.7):
  `H = L(·, v̂)` at a minimiser (`fsm_ham_eq_lag`); for a finite action set the infimum is a
  minimum (`fsm_argmin`, `fsm_ham_eq_lag_argmin`);
* the law of the state under a feedback against a flow (`fsm_IsLaw`: the forward equation
  (2.7)/(3.4) with the initial law `m₀`, nonnegative), and the cost (2.5) of a feedback against a
  flow, `J = ∫₀ᵀ ∑_x p_x f(x, m̄, v) dt + ∑_x p_x(T) h(x, m̄(T))` (`fsm_cost`).
-/

namespace BFY.FiniteStateMFG

open Set Filter Topology Metric Matrix MeasureTheory
open scoped NNReal

open SargentStachurski.ContinuousTime

/-- A finite-state mean field model (BFY (2.1), finite-state form): controlled jump rates
`Q x m v y` (`x → y`), running cost `f x m v` and terminal cost `h x m`. -/
structure fsm_Model (X V : Type*) [Fintype X] where
  /-- The controlled jump rates. -/
  Q : X → (X → ℝ) → V → X → ℝ
  /-- The running cost. -/
  f : X → (X → ℝ) → V → ℝ
  /-- The terminal cost. -/
  h : X → (X → ℝ) → ℝ
  /-- Jump rates are nonnegative. -/
  rate_nonneg : ∀ x m v y, x ≠ y → 0 ≤ Q x m v y
  /-- Rows sum to zero. -/
  rate_sum : ∀ x m v, ∑ y, Q x m v y = 0

variable {X V : Type*} [Fintype X]

/-- The generator of the feedback `v : X → V` against the law `m`. -/
def fsm_gen (M : fsm_Model X V) (m : X → ℝ) (v : X → V) : Matrix X X ℝ :=
  Matrix.of fun x y => M.Q x m (v x) y

/-- The generator of a feedback is an intensity matrix. -/
theorem fsm_gen_isIntensity (M : fsm_Model X V) (m : X → ℝ) (v : X → V) :
    IsIntensity (fsm_gen M m v) :=
  ⟨fun x y hxy => M.rate_nonneg x m (v x) y hxy, fun x => M.rate_sum x m (v x)⟩

/-- The generator along a flow `m̄(t)` and a time-dependent feedback `v(t, ·)`. -/
def fsm_genPath (M : fsm_Model X V) (mbar : ℝ → X → ℝ) (v : ℝ → X → V) : ℝ → Matrix X X ℝ :=
  fun t => fsm_gen M (mbar t) (v t)

/-- BFY, (3.5), p. 11 [level (a)]: finite-state form: the Lagrangian
`L(x, m, v, q) = f(x, m, v) + ∑_y Q(x, m, v)(y) q(y)`. -/
def fsm_lag (M : fsm_Model X V) (x : X) (m : X → ℝ) (v : V) (q : X → ℝ) : ℝ :=
  M.f x m v + ∑ y, M.Q x m v y * q y

/-- BFY, (3.6), p. 11 [level (a)]: finite-state form: the Hamiltonian
`H(x, m, q) = inf_v L(x, m, v, q)`. -/
noncomputable def fsm_ham (M : fsm_Model X V) (x : X) (m : X → ℝ) (q : X → ℝ) : ℝ :=
  ⨅ v, fsm_lag M x m v q

/-- BFY, (3.7), p. 12 [level (a)]: at a minimiser `v̂` of the Lagrangian,
`H(x, m, q) = L(x, m, v̂, q)`. -/
theorem fsm_ham_eq_lag (M : fsm_Model X V) {x : X} {m q : X → ℝ} {vhat : V}
    (hmin : ∀ v, fsm_lag M x m vhat q ≤ fsm_lag M x m v q) :
    fsm_ham M x m q = fsm_lag M x m vhat q :=
  IsLeast.csInf_eq ⟨⟨vhat, rfl⟩, fun _ ⟨v, hv⟩ => hv ▸ hmin v⟩

/-- `L(x, m, ·, q) − L(x, m, ·, q')` is the generator applied to `q − q'`. -/
theorem fsm_lag_sub (M : fsm_Model X V) (x : X) (m : X → ℝ) (v : V) (q q' : X → ℝ) :
    fsm_lag M x m v q - fsm_lag M x m v q' = ∑ y, M.Q x m v y * (q y - q' y) := by
  simp only [fsm_lag, mul_sub, Finset.sum_sub_distrib]
  ring

/-- A minimiser of the Lagrangian over a finite action set. -/
noncomputable def fsm_argmin [Finite V] [Nonempty V] (M : fsm_Model X V) (x : X) (m q : X → ℝ) :
    V :=
  Classical.choose (Finite.exists_min fun v => fsm_lag M x m v q)

/-- `fsm_argmin` minimises the Lagrangian. -/
theorem fsm_argmin_spec [Finite V] [Nonempty V] (M : fsm_Model X V) (x : X) (m q : X → ℝ)
    (v : V) : fsm_lag M x m (fsm_argmin M x m q) q ≤ fsm_lag M x m v q :=
  Classical.choose_spec (Finite.exists_min fun v => fsm_lag M x m v q) v

/-- For a finite action set the Hamiltonian is attained: `H = L(·, argmin)`. -/
theorem fsm_ham_eq_lag_argmin [Finite V] [Nonempty V] (M : fsm_Model X V) (x : X)
    (m q : X → ℝ) : fsm_ham M x m q = fsm_lag M x m (fsm_argmin M x m q) q :=
  fsm_ham_eq_lag M (fsm_argmin_spec M x m q)

/-- For a finite action set the Hamiltonian is a finite minimum. -/
theorem fsm_ham_eq_inf' [Fintype V] [Nonempty V] (M : fsm_Model X V) (x : X) (m q : X → ℝ) :
    fsm_ham M x m q = Finset.univ.inf' Finset.univ_nonempty (fun v => fsm_lag M x m v q) := by
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := V))
    (fun v => fsm_lag M x m v q)
  rw [hv₀]
  exact fsm_ham_eq_lag M fun v => hv₀ ▸ Finset.inf'_le _ (Finset.mem_univ v)

/-- The running cost `∑_x p_x(t) f(x, m̄(t), v(t, x))` of the feedback `v` with state law `p`
against the flow `m̄`. -/
def fsm_runCost (M : fsm_Model X V) (mbar : ℝ → X → ℝ) (v : ℝ → X → V) (p : ℝ → X → ℝ)
    (t : ℝ) : ℝ :=
  ∑ x, p t x * M.f x (mbar t) (v t x)

/-- BFY, (2.5), p. 8 [level (a)]: finite-state form: the cost of the feedback `v` with state
law `p` against the flow `m̄`, `∫₀ᵀ ∑_x p_x f(x, m̄, v) dt + ∑_x p_x(T) h(x, m̄(T))`. -/
noncomputable def fsm_cost (M : fsm_Model X V) (T : ℝ) (mbar : ℝ → X → ℝ) (v : ℝ → X → V)
    (p : ℝ → X → ℝ) : ℝ :=
  (∫ t in (0)..T, fsm_runCost M mbar v p t) + ∑ x, p T x * M.h x (mbar T)

/-- BFY, (2.3), (3.4), pp. 7, 11 [level (a)]: finite-state form: `p` is the law of the state
under the feedback `v` against the flow `m̄`, started from `m₀`:
`ṗ = p A_v(t)`, `p(0) = m₀`, `p ≥ 0`. -/
def fsm_IsLaw (M : fsm_Model X V) (T : ℝ) (m₀ : X → ℝ) (mbar : ℝ → X → ℝ) (v : ℝ → X → V)
    (p : ℝ → X → ℝ) : Prop :=
  p 0 = m₀ ∧ fsm_IsSol (fsm_fpField (fsm_genPath M mbar v)) T p ∧
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ p t x

/-- For a feedback whose generator is continuous in time the law exists, is unique, and stays a
probability vector. -/
theorem fsm_law_exists (M : fsm_Model X V) {T : ℝ} (hT : 0 ≤ T) {m₀ : X → ℝ}
    (hm₀ : IsDistribution m₀) {mbar : ℝ → X → ℝ} {v : ℝ → X → V}
    (hc : ∀ x y, ContinuousOn (fun t => M.Q x (mbar t) (v t x) y) (Icc 0 T)) :
    ∃ p, fsm_IsLaw M T m₀ mbar v p ∧ ∀ t ∈ Icc 0 T, IsDistribution (p t) := by
  obtain ⟨p, hp0, hp⟩ := fsm_fp_exists hT hc m₀
  have hgen : ∀ t ∈ Icc 0 T, IsIntensity (fsm_genPath M mbar v t) := fun t _ =>
    fsm_gen_isIntensity M _ _
  have hd := fsm_fp_isDistribution hT hgen hc hp (by rw [hp0]; exact hm₀)
  exact ⟨p, ⟨hp0, hp, fun t ht => (hd t ht).nonneg⟩, hd⟩

/-- The law of a feedback with continuous generator is unique on `[0, T]`. -/
theorem fsm_law_unique (M : fsm_Model X V) {T : ℝ} {m₀ : X → ℝ} {mbar : ℝ → X → ℝ}
    {v : ℝ → X → V} (hc : ∀ x y, ContinuousOn (fun t => M.Q x (mbar t) (v t x) y) (Icc 0 T))
    {p p' : ℝ → X → ℝ} (hp : fsm_IsLaw M T m₀ mbar v p) (hp' : fsm_IsLaw M T m₀ mbar v p') :
    EqOn p p' (Icc 0 T) :=
  fsm_fp_unique hc hp.2.1 hp'.2.1 (hp.1.trans hp'.1.symm)

end BFY.FiniteStateMFG
