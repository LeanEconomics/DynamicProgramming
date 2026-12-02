import Mathlib.MeasureTheory.Integral.Bochner.Basic
import BFYLinearQuadratic.NPlayer
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The `N`-player game: empirical measures, Nash and ε-Nash (5.1)–(5.2)

Bensoussan, Frehse and Yam (2013), Section 5.1, pp. 31–32, at level (a).

Player `i` sees the others through the empirical measure
`m⁻ⁱ = (N − 1)⁻¹ Σ_{j ≠ i} δ_{xʲ}` of (5.1)–(5.2). We define it as a measure on any measurable
state space (`na_empOthers`), prove it is a probability measure for `N ≥ 2`
(`na_empOthers_isProb`) and that integrating against it averages over the others
(`na_integral_empOthers`). On a finite state space its mass function is the vector of the others'
frequencies (`na_emp`, `na_empOthers_singleton`), a probability vector (`na_emp_nonneg`,
`na_emp_sum`). The aggregate interactions `g(x, μ) = φ(x, ∫K dμ)` proposed on p. 39 evaluate at
the empirical measure to `φ(x, (N − 1)⁻¹ Σ_{j ≠ i} K(xʲ))` (`na_aggregate`); the linear–quadratic
drift of Chapter 6 is of this form with `K(y) = y` (`na_lq_aggregate`, from
`BFYLinearQuadratic.eq_6_61`).

Nash and ε-Nash equilibria among a class `C` of individual strategies, for costs that players
minimise, are `na_IsNash` and `na_IsEpsNash`; a `0`-Nash equilibrium is a Nash equilibrium
(`na_isEpsNash_zero_iff`) and ε-Nash is monotone in ε (`na_IsEpsNash.mono`).
-/

namespace BFY.NashApproximation

open MeasureTheory

variable {E : Type*} [MeasurableSpace E] {N : ℕ}

/-- BFY, (5.1), p. 31 [level (a)]: the empirical measure of the other players,
`m⁻ⁱ = (N − 1)⁻¹ Σ_{j ≠ i} δ_{xʲ}`. -/
noncomputable def na_empOthers (x : Fin N → E) (i : Fin N) : Measure E :=
  ((N : ℝ) - 1)⁻¹.toNNReal • ∑ j ∈ Finset.univ.erase i, Measure.dirac (x j)

/-- BFY, (5.1), p. 31 [level (a)]: for `N ≥ 2` the empirical measure of the others is a
probability ("which is a probability on `ℝⁿ`"). -/
theorem na_empOthers_isProb (hN : 2 ≤ N) (x : Fin N → E) (i : Fin N) :
    IsProbabilityMeasure (na_empOthers x i) := by
  constructor
  have hc : (Finset.univ.erase i).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hk : ((N : ℝ) - 1) = ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hk0 : (N - 1 : ℕ) ≠ 0 := by omega
  simp only [na_empOthers, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    measure_univ, Finset.sum_const, hc, nsmul_eq_mul, mul_one, hk]
  rw [ENNReal.smul_def, smul_eq_mul]
  change ENNReal.ofReal _ * _ = 1
  have hk1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
  rw [ENNReal.ofReal_inv_of_pos hk1, ENNReal.ofReal_natCast]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hk0) (ENNReal.natCast_ne_top _)

/-- BFY, (5.1)–(5.2), pp. 31–32 [level (a)]: integrating against the empirical measure of the
others averages over them: `∫ φ dm⁻ⁱ = (N − 1)⁻¹ Σ_{j ≠ i} φ(xʲ)`. -/
theorem na_integral_empOthers [MeasurableSingletonClass E] (hN : 2 ≤ N) (x : Fin N → E)
    (i : Fin N) (φ : E → ℝ) :
    ∫ y, φ y ∂(na_empOthers x i) = ((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, φ (x j) := by
  have hN1 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact inv_nonneg.2 (by linarith)
  rw [na_empOthers, integral_smul_nnreal_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, NNReal.smul_def, Real.coe_toNNReal _ hN1, smul_eq_mul]
  · exact fun j _ => integrable_dirac enorm_lt_top

/-- BFY, (5.1), p. 31 [level (a)]: **the aggregate interaction of p. 39 at the empirical
measure.** If `g(x, μ) = φ(x, ∫K dμ)`, then `g(xⁱ, m⁻ⁱ) = φ(xⁱ, (N − 1)⁻¹ Σ_{j ≠ i} K(xʲ))`. -/
theorem na_aggregate [MeasurableSingletonClass E] {X : Type*} (hN : 2 ≤ N) (φ : X → ℝ → ℝ)
    (K : E → ℝ) (x : Fin N → E) (i : Fin N) (z : X) :
    φ z (∫ y, K y ∂(na_empOthers x i)) =
      φ z (((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, K (x j)) := by
  rw [na_integral_empOthers hN]

/-- BFY, (5.1), p. 31, with (6.59), p. 57 [level (a)]: **the linear–quadratic game has an
aggregate interaction.** The first moment of the empirical measure of the others (in `ℝⁿ`, as in
`BFYLinearQuadratic.eq_6_61`) is the mean of the others, so the drift `Axⁱ + Bvⁱ + Ā m̄⁻ⁱ` is
`g(xⁱ, ∫ y dm⁻ⁱ, vⁱ)` with `K(y) = y`. -/
theorem na_lq_aggregate {ι κ : Type*} [Fintype ι] [Fintype κ] (hN : 2 ≤ N)
    (A Abar : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (x : Fin N → ι → ℝ) (v : Fin N → κ → ℝ)
    (i : Fin N) :
    BFY.LinearQuadratic.lq_np_drift A Abar B x v i =
      BFY.LinearQuadratic.lq_g A Abar B (x i)
        (∫ y, y ∂(((N : ℝ) - 1)⁻¹.toNNReal • ∑ j ∈ Finset.univ.erase i, Measure.dirac (x j)))
        (v i) := by
  have h := BFY.LinearQuadratic.eq_6_61 hN A Abar 0 0 0 0 0 0 B 0 x v i
  rw [h.1, h.2.1]

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- BFY, (5.1), p. 31 [level (a)]: on a finite state space, the empirical frequencies of the
others, `m⁻ⁱ(s) = (N − 1)⁻¹ #{j ≠ i : xʲ = s}`. -/
noncomputable def na_emp (x : Fin N → S) (i : Fin N) (s : S) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, if x j = s then 1 else 0

omit [Fintype S] in
/-- BFY, (5.1), p. 31 [level (a)]: on a finite state space the empirical measure of the others
has mass function `na_emp`. -/
theorem na_empOthers_singleton [MeasurableSpace S] [MeasurableSingletonClass S] (hN : 2 ≤ N)
    (x : Fin N → S) (i : Fin N) (s : S) :
    (na_empOthers x i {s}).toReal = na_emp x i s := by
  have hN1 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact inv_nonneg.2 (by linarith)
  have hfin : ∀ j ∈ Finset.univ.erase i, Measure.dirac (x j) {s} ≠ ⊤ := fun j _ =>
    measure_ne_top _ _
  simp only [na_empOthers, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    Real.coe_toNNReal _ hN1, na_emp]
  rw [ENNReal.toReal_sum hfin]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.dirac_apply' _ (measurableSet_singleton s)]
  by_cases h : x j = s
  · simp [h]
  · simp [h]

omit [Fintype S] in
/-- BFY, (5.1), p. 31 [level (a)]: the frequencies of the others are nonnegative. -/
theorem na_emp_nonneg (hN : 2 ≤ N) (x : Fin N → S) (i : Fin N) (s : S) : 0 ≤ na_emp x i s := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine mul_nonneg (inv_nonneg.2 (by linarith)) (Finset.sum_nonneg fun j _ => ?_)
  split_ifs <;> norm_num

/-- BFY, (5.1), p. 31 [level (a)]: the frequencies of the others sum to one for `N ≥ 2`. -/
theorem na_emp_sum (hN : 2 ≤ N) (x : Fin N → S) (i : Fin N) : ∑ s, na_emp x i s = 1 := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hc : (Finset.univ.erase i).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  simp only [na_emp, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, hc, nsmul_eq_mul,
    mul_one]
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  exact inv_mul_cancel₀ (by linarith)

variable {A : Type*}

/-- BFY, §5.1–5.3, pp. 31–35 [level (a)]: a **Nash equilibrium among the strategies in `C`**:
no player `i` lowers his or her cost `J a i` by a unilateral deviation `b ∈ C`. -/
def na_IsNash (J : (Fin N → A) → Fin N → ℝ) (C : Set A) (a : Fin N → A) : Prop :=
  ∀ i, ∀ b ∈ C, J a i ≤ J (Function.update a i b) i

/-- BFY, §5.4, p. 42 [level (a)]: an **ε-Nash equilibrium among the strategies in `C`**: no
unilateral deviation in `C` lowers a player's cost by more than `ε`. -/
def na_IsEpsNash (J : (Fin N → A) → Fin N → ℝ) (C : Set A) (ε : ℝ) (a : Fin N → A) : Prop :=
  ∀ i, ∀ b ∈ C, J a i ≤ J (Function.update a i b) i + ε

/-- BFY, §5.4, p. 42 [level (a)]: a `0`-Nash equilibrium is a Nash equilibrium. -/
theorem na_isEpsNash_zero_iff (J : (Fin N → A) → Fin N → ℝ) (C : Set A) (a : Fin N → A) :
    na_IsEpsNash J C 0 a ↔ na_IsNash J C a := by
  simp only [na_IsEpsNash, na_IsNash, add_zero]

/-- BFY, §5.4, p. 42 [level (a)]: ε-Nash is monotone in ε. -/
theorem na_IsEpsNash.mono {J : (Fin N → A) → Fin N → ℝ} {C : Set A} {ε ε' : ℝ}
    {a : Fin N → A} (h : na_IsEpsNash J C ε a) (hε : ε ≤ ε') : na_IsEpsNash J C ε' a :=
  fun i b hb => (h i b hb).trans (by linarith)

end BFY.NashApproximation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The linear system (5.3)–(5.4) and independent trajectories (5.5)–(5.10)

Bensoussan, Frehse and Yam (2013), Sections 5.2–5.3, pp. 32–33, at level (a) in a finite-state,
discrete-time setting (departure: the book's diffusions on `ℝⁿ` with time `t ∈ [0, T]` are
replaced by Markov chains on a finite set `S` with periods `t = 0, …, T`; the operator
`−∂/∂t + A − g·D` becomes `Φ_t − P Φ_{t+1}`).

Each of `N` players has a state in `S`; player `j` uses a **local feedback** `σ j t : S → V`. The
transition probability of a player at `x` facing the empirical frequencies `m` of the others and
using `v` is `P x m v y`; the players move independently given the current profile, so the joint
chain on `S^N` has kernel `∏ⱼ P(xʲ, m⁻ʲ, σʲ(xʲ), yʲ)` (`na_jointKernel`), law `na_jointLaw`
(initial law `∏ⱼ m₀(xʲ)`: i.i.d. initial states) and player `i`'s cost (5.2) is `na_cost`.

* (5.3)–(5.4): if `Φⁱ` solves the backward linear system `Φ_t = f + KΦ_{t+1}`, `Φ_T = h`, then
  `Jⁱ = Σ_x Φⁱ_0(x) ∏ⱼ m₀(xʲ)` (`eq_5_4`); a solution exists (`na_Phi`, `na_Phi_spec`). The
  duality behind it is `na_duality`.
* (5.5)–(5.6): when the transition does not depend on the others (`g = g(x, v)`), the joint law is
  the product of the individual laws `mʲ_t`, which solve the individual forward equations
  (`na_marg`, `eq_5_6`): the trajectories are independent ("product of independent chains").
* (5.7)–(5.10): `Ψⁱ_t(s)`, `Φⁱ_t` integrated against the others' laws (`na_Psi`), solves the
  single-agent backward equation (5.8) (`eq_5_8`, `eq_5_8_terminal`), integrates to the joint
  expectation (5.9) (`eq_5_9`), and gives `Jⁱ = Σ_s Ψⁱ_0(s) m₀(s)` (`eq_5_10`).

The finite-product Fubini step is `Finset.prod_univ_sum` (`na_sum_wt_mul_prod`).
-/

namespace BFY.NashApproximation

variable {S V : Type*} [Fintype S] [DecidableEq S] {N : ℕ}

/-- BFY, (5.3), p. 32 [level (a)]: the transition kernel of the joint chain on `S^N` under the
local feedback profile `σ`: `∏ⱼ P(xʲ, m⁻ʲ, σʲ_t(xʲ), yʲ)`. -/
noncomputable def na_jointKernel (P : S → (S → ℝ) → V → S → ℝ) (σ : Fin N → ℕ → S → V) (t : ℕ)
    (x y : Fin N → S) : ℝ :=
  ∏ j, P (x j) (na_emp x j) (σ j t (x j)) (y j)

/-- BFY, (5.1), p. 31 [level (a)]: the law of the joint chain: i.i.d. initial states with law
`m₀`, then the forward (Kolmogorov) recursion with `na_jointKernel`. -/
noncomputable def na_jointLaw (P : S → (S → ℝ) → V → S → ℝ) (σ : Fin N → ℕ → S → V)
    (m₀ : S → ℝ) : ℕ → (Fin N → S) → ℝ
  | 0 => fun x => ∏ j, m₀ (x j)
  | t + 1 => fun y => ∑ x, na_jointLaw P σ m₀ t x * na_jointKernel P σ t x y

/-- BFY, (5.2), p. 32 [level (a)]: player `i`'s expected cost
`E[Σ_{t<T} f(xⁱ_t, m⁻ⁱ_t, σⁱ_t(xⁱ_t)) + h(xⁱ_T, m⁻ⁱ_T)]`. -/
noncomputable def na_cost (P : S → (S → ℝ) → V → S → ℝ) (f : S → (S → ℝ) → V → ℝ)
    (h : S → (S → ℝ) → ℝ) (σ : Fin N → ℕ → S → V) (m₀ : S → ℝ) (T : ℕ) (i : Fin N) : ℝ :=
  ∑ t ∈ Finset.range T, ∑ x, na_jointLaw P σ m₀ t x * f (x i) (na_emp x i) (σ i t (x i)) +
    ∑ x, na_jointLaw P σ m₀ T x * h (x i) (na_emp x i)

/-- BFY, (5.3)–(5.4), p. 32 [level (a)]: **the duality between the forward law and a backward
linear system.** If `μ_{t+1} = μ_t K_t` and `Φ_t = c_t + K_t Φ_{t+1}` for `t < T`, then
`⟨μ_0, Φ_0⟩ = Σ_{t<T} ⟨μ_t, c_t⟩ + ⟨μ_T, Φ_T⟩`. -/
theorem na_duality {X : Type*} [Fintype X] (μ : ℕ → X → ℝ) (K : ℕ → X → X → ℝ)
    (c Φ : ℕ → X → ℝ) (hμ : ∀ t, μ (t + 1) = fun y => ∑ x, μ t x * K t x y) (T : ℕ)
    (hΦ : ∀ t < T, Φ t = fun x => c t x + ∑ y, K t x y * Φ (t + 1) y) :
    ∑ x, μ 0 x * Φ 0 x =
      ∑ t ∈ Finset.range T, ∑ x, μ t x * c t x + ∑ x, μ T x * Φ T x := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [ih fun t ht => hΦ t (by omega), Finset.sum_range_succ, add_assoc]
    congr 1
    rw [hΦ T (by omega), hμ T]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

/-- BFY, (5.3), p. 32 [level (a)]: the solution of the backward linear system, by recursion on the
number `k` of remaining periods from time `t`. -/
noncomputable def na_PhiAux (P : S → (S → ℝ) → V → S → ℝ) (f : S → (S → ℝ) → V → ℝ)
    (h : S → (S → ℝ) → ℝ) (σ : Fin N → ℕ → S → V) (i : Fin N) : ℕ → ℕ → (Fin N → S) → ℝ
  | 0, _ => fun x => h (x i) (na_emp x i)
  | k + 1, t => fun x => f (x i) (na_emp x i) (σ i t (x i)) +
      ∑ y, na_jointKernel P σ t x y * na_PhiAux P f h σ i k (t + 1) y

/-- BFY, (5.3), p. 32 [level (a)]: `Φⁱ(x, t; v(·))`, the solution of (5.3). -/
noncomputable def na_Phi (P : S → (S → ℝ) → V → S → ℝ) (f : S → (S → ℝ) → V → ℝ)
    (h : S → (S → ℝ) → ℝ) (σ : Fin N → ℕ → S → V) (i : Fin N) (T t : ℕ) : (Fin N → S) → ℝ :=
  na_PhiAux P f h σ i (T - t) t

/-- BFY, (5.3), p. 32 [level (a)]: `na_Phi` solves (5.3): the terminal condition
`Φⁱ_T(x) = h(xⁱ, m⁻ⁱ)` and the backward equation `Φⁱ_t = f(xⁱ, m⁻ⁱ, σⁱ_t(xⁱ)) + KΦⁱ_{t+1}`. -/
theorem na_Phi_spec (P : S → (S → ℝ) → V → S → ℝ) (f : S → (S → ℝ) → V → ℝ)
    (h : S → (S → ℝ) → ℝ) (σ : Fin N → ℕ → S → V) (i : Fin N) (T : ℕ) :
    na_Phi P f h σ i T T = (fun x => h (x i) (na_emp x i)) ∧
      ∀ t < T, na_Phi P f h σ i T t = fun x => f (x i) (na_emp x i) (σ i t (x i)) +
        ∑ y, na_jointKernel P σ t x y * na_Phi P f h σ i T (t + 1) y := by
  refine ⟨by simp [na_Phi, na_PhiAux], fun t ht => ?_⟩
  have e : T - t = (T - (t + 1)) + 1 := by omega
  simp only [na_Phi, e, na_PhiAux]

/-- BFY, (5.4), p. 32 [level (a)]: **the cost is the backward solution integrated against the
initial product law**: if `Φ` solves (5.3), then `Jⁱ(v(·)) = Σ_x Φⁱ_0(x) ∏ⱼ m₀(xʲ)`. -/
theorem eq_5_4 (P : S → (S → ℝ) → V → S → ℝ) (f : S → (S → ℝ) → V → ℝ)
    (h : S → (S → ℝ) → ℝ) (σ : Fin N → ℕ → S → V) (m₀ : S → ℝ) (T : ℕ) (i : Fin N)
    (Φ : ℕ → (Fin N → S) → ℝ) (hT : Φ T = fun x => h (x i) (na_emp x i))
    (hΦ : ∀ t < T, Φ t = fun x => f (x i) (na_emp x i) (σ i t (x i)) +
      ∑ y, na_jointKernel P σ t x y * Φ (t + 1) y) :
    na_cost P f h σ m₀ T i = ∑ x, Φ 0 x * ∏ j, m₀ (x j) := by
  have hd := na_duality (na_jointLaw P σ m₀) (na_jointKernel P σ)
    (fun t x => f (x i) (na_emp x i) (σ i t (x i))) Φ (fun t => rfl) T hΦ
  rw [hT] at hd
  rw [na_cost, ← hd]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- The product weight `∏ⱼ wⱼ(xʲ)` of a family of vectors. -/
def na_wt (w : Fin N → S → ℝ) (x : Fin N → S) : ℝ := ∏ j, w j (x j)

omit [DecidableEq S] in
/-- BFY, (5.7)–(5.8), p. 33 [level (a)]: **Fubini on a finite product** (product of independent
chains): `Σ_x ∏ⱼ wⱼ(xʲ) Qⱼ(xʲ, yʲ) = ∏ⱼ (wⱼQⱼ)(yʲ)`. -/
theorem na_sum_wt_mul_prod (w : Fin N → S → ℝ) (Q : Fin N → S → S → ℝ) (y : Fin N → S) :
    ∑ x, na_wt w x * ∏ j, Q j (x j) (y j) = na_wt (fun j s' => ∑ s, w j s * Q j s s') y := by
  simp only [na_wt, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  simp [Fintype.piFinset_univ]

omit [Fintype S] [DecidableEq S] in
/-- BFY, (5.7), p. 33 [level (a)]: the product weight is affine in the `i`-th vector:
`∏ⱼ (wⱼ with wⁱ := b)(xʲ) = b(xⁱ) ∏_{j ≠ i} wⱼ(xʲ)`. -/
theorem na_wt_update (w : Fin N → S → ℝ) (i : Fin N) (b : S → ℝ) (x : Fin N → S) :
    na_wt (Function.update w i b) x = b (x i) * ∏ j ∈ Finset.univ.erase i, w j (x j) := by
  rw [na_wt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- BFY, (5.7)–(5.9), p. 33 [level (a)]: **multilinearity in the `i`-th slot**:
`Σ_s a(s) ∏ⱼ(wⱼ with wⁱ := δ_s)(xʲ) = ∏ⱼ(wⱼ with wⁱ := a)(xʲ)`. -/
theorem na_sum_wt_delta (w : Fin N → S → ℝ) (i : Fin N) (a : S → ℝ) (x : Fin N → S) :
    ∑ s, a s * na_wt (Function.update w i fun s' => if s' = s then 1 else 0) x =
      na_wt (Function.update w i a) x := by
  simp only [na_wt_update, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- BFY, (5.6), p. 33 [level (a)]: the law `mʲ_t` of player `j` when the transition does not
depend on the others: `m_0 = m₀`, `m_{t+1}(s') = Σ_s m_t(s) Q(s, σʲ_t(s), s')`. -/
noncomputable def na_marg (Q : S → V → S → ℝ) (σ : Fin N → ℕ → S → V) (m₀ : S → ℝ)
    (j : Fin N) : ℕ → S → ℝ
  | 0 => m₀
  | t + 1 => fun s' => ∑ s, na_marg Q σ m₀ j t s * Q s (σ j t s) s'

/-- BFY, (5.5)–(5.6), p. 33 [level (a)]: **independent trajectories.** If the transition does not
depend on the others (`g = g(x, v)`), the joint law is the product of the individual laws (5.6):
`μ_t(x) = ∏ⱼ mʲ_t(xʲ)`. -/
theorem eq_5_6 (Q : S → V → S → ℝ) (σ : Fin N → ℕ → S → V) (m₀ : S → ℝ) (t : ℕ) :
    na_jointLaw (fun x _ v => Q x v) σ m₀ t = na_wt (fun j => na_marg Q σ m₀ j t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext y
    simp only [na_jointLaw, ih, na_jointKernel]
    exact na_sum_wt_mul_prod _ (fun j a b => Q a (σ j t a) b) y

/-- BFY, (5.7), p. 33 [level (a)]: `Ψⁱ_t(s) = Σ_x Φ_t(x) δ_s(xⁱ) ∏_{j ≠ i} mʲ_t(xʲ)`, the
function `Φ` integrated against the others' laws. -/
noncomputable def na_Psi (Q : S → V → S → ℝ) (σ : Fin N → ℕ → S → V) (m₀ : S → ℝ) (i : Fin N)
    (Φ : ℕ → (Fin N → S) → ℝ) (t : ℕ) (s : S) : ℝ :=
  ∑ x, Φ t x * na_wt (Function.update (fun j => na_marg Q σ m₀ j t) i
    fun s' => if s' = s then 1 else 0) x

/-- BFY, (5.9), p. 33 [level (a)]: `Σ_s Ψⁱ_t(s) mⁱ_t(s) = Σ_x Φ_t(x) ∏ⱼ mʲ_t(xʲ)`. -/
theorem eq_5_9 (Q : S → V → S → ℝ) (σ : Fin N → ℕ → S → V) (m₀ : S → ℝ) (i : Fin N)
    (Φ : ℕ → (Fin N → S) → ℝ) (t : ℕ) :
    ∑ s, na_Psi Q σ m₀ i Φ t s * na_marg Q σ m₀ i t s =
      ∑ x, Φ t x * na_wt (fun j => na_marg Q σ m₀ j t) x := by
  simp only [na_Psi, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := na_sum_wt_delta (fun j => na_marg Q σ m₀ j t) i (na_marg Q σ m₀ i t) x
  rw [Function.update_eq_self] at h
  rw [← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- BFY, (5.10), p. 33 [level (a)]: **the cost through the single-agent function**: if `Φ` solves
(5.3) with a transition independent of the others, then `Jⁱ(v(·)) = Σ_s Ψⁱ_0(s) m₀(s)`. -/
theorem eq_5_10 (Q : S → V → S → ℝ) (f : S → (S → ℝ) → V → ℝ) (h : S → (S → ℝ) → ℝ)
    (σ : Fin N → ℕ → S → V) (m₀ : S → ℝ) (T : ℕ) (i : Fin N) (Φ : ℕ → (Fin N → S) → ℝ)
    (hT : Φ T = fun x => h (x i) (na_emp x i))
    (hΦ : ∀ t < T, Φ t = fun x => f (x i) (na_emp x i) (σ i t (x i)) +
      ∑ y, na_jointKernel (fun x _ v => Q x v) σ t x y * Φ (t + 1) y) :
    na_cost (fun x _ v => Q x v) f h σ m₀ T i = ∑ s, na_Psi Q σ m₀ i Φ 0 s * m₀ s := by
  rw [eq_5_4 _ f h σ m₀ T i Φ hT hΦ]
  have h9 := eq_5_9 Q σ m₀ i Φ 0
  exact h9.symm

/-- BFY, (5.8), p. 33 [level (a)]: **the single-agent backward equation.** If `Φ` solves (5.3)
with a transition independent of the others, then for `t < T`
`Ψⁱ_t(s) = F_t(s) + Σ_{s'} Q(s, σⁱ_t(s), s') Ψⁱ_{t+1}(s')`, where
`F_t(s) = Σ_x f(xⁱ, m⁻ⁱ, σⁱ_t(xⁱ)) δ_s(xⁱ) ∏_{j ≠ i} mʲ_t(xʲ)` is the running cost averaged over
the others' laws. -/
theorem eq_5_8 (Q : S → V → S → ℝ) (f : S → (S → ℝ) → V → ℝ) (σ : Fin N → ℕ → S → V)
    (m₀ : S → ℝ) (T : ℕ) (i : Fin N) (Φ : ℕ → (Fin N → S) → ℝ)
    (hΦ : ∀ t < T, Φ t = fun x => f (x i) (na_emp x i) (σ i t (x i)) +
      ∑ y, na_jointKernel (fun x _ v => Q x v) σ t x y * Φ (t + 1) y) (t : ℕ) (ht : t < T)
    (s : S) :
    na_Psi Q σ m₀ i Φ t s =
      na_Psi Q σ m₀ i (fun _ x => f (x i) (na_emp x i) (σ i t (x i))) t s +
        ∑ s', Q s (σ i t s) s' * na_Psi Q σ m₀ i Φ (t + 1) s' := by
  set w : Fin N → S → ℝ := Function.update (fun j => na_marg Q σ m₀ j t) i
    fun s' => if s' = s then 1 else 0 with hw
  have key : ∀ y, ∑ x, na_wt w x * na_jointKernel (fun x _ v => Q x v) σ t x y =
      ∑ s', Q s (σ i t s) s' * na_wt (Function.update (fun j => na_marg Q σ m₀ j (t + 1)) i
        fun s'' => if s'' = s' then 1 else 0) y := by
    intro y
    simp only [na_jointKernel]
    rw [show ∑ x, na_wt w x * ∏ j, Q (x j) (σ j t (x j)) (y j) =
      na_wt (fun j s' => ∑ s, w j s * Q s (σ j t s) s') y from
      na_sum_wt_mul_prod w (fun j a b => Q a (σ j t a) b) y, na_sum_wt_delta]
    congr 1
    funext j s'
    by_cases hj : j = i
    · subst hj
      simp only [hw, Function.update_self, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    · simp only [hw, Function.update_of_ne hj]
      rfl
  simp only [na_Psi]
  rw [hΦ t ht]
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  calc ∑ x, ∑ y, na_jointKernel (fun x _ v => Q x v) σ t x y * Φ (t + 1) y * na_wt w x
      = ∑ y, Φ (t + 1) y * ∑ x, na_wt w x * na_jointKernel (fun x _ v => Q x v) σ t x y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by
        simp only [key, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun y _ => by ring

/-- BFY, (5.8), p. 33 [level (a)]: the terminal condition of (5.8):
`Ψⁱ_T(s) = Σ_x h(xⁱ, m⁻ⁱ) δ_s(xⁱ) ∏_{j ≠ i} mʲ_T(xʲ)`. -/
theorem eq_5_8_terminal (Q : S → V → S → ℝ) (h : S → (S → ℝ) → ℝ) (σ : Fin N → ℕ → S → V)
    (m₀ : S → ℝ) (T : ℕ) (i : Fin N) (Φ : ℕ → (Fin N → S) → ℝ)
    (hT : Φ T = fun x => h (x i) (na_emp x i)) (s : S) :
    na_Psi Q σ m₀ i Φ T s = na_Psi Q σ m₀ i (fun _ x => h (x i) (na_emp x i)) T s := by
  simp only [na_Psi, hT]

end BFY.NashApproximation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Symmetric Nash equilibrium among local feedbacks (5.11)–(5.19)

Bensoussan, Frehse and Yam (2013), Section 5.3, pp. 33–35, at level (a) in the finite-state,
discrete-time setting of `BFYNashApproximation.Independent` (players `Fin (n + 1)`, so each player
has `n = N − 1` others).

* The averaged data (5.14), (5.16), (5.23):
  `f_N(s, m, v) = Σ_y f(s, (N−1)⁻¹Σ_k δ_{yᵏ}, v) ∏_k m(yᵏ)` (`na_fN`), `h_N` (`na_hN`), with
  the empirical vector of a sample (`na_empVec`); for a separable cost (5.20)
  `f_N = f_{0N} + f(x, v)` (`eq_5_21`); the discrete
  Hamiltonian `H_N(s, m, u) = min_v [f_N(s, m, v) + Σ_{s'} Q(s, v, s') u(s')]` (`na_hamN`).
* Integrating against the others' common law `m` turns player `i`'s data into the averaged data:
  the empirical frequencies of the others at `insertNth i s y` are those of `y` (`na_emp_insertNth`)
  and the product weight reindexes (`na_sum_wt_const_update`).
* The `N`-MFG system (5.17), (5.18), corrected (`m_N` in the terminal condition, the feedback at
  the current `m_N(t)`), is `na_IsNMFG`; its HJB part is `u = H_N` with `v̂_N` a minimiser
  (`eq_5_17`).
* **Theorem (5.19)** (`eq_5_19`, `na_isNash_of_isNMFG`): if `(u_N, m_N, v̂_N)` solves the `N`-MFG
  system, then all players using the common local feedback `v̂_N` is a Nash equilibrium among local
  feedbacks, with cost `Σ_s u_N(s, 0) m₀(s)` for every player. The best response of player `i` to
  the others' product law is a single-agent dynamic programme (5.11)–(5.13).
* Non-vacuity: the system has a solution whenever the transition is not controlled (the cost may
  still depend on the others) (`na_nmfg_exists_uncontrolled`).
* HJB stability, the finite-state step towards (5.24) → (5.25): two Bellman recursions whose
  running costs differ by at most `δ` and terminal values by at most `δ_T` have values within
  `(T − t)δ + δ_T` (`na_hjb_stability`).
-/

namespace BFY.NashApproximation

variable {S V : Type*} [Fintype S] [DecidableEq S]

/-- BFY, (5.14), p. 34 [level (a)]: the empirical vector of a sample `y` of size `n`,
`(n)⁻¹ Σ_k δ_{yᵏ}`. -/
noncomputable def na_empVec {n : ℕ} (y : Fin n → S) (s : S) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k, if y k = s then 1 else 0

/-- BFY, (5.14) and (5.23), pp. 34–35 [level (a)]: the running cost averaged over `n = N − 1`
i.i.d. others with law `m`: `f_N(s, m, v) = Σ_y f(s, empVec y, v) ∏_k m(yᵏ)`. -/
noncomputable def na_fN (f : S → (S → ℝ) → V → ℝ) (n : ℕ) (s : S) (m : S → ℝ) (v : V) : ℝ :=
  ∑ y : Fin n → S, f s (na_empVec y) v * ∏ k, m (y k)

/-- BFY, (5.16), p. 34 [level (a)]: the terminal cost averaged over the others,
`h_N(s, m) = Σ_y h(s, empVec y) ∏_k m(yᵏ)`. -/
noncomputable def na_hN (h : S → (S → ℝ) → ℝ) (n : ℕ) (s : S) (m : S → ℝ) : ℝ :=
  ∑ y : Fin n → S, h s (na_empVec y) * ∏ k, m (y k)

/-- BFY, (5.14), p. 34 [level (a)]: the discrete-time Hamiltonian
`H_N(s, m, u) = min_v [f_N(s, m, v) + Σ_{s'} Q(s, v, s') u(s')]` (the term `q·g(x, v)` becomes the
expected continuation value). -/
noncomputable def na_hamN [Fintype V] [Nonempty V] (Q : S → V → S → ℝ) (f : S → (S → ℝ) → V → ℝ)
    (n : ℕ) (s : S) (m : S → ℝ) (u : S → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun v => na_fN f n s m v + ∑ s', Q s v s' * u s'

/-- BFY, (5.20)–(5.23), p. 35 [level (a)]: **the separable case**: if
`f(s, μ, v) = f₀(s, μ) + g(s, v)` and `m` is a probability vector, then
`f_N(s, m, v) = f_{0N}(s, m) + g(s, v)`, so `H_N(s, m, q) = f_{0N}(s, m) + H(s, q)` (5.21). -/
theorem eq_5_21 (f₀ : S → (S → ℝ) → ℝ) (g : S → V → ℝ) (n : ℕ) (s : S) (m : S → ℝ)
    (hm1 : ∑ s, m s = 1) (v : V) :
    na_fN (fun s μ v => f₀ s μ + g s v) n s m v = na_fN (fun s μ (_ : V) => f₀ s μ) n s m v +
      g s v := by
  have hp : ∑ y : Fin n → S, ∏ k, m (y k) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) s => m s), hm1, Finset.prod_const_one]
  simp only [na_fN, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hp, mul_one]

/-- BFY, (5.11)–(5.13), p. 34 [level (a)]: a product over the others is a product over
`Fin n` through `succAbove`. -/
theorem na_prod_erase_succAbove {n : ℕ} (g : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ∏ j ∈ Finset.univ.erase i, g j = ∏ k, g (i.succAbove k) := by
  rw [← Finset.compl_singleton, ← Fin.image_succAbove_univ,
    Finset.prod_image fun a _ b _ hab => Fin.succAbove_right_injective hab]

/-- BFY, (5.11)–(5.13), p. 34 [level (a)]: a sum over the others is a sum over `Fin n` through
`succAbove`. -/
theorem na_sum_erase_succAbove {n : ℕ} (g : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ∑ j ∈ Finset.univ.erase i, g j = ∑ k, g (i.succAbove k) := by
  rw [← Finset.compl_singleton, ← Fin.image_succAbove_univ,
    Finset.sum_image fun a _ b _ hab => Fin.succAbove_right_injective hab]

omit [Fintype S] in
/-- BFY, (5.12)–(5.14), p. 34 [level (a)]: the empirical frequencies of the others of player `i`
in the profile `insertNth i s y` are the empirical vector of `y`. -/
theorem na_emp_insertNth {n : ℕ} (i : Fin (n + 1)) (s : S) (y : Fin n → S) :
    na_emp (Fin.insertNth (α := fun _ => S) i s y) i = na_empVec y := by
  funext s'
  rw [na_emp, na_empVec, na_sum_erase_succAbove]
  simp only [Fin.insertNth_apply_succAbove]
  congr 1
  push_cast
  ring

/-- BFY, (5.12)–(5.16), p. 34 [level (a)]: **integrating out the others with a common law.**
`Σ_x G(x) δ_s(xⁱ) ∏_{j ≠ i} m(xʲ) = Σ_y G(insertNth i s y) ∏_k m(yᵏ)`. -/
theorem na_sum_wt_const_update {n : ℕ} (G : (Fin (n + 1) → S) → ℝ) (i : Fin (n + 1)) (s : S)
    (m : S → ℝ) :
    ∑ x, G x * na_wt (Function.update (fun _ => m) i fun s' => if s' = s then 1 else 0) x =
      ∑ y : Fin n → S, G (Fin.insertNth (α := fun _ => S) i s y) * ∏ k, m (y k) := by
  simp only [na_wt_update]
  rw [← (Fin.insertNthEquiv (fun _ => S) i).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same]
  rw [Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [na_prod_erase_succAbove]
    simp only [Fin.insertNth_apply_succAbove, ite_true, one_mul]
  · intro b _ hb
    simp [hb]
  · simp

variable (Q : S → V → S → ℝ) (f : S → (S → ℝ) → V → ℝ) (h : S → (S → ℝ) → ℝ) (n T : ℕ)
    (m₀ : S → ℝ) (u mN : ℕ → S → ℝ) (vhat : ℕ → S → V) in
/-- BFY, (5.17)–(5.18), p. 34, corrected [level (a)]: **the `N`-MFG system** in discrete time:
`u_N(T) = h_N(·, m_N(T))`; `u_N(t, s) = f_N(s, m_N(t), v̂_N) + Σ Q(s, v̂_N, ·) u_N(t + 1)` with
`v̂_N(t, s)` minimising (so `u_N = H_N`, `eq_5_17`); `m_N(0) = m₀` and
`m_N(t + 1) = m_N(t) Q(·, v̂_N(t, ·), ·)`. -/
structure na_IsNMFG : Prop where
  term : ∀ s, u T s = na_hN h n s (mN T)
  hjb : ∀ t < T, ∀ s, u t s = na_fN f n s (mN t) (vhat t s) + ∑ s', Q s (vhat t s) s' * u (t + 1) s'
  min : ∀ t < T, ∀ s v, u t s ≤ na_fN f n s (mN t) v + ∑ s', Q s v s' * u (t + 1) s'
  init : mN 0 = m₀
  fp : ∀ t, mN (t + 1) = fun s' => ∑ s, mN t s * Q s (vhat t s) s'

/-- BFY, (5.14)–(5.18), p. 34 [level (a)]: the HJB part of the `N`-MFG system is
`u_N(t, s) = H_N(s, m_N(t), u_N(t + 1))`, and `v̂_N(t, s)` attains the minimum (5.15), (5.18). -/
theorem eq_5_17 [Fintype V] [Nonempty V] {Q : S → V → S → ℝ} {f : S → (S → ℝ) → V → ℝ}
    {h : S → (S → ℝ) → ℝ} {n T : ℕ} {m₀ : S → ℝ} {u mN : ℕ → S → ℝ} {vhat : ℕ → S → V}
    (H : na_IsNMFG Q f h n T m₀ u mN vhat) (t : ℕ) (ht : t < T) (s : S) :
    u t s = na_hamN Q f n s (mN t) (u (t + 1)) ∧
      na_hamN Q f n s (mN t) (u (t + 1)) =
        na_fN f n s (mN t) (vhat t s) + ∑ s', Q s (vhat t s) s' * u (t + 1) s' := by
  have h1 : u t s ≤ na_hamN Q f n s (mN t) (u (t + 1)) :=
    Finset.le_inf' _ _ fun v _ => H.min t ht s v
  have h2 : na_hamN Q f n s (mN t) (u (t + 1)) ≤ u t s := by
    rw [H.hjb t ht s]
    exact Finset.inf'_le _ (Finset.mem_univ (vhat t s))
  refine ⟨le_antisymm h1 h2, ?_⟩
  rw [← H.hjb t ht s]
  exact le_antisymm h2 h1

/-- BFY, (5.11)–(5.13), p. 34 [level (a)]: **the deviator's single-agent equation.** If the
others use `v̂_N` and `m_N` is their law, then player `i`'s `Ψⁱ` for any local feedback `τ` solves
`Ψ_T = h_N(·, m_N(T))` and `Ψ_t(s) = f_N(s, m_N(t), τ_t(s)) + Σ Q(s, τ_t(s), ·) Ψ_{t+1}`. -/
theorem na_Psi_deviation {n : ℕ} (Q : S → V → S → ℝ) (f : S → (S → ℝ) → V → ℝ)
    (h : S → (S → ℝ) → ℝ) (T : ℕ) (m₀ : S → ℝ) (mN : ℕ → S → ℝ) (vhat : ℕ → S → V)
    (hinit : mN 0 = m₀) (hfp : ∀ t, mN (t + 1) = fun s' => ∑ s, mN t s * Q s (vhat t s) s')
    (i : Fin (n + 1)) (τ : ℕ → S → V) :
    let σ := Function.update (fun _ => vhat) i τ
    let Φ := na_Phi (fun x _ v => Q x v) f h σ i T
    (∀ s, na_Psi Q σ m₀ i Φ T s = na_hN h n s (mN T)) ∧
      ∀ t < T, ∀ s, na_Psi Q σ m₀ i Φ t s =
        na_fN f n s (mN t) (τ t s) + ∑ s', Q s (τ t s) s' * na_Psi Q σ m₀ i Φ (t + 1) s' := by
  intro σ Φ
  have hσi : σ i = τ := Function.update_self _ _ _
  have hmarg : ∀ t, Function.update (fun j => na_marg Q σ m₀ j t) i =
      Function.update (fun _ => mN t) i := by
    intro t
    funext b j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
      have hσj : σ j = vhat := Function.update_of_ne hj _ _
      induction t with
      | zero => exact hinit.symm
      | succ t ih => simp only [na_marg, ih, hfp t, hσj]
  have hspec := na_Phi_spec (fun x _ v => Q x v) f h σ i T
  refine ⟨fun s => ?_, fun t ht s => ?_⟩
  · rw [eq_5_8_terminal Q h σ m₀ T i Φ hspec.1, na_Psi, hmarg, na_sum_wt_const_update]
    simp only [Fin.insertNth_apply_same, na_emp_insertNth, na_hN]
  · rw [eq_5_8 Q f σ m₀ T i Φ hspec.2 t ht s, hσi]
    congr 1
    rw [na_Psi, hmarg, na_sum_wt_const_update]
    simp only [Fin.insertNth_apply_same, na_emp_insertNth, na_fN]

/-- BFY, (5.19), p. 35 [level (a)]: **the symmetric Nash equilibrium among local feedbacks.** If
`(u_N, m_N, v̂_N)` solves the `N`-MFG system (5.17)–(5.18) and the transition probabilities and
`m₀` are nonnegative, then when all players use `v̂_N` each player's cost (5.2) is
`Σ_s u_N(s, 0) m₀(s)`, and no player `i` lowers it by switching to any local feedback `τ`. -/
theorem eq_5_19 {n : ℕ} (Q : S → V → S → ℝ) (hQ : ∀ s v s', 0 ≤ Q s v s')
    (f : S → (S → ℝ) → V → ℝ) (h : S → (S → ℝ) → ℝ) (T : ℕ) (m₀ : S → ℝ) (hm₀ : ∀ s, 0 ≤ m₀ s)
    (u mN : ℕ → S → ℝ) (vhat : ℕ → S → V) (H : na_IsNMFG Q f h n T m₀ u mN vhat)
    (i : Fin (n + 1)) (τ : ℕ → S → V) :
    na_cost (fun x _ v => Q x v) f h (fun _ => vhat) m₀ T i = ∑ s, u 0 s * m₀ s ∧
      na_cost (fun x _ v => Q x v) f h (fun _ => vhat) m₀ T i ≤
        na_cost (fun x _ v => Q x v) f h (Function.update (fun _ => vhat) i τ) m₀ T i := by
  -- the deviation `τ`: `u_N ≤ Ψ`
  have hdev := na_Psi_deviation Q f h T m₀ mN vhat H.init H.fp i τ
  dsimp only at hdev
  set Ψ := na_Psi Q (Function.update (fun _ => vhat) i τ) m₀ i
    (na_Phi (fun x _ v => Q x v) f h (Function.update (fun _ => vhat) i τ) i T) with hΨ
  have hle : ∀ k ≤ T, ∀ s, u (T - k) s ≤ Ψ (T - k) s := by
    intro k
    induction k with
    | zero => intro _ s; rw [Nat.sub_zero, hdev.1 s, H.term s]
    | succ k ih =>
      intro hk s
      have ht : T - (k + 1) < T := by omega
      have e : T - (k + 1) + 1 = T - k := by omega
      rw [hdev.2 _ ht s, e]
      refine (H.min _ ht s (τ (T - (k + 1)) s)).trans ?_
      rw [e]
      gcongr with s' _
      · exact hQ _ _ _
      · exact ih (by omega) s'
  -- all use `v̂_N`: `u_N = Ψ`
  have hsame := na_Psi_deviation Q f h T m₀ mN vhat H.init H.fp i vhat
  have hupd : Function.update (fun _ : Fin (n + 1) => vhat) i vhat = fun _ => vhat :=
    Function.update_eq_self i _
  dsimp only at hsame
  rw [hupd] at hsame
  set Ψ' := na_Psi Q (fun _ => vhat) m₀ i
    (na_Phi (fun x _ v => Q x v) f h (fun _ => vhat) i T) with hΨ'
  have heq : ∀ k ≤ T, ∀ s, u (T - k) s = Ψ' (T - k) s := by
    intro k
    induction k with
    | zero => intro _ s; rw [Nat.sub_zero, hsame.1 s, H.term s]
    | succ k ih =>
      intro hk s
      have ht : T - (k + 1) < T := by omega
      have e : T - (k + 1) + 1 = T - k := by omega
      rw [hsame.2 _ ht s, H.hjb _ ht s, e]
      congr 1
      exact Finset.sum_congr rfl fun s' _ => by rw [ih (by omega) s']
  have hspec := na_Phi_spec (fun x _ v => Q x v) f h (fun _ => vhat) i T
  have hspec' := na_Phi_spec (fun x _ v => Q x v) f h (Function.update (fun _ => vhat) i τ) i T
  have hc : na_cost (fun x _ v => Q x v) f h (fun _ => vhat) m₀ T i = ∑ s, u 0 s * m₀ s := by
    rw [eq_5_10 Q f h _ m₀ T i _ hspec.1 hspec.2]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show (0 : ℕ) = T - T from (Nat.sub_self T).symm, heq T le_rfl s]
  refine ⟨hc, ?_⟩
  rw [hc, eq_5_10 Q f h _ m₀ T i _ hspec'.1 hspec'.2]
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (hm₀ s)
  have := hle T le_rfl s
  rwa [Nat.sub_self] at this

/-- BFY, (5.19), p. 35 [level (a)]: in the vocabulary of `na_IsNash`: the common feedback `v̂_N`
of a solution of the `N`-MFG system is a Nash equilibrium of the `N`-player game (5.2) among all
local feedbacks. -/
theorem na_isNash_of_isNMFG {n : ℕ} (Q : S → V → S → ℝ) (hQ : ∀ s v s', 0 ≤ Q s v s')
    (f : S → (S → ℝ) → V → ℝ) (h : S → (S → ℝ) → ℝ) (T : ℕ) (m₀ : S → ℝ) (hm₀ : ∀ s, 0 ≤ m₀ s)
    (u mN : ℕ → S → ℝ) (vhat : ℕ → S → V) (H : na_IsNMFG Q f h n T m₀ u mN vhat) :
    na_IsNash (fun σ i => na_cost (fun x _ v => Q x v) f h σ m₀ T i) Set.univ
      (fun _ : Fin (n + 1) => vhat) :=
  fun i τ _ => (eq_5_19 Q hQ f h T m₀ hm₀ u mN vhat H i τ).2

/-- The forward law under an uncontrolled transition `R`. -/
noncomputable def na_fwd (R : S → S → ℝ) (m₀ : S → ℝ) : ℕ → S → ℝ
  | 0 => m₀
  | t + 1 => fun s' => ∑ s, na_fwd R m₀ t s * R s s'

/-- A minimiser of the averaged running cost over a finite nonempty control set. -/
noncomputable def na_argminV [Fintype V] [Nonempty V] (g : V → ℝ) : V :=
  (Finset.univ.exists_min_image g Finset.univ_nonempty).choose

/-- The backward values for an uncontrolled transition `R` and the feedback `vhat`, by recursion
on the number of remaining periods. -/
noncomputable def na_uAux (R : S → S → ℝ) (f : S → (S → ℝ) → V → ℝ) (h : S → (S → ℝ) → ℝ)
    (n T : ℕ) (mN : ℕ → S → ℝ) (vhat : ℕ → S → V) : ℕ → ℕ → S → ℝ
  | 0, _ => fun s => na_hN h n s (mN T)
  | k + 1, t => fun s => na_fN f n s (mN t) (vhat t s) +
      ∑ s', R s s' * na_uAux R f h n T mN vhat k (t + 1) s'

/-- BFY, (5.17), p. 34 [level (a)]: **the `N`-MFG system has a solution when the transition is
not controlled** (`Q(s, v, s') = R(s, s')`, any finite nonempty control set; the cost `f` may
depend on the others). This is the non-vacuity instance of `na_IsNMFG`. -/
theorem na_nmfg_exists_uncontrolled [Finite V] [Nonempty V] (R : S → S → ℝ)
    (f : S → (S → ℝ) → V → ℝ) (h : S → (S → ℝ) → ℝ) (n T : ℕ) (m₀ : S → ℝ) :
    ∃ u mN : ℕ → S → ℝ, ∃ vhat : ℕ → S → V,
      na_IsNMFG (fun s _ s' => R s s') f h n T m₀ u mN vhat := by
  have : Fintype V := Fintype.ofFinite V
  let mN := na_fwd R m₀
  let vhat : ℕ → S → V := fun t s => na_argminV fun v => na_fN f n s (mN t) v
  let u : ℕ → S → ℝ := fun t => na_uAux R f h n T mN vhat (T - t) t
  have hu : ∀ t < T, ∀ s, u t s =
      na_fN f n s (mN t) (vhat t s) + ∑ s', R s s' * u (t + 1) s' := by
    intro t ht s
    have e : T - t = (T - (t + 1)) + 1 := by omega
    simp only [u, e, na_uAux]
  refine ⟨u, mN, vhat, ⟨fun s => ?_, hu, fun t ht s v => ?_, rfl, fun t => rfl⟩⟩
  · simp only [u, Nat.sub_self, na_uAux]
  · rw [hu t ht s]
    have hmin := (Finset.univ.exists_min_image (fun v => na_fN f n s (mN t) v)
      Finset.univ_nonempty).choose_spec.2 v (Finset.mem_univ v)
    exact add_le_add hmin le_rfl

omit [DecidableEq S] in
/-- BFY, (5.24)–(5.25), p. 35 [level (a), finite-state step]: **stability of the Bellman
recursion.** Let `u, u'` solve `u_t(s) = min_v [a_t(s, v) + Σ Q(s, v, ·) u_{t+1}]` and the same
with `a'`, the minima attained at `v̂, v̂'`, for a stochastic `Q`. If `|a − a'| ≤ δ` and
`|u_T − u'_T| ≤ δ_T`, then `|u_t − u'_t| ≤ (T − t)δ + δ_T` for `t ≤ T`. -/
theorem na_hjb_stability (Q : S → V → S → ℝ) (hQ : ∀ s v s', 0 ≤ Q s v s')
    (hQ1 : ∀ s v, ∑ s', Q s v s' = 1) (T : ℕ) (a a' : ℕ → S → V → ℝ) (u u' : ℕ → S → ℝ)
    (vhat vhat' : ℕ → S → V)
    (hu : ∀ t < T, ∀ s, u t s = a t s (vhat t s) + ∑ s', Q s (vhat t s) s' * u (t + 1) s')
    (hmin : ∀ t < T, ∀ s v, u t s ≤ a t s v + ∑ s', Q s v s' * u (t + 1) s')
    (hu' : ∀ t < T, ∀ s, u' t s = a' t s (vhat' t s) + ∑ s', Q s (vhat' t s) s' * u' (t + 1) s')
    (hmin' : ∀ t < T, ∀ s v, u' t s ≤ a' t s v + ∑ s', Q s v s' * u' (t + 1) s')
    (δ δT : ℝ) (hδ : ∀ t < T, ∀ s v, |a t s v - a' t s v| ≤ δ) (hT : ∀ s, |u T s - u' T s| ≤ δT) :
    ∀ k ≤ T, ∀ s, |u (T - k) s - u' (T - k) s| ≤ k * δ + δT := by
  intro k
  induction k with
  | zero => intro _ s; simpa using hT s
  | succ k ih =>
    intro hk s
    have ht : T - (k + 1) < T := by omega
    have e : T - (k + 1) + 1 = T - k := by omega
    set t := T - (k + 1)
    have hcont : ∀ v, |∑ s', Q s v s' * u (t + 1) s' - ∑ s', Q s v s' * u' (t + 1) s'| ≤
        k * δ + δT := by
      intro v
      rw [← Finset.sum_sub_distrib]
      calc |∑ s', (Q s v s' * u (t + 1) s' - Q s v s' * u' (t + 1) s')|
          ≤ ∑ s', |Q s v s' * u (t + 1) s' - Q s v s' * u' (t + 1) s'| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s', Q s v s' * (k * δ + δT) := by
            refine Finset.sum_le_sum fun s' _ => ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (hQ s v s')]
            exact mul_le_mul_of_nonneg_left (by rw [e]; exact ih (by omega) s') (hQ s v s')
        _ = k * δ + δT := by rw [← Finset.sum_mul, hQ1, one_mul]
    have h1 := hmin t ht s (vhat' t s)
    have h2 := hmin' t ht s (vhat t s)
    have h3 := hu t ht s
    have h4 := hu' t ht s
    have d1 := abs_le.1 (hδ t ht s (vhat t s))
    have d2 := abs_le.1 (hδ t ht s (vhat' t s))
    have c1 := abs_le.1 (hcont (vhat t s))
    have c2 := abs_le.1 (hcont (vhat' t s))
    rw [abs_le]
    push_cast
    constructor <;> linarith

end BFY.NashApproximation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The law of large numbers step (5.26)

Bensoussan, Frehse and Yam (2013), Section 5.3, pp. 35–36, at level (a) on a finite state space
`S` (where the weak* topology on probabilities is the topology of `S → ℝ`).

Let `X¹, X², …` be independent, each with law `m`. Then:

* (5.23) = (5.26): the averaged cost `f_{0N}(x, m) = Σ_y f₀(x, empVec y) ∏_k m(yᵏ)` is the
  expectation `E f₀(x, (N − 1)⁻¹ Σ_{h<N} δ_{X^h})` (`eq_5_23_eq_5_26`), by independence
  (`iIndepFun.meas_iInter`);
* the random empirical measure converges a.s. to `m` (`na_empVec_tendsto_ae`), by the strong law of
  large numbers (`ProbabilityTheory.strong_law_ae`) applied to the indicators of the states;
* if `f₀(x, ·)` is continuous at `m` and bounded on probabilities, then
  `E f₀(x, empirical) → f₀(x, m)` (`eq_5_26`), by dominated convergence ("provided Lebesgue's
  theorem can be applied").

An i.i.d. sequence with law `m` exists (`na_iid_exists`, the coordinates of the infinite product
`Measure.infinitePi`), so the statement holds for the finite sums themselves:
`f_{0N}(x, m) → f₀(x, m)` and `h_N(x, m) → h(x, m)` (`na_fN_tendsto`, `na_hN_tendsto`), the two
limits the book requires for (5.24) → (5.25).
-/

namespace BFY.NashApproximation

open MeasureTheory ProbabilityTheory Filter Topology

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [Fintype S] in
/-- BFY, (5.26), p. 36 [level (a)]: the empirical vector of a sample is nonnegative. -/
theorem na_empVec_nonneg {n : ℕ} (y : Fin n → S) (s : S) : 0 ≤ na_empVec y s :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun k _ => by
    split_ifs <;> norm_num)

/-- BFY, (5.26), p. 36 [level (a)]: the empirical vector of a nonempty sample sums to one. -/
theorem na_empVec_sum {n : ℕ} (hn : 1 ≤ n) (y : Fin n → S) : ∑ s, na_empVec y s = 1 := by
  simp only [na_empVec, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast (show n ≠ 0 by omega))

variable [MeasurableSpace S] [MeasurableSingletonClass S]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- BFY, (5.23) and (5.26), pp. 35–36 [level (a)]: **the averaged cost is an expectation over
i.i.d. samples.** If the `Xᵏ` are independent with law `m`, then for any `F`,
`Σ_y F(empVec y) ∏_k m(yᵏ) = E F((n)⁻¹ Σ_{k<n} δ_{Xᵏ})`. -/
theorem eq_5_23_eq_5_26 [IsProbabilityMeasure P] (X : ℕ → Ω → S) (hX : ∀ k, Measurable (X k))
    (hind : iIndepFun X P) (m : S → ℝ) (hlaw : ∀ k s, P.real (X k ⁻¹' {s}) = m s)
    (F : (S → ℝ) → ℝ) (n : ℕ) :
    ∑ y : Fin n → S, F (na_empVec y) * ∏ k, m (y k) =
      ∫ ω, F (na_empVec fun k : Fin n => X k ω) ∂P := by
  set Z : Ω → (Fin n → S) := fun ω k => X k ω with hZ
  have hZm : Measurable Z := measurable_pi_iff.2 fun k => hX k
  have hmap : ∫ ω, F (na_empVec fun k : Fin n => X k ω) ∂P =
      ∫ y, F (na_empVec y) ∂(P.map Z) :=
    (integral_map (f := fun y : Fin n → S => F (na_empVec y)) hZm.aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable).symm
  rw [hmap, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 1
  have hpre : Z ⁻¹' {y} = ⋂ k : Fin n, X k ⁻¹' {y k} := by
    ext ω
    simp only [hZ, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    exact funext_iff
  have hind' : iIndepFun (fun k : Fin n => X k) P := hind.precomp Fin.val_injective
  rw [measureReal_def, Measure.map_apply hZm (measurableSet_singleton y), hpre,
    hind'.meas_iInter fun k => ⟨{y k}, measurableSet_singleton _, rfl⟩, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun k _ => (hlaw k (y k)).symm

omit [Fintype S] in
/-- BFY, (5.26), p. 36 [level (a)]: **the empirical measure of an i.i.d. sample converges a.s. to
its law** (in the weak* topology, which on a finite state space is pointwise convergence of the
mass functions), by the strong law of large numbers. -/
theorem na_empVec_tendsto_ae [Finite S] [IsProbabilityMeasure P] (X : ℕ → Ω → S)
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P) (m : S → ℝ)
    (hlaw : ∀ k s, P.real (X k ⁻¹' {s}) = m s) :
    ∀ᵐ ω ∂P, Tendsto (fun n => na_empVec fun k : Fin n => X k ω) atTop (𝓝 m) := by
  have hs : ∀ s, ∀ᵐ ω ∂P, Tendsto (fun n => na_empVec (fun k : Fin n => X k ω) s) atTop
      (𝓝 (m s)) := by
    intro s
    set Y : ℕ → Ω → ℝ := fun k => (X k ⁻¹' {s}).indicator fun _ => (1 : ℝ) with hY
    have hmeas : ∀ k, MeasurableSet (X k ⁻¹' {s}) := fun k => hX k (measurableSet_singleton s)
    have hYm : ∀ k, Measurable (Y k) := fun k => measurable_const.indicator (hmeas k)
    have hYind : Pairwise fun k l => IndepFun (Y k) (Y l) P := by
      intro k l hkl
      have hg : Measurable fun a : S => ({s} : Set S).indicator (fun _ => (1 : ℝ)) a :=
        measurable_const.indicator (measurableSet_singleton s)
      have := (hind.indepFun hkl).comp hg hg
      convert this using 1 <;> rfl
    have hident : ∀ k, IdentDistrib (Y k) (Y 0) P P := by
      intro k
      have hXk : IdentDistrib (X k) (X 0) P P := by
        refine ⟨(hX k).aemeasurable, (hX 0).aemeasurable, ?_⟩
        refine Measure.ext_of_singleton fun a => ?_
        rw [Measure.map_apply (hX k) (measurableSet_singleton a),
          Measure.map_apply (hX 0) (measurableSet_singleton a),
          ← ENNReal.ofReal_toReal (measure_ne_top P _),
          ← ENNReal.ofReal_toReal (measure_ne_top P (X 0 ⁻¹' {a}))]
        congr 1
        exact (hlaw k a).trans (hlaw 0 a).symm
      have hg : Measurable fun a : S => ({s} : Set S).indicator (fun _ => (1 : ℝ)) a :=
        measurable_const.indicator (measurableSet_singleton s)
      exact hXk.comp hg
    have hint : Integrable (Y 0) P :=
      (integrable_const (1 : ℝ)).indicator (hmeas 0)
    have hlim := strong_law_ae Y hint hYind hident
    have hmean : P[Y 0] = m s := by
      change ∫ x, (X 0 ⁻¹' {s}).indicator (1 : Ω → ℝ) x ∂P = m s
      rw [integral_indicator_one (hmeas 0), hlaw 0 s]
    filter_upwards [hlim] with ω hω
    rw [← hmean]
    refine hω.congr fun n => ?_
    simp only [na_empVec, smul_eq_mul, hY]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k => if X k ω = s then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : X k ω = s <;> simp [hk]
  rw [← ae_all_iff] at hs
  filter_upwards [hs] with ω hω
  exact tendsto_pi_nhds.2 hω

/-- BFY, (5.26), p. 36 [level (a)]: **`f_{0N}(x, m) → f₀(x, m)` by the law of large numbers and
Lebesgue's theorem.** If the `Xᵏ` are i.i.d. with law `m` and `F = f₀(x, ·)` is continuous at `m`
and bounded on probability vectors, then `E F((n)⁻¹ Σ_{k<n} δ_{Xᵏ}) → F(m)`. -/
theorem eq_5_26 [IsProbabilityMeasure P] (X : ℕ → Ω → S) (hX : ∀ k, Measurable (X k))
    (hind : iIndepFun X P) (m : S → ℝ) (hlaw : ∀ k s, P.real (X k ⁻¹' {s}) = m s)
    (F : (S → ℝ) → ℝ) (hF : ContinuousAt F m) (C : ℝ)
    (hC : ∀ μ : S → ℝ, (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 → |F μ| ≤ C) :
    Tendsto (fun n => ∫ ω, F (na_empVec fun k : Fin n => X k ω) ∂P) atTop (𝓝 (F m)) := by
  have hc : ∫ _ : Ω, F m ∂P = F m := by simp
  rw [← hc]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    (integrable_const C) ?_
  · refine Eventually.of_forall fun n => ?_
    have hZm : Measurable fun ω (k : Fin n) => X k ω := measurable_pi_iff.2 fun k => hX k
    exact ((Measurable.of_discrete (f := fun y : Fin n → S => F (na_empVec y))).comp
      hZm).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs]
    exact hC _ (na_empVec_nonneg _) (na_empVec_sum hn _)
  · filter_upwards [na_empVec_tendsto_ae X hX hind m hlaw] with ω hω
    exact hF.tendsto.comp hω

omit [DecidableEq S] in
/-- BFY, (5.26), p. 36 [level (a)]: **an i.i.d. sequence with any given law `m` exists**: the
coordinates of the infinite product of copies of `m` (`Measure.infinitePi`). -/
theorem na_iid_exists (m : S → ℝ) (hm0 : ∀ s, 0 ≤ m s) (hm1 : ∑ s, m s = 1) :
    ∃ Q : Measure (ℕ → S), IsProbabilityMeasure Q ∧ iIndepFun (fun k (ω : ℕ → S) => ω k) Q ∧
      ∀ k s, Q.real ((fun ω : ℕ → S => ω k) ⁻¹' {s}) = m s := by
  have hsum : ∑ s, ENNReal.ofReal (m s) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => hm0 s, hm1, ENNReal.ofReal_one]
  set p := PMF.ofFintype (fun s => ENNReal.ofReal (m s)) hsum
  refine ⟨Measure.infinitePi fun _ : ℕ => p.toMeasure, inferInstance,
    iIndepFun_infinitePi (X := fun _ (s : S) => s) fun _ => measurable_id, fun k s => ?_⟩
  rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton s),
    Measure.infinitePi_map_eval, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s)]
  simp only [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hm0 s)]

/-- BFY, (5.23)–(5.26), pp. 35–36 [level (a)]: **the averaged running cost converges**:
`f_{0N}(s, m) = Σ_y f₀(s, empVec y) ∏ m(yᵏ) → f₀(s, m)` as the number `n = N − 1` of others grows,
whenever `f₀(s, ·)` is continuous at the probability vector `m` and bounded on probability
vectors. -/
theorem na_fN_tendsto {V : Type*} (f : S → (S → ℝ) → V → ℝ) (s : S) (v : V) (m : S → ℝ)
    (hm0 : ∀ s, 0 ≤ m s) (hm1 : ∑ s, m s = 1) (hF : ContinuousAt (fun μ => f s μ v) m) (C : ℝ)
    (hC : ∀ μ : S → ℝ, (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 → |f s μ v| ≤ C) :
    Tendsto (fun n => na_fN f n s m v) atTop (𝓝 (f s m v)) := by
  obtain ⟨Q, hQ, hind, hlaw⟩ := na_iid_exists m hm0 hm1
  have hX : ∀ k, Measurable fun ω : ℕ → S => ω k := fun k => measurable_pi_apply k
  have h := eq_5_26 (P := Q) (fun k ω => ω k) hX hind m hlaw (fun μ => f s μ v) hF C hC
  refine h.congr fun n => ?_
  rw [na_fN]
  exact (eq_5_23_eq_5_26 (P := Q) (fun k ω => ω k) hX hind m hlaw (fun μ => f s μ v) n).symm

/-- BFY, (5.16) and (5.25), pp. 34–36 [level (a)]: **the averaged terminal cost converges**:
`h_N(s, m) → h(s, m)` when `h(s, ·)` is continuous at `m` and bounded on probability vectors. -/
theorem na_hN_tendsto (h : S → (S → ℝ) → ℝ) (s : S) (m : S → ℝ) (hm0 : ∀ s, 0 ≤ m s)
    (hm1 : ∑ s, m s = 1) (hF : ContinuousAt (h s) m) (C : ℝ)
    (hC : ∀ μ : S → ℝ, (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 → |h s μ| ≤ C) :
    Tendsto (fun n => na_hN h n s m) atTop (𝓝 (h s m)) :=
  na_fN_tendsto (fun s μ (_ : Unit) => h s μ) s () m hm0 hm1 hF C hC

end BFY.NashApproximation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The `O(1/√N)` rate for aggregate interactions

Bensoussan, Frehse and Yam (2013), Sections 5.3–5.4, pp. 36–42, at level (a). The book asserts
`O(1/√N)` errors in (5.36) and on p. 42 after proving only almost sure convergence. The rate holds
for the aggregate interactions the book itself proposes on p. 39, `g(x, μ) = φ(∫K dμ)` with `φ`
Lipschitz and `K` bounded (and fails in general: `BFYNashApproximation.RateCounterexample`).

* The fluctuation bound: for pairwise independent random variables with `|Yᵢ| ≤ B`,
  `E|Σᵢ (Yᵢ − EYᵢ)| ≤ B √n` (`na_integral_abs_sum_sub_le`), from
  `ProbabilityTheory.IndepFun.variance_sum` and Jensen in the form `(E|Z|)² ≤ E Z²` (the variance
  of `|Z|` is nonnegative).
* The rate: if the `Xᵏ` are pairwise independent with `E K(Xᵏ) = κ`, then
  `E|φ(n⁻¹ Σ_{k<n} K(Xᵏ)) − φ(κ)| ≤ L B/√n` (`na_rate_aggregate`) and the same bound holds for
  `|E φ(·) − φ(κ)|` (`na_rate_aggregate_mean`), on any measurable state space.
* Finite state, (5.23): `|f_{0N}(s, m) − f₀(s, m)| ≤ L B/√n` for `f₀(s, μ) = φ(Σ K μ)`
  (`na_rate_fN`).
* The finite-state step towards (5.24) → (5.25): for a fixed flow of laws `m(t)`, the values of
  the `N`-player and limiting Bellman recursions differ by at most `(T L_f + L_h) B/√n`
  (`na_value_rate`).
-/

namespace BFY.NashApproximation

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- BFY, (5.26) and p. 39 [level (a)]: **the fluctuation of a sum of pairwise independent bounded
variables**: `E|Σ_{i ∈ s} (Yᵢ − EYᵢ)| ≤ B √#s` when `|Yᵢ| ≤ B`. -/
theorem na_integral_abs_sum_sub_le [IsProbabilityMeasure P] {ι : Type*} (Y : ι → Ω → ℝ)
    (s : Finset ι) (hY : ∀ i ∈ s, Measurable (Y i)) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i ∈ s, ∀ ω, |Y i ω| ≤ B) (hind : Set.Pairwise ↑s fun i j => IndepFun (Y i) (Y j) P) :
    ∫ ω, |∑ i ∈ s, (Y i ω - ∫ ω', Y i ω' ∂P)| ∂P ≤ B * √(s.card : ℝ) := by
  have hmem : ∀ i ∈ s, MemLp (Y i) 2 P := fun i hi =>
    MemLp.of_bound (hY i hi).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hB i hi ω)
  have hvar := IndepFun.variance_sum hmem hind
  have hvi : ∀ i ∈ s, variance (Y i) P ≤ B ^ 2 := by
    intro i hi
    refine (variance_le_expectation_sq (hY i hi).aestronglyMeasurable).trans ?_
    have : ∫ ω, (Y i ^ 2) ω ∂P ≤ ∫ _ : Ω, B ^ 2 ∂P :=
      integral_mono (hmem i hi).integrable_sq (integrable_const _) fun ω => by
        simp only [Pi.pow_apply]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB i hi ω) 2
    simpa using this
  have hsum : MemLp (∑ i ∈ s, Y i) 2 P := memLp_finsetSum' s hmem
  set Z : Ω → ℝ := fun ω => ∑ i ∈ s, (Y i ω - ∫ ω', Y i ω' ∂P) with hZ
  have hZeq : ∀ ω, (∑ i ∈ s, Y i) ω - ∫ ω', (∑ i ∈ s, Y i) ω' ∂P = Z ω := by
    intro ω
    simp only [hZ, Finset.sum_apply, Finset.sum_sub_distrib]
    congr 1
    exact integral_finsetSum s fun i hi => (hmem i hi).integrable one_le_two
  have hZ2 : ∫ ω, Z ω ^ 2 ∂P ≤ s.card * B ^ 2 := by
    rw [← funext hZeq, ← variance_eq_integral hsum.aemeasurable, hvar]
    calc ∑ i ∈ s, variance (Y i) P ≤ ∑ _i ∈ s, B ^ 2 := Finset.sum_le_sum hvi
      _ = s.card * B ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hZmem : MemLp Z 2 P := by
    have : MemLp (fun ω => (∑ i ∈ s, Y i) ω - ∫ ω', (∑ i ∈ s, Y i) ω' ∂P) 2 P :=
      hsum.sub (memLp_const _)
    rwa [show (fun ω => (∑ i ∈ s, Y i) ω - ∫ ω', (∑ i ∈ s, Y i) ω' ∂P) = Z from
      funext hZeq] at this
  have habs : MemLp (fun ω => |Z ω|) 2 P := by
    simpa [Real.norm_eq_abs] using hZmem.norm
  have hjensen : (∫ ω, |Z ω| ∂P) ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂P := by
    have h0 := variance_nonneg (fun ω => |Z ω|) P
    rw [variance_eq_sub habs] at h0
    have e : ∫ ω, ((fun ω => |Z ω|) ^ 2) ω ∂P = ∫ ω, Z ω ^ 2 ∂P := by
      simp only [Pi.pow_apply, sq_abs]
    rw [e] at h0
    linarith
  have hpos : 0 ≤ ∫ ω, |Z ω| ∂P := integral_nonneg fun ω => abs_nonneg _
  calc ∫ ω, |Z ω| ∂P ≤ √(s.card * B ^ 2) :=
        (Real.le_sqrt hpos (by positivity)).2 (hjensen.trans hZ2)
    _ = B * √(s.card : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB0, mul_comm]

/-- BFY, p. 39 and (5.36), p. 40 [level (a)]: **the `O(1/√n)` rate for an aggregate interaction.**
If `X⁰, X¹, …` are pairwise independent, `K` is measurable with `|K| ≤ B`, `E K(Xᵏ) = κ` for all
`k`, and `|φ(a) − φ(b)| ≤ L|a − b|`, then `E|φ(n⁻¹ Σ_{k<n} K(Xᵏ)) − φ(κ)| ≤ L B/√n`. -/
theorem na_rate_aggregate [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E]
    (X : ℕ → Ω → E) (hX : ∀ k, Measurable (X k))
    (hind : Pairwise fun k l => IndepFun (X k) (X l) P) (K : E → ℝ) (hK : Measurable K) (B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ y, |K y| ≤ B) (κ : ℝ) (hκ : ∀ k, ∫ ω, K (X k ω) ∂P = κ)
    (φ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|) (n : ℕ)
    (hn : 1 ≤ n) :
    ∫ ω, |φ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω)) - φ κ| ∂P ≤ L * B / √(n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set Y : ℕ → Ω → ℝ := fun k ω => K (X k ω) with hYdef
  have hYm : ∀ k, Measurable (Y k) := fun k => hK.comp (hX k)
  have hfl := na_integral_abs_sum_sub_le (P := P) Y (Finset.range n) (fun k _ => hYm k) B hB0
    (fun k _ ω => hB _) (fun k _ l _ hkl => (hind hkl).comp hK hK)
  simp only [hYdef, hκ, Finset.card_range] at hfl
  have hpt : ∀ ω, |φ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω)) - φ κ| ≤
      L * (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, (K (X k ω) - κ)| := by
    intro ω
    refine (hφ _ _).trans (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc,
      ← abs_of_pos (inv_pos.2 hn0), ← abs_mul, abs_of_pos (inv_pos.2 hn0)]
    congr 2
    field_simp
  have hint : Integrable (fun ω => L * (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, (K (X k ω) - κ)|) P := by
    refine Integrable.const_mul (Integrable.abs (integrable_finsetSum _ fun k _ => ?_)) _
    exact (Integrable.of_bound (hYm k).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hB _)).sub (integrable_const κ)
  calc ∫ ω, |φ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω)) - φ κ| ∂P
      ≤ ∫ ω, L * (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, (K (X k ω) - κ)| ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) hint (ae_of_all _ hpt)
    _ = L * (n : ℝ)⁻¹ * ∫ ω, |∑ k ∈ Finset.range n, (K (X k ω) - κ)| ∂P := integral_const_mul _ _
    _ ≤ L * (n : ℝ)⁻¹ * (B * √(n : ℝ)) :=
        mul_le_mul_of_nonneg_left hfl (mul_nonneg hL (inv_nonneg.2 hn0.le))
    _ = L * B / √(n : ℝ) := by
        have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 hn0
        rw [show (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ by
          rw [← mul_inv, Real.mul_self_sqrt hn0.le]]
        field_simp

/-- BFY, (5.26) and (5.36), pp. 36–40 [level (a)]: **the averaged aggregate cost is within
`L B/√n` of the mean field cost**: `|E φ(n⁻¹ Σ_{k<n} K(Xᵏ)) − φ(κ)| ≤ L B/√n`. -/
theorem na_rate_aggregate_mean [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E]
    (X : ℕ → Ω → E) (hX : ∀ k, Measurable (X k))
    (hind : Pairwise fun k l => IndepFun (X k) (X l) P) (K : E → ℝ) (hK : Measurable K) (B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ y, |K y| ≤ B) (κ : ℝ) (hκ : ∀ k, ∫ ω, K (X k ω) ∂P = κ)
    (φ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|) (n : ℕ)
    (hn : 1 ≤ n) :
    |∫ ω, φ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω)) ∂P - φ κ| ≤ L * B / √(n : ℝ) := by
  have hφc : Continuous φ := by
    have hlip : LipschitzWith ⟨L, hL⟩ φ := LipschitzWith.of_dist_le_mul fun a b => by
      simp only [Real.dist_eq]
      exact hφ a b
    exact hlip.continuous
  have hagg : Measurable fun ω => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω) :=
    (Finset.measurable_sum _ fun k _ => hK.comp (hX k)).const_mul _
  have hint : Integrable (fun ω => φ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω))) P := by
    refine Integrable.of_bound (hφc.measurable.comp hagg).aestronglyMeasurable
      (|φ 0| + L * B) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    have hbd : |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω)| ≤ B := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [abs_mul, abs_of_pos (inv_pos.2 hn0)]
      calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, K (X k ω)|
          ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |K (X k ω)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 hn0.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, B :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hB _) (inv_nonneg.2 hn0.le)
        _ = B := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hn0.ne', one_mul]
    have h1 := hφ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω)) 0
    rw [sub_zero] at h1
    have h2 := abs_sub_abs_le_abs_sub (φ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω))) (φ 0)
    nlinarith [mul_le_mul_of_nonneg_left hbd hL]
  have e : ∫ ω, φ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω)) ∂P - φ κ =
      ∫ ω, (φ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, K (X k ω)) - φ κ) ∂P := by
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [e]
  exact (abs_integral_le_integral_abs).trans
    (na_rate_aggregate X hX hind K hK B hB0 hB κ hκ φ L hL hφ n hn)

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- BFY, p. 39 [level (a)]: the aggregate `Σ_s K(s) μ(s)` of an empirical vector is the average
`n⁻¹ Σ_k K(yᵏ)`. -/
theorem na_sum_mul_empVec {n : ℕ} (K : S → ℝ) (y : Fin n → S) :
    ∑ s, K s * na_empVec y s = (n : ℝ)⁻¹ * ∑ k, K (y k) := by
  simp only [na_empVec, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_ite_eq Finset.univ (y k)]
  simp only [Finset.mem_univ, ite_true]
  ring

/-- BFY, (5.23) and p. 39 [level (a)]: **the rate in finite state**: for an aggregate running cost
`f₀(μ) = φ(Σ_s K(s) μ(s))`, `|K| ≤ B`, `φ` `L`-Lipschitz and `m` a probability vector,
`|f_{0N}(m) − f₀(m)| ≤ L B/√n` with `n = N − 1` others. -/
theorem na_rate_fN (K : S → ℝ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ s, |K s| ≤ B) (φ : ℝ → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|) (m : S → ℝ) (hm0 : ∀ s, 0 ≤ m s)
    (hm1 : ∑ s, m s = 1) (n : ℕ) (hn : 1 ≤ n) :
    |∑ y : Fin n → S, φ (∑ s, K s * na_empVec y s) * ∏ k, m (y k) - φ (∑ s, K s * m s)| ≤
      L * B / √(n : ℝ) := by
  let _ : MeasurableSpace S := ⊤
  have : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  obtain ⟨Q, hQ, hind, hlaw⟩ := na_iid_exists m hm0 hm1
  have hX : ∀ k, Measurable fun ω : ℕ → S => ω k := fun k => measurable_pi_apply k
  rw [eq_5_23_eq_5_26 (P := Q) (fun k ω => ω k) hX hind m hlaw (fun μ => φ (∑ s, K s * μ s)) n]
  simp only [na_sum_mul_empVec]
  have hκ : ∀ k, ∫ ω, K ((fun k (ω : ℕ → S) => ω k) k ω) ∂Q = ∑ s, K s * m s := by
    intro k
    have h1 := eq_5_23_eq_5_26 (P := Q) (fun k ω => ω k) hX hind m hlaw
      (fun μ => ∑ s, K s * μ s) 1
    simp only [na_sum_mul_empVec, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one,
      Fin.prod_univ_one] at h1
    have e : (∑ y : Fin 1 → S, K (y 0) * m (y 0)) = ∑ s, K s * m s :=
      (Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ _ fun _ => rfl)
    have h2 : ∫ ω, K ((fun k (ω : ℕ → S) => ω k) k ω) ∂Q = ∫ ω : ℕ → S, K (ω 0) ∂Q := by
      have hl : ∀ j, Q.map (fun ω : ℕ → S => ω j) = Q.map (fun ω : ℕ → S => ω 0) := by
        intro j
        refine Measure.ext_of_singleton fun a => ?_
        rw [Measure.map_apply (hX j) (measurableSet_singleton a),
          Measure.map_apply (hX 0) (measurableSet_singleton a),
          ← ENNReal.ofReal_toReal (measure_ne_top Q _),
          ← ENNReal.ofReal_toReal (measure_ne_top Q ((fun ω : ℕ → S => ω 0) ⁻¹' {a}))]
        congr 1
        exact (hlaw j a).trans (hlaw 0 a).symm
      rw [← integral_map (hX k).aemeasurable (Measurable.of_discrete).aestronglyMeasurable,
        hl k, integral_map (hX 0).aemeasurable (Measurable.of_discrete).aestronglyMeasurable]
    rw [h2, ← e, h1]
    rfl
  have h := na_rate_aggregate_mean (P := Q) (fun k ω => ω k) hX
    (fun k l hkl => hind.indepFun hkl) K (Measurable.of_discrete) B hB0 hB _ hκ φ L hL hφ n hn
  convert h using 3
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [Fin.sum_univ_eq_sum_range (fun k => K (ω k))]

/-- BFY, (5.24) → (5.25), p. 35 [level (a), finite-state step for a fixed flow]: **the values of
the `N`-player and the limiting Bellman recursions are within `(T L_f + L_h) B/√n`.** Fix a flow
of probability vectors `m(t)` and a stochastic `Q`. Let `u` solve the Bellman recursion with the
averaged costs `f_N(s, m(t), v)`, `h_N(s, m(T))` and `u'` with `f(s, m(t), v)`, `h(s, m(T))`,
where `f(s, μ, v) = φ_f(s, v, Σ K μ)`, `h(s, μ) = φ_h(s, Σ K μ)`, `|K| ≤ B`, `φ_f, φ_h`
Lipschitz in the aggregate with constants `L_f, L_h`. Then `|u_0 − u'_0| ≤ (T L_f + L_h) B/√n`. -/
theorem na_value_rate {V : Type*} (Q : S → V → S → ℝ) (hQ : ∀ s v s', 0 ≤ Q s v s')
    (hQ1 : ∀ s v, ∑ s', Q s v s' = 1) (T n : ℕ) (hn : 1 ≤ n) (m : ℕ → S → ℝ)
    (hm0 : ∀ t s, 0 ≤ m t s) (hm1 : ∀ t, ∑ s, m t s = 1) (K : S → ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ s, |K s| ≤ B) (φf : S → V → ℝ → ℝ) (φh : S → ℝ → ℝ) (Lf Lh : ℝ) (hLf : 0 ≤ Lf)
    (hLh : 0 ≤ Lh) (hφf : ∀ s v a b, |φf s v a - φf s v b| ≤ Lf * |a - b|)
    (hφh : ∀ s a b, |φh s a - φh s b| ≤ Lh * |a - b|) (u u' : ℕ → S → ℝ) (vhat vhat' : ℕ → S → V)
    (hT : ∀ s, u T s = na_hN (fun s μ => φh s (∑ s', K s' * μ s')) n s (m T))
    (hT' : ∀ s, u' T s = φh s (∑ s', K s' * m T s'))
    (hu : ∀ t < T, ∀ s, u t s = na_fN (fun s μ v => φf s v (∑ s', K s' * μ s')) n s (m t)
      (vhat t s) + ∑ s', Q s (vhat t s) s' * u (t + 1) s')
    (hmin : ∀ t < T, ∀ s v, u t s ≤ na_fN (fun s μ v => φf s v (∑ s', K s' * μ s')) n s (m t) v +
      ∑ s', Q s v s' * u (t + 1) s')
    (hu' : ∀ t < T, ∀ s, u' t s = φf s (vhat' t s) (∑ s', K s' * m t s') +
      ∑ s', Q s (vhat' t s) s' * u' (t + 1) s')
    (hmin' : ∀ t < T, ∀ s v, u' t s ≤ φf s v (∑ s', K s' * m t s') +
      ∑ s', Q s v s' * u' (t + 1) s') (s : S) :
    |u 0 s - u' 0 s| ≤ (T * Lf + Lh) * B / √(n : ℝ) := by
  have hstab := na_hjb_stability Q hQ hQ1 T
    (fun t s v => na_fN (fun s μ v => φf s v (∑ s', K s' * μ s')) n s (m t) v)
    (fun t s v => φf s v (∑ s', K s' * m t s')) u u' vhat vhat' hu hmin hu' hmin'
    (Lf * B / √(n : ℝ)) (Lh * B / √(n : ℝ))
    (fun t _ s v => na_rate_fN K B hB0 hB (φf s v) Lf hLf (hφf s v) (m t) (hm0 t) (hm1 t) n hn)
    (fun s => by
      rw [hT s, hT' s]
      exact na_rate_fN K B hB0 hB (φh s) Lh hLh (hφh s) (m T) (hm0 T) (hm1 T) n hn)
    T le_rfl s
  rw [Nat.sub_self] at hstab
  calc |u 0 s - u' 0 s| ≤ T * (Lf * B / √(n : ℝ)) + Lh * B / √(n : ℝ) := hstab
    _ = (T * Lf + Lh) * B / √(n : ℝ) := by ring

end BFY.NashApproximation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# No `O(1/√N)` rate for a general weak*-continuous coefficient

Bensoussan, Frehse and Yam (2013), Sections 5.3–5.4, pp. 36–42, at level (a). The book obtains
`f_{0N}(x, m) → f₀(x, m)` from the law of large numbers for any `f₀(x, ·)` bounded and continuous
for the weak* topology, and then asserts `O(1/√N)` errors ((5.36), p. 42). Almost sure convergence
gives no rate, and the rate is false at this generality.

**Counterexample.** Two states (`Bool`), `m` uniform, and `f₀(μ) = √|μ(true) − 1/2|`, which is
continuous and bounded by `1` on probability vectors. Then `f_{0N}(m) → f₀(m) = 0`
(`na_ce_tendsto`, an instance of `na_fN_tendsto`), but
`f_{0N}(m) − f₀(m) ≥ (1/12)√(√(n/2)/(2n))`, of order `n^{-1/4}` (`na_ce_lower`), so no bound
`C/√n` holds (`na_ce_not_rate`). With `n` fair signs and `σ = Σ ±1`, the proof uses the moments
`Σ σ² = n 2ⁿ` and `Σ σ⁴ = (3n² − 2n) 2ⁿ` (`na_ce_m2`, `na_ce_m4`, by induction over
`Fin.consEquiv`) and a Paley–Zygmund count: at least `2ⁿ/12` of the samples have `σ² ≥ n/2`
(`na_ce_card_large`).
-/

namespace BFY.NashApproximation

/-- The sum of signs `σ(y) = Σ_k ±1` of a sample of `Bool`s. -/
def na_ceSigma {n : ℕ} (y : Fin n → Bool) : ℝ := ∑ k, if y k then 1 else -1

/-- The coefficient `f₀(μ) = √|μ(true) − 1/2|` of the counterexample. -/
noncomputable def na_ceF (μ : Bool → ℝ) : ℝ := √|μ true - 1 / 2|

/-- The uniform law on `Bool`. -/
noncomputable def na_ceHalf : Bool → ℝ := fun _ => 1 / 2

/-- BFY, (5.36), p. 40 [level (a)]: peeling off the first sign:
`Σ_{y ∈ Bool^{n+1}} g(σ(y)) = Σ_{y ∈ Boolⁿ} (g(σ(y) + 1) + g(σ(y) − 1))`. -/
theorem na_ce_step {n : ℕ} (g : ℝ → ℝ) :
    ∑ y : Fin (n + 1) → Bool, g (na_ceSigma y) =
      ∑ y : Fin n → Bool, (g (na_ceSigma y + 1) + g (na_ceSigma y - 1)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, na_ceSigma, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, ite_true, Bool.false_eq_true, ite_false]
  rw [add_comm (1 : ℝ), add_comm (-1 : ℝ), sub_eq_add_neg]

/-- BFY, (5.36), p. 40 [level (a)]: the second moment `Σ_y σ(y)² = n 2ⁿ`. -/
theorem na_ce_m2 (n : ℕ) : ∑ y : Fin n → Bool, na_ceSigma y ^ 2 = n * 2 ^ n := by
  induction n with
  | zero => simp [na_ceSigma]
  | succ n ih =>
    rw [na_ce_step (fun x => x ^ 2)]
    have e : ∀ y : Fin n → Bool, (na_ceSigma y + 1) ^ 2 + (na_ceSigma y - 1) ^ 2 =
        2 * na_ceSigma y ^ 2 + 2 := fun y => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- BFY, (5.36), p. 40 [level (a)]: the fourth moment `Σ_y σ(y)⁴ = (3n² − 2n) 2ⁿ`. -/
theorem na_ce_m4 (n : ℕ) :
    ∑ y : Fin n → Bool, na_ceSigma y ^ 4 = (3 * (n : ℝ) ^ 2 - 2 * n) * 2 ^ n := by
  induction n with
  | zero => simp [na_ceSigma]
  | succ n ih =>
    rw [na_ce_step (fun x => x ^ 4)]
    have e : ∀ y : Fin n → Bool, (na_ceSigma y + 1) ^ 4 + (na_ceSigma y - 1) ^ 4 =
        2 * na_ceSigma y ^ 4 + 12 * na_ceSigma y ^ 2 + 2 := fun y => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ih, na_ce_m2, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- BFY, (5.26), p. 36 [level (a)]: the empirical frequency of `true` minus `1/2` is `σ/(2n)`. -/
theorem na_ce_empVec {n : ℕ} (hn : 1 ≤ n) (y : Fin n → Bool) :
    na_empVec y true - 1 / 2 = na_ceSigma y / (2 * n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hs : na_ceSigma y = 2 * (∑ k, if y k = true then (1 : ℝ) else 0) - n := by
    simp only [na_ceSigma, Finset.mul_sum]
    rw [show (n : ℝ) = ∑ _k : Fin n, (1 : ℝ) by simp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases y k <;> norm_num
  rw [na_empVec, hs]
  field_simp

/-- BFY, (5.36), p. 40 [level (a)]: **the Paley–Zygmund count**: at least `2ⁿ/12` samples have
`σ² ≥ n/2`. -/
theorem na_ce_card_large {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n / 12 ≤ ((Finset.univ.filter fun y : Fin n → Bool =>
      (n : ℝ) / 2 ≤ na_ceSigma y ^ 2).card : ℝ) := by
  set A := Finset.univ.filter fun y : Fin n → Bool => (n : ℝ) / 2 ≤ na_ceSigma y ^ 2 with hA
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : (0 : ℝ) < 2 ^ n := by positivity
  -- most of the second moment sits on `A`
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun y : Fin n → Bool => (n : ℝ) / 2 ≤ na_ceSigma y ^ 2) fun y => na_ceSigma y ^ 2
  have hsmall : ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool =>
      ¬ (n : ℝ) / 2 ≤ na_ceSigma y ^ 2), na_ceSigma y ^ 2 ≤ 2 ^ n * (n / 2) := by
    calc ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool =>
          ¬ (n : ℝ) / 2 ≤ na_ceSigma y ^ 2), na_ceSigma y ^ 2
        ≤ ∑ _y ∈ Finset.univ.filter (fun y : Fin n → Bool =>
          ¬ (n : ℝ) / 2 ≤ na_ceSigma y ^ 2), (n : ℝ) / 2 :=
          Finset.sum_le_sum fun y hy => (not_le.1 (Finset.mem_filter.1 hy).2).le
      _ ≤ ∑ _y : Fin n → Bool, (n : ℝ) / 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
      _ = 2 ^ n * (n / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hA2 : (n : ℝ) * 2 ^ n / 2 ≤ ∑ y ∈ A, na_ceSigma y ^ 2 := by
    rw [na_ce_m2] at hsplit
    linarith
  -- Cauchy–Schwarz on `A` and the fourth moment
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) fun y => na_ceSigma y ^ 2
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have h4 : ∑ y ∈ A, (na_ceSigma y ^ 2) ^ 2 ≤ 3 * (n : ℝ) ^ 2 * 2 ^ n := by
    calc ∑ y ∈ A, (na_ceSigma y ^ 2) ^ 2 ≤ ∑ y : Fin n → Bool, na_ceSigma y ^ 4 := by
          have e : ∀ y : Fin n → Bool, (na_ceSigma y ^ 2) ^ 2 = na_ceSigma y ^ 4 :=
            fun y => by ring
          simp only [e]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
      _ = (3 * (n : ℝ) ^ 2 - 2 * n) * 2 ^ n := na_ce_m4 n
      _ ≤ 3 * (n : ℝ) ^ 2 * 2 ^ n := by nlinarith
  have hc0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have key : 3 * (n : ℝ) ^ 2 * 2 ^ n * (2 ^ n / 12) ≤ 3 * (n : ℝ) ^ 2 * 2 ^ n * A.card := by
    have hsq : ((n : ℝ) * 2 ^ n / 2) ^ 2 ≤ (∑ y ∈ A, na_ceSigma y ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA2 2
    calc 3 * (n : ℝ) ^ 2 * 2 ^ n * (2 ^ n / 12) = ((n : ℝ) * 2 ^ n / 2) ^ 2 := by ring
      _ ≤ (∑ y ∈ A, na_ceSigma y ^ 2) ^ 2 := hsq
      _ ≤ A.card * ∑ y ∈ A, (na_ceSigma y ^ 2) ^ 2 := hcs
      _ ≤ A.card * (3 * (n : ℝ) ^ 2 * 2 ^ n) := mul_le_mul_of_nonneg_left h4 hc0
      _ = 3 * (n : ℝ) ^ 2 * 2 ^ n * A.card := by ring
  exact le_of_mul_le_mul_left key (by positivity)

/-- BFY, (5.36), p. 40 [level (a)]: **the error is at least of order `n^{-1/4}`**:
`f_{0N}(m) − f₀(m) ≥ (1/12)√(√(n/2)/(2n))` for the counterexample. -/
theorem na_ce_lower {n : ℕ} (hn : 1 ≤ n) :
    √(√((n : ℝ) / 2) / (2 * n)) / 12 ≤
      na_fN (fun _ μ (_ : Unit) => na_ceF μ) n true na_ceHalf () - na_ceF na_ceHalf := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set c := √(√((n : ℝ) / 2) / (2 * n)) with hc
  set A := Finset.univ.filter fun y : Fin n → Bool => (n : ℝ) / 2 ≤ na_ceSigma y ^ 2
  have hF0 : na_ceF na_ceHalf = 0 := by simp [na_ceF, na_ceHalf]
  have hprod : ∀ y : Fin n → Bool, ∏ k, na_ceHalf (y k) = (1 / 2) ^ n := fun y => by
    simp [na_ceHalf]
  have hterm : ∀ y ∈ A, c ≤ na_ceF (na_empVec y) := by
    intro y hy
    have hy2 := (Finset.mem_filter.1 hy).2
    rw [na_ceF, na_ce_empVec hn y, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hy2
  rw [hF0, sub_zero, na_fN]
  simp only [hprod]
  have h2n : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc c / 12 = (2 ^ n / 12) * c * (1 / 2) ^ n := by
        rw [show (2 ^ n / 12) * c * (1 / 2) ^ n = (2 ^ n * (1 / 2) ^ n) * c / 12 by ring, h2n,
          one_mul]
    _ ≤ A.card * c * (1 / 2) ^ n := by
        gcongr
        exact na_ce_card_large hn
    _ = ∑ _y ∈ A, c * (1 / 2) ^ n := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ y ∈ A, na_ceF (na_empVec y) * (1 / 2) ^ n :=
        Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (hterm y hy) (by positivity)
    _ ≤ ∑ y : Fin n → Bool, na_ceF (na_empVec y) * (1 / 2) ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => mul_nonneg (Real.sqrt_nonneg _) (by positivity)

/-- BFY, (5.26), p. 36 [level (a)]: the law of large numbers does apply to the counterexample:
`f₀` is continuous and bounded by `1` on probability vectors, so `f_{0N}(m) → f₀(m)`. -/
theorem na_ce_tendsto :
    Filter.Tendsto (fun n => na_fN (fun _ μ (_ : Unit) => na_ceF μ) n true na_ceHalf ())
      Filter.atTop (nhds (na_ceF na_ceHalf)) := by
  refine na_fN_tendsto _ true () na_ceHalf (fun _ => by norm_num [na_ceHalf])
    (by simp [na_ceHalf]) ?_ 1 ?_
  · exact (Real.continuous_sqrt.comp
      ((continuous_apply true).sub continuous_const).abs).continuousAt
  · intro μ hμ0 hμ1
    rw [Fintype.sum_bool] at hμ1
    have h1 : μ true ≤ 1 := by linarith [hμ0 false]
    have h2 : |μ true - 1 / 2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hμ0 true]
    rw [na_ceF, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc √|μ true - 1 / 2| ≤ √1 := Real.sqrt_le_sqrt h2
      _ = 1 := Real.sqrt_one

/-- BFY, (5.36), p. 40, and p. 42 [level (a)]: **the `O(1/√N)` claim fails for a general bounded
weak*-continuous coefficient**: for the counterexample there is no `C` with
`|f_{0N}(m) − f₀(m)| ≤ C/√n` for all `n ≥ 1`. -/
theorem na_ce_not_rate :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |na_fN (fun _ μ (_ : Unit) => na_ceF μ) n true na_ceHalf () - na_ceF na_ceHalf| ≤
        C / √(n : ℝ) := by
  rintro ⟨C, hC⟩
  set M : ℝ := 288 * C ^ 2 + 1 with hM
  have hM1 : 1 ≤ M := by nlinarith [sq_nonneg C]
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * M ^ 2)
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlow := na_ce_lower hn1
  have hup := (le_abs_self _).trans (hC n hn1)
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  -- `c/12 ≤ C/√n` with `c = √(√(n/2)/(2n))`; multiply by `√n` and square
  set r := √((n : ℝ) / 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrM : M ≤ r := by
    rw [hr, Real.le_sqrt (by linarith) (by positivity)]
    linarith
  have hcsq : √(r / (2 * n)) ^ 2 = r / (2 * n) := Real.sq_sqrt (by positivity)
  have h1 : √(r / (2 * n)) / 12 * √(n : ℝ) ≤ C := by
    have := mul_le_mul_of_nonneg_right (hlow.trans hup) hsn.le
    rwa [div_mul_cancel₀ _ hsn.ne'] at this
  have h0 : 0 ≤ √(r / (2 * n)) / 12 * √(n : ℝ) := by positivity
  have h2 : (√(r / (2 * n)) / 12 * √(n : ℝ)) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (√(r / (2 * n)) / 12 * √(n : ℝ)) ^ 2 = r / 288 := by
    rw [mul_pow, div_pow, hcsq, Real.sq_sqrt hn0.le]
    field_simp
    ring
  rw [h3] at h2
  linarith

end BFY.NashApproximation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The approximate Nash equilibrium (5.27)–(5.41) in discrete time

Bensoussan, Frehse and Yam (2013), Sections 5.4–5.5, pp. 36–43, at level (a) in a discrete-time
setting (departure: the diffusions (5.27), (5.29), (5.33), (5.35), (5.37)–(5.39) on `ℝⁿ` are
replaced by recursions `x_{t+1} = F(x_t, aggregate, control, noise)` on a normed space `E`, with
periods `t = 0, …, T`).

**Model** (`na_DTModel`). Each player `j` owns a random block `Wʲ` (initial state and noise); the
blocks are independent. A policy `c` (from an admissible class `adm`) gives the transition
`step c t w x a` and the running cost `cost c t w x a`, where `w` is the player's own block, `x`
the state and `a` the **aggregate** `(N − 1)⁻¹ Σ_{j ≠ i} K(xʲ)` of the others (the interaction
`g(x, μ) = φ(∫K dμ)` of p. 39). Open-loop local controls (§5.4) and Lipschitz local feedbacks
(§5.5) are both policies (`na_openLoop_step_lip`, `na_feedback_step_lip`).

* the single agent against a deterministic aggregate path `ā` (5.29)–(5.31): `na_traj`,
  `na_Jsingle`; the `N`-player game (5.27)–(5.28): `na_Ytraj`, `na_agg`, `na_JN`;
* hypotheses `na_DTHyp`: transitions Lipschitz in `(x, a)` uniformly over admissible policies,
  costs Lipschitz and bounded, `K` Lipschitz and bounded by `B`, measurability; a proved instance
  `na_dtHyp_example`;
* the replicas (5.33): player `j`'s trajectory against `ā` under his own policy, driven by his own
  block, is independent across players; their aggregate deviates from `ā` by at most
  `r_N = B/√(N − 1) + 2B/(N − 1)` in mean when all but at most one use `ĉ` and `ā` is consistent
  (`ā_t = E K(x̂_t)`, the mean field equilibrium (2.8)) (`na_agg_replicas_le`);
* the discrete Gronwall step: `E‖yⁱ_t − xⁱ_t‖ ≤ β_t` with `β_{t+1} = (L_x + L_a L_K)β_t + L_a r_N`
  (`na_error_le`) — the estimates of pp. 38–41;
* (5.36) and p. 42: `|J^{N,i} − J| ≤ Γ_N` (`eq_5_36`);
* **the ε-Nash theorem** (`na_epsNash`, `na_epsNash_rate`): if `ĉ` is optimal for the single
  agent against a consistent `ā`, then all using `ĉ` is a `2Γ_N`-Nash equilibrium among admissible
  policies, `Γ_N ≤ C · 3B/√(N − 1)` with `C` independent of `N` and of the deviation.

The bound is uniform over deviations because the deviator enters the others' aggregate only
through `K`, bounded by `B` (the book's sketch does not address uniformity).
-/

namespace BFY.NashApproximation

open MeasureTheory ProbabilityTheory

/-- BFY, (5.27)–(5.31), pp. 37–38 [level (a)]: the data of the discrete-time model: initial state
`x₀(w)`, transition `step c t w x a`, running cost `cost c t w x a`, terminal cost `term x a`, and
the interaction kernel `K` (the aggregate is `(N − 1)⁻¹ Σ_{j ≠ i} K(xʲ)`). -/
structure na_DTModel (W E Pol : Type*) where
  /-- initial state as a function of the player's block -/
  x0 : W → E
  /-- transition -/
  step : Pol → ℕ → W → E → ℝ → E
  /-- running cost -/
  cost : Pol → ℕ → W → E → ℝ → ℝ
  /-- terminal cost -/
  term : E → ℝ → ℝ
  /-- interaction kernel -/
  K : E → ℝ

/-- BFY, (5.29)–(5.30), p. 37 [level (a)]: the single agent's trajectory under policy `c`
against the deterministic aggregate path `ā`. -/
def na_traj {W E Pol : Type*} (M : na_DTModel W E Pol) (c : Pol) (abar : ℕ → ℝ) (w : W) :
    ℕ → E
  | 0 => M.x0 w
  | t + 1 => M.step c t w (na_traj M c abar w t) (abar t)

/-- BFY, (5.27), p. 37 [level (a)]: the aggregate of the others, `(N − 1)⁻¹ Σ_{j ≠ i} K(yʲ)`. -/
noncomputable def na_agg {W E Pol : Type*} (M : na_DTModel W E Pol) {N : ℕ} (y : Fin N → E)
    (i : Fin N) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, M.K (y j)

/-- BFY, (5.27), (5.35), (5.38)–(5.39), pp. 37–40 [level (a)]: the `N`-player trajectories under
the policy profile `prof`, given the players' blocks `w`. -/
noncomputable def na_Ytraj {W E Pol : Type*} (M : na_DTModel W E Pol) {N : ℕ}
    (prof : Fin N → Pol) (w : Fin N → W) : ℕ → Fin N → E
  | 0 => fun i => M.x0 (w i)
  | t + 1 => fun i => M.step (prof i) t (w i) (na_Ytraj M prof w t i)
      (na_agg M (na_Ytraj M prof w t) i)

/-- BFY, (5.31), p. 38 [level (a)]: the single agent's realised cost against `ā`. -/
noncomputable def na_Jsingle {W E Pol : Type*} (M : na_DTModel W E Pol) (c : Pol)
    (abar : ℕ → ℝ) (T : ℕ) (w : W) : ℝ :=
  ∑ t ∈ Finset.range T, M.cost c t w (na_traj M c abar w t) (abar t) +
    M.term (na_traj M c abar w T) (abar T)

/-- BFY, (5.28), p. 37 [level (a)]: player `i`'s realised cost in the `N`-player game. -/
noncomputable def na_JN {W E Pol : Type*} (M : na_DTModel W E Pol) {N : ℕ} (prof : Fin N → Pol)
    (T : ℕ) (i : Fin N) (w : Fin N → W) : ℝ :=
  ∑ t ∈ Finset.range T, M.cost (prof i) t (w i) (na_Ytraj M prof w t i)
      (na_agg M (na_Ytraj M prof w t) i) +
    M.term (na_Ytraj M prof w T i) (na_agg M (na_Ytraj M prof w T) i)

/-- BFY, pp. 39–41 [level (a)]: the error bound `β_0 = 0`,
`β_{t+1} = (L_x + L_a L_K) β_t + L_a r` (discrete Gronwall). -/
def na_beta (Lx La LK r : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (Lx + La * LK) * na_beta Lx La LK r t + La * r

/-- BFY, (5.36), p. 40 [level (a)]: the cost error
`Γ = Σ_{t<T} L_f((1 + L_K)β_t + r) + L_h((1 + L_K)β_T + r)`. -/
def na_Gamma (Lx La Lf Lh LK r : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, Lf * ((1 + LK) * na_beta Lx La LK r t + r) +
    Lh * ((1 + LK) * na_beta Lx La LK r T + r)

/-- BFY, p. 39 [level (a)]: the fluctuation size `r_N = B/√(N − 1) + 2B/(N − 1)`. -/
noncomputable def na_rN (B : ℝ) (N : ℕ) : ℝ := B / √((N : ℝ) - 1) + 2 * B / ((N : ℝ) - 1)

variable {W E Pol : Type*} [MeasurableSpace W] [NormedAddCommGroup E] [MeasurableSpace E]

/-- BFY, §5.4, pp. 37–41 [level (a)]: **the standing hypotheses** for the policies in `adm`:
transitions `L_x`-Lipschitz in the state and `L_a`-Lipschitz in the aggregate; running and terminal
costs Lipschitz (`L_f`, `L_h`) and bounded by `Mc`; `K` `L_K`-Lipschitz and bounded by `B`;
measurability. -/
structure na_DTHyp (M : na_DTModel W E Pol) (adm : Set Pol) (Lx La Lf Lh LK B Mc : ℝ) : Prop where
  Lx_nonneg : 0 ≤ Lx
  La_nonneg : 0 ≤ La
  Lf_nonneg : 0 ≤ Lf
  Lh_nonneg : 0 ≤ Lh
  LK_nonneg : 0 ≤ LK
  B_nonneg : 0 ≤ B
  step_lip : ∀ c ∈ adm, ∀ t w x x' a a',
    ‖M.step c t w x a - M.step c t w x' a'‖ ≤ Lx * ‖x - x'‖ + La * |a - a'|
  cost_lip : ∀ c ∈ adm, ∀ t w x x' a a',
    |M.cost c t w x a - M.cost c t w x' a'| ≤ Lf * (‖x - x'‖ + |a - a'|)
  term_lip : ∀ x x' a a', |M.term x a - M.term x' a'| ≤ Lh * (‖x - x'‖ + |a - a'|)
  K_lip : ∀ x x', |M.K x - M.K x'| ≤ LK * ‖x - x'‖
  K_bdd : ∀ x, |M.K x| ≤ B
  cost_bdd : ∀ c ∈ adm, ∀ t w x a, |M.cost c t w x a| ≤ Mc
  term_bdd : ∀ x a, |M.term x a| ≤ Mc
  x0_meas : Measurable M.x0
  step_meas : ∀ c ∈ adm, ∀ t, Measurable fun p : W × E × ℝ => M.step c t p.1 p.2.1 p.2.2
  cost_meas : ∀ c ∈ adm, ∀ t, Measurable fun p : W × E × ℝ => M.cost c t p.1 p.2.1 p.2.2
  term_meas : Measurable fun p : E × ℝ => M.term p.1 p.2
  K_meas : Measurable M.K

omit [MeasurableSpace W] [MeasurableSpace E] in
/-- BFY, §5.4, p. 37 [level (a)]: **open-loop local controls are policies.** If
`F(x, a, v, ξ)` is `L_x`-Lipschitz in `x` and `L_a`-Lipschitz in `a` uniformly in the control `v`
and the noise `ξ`, then the policy "play `v_t(w)`" has an `(L_x, L_a)`-Lipschitz transition. -/
theorem na_openLoop_step_lip {V Ξ : Type*} (F : E → ℝ → V → Ξ → E) (Lx La : ℝ)
    (hF : ∀ x x' a a' v ξ, ‖F x a v ξ - F x' a' v ξ‖ ≤ Lx * ‖x - x'‖ + La * |a - a'|)
    (v : ℕ → W → V) (ξ : ℕ → W → Ξ) (t : ℕ) (w : W) (x x' : E) (a a' : ℝ) :
    ‖F x a (v t w) (ξ t w) - F x' a' (v t w) (ξ t w)‖ ≤ Lx * ‖x - x'‖ + La * |a - a'| :=
  hF x x' a a' _ _

omit [MeasurableSpace W] [MeasurableSpace E] in
/-- BFY, §5.5, pp. 42–43 [level (a)]: **Lipschitz local feedbacks are policies.** If
`F(x, a, v, ξ)` is Lipschitz in `(x, a, v)` with constants `(L_x, L_a, L_v)` and the feedback
`φ_t` is `L_φ`-Lipschitz, then the closed-loop transition `x ↦ F(x, a, φ_t(x), ξ)` is
`(L_x + L_v L_φ, L_a)`-Lipschitz ("`|v̂ⁱ(ŷⁱ) − v̂ⁱ(x̂ⁱ)|` is estimated by `|ŷⁱ − x̂ⁱ|`"). -/
theorem na_feedback_step_lip {V Ξ : Type*} [SeminormedAddCommGroup V] (F : E → ℝ → V → Ξ → E)
    (Lx La Lv Lφ : ℝ) (hLv : 0 ≤ Lv)
    (hF : ∀ x x' a a' v v' ξ,
      ‖F x a v ξ - F x' a' v' ξ‖ ≤ Lx * ‖x - x'‖ + La * |a - a'| + Lv * ‖v - v'‖)
    (φ : ℕ → E → V) (hφ : ∀ t x x', ‖φ t x - φ t x'‖ ≤ Lφ * ‖x - x'‖) (ξ : ℕ → W → Ξ) (t : ℕ)
    (w : W) (x x' : E) (a a' : ℝ) :
    ‖F x a (φ t x) (ξ t w) - F x' a' (φ t x') (ξ t w)‖ ≤
      (Lx + Lv * Lφ) * ‖x - x'‖ + La * |a - a'| := by
  have h1 := hF x x' a a' (φ t x) (φ t x') (ξ t w)
  have h2 := mul_le_mul_of_nonneg_left (hφ t x x') hLv
  nlinarith

omit [MeasurableSpace W] [MeasurableSpace E] in
/-- BFY, p. 39 [level (a)]: the aggregate is Lipschitz in the others' states:
`|agg(y) − agg(y')| ≤ L_K (N − 1)⁻¹ Σ_{j ≠ i} ‖yʲ − y'ʲ‖`. -/
theorem na_agg_sub_le (M : na_DTModel W E Pol) {N : ℕ} (hN : 2 ≤ N) (LK : ℝ)
    (hK : ∀ x x', |M.K x - M.K x'| ≤ LK * ‖x - x'‖) (y y' : Fin N → E) (i : Fin N) :
    |na_agg M y i - na_agg M y' i| ≤
      LK * (((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, ‖y j - y' j‖) := by
  have hN1 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact inv_nonneg.2 (by linarith)
  rw [na_agg, na_agg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hN1,
    mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hN1
  exact Finset.sum_le_sum fun j _ => hK _ _

omit [MeasurableSpace W] [NormedAddCommGroup E] [MeasurableSpace E] in
/-- BFY, p. 39 [level (a)]: the aggregate is bounded by `B`. -/
theorem na_agg_abs_le (M : na_DTModel W E Pol) {N : ℕ} (hN : 2 ≤ N) (B : ℝ)
    (hK : ∀ x, |M.K x| ≤ B) (y : Fin N → E) (i : Fin N) : |na_agg M y i| ≤ B := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hc : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  rw [na_agg, abs_mul, abs_of_pos (inv_pos.2 hN1)]
  calc ((N : ℝ) - 1)⁻¹ * |∑ j ∈ Finset.univ.erase i, M.K (y j)|
      ≤ ((N : ℝ) - 1)⁻¹ * ∑ _j ∈ Finset.univ.erase i, B :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => hK _)) (inv_nonneg.2 hN1.le)
    _ = B := by
        rw [Finset.sum_const, nsmul_eq_mul, hc, ← mul_assoc, inv_mul_cancel₀ hN1.ne', one_mul]

/-- BFY, pp. 38–41 [level (a)]: **the pathwise error recursion.** With `zʲ` player `j`'s
trajectory against `ā` under his own policy (5.33), (5.37), and `eʲ_t = ‖yʲ_t − zʲ_t‖`:
`eⁱ_{t+1} ≤ L_x eⁱ_t + L_a (L_K (N − 1)⁻¹ Σ_{j ≠ i} eʲ_t + |agg(z_t) − ā_t|)`. -/
theorem na_error_step (M : na_DTModel W E Pol) (adm : Set Pol) {Lx La Lf Lh LK B Mc : ℝ}
    (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ} (hN : 2 ≤ N) (prof : Fin N → Pol)
    (hprof : ∀ j, prof j ∈ adm) (abar : ℕ → ℝ) (w : Fin N → W) (t : ℕ) (i : Fin N) :
    ‖na_Ytraj M prof w (t + 1) i - na_traj M (prof i) abar (w i) (t + 1)‖ ≤
      Lx * ‖na_Ytraj M prof w t i - na_traj M (prof i) abar (w i) t‖ +
        La * (LK * (((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i,
          ‖na_Ytraj M prof w t j - na_traj M (prof j) abar (w j) t‖) +
          |na_agg M (fun j => na_traj M (prof j) abar (w j) t) i - abar t|) := by
  have h1 := H.step_lip (prof i) (hprof i) t (w i) (na_Ytraj M prof w t i)
    (na_traj M (prof i) abar (w i) t) (na_agg M (na_Ytraj M prof w t) i) (abar t)
  have h2 := na_agg_sub_le M hN LK H.K_lip (na_Ytraj M prof w t)
    (fun j => na_traj M (prof j) abar (w j) t) i
  have h3 := abs_sub_le (na_agg M (na_Ytraj M prof w t) i)
    (na_agg M (fun j => na_traj M (prof j) abar (w j) t) i) (abar t)
  calc ‖na_Ytraj M prof w (t + 1) i - na_traj M (prof i) abar (w i) (t + 1)‖
      ≤ Lx * ‖na_Ytraj M prof w t i - na_traj M (prof i) abar (w i) t‖ +
          La * |na_agg M (na_Ytraj M prof w t) i - abar t| := h1
    _ ≤ _ := by
        gcongr
        · exact H.La_nonneg
        · exact h3.trans (add_le_add h2 le_rfl)

variable [BorelSpace E] [SecondCountableTopology E]

omit [BorelSpace E] [SecondCountableTopology E] in
/-- BFY, (5.33), p. 38 [level (a)]: the single agent's trajectory is a measurable function of
his block. -/
theorem na_traj_measurable (M : na_DTModel W E Pol) (adm : Set Pol) {Lx La Lf Lh LK B Mc : ℝ}
    (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {c : Pol} (hc : c ∈ adm) (abar : ℕ → ℝ) (t : ℕ) :
    Measurable fun w => na_traj M c abar w t := by
  induction t with
  | zero => exact H.x0_meas
  | succ t ih =>
    exact (H.step_meas c hc t).comp (measurable_id.prodMk (ih.prodMk measurable_const))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [BorelSpace E] [SecondCountableTopology E] in
/-- BFY, (5.27), p. 37 [level (a)]: the `N`-player states are measurable. -/
theorem na_Ytraj_measurable (M : na_DTModel W E Pol) (adm : Set Pol) {Lx La Lf Lh LK B Mc : ℝ}
    (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ} (prof : Fin N → Pol)
    (hprof : ∀ j, prof j ∈ adm) (Wf : Fin N → Ω → W) (hW : ∀ j, Measurable (Wf j)) (t : ℕ) :
    ∀ i, Measurable fun ω => na_Ytraj M prof (fun j => Wf j ω) t i := by
  induction t with
  | zero => exact fun i => H.x0_meas.comp (hW i)
  | succ t ih =>
    intro i
    have hagg : Measurable fun ω => na_agg M (na_Ytraj M prof (fun j => Wf j ω) t) i :=
      (Finset.measurable_sum _ fun j _ => H.K_meas.comp (ih j)).const_mul _
    exact (H.step_meas (prof i) (hprof i) t).comp ((hW i).prodMk ((ih i).prodMk hagg))

/-- BFY, pp. 38–41 [level (a)]: the errors `eⁱ_t = ‖yⁱ_t − zⁱ_t‖` are measurable and bounded,
hence integrable. -/
theorem na_error_integrable [IsProbabilityMeasure P] (M : na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ} (hN : 2 ≤ N)
    (prof : Fin N → Pol) (hprof : ∀ j, prof j ∈ adm) (abar : ℕ → ℝ) (Wf : Fin N → Ω → W)
    (hW : ∀ j, Measurable (Wf j)) (t : ℕ) (i : Fin N) :
    Integrable (fun ω => ‖na_Ytraj M prof (fun j => Wf j ω) t i -
      na_traj M (prof i) abar (Wf i ω) t‖) P := by
  have hbd : ∀ t, ∃ C, ∀ ω i, ‖na_Ytraj M prof (fun j => Wf j ω) t i -
      na_traj M (prof i) abar (Wf i ω) t‖ ≤ C := by
    intro t
    induction t with
    | zero => exact ⟨0, fun ω i => by simp [na_Ytraj, na_traj]⟩
    | succ t ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨Lx * C + La * (B + |abar t|), fun ω i => ?_⟩
      have h1 := H.step_lip (prof i) (hprof i) t (Wf i ω)
        (na_Ytraj M prof (fun j => Wf j ω) t i) (na_traj M (prof i) abar (Wf i ω) t)
        (na_agg M (na_Ytraj M prof (fun j => Wf j ω) t) i) (abar t)
      have h2 : |na_agg M (na_Ytraj M prof (fun j => Wf j ω) t) i - abar t| ≤ B + |abar t| :=
        (abs_sub _ _).trans (add_le_add (na_agg_abs_le M hN B H.K_bdd _ i) le_rfl)
      calc _ ≤ _ := h1
        _ ≤ Lx * C + La * (B + |abar t|) := add_le_add
            (mul_le_mul_of_nonneg_left (hC ω i) H.Lx_nonneg)
            (mul_le_mul_of_nonneg_left h2 H.La_nonneg)
  obtain ⟨C, hC⟩ := hbd t
  refine Integrable.of_bound ?_ C (ae_of_all _ fun ω => ?_)
  · exact (((na_Ytraj_measurable M adm H prof hprof Wf hW t i).sub
      ((na_traj_measurable M adm H (hprof i) abar t).comp (hW i))).norm).aestronglyMeasurable
  · rw [norm_norm]
    exact hC ω i

omit [BorelSpace E] [SecondCountableTopology E] in
/-- BFY, p. 39 [level (a)]: **the replicas' aggregate is close to `ā`.** If the blocks are
independent, all policies are admissible, every player other than `i₀` uses `ĉ`, and `ā` is
consistent with `ĉ` (`E K(x̂ʲ_t) = ā_t`, the fixed point (2.8)), then
`E|agg(z_t) − ā_t| ≤ r_N = B/√(N − 1) + 2B/(N − 1)` for every player `i`. -/
theorem na_agg_replicas_le [IsProbabilityMeasure P] (M : na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ} (hN : 2 ≤ N)
    (prof : Fin N → Pol) (hprof : ∀ j, prof j ∈ adm) (chat : Pol) (i₀ : Fin N)
    (hdev : ∀ j, j ≠ i₀ → prof j = chat) (abar : ℕ → ℝ) (Wf : Fin N → Ω → W)
    (hW : ∀ j, Measurable (Wf j)) (hind : iIndepFun Wf P)
    (hcons : ∀ j t, ∫ ω, M.K (na_traj M chat abar (Wf j ω) t) ∂P = abar t) (t : ℕ) (i : Fin N) :
    ∫ ω, |na_agg M (fun j => na_traj M (prof j) abar (Wf j ω) t) i - abar t| ∂P ≤ na_rN B N := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hc : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  set Y : Fin N → Ω → ℝ := fun j ω => M.K (na_traj M (prof j) abar (Wf j ω) t) with hY
  have hgm : ∀ j, Measurable fun w => M.K (na_traj M (prof j) abar w t) := fun j =>
    H.K_meas.comp (na_traj_measurable M adm H (hprof j) abar t)
  have hYm : ∀ j, Measurable (Y j) := fun j => (hgm j).comp (hW j)
  have hYind : iIndepFun Y P := hind.comp (fun j w => M.K (na_traj M (prof j) abar w t)) hgm
  have hfl := na_integral_abs_sum_sub_le (P := P) Y (Finset.univ.erase i) (fun j _ => hYm j) B
    H.B_nonneg (fun j _ ω => H.K_bdd _) (fun j _ k _ hjk => hYind.indepFun hjk)
  rw [hc] at hfl
  -- the means: `ā` except possibly for the deviator
  have hmean : ∀ j, |∫ ω, Y j ω ∂P - abar t| ≤ if j = i₀ then 2 * B else 0 := by
    intro j
    by_cases hj : j = i₀
    · simp only [hj, ite_true]
      have hb1 : |∫ ω, Y i₀ ω ∂P| ≤ B := by
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ ω, |Y i₀ ω| ∂P ≤ ∫ _ : Ω, B ∂P :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
                (ae_of_all _ fun ω => H.K_bdd _)
          _ = B := by simp
      have hb2 : |abar t| ≤ B := by
        rw [← hcons i₀ t]
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ ω, |M.K (na_traj M chat abar (Wf i₀ ω) t)| ∂P ≤ ∫ _ : Ω, B ∂P :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
                (ae_of_all _ fun ω => H.K_bdd _)
          _ = B := by simp
      calc |∫ ω, Y i₀ ω ∂P - abar t| ≤ |∫ ω, Y i₀ ω ∂P| + |abar t| := abs_sub _ _
        _ ≤ 2 * B := by linarith
    · simp only [hj, ite_false, abs_nonpos_iff, sub_eq_zero, hY, hdev j hj]
      exact hcons j t
  have hmsum : |∑ j ∈ Finset.univ.erase i, (∫ ω, Y j ω ∂P - abar t)| ≤ 2 * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hmean j).trans ?_
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · linarith [H.B_nonneg]
  have hpt : ∀ ω, |na_agg M (fun j => na_traj M (prof j) abar (Wf j ω) t) i - abar t| ≤
      ((N : ℝ) - 1)⁻¹ * (|∑ j ∈ Finset.univ.erase i, (Y j ω - ∫ ω', Y j ω' ∂P)| + 2 * B) := by
    intro ω
    have e : na_agg M (fun j => na_traj M (prof j) abar (Wf j ω) t) i - abar t =
        ((N : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i, (Y j ω - ∫ ω', Y j ω' ∂P) +
          ∑ j ∈ Finset.univ.erase i, (∫ ω', Y j ω' ∂P - abar t)) := by
      rw [← Finset.sum_add_distrib]
      simp only [sub_add_sub_cancel]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hN1.ne', one_mul, na_agg]
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hN1)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl hmsum))
      (inv_nonneg.2 hN1.le)
  have hint : Integrable (fun ω => ((N : ℝ) - 1)⁻¹ *
      (|∑ j ∈ Finset.univ.erase i, (Y j ω - ∫ ω', Y j ω' ∂P)| + 2 * B)) P := by
    refine ((Integrable.abs (integrable_finsetSum _ fun j _ => ?_)).add
      (integrable_const _)).const_mul _
    exact (Integrable.of_bound (hYm j).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact H.K_bdd _)).sub (integrable_const _)
  calc ∫ ω, |na_agg M (fun j => na_traj M (prof j) abar (Wf j ω) t) i - abar t| ∂P
      ≤ ∫ ω, ((N : ℝ) - 1)⁻¹ *
          (|∑ j ∈ Finset.univ.erase i, (Y j ω - ∫ ω', Y j ω' ∂P)| + 2 * B) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hint (ae_of_all _ hpt)
    _ = ((N : ℝ) - 1)⁻¹ * (∫ ω, |∑ j ∈ Finset.univ.erase i, (Y j ω - ∫ ω', Y j ω' ∂P)| ∂P +
          2 * B) := by
        rw [integral_const_mul, integral_add _ (integrable_const _), integral_const,
          probReal_univ, one_smul]
        exact Integrable.abs (integrable_finsetSum _ fun j _ =>
          (Integrable.of_bound (hYm j).aestronglyMeasurable B
            (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact H.K_bdd _)).sub
            (integrable_const _))
    _ ≤ ((N : ℝ) - 1)⁻¹ * (B * √((N : ℝ) - 1) + 2 * B) :=
        mul_le_mul_of_nonneg_left (add_le_add hfl le_rfl) (inv_nonneg.2 hN1.le)
    _ = na_rN B N := by
        have hs : √((N : ℝ) - 1) ≠ 0 := Real.sqrt_ne_zero'.2 hN1
        rw [na_rN, show ((N : ℝ) - 1)⁻¹ = (√((N : ℝ) - 1))⁻¹ * (√((N : ℝ) - 1))⁻¹ by
          rw [← mul_inv, Real.mul_self_sqrt hN1.le]]
        field_simp
        linear_combination (-2 * B) * Real.mul_self_sqrt hN1.le

omit [BorelSpace E] [SecondCountableTopology E] in
/-- BFY, pp. 38–41 [level (a)]: the replicas' aggregate deviation `|agg(z_t) − ā_t|` is
integrable. -/
theorem na_aggdev_integrable [IsProbabilityMeasure P] (M : na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ} (hN : 2 ≤ N)
    (prof : Fin N → Pol) (hprof : ∀ j, prof j ∈ adm) (abar : ℕ → ℝ) (Wf : Fin N → Ω → W)
    (hW : ∀ j, Measurable (Wf j)) (t : ℕ) (i : Fin N) :
    Integrable (fun ω => |na_agg M (fun j => na_traj M (prof j) abar (Wf j ω) t) i - abar t|)
      P := by
  have hm : Measurable fun ω => na_agg M (fun j => na_traj M (prof j) abar (Wf j ω) t) i :=
    (Finset.measurable_sum _ fun j _ => H.K_meas.comp
      ((na_traj_measurable M adm H (hprof j) abar t).comp (hW j))).const_mul _
  refine Integrable.of_bound
    (continuous_abs.measurable.comp (hm.sub measurable_const)).aestronglyMeasurable
    (B + |abar t|) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (abs_sub _ _).trans (add_le_add (na_agg_abs_le M hN B H.K_bdd _ i) le_rfl)

/-- BFY, pp. 38–41 [level (a)]: **the discrete Gronwall estimate**: when all but at most one
player use `ĉ` and `ā` is consistent, `E‖yⁱ_t − zⁱ_t‖ ≤ β_t` for every player, with
`β_{t+1} = (L_x + L_a L_K)β_t + L_a r_N` ("`x̂ⁱ(t)` approximates `yⁱ(t)`"). -/
theorem na_error_le [IsProbabilityMeasure P] (M : na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ} (hN : 2 ≤ N)
    (prof : Fin N → Pol) (hprof : ∀ j, prof j ∈ adm) (chat : Pol) (i₀ : Fin N)
    (hdev : ∀ j, j ≠ i₀ → prof j = chat) (abar : ℕ → ℝ) (Wf : Fin N → Ω → W)
    (hW : ∀ j, Measurable (Wf j)) (hind : iIndepFun Wf P)
    (hcons : ∀ j t, ∫ ω, M.K (na_traj M chat abar (Wf j ω) t) ∂P = abar t) (t : ℕ) :
    ∀ i, ∫ ω, ‖na_Ytraj M prof (fun j => Wf j ω) t i - na_traj M (prof i) abar (Wf i ω) t‖ ∂P ≤
      na_beta Lx La LK (na_rN B N) t := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  induction t with
  | zero => intro i; simp [na_Ytraj, na_traj, na_beta]
  | succ t ih =>
    intro i
    have hci : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    set e : Fin N → Ω → ℝ := fun j ω =>
      ‖na_Ytraj M prof (fun j => Wf j ω) t j - na_traj M (prof j) abar (Wf j ω) t‖ with he
    set ρ : Ω → ℝ := fun ω =>
      |na_agg M (fun j => na_traj M (prof j) abar (Wf j ω) t) i - abar t| with hρ
    have hei : ∀ j, Integrable (e j) P := fun j =>
      na_error_integrable M adm H hN prof hprof abar Wf hW t j
    have hρi : Integrable ρ P := na_aggdev_integrable M adm H hN prof hprof abar Wf hW t i
    have hsumi : Integrable (fun ω => ∑ j ∈ Finset.univ.erase i, e j ω) P :=
      integrable_finsetSum _ fun j _ => hei j
    have hA : Integrable (fun ω => LK * (((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, e j ω)) P :=
      (hsumi.const_mul _).const_mul _
    have hrhs : Integrable (fun ω => Lx * e i ω + La * (LK * (((N : ℝ) - 1)⁻¹ *
        ∑ j ∈ Finset.univ.erase i, e j ω) + ρ ω)) P :=
      ((hei i).const_mul _).add ((hA.add hρi).const_mul _)
    have hp : ∀ ω, ‖na_Ytraj M prof (fun j => Wf j ω) (t + 1) i -
        na_traj M (prof i) abar (Wf i ω) (t + 1)‖ ≤ Lx * e i ω + La * (LK * (((N : ℝ) - 1)⁻¹ *
        ∑ j ∈ Finset.univ.erase i, e j ω) + ρ ω) := fun ω =>
      na_error_step M adm H hN prof hprof abar (fun j => Wf j ω) t i
    have hρle := na_agg_replicas_le M adm H hN prof hprof chat i₀ hdev abar Wf hW hind hcons t i
    calc ∫ ω, ‖na_Ytraj M prof (fun j => Wf j ω) (t + 1) i -
          na_traj M (prof i) abar (Wf i ω) (t + 1)‖ ∂P
        ≤ ∫ ω, (Lx * e i ω + La * (LK * (((N : ℝ) - 1)⁻¹ *
            ∑ j ∈ Finset.univ.erase i, e j ω) + ρ ω)) ∂P :=
          integral_mono (na_error_integrable M adm H hN prof hprof abar Wf hW (t + 1) i) hrhs hp
      _ = Lx * ∫ ω, e i ω ∂P + La * (LK * (((N : ℝ) - 1)⁻¹ *
            ∑ j ∈ Finset.univ.erase i, ∫ ω, e j ω ∂P) + ∫ ω, ρ ω ∂P) := by
          have h1 : Integrable (fun ω => Lx * e i ω) P := (hei i).const_mul _
          have h2 : Integrable (fun ω => La * (LK * (((N : ℝ) - 1)⁻¹ *
              ∑ j ∈ Finset.univ.erase i, e j ω) + ρ ω)) P := (hA.add hρi).const_mul _
          rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_add hA hρi,
            integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hei j]
      _ ≤ Lx * na_beta Lx La LK (na_rN B N) t + La * (LK * (((N : ℝ) - 1)⁻¹ *
            ∑ _j ∈ Finset.univ.erase i, na_beta Lx La LK (na_rN B N) t) + na_rN B N) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih i) H.Lx_nonneg)
            (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ih j)
                (inv_nonneg.2 hN1.le)) H.LK_nonneg) hρle) H.La_nonneg)
      _ = na_beta Lx La LK (na_rN B N) (t + 1) := by
          have hk : ((N : ℝ) - 1)⁻¹ * (((N : ℝ) - 1) * na_beta Lx La LK (na_rN B N) t) =
              na_beta Lx La LK (na_rN B N) t := by
            rw [← mul_assoc, inv_mul_cancel₀ hN1.ne', one_mul]
          rw [Finset.sum_const, nsmul_eq_mul, hci, hk, na_beta]
          ring

omit [BorelSpace E] [SecondCountableTopology E] in
/-- BFY, (5.28), p. 37 [level (a)]: the `N`-player cost is measurable and bounded, hence
integrable. -/
theorem na_JN_integrable [IsProbabilityMeasure P] (M : na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ}
    (prof : Fin N → Pol) (hprof : ∀ j, prof j ∈ adm) (Wf : Fin N → Ω → W)
    (hW : ∀ j, Measurable (Wf j)) (T : ℕ) (i : Fin N) :
    Integrable (fun ω => na_JN M prof T i (fun j => Wf j ω)) P := by
  have hY := na_Ytraj_measurable M adm H prof hprof Wf hW
  have hagg : ∀ t, Measurable fun ω => na_agg M (na_Ytraj M prof (fun j => Wf j ω) t) i :=
    fun t => (Finset.measurable_sum _ fun j _ => H.K_meas.comp (hY t j)).const_mul _
  have hm : Measurable fun ω => na_JN M prof T i (fun j => Wf j ω) :=
    (Finset.measurable_sum _ fun t _ => (H.cost_meas (prof i) (hprof i) t).comp
      ((hW i).prodMk ((hY t i).prodMk (hagg t)))).add
      (H.term_meas.comp ((hY T i).prodMk (hagg T)))
  refine Integrable.of_bound hm.aestronglyMeasurable (T * Mc + Mc) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, na_JN]
  refine (abs_add_le _ _).trans (add_le_add ?_ (H.term_bdd _ _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ Finset.range T, |M.cost (prof i) t (Wf i ω) _ _|
      ≤ ∑ _t ∈ Finset.range T, Mc :=
        Finset.sum_le_sum fun t _ => H.cost_bdd (prof i) (hprof i) _ _ _ _
    _ = T * Mc := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

omit [BorelSpace E] [SecondCountableTopology E] in
/-- BFY, (5.31), p. 38 [level (a)]: the single agent's cost is measurable and bounded, hence
integrable. -/
theorem na_Jsingle_integrable [IsProbabilityMeasure P] (M : na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {c : Pol} (hc : c ∈ adm)
    (abar : ℕ → ℝ) (X : Ω → W) (hX : Measurable X) (T : ℕ) :
    Integrable (fun ω => na_Jsingle M c abar T (X ω)) P := by
  have hz := fun t => (na_traj_measurable M adm H hc abar t).comp hX
  have hm : Measurable fun ω => na_Jsingle M c abar T (X ω) :=
    (Finset.measurable_sum _ fun t _ => (H.cost_meas c hc t).comp
      (hX.prodMk ((hz t).prodMk measurable_const))).add
      (H.term_meas.comp ((hz T).prodMk measurable_const))
  refine Integrable.of_bound hm.aestronglyMeasurable (T * Mc + Mc) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, na_Jsingle]
  refine (abs_add_le _ _).trans (add_le_add ?_ (H.term_bdd _ _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ Finset.range T, |M.cost c t (X ω) _ _|
      ≤ ∑ _t ∈ Finset.range T, Mc := Finset.sum_le_sum fun t _ => H.cost_bdd c hc _ _ _ _
    _ = T * Mc := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- BFY, (5.36), p. 40, and the display before it, p. 42 [level (a)]: **the `N`-player cost is
close to the mean field cost**: when all but at most one player use `ĉ` and `ā` is consistent,
`|E J^{N,i} − E J(policy of i)| ≤ Γ_N = Σ_{t<T} L_f((1 + L_K)β_t + r_N) + L_h((1 + L_K)β_T + r_N)`
for every player `i`. -/
theorem eq_5_36 [IsProbabilityMeasure P] (M : na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ} (hN : 2 ≤ N)
    (prof : Fin N → Pol) (hprof : ∀ j, prof j ∈ adm) (chat : Pol) (i₀ : Fin N)
    (hdev : ∀ j, j ≠ i₀ → prof j = chat) (abar : ℕ → ℝ) (Wf : Fin N → Ω → W)
    (hW : ∀ j, Measurable (Wf j)) (hind : iIndepFun Wf P)
    (hcons : ∀ j t, ∫ ω, M.K (na_traj M chat abar (Wf j ω) t) ∂P = abar t) (T : ℕ) (i : Fin N) :
    |∫ ω, na_JN M prof T i (fun j => Wf j ω) ∂P -
        ∫ ω, na_Jsingle M (prof i) abar T (Wf i ω) ∂P| ≤
      na_Gamma Lx La Lf Lh LK (na_rN B N) T := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hci : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  set r := na_rN B N with hr
  set β := na_beta Lx La LK r with hβ
  set e : ℕ → Fin N → Ω → ℝ := fun t j ω =>
    ‖na_Ytraj M prof (fun j => Wf j ω) t j - na_traj M (prof j) abar (Wf j ω) t‖ with he
  set ρ : ℕ → Ω → ℝ := fun t ω =>
    |na_agg M (fun j => na_traj M (prof j) abar (Wf j ω) t) i - abar t| with hρ
  -- the pathwise bound on one period's cost difference
  set D : ℕ → Ω → ℝ := fun t ω =>
    e t i ω + (LK * (((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, e t j ω) + ρ t ω) with hD
  have hagg : ∀ t ω, |na_agg M (na_Ytraj M prof (fun j => Wf j ω) t) i - abar t| ≤
      LK * (((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, e t j ω) + ρ t ω := fun t ω =>
    (abs_sub_le _ (na_agg M (fun j => na_traj M (prof j) abar (Wf j ω) t) i) _).trans
      (add_le_add (na_agg_sub_le M hN LK H.K_lip _ _ i) le_rfl)
  have hDi : ∀ t, Integrable (D t) P := fun t =>
    (na_error_integrable M adm H hN prof hprof abar Wf hW t i).add
      (((integrable_finsetSum _ fun j _ =>
        na_error_integrable M adm H hN prof hprof abar Wf hW t j).const_mul _).const_mul _ |>.add
        (na_aggdev_integrable M adm H hN prof hprof abar Wf hW t i))
  have hDle : ∀ t, ∫ ω, D t ω ∂P ≤ (1 + LK) * β t + r := by
    intro t
    have hE := na_error_le M adm H hN prof hprof chat i₀ hdev abar Wf hW hind hcons t
    have hR := na_agg_replicas_le M adm H hN prof hprof chat i₀ hdev abar Wf hW hind hcons t i
    have hei : ∀ j, Integrable (e t j) P := fun j =>
      na_error_integrable M adm H hN prof hprof abar Wf hW t j
    have hA : Integrable (fun ω => LK * (((N : ℝ) - 1)⁻¹ *
        ∑ j ∈ Finset.univ.erase i, e t j ω)) P :=
      ((integrable_finsetSum _ fun j _ => hei j).const_mul _).const_mul _
    have hρi := na_aggdev_integrable (P := P) M adm H hN prof hprof abar Wf hW t i
    have h2 : Integrable (fun ω => LK * (((N : ℝ) - 1)⁻¹ *
        ∑ j ∈ Finset.univ.erase i, e t j ω) + ρ t ω) P := hA.add hρi
    rw [hD, integral_add (hei i) h2, integral_add hA hρi, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ => hei j]
    calc ∫ ω, e t i ω ∂P + (LK * (((N : ℝ) - 1)⁻¹ *
          ∑ j ∈ Finset.univ.erase i, ∫ ω, e t j ω ∂P) + ∫ ω, ρ t ω ∂P)
        ≤ β t + (LK * (((N : ℝ) - 1)⁻¹ * ∑ _j ∈ Finset.univ.erase i, β t) + r) :=
          add_le_add (hE i) (add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hE j)
              (inv_nonneg.2 hN1.le)) H.LK_nonneg) hR)
      _ = (1 + LK) * β t + r := by
          have hk : ((N : ℝ) - 1)⁻¹ * (((N : ℝ) - 1) * β t) = β t := by
            rw [← mul_assoc, inv_mul_cancel₀ hN1.ne', one_mul]
          rw [Finset.sum_const, nsmul_eq_mul, hci, hk]
          ring
  have hpt : ∀ ω, |na_JN M prof T i (fun j => Wf j ω) - na_Jsingle M (prof i) abar T (Wf i ω)| ≤
      ∑ t ∈ Finset.range T, Lf * D t ω + Lh * D T ω := by
    intro ω
    rw [na_JN, na_Jsingle, add_sub_add_comm, ← Finset.sum_sub_distrib]
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun t _ => ?_)) ?_)
    · refine (H.cost_lip (prof i) (hprof i) t (Wf i ω) _ _ _ _).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hagg t ω)) H.Lf_nonneg
    · refine (H.term_lip _ _ _ _).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hagg T ω)) H.Lh_nonneg
  have hJ1 := na_JN_integrable (P := P) M adm H prof hprof Wf hW T i
  have hJ2 := na_Jsingle_integrable (P := P) M adm H (hprof i) abar (Wf i) (hW i) T
  have hRi : Integrable (fun ω => ∑ t ∈ Finset.range T, Lf * D t ω + Lh * D T ω) P :=
    (integrable_finsetSum _ fun t _ => (hDi t).const_mul _).add ((hDi T).const_mul _)
  rw [← integral_sub hJ1 hJ2]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (hJ1.sub hJ2).abs hRi hpt).trans ?_
  rw [integral_add (integrable_finsetSum _ fun t _ => (hDi t).const_mul _) ((hDi T).const_mul _),
    integral_finsetSum _ fun t _ => (hDi t).const_mul _, integral_const_mul, na_Gamma]
  simp only [integral_const_mul]
  gcongr with t
  · exact H.Lf_nonneg
  · exact hDle t
  · exact H.Lh_nonneg
  · exact hDle T

/-- BFY, (5.37)–(5.39) and p. 42 [level (a)]: **the ε-Nash theorem.** Let the players' blocks
`Wʲ` be independent, `ĉ` admissible, `ā` consistent with `ĉ` (`E K(x̂ʲ_t) = ā_t`), and `ĉ` optimal
for the single agent against `ā` among admissible policies (5.32). Then all players using `ĉ` is a
`2Γ_N`-Nash equilibrium of the `N`-player game (5.28) among admissible policies: for every
player `i` and every admissible deviation `c`, `J^{N,i}(ĉ, …, ĉ) ≤ J^{N,i}(c, ĉ_{−i}) + 2Γ_N`.
The bound does not depend on the deviation. -/
theorem na_epsNash [IsProbabilityMeasure P] (M : na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ} (hN : 2 ≤ N)
    (chat : Pol) (hchat : chat ∈ adm) (abar : ℕ → ℝ) (Wf : Fin N → Ω → W)
    (hW : ∀ j, Measurable (Wf j)) (hind : iIndepFun Wf P)
    (hcons : ∀ j t, ∫ ω, M.K (na_traj M chat abar (Wf j ω) t) ∂P = abar t) (T : ℕ)
    (hopt : ∀ i, ∀ c ∈ adm, ∫ ω, na_Jsingle M chat abar T (Wf i ω) ∂P ≤
      ∫ ω, na_Jsingle M c abar T (Wf i ω) ∂P) :
    na_IsEpsNash (fun prof i => ∫ ω, na_JN M prof T i (fun j => Wf j ω) ∂P) adm
      (2 * na_Gamma Lx La Lf Lh LK (na_rN B N) T) (fun _ => chat) := by
  intro i c hc
  have h0 := eq_5_36 M adm H hN (fun _ => chat) (fun _ => hchat) chat i (fun _ _ => rfl) abar
    Wf hW hind hcons T i
  have hprof1 : ∀ j, Function.update (fun _ : Fin N => chat) i c j ∈ adm := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact hc
    · rw [Function.update_of_ne hj]; exact hchat
  have h1 := eq_5_36 M adm H hN (Function.update (fun _ => chat) i c) hprof1 chat i
    (fun j hj => Function.update_of_ne hj _ _) abar Wf hW hind hcons T i
  rw [Function.update_self] at h1
  have ho := hopt i c hc
  have a0 := (abs_le.1 h0).2
  have a1 := (abs_le.1 h1).1
  simp only at a0 a1 ⊢
  linarith

/-- BFY, p. 42 [level (a)]: the error bound `β` is linear in `r`. -/
theorem na_beta_linear (Lx La LK r : ℝ) (t : ℕ) :
    na_beta Lx La LK r t = r * na_beta Lx La LK 1 t := by
  induction t with
  | zero => simp [na_beta]
  | succ t ih => rw [na_beta, na_beta, ih]; ring

/-- BFY, p. 42 [level (a)]: `Γ` is linear in `r`: `Γ(r) = r Γ(1)`. -/
theorem na_Gamma_linear (Lx La Lf Lh LK r : ℝ) (T : ℕ) :
    na_Gamma Lx La Lf Lh LK r T = r * na_Gamma Lx La Lf Lh LK 1 T := by
  unfold na_Gamma
  rw [mul_add r, Finset.mul_sum]
  simp only [na_beta_linear Lx La LK r]
  congr 1
  · exact Finset.sum_congr rfl fun t _ => by ring
  · ring

/-- BFY, p. 42 [level (a)]: `β(1)` and `Γ(1)` are nonnegative for nonnegative constants. -/
theorem na_Gamma_one_nonneg {Lx La Lf Lh LK : ℝ} (hx : 0 ≤ Lx) (ha : 0 ≤ La) (hf : 0 ≤ Lf)
    (hh : 0 ≤ Lh) (hk : 0 ≤ LK) (T : ℕ) : 0 ≤ na_Gamma Lx La Lf Lh LK 1 T := by
  have hb : ∀ t, 0 ≤ na_beta Lx La LK 1 t := by
    intro t
    induction t with
    | zero => simp [na_beta]
    | succ t ih => rw [na_beta]; positivity
  unfold na_Gamma
  have := hb T
  refine add_nonneg (Finset.sum_nonneg fun t _ => ?_) ?_
  · have := hb t
    positivity
  · positivity

/-- BFY, p. 39 [level (a)]: `r_N ≤ 3B/√(N − 1)` for `N ≥ 2`. -/
theorem na_rN_le {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 2 ≤ N) :
    na_rN B N ≤ 3 * B / √((N : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  have hs : 0 < √((N : ℝ) - 1) := Real.sqrt_pos.2 (by linarith)
  have hsle : √((N : ℝ) - 1) ≤ (N : ℝ) - 1 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h3 : 2 * B / ((N : ℝ) - 1) ≤ 2 * B / √((N : ℝ) - 1) :=
    div_le_div_of_nonneg_left (by linarith) hs hsle
  rw [na_rN]
  calc B / √((N : ℝ) - 1) + 2 * B / ((N : ℝ) - 1) ≤ B / √((N : ℝ) - 1) + 2 * B / √((N : ℝ) - 1) :=
        add_le_add le_rfl h3
    _ = 3 * B / √((N : ℝ) - 1) := by ring

/-- BFY, p. 42 [level (a)]: **the ε-Nash theorem with the rate `C/√(N − 1)`**: under the
hypotheses of `na_epsNash`, all using `ĉ` is an ε-Nash equilibrium among admissible policies with
`ε = 6 B Γ(1)/√(N − 1)`, where `Γ(1)` depends only on `T` and the Lipschitz constants — not on
`N` and not on the deviation. -/
theorem na_epsNash_rate [IsProbabilityMeasure P] (M : na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ} (hN : 2 ≤ N)
    (chat : Pol) (hchat : chat ∈ adm) (abar : ℕ → ℝ) (Wf : Fin N → Ω → W)
    (hW : ∀ j, Measurable (Wf j)) (hind : iIndepFun Wf P)
    (hcons : ∀ j t, ∫ ω, M.K (na_traj M chat abar (Wf j ω) t) ∂P = abar t) (T : ℕ)
    (hopt : ∀ i, ∀ c ∈ adm, ∫ ω, na_Jsingle M chat abar T (Wf i ω) ∂P ≤
      ∫ ω, na_Jsingle M c abar T (Wf i ω) ∂P) :
    na_IsEpsNash (fun prof i => ∫ ω, na_JN M prof T i (fun j => Wf j ω) ∂P) adm
      (6 * B * na_Gamma Lx La Lf Lh LK 1 T / √((N : ℝ) - 1)) (fun _ => chat) := by
  refine (na_epsNash M adm H hN chat hchat abar Wf hW hind hcons T hopt).mono ?_
  rw [na_Gamma_linear]
  have hg := na_Gamma_one_nonneg H.Lx_nonneg H.La_nonneg H.Lf_nonneg H.Lh_nonneg H.LK_nonneg T
  have hr := na_rN_le H.B_nonneg hN
  calc 2 * (na_rN B N * na_Gamma Lx La Lf Lh LK 1 T)
      ≤ 2 * (3 * B / √((N : ℝ) - 1) * na_Gamma Lx La Lf Lh LK 1 T) := by gcongr
    _ = 6 * B * na_Gamma Lx La Lf Lh LK 1 T / √((N : ℝ) - 1) := by ring

/-- The clamp `K(x) = max(min(x, 1), −1)` used in the example. -/
noncomputable def na_exK (x : ℝ) : ℝ := max (min x 1) (-1)

/-- The example model: `x_{t+1} = x_t/2 + a_t/2 + 1_{c}`, running cost `1_{c}`, no terminal cost,
`K` the clamp; players own no randomness (`W = Unit`). -/
noncomputable def na_exModel : na_DTModel Unit ℝ Bool where
  x0 := fun _ => 0
  step := fun c _ _ x a => x / 2 + a / 2 + if c then 1 else 0
  cost := fun c _ _ _ _ => if c then 1 else 0
  term := fun _ _ => 0
  K := na_exK

/-- BFY, §5.4 [level (a)]: **non-vacuity of `na_DTHyp`**: the example model satisfies the standing
hypotheses with `L_x = L_a = 1/2`, `L_f = L_h = 0`, `L_K = B = Mc = 1`. -/
theorem na_dtHyp_example :
    na_DTHyp na_exModel Set.univ (1 / 2) (1 / 2) 0 0 1 1 1 := by
  have hKlip : ∀ x x' : ℝ, |na_exK x - na_exK x'| ≤ 1 * ‖x - x'‖ := by
    intro x x'
    rw [one_mul, Real.norm_eq_abs, na_exK]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp
  refine ⟨by norm_num, by norm_num, le_rfl, le_rfl, by norm_num, by norm_num, ?_, ?_, ?_, hKlip,
    ?_, ?_, ?_, measurable_const, ?_, ?_, measurable_const, ?_⟩
  · intro c _ t w x x' a a'
    simp only [na_exModel, Real.norm_eq_abs]
    rw [show x / 2 + a / 2 + (if c = true then (1 : ℝ) else 0) -
      (x' / 2 + a' / 2 + if c = true then 1 else 0) = (x - x') / 2 + (a - a') / 2 by ring]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_div, abs_div, abs_two]
    ring
  · intro c _ t w x x' a a'
    simp [na_exModel]
  · intro x x' a a'
    simp [na_exModel]
  · intro x
    simp only [na_exModel, na_exK, abs_le]
    constructor
    · exact le_max_right _ _
    · exact max_le (min_le_right _ _) (by norm_num)
  · intro c _ t w x a
    simp only [na_exModel]
    split_ifs <;> norm_num
  · intro x a
    simp [na_exModel]
  · intro c _ t
    simp only [na_exModel]
    fun_prop
  · intro c _ t
    exact measurable_const
  · exact (Continuous.max (continuous_id.min continuous_const) continuous_const).measurable

/-- BFY, p. 42 [level (a)]: **non-vacuity of the ε-Nash theorem.** In the example model with any
number `N ≥ 2` of players (blocks on the product of point masses), `ā = 0` is consistent with
`ĉ = false`, `ĉ` is optimal, and so all playing `false` is a `6 Γ(1)/√(N − 1)`-Nash
equilibrium. -/
theorem na_epsNash_example {N : ℕ} (hN : 2 ≤ N) (T : ℕ) :
    na_IsEpsNash (fun prof i => ∫ ω, na_JN na_exModel prof T i (fun j => ω j)
        ∂(Measure.pi fun _ : Fin N => Measure.dirac ())) Set.univ
      (6 * 1 * na_Gamma (1 / 2) (1 / 2) 0 0 1 1 T / √((N : ℝ) - 1)) (fun _ => false) := by
  have hz : ∀ w t, na_traj na_exModel false (fun _ => 0) w t = 0 := by
    intro w t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [na_traj, ih]
      simp [na_exModel]
  refine na_epsNash_rate na_exModel Set.univ na_dtHyp_example hN false (Set.mem_univ _)
    (fun _ => 0) (fun j ω => ω j) (fun j => measurable_pi_apply j)
    (iIndepFun_pi (X := fun _ (u : Unit) => u) fun _ => measurable_id.aemeasurable) ?_ T ?_
  · intro j t
    simp only [hz]
    simp [na_exModel, na_exK]
  · intro i c _
    have h0 : ∀ w, na_Jsingle na_exModel false (fun _ => 0) T w = 0 := by
      intro w
      simp [na_Jsingle, na_exModel]
    simp only [h0, integral_zero]
    refine integral_nonneg fun ω => ?_
    simp only [na_Jsingle, na_exModel]
    refine add_nonneg (Finset.sum_nonneg fun t _ => ?_) le_rfl
    split_ifs <;> norm_num

end BFY.NashApproximation

set_option linter.style.longLine false
#print axioms BFY.NashApproximation.na_empOthers
#print axioms BFY.NashApproximation.na_empOthers_isProb
#print axioms BFY.NashApproximation.na_integral_empOthers
#print axioms BFY.NashApproximation.na_aggregate
#print axioms BFY.NashApproximation.na_lq_aggregate
#print axioms BFY.NashApproximation.na_emp
#print axioms BFY.NashApproximation.na_empOthers_singleton
#print axioms BFY.NashApproximation.na_emp_nonneg
#print axioms BFY.NashApproximation.na_emp_sum
#print axioms BFY.NashApproximation.na_IsNash
#print axioms BFY.NashApproximation.na_IsEpsNash
#print axioms BFY.NashApproximation.na_isEpsNash_zero_iff
#print axioms BFY.NashApproximation.na_IsEpsNash.mono
#print axioms BFY.NashApproximation.na_jointKernel
#print axioms BFY.NashApproximation.na_jointLaw
#print axioms BFY.NashApproximation.na_cost
#print axioms BFY.NashApproximation.na_duality
#print axioms BFY.NashApproximation.na_PhiAux
#print axioms BFY.NashApproximation.na_Phi
#print axioms BFY.NashApproximation.na_Phi_spec
#print axioms BFY.NashApproximation.eq_5_4
#print axioms BFY.NashApproximation.na_wt
#print axioms BFY.NashApproximation.na_sum_wt_mul_prod
#print axioms BFY.NashApproximation.na_wt_update
#print axioms BFY.NashApproximation.na_sum_wt_delta
#print axioms BFY.NashApproximation.na_marg
#print axioms BFY.NashApproximation.eq_5_6
#print axioms BFY.NashApproximation.na_Psi
#print axioms BFY.NashApproximation.eq_5_9
#print axioms BFY.NashApproximation.eq_5_10
#print axioms BFY.NashApproximation.eq_5_8
#print axioms BFY.NashApproximation.eq_5_8_terminal
#print axioms BFY.NashApproximation.na_empVec
#print axioms BFY.NashApproximation.na_fN
#print axioms BFY.NashApproximation.na_hN
#print axioms BFY.NashApproximation.na_hamN
#print axioms BFY.NashApproximation.eq_5_21
#print axioms BFY.NashApproximation.na_prod_erase_succAbove
#print axioms BFY.NashApproximation.na_sum_erase_succAbove
#print axioms BFY.NashApproximation.na_emp_insertNth
#print axioms BFY.NashApproximation.na_sum_wt_const_update
#print axioms BFY.NashApproximation.na_IsNMFG
#print axioms BFY.NashApproximation.na_IsNMFG.mk
#print axioms BFY.NashApproximation.na_IsNMFG.term
#print axioms BFY.NashApproximation.na_IsNMFG.hjb
#print axioms BFY.NashApproximation.na_IsNMFG.min
#print axioms BFY.NashApproximation.na_IsNMFG.init
#print axioms BFY.NashApproximation.na_IsNMFG.fp
#print axioms BFY.NashApproximation.eq_5_17
#print axioms BFY.NashApproximation.na_Psi_deviation
#print axioms BFY.NashApproximation.eq_5_19
#print axioms BFY.NashApproximation.na_isNash_of_isNMFG
#print axioms BFY.NashApproximation.na_fwd
#print axioms BFY.NashApproximation.na_argminV
#print axioms BFY.NashApproximation.na_uAux
#print axioms BFY.NashApproximation.na_nmfg_exists_uncontrolled
#print axioms BFY.NashApproximation.na_hjb_stability
#print axioms BFY.NashApproximation.na_empVec_nonneg
#print axioms BFY.NashApproximation.na_empVec_sum
#print axioms BFY.NashApproximation.eq_5_23_eq_5_26
#print axioms BFY.NashApproximation.na_empVec_tendsto_ae
#print axioms BFY.NashApproximation.eq_5_26
#print axioms BFY.NashApproximation.na_iid_exists
#print axioms BFY.NashApproximation.na_fN_tendsto
#print axioms BFY.NashApproximation.na_hN_tendsto
#print axioms BFY.NashApproximation.na_integral_abs_sum_sub_le
#print axioms BFY.NashApproximation.na_rate_aggregate
#print axioms BFY.NashApproximation.na_rate_aggregate_mean
#print axioms BFY.NashApproximation.na_sum_mul_empVec
#print axioms BFY.NashApproximation.na_rate_fN
#print axioms BFY.NashApproximation.na_value_rate
#print axioms BFY.NashApproximation.na_ceSigma
#print axioms BFY.NashApproximation.na_ceF
#print axioms BFY.NashApproximation.na_ceHalf
#print axioms BFY.NashApproximation.na_ce_step
#print axioms BFY.NashApproximation.na_ce_m2
#print axioms BFY.NashApproximation.na_ce_m4
#print axioms BFY.NashApproximation.na_ce_empVec
#print axioms BFY.NashApproximation.na_ce_card_large
#print axioms BFY.NashApproximation.na_ce_lower
#print axioms BFY.NashApproximation.na_ce_tendsto
#print axioms BFY.NashApproximation.na_ce_not_rate
#print axioms BFY.NashApproximation.na_DTModel
#print axioms BFY.NashApproximation.na_DTModel.mk
#print axioms BFY.NashApproximation.na_DTModel.x0
#print axioms BFY.NashApproximation.na_DTModel.step
#print axioms BFY.NashApproximation.na_DTModel.cost
#print axioms BFY.NashApproximation.na_DTModel.term
#print axioms BFY.NashApproximation.na_DTModel.K
#print axioms BFY.NashApproximation.na_traj
#print axioms BFY.NashApproximation.na_agg
#print axioms BFY.NashApproximation.na_Ytraj
#print axioms BFY.NashApproximation.na_Jsingle
#print axioms BFY.NashApproximation.na_JN
#print axioms BFY.NashApproximation.na_beta
#print axioms BFY.NashApproximation.na_Gamma
#print axioms BFY.NashApproximation.na_rN
#print axioms BFY.NashApproximation.na_DTHyp
#print axioms BFY.NashApproximation.na_DTHyp.mk
#print axioms BFY.NashApproximation.na_DTHyp.Lx_nonneg
#print axioms BFY.NashApproximation.na_DTHyp.La_nonneg
#print axioms BFY.NashApproximation.na_DTHyp.Lf_nonneg
#print axioms BFY.NashApproximation.na_DTHyp.Lh_nonneg
#print axioms BFY.NashApproximation.na_DTHyp.LK_nonneg
#print axioms BFY.NashApproximation.na_DTHyp.B_nonneg
#print axioms BFY.NashApproximation.na_DTHyp.step_lip
#print axioms BFY.NashApproximation.na_DTHyp.cost_lip
#print axioms BFY.NashApproximation.na_DTHyp.term_lip
#print axioms BFY.NashApproximation.na_DTHyp.K_lip
#print axioms BFY.NashApproximation.na_DTHyp.K_bdd
#print axioms BFY.NashApproximation.na_DTHyp.cost_bdd
#print axioms BFY.NashApproximation.na_DTHyp.term_bdd
#print axioms BFY.NashApproximation.na_DTHyp.x0_meas
#print axioms BFY.NashApproximation.na_DTHyp.step_meas
#print axioms BFY.NashApproximation.na_DTHyp.cost_meas
#print axioms BFY.NashApproximation.na_DTHyp.term_meas
#print axioms BFY.NashApproximation.na_DTHyp.K_meas
#print axioms BFY.NashApproximation.na_openLoop_step_lip
#print axioms BFY.NashApproximation.na_feedback_step_lip
#print axioms BFY.NashApproximation.na_agg_sub_le
#print axioms BFY.NashApproximation.na_agg_abs_le
#print axioms BFY.NashApproximation.na_error_step
#print axioms BFY.NashApproximation.na_traj_measurable
#print axioms BFY.NashApproximation.na_Ytraj_measurable
#print axioms BFY.NashApproximation.na_error_integrable
#print axioms BFY.NashApproximation.na_agg_replicas_le
#print axioms BFY.NashApproximation.na_aggdev_integrable
#print axioms BFY.NashApproximation.na_error_le
#print axioms BFY.NashApproximation.na_JN_integrable
#print axioms BFY.NashApproximation.na_Jsingle_integrable
#print axioms BFY.NashApproximation.eq_5_36
#print axioms BFY.NashApproximation.na_epsNash
#print axioms BFY.NashApproximation.na_beta_linear
#print axioms BFY.NashApproximation.na_Gamma_linear
#print axioms BFY.NashApproximation.na_Gamma_one_nonneg
#print axioms BFY.NashApproximation.na_rN_le
#print axioms BFY.NashApproximation.na_epsNash_rate
#print axioms BFY.NashApproximation.na_exK
#print axioms BFY.NashApproximation.na_exModel
#print axioms BFY.NashApproximation.na_dtHyp_example
#print axioms BFY.NashApproximation.na_epsNash_example
