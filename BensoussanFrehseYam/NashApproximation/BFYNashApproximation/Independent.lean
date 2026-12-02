/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYNashApproximation.Game
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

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
