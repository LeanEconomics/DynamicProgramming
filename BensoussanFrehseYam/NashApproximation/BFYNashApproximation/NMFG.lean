/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYNashApproximation.Independent
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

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
