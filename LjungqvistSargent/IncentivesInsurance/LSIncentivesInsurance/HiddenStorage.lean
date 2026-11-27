/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Insurance with unobservable storage: general horizon (LS §21.6.1–§21.6.3, §21.6.6)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., §21.6, pp. 909–921.

Histories are a finite type `H` of complete histories `h_T` with probabilities `pw h ≥ 0`; a
date-`t` object is a function on `H` that is *adapted*: it agrees on histories that agree up to
`t` (the relation `ag t`). Sums over `t`-histories `h_t` weighted by `π(h_t)` are sums over complete
histories of adapted functions. Dates are `t = 1, …, T` (`Finset.Ioc 0 T`), and `k₀ = K₀ = 0`.

* (21.6.1)–(21.6.2) feasibility, (21.6.3) `Γ`, (21.6.4) incentive compatibility, with reporting
  strategies `rep : H → H` (the reported history) and storage strategies `k̂`;
* **Proposition 1**: an incentive-feasible allocation `(c, k, b, K)` can be replaced by the
  incentive-feasible allocation `(c, 0, bᵒ, Kᵒ)` of (21.6.5)–(21.6.6), with
  `Γ(y, 0; bᵒ) = Γ(y, k; b)` (`proposition_21_6_1`);
* the planner's balance `K*_t = −Σ_h π(h) Σ_{j ≤ t} R^{t−j} b*ⱼ(h)` makes (21.6.1) hold with
  equality and `K*_T = 0` when transfers have zero present value (`hs_Kstar_spec`); the printed
  exponent `R^{t−1}` is wrong (`hs_Kstar_printed_false`);
* the efficient allocation of Proposition 2 is incentive compatible with respect to all
  reporting and storage strategies, for every horizon `T` (`hs_cstar_IC`): with transfers
  `b* = c* − y` of zero present value, every deviation yields a consumption plan that satisfies
  the budget of (P2), so it cannot beat `c*`;
* the decentralisation (21.6.14)–(21.6.16): `a_T = 0` and the bond market clears
  (`eq_21_6_16`).
-/

namespace LS.IncentivesInsurance

open Finset

variable {H : Type*} [Fintype H]

/-- A date-indexed function on complete histories is adapted to the information `ag`. -/
def hs_adapted (ag : ℕ → H → H → Prop) (f : ℕ → H → ℝ) : Prop :=
  ∀ t h h', ag t h h' → f t h = f t h'

/-- LS, p. 911: the strategy set `Ω_T`: storage `k̂ ≥ 0`, `k̂₀ = 0`, adapted, and a reporting
strategy `rep` (the reported history) that only uses information available at each date. -/
def hs_Omega (ag : ℕ → H → H → Prop) (rep : H → H) (kh : ℕ → H → ℝ) : Prop :=
  (∀ t h, 0 ≤ kh t h) ∧ (∀ h, kh 0 h = 0) ∧ hs_adapted ag kh ∧
    ∀ t h h', ag t h h' → ag t (rep h) (rep h')

/-- LS, (21.6.3), p. 911: `Γ(ŷ, k̂; b) = Σₜ β^{t−1} Σ_h π(h) u(yₜ(h) + R k̂_{t−1}(h) + bₜ(ĥ(h)) −
k̂ₜ(h))`. -/
def hs_Gamma (pw : H → ℝ) (β R : ℝ) (u : ℝ → ℝ) (y b : ℕ → H → ℝ) (T : ℕ) (rep : H → H)
    (kh : ℕ → H → ℝ) : ℝ :=
  ∑ t ∈ Ioc 0 T, β ^ (t - 1) * ∑ h, pw h * u (y t h + R * kh (t - 1) h + b t (rep h) - kh t h)

/-- LS, (21.6.4), p. 911: incentive compatibility: truth telling with storage `k` is optimal. -/
def hs_IC (ag : ℕ → H → H → Prop) (pw : H → ℝ) (β R : ℝ) (u : ℝ → ℝ) (y b : ℕ → H → ℝ)
    (T : ℕ) (k : ℕ → H → ℝ) : Prop :=
  hs_Omega ag id k ∧ ∀ rep kh, hs_Omega ag rep kh →
    hs_Gamma pw β R u y b T rep kh ≤ hs_Gamma pw β R u y b T id k

/-- LS, (21.6.1)–(21.6.2), p. 910: physical feasibility of `(c, k, b, K)`. -/
def hs_feasible (pw : H → ℝ) (R : ℝ) (y c k b : ℕ → H → ℝ) (K : ℕ → ℝ) (T : ℕ) : Prop :=
  (∀ t ∈ Ioc 0 T, K t + ∑ h, pw h * b t h ≤ R * K (t - 1)) ∧
    (∀ t ∈ Ioc 0 T, ∀ h, c t h + k t h ≤ y t h + R * k (t - 1) h + b t h) ∧
    (∀ t h, 0 ≤ k t h) ∧ 0 ≤ K T ∧ K 0 = 0 ∧ ∀ h, k 0 h = 0

/-- LS, (21.6.5), p. 911: `bᵒₜ(h) = bₜ(h) − kₜ(h) + R k_{t−1}(h)`. -/
def hs_bo (R : ℝ) (k b : ℕ → H → ℝ) (t : ℕ) (h : H) : ℝ := b t h - k t h + R * k (t - 1) h

/-- LS, (21.6.6), p. 911: `Kᵒₜ = Σ_h π(h) kₜ(h) + Kₜ`. -/
def hs_Ko (pw : H → ℝ) (k : ℕ → H → ℝ) (K : ℕ → ℝ) (t : ℕ) : ℝ := ∑ h, pw h * k t h + K t

/-- LS, p. 911, Proposition 1: given an incentive-feasible allocation `(c, k, b, K)`, the
allocation `(c, 0, bᵒ, Kᵒ)` is incentive feasible, and `Γ(y, 0; bᵒ) = Γ(y, k; b)`. -/
theorem proposition_21_6_1 {ag : ℕ → H → H → Prop} {pw : H → ℝ} {β R : ℝ} {u : ℝ → ℝ}
    {y c k b : ℕ → H → ℝ} {K : ℕ → ℝ} {T : ℕ} (hpw : ∀ h, 0 ≤ pw h)
    (hfeas : hs_feasible pw R y c k b K T) (hIC : hs_IC ag pw β R u y b T k) :
    hs_feasible pw R y c (fun _ _ => 0) (hs_bo R k b) (hs_Ko pw k K) T ∧
      hs_IC ag pw β R u y (hs_bo R k b) T (fun _ _ => 0) ∧
      hs_Gamma pw β R u y (hs_bo R k b) T id (fun _ _ => 0) = hs_Gamma pw β R u y b T id k := by
  obtain ⟨h1, h2, hk, hKT, hK0, hk0⟩ := hfeas
  obtain ⟨⟨_, _, hkad, _⟩, hICb⟩ := hIC
  -- the key identity: `Γ(rep, k̂; bᵒ) = Γ(rep, k*; b)` with `k* = k̂ + k ∘ rep`
  have key : ∀ rep kh, hs_Gamma pw β R u y (hs_bo R k b) T rep kh =
      hs_Gamma pw β R u y b T rep (fun t h => kh t h + k t (rep h)) := by
    intro rep kh
    unfold hs_Gamma hs_bo
    exact sum_congr rfl fun t _ => congrArg _ (sum_congr rfl fun h _ => by ring_nf)
  refine ⟨⟨fun t ht => ?_, fun t ht h => ?_, fun _ _ => le_rfl, ?_, ?_, fun _ => rfl⟩,
    ⟨⟨fun _ _ => le_rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ h => h⟩, fun rep kh hΩ => ?_⟩,
    ?_⟩
  · have := h1 t ht
    unfold hs_Ko hs_bo
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_sum]
    have e : ∑ i, pw i * (R * k (t - 1) i) = ∑ i, R * (pw i * k (t - 1) i) :=
      sum_congr rfl fun i _ => by ring
    rw [e]
    linarith
  · have := h2 t ht h
    unfold hs_bo
    linarith
  · unfold hs_Ko
    exact add_nonneg (sum_nonneg fun h _ => mul_nonneg (hpw h) (hk T h)) hKT
  · unfold hs_Ko
    simp [hk0, hK0]
  · obtain ⟨hkh0, hkh00, hkhad, hrep⟩ := hΩ
    rw [key rep kh, key id (fun _ _ => 0)]
    have hΩ' : hs_Omega ag rep (fun t h => kh t h + k t (rep h)) :=
      ⟨fun t h => add_nonneg (hkh0 t h) (hk t _), fun h => by simp [hkh00, hk0],
        fun t h h' hh => by
          simp only
          rw [hkhad t h h' hh, hkad t _ _ (hrep t h h' hh)], hrep⟩
    have := hICb rep _ hΩ'
    simpa using this
  · rw [key id (fun _ _ => 0)]
    simp

/-- LS, p. 918, corrected: the planner's balance `K*ₜ = −Σ_h π(h) Σ_{j ≤ t} R^{t−j} b*ⱼ(h)`. -/
def hs_Kstar (pw : H → ℝ) (R : ℝ) (b : ℕ → H → ℝ) (t : ℕ) : ℝ :=
  -∑ h, pw h * ∑ j ∈ Ioc 0 t, R ^ (t - j) * b j h

/-- LS, p. 918: `K*` satisfies the planner's budget (21.6.1) with equality, `K*₀ = 0`, and, when
every history's transfers have zero present value `Σⱼ R^{T−j} b*ⱼ(h) = 0` ((21.6.9) times
`R^{T−1}`), solvency holds with `K*_T = 0`. -/
theorem hs_Kstar_spec (pw : H → ℝ) (R : ℝ) (b : ℕ → H → ℝ) (T : ℕ) :
    hs_Kstar pw R b 0 = 0 ∧
      (∀ t, hs_Kstar pw R b (t + 1) + ∑ h, pw h * b (t + 1) h = R * hs_Kstar pw R b t) ∧
      ((∀ h, ∑ j ∈ Ioc 0 T, R ^ (T - j) * b j h = 0) → hs_Kstar pw R b T = 0) := by
  refine ⟨by simp [hs_Kstar], fun t => ?_, fun h0 => by simp [hs_Kstar, h0]⟩
  unfold hs_Kstar
  have e : ∀ h, ∑ j ∈ Ioc 0 (t + 1), R ^ (t + 1 - j) * b j h =
      R * ∑ j ∈ Ioc 0 t, R ^ (t - j) * b j h + b (t + 1) h := by
    intro h
    rw [sum_Ioc_succ_top (Nat.zero_le t), Nat.sub_self, pow_zero, one_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [show t + 1 - j = t - j + 1 by have := (mem_Ioc.mp hj).2; omega, pow_succ]
    ring
  simp only [e, mul_add, sum_add_distrib, mul_sum]
  have e2 : ∀ h, pw h * (R * ∑ j ∈ Ioc 0 t, R ^ (t - j) * b j h) =
      R * (pw h * ∑ j ∈ Ioc 0 t, R ^ (t - j) * b j h) := fun h => by ring
  simp only [e2, ← mul_sum]
  ring

/-- LS, p. 918: the printed formula `K*ₜ = −Σ π(hₜ) Σ_{j ≤ t} R^{t−1} b*ⱼ` is wrong: with one
history, `R = 2`, `b*₁ = 1`, `b*₂ = −2` (zero present value), it gives `K₂ = 2`, so neither the
budget (21.6.1) at `t = 2` holds with equality (`K₂ + b₂ = 0 ≠ R K₁ = −2`) nor `K₂ = 0`, while
the corrected `K*` gives `K*₁ = −1`, `K*₂ = 0`. -/
theorem hs_Kstar_printed_false :
    let b : ℕ → ℝ := fun j => if j = 1 then 1 else -2
    let Kp : ℕ → ℝ := fun t => -∑ j ∈ Ioc 0 t, (2 : ℝ) ^ (t - 1) * b j
    let Kc : ℕ → ℝ := fun t => -∑ j ∈ Ioc 0 t, (2 : ℝ) ^ (t - j) * b j
    b 1 + b 2 / 2 = 0 ∧ Kp 2 + b 2 ≠ 2 * Kp 1 ∧ Kp 2 ≠ 0 ∧
      Kc 1 + b 1 = 2 * Kc 0 ∧ Kc 2 + b 2 = 2 * Kc 1 ∧ Kc 2 = 0 := by
  intro b Kp Kc
  simp only [b, Kp, Kc, show Ioc 0 2 = {1, 2} by decide, show Ioc 0 1 = {1} by decide,
    Ioc_self]
  norm_num

/-- Telescoping storage: `Σ_{t=1}^{T} R^{T−t} (k̂ₜ − R k̂_{t−1}) = k̂_T − R^T k̂₀`. -/
theorem hs_telescope (R : ℝ) (kh : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Ioc 0 T, R ^ (T - t) * (kh t - R * kh (t - 1)) = kh T - R ^ T * kh 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le T), Nat.sub_self, pow_zero, one_mul,
      Nat.add_sub_cancel]
    have e : ∑ t ∈ Ioc 0 T, R ^ (T + 1 - t) * (kh t - R * kh (t - 1)) =
        R * ∑ t ∈ Ioc 0 T, R ^ (T - t) * (kh t - R * kh (t - 1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      rw [show T + 1 - t = T - t + 1 by have := (mem_Ioc.mp ht).2; omega, pow_succ]
      ring
    rw [e, ih]
    ring

/-- The objective of (P1)/(P2): `Σₜ β^{t−1} Σ_h π(h) u(cₜ(h))`. -/
def hs_obj (pw : H → ℝ) (β : ℝ) (u : ℝ → ℝ) (c : ℕ → H → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Ioc 0 T, β ^ (t - 1) * ∑ h, pw h * u (c t h)

/-- LS, (P2), p. 913: `c` is adapted and satisfies every history's present-value budget
`Σₜ R^{T−t} [yₜ(h) − cₜ(h)] ≥ 0` (the book's `R^{1−t}` form times `R^{T−1}`). -/
def hs_P2feasible (ag : ℕ → H → H → Prop) (R : ℝ) (y c : ℕ → H → ℝ) (T : ℕ) : Prop :=
  hs_adapted ag c ∧ ∀ h, 0 ≤ ∑ t ∈ Ioc 0 T, R ^ (T - t) * (y t h - c t h)

/-- LS, p. 918 (and Proposition 2 for any horizon `T`): let `c*` solve (P2) and pay the transfers
`b* = c* − y`, which have zero present value for every history. Then `(c*, 0, b*)` is incentive
compatible with respect to the unrestricted strategy set: any reporting and storage strategy
produces a consumption plan that is feasible for (P2), so it yields at most `Γ(y, 0; b*)`. The
information structure is monotone (`ag (t + 1) ⊆ ag t`) and income is adapted. -/
theorem hs_cstar_IC {ag : ℕ → H → H → Prop} {pw : H → ℝ} {β R : ℝ} {u : ℝ → ℝ}
    {y c : ℕ → H → ℝ} {T : ℕ}
    (hag : ∀ t h h', ag (t + 1) h h' → ag t h h') (hy : hs_adapted ag y)
    (hc : hs_P2feasible ag R y c T)
    (hopt : ∀ c', hs_P2feasible ag R y c' T → hs_obj pw β u c' T ≤ hs_obj pw β u c T)
    (hpv : ∀ h, ∑ t ∈ Ioc 0 T, R ^ (T - t) * (y t h - c t h) = 0) :
    hs_IC ag pw β R u y (fun t h => c t h - y t h) T (fun _ _ => 0) := by
  refine ⟨⟨fun _ _ => le_rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ h => h⟩,
    fun rep kh hΩ => ?_⟩
  obtain ⟨hkh0, hkh00, hkhad, hrep⟩ := hΩ
  set c' : ℕ → H → ℝ := fun t h =>
    y t h + R * kh (t - 1) h + (c t (rep h) - y t (rep h)) - kh t h with hc'
  have hfeas : hs_P2feasible ag R y c' T := by
    refine ⟨fun t h h' hh => ?_, fun h => ?_⟩
    · have hprev : ag (t - 1) h h' := by
        rcases Nat.eq_zero_or_pos t with h0 | hpos
        · rw [h0] at hh ⊢; exact hh
        · exact hag (t - 1) h h' (by rw [Nat.sub_add_cancel hpos]; exact hh)
      simp only [hc', hy t h h' hh, hkhad t h h' hh, hkhad (t - 1) h h' hprev,
        hc.1 t _ _ (hrep t h h' hh), hy t _ _ (hrep t h h' hh)]
    · have e : ∑ t ∈ Ioc 0 T, R ^ (T - t) * (y t h - c' t h) =
          ∑ t ∈ Ioc 0 T, R ^ (T - t) * (kh t h - R * kh (t - 1) h) +
            ∑ t ∈ Ioc 0 T, R ^ (T - t) * (y t (rep h) - c t (rep h)) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun t _ => by simp only [hc']; ring
      rw [e, hs_telescope R (fun t => kh t h) T, hpv (rep h), hkh00]
      simpa using hkh0 T h
  have h1 := hopt c' hfeas
  have hG : hs_Gamma pw β R u y (fun t h => c t h - y t h) T rep kh = hs_obj pw β u c' T := by
    unfold hs_Gamma hs_obj
    exact sum_congr rfl fun t _ => congrArg _ (sum_congr rfl fun h _ => by simp only [hc'])
  have hG0 : hs_Gamma pw β R u y (fun t h => c t h - y t h) T id (fun _ _ => 0) =
      hs_obj pw β u c T := by
    unfold hs_Gamma hs_obj
    exact sum_congr rfl fun t _ => congrArg _ (sum_congr rfl fun h _ => by
      simp only [id, mul_zero, add_zero, sub_zero, add_sub_cancel])
  rw [hG, hG0]
  exact h1

/-- LS, (21.6.16), p. 920: household bond holdings in the decentralisation,
`aₜ(h) = yₜ(h) − c*ₜ(h) − K*ₜ + R K*_{t−1} + R a_{t−1}(h)`, `a₀ = 0`, with storage `k^d_t = K*_t`
(21.6.15) and interest rate `rₜ = R − 1` (21.6.14). -/
def hs_bond (R : ℝ) (y c : ℕ → H → ℝ) (K : ℕ → ℝ) : ℕ → H → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun h => y (t + 1) h - c (t + 1) h - K (t + 1) + R * K t + R * hs_bond R y c K t h

/-- LS, pp. 920–921, (21.6.14)–(21.6.16): with `K₀ = K_T = 0` and zero present value of every
history's net transfers, households end with `a_T = 0`; if the planner's budget (21.6.1) holds
with equality at `b* = c* − y`, the bond market clears, `Σ_h π(h) aₜ(h) = 0` at every date. -/
theorem eq_21_6_16 {pw : H → ℝ} {R : ℝ} {y c : ℕ → H → ℝ} {K : ℕ → ℝ} {T : ℕ}
    (hpw1 : ∑ h, pw h = 1) (hK0 : K 0 = 0)
    (hKT : K T = 0) (hpv : ∀ h, ∑ t ∈ Ioc 0 T, R ^ (T - t) * (y t h - c t h) = 0)
    (hbud : ∀ t, K (t + 1) + ∑ h, pw h * (c (t + 1) h - y (t + 1) h) = R * K t) :
    (∀ h, hs_bond R y c K T h = 0) ∧ ∀ t, ∑ h, pw h * hs_bond R y c K t h = 0 := by
  have hcons : ∀ n h, hs_bond R y c K n h = ∑ t ∈ Ioc 0 n, R ^ (n - t) * (y t h - c t h) -
      K n + R ^ n * K 0 := by
    intro n h
    induction n with
    | zero => simp [hs_bond]
    | succ n ih =>
      have e : ∑ t ∈ Ioc 0 (n + 1), R ^ (n + 1 - t) * (y t h - c t h) =
          R * ∑ t ∈ Ioc 0 n, R ^ (n - t) * (y t h - c t h) + (y (n + 1) h - c (n + 1) h) := by
        rw [sum_Ioc_succ_top (Nat.zero_le n), Nat.sub_self, pow_zero, one_mul, mul_sum]
        congr 1
        refine sum_congr rfl fun t ht => ?_
        rw [show n + 1 - t = n - t + 1 by have := (mem_Ioc.mp ht).2; omega, pow_succ]
        ring
      simp only [hs_bond]
      rw [ih, e, pow_succ]
      ring
  refine ⟨fun h => by rw [hcons, hpv, hKT, hK0]; ring, fun t => ?_⟩
  induction t with
  | zero => simp [hs_bond]
  | succ t ih =>
    simp only [hs_bond]
    have e : ∑ h, pw h * (y (t + 1) h - c (t + 1) h - K (t + 1) + R * K t +
        R * hs_bond R y c K t h) = -∑ h, pw h * (c (t + 1) h - y (t + 1) h) +
          (∑ h, pw h) * (R * K t - K (t + 1)) + R * ∑ h, pw h * hs_bond R y c K t h := by
      rw [sum_mul, mul_sum, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun h _ => by ring
    rw [e, ih, mul_zero, add_zero, hpw1, one_mul]
    linarith [hbud t]

end LS.IncentivesInsurance
