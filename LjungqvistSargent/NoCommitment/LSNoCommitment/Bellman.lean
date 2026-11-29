/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSNoCommitment.Environment
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The Thomas–Worrall Bellman equation

LS, §22.3, pp. 936–938, §22.4.2, pp. 940–941, and §22.7, pp. 948–949. Given continuation frontiers
`Q j`, the right side of (22.3.1) in state `s` at promised value `x` is the supremum
`twT u β p y Q s x` of `u(1 − c) − u(1 − y_s) + β Σ_j p_j Q_j(χ_j)` over `(c, χ)` satisfying the
promise-keeping constraint (22.3.1b), the two participation constraints (22.3.1c,d) and
`c ∈ [0, 1]` (22.3.1e). A conditional Pareto frontier is a fixed point, `Q = twT Q`.

Proved: the bounds (22.3.1f) from (22.3.1c,d) (`eq_22_3_1f`); the **shift identity (22.4.5)**,
first for the operator with arbitrary continuation frontiers (`bm_shift_set`,
`bm_shift_operator`) and then for every fixed point (`eq_22_4_5`), which settles footnote 6;
the operator is antitone in the promised value (`bm_antitone`) and monotone in the continuation
frontiers, Blackwell's monotonicity condition (`bm_mono_Q`); Kocherlakota's state variable
`w = v_aut + Σ_j Π_j χ_j` and `v_max = v_aut + △_max` (`eq_22_7_w`, `eq_22_7_vmax`).
A proved instance of a fixed point: linear utility with `Q_j(χ) = −χ` (`bm_linear_fixed_point`).

Departure (regularity): the book takes from Thomas and Worrall (1988) that the fixed point exists
and that each `Q_s` is decreasing, strictly concave and `C¹` on `[0, x̄_s]`. Blackwell's
discounting condition fails for this operator, because the participation constraint (22.3.1d)
moves with `Q`, so the existence and regularity are not re-proved here; the later modules state
them as explicit hypotheses.
-/

namespace LS.NoCommitment

variable {S : ℕ}

/-- The constraints (22.3.1b–e) in state `s` at promised value `x`. -/
def twFeas (u : ℝ → ℝ) (β : ℝ) (p y : Fin S → ℝ) (Q : Fin S → ℝ → ℝ) (s : Fin S) (x c : ℝ)
    (χ : Fin S → ℝ) : Prop :=
  x ≤ u c - u (y s) + β * ∑ j, p j * χ j ∧ (∀ j, 0 ≤ χ j) ∧ (∀ j, 0 ≤ Q j (χ j)) ∧ 0 ≤ c ∧ c ≤ 1

/-- The objective (22.3.1a). -/
def twObj (u : ℝ → ℝ) (β : ℝ) (p y : Fin S → ℝ) (Q : Fin S → ℝ → ℝ) (s : Fin S) (c : ℝ)
    (χ : Fin S → ℝ) : ℝ :=
  u (1 - c) - u (1 - y s) + β * ∑ j, p j * Q j (χ j)

/-- The attainable values of the objective of (22.3.1). -/
def twSet (u : ℝ → ℝ) (β : ℝ) (p y : Fin S → ℝ) (Q : Fin S → ℝ → ℝ) (s : Fin S) (x : ℝ) :
    Set ℝ :=
  {r | ∃ c χ, twFeas u β p y Q s x c χ ∧ r = twObj u β p y Q s c χ}

/-- The Thomas–Worrall operator: the right side of (22.3.1). -/
noncomputable def twT (u : ℝ → ℝ) (β : ℝ) (p y : Fin S → ℝ) (Q : Fin S → ℝ → ℝ) (s : Fin S)
    (x : ℝ) : ℝ :=
  sSup (twSet u β p y Q s x)

/-- LS, (22.3.1f) and (22.3.2), p. 937: if `Q_j` is strictly decreasing on `[0, ∞)` with
`Q_j(x̄_j) = 0`, the participation constraints (22.3.1c,d) say exactly `χ_j ∈ [0, x̄_j]`. -/
theorem eq_22_3_1f {Q : ℝ → ℝ} {xbar : ℝ} (hx : 0 ≤ xbar) (hQ : StrictAntiOn Q (Set.Ici 0))
    (hQx : Q xbar = 0) (χ : ℝ) : (0 ≤ χ ∧ 0 ≤ Q χ) ↔ χ ∈ Set.Icc 0 xbar := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, not_lt.mp fun h => ?_⟩
    have := hQ (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr h0) h
    linarith
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    rw [← hQx]
    exact hQ.antitoneOn (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr hx) h1

/-- LS, (22.4.5) and footnote 6, p. 941: the problems on the two sides of (22.4.5) have the same
constraints, and their objectives differ by the constant `u(1 − y_q) − u(1 − y_k)`. -/
theorem bm_shift_set (u : ℝ → ℝ) (β : ℝ) (p y : Fin S → ℝ) (Q : Fin S → ℝ → ℝ) (k q : Fin S)
    (x : ℝ) :
    twSet u β p y Q k (x + u (y q) - u (y k)) =
      (fun r => r + (u (1 - y q) - u (1 - y k))) '' twSet u β p y Q q x := by
  ext r
  constructor
  · rintro ⟨c, χ, ⟨h1, h2⟩, rfl⟩
    refine ⟨twObj u β p y Q q c χ, ⟨c, χ, ⟨by linarith, h2⟩, rfl⟩, ?_⟩
    unfold twObj
    ring
  · rintro ⟨r', ⟨c, χ, ⟨h1, h2⟩, rfl⟩, rfl⟩
    refine ⟨c, χ, ⟨by linarith, h2⟩, ?_⟩
    unfold twObj
    ring

/-- The supremum of a translated nonempty bounded set. -/
theorem bm_sSup_add {A : Set ℝ} (hne : A.Nonempty) (hbdd : BddAbove A) (e : ℝ) :
    sSup ((fun r => r + e) '' A) = sSup A + e := by
  have hne' : ((fun r => r + e) '' A).Nonempty := hne.image _
  have hbdd' : BddAbove ((fun r => r + e) '' A) := by
    obtain ⟨b, hb⟩ := hbdd
    exact ⟨b + e, by rintro _ ⟨a, ha, rfl⟩; exact add_le_add_left (hb ha) e⟩
  apply le_antisymm
  · exact csSup_le hne' (by rintro _ ⟨a, ha, rfl⟩; exact add_le_add_left (le_csSup hbdd ha) e)
  · have : sSup A ≤ sSup ((fun r => r + e) '' A) - e :=
      csSup_le hne fun a ha => by
        have := le_csSup hbdd' ⟨a, ha, rfl⟩
        linarith
    linarith

/-- LS, (22.4.5), p. 940, for the operator: for any continuation frontiers,
`(TQ)_k(x + u(y_q) − u(y_k)) = (TQ)_q(x) + u(1 − y_q) − u(1 − y_k)` whenever the problem at
`(q, x)` is feasible and bounded. -/
theorem bm_shift_operator (u : ℝ → ℝ) (β : ℝ) (p y : Fin S → ℝ) (Q : Fin S → ℝ → ℝ)
    (k q : Fin S) (x : ℝ) (hne : (twSet u β p y Q q x).Nonempty)
    (hbdd : BddAbove (twSet u β p y Q q x)) :
    twT u β p y Q k (x + u (y q) - u (y k)) =
      twT u β p y Q q x + u (1 - y q) - u (1 - y k) := by
  unfold twT
  rw [bm_shift_set, bm_sSup_add hne hbdd]
  ring

/-- LS, (22.4.5), p. 940: every solution `Q` of the Bellman equation (22.3.1) satisfies
`Q_k(x + u(y_q) − u(y_k)) = Q_q(x) + u(1 − y_q) − u(1 − y_k)`, at every `x` where the problem
at `(q, x)` is feasible and bounded (in particular on `[0, x̄_q]`); by footnote 6 the left side
may be evaluated outside `[0, x̄_k]`. -/
theorem eq_22_4_5 {u : ℝ → ℝ} {β : ℝ} {p y : Fin S → ℝ} {Q : Fin S → ℝ → ℝ}
    (hQ : ∀ s x, Q s x = twT u β p y Q s x) (k q : Fin S) (x : ℝ)
    (hne : (twSet u β p y Q q x).Nonempty) (hbdd : BddAbove (twSet u β p y Q q x)) :
    Q k (x + u (y q) - u (y k)) = Q q x + u (1 - y q) - u (1 - y k) := by
  rw [hQ k, hQ q x]
  exact bm_shift_operator u β p y Q k q x hne hbdd

/-- LS, p. 937: the right side of (22.3.1) is decreasing in the promised value `x`. -/
theorem bm_antitone (u : ℝ → ℝ) (β : ℝ) (p y : Fin S → ℝ) (Q : Fin S → ℝ → ℝ) (s : Fin S)
    {x x' : ℝ} (hxx : x ≤ x') (hne : (twSet u β p y Q s x').Nonempty)
    (hbdd : BddAbove (twSet u β p y Q s x)) :
    twT u β p y Q s x' ≤ twT u β p y Q s x := by
  refine csSup_le_csSup hbdd hne ?_
  rintro r ⟨c, χ, ⟨h1, h2⟩, rfl⟩
  exact ⟨c, χ, ⟨hxx.trans h1, h2⟩, rfl⟩

/-- Blackwell's monotonicity condition for (22.3.1): larger continuation frontiers give a larger
right side (the participation constraint (22.3.1d) only relaxes). -/
theorem bm_mono_Q (u : ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β) {p : Fin S → ℝ} (hp : ∀ j, 0 ≤ p j)
    (y : Fin S → ℝ) {Q Q' : Fin S → ℝ → ℝ} (hQQ : ∀ j z, Q j z ≤ Q' j z) (s : Fin S) (x : ℝ)
    (hne : (twSet u β p y Q s x).Nonempty) (hbdd : BddAbove (twSet u β p y Q' s x)) :
    twT u β p y Q s x ≤ twT u β p y Q' s x := by
  refine csSup_le hne ?_
  rintro r ⟨c, χ, ⟨h1, h2, h3, h4⟩, rfl⟩
  refine le_trans ?_ (le_csSup hbdd ⟨c, χ, ⟨h1, h2, fun j => (h3 j).trans (hQQ j _), h4⟩, rfl⟩)
  unfold twObj
  have : ∑ j, p j * Q j (χ j) ≤ ∑ j, p j * Q' j (χ j) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hQQ j _) (hp j)
  nlinarith

/-- LS, p. 949: with Kocherlakota's continuation value `w = v_aut + Σ_j Π_j χ_j`, his
participation constraint (22.7.1c) is the Thomas–Worrall promise `x_s ≥ 0`:
`u(c_s) + β w − (u(y_s) + β v_aut) = u(c_s) − u(y_s) + β Σ_j Π_j χ_j`. -/
theorem eq_22_7_w (u : ℝ → ℝ) (β vaut : ℝ) (p χ : Fin S → ℝ) (c ys : ℝ) :
    u c + β * (vaut + ∑ j, p j * χ j) - (u ys + β * vaut) =
      u c - u ys + β * ∑ j, p j * χ j := by
  ring

/-- LS, p. 949: every admissible Kocherlakota continuation value `w = v_aut + Σ_j Π_j χ_j` with
`χ_j ≤ x̄_j` lies below `v_max = v_aut + Σ_j Π_j x̄_j = v_aut + △_max` (22.7.1f). -/
theorem eq_22_7_vmax (vaut : ℝ) {p xbar χ : Fin S → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hχ : ∀ j, χ j ≤ xbar j) : vaut + ∑ j, p j * χ j ≤ vaut + ∑ j, p j * xbar j := by
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hχ j) (hp j)
  linarith

/-- A proved fixed point of (22.3.1): with linear utility `u(c) = c` and `Q_j(χ) = −χ`, the
participation constraints force `χ = 0`, and `(TQ)_s(x) = −x = Q_s(x)` for every
`x ∈ [−y_s, 1 − y_s]`. -/
theorem bm_linear_fixed_point (β : ℝ) (p y : Fin S → ℝ) (s : Fin S) {x : ℝ}
    (hx : x ∈ Set.Icc (-y s) (1 - y s)) :
    twT id β p y (fun _ χ => -χ) s x = -x := by
  refine IsGreatest.csSup_eq ⟨⟨y s + x, fun _ => 0, ⟨?_, fun _ => le_rfl, fun _ => by simp,
    by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩, ?_⟩
  · simp
  · simp [twObj]
  · rintro r ⟨c, χ, ⟨h1, h2, h3, _⟩, rfl⟩
    have hχ : ∀ j, χ j = 0 := fun j => le_antisymm (by linarith [h3 j]) (h2 j)
    simp only [hχ, mul_zero, Finset.sum_const_zero, add_zero, id] at h1
    simp only [twObj, hχ, neg_zero, mul_zero, Finset.sum_const_zero, add_zero, id]
    linarith

end LS.NoCommitment
