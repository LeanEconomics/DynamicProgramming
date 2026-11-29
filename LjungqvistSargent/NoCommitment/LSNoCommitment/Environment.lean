/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev

/-!
# The closed two-household economy

LS, §22.2, pp. 934–936, and (22.9.1a,b), p. 955. Two types of household receive the endowments
`y_s` and `1 − y_s` when the i.i.d. state is `s ∈ Fin S`, with probabilities `p s` (the book's
`Π_s`). The autarky value of a household of type 1 is `v_aut = Σ_s p_s u(y_s)/(1 − β)` (the
book's (21.3.2)); for type 2 it is `Σ_s p_s u(1 − y_s)/(1 − β)`.

Proved: the series form of the autarky value (`env_vaut_tsum`) and its recursive form
`v_aut = Σ_s p_s [u(y_s) + β v_aut]` (`env_vaut_recursion`); under the symmetry (22.9.1a,b)
`p_{S+1−j} = p_j`, `y_{S+1−j} = 1 − y_j` (indices reversed by `Fin.rev`) the mean endowment is
`½` (`env_mean_half`, p. 955) and the two autarky values coincide (`env_vaut_symm`).
-/

namespace LS.NoCommitment

open Finset

variable {S : ℕ}

/-- The autarky value `Σ_s p_s f(y_s)/(1 − β)` of a household with period utility `f`
(LS (21.3.2), used in §22.2). -/
noncomputable def vaut (β : ℝ) (p y : Fin S → ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ s, p s * f (y s)) / (1 - β)

/-- LS, (21.3.2) as used on p. 949: the autarky value is the expected discounted utility of the
i.i.d. endowment stream, `Σ_t β^t Σ_s p_s f(y_s)`. -/
theorem env_vaut_tsum {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (p y : Fin S → ℝ) (f : ℝ → ℝ) :
    ∑' t : ℕ, β ^ t * ∑ s, p s * f (y s) = vaut β p y f := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, vaut, div_eq_inv_mul]

/-- LS, p. 949: the autarky value satisfies its own Bellman equation
`v_aut = Σ_s p_s [f(y_s) + β v_aut]`. -/
theorem env_vaut_recursion {β : ℝ} (hβ1 : β < 1) {p : Fin S → ℝ} (hsum : ∑ s, p s = 1)
    (y : Fin S → ℝ) (f : ℝ → ℝ) :
    vaut β p y f = ∑ s, p s * (f (y s) + β * vaut β p y f) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  simp only [mul_add, sum_add_distrib, ← sum_mul, hsum, one_mul]
  unfold vaut
  field_simp
  ring

/-- LS, (22.9.1a,b), p. 955: under the symmetry `p_{rev j} = p_j`, `y_{rev j} = 1 − y_j`, the
mean endowment `Σ_s p_s y_s` equals `½`. -/
theorem env_mean_half {p y : Fin S → ℝ} (hsum : ∑ s, p s = 1)
    (hp : ∀ j, p (Fin.rev j) = p j) (hy : ∀ j, y (Fin.rev j) = 1 - y j) :
    ∑ s, p s * y s = 1 / 2 := by
  have h : ∑ s, p s * y s = ∑ s, p s * (1 - y s) := by
    rw [← Equiv.sum_comp Fin.revPerm (fun s => p s * y s)]
    simp only [Fin.revPerm_apply, hp, hy]
  have h2 : ∑ s, p s * (1 - y s) = 1 - ∑ s, p s * y s := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hsum]
  linarith

/-- LS, Exercise 22.1(a) and p. 960: under the symmetry (22.9.1a,b) the two types have the same
autarky value, `Σ p_s u(y_s)/(1 − β) = Σ p_s u(1 − y_s)/(1 − β)`. -/
theorem env_vaut_symm (β : ℝ) {p y : Fin S → ℝ} (hp : ∀ j, p (Fin.rev j) = p j)
    (hy : ∀ j, y (Fin.rev j) = 1 - y j) (u : ℝ → ℝ) :
    vaut β p y u = vaut β p (fun s => 1 - y s) u := by
  unfold vaut
  congr 1
  rw [← Equiv.sum_comp Fin.revPerm (fun s => p s * u (y s))]
  simp only [Fin.revPerm_apply, hp, hy]

end LS.NoCommitment
