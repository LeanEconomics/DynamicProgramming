/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import StochasticDiscounting.Valuation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic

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
