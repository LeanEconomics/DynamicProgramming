/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Star.Real

/-!
# Linear and quadratic forms

HM, §12.7, pp. 735–736. On `ℝⁿ` (the type `Fin n → ℝ`), the gradient `∇f(x)` of a
differentiable `f` is the vector `g` with `Df(x)h = g′h`; `gradCLM g` is the functional
`h ↦ g′h`.

* `eq_12_22`, `eq_12_23`, `eq_12_24`: the linear form `z(x) = a′x = x′a` has gradient `a`.
* `eq_12_25a`, `eq_12_25b`: `∂(u′Bx)/∂x = B′u` and `∂(u′Bx)/∂u = Bx`.
* `eq_12_26_expand`: `q(x) = x′Ax = Σᵢ Σⱼ aᵢⱼ xᵢ xⱼ = Σᵢ aᵢᵢxᵢ² + Σᵢ Σ_{j ≠ i} aᵢⱼ xᵢ xⱼ`,
  `eq_12_26_upper`: `= Σᵢ aᵢᵢxᵢ² + Σᵢ Σ_{j > i} (aᵢⱼ + aⱼᵢ) xᵢ xⱼ`.
* `qf_symmetrise`: `Ã = (A + A′)/2` is symmetric and represents the same quadratic form.
* `eq_12_27`: `∇q(x) = (A + A′)x = 2Ãx`.
* The definitions of (semi)definiteness, `IsPSDQ`, `IsPDQ`, `IsNSDQ`, `IsNDQ` (for any square
  `A`, as in the book); `qf_pd_iff_posDef`: for symmetric `A` they agree with Mathlib's
  `Matrix.PosDef`.
* `btb_psd`: `B′B` is positive semidefinite; `btb_pd_iff`: it is positive definite iff
  `Bx = 0 ⇒ x = 0`, iff `rank B = n`.

**Correction.** The book says that `A := B′B` "is clearly positive definite". It is only
positive semidefinite: `B = 0` gives `x′B′Bx = 0` for all `x` (`btb_pd_printed_false`).
-/

namespace HM.LinearAlgebra

open Matrix

/-- The functional `h ↦ g′h` on `ℝⁿ`: `g` is the gradient of a map whose derivative is this. -/
noncomputable def gradCLM {n : ℕ} (g : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, g i • ContinuousLinearMap.proj i

theorem gradCLM_apply {n : ℕ} (g h : Fin n → ℝ) : gradCLM g h = g ⬝ᵥ h := by
  simp [gradCLM, dotProduct]

/-- **(12.22)** (HM, p. 735): the linear form `z(x) = a′x = Σᵢ aᵢxᵢ`. -/
theorem eq_12_22 {n : ℕ} (a x : Fin n → ℝ) : a ⬝ᵥ x = ∑ i, a i * x i := rfl

/-- **(12.23)** (HM, p. 735): `∇(a′x) = a`. -/
theorem eq_12_23 {n : ℕ} (a x : Fin n → ℝ) : HasFDerivAt (fun x => a ⬝ᵥ x) (gradCLM a) x := by
  have h : (fun x => a ⬝ᵥ x) = fun x => gradCLM a x := funext fun x => (gradCLM_apply a x).symm
  rw [h]
  exact (gradCLM a).hasFDerivAt

/-- **(12.24)** (HM, p. 736): `∂(x′a)/∂x = a`. -/
theorem eq_12_24 {n : ℕ} (a x : Fin n → ℝ) : HasFDerivAt (fun x => x ⬝ᵥ a) (gradCLM a) x := by
  have h : (fun x => x ⬝ᵥ a) = fun x => a ⬝ᵥ x := funext fun x => dotProduct_comm x a
  rw [h]
  exact eq_12_23 a x

/-- **(12.25a)** (HM, p. 736): `∂(u′Bx)/∂x = (u′B)′ = B′u`, for `u ∈ ℝᵐ`, `B ∈ ℝ^{m×n}`. -/
theorem eq_12_25a {m n : ℕ} (u : Fin m → ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun x => u ⬝ᵥ (B *ᵥ x)) (gradCLM (Bᵀ *ᵥ u)) x := by
  have h : (fun x => u ⬝ᵥ (B *ᵥ x)) = fun x => (Bᵀ *ᵥ u) ⬝ᵥ x := by
    funext x
    rw [dotProduct_mulVec, mulVec_transpose]
  rw [h]
  exact eq_12_23 _ x

/-- **(12.25b)** (HM, p. 736): `∂(u′Bx)/∂u = Bx`. -/
theorem eq_12_25b {m n : ℕ} (u : Fin m → ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun u => u ⬝ᵥ (B *ᵥ x)) (gradCLM (B *ᵥ x)) u :=
  eq_12_24 (B *ᵥ x) u

/-- **(12.26)** (HM, p. 736): the quadratic form `q(x) = x′Ax` written as
`Σᵢ Σⱼ aᵢⱼxᵢxⱼ = Σᵢ aᵢᵢxᵢ² + Σᵢ Σ_{j ≠ i} aᵢⱼxᵢxⱼ`. -/
theorem eq_12_26_expand {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ j, A i j * x i * x j ∧
      x ⬝ᵥ (A *ᵥ x) = ∑ i, A i i * x i ^ 2 +
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), A i j * x i * x j := by
  have h1 : x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ j, A i j * x i * x j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨h1, ?_⟩
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j = i)]
  simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
  ring

/-- **(12.26)** (HM, p. 736), last form: `q(x) = Σᵢ aᵢᵢxᵢ² + Σᵢ Σ_{j > i} (aᵢⱼ + aⱼᵢ)xᵢxⱼ`. -/
theorem eq_12_26_upper {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ i, A i i * x i ^ 2 +
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), (A i j + A j i) * x i * x j := by
  rw [(eq_12_26_expand A x).2]
  congr 1
  have hsplit : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), A i j * x i * x j =
      ∑ j ∈ Finset.univ.filter (fun j => i < j), A i j * x i * x j +
        ∑ j ∈ Finset.univ.filter (fun j => j < i), A i j * x i * x j := by
    intro i
    rw [← Finset.sum_union]
    · congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩
    · rw [Finset.disjoint_filter]
      intro j _ h1 h2
      exact lt_asymm h1 h2
  simp only [hsplit, Finset.sum_add_distrib, add_mul]
  congr 1
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.univ.filter fun i => j < i)]
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · intro i j
    simp

/-- HM, p. 736: the symmetrised matrix `Ã = (A + A′)/2` is symmetric and represents the same
quadratic form, `x′Ax = x′Ãx`. -/
theorem qf_symmetrise {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ((1 / 2 : ℝ) • (A + Aᵀ))ᵀ = (1 / 2 : ℝ) • (A + Aᵀ) ∧
      ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ x) := by
  refine ⟨by rw [transpose_smul, transpose_add, transpose_transpose, add_comm], fun x => ?_⟩
  have h : x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, h, smul_eq_mul]
  ring

/-- **(12.27)** (HM, p. 736): `∇(x′Ax) = (A + A′)x = 2Ãx`. -/
theorem eq_12_27 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun x => x ⬝ᵥ (A *ᵥ x)) (gradCLM ((A + Aᵀ) *ᵥ x)) x ∧
      (A + Aᵀ) *ᵥ x = (2 : ℝ) • (((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ x) := by
  refine ⟨?_, by rw [smul_mulVec, smul_smul]; norm_num⟩
  have hf : (fun x => x ⬝ᵥ (A *ᵥ x)) = fun x => ∑ i, ∑ j, A i j * (x i * x j) := by
    funext x
    rw [(eq_12_26_expand A x).1]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hf]
  have hd : HasFDerivAt (fun x : Fin n → ℝ => ∑ i, ∑ j, A i j * (x i * x j))
      (∑ i, ∑ j, A i j • (x i • (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ) +
        x j • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) x := by
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
    exact ((hasFDerivAt_apply i x).mul (hasFDerivAt_apply j x)).const_mul (A i j)
  convert hd using 1
  ext h
  simp only [gradCLM_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct, add_mulVec, Pi.add_apply, mulVec,
    transpose_apply]
  simp only [add_mul, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- HM, p. 736: `A` is positive semidefinite, `x′Ax ≥ 0` for all `x`. -/
def IsPSDQ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)

/-- HM, p. 736: `A` is positive definite, `x′Ax > 0` for all `x ≠ 0`. -/
def IsPDQ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)

/-- HM, p. 736: `A` is negative semidefinite, `x′Ax ≤ 0` for all `x`. -/
def IsNSDQ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ 0

/-- HM, p. 736: `A` is negative definite, `x′Ax < 0` for all `x ≠ 0`. -/
def IsNDQ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ x, x ≠ 0 → x ⬝ᵥ (A *ᵥ x) < 0

/-- HM, p. 736: `A` is negative (semi)definite iff `−A` is positive (semi)definite. -/
theorem qf_neg_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (IsNSDQ A ↔ IsPSDQ (-A)) ∧ (IsNDQ A ↔ IsPDQ (-A)) := by
  simp only [IsNSDQ, IsPSDQ, IsNDQ, IsPDQ, neg_mulVec, dotProduct_neg, neg_nonneg, neg_pos]
  exact ⟨trivial, trivial⟩

/-- For symmetric `A`, the book's positive (semi)definiteness is Mathlib's. -/
theorem qf_pd_iff_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) :
    (IsPDQ A ↔ A.PosDef) ∧ (IsPSDQ A ↔ A.PosSemidef) := by
  have hH : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA
  rw [posDef_iff_dotProduct_mulVec, posSemidef_iff_dotProduct_mulVec]
  simp only [IsPDQ, IsPSDQ, star_trivial]
  exact ⟨⟨fun h => ⟨hH, h⟩, fun h => h.2⟩, ⟨fun h => ⟨hH, h⟩, fun h => h.2⟩⟩

/-- HM, p. 736: `x′B′Bx = v′v = Σᵢ vᵢ² ≥ 0` with `v = Bx`, so `B′B` is positive semidefinite. -/
theorem btb_psd {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    (∀ x, x ⬝ᵥ ((Bᵀ * B) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x)) ∧ IsPSDQ (Bᵀ * B) := by
  have h : ∀ x, x ⬝ᵥ ((Bᵀ * B) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := fun x => by
    rw [← mulVec_mulVec, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  exact ⟨h, fun x => by rw [h]; exact dotProduct_self_star_nonneg _⟩

/-- HM, p. 736, corrected: `B′B` is positive definite iff `Bx = 0` only for `x = 0`, i.e. iff
`B` has full column rank `n`. -/
theorem btb_pd_iff {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    (IsPDQ (Bᵀ * B) ↔ ∀ x, B *ᵥ x = 0 → x = 0) ∧
      ((∀ x, B *ᵥ x = 0 → x = 0) ↔ B.rank = n) := by
  refine ⟨⟨fun h x hx => ?_, fun h x hx => ?_⟩, ?_⟩
  · by_contra hx0
    have := h x hx0
    rw [(btb_psd B).1, hx, dotProduct_zero] at this
    exact lt_irrefl 0 this
  · rw [(btb_psd B).1]
    have hB : B *ᵥ x ≠ 0 := fun h0 => hx (h x h0)
    exact dotProduct_star_self_pos_iff.2 hB
  · rw [← ker_mulVecLin_eq_bot_iff, LinearMap.ker_eq_bot]
    change Function.Injective B.mulVec ↔ _
    rw [mulVec_injective_iff, linearIndependent_iff_card_eq_finrank_span, rank_eq_finrank_span_cols,
      Fintype.card_fin, Set.finrank, eq_comm]

/-- HM, p. 736, as printed, is false: `B′B` need not be positive definite (`B = 0`). -/
theorem btb_pd_printed_false {m n : ℕ} :
    ¬ IsPDQ ((0 : Matrix (Fin m) (Fin (n + 1)) ℝ)ᵀ * (0 : Matrix (Fin m) (Fin (n + 1)) ℝ)) := by
  intro h
  have := h (Pi.single (0 : Fin (n + 1)) (1 : ℝ)) (by simp)
  simp at this

end HM.LinearAlgebra
