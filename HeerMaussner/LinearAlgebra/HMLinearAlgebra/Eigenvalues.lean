/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import DifferenceEquations.Spectral
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Eigenvalues and eigenvectors

HM, §12.8, pp. 737–738, for a complex square matrix `A` (a real matrix enters through
`A.map (↑)`).

* `eq_12_28`: `Av = λv ⇔ (A − λI)v = 0`; `left_eigvec_iff`: a left eigenvector `v′A = λv′` is a
  right eigenvector of `A′`.
* `eig_iff_det`: (12.28) has a solution `v ≠ 0` iff `|A − λI| = 0`; `eig_det_eq_charpoly`:
  `|A − λI| = (−1)ⁿ p_A(λ)` for the characteristic polynomial `p_A` of degree `n`
  (`eig_charpoly_degree`); `eig_exists`: by the Fundamental Theorem of Algebra an eigenvalue exists;
  `eig_card_roots`: counted with multiplicity there are exactly `n` roots (footnote 7).
* `eig_smul`: nonzero multiples of eigenvectors are eigenvectors; `eig_normalize`: they can be
  normalised to unit length.
* `eig_unitary_norm`: every eigenvalue of a unitary matrix has `|λ| = 1`.
* `eq_12_29a`, `eq_12_29b`: `Σλᵢ = tr A` and `Πλᵢ = |A|`, the roots counted with multiplicity.
* `IsGenEigvec`: `v` is a generalised eigenvector of rank `m`; `genEigvec_rank_one`: rank one
  means eigenvector; `genEigvec_mem`: generalised eigenvectors lie in the generalised eigenspace,
  and `genEigenspaces_span`: these span `ℂⁿ`.
* `stableE`, `centerE`, `unstableE`: the stable, centre and unstable eigenspaces `Eˢ`, `Eᶜ`, `Eᵘ`
  (eigenvalues inside, on and outside the unit circle); `eigenspace_partition`:
  `ℂⁿ = Eˢ ⊕ Eᶜ ⊕ Eᵘ`; `eig_subspace_invariant`: each is `A`-invariant;
  `stableE_tendsto_iff` and `stableE_finrank` (from Miao): `Aᵗv → 0` exactly on `Eˢ`, whose
  dimension is the number of roots inside the unit circle.
-/

namespace HM.LinearAlgebra

open Matrix Polynomial Filter Topology

/-- **(12.28)** (HM, p. 737): `Av = λv ⇔ (A − λI)v = 0`. -/
theorem eq_12_28 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (v : Fin n → ℂ) :
    A *ᵥ v = lam • v ↔ (A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v = 0 := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

/-- HM, p. 737: a left eigenvector, `v′A = λv′`, is a right eigenvector of `A′`. -/
theorem left_eigvec_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (v : Fin n → ℂ) :
    v ᵥ* A = lam • v ↔ Aᵀ *ᵥ v = lam • v := by
  rw [mulVec_transpose]

/-- HM, p. 737: (12.28) has a nontrivial solution iff `|A − λI| = 0`. -/
theorem eig_iff_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    (∃ v ≠ 0, A *ᵥ v = lam • v) ↔ (A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  simp only [eq_12_28]

/-- HM, p. 737: `|A − λI| = (−1)ⁿ p_A(λ)`, a polynomial in `λ`. -/
theorem eig_det_eq_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    (A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).det = (-1) ^ n * A.charpoly.eval lam := by
  rw [eval_charpoly]
  have h : A - lam • (1 : Matrix (Fin n) (Fin n) ℂ) = (-1 : ℂ) • (scalar (Fin n) lam - A) := by
    simp only [scalar_apply, neg_smul, one_smul, neg_sub]
    rw [smul_one_eq_diagonal]
  rw [h, det_smul, Fintype.card_fin]

/-- HM, p. 737: the characteristic polynomial has degree `n`. -/
theorem eig_charpoly_degree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.charpoly.natDegree = n := by
  rw [charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- HM, p. 737: by the Fundamental Theorem of Algebra, `|A − λI| = 0` has a root, so `A` has an
eigenvalue (`n ≥ 1`). -/
theorem eig_exists {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∃ lam : ℂ, ∃ v ≠ 0, A *ᵥ v = lam • v := by
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root A.charpoly
    (by rw [degree_eq_natDegree (charpoly_monic A).ne_zero, eig_charpoly_degree]
        exact_mod_cast Nat.succ_ne_zero n)
  refine ⟨lam, (eig_iff_det A lam).2 ?_⟩
  rw [eig_det_eq_charpoly, hlam.eq_zero, mul_zero]

/-- HM, p. 737 and footnote 7: counted with multiplicity, `|A − λI| = 0` has exactly `n` roots,
and every root is an eigenvalue. -/
theorem eig_card_roots {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.charpoly.roots.card = n ∧ ∀ lam ∈ A.charpoly.roots, ∃ v ≠ 0, A *ᵥ v = lam • v := by
  refine ⟨by rw [IsAlgClosed.card_roots_eq_natDegree, eig_charpoly_degree], fun lam hlam => ?_⟩
  refine (eig_iff_det A lam).2 ?_
  rw [eig_det_eq_charpoly, ((mem_roots (charpoly_monic A).ne_zero).1 hlam).eq_zero, mul_zero]

/-- HM, p. 737: if `v` solves (12.28), so does `cv`. -/
theorem eig_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam c : ℂ) {v : Fin n → ℂ}
    (hv : A *ᵥ v = lam • v) : A *ᵥ (c • v) = lam • (c • v) := by
  rw [mulVec_smul, hv, smul_comm]

/-- HM, p. 737: an eigenvector can be normalised to unit length. -/
theorem eig_normalize {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) {v : Fin n → ℂ}
    (hv : A *ᵥ v = lam • v) (hv0 : v ≠ 0) :
    ∃ w : Fin n → ℂ, A *ᵥ w = lam • w ∧ ‖WithLp.toLp 2 w‖ = 1 := by
  have hn : ‖WithLp.toLp 2 v‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    exact fun h => hv0 (congrArg WithLp.ofLp h)
  refine ⟨((‖WithLp.toLp 2 v‖⁻¹ : ℝ) : ℂ) • v, eig_smul A lam _ hv, ?_⟩
  rw [WithLp.toLp_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm,
    inv_mul_cancel₀ hn]

open ComplexOrder in
/-- HM, p. 737: all eigenvalues of a unitary matrix (`AᴴA = I`) have absolute value one. -/
theorem eig_unitary_norm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ * A = 1) {lam : ℂ}
    {v : Fin n → ℂ} (hv0 : v ≠ 0) (hv : A *ᵥ v = lam • v) : ‖lam‖ = 1 := by
  have h1 : star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hA, vecMul_one]
  rw [hv, star_smul, smul_dotProduct, dotProduct_smul, smul_smul] at h1
  have hvv : star v ⬝ᵥ v ≠ 0 := fun h => hv0 (dotProduct_star_self_eq_zero.1 h)
  have h2 : star lam * lam = 1 := by
    have := h1
    rw [smul_eq_mul] at this
    have h3 : (star lam * lam - 1) * (star v ⬝ᵥ v) = 0 := by rw [sub_mul, this, one_mul, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hvv)
  have h4 : (‖lam‖ : ℂ) ^ 2 = 1 := by
    rw [← Complex.conj_mul', ← h2]
    rfl
  have h5 : ‖lam‖ ^ 2 = 1 := by exact_mod_cast h4
  nlinarith [norm_nonneg lam, sq_nonneg (‖lam‖ - 1)]

/-- **(12.29a)** (HM, p. 737): the sum of the eigenvalues (with multiplicity) is `tr A`. -/
theorem eq_12_29a {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : A.charpoly.roots.sum = A.trace :=
  (trace_eq_sum_roots_charpoly A).symm

/-- **(12.29b)** (HM, p. 737): the product of the eigenvalues (with multiplicity) is `|A|`. -/
theorem eq_12_29b {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : A.charpoly.roots.prod = A.det :=
  (det_eq_prod_roots_charpoly A).symm

/-- HM, p. 737: `v` is a generalised right eigenvector of rank `m ≥ 1` for `λ`:
`(A − λI)ᵐv = 0` but `(A − λI)^{m−1}v ≠ 0`. -/
def IsGenEigvec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (m : ℕ) (v : Fin n → ℂ) :
    Prop :=
  1 ≤ m ∧ ((A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ m) *ᵥ v = 0 ∧
    ((A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ (m - 1)) *ᵥ v ≠ 0

/-- HM, p. 737: (12.28) is the case `m = 1`: a generalised eigenvector of rank one is an
eigenvector. -/
theorem genEigvec_rank_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (v : Fin n → ℂ) :
    IsGenEigvec A lam 1 v ↔ v ≠ 0 ∧ A *ᵥ v = lam • v := by
  simp only [IsGenEigvec, le_refl, pow_one, tsub_self, pow_zero, one_mulVec, true_and, eq_12_28]
  exact And.comm

/-- Matrix powers act as powers of the operator `toLin' A`. -/
theorem eig_toLin'_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (v : Fin n → ℂ) :
    ((toLin' M) ^ k) v = (M ^ k) *ᵥ v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, toLin'_apply, mulVec_mulVec, ← pow_succ]

/-- HM, p. 738: a generalised eigenvector lies in the generalised eigenspace of `λ`. -/
theorem genEigvec_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (m : ℕ)
    (v : Fin n → ℂ) (hv : IsGenEigvec A lam m v) :
    v ∈ Module.End.maxGenEigenspace (toLin' A) lam := by
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨m, ?_⟩
  have h : toLin' A - lam • (1 : Module.End ℂ (Fin n → ℂ)) =
      toLin' (A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [map_sub, map_smul, toLin'_one]
    rfl
  rw [h, eig_toLin'_pow]
  exact hv.2.1

/-- HM, p. 738: the generalised eigenvectors span `ℂⁿ`. -/
theorem genEigenspaces_span {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ⨆ lam, Module.End.maxGenEigenspace (toLin' A) lam = ⊤ :=
  Module.End.iSup_maxGenEigenspace_eq_top _

/-- HM, p. 738: the stable eigenspace `Eˢ`, spanned by the generalised eigenvectors of the
eigenvalues with modulus less than one. -/
noncomputable def stableE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Submodule ℂ (Fin n → ℂ) :=
  ⨆ μ ∈ {μ : ℂ | ‖μ‖ < 1}, Module.End.maxGenEigenspace (toLin' A) μ

/-- HM, p. 738: the centre eigenspace `Eᶜ` (modulus equal to one). -/
noncomputable def centerE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Submodule ℂ (Fin n → ℂ) :=
  ⨆ μ ∈ {μ : ℂ | ‖μ‖ = 1}, Module.End.maxGenEigenspace (toLin' A) μ

/-- HM, p. 738: the unstable eigenspace `Eᵘ` (modulus greater than one). -/
noncomputable def unstableE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Submodule ℂ (Fin n → ℂ) :=
  ⨆ μ ∈ {μ : ℂ | 1 < ‖μ‖}, Module.End.maxGenEigenspace (toLin' A) μ

/-- HM, p. 738: the eigenspace is partitioned into the stable, centre and unstable subspaces:
`ℂⁿ = Eˢ ⊕ Eᶜ ⊕ Eᵘ`. -/
theorem eigenspace_partition {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    stableE A ⊔ centerE A ⊔ unstableE A = ⊤ ∧ Disjoint (stableE A) (centerE A ⊔ unstableE A) ∧
      Disjoint (centerE A) (unstableE A) := by
  set f : Module.End ℂ (Fin n → ℂ) := toLin' A
  have hind := Module.End.independent_maxGenEigenspace f
  refine ⟨?_, ?_, ?_⟩
  · refine eq_top_iff.2 ((Module.End.iSup_maxGenEigenspace_eq_top f).symm.le.trans
      (iSup_le fun μ => ?_))
    rcases lt_trichotomy ‖μ‖ 1 with h | h | h
    · exact le_sup_of_le_left (le_sup_of_le_left
        (le_biSup (fun μ => Module.End.maxGenEigenspace f μ) (show μ ∈ {μ : ℂ | ‖μ‖ < 1} from h)))
    · exact le_sup_of_le_left (le_sup_of_le_right
        (le_biSup (fun μ => Module.End.maxGenEigenspace f μ) (show μ ∈ {μ : ℂ | ‖μ‖ = 1} from h)))
    · exact le_sup_of_le_right (le_biSup (fun μ => Module.End.maxGenEigenspace f μ)
        (show μ ∈ {μ : ℂ | 1 < ‖μ‖} from h))
  · have hle : centerE A ⊔ unstableE A ≤
        ⨆ μ ∈ {μ : ℂ | 1 ≤ ‖μ‖}, Module.End.maxGenEigenspace f μ :=
      sup_le (iSup₂_le fun μ hμ => le_biSup (fun μ => Module.End.maxGenEigenspace f μ)
          (show μ ∈ {μ : ℂ | 1 ≤ ‖μ‖} from (Set.mem_ofPred.1 hμ).ge))
        (iSup₂_le fun μ hμ => le_biSup (fun μ => Module.End.maxGenEigenspace f μ)
          (show μ ∈ {μ : ℂ | 1 ≤ ‖μ‖} from (Set.mem_ofPred.1 hμ).le))
    refine Disjoint.mono_right hle (hind.disjoint_biSup_biSup ?_)
    exact Set.disjoint_left.2 fun μ h1 h2 => by
      simp only [Set.mem_ofPred] at h1 h2; linarith
  · exact hind.disjoint_biSup_biSup (Set.disjoint_left.2 fun μ h1 h2 => by
      simp only [Set.mem_ofPred] at h1 h2; linarith)

/-- HM, p. 738: a span of generalised eigenspaces, such as `Eˢ`, `Eᶜ` or `Eᵘ`, is mapped into
itself by `A`. -/
theorem eig_subspace_invariant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (S : Set ℂ)
    {v : Fin n → ℂ} (hv : v ∈ ⨆ μ ∈ S, Module.End.maxGenEigenspace (toLin' A) μ) :
    A *ᵥ v ∈ ⨆ μ ∈ S, Module.End.maxGenEigenspace (toLin' A) μ := by
  have : (⨆ μ ∈ S, Module.End.maxGenEigenspace (toLin' A) μ) ≤
      (⨆ μ ∈ S, Module.End.maxGenEigenspace (toLin' A) μ).comap (toLin' A) :=
    iSup₂_le fun μ hμ w hw =>
      (le_biSup (fun μ => Module.End.maxGenEigenspace (toLin' A) μ) hμ)
      (Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl (toLin' A)) μ hw)
  have h := this hv
  rwa [Submodule.mem_comap, toLin'_apply] at h

/-- HM, p. 738 (with Miao, `tendsto_iff_mem_stable`): `Aᵗv → 0` exactly for `v ∈ Eˢ`. -/
theorem stableE_tendsto_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    Tendsto (fun t => (A ^ t) *ᵥ v) atTop (𝓝 0) ↔ v ∈ stableE A := by
  have h := Miao.DifferenceEquations.tendsto_iff_mem_stable (toLin' A) v
  simp only [eig_toLin'_pow] at h
  exact h

/-- HM, p. 738 (with Miao, `finrank_stableSubspace`): `dim Eˢ` is the number of characteristic
roots, with multiplicity, inside the unit circle. -/
theorem stableE_finrank {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ (stableE A) = (A.charpoly.roots.filter fun μ => ‖μ‖ < 1).card := by
  have h := Miao.DifferenceEquations.finrank_stableSubspace (toLin' A)
  rw [Matrix.charpoly_toLin'] at h
  exact h

end HM.LinearAlgebra
