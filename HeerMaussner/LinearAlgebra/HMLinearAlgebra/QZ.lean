/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import DifferenceEquations.QZ
import Mathlib.Order.WithBot

/-!
# The QZ (generalised Schur) factorisation, sorted by modulus

HM, §12.9.3, (12.34), pp. 740–741. For the pencil `A − λB` (`A`, `B` complex `n × n`) the
generalised eigenvalues solve `|A − λB| = 0`, and the QZ factorisation is `S = UᴴBV`,
`T = UᴴAV` with `S`, `T` upper triangular and `U`, `V` unitary; the eigenvalues are
`λᵢ = tᵢᵢ/sᵢᵢ` (`sᵢᵢ ≠ 0`), a pair with `sᵢᵢ = 0` is an infinite eigenvalue, and the factors
can be chosen with the eigenvalues in ascending order of modulus.

Existence for a regular pencil and the eigenvalue formula are Miao's Theorem 1.4.4 (in Miao's
convention, `(A, B)` there is `(B, A)` here). Miao proves only a two-block ordering; the full
ascending order is proved here (`qz_sorted`), by the same deflation induction, deflating at
each step with an eigenpair of minimal modulus.

* `qzKey s t ∈ [0, ∞]`: the modulus `|t/s|` of the eigenvalue of a diagonal pair, `∞` when
  `s = 0`; `qzKey_smul`: it depends only on the ratio.
* `qz_min_eigenpair`: a regular pencil has a generalised eigenvector whose eigenvalue has
  minimal modulus among all eigenvalues.
* `qz_sorted`: unitary `Q`, `Z` with `QAZ`, `QBZ` upper triangular and the diagonal pairs in
  ascending order of `qzKey`.
* `eq_12_34`: the book's statement, for a regular pencil (`|A − λB| ≢ 0`).
* `qz_reverse_eigenvalue`, `qz_infinite_eigenvalue`: if `tᵢᵢ ≠ 0`, then `μ = sᵢᵢ/tᵢᵢ` solves
  `|μA − B| = 0`; for `sᵢᵢ = 0` this is `μ = 0`, the infinite eigenvalue `λ`.

**Correction.** The eigenvalue formula needs a regular pencil, which the book does not state:
for `A = B = 0` every `λ` solves `|A − λB| = 0`, but `S = T = 0` has no `sᵢᵢ ≠ 0`
(`qz_singular_pencil`).
-/

namespace HM.LinearAlgebra

open Matrix Miao.DifferenceEquations

/-- The modulus `|t/s| ∈ [0, ∞]` of the generalised eigenvalue `t/s` of a diagonal pair
`(s, t)`; `∞` (an infinite eigenvalue) when `s = 0`. -/
noncomputable def qzKey (s t : ℂ) : WithTop ℝ := if s = 0 then ⊤ else ((‖t‖ / ‖s‖ : ℝ) : WithTop ℝ)

/-- For `s ≠ 0`, `qzKey s t = |t/s|`. -/
theorem qzKey_of_ne {s : ℂ} (hs : s ≠ 0) (t : ℂ) : qzKey s t = ((‖t / s‖ : ℝ) : WithTop ℝ) := by
  simp [qzKey, hs]

/-- `qzKey` depends only on the ratio `t/s`. -/
theorem qzKey_smul {c : ℂ} (hc : c ≠ 0) (s t : ℂ) : qzKey (c * s) (c * t) = qzKey s t := by
  by_cases hs : s = 0
  · simp [qzKey, hs]
  · simp only [qzKey, mul_eq_zero, hc, hs, or_self, ↓reduceIte, norm_mul]
    rw [mul_div_mul_left _ _ (norm_ne_zero_iff.2 hc)]

/-- A regular pencil of size `n + 1` has a generalised eigenvector `z`, `s Bz = t Az` with
`(s, t) ≠ 0`, whose eigenvalue has minimal modulus among all generalised eigenvalues. -/
theorem qz_min_eigenpair {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hreg : IsRegular A B) :
    ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ s • (B *ᵥ z) = t • (A *ᵥ z) ∧
      ∀ σ τ : ℂ, (σ ≠ 0 ∨ τ ≠ 0) → (σ • B - τ • A).det = 0 → qzKey s t ≤ qzKey σ τ := by
  obtain ⟨Q, hQ, Z, hZ, hS, hT, -⟩ :=
    exists_qz_ordered (fun _ _ => True) (fun _ _ _ _ => Iff.rfl) (n + 1) A B hreg
  set S := Q * A * Z
  set T := Q * B * Z
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => qzKey (S i i) (T i i))
    Finset.univ_nonempty
  have hdet : ∀ σ τ : ℂ, (σ • B - τ • A).det = 0 ↔ ∃ j, σ * T j j - τ * S j j = 0 := by
    intro σ τ
    have h := det_conj_lincomb Q Z B A σ τ
    rw [det_upper_lincomb hS hT] at h
    have hp : (∃ j, σ * T j j - τ * S j j = 0) ↔ ∏ j, (σ * T j j - τ * S j j) = 0 := by
      simp [Finset.prod_eq_zero_iff]
    rw [hp, h]
    simp [det_ne_zero_of_unitary hQ, det_ne_zero_of_unitary hZ]
  have hst := diag_ne_zero_of_regular hreg hQ hZ hS hT i₀
  have h0 : (S i₀ i₀ • B - T i₀ i₀ • A).det = 0 := (hdet _ _).2 ⟨i₀, by ring⟩
  obtain ⟨z, hz, hz0⟩ := exists_mulVec_eq_zero_iff.2 h0
  refine ⟨z, hz, S i₀ i₀, T i₀ i₀, hst, ?_, fun σ τ hστ hd => ?_⟩
  · rwa [sub_mulVec, smul_mulVec, smul_mulVec, sub_eq_zero] at hz0
  · obtain ⟨j, hj⟩ := (hdet σ τ).1 hd
    obtain ⟨c, hc, hSj, hTj⟩ := proportional_of_cross hστ
      (diag_ne_zero_of_regular hreg hQ hZ hS hT j) (by linear_combination hj)
    have hSj' : S j j = c * σ := hSj
    have hTj' : T j j = c * τ := hTj
    have := hmin j (Finset.mem_univ j)
    rwa [hSj', hTj', qzKey_smul hc] at this

/-- **Sorted QZ** (beyond the text; HM, p. 741): a regular pencil has unitary `Q`, `Z` with
`QAZ` and `QBZ` upper triangular and the diagonal pairs in ascending order of the modulus of
their eigenvalues (infinite eigenvalues last). -/
theorem qz_sorted :
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), IsRegular A B →
      ∃ Q ∈ unitaryGroup (Fin n) ℂ, ∃ Z ∈ unitaryGroup (Fin n) ℂ,
        (Q * A * Z).IsUpperTriangular ∧ (Q * B * Z).IsUpperTriangular ∧
        ∀ i j : Fin n, i ≤ j →
          qzKey ((Q * A * Z) i i) ((Q * B * Z) i i) ≤
            qzKey ((Q * A * Z) j j) ((Q * B * Z) j j) := by
  intro n
  induction n with
  | zero =>
    intro A B _
    exact ⟨1, one_mem _, 1, one_mem _, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro A B hreg
    obtain ⟨z, hz, s, t, hst, he, hmin⟩ := qz_min_eigenpair hreg
    obtain ⟨V, hV, W, hW, hMc, hNc, hprop, hnz⟩ := deflate hreg hz hst he
    set M := V * A * W with hMdef
    set N := V * B * W with hNdef
    set A' := M.submatrix Fin.succ Fin.succ
    set B' := N.submatrix Fin.succ Fin.succ
    have hdefl : ∀ a b : ℂ,
        (a • N - b • M).det = (a * N 0 0 - b * M 0 0) * (a • B' - b • A').det := by
      intro a b
      rw [det_of_col_zero _ (fun i => by simp [hMc i, hNc i])]
      rfl
    have hreg' : IsRegular A' B' := by
      obtain ⟨α, hα⟩ := hreg
      refine ⟨α, fun h0 => hα ?_⟩
      have h1 : (α • M - N).det = (α * M 0 0 - N 0 0) * (α • A' - B').det := by
        rw [det_of_col_zero _ (fun i => by simp [hMc i, hNc i])]
        rfl
      have h2 := det_conj_lincomb V W A B α 1
      rw [one_smul, one_smul, ← hMdef, ← hNdef, h1, h0, mul_zero] at h2
      simpa [det_ne_zero_of_unitary hV, det_ne_zero_of_unitary hW] using h2.symm
    obtain ⟨Q', hQ', Z', hZ', hS', hT', hsort'⟩ := ih A' B' hreg'
    have hS := assemble_apply Q' Z' M hMc
    have hT := assemble_apply Q' Z' N hNc
    have hassoc : ∀ X, blockOne Q' * V * X * (W * blockOne Z') =
        blockOne Q' * (V * X * W) * blockOne Z' := fun X => by simp only [Matrix.mul_assoc]
    refine ⟨blockOne Q' * V, mul_mem (blockOne_mem hQ') hV, W * blockOne Z',
      mul_mem hW (blockOne_mem hZ'), ?_⟩
    rw [hassoc A, hassoc B, ← hMdef, ← hNdef]
    refine ⟨assemble_upper Q' Z' M hMc hS', assemble_upper Q' Z' N hNc hT', ?_⟩
    -- the leading pair has the minimal modulus
    obtain ⟨c, hc, hM0, hN0⟩ := proportional_of_cross hst hnz hprop
    have hlead : ∀ i : Fin n,
        qzKey (M 0 0) (N 0 0) ≤ qzKey ((Q' * A' * Z') i i) ((Q' * B' * Z') i i) := by
      intro i
      rw [hM0, hN0, qzKey_smul hc]
      set σ := (Q' * A' * Z') i i with hσ
      set τ := (Q' * B' * Z') i i with hτ
      have hne : σ ≠ 0 ∨ τ ≠ 0 := diag_ne_zero_of_regular hreg' hQ' hZ' hS' hT' i
      have hdet' : (σ • B' - τ • A').det = 0 := by
        have h1 := det_conj_lincomb Q' Z' B' A' σ τ
        rw [det_upper_lincomb hS' hT',
          Finset.prod_eq_zero (Finset.mem_univ i) (by rw [← hσ, ← hτ]; ring)] at h1
        simpa [det_ne_zero_of_unitary hQ', det_ne_zero_of_unitary hZ'] using h1.symm
      have hdetMN : (σ • N - τ • M).det = 0 := by rw [hdefl, hdet', mul_zero]
      have hdetAB : (σ • B - τ • A).det = 0 := by
        have h1 := det_conj_lincomb V W B A σ τ
        rw [← hMdef, ← hNdef, hdetMN] at h1
        simpa [det_ne_zero_of_unitary hV, det_ne_zero_of_unitary hW] using h1.symm
      exact hmin σ τ hne hdetAB
    intro i j hij
    induction j using Fin.cases with
    | zero =>
      have hi : i = 0 := le_antisymm hij (Fin.zero_le _)
      rw [hi]
    | succ j =>
      rw [hS.2.2, hT.2.2]
      induction i using Fin.cases with
      | zero => rw [hS.1, hT.1]; exact hlead j
      | succ i =>
        rw [hS.2.2, hT.2.2]
        exact hsort' i j (Fin.succ_le_succ_iff.1 hij)

/-- `|αB − A| = (−1)ⁿ|A − αB|`: the pencil `A − λB` is regular in the book's sense iff `(B, A)`
is regular in Miao's. -/
theorem qz_regular_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (∃ lam : ℂ, (A - lam • B).det ≠ 0) ↔ IsRegular B A := by
  have h : ∀ lam : ℂ, (lam • B - A).det = (-1) ^ n * (A - lam • B).det := fun lam => by
    rw [← neg_sub, ← neg_one_smul ℂ (A - lam • B), det_smul, Fintype.card_fin]
  have hpow : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · rintro ⟨lam, hlam⟩
    exact ⟨lam, by rw [h]; exact mul_ne_zero hpow hlam⟩
  · rintro ⟨lam, hlam⟩
    refine ⟨lam, fun h0 => hlam ?_⟩
    rw [h, h0, mul_zero]

/-- **(12.34)** (HM, p. 740), for a regular pencil `A − λB`: there are unitary `U`, `V`
(`UᴴU = VᴴV = I`) such that `S = UᴴBV` and `T = UᴴAV` are upper triangular, `sᵢᵢ`, `tᵢᵢ` are
never both zero, the solutions of `|A − λB| = 0` are exactly `λᵢ = tᵢᵢ/sᵢᵢ` (`sᵢᵢ ≠ 0`), and the
`λᵢ` appear in ascending order of modulus (infinite eigenvalues, `sᵢᵢ = 0`, last). -/
theorem eq_12_34 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hreg : ∃ lam : ℂ, (A - lam • B).det ≠ 0) :
    ∃ U V : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      (Uᴴ * B * V).IsUpperTriangular ∧ (Uᴴ * A * V).IsUpperTriangular ∧
      (∀ i, (Uᴴ * B * V) i i ≠ 0 ∨ (Uᴴ * A * V) i i ≠ 0) ∧
      {lam : ℂ | (A - lam • B).det = 0} =
        {lam | ∃ i, (Uᴴ * B * V) i i ≠ 0 ∧ lam = (Uᴴ * A * V) i i / (Uᴴ * B * V) i i} ∧
      ∀ i j, i ≤ j → qzKey ((Uᴴ * B * V) i i) ((Uᴴ * A * V) i i) ≤
        qzKey ((Uᴴ * B * V) j j) ((Uᴴ * A * V) j j) := by
  have hr := (qz_regular_iff A B).1 hreg
  obtain ⟨Q, hQ, Z, hZ, hS, hT, hsort⟩ := qz_sorted n B A hr
  have hUH : (star Q)ᴴ = Q := by rw [← star_eq_conjTranspose, star_star]
  refine ⟨star Q, Z, ?_, ?_, ?_⟩
  · rw [hUH]; exact mem_unitaryGroup_iff.1 hQ
  · rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.1 hZ
  rw [hUH]
  refine ⟨hS, hT, diag_ne_zero_of_regular hr hQ hZ hS hT, ?_, hsort⟩
  rw [← genEigenvalues_eq_diag hr hQ hZ hS hT]
  ext lam
  change _ ↔ IsGenEigenvalue B A lam
  rw [isGenEigenvalue_iff_det]
  rfl

/-- HM, pp. 740–741: if `tᵢᵢ ≠ 0`, then `μ = sᵢᵢ/tᵢᵢ` solves `|μA − B| = 0`, for any unitary `U`,
`V` making `S = UᴴBV`, `T = UᴴAV` upper triangular. -/
theorem qz_reverse_eigenvalue {n : ℕ} (A B U V : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) (hS : (Uᴴ * B * V).IsUpperTriangular) (hT : (Uᴴ * A * V).IsUpperTriangular)
    (i : Fin n) (ht : (Uᴴ * A * V) i i ≠ 0) :
    (((Uᴴ * B * V) i i / (Uᴴ * A * V) i i) • A - B).det = 0 := by
  set μ := (Uᴴ * B * V) i i / (Uᴴ * A * V) i i
  have h := det_conj_lincomb Uᴴ V A B μ 1
  rw [det_upper_lincomb hS hT, Finset.prod_eq_zero (Finset.mem_univ i)
    (by simp only [μ]; field_simp; ring), one_smul] at h
  have hUd : Uᴴ.det ≠ 0 := det_ne_zero_of_left_inverse (mul_eq_one_comm.1 hU)
  have hVd : V.det ≠ 0 := det_ne_zero_of_right_inverse (mul_eq_one_comm.1 hV)
  rcases mul_eq_zero.1 h.symm with h1 | h1
  · exact (mul_eq_zero.1 h1).resolve_left hUd
  · exact absurd h1 hVd

/-- HM, pp. 740–741: if `sᵢᵢ = 0` and `tᵢᵢ ≠ 0`, the eigenvalue `μᵢ = sᵢᵢ/tᵢᵢ = 0` of
`|μA − B| = 0` is defined and equal to zero: `λᵢ` is an 'infinite eigenvalue'. -/
theorem qz_infinite_eigenvalue {n : ℕ} (A B U V : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) (hS : (Uᴴ * B * V).IsUpperTriangular) (hT : (Uᴴ * A * V).IsUpperTriangular)
    (i : Fin n) (hs : (Uᴴ * B * V) i i = 0) (ht : (Uᴴ * A * V) i i ≠ 0) :
    ((0 : ℂ) • A - B).det = 0 := by
  have h := qz_reverse_eigenvalue A B U V hU hV hS hT i ht
  rwa [hs, zero_div] at h

/-- HM, p. 740, as printed, needs a regular pencil: for `A = B = 0` (`1 × 1`), with `U = V = I`
and `S = T = 0` upper triangular, every `λ` solves `|A − λB| = 0` but no `sᵢᵢ ≠ 0` exists. -/
theorem qz_singular_pencil :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 0
    let B : Matrix (Fin 1) (Fin 1) ℂ := 0
    let U : Matrix (Fin 1) (Fin 1) ℂ := 1
    let V : Matrix (Fin 1) (Fin 1) ℂ := 1
    Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (Uᴴ * B * V).IsUpperTriangular ∧
      (Uᴴ * A * V).IsUpperTriangular ∧
      {lam : ℂ | (A - lam • B).det = 0} ≠
        {lam | ∃ i, (Uᴴ * B * V) i i ≠ 0 ∧ lam = (Uᴴ * A * V) i i / (Uᴴ * B * V) i i} := by
  intro A B U V
  refine ⟨by simp [U], by simp [V], fun i j h => by simp [B], fun i j h => by simp [A], ?_⟩
  intro h
  have h0 : (0 : ℂ) ∈ {lam : ℂ | (A - lam • B).det = 0} := by simp [A, B]
  rw [h] at h0
  obtain ⟨i, hi, -⟩ := h0
  exact hi (by simp [B])

end HM.LinearAlgebra
