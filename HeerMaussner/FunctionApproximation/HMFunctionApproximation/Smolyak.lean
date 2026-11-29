/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import HMFunctionApproximation.Chebyshev

/-!
# The Smolyak polynomial

HM, §13.9.4, pp. 783–787.

* The grid: `m₁ = 1`, `mᵢ = 2^{i−1} + 1` (13.46) (`smolM`, `smolyak_m_values`); `Gⁱ`, the
  extrema of `T_{mᵢ−1}` (`smolG`), has `mᵢ` points (`smolyak_G_card`); `G¹ = {0}`,
  `G² = {−1, 0, 1}`, `G³ = {−1, −√2/2, 0, √2/2, 1}` (`smolyak_G1`, `smolyak_G2`, `smolyak_G3`);
  the grids are nested, `Gⁱ ⊆ Gⁱ⁺¹` (`smolyak_G_nested`), because every `Gⁱ` is a set of
  extrema of a finer level (`smolyak_G_eq_level`).
* (13.48): `H^{d,λ}` (`smolH`); `H^{1,λ} = G^{1+λ}` (`smolyak_H1`); for `d = λ = 2` the index
  vectors are `(1, 3), (2, 2), (3, 1)` (`smolyak_H22_indices`) and (13.49) has 13 points, against
  25 for `G³ × G³` (`eq_13_49`).
* (13.51): the weights `(−1)^{d+λ−|i|} C(d − 1, d + λ − |i|)` are `−1` for `|i| = 3` and `1` for
  `|i| = 4` at `d = λ = 2` (`eq_13_51_weights`); combining the five tensor polynomials
  `pⁱ` (13.50) with these weights leaves each of the 13 terms `T_{l₁}T_{l₂}` listed on p. 787 once
  and cancels every other (`eq_13_51_terms`).
* (13.53): the 13 × 13 system on `H^{2,2}` is uniquely solvable (`eq_13_53_unisolvent`,
  `eq_13_53`), proved from the discrete orthogonality on the Gauss–Lobatto points
  (`smolyak_lobatto_unisolvent`); the 13 terms contain every `T_aT_b` with `a + b ≤ 2`, so the
  Smolyak interpolant reproduces those (`smolyak_exact_two`), the `d = λ = 2` instance of
  Barthelmann–Novak–Ritter, Theorem 4 (general case beyond the text, not formalised).

Corrections (all in the worked example). `i₂ = 2` gives `m_{i₂} = 3`, not `2`; `(i₁, i₂) = (2, 2)`
gives `m = 3, 3`, not `1, 3`; `(3, 1)` gives `5, 1`, not `1, 1` (`smolyak_m_values`). In `p^{2,1}`
the term `γ₂,₀T₂(z₁)T₁(z₂)` is `γ₂,₀T₂(z₁)T₀(z₂)`, and in `p^{2,2}` the term `γ₁,₂T₁(z₁)T₁(z₂)` is
`γ₁,₂T₁(z₁)T₂(z₂)` (`smolyak_p_indices`). In (13.50) the last sum starts at `l_d = 0`, not `1`.
"For `d = 1`, `H^{1,λ} = G^{m_{1+λ}}`" should read `G^{1+λ}`.
-/

namespace HM.FunctionApproximation

open Polynomial Polynomial.Chebyshev Real Finset

/-- HM, (13.46), p. 783: `m₁ = 1` and `mᵢ = 2^{i−1} + 1` for `i ≥ 2`. -/
def smolM (i : ℕ) : ℕ := if i ≤ 1 then 1 else 2 ^ (i - 1) + 1

/-- HM, p. 783–784, the worked example: `m₁ = 1`, `m₂ = 3`, `m₃ = 5`, `m₄ = 9`. -/
theorem smolyak_m_values : smolM 1 = 1 ∧ smolM 2 = 3 ∧ smolM 3 = 5 ∧ smolM 4 = 9 := by decide

/-- HM, (13.47), p. 784: `G¹ = {0}` and, for `i ≥ 2`, `Gⁱ` is the set of the `mᵢ` extrema
`cos(kπ/(mᵢ − 1))` of `T_{mᵢ−1}`. -/
noncomputable def smolG (i : ℕ) : Finset ℝ :=
  if i ≤ 1 then {0} else
    (range (smolM i)).image fun k : ℕ => cos ((k : ℝ) * π / (smolM i - 1 : ℕ))

/-- The indices on level `L` (the grid `cos(kπ/2^{L−1})`, `k = 0, …, 2^{L−1}`) of the points of
`Gⁱ`, `i ≤ L`. -/
def smolIdx (L i : ℕ) : Finset ℕ :=
  if i ≤ 1 then {2 ^ (L - 2)} else (range (smolM i)).image fun k => k * 2 ^ (L - i)

/-- The level-`L` grid point `cos(kπ/2^{L−1})`. -/
noncomputable def smolPt (L k : ℕ) : ℝ := cos (k * π / (2 ^ (L - 1) : ℕ))

/-- HM, p. 784: each `Gⁱ` (`1 ≤ i ≤ L`, `L ≥ 2`) consists of points of the level-`L` grid. -/
theorem smolyak_G_eq_level {L i : ℕ} (hL : 2 ≤ L) (hi : 1 ≤ i) (hiL : i ≤ L) :
    smolG i = (smolIdx L i).image (smolPt L) := by
  unfold smolG smolIdx
  split_ifs with h
  · have hi1 : i = 1 := by omega
    rw [image_singleton]
    congr 1
    unfold smolPt
    rw [show ((2 ^ (L - 2) : ℕ) : ℝ) * π / ((2 ^ (L - 1) : ℕ) : ℝ) = π / 2 by
      rw [show L - 1 = (L - 2) + 1 by omega]
      push_cast
      field_simp
      ring, cos_pi_div_two]
  · rw [image_image]
    refine image_congr (fun k _ => ?_)
    unfold smolPt smolM
    simp only [h, ↓reduceIte, Nat.add_sub_cancel, Function.comp_apply]
    congr 1
    rw [show L - 1 = (L - i) + (i - 1) by omega]
    push_cast
    rw [pow_add]
    field_simp

/-- **HM, p. 784**: the grids are nested, `Gⁱ ⊆ Gⁱ⁺¹` (`i ≥ 1`). -/
theorem smolyak_G_nested {i : ℕ} (hi : 1 ≤ i) : smolG i ⊆ smolG (i + 1) := by
  rw [smolyak_G_eq_level (L := i + 1) (by omega) hi (by omega),
    smolyak_G_eq_level (L := i + 1) (by omega) (by omega) le_rfl]
  apply image_subset_image
  intro k hk
  unfold smolIdx at hk ⊢
  simp only [show ¬ (i + 1 ≤ 1) by omega, ↓reduceIte, Nat.sub_self, pow_zero, mul_one,
    image_id', mem_range] at hk ⊢
  unfold smolM
  simp only [show ¬ (i + 1 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
  split_ifs at hk with h
  · rw [mem_singleton] at hk
    subst hk
    have : 2 ^ (i + 1 - 2) < 2 ^ i := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  · obtain ⟨k', hk', rfl⟩ := mem_image.mp hk
    rw [mem_range] at hk'
    unfold smolM at hk'
    simp only [h, ↓reduceIte] at hk'
    rw [show i + 1 - i = 1 by omega, pow_one]
    have : 2 ^ i = 2 ^ (i - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    omega

/-- HM, p. 784: `Gⁱ` has `mᵢ` points (an odd number). -/
theorem smolyak_G_card (i : ℕ) : (smolG i).card = smolM i := by
  unfold smolG
  split_ifs with h
  · simp [smolM, h]
  · rw [card_image_of_injOn, card_range]
    have hn : smolM i - 1 ≠ 0 := by unfold smolM; simp [h]
    have hinj := Miao.NumericalMethods.ni_cheb_extrema_injOn hn
    have hr : smolM i - 1 + 1 = smolM i := by unfold smolM; simp [h]
    rw [hr] at hinj
    intro a ha b hb hab
    apply hinj ha hb
    simp only at hab ⊢
    rw [show π * a / ((smolM i - 1 : ℕ) : ℝ) = a * π / ((smolM i - 1 : ℕ) : ℝ) by ring,
      show π * b / ((smolM i - 1 : ℕ) : ℝ) = b * π / ((smolM i - 1 : ℕ) : ℝ) by ring]
    exact hab

/-- HM, p. 784: `G¹ = {0}`. -/
theorem smolyak_G1 : smolG 1 = {0} := by simp [smolG]

/-- HM, p. 784: `G² = {−1, 0, 1}`. -/
theorem smolyak_G2 (x : ℝ) : x ∈ smolG 2 ↔ x = -1 ∨ x = 0 ∨ x = 1 := by
  simp only [smolG, smolM, show ¬ (2 ≤ 1) by norm_num, ↓reduceIte, mem_image, mem_range]
  norm_num
  constructor
  · rintro ⟨k, hk, rfl⟩
    interval_cases k
    · right; right; simp
    · right; left; simp
    · left; simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨2, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, by simp⟩
    · exact ⟨0, by norm_num, by simp⟩

/-- HM, p. 784: `G³ = {−1, −√2/2, 0, √2/2, 1}`. -/
theorem smolyak_G3 (x : ℝ) :
    x ∈ smolG 3 ↔ x = -1 ∨ x = -(√2 / 2) ∨ x = 0 ∨ x = √2 / 2 ∨ x = 1 := by
  simp only [smolG, smolM, show ¬ (3 ≤ 1) by norm_num, ↓reduceIte, mem_image, mem_range]
  norm_num
  have c3 : cos (3 * π / 4) = -(√2 / 2) := by
    rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
  constructor
  · rintro ⟨k, hk, rfl⟩
    interval_cases k
    · simp
    · simp [cos_pi_div_four]
    · simp [show 2 * π / 4 = π / 2 by ring]
    · simp [c3]
    · simp [show 4 * π / 4 = π by ring]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨4, by norm_num, by simp [show 4 * π / 4 = π by ring]⟩
    · exact ⟨3, by norm_num, by simpa using c3⟩
    · exact ⟨2, by norm_num, by simp [show 2 * π / 4 = π / 2 by ring]⟩
    · exact ⟨1, by norm_num, by simp [cos_pi_div_four]⟩
    · exact ⟨0, by norm_num, by simp⟩

/-- HM, (13.48), p. 784: the Smolyak grid
`H^{d,λ} = ⋃_{|i| = d+λ} G^{i₁} × ⋯ × G^{i_d}` (indices `iⱼ ≥ 1`). -/
noncomputable def smolH (d lam : ℕ) : Finset (Fin d → ℝ) :=
  ((Fintype.piFinset fun _ => Icc 1 (lam + 1)).filter fun i => ∑ j, i j = d + lam).biUnion
    fun i => Fintype.piFinset fun j => smolG (i j)

/-- HM, p. 784 (corrected): `H^{1,λ} = G^{1+λ}`. -/
theorem smolyak_H1 (lam : ℕ) (x : Fin 1 → ℝ) : x ∈ smolH 1 lam ↔ x 0 ∈ smolG (1 + lam) := by
  simp only [smolH, mem_biUnion, mem_filter, Fintype.mem_piFinset, mem_Icc, Fin.sum_univ_one,
    Fin.forall_fin_one]
  constructor
  · rintro ⟨i, ⟨-, hi⟩, hx⟩
    rwa [← hi]
  · intro hx
    exact ⟨fun _ => 1 + lam, by simp [add_comm], hx⟩

/-- HM, p. 784: for `d = λ = 2` the index vectors of (13.48) are `(1, 3)`, `(2, 2)`, `(3, 1)`. -/
theorem smolyak_H22_indices :
    (Fintype.piFinset fun _ : Fin 2 => Icc 1 3).filter (fun i => ∑ j, i j = 2 + 2) =
      {![1, 3], ![2, 2], ![3, 1]} := by
  decide

/-- The index form of (13.49) on the level-3 grid `cos(kπ/4)`. -/
def smolH22Idx : Finset (ℕ × ℕ) :=
  (smolIdx 3 1 ×ˢ smolIdx 3 3) ∪ (smolIdx 3 2 ×ˢ smolIdx 3 2) ∪ (smolIdx 3 3 ×ˢ smolIdx 3 1)

theorem smolyak_pt_injOn : Set.InjOn (smolPt 3) (range 5 : Set ℕ) := by
  have h := Miao.NumericalMethods.ni_cheb_extrema_injOn (n := 4) (by norm_num)
  intro a ha b hb hab
  apply h ha hb
  simp only [smolPt] at hab
  norm_num at hab ⊢
  rw [show π * a / 4 = a * π / 4 by ring, show π * b / 4 = b * π / 4 by ring]
  exact hab

/-- **HM, (13.49)**, p. 785: `H^{2,2} = G¹ × G³ ∪ G² × G² ∪ G³ × G¹` has 13 points, the tensor
grid `G³ × G³` has 25. -/
theorem eq_13_49 :
    ((smolG 1 ×ˢ smolG 3) ∪ (smolG 2 ×ˢ smolG 2) ∪ (smolG 3 ×ˢ smolG 1)).card = 13 ∧
      (smolG 3 ×ˢ smolG 3).card = 25 := by
  have e1 := smolyak_G_eq_level (L := 3) (i := 1) (by norm_num) le_rfl (by norm_num)
  have e2 := smolyak_G_eq_level (L := 3) (i := 2) (by norm_num) (by norm_num) (by norm_num)
  have e3 := smolyak_G_eq_level (L := 3) (i := 3) (by norm_num) (by norm_num) le_rfl
  have hinj : Set.InjOn (Prod.map (smolPt 3) (smolPt 3)) (range 5 ×ˢ range 5 : Finset _) := by
    intro p hp q hq hpq
    simp only [coe_product, Set.mem_prod, mem_coe] at hp hq
    simp only [Prod.map, Prod.mk.injEq] at hpq
    exact Prod.ext (smolyak_pt_injOn hp.1 hq.1 hpq.1) (smolyak_pt_injOn hp.2 hq.2 hpq.2)
  rw [e1, e2, e3, ← prodMap_image_product, ← prodMap_image_product, ← prodMap_image_product,
    ← image_union, ← image_union, ← prodMap_image_product]
  constructor
  · rw [card_image_of_injOn (hinj.mono (by
      intro p hp
      simp only [mem_coe] at hp ⊢
      revert p
      decide))]
    decide
  · rw [card_image_of_injOn (hinj.mono (by
      intro p hp
      simp only [mem_coe] at hp ⊢
      revert p
      decide))]
    decide

/-- HM, (13.51), p. 786: the weight `(−1)^{d+λ−|i|} C(d − 1, d + λ − |i|)` of `pⁱ`. -/
def smolW (d lam n : ℕ) : ℤ := (-1) ^ (d + lam - n) * ((d - 1).choose (d + lam - n) : ℤ)

/-- **HM, (13.51)**, p. 786: at `d = λ = 2` the sum runs over `3 = max{d, 1 + λ} ≤ |i| ≤ 4` with
weights `−1` (`|i| = 3`) and `1` (`|i| = 4`). -/
theorem eq_13_51_weights :
    max 2 (1 + 2) = 3 ∧ smolW 2 2 3 = -1 ∧ smolW 2 2 4 = 1 := by decide

/-- HM, (13.50), p. 786 (corrected lower limits): the tensor indices `(l₁, l₂)` of `p^{i₁,i₂}`,
`0 ≤ lⱼ < m_{iⱼ}`. -/
def smolPIdx (i₁ i₂ : ℕ) : Finset (ℕ × ℕ) := range (smolM i₁) ×ˢ range (smolM i₂)

/-- HM, p. 787 (corrected): `p^{2,1}` has the terms `T₀T₀, T₁T₀, T₂T₀` (not `T₂T₁`), and `p^{2,2}`
contains `T₁(z₁)T₂(z₂)`. -/
theorem smolyak_p_indices :
    smolPIdx 2 1 = {(0, 0), (1, 0), (2, 0)} ∧ (2, 1) ∉ smolPIdx 2 1 ∧ (1, 2) ∈ smolPIdx 2 2 := by
  decide

/-- The 13 terms `T_{l₁}(z₁)T_{l₂}(z₂)` of the Smolyak polynomial `p^{2,2}`, HM p. 787. -/
def smolS13 : Finset (ℕ × ℕ) :=
  {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2),
    (3, 0), (4, 0)}

/-- **HM, (13.51)**, p. 787: the weighted sum
`−p^{1,2} − p^{2,1} + p^{1,3} + p^{2,2} + p^{3,1}` contains each `T_{l₁}T_{l₂}` of `smolS13` once
and every other term zero times. -/
theorem eq_13_51_terms : ∀ l₁ < 5, ∀ l₂ < 5,
    smolW 2 2 3 * ((if (l₁, l₂) ∈ smolPIdx 1 2 then 1 else 0) +
        (if (l₁, l₂) ∈ smolPIdx 2 1 then 1 else 0)) +
      smolW 2 2 4 * ((if (l₁, l₂) ∈ smolPIdx 1 3 then 1 else 0) +
        (if (l₁, l₂) ∈ smolPIdx 2 2 then 1 else 0) + (if (l₁, l₂) ∈ smolPIdx 3 1 then 1 else 0)) =
      if (l₁, l₂) ∈ smolS13 then 1 else 0 := by
  decide

/-- HM, p. 787: `H^{2,2}` and the term set both have 13 elements. -/
theorem smolyak_counts : smolS13.card = 13 ∧ smolH22Idx.card = 13 := by decide

/-- Interpolation at the `n + 1` Gauss–Lobatto points is unisolvent: if
`∑_{b ≤ n} e_b T_b(cos(kπ/n)) = 0` for `k = 0, …, n`, then every `e_b = 0` (from (13.33)). -/
theorem smolyak_lobatto_unisolvent {n : ℕ} (hn : 0 < n) (e : ℕ → ℝ)
    (h : ∀ k ≤ n, ∑ b ∈ range (n + 1), e b * (T ℝ b).eval (cos (k * π / n)) = 0) :
    ∀ j ≤ n, e j = 0 := by
  intro j hj
  have hsum : ∑ k ∈ range (n + 1), (∑ b ∈ range (n + 1), e b * (T ℝ b).eval (cos (k * π / n))) *
      (T ℝ j).eval (cos (k * π / n)) / chebLobC n k = 0 :=
    sum_eq_zero (fun k hk => by
      rw [h k (by simp only [mem_range] at hk; omega), zero_mul, zero_div])
  have hexp : ∑ k ∈ range (n + 1), (∑ b ∈ range (n + 1), e b * (T ℝ b).eval (cos (k * π / n))) *
      (T ℝ j).eval (cos (k * π / n)) / chebLobC n k =
      ∑ b ∈ range (n + 1), e b * ∑ k ∈ range (n + 1),
        (T ℝ b).eval (cos (k * π / n)) * (T ℝ j).eval (cos (k * π / n)) / chebLobC n k := by
    simp only [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl (fun b _ => sum_congr rfl (fun k _ => by ring))
  rw [hexp, sum_eq_single j] at hsum
  · rw [eq_13_33 hn hj hj] at hsum
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hsum
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    split_ifs at hsum
    · exact (mul_eq_zero.mp hsum).resolve_right hn'
    · exact (mul_eq_zero.mp hsum).resolve_right (by positivity)
  · intro b hb hbj
    rw [eq_13_33 hn (by simp only [mem_range] at hb; omega) hj]
    simp [hbj]
  · intro h'; simp only [mem_range] at h'; omega

/-- The points `cos(kπ/4)`, `k = 0, …, 4`, of `G³`. -/
noncomputable def smolZ (k : ℕ) : ℝ := cos (k * π / (4 : ℕ))

/-- A polynomial `∑_{a, b ≤ 4} c_{ab} T_a(x) T_b(y)`. -/
noncomputable def smolPoly (c : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ :=
  ∑ a ∈ range 5, ∑ b ∈ range 5, c a b * (T ℝ a).eval x * (T ℝ b).eval y

theorem smolZ_eval (a k : ℕ) : (T ℝ a).eval (smolZ k) = cos (a * (k * π / 4)) := by
  rw [smolZ, Miao.NumericalMethods.ni_cheb_cos]; norm_num

/-- **HM, (13.53)**, p. 787, unisolvence: a combination of the 13 terms of `p^{2,2}` that
vanishes at the 13 points of `H^{2,2}` is zero. -/
theorem eq_13_53_unisolvent (c : ℕ → ℕ → ℝ) (hsupp : ∀ a b, (a, b) ∉ smolS13 → c a b = 0)
    (h : ∀ p ∈ smolH22Idx, smolPoly c (smolZ p.1) (smolZ p.2) = 0) : ∀ a b, c a b = 0 := by
  -- values of `T_a` at `z₂ = 0`, `z₀ = 1`, `z₄ = −1`
  have v2 : ∀ a : ℕ, (T ℝ a).eval (smolZ 2) = cos (a * (π / 2)) := fun a => by
    rw [smolZ_eval]; congr 1; push_cast; ring
  have c0 : cos ((0 : ℕ) * (π / 2)) = 1 := by simp
  have c1 : cos ((1 : ℕ) * (π / 2)) = 0 := by simp
  have c2 : cos ((2 : ℕ) * (π / 2)) = -1 := by
    rw [show ((2 : ℕ) : ℝ) * (π / 2) = π by push_cast; ring, cos_pi]
  have c3 : cos ((3 : ℕ) * (π / 2)) = 0 := by
    rw [show ((3 : ℕ) : ℝ) * (π / 2) = π / 2 + π by push_cast; ring, cos_add_pi, cos_pi_div_two,
      neg_zero]
  have c4 : cos ((4 : ℕ) * (π / 2)) = 1 := by
    rw [show ((4 : ℕ) : ℝ) * (π / 2) = (1 : ℕ) * (2 * π) by push_cast; ring, cos_nat_mul_two_pi]
  have v0 : ∀ a : ℕ, (T ℝ a).eval (smolZ 0) = 1 := fun a => by rw [smolZ_eval]; simp
  have v4 : ∀ a : ℕ, (T ℝ a).eval (smolZ 4) = (-1) ^ a := fun a => by
    rw [smolZ_eval, show (a : ℝ) * ((4 : ℕ) * π / 4) = a * π by push_cast; ring, cos_nat_mul_pi]
  -- the points of `H^{2,2}` used
  have hrow : ∀ k < 5, (2, k) ∈ smolH22Idx := by decide
  have hcol : ∀ k < 5, (k, 2) ∈ smolH22Idx := by decide
  have hcor : (0, 0) ∈ smolH22Idx ∧ (0, 4) ∈ smolH22Idx ∧ (4, 0) ∈ smolH22Idx ∧
      (4, 4) ∈ smolH22Idx := by decide
  -- step 1: the line `z₁ = 0`
  have step1 := smolyak_lobatto_unisolvent (n := 4) (by norm_num)
    (fun b => ∑ a ∈ range 5, c a b * (T ℝ a).eval (smolZ 2)) (fun k hk => by
      have := h (2, k) (hrow k (by omega))
      unfold smolPoly at this
      rw [Finset.sum_comm] at this
      rw [← this]
      refine sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_mul]
      refine sum_congr rfl (fun a _ => ?_)
      simp only [smolZ])
  -- step 2: the line `z₂ = 0`
  have step2 := smolyak_lobatto_unisolvent (n := 4) (by norm_num)
    (fun a => ∑ b ∈ range 5, c a b * (T ℝ b).eval (smolZ 2)) (fun k hk => by
      have := h (k, 2) (hcol k (by omega))
      unfold smolPoly at this
      rw [← this]
      refine sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_mul]
      refine sum_congr rfl (fun b _ => ?_)
      simp only [smolZ]
      ring)
  have e0 := step1 0 (by norm_num); have e1 := step1 1 (by norm_num)
  have e2 := step1 2 (by norm_num); have e3 := step1 3 (by norm_num)
  have e4 := step1 4 (by norm_num)
  have f0 := step2 0 (by norm_num); have f1 := step2 1 (by norm_num)
  have f2 := step2 2 (by norm_num); have f3 := step2 3 (by norm_num)
  have f4 := step2 4 (by norm_num)
  simp only [sum_range_succ, sum_range_zero, zero_add, v2, c0, c1, c2, c3, c4] at e0 e1 e2 e3 e4
  simp only [sum_range_succ, sum_range_zero, zero_add, v2, c0, c1, c2, c3, c4] at f0 f1 f2 f3 f4
  -- step 3: the corners
  have k00 := h (0, 0) hcor.1
  have k04 := h (0, 4) hcor.2.1
  have k40 := h (4, 0) hcor.2.2.1
  have k44 := h (4, 4) hcor.2.2.2
  simp only [smolPoly, sum_range_succ, sum_range_zero, zero_add, v0, v4] at k00 k04 k40 k44
  norm_num at k00 k04 k40 k44 e0 e1 e2 e3 e4 f0 f1 f2 f3 f4
  -- the support
  have z : ∀ a b, (a, b) ∉ smolS13 → c a b = 0 := hsupp
  have z13 := z 1 3 (by decide); have z14 := z 1 4 (by decide); have z23 := z 2 3 (by decide)
  have z24 := z 2 4 (by decide); have z31 := z 3 1 (by decide); have z32 := z 3 2 (by decide)
  have z33 := z 3 3 (by decide); have z34 := z 3 4 (by decide); have z41 := z 4 1 (by decide)
  have z42 := z 4 2 (by decide); have z43 := z 4 3 (by decide); have z44 := z 4 4 (by decide)
  intro a b
  by_cases hab : (a, b) ∈ smolS13
  · simp only [smolS13, mem_insert, mem_singleton, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  · exact hsupp a b hab

/-- The 13 × 13 matrix of (13.53): rows the points of `H^{2,2}`, columns the 13 terms. -/
noncomputable def smolMatrix : Matrix smolH22Idx smolS13 ℝ :=
  Matrix.of fun p s => (T ℝ s.1.1).eval (smolZ p.1.1) * (T ℝ s.1.2).eval (smolZ p.1.2)

/-- **HM, (13.53)**, p. 787: for any data `f` on `H^{2,2}` there is exactly one coefficient
vector `γ` (indexed by the 13 terms of `p^{2,2}`) solving the linear system. -/
theorem eq_13_53 (y : smolH22Idx → ℝ) : ∃! γ : smolS13 → ℝ, smolMatrix.mulVec γ = y := by
  have hinj : Function.Injective smolMatrix.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro γ hγ
    set c : ℕ → ℕ → ℝ := fun a b => if hab : (a, b) ∈ smolS13 then γ ⟨(a, b), hab⟩ else 0
      with hc
    have hsupp : ∀ a b, (a, b) ∉ smolS13 → c a b = 0 := fun a b hab => by simp [hc, hab]
    have hpoly : ∀ p : smolH22Idx, smolPoly c (smolZ p.1.1) (smolZ p.1.2) =
        smolMatrix.mulVec γ p := by
      intro p
      unfold smolPoly
      rw [← Finset.sum_product' (s := range 5) (t := range 5)
        (f := fun a b => c a b * (T ℝ a).eval (smolZ p.1.1) * (T ℝ b).eval (smolZ p.1.2))]
      rw [← Finset.sum_subset (s₁ := smolS13) (by decide) (fun q _ hq => by
        simp [hc, hq])]
      rw [← Finset.sum_coe_sort smolS13]
      simp only [Matrix.mulVec, dotProduct, smolMatrix, Matrix.of_apply]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      simp only [hc, s.2, ↓reduceDIte]
      ring
    have hzero := eq_13_53_unisolvent c hsupp (fun p hp => by
      rw [hpoly ⟨p, hp⟩]
      have := congrFun hγ ⟨p, hp⟩
      simpa using this)
    funext s
    have := hzero s.1.1 s.1.2
    simp only [hc, s.2, ↓reduceDIte] at this
    exact this
  have hdim : Module.finrank ℝ (smolS13 → ℝ) = Module.finrank ℝ (smolH22Idx → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    rw [smolyak_counts.1, smolyak_counts.2]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  obtain ⟨γ, hγ⟩ := hsurj y
  exact ⟨γ, hγ, fun γ' hγ' => hinj (by
    change smolMatrix.mulVec γ' = smolMatrix.mulVec γ
    rw [hγ']; exact hγ.symm)⟩

/-- HM, p. 784 (Barthelmann et al., Theorem 4, at `d = λ = 2`): the 13 terms contain every
`T_a(z₁)T_b(z₂)` of total degree `a + b ≤ 2`, so by `eq_13_53` the Smolyak interpolant
reproduces every polynomial of degree at most `λ = 2`. -/
theorem smolyak_exact_two : ∀ a < 3, ∀ b < 3, a + b ≤ 2 → (a, b) ∈ smolS13 := by decide

end HM.FunctionApproximation
