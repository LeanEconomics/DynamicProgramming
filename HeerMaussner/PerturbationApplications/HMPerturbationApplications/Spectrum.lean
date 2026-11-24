/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import AKMMRealBusinessCycles.Spectral
import AKMMRealBusinessCycles.Gains
import RationalExpectations.DeterministicBasics

/-!
# Analytic second moments in the frequency domain

HM, §4.2.3, pp. 159–165. The population spectrum is AKMM's `specC`
(`s(ω) = (1/2π)Σₖγₖe^{−iωk}`, (4.13)), its inversion and the filter rule are AKMM's
`appx_inversion` and `appx_filtered_spectrum`.

* `eq_4_13_real`: for `γ₋ₖ = γₖ` the spectrum is real, `(1/2π)(γ₀ + 2Σ_{k≥1}γₖcos ωk)`;
  `eq_4_13_inversion`: `γₖ = ∫_{−π}^{π}s(ω)e^{iωk}dω`.
* `eq_4_14_filter`: the filter rule `s_X = |h(e^{−iω})|²s_Y` for `x_t = h(L)y_t` (finite filters).
  **Correction**: the book (p. 162) prints `s_Y = |h(e^{−iω})|²s_X`; `eq_4_14_printed_false` is a
  counterexample (the filter `x_t = 2y_t` of white noise).
* `specMat`, `eq_4_16`, `eq_4_17`: the spectral matrix of a vector process and its inversion;
  `spec_white_noise`: `S_ε = Σ/(2π)`; `eq_4_18`: `S_X = H(e^{−iω})S_YH(e^{iω})ᵀ`.
* `resolvent_isUnit`: `I − He^{−iω}` is invertible when the eigenvalues of `H` lie inside the
  unit circle; `eq_4_19_inv`, `eq_4_19_inv_transpose`, `eq_4_19`: the partitioned inverses and
  the spectrum of the first-order solution.
* `eq_4_20`, `eq_4_20_bounds`: the gain of the HP filter (AKMM's `hpGain`); `eq_4_21` names the
  filtered spectral matrix.
* `spec_periodic`, `eq_4_22_period`, `dft_orth`, `eq_4_22_exact`: the spectrum has period `2π`,
  so the integral over `[−π, π]` equals the integral over `[0, 2π]`; the left Riemann sum
  `(2π/N)Σⱼs(ωⱼ)e^{iωⱼk}` is the inverse DFT, and it is exact for a trigonometric polynomial of
  degree `M` when `N > 2M`.
-/

namespace HM.PerturbationApplications

open Complex Matrix MeasureTheory

/-- **(4.13)** (HM, p. 160), real form (p. 161): for a symmetric (`γ₋ₖ = γₖ`), absolutely
summable autocovariance sequence the spectrum is `(1/2π)(γ₀ + 2Σ_{k≥1}γₖcos(ωk))`. -/
theorem eq_4_13_real (γ : ℤ → ℝ) (hγ : Summable fun n => |γ n|) (hsym : ∀ n, γ (-n) = γ n)
    (ω : ℝ) :
    AKMM.RealBusinessCycles.specC γ ω =
      ((1 / (2 * Real.pi) * (γ 0 + 2 * ∑' k : ℕ, γ (k + 1) * Real.cos ((k + 1) * ω)) : ℝ) : ℂ) := by
  set f : ℤ → ℂ := fun n => (γ n : ℂ) * Complex.exp (((-(n * ω) : ℝ) : ℂ) * I) with hf
  have hfs : Summable f := by
    refine Summable.of_norm_bounded hγ fun n => le_of_eq ?_
    rw [hf, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hpair : ∀ n : ℕ, f n + f (-n) = ((2 * γ n * Real.cos (n * ω) : ℝ) : ℂ) := fun n => by
    simp only [hf, Int.cast_neg, Int.cast_natCast, hsym]
    rw [show (-(-(n : ℝ) * ω)) = n * ω by ring]
    have h1 := Complex.exp_mul_I ((-(n * ω) : ℝ) : ℂ)
    have h2 := Complex.exp_mul_I (((n * ω) : ℝ) : ℂ)
    rw [h1, h2]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  have hsn : Summable fun n : ℕ => 2 * γ n * Real.cos (n * ω) := by
    have : Summable fun n : ℕ => |γ n| := hγ.comp_injective Nat.cast_injective
    refine Summable.of_norm_bounded (this.mul_left 2) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
    have := Real.abs_cos_le_one (n * ω)
    nlinarith [abs_nonneg (γ n)]
  have key := tsum_nat_add_neg hfs
  simp only [hpair] at key
  rw [← Complex.ofReal_tsum] at key
  unfold AKMM.RealBusinessCycles.specC
  change (1 / (2 * Real.pi) : ℂ) * ∑' n : ℤ, f n = _
  rw [show (∑' n : ℤ, f n) = ((∑' n : ℕ, 2 * γ n * Real.cos (n * ω) : ℝ) : ℂ) -
      f 0 from by rw [key]; ring]
  rw [hsn.tsum_eq_zero_add]
  simp only [hf, Int.cast_zero, zero_mul, neg_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one, Nat.cast_zero, Real.cos_zero, Nat.cast_add, Nat.cast_one]
  rw [show (∑' b : ℕ, 2 * γ ((b : ℤ) + 1) * Real.cos (((b : ℝ) + 1) * ω)) =
      2 * ∑' k : ℕ, γ (k + 1) * Real.cos ((k + 1) * ω) from by
    rw [← tsum_mul_left]; congr 1; funext k; ring]
  push_cast
  ring

/-- HM, p. 161 (inversion, Hamilton Prop. 6.1): `γₖ = ∫_{−π}^{π}s(ω)e^{iωk}dω`. -/
theorem eq_4_13_inversion (γ : ℤ → ℝ) (hγ : Summable fun n => |γ n|) (k : ℤ) :
    ∫ ω in (-Real.pi)..Real.pi,
      AKMM.RealBusinessCycles.specC γ ω * Complex.exp ((((k : ℝ) * ω : ℝ) : ℂ) * I) = γ k :=
  AKMM.RealBusinessCycles.appx_inversion γ hγ k

/-- HM, p. 161–162, the filter rule, **corrected**: for the filtered process `x_t = h(L)y_t`
(a finite filter on the lags `J`), `s_X(ω) = h(e^{−iω})s_Y(ω)h(e^{iω}) = |h(e^{−iω})|²s_Y(ω)`.
The book's last display on p. 162 reverses the roles of `X` and `Y`. -/
theorem eq_4_14_filter (J : Finset ℤ) (c γ : ℤ → ℝ) (hγ : Summable fun n => |γ n|) (ω : ℝ) :
    AKMM.RealBusinessCycles.specC (AKMM.RealBusinessCycles.filtAutocov J c γ) ω =
      (Complex.normSq (AKMM.RealBusinessCycles.transferFn J c ω) : ℂ) *
        AKMM.RealBusinessCycles.specC γ ω := by
  rw [AKMM.RealBusinessCycles.appx_filtered_spectrum J c γ hγ ω,
    AKMM.RealBusinessCycles.appx_transfer_normSq]

/-- The autocovariances of white noise with variance `1`. -/
def whiteAutocov (n : ℤ) : ℝ := if n = 0 then 1 else 0

/-- The spectrum of unit white noise is `1/(2π)`. -/
theorem spec_white (ω : ℝ) : AKMM.RealBusinessCycles.specC whiteAutocov ω = 1 / (2 * Real.pi) := by
  unfold AKMM.RealBusinessCycles.specC
  rw [tsum_eq_single 0 fun n hn => by simp [whiteAutocov, hn]]
  simp [whiteAutocov]

/-- HM, p. 162, **the printed filter rule is false**: for `y` unit white noise and the filter
`x_t = 2y_t`, `s_X = 4s_Y = 2/π`, while the printed `s_Y = |h(e^{−iω})|²s_X` would require
`s_Y = 4s_X`, i.e. `s_Y = 16s_Y`, impossible since `s_Y = 1/(2π) ≠ 0`. -/
theorem eq_4_14_printed_false (ω : ℝ) :
    AKMM.RealBusinessCycles.specC whiteAutocov ω ≠
      (Complex.normSq (AKMM.RealBusinessCycles.transferFn {0} (fun _ => 2) ω) : ℂ) *
        AKMM.RealBusinessCycles.specC (AKMM.RealBusinessCycles.filtAutocov {0} (fun _ => 2)
          whiteAutocov) ω := by
  have hs : Summable fun n => |whiteAutocov n| := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    simp only [Finset.mem_singleton] at hn
    simp [whiteAutocov, hn]
  rw [eq_4_14_filter _ _ _ hs, spec_white]
  have hT : AKMM.RealBusinessCycles.transferFn {0} (fun _ => 2) ω = 2 := by
    simp [AKMM.RealBusinessCycles.transferFn]
  rw [hT]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_pos
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  norm_num [Complex.normSq_ofNat]
  field_simp
  norm_num

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **(4.16)** (HM, p. 162): the spectral matrix `S_Y(ω) = (1/2π)Σₖ Γₖe^{−iωk}` of a vector
process with autocovariance matrices `Γₖ`, entry by entry. -/
noncomputable def specMat (Γ : ℤ → Matrix n n ℝ) (ω : ℝ) : Matrix n n ℂ :=
  Matrix.of fun i j => AKMM.RealBusinessCycles.specC (fun k => Γ k i j) ω

omit [Fintype n] [DecidableEq n] in
/-- **(4.16)** (HM, p. 162): the entries of the spectral matrix. -/
theorem eq_4_16 (Γ : ℤ → Matrix n n ℝ) (ω : ℝ) (i j : n) :
    specMat Γ ω i j = (1 / (2 * Real.pi) : ℂ) *
      ∑' k : ℤ, (Γ k i j : ℂ) * Complex.exp (((-(k * ω) : ℝ) : ℂ) * I) := rfl

omit [Fintype n] [DecidableEq n] in
/-- **(4.17)** (HM, p. 162): with absolutely summable entries, `Γₖ = ∫_{−π}^{π}S_Y(ω)e^{iωk}dω`
(entrywise). -/
theorem eq_4_17 (Γ : ℤ → Matrix n n ℝ) (hΓ : ∀ i j, Summable fun k => |Γ k i j|) (k : ℤ)
    (i j : n) :
    ∫ ω in (-Real.pi)..Real.pi, specMat Γ ω i j * Complex.exp ((((k : ℝ) * ω : ℝ) : ℂ) * I) =
      Γ k i j :=
  AKMM.RealBusinessCycles.appx_inversion (fun k => Γ k i j) (hΓ i j) k

/-- HM, p. 162: the autocovariances of vector white noise with covariance `Σ`. -/
def whiteMat (Sg : Matrix n n ℝ) (k : ℤ) : Matrix n n ℝ := if k = 0 then Sg else 0

omit [Fintype n] [DecidableEq n] in
/-- HM, p. 162: the spectral matrix of vector white noise is `S_ε = Σ/(2π)`. -/
theorem spec_white_noise (Sg : Matrix n n ℝ) (ω : ℝ) :
    specMat (whiteMat Sg) ω = (1 / (2 * Real.pi) : ℂ) • Sg.map (fun x => (x : ℂ)) := by
  ext i j
  simp only [specMat, of_apply, AKMM.RealBusinessCycles.specC, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  rw [tsum_eq_single 0 fun k hk => by simp [whiteMat, hk]]
  simp [whiteMat]

/-- The transfer matrix `H(e^{−iω}) = Σ_{j∈J}H_je^{−iωj}` of a finite matrix filter. -/
noncomputable def transferMat (J : Finset ℤ) (Hf : ℤ → Matrix n n ℝ) (ω : ℝ) : Matrix n n ℂ :=
  ∑ j ∈ J, Complex.exp (((-(j * ω) : ℝ) : ℂ) * I) • (Hf j).map (fun x => (x : ℂ))

/-- The autocovariances `Γˣₖ = Σ_{p,q∈J}H_pΓ_{k−p+q}H_qᵀ` of `x_t = Σ_{j∈J}H_jy_{t−j}`. -/
def filtAutocovMat (J : Finset ℤ) (Hf : ℤ → Matrix n n ℝ) (Γ : ℤ → Matrix n n ℝ) (k : ℤ) :
    Matrix n n ℝ :=
  ∑ p ∈ J, ∑ q ∈ J, Hf p * Γ (k - p + q) * (Hf q)ᵀ

omit [DecidableEq n] in
/-- **(4.18)** (HM, p. 163, Hamilton [10.4.43]): for `x_t = H(L)y_t` with a finite matrix
filter, `S_X(ω) = H(e^{−iω})S_Y(ω)H(e^{iω})ᵀ`. -/
theorem eq_4_18 (J : Finset ℤ) (Hf : ℤ → Matrix n n ℝ) (Γ : ℤ → Matrix n n ℝ)
    (hΓ : ∀ a b, Summable fun k => |Γ k a b|) (ω : ℝ) :
    specMat (filtAutocovMat J Hf Γ) ω =
      transferMat J Hf ω * specMat Γ ω * (transferMat J Hf (-ω))ᵀ := by
  set E : ℤ → ℂ := fun m => Complex.exp (((-(m * ω) : ℝ) : ℂ) * I) with hE
  have hEadd : ∀ m j l : ℤ, E (m + (j - l)) = E m * E j * E (-l) := fun m j l => by
    simp only [hE, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum1 : ∀ (p q : ℤ) (a b : n) (c : ℝ),
      Summable fun k : ℤ => ((c * Γ (k - p + q) a b : ℝ) : ℂ) * E k := fun p q a b c => by
    have hs : Summable fun k : ℤ => |c| * |Γ (k + (q - p)) a b| :=
      ((hΓ a b).comp_injective (add_left_injective (q - p))).mul_left _
    refine Summable.of_norm_bounded hs fun k => le_of_eq ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, show k - p + q = k + (q - p) by ring]
  have inner : ∀ (p q : ℤ) (a b : n) (c : ℝ),
      ∑' k : ℤ, ((c * Γ (k - p + q) a b : ℝ) : ℂ) * E k =
        (c : ℂ) * E p * E (-q) * ∑' m : ℤ, (Γ m a b : ℂ) * E m := fun p q a b c => by
    rw [← (Equiv.addRight (p - q)).tsum_eq, ← tsum_mul_left]
    congr 1
    funext m
    simp only [Equiv.coe_addRight, hEadd]
    rw [show m + (p - q) - p + q = m by ring]
    push_cast
    ring
  have hT : ∀ (ω' : ℝ) (a b : n), transferMat J Hf ω' a b =
      ∑ p ∈ J, Complex.exp (((-(p * ω') : ℝ) : ℂ) * I) * (Hf p a b : ℂ) := fun ω' a b => by
    rw [transferMat, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have hF : ∀ (k : ℤ) (i j : n), filtAutocovMat J Hf Γ k i j =
      ∑ p ∈ J, ∑ q ∈ J, ∑ a, ∑ b, Hf p i a * Hf q j b * Γ (k - p + q) a b := fun k i j => by
    simp only [filtAutocovMat, Matrix.sum_apply, mul_apply, transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  ext i j
  rw [mul_apply]
  simp only [specMat, of_apply, AKMM.RealBusinessCycles.specC, hF, mul_apply, transpose_apply,
    hT]
  have e1 : ∀ k : ℤ, ((∑ p ∈ J, ∑ q ∈ J, ∑ a, ∑ b, Hf p i a * Hf q j b * Γ (k - p + q) a b :
      ℝ) : ℂ) * E k = ∑ p ∈ J, ∑ q ∈ J, ∑ a, ∑ b,
        ((Hf p i a * Hf q j b * Γ (k - p + q) a b : ℝ) : ℂ) * E k := fun k => by
    push_cast
    simp only [Finset.sum_mul]
  simp only [show ∀ k : ℤ, Complex.exp (((-(k * ω) : ℝ) : ℂ) * I) = E k from fun _ => rfl]
  simp only [e1]
  have hswap : (∑' k : ℤ, ∑ p ∈ J, ∑ q ∈ J, ∑ a, ∑ b,
      ((Hf p i a * Hf q j b * Γ (k - p + q) a b : ℝ) : ℂ) * E k) =
      ∑ p ∈ J, ∑ q ∈ J, ∑ a, ∑ b,
        ∑' k : ℤ, ((Hf p i a * Hf q j b * Γ (k - p + q) a b : ℝ) : ℂ) * E k := by
    rw [Summable.tsum_finsetSum fun p _ => summable_sum fun q _ => summable_sum fun a _ =>
      summable_sum fun b _ => hsum1 p q a b _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Summable.tsum_finsetSum fun q _ => summable_sum fun a _ =>
      summable_sum fun b _ => hsum1 p q a b _]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Summable.tsum_finsetSum fun a _ => summable_sum fun b _ => hsum1 p q a b _]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Summable.tsum_finsetSum fun b _ => hsum1 p q a b _
  rw [hswap]
  simp only [inner]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, q, 2, p]; rw [Finset.sum_comm]
  conv_lhs => enter [2, q]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, b, 2, q]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [hE, neg_neg, Int.cast_neg, neg_mul, mul_neg]
  push_cast
  ring_nf

/-- HM, p. 163: `I − He^{−iω}` is invertible when all eigenvalues of `H` lie inside the unit
circle (an eigenvector `v = e^{−iω}Hv` would give the eigenvalue `e^{iω}` of modulus one). -/
theorem resolvent_isUnit (H : Matrix n n ℝ)
    (hH : Miao.RationalExpectations.IsStableMatrix (H.map Complex.ofRealHom)) (ω : ℝ) :
    IsUnit (1 - Complex.exp (((-ω : ℝ) : ℂ) * I) • H.map Complex.ofRealHom) := by
  rw [← mulVec_injective_iff_isUnit]
  intro u v huv
  by_contra hne
  set e := Complex.exp (((-ω : ℝ) : ℂ) * I) with he
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hd : u - v ≠ 0 := sub_ne_zero.mpr hne
  have h0 : (1 - e • H.map Complex.ofRealHom) *ᵥ (u - v) = 0 := by
    rw [mulVec_sub, huv, sub_self]
  rw [sub_mulVec, one_mulVec, sub_eq_zero, smul_mulVec] at h0
  have hev : Module.End.HasEigenvalue (Matrix.toLin' (H.map Complex.ofRealHom)) e⁻¹ := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := u - v) ⟨?_, hd⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    have : H.map Complex.ofRealHom *ᵥ (u - v) = e⁻¹ • (e • H.map Complex.ofRealHom *ᵥ (u - v)) :=
      by rw [smul_smul, inv_mul_cancel₀ he0, one_smul]
    rw [this, ← h0]
  have hn := hH _ hev
  rw [norm_inv, he, Complex.norm_exp_ofReal_mul_I, inv_one] at hn
  exact lt_irrefl _ hn

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **(4.19)** (HM, p. 163, the partitioned inverse (12.14)): with
`A₁₁ = (I − Hxxe^{−iω})⁻¹` and `A₂₂ = (I − Re^{−iω})⁻¹`,
`[I − Hxxe^{−iω}, −Hzxe^{−iω}; 0, I − Re^{−iω}]⁻¹ = [A₁₁, A₁₁Hzxe^{−iω}A₂₂; 0, A₂₂]`. -/
theorem eq_4_19_inv (Hxx : Matrix n n ℂ) (Hzx : Matrix n m ℂ) (R : Matrix m m ℂ) (e : ℂ)
    (h1 : IsUnit (1 - e • Hxx)) (h2 : IsUnit (1 - e • R)) :
    (fromBlocks (1 - e • Hxx) (-(e • Hzx)) 0 (1 - e • R))⁻¹ =
      fromBlocks (1 - e • Hxx)⁻¹ ((1 - e • Hxx)⁻¹ * (e • Hzx) * (1 - e • R)⁻¹) 0
        (1 - e • R)⁻¹ := by
  have h1' : IsUnit (1 - e • Hxx).det := (isUnit_iff_isUnit_det _).mp h1
  have h2' : IsUnit (1 - e • R).det := (isUnit_iff_isUnit_det _).mp h2
  refine Matrix.inv_eq_right_inv ?_
  rw [fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · simp [mul_nonsing_inv _ h1']
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ h1', Matrix.one_mul,
      Matrix.neg_mul, add_neg_cancel]
  · simp
  · simp [mul_nonsing_inv _ h2']

/-- HM, p. 164: the inverse of the transposed (lower block-triangular) matrix,
`[I − Hxxᵀe^{iω}, 0; −Hzxᵀe^{iω}, I − Rᵀe^{iω}]⁻¹ = [Ā₁₁, 0; Ā₂₂Hzxᵀe^{iω}Ā₁₁, Ā₂₂]`. -/
theorem eq_4_19_inv_transpose (Hxx : Matrix n n ℂ) (Hzx : Matrix n m ℂ) (R : Matrix m m ℂ)
    (e : ℂ) (h1 : IsUnit (1 - e • Hxxᵀ)) (h2 : IsUnit (1 - e • Rᵀ)) :
    (fromBlocks (1 - e • Hxxᵀ) 0 (-(e • Hzxᵀ)) (1 - e • Rᵀ))⁻¹ =
      fromBlocks (1 - e • Hxxᵀ)⁻¹ 0 ((1 - e • Rᵀ)⁻¹ * (e • Hzxᵀ) * (1 - e • Hxxᵀ)⁻¹)
        (1 - e • Rᵀ)⁻¹ := by
  have h1' : IsUnit (1 - e • Hxxᵀ).det := (isUnit_iff_isUnit_det _).mp h1
  have h2' : IsUnit (1 - e • Rᵀ).det := (isUnit_iff_isUnit_det _).mp h2
  refine Matrix.inv_eq_right_inv ?_
  rw [fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · simp [mul_nonsing_inv _ h1']
  · simp
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ h2', Matrix.one_mul,
      Matrix.neg_mul, neg_add_cancel]
  · simp [mul_nonsing_inv _ h2']

omit [DecidableEq n] [DecidableEq m] in
/-- **(4.19)** (HM, p. 164): since `Σν` has only the lower-right block `Σ`, the spectrum
`(1/2π)H(e^{−iω})ΣνH(e^{iω})ᵀ` of the first-order solution is `(1/2π)[A₁₂; A₂₂]Σ[Ā₂₁ Ā₂₂]`. -/
theorem eq_4_19 (A11 : Matrix n n ℂ) (A12 : Matrix n m ℂ) (A22 : Matrix m m ℂ)
    (B11 : Matrix n n ℂ) (B21 : Matrix m n ℂ) (B22 : Matrix m m ℂ) (Sg : Matrix m m ℂ) :
    fromBlocks A11 A12 0 A22 * fromBlocks 0 0 0 Sg * fromBlocks B11 0 B21 B22 =
      fromBlocks (A12 * Sg * B21) (A12 * Sg * B22) (A22 * Sg * B21) (A22 * Sg * B22) := by
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp [Matrix.mul_assoc]

/-- **(4.20)** (HM, p. 164, King and Rebelo): the frequency response of the HP cyclical filter,
`λx/(1 + λx)` with `x = (1 − e^{−iω})²(1 − e^{iω})²`, is the real number
`|B(ω)| = 4λ[1 − cos ω]²/(1 + 4λ[1 − cos ω]²)` (AKMM's `hpGain`). -/
theorem eq_4_20 (lam ω : ℝ) :
    lam * ((1 - Complex.exp (-ω * I)) ^ 2 * (1 - Complex.exp (ω * I)) ^ 2) /
      (1 + lam * ((1 - Complex.exp (-ω * I)) ^ 2 * (1 - Complex.exp (ω * I)) ^ 2)) =
      (AKMM.RealBusinessCycles.hpGain lam ω : ℂ) :=
  AKMM.RealBusinessCycles.appx_hp_gain_eq lam ω

/-- HM, (4.20), p. 164: for `λ ≥ 0` the HP gain lies in `[0, 1)`. -/
theorem eq_4_20_bounds {lam : ℝ} (hlam : 0 ≤ lam) (ω : ℝ) :
    0 ≤ AKMM.RealBusinessCycles.hpGain lam ω ∧ AKMM.RealBusinessCycles.hpGain lam ω < 1 :=
  AKMM.RealBusinessCycles.appx_hp_gain_bounds hlam ω

/-- **(4.21)** (HM, p. 164): the spectral matrix of the HP-filtered process,
`S^{HP}_w(ω) = |B(ω)|²S_w(ω)`. -/
noncomputable def eq_4_21 (lam : ℝ) (Sw : ℝ → Matrix n n ℂ) (ω : ℝ) : Matrix n n ℂ :=
  ((AKMM.RealBusinessCycles.hpGain lam ω ^ 2 : ℝ) : ℂ) • Sw ω

/-- HM, p. 164: the spectrum is periodic with period `2π`. -/
theorem spec_periodic (γ : ℤ → ℝ) :
    Function.Periodic (AKMM.RealBusinessCycles.specC γ) (2 * Real.pi) := by
  intro ω
  unfold AKMM.RealBusinessCycles.specC
  congr 1
  refine tsum_congr fun k => ?_
  congr 1
  rw [show (-(k * (ω + 2 * Real.pi)) : ℝ) = -(k * ω) + (-k : ℤ) * (2 * Real.pi) by push_cast; ring]
  push_cast
  rw [add_mul, Complex.exp_add, show (-(k : ℂ) * (2 * Real.pi) * I) = ((-k : ℤ) : ℂ) *
      (2 * Real.pi * I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- HM, p. 165: by periodicity, `∫_{−π}^{π}s(ω)e^{iωk}dω = ∫_0^{2π}s(ω)e^{iωk}dω`. -/
theorem eq_4_22_period (γ : ℤ → ℝ) (k : ℤ) :
    ∫ ω in (-Real.pi)..Real.pi,
        AKMM.RealBusinessCycles.specC γ ω * Complex.exp ((((k : ℝ) * ω : ℝ) : ℂ) * I) =
      ∫ ω in (0 : ℝ)..(2 * Real.pi),
        AKMM.RealBusinessCycles.specC γ ω * Complex.exp ((((k : ℝ) * ω : ℝ) : ℂ) * I) := by
  have hper : Function.Periodic (fun ω => AKMM.RealBusinessCycles.specC γ ω *
      Complex.exp ((((k : ℝ) * ω : ℝ) : ℂ) * I)) (2 * Real.pi) := by
    intro ω
    simp only
    rw [spec_periodic γ ω]
    congr 1
    rw [show ((k : ℝ) * (ω + 2 * Real.pi) : ℝ) = k * ω + (k : ℤ) * (2 * Real.pi) by ring]
    push_cast
    rw [add_mul, Complex.exp_add, show ((k : ℂ) * (2 * Real.pi) * I) = (k : ℂ) *
        (2 * Real.pi * I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at this
  exact this

/-- HM, p. 165, the discrete orthogonality behind the inverse DFT: with `ωⱼ = 2πj/N`,
`Σ_{j<N}e^{iωⱼr} = N` if `N ∣ r` and `0` otherwise. -/
theorem dft_orth {N : ℕ} (hN : N ≠ 0) (r : ℤ) :
    ∑ j ∈ Finset.range N, Complex.exp (2 * Real.pi * I * j * r / N) =
      if (N : ℤ) ∣ r then (N : ℂ) else 0 := by
  have hz := Complex.isPrimitiveRoot_exp N hN
  set ζ := Complex.exp (2 * Real.pi * I / N) with hζ
  have hterm : ∀ j : ℕ, Complex.exp (2 * Real.pi * I * j * r / N) = (ζ ^ r) ^ j := fun j => by
    rw [hζ, ← zpow_natCast, ← _root_.zpow_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  simp only [hterm]
  split_ifs with hd
  · rw [(hz.zpow_eq_one_iff_dvd r).mpr hd]
    simp
  · have hne : ζ ^ r ≠ 1 := fun h => hd ((hz.zpow_eq_one_iff_dvd r).mp h)
    rw [geom_sum_eq hne, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul,
      show ζ ^ (N : ℤ) = 1 from by rw [zpow_natCast]; exact hz.pow_eq_one]
    simp

/-- A trigonometric polynomial spectrum `(1/2π)Σ_{|m|≤M}γ_me^{−iωm}`. -/
noncomputable def trigSpec (M : ℕ) (γ : ℤ → ℝ) (ω : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
    (γ m : ℂ) * Complex.exp (((-(m * ω) : ℝ) : ℂ) * I)

/-- **(4.22)** (HM, p. 164–165), exactness of the inverse DFT: if the spectrum is a
trigonometric polynomial of degree `M` and `N > 2M`, the left Riemann sum
`(2π/N)Σ_{j<N}s(ωⱼ)e^{iωⱼk}` recovers `γₖ` exactly for `|k| ≤ M`. -/
theorem eq_4_22_exact (M N : ℕ) (hN : 2 * M < N) (γ : ℤ → ℝ) (k : ℤ) (hk : |k| ≤ M) :
    (2 * Real.pi / N : ℂ) * ∑ j ∈ Finset.range N,
      trigSpec M γ (2 * Real.pi * j / N) * Complex.exp ((((k : ℝ) * (2 * Real.pi * j / N) : ℝ) :
        ℂ) * I) = γ k := by
  have hN0 : N ≠ 0 := by omega
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hprod : ∀ (j : ℕ) (m : ℤ), Complex.exp (((-(m * (2 * Real.pi * j / N)) : ℝ) : ℂ) * I) *
      Complex.exp ((((k : ℝ) * (2 * Real.pi * j / N) : ℝ) : ℂ) * I) =
      Complex.exp (2 * Real.pi * I * j * (k - m) / N) := fun j m => by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  unfold trigSpec
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ m ∈ Finset.Icc (-(M : ℤ)) M, ∑ j ∈ Finset.range N,
      (2 * Real.pi / N : ℂ) * ((1 / (2 * Real.pi) : ℂ) * ((γ m : ℂ) *
        Complex.exp (((-(m * (2 * Real.pi * j / N)) : ℝ) : ℂ) * I)) *
          Complex.exp ((((k : ℝ) * (2 * Real.pi * j / N) : ℝ) : ℂ) * I)) =
      if m = k then (γ k : ℂ) else 0 := fun m hm => by
    have : ∀ j : ℕ, (2 * Real.pi / N : ℂ) * ((1 / (2 * Real.pi) : ℂ) * ((γ m : ℂ) *
        Complex.exp (((-(m * (2 * Real.pi * j / N)) : ℝ) : ℂ) * I)) *
          Complex.exp ((((k : ℝ) * (2 * Real.pi * j / N) : ℝ) : ℂ) * I)) =
        ((γ m : ℂ) / N) * Complex.exp (2 * Real.pi * I * j * ((k - m : ℤ) : ℂ) / N) := fun j => by
      rw [mul_assoc, mul_assoc, hprod]
      push_cast
      field_simp
    simp only [this, ← Finset.mul_sum, dft_orth hN0]
    rw [Finset.mem_Icc] at hm
    rw [abs_le] at hk
    by_cases hmk : m = k
    · subst hmk; simp [hNc]
    · have hnd : ¬ (N : ℤ) ∣ (k - m) := by
        rintro ⟨c, hc⟩
        have hne : c ≠ 0 := by rintro rfl; apply hmk; linarith
        rcases lt_or_gt_of_ne hne with hc0 | hc0
        · nlinarith
        · nlinarith
      simp [hnd, hmk]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  rw [abs_le] at hk
  simp [Finset.mem_Icc, hk.1, hk.2]

end HM.PerturbationApplications
