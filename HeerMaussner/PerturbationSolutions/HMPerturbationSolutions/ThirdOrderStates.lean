/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMPerturbationSolutions.SecondOrder

/-!
# Third order: the coefficients of the state variables

HM, §3.4.2, (3.55)–(3.57), pp. 139–141. Differentiating `g(f(w)) = 0` three times with Binning's
chain rule (2.35) (`HM.PerturbationTools.eq_2_35`), in the setting of `SecondOrder.lean`
(`σ = 0`, `f` of (3.32b), `u` of (3.33), a stationary point `u(w̄) = w̄`).

* `tsFirst`, `tsMid`: the first term and the sum of the second to fourth terms of (2.35), so
  that (2.35) reads `p_www = tsFirst + tsMid + (g_s ⊗ I_{n(w)²})f_www` (`ts_chain`).
* (3.57): `P₆ = (h^y ∘ u)_www = S₁h^y_wwwS₂ + [terms 2–4] + S₃h^x_www` with
  `S₁ = I ⊗ S₂ᵀ ⊗ S₂ᵀ`, `S₂ = u_w`, `S₃ = h^y_x ⊗ I_{n(w)²}` (`eq_3_57`).
* (3.56): `(g_s ⊗ I_{n(w)²})f_www = Q₁h^x_www + Q₂P₆ + Q₃h^y_www` (`eq_3_56`).
* (3.55a): `−∑ᵢ₌₁⁵ Pᵢ = Q₃h^y_www + Q₂S₁h^y_wwwS₂ + (Q₁ + Q₂S₃)h^x_www` (`eq_3_55a`), with
  `P₁ = tsFirst`, `P₂ + P₃ + P₄ = tsMid` for `g ∘ f` and `P₅ = Q₂·tsMid` for `h^y ∘ u`.

The index pairs `(i, (j, k))` of the Kronecker products with `I_{n(w)²}` are re-associated to
`((i, j), k)` by `Equiv.prodAssoc`, as in `eq_2_35`. The book's notation in (3.56)–(3.59) is
garbled (`I_{n(w)w}` for `I_{n(w)²}`, `Δ` for `P₆`, `S₁`, `S₂` reused in (3.57), `R₁`–`R₃` for
`S₁`–`S₃` in (3.58)–(3.59)); the statements here use the definitions of (3.55e)–(3.55g).
-/

namespace HM.PerturbationSolutions

open Matrix HM.PerturbationTools
open scoped Kronecker

variable {X Z Y E : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Y]
  [DecidableEq Y] [Fintype E] [DecidableEq E]

/-- HM, (2.35), p. 104: the first term `(I ⊗ f_wᵀ ⊗ f_wᵀ)g_sssf_w` of the third-order chain
rule for `G ∘ f`. -/
noncomputable def tsFirst {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [DecidableEq ν] (G : (κ → ℝ) → ν → ℝ) (f : (ι → ℝ) → κ → ℝ)
    (w : ι → ℝ) : Matrix ((ν × ι) × ι) ι ℝ :=
  ((1 : Matrix ν ν ℝ) ⊗ₖ (crJac f w)ᵀ ⊗ₖ (crJac f w)ᵀ) * crThird G (f w) * crJac f w

/-- HM, (2.35), p. 104: the second to fourth terms of the third-order chain rule for `G ∘ f`. -/
noncomputable def tsMid {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [DecidableEq ν] (G : (κ → ℝ) → ν → ℝ) (f : (ι → ℝ) → κ → ℝ)
    (w : ι → ℝ) : Matrix ((ν × ι) × ι) ι ℝ :=
  ((1 : Matrix ν ν ℝ) ⊗ₖ (crHessTilde f w)ᵀ).submatrix (Equiv.prodAssoc ν ι ι) id *
      crHess G (f w) * crJac f w +
    (((1 : Matrix ν ν ℝ) ⊗ₖ (crJac f w)ᵀ) ⊗ₖ (1 : Matrix ι ι ℝ)) *
      (crHess G (f w) ⊗ₖ (1 : Matrix ι ι ℝ)) * crHess f w +
    ((1 : Matrix ν ν ℝ) ⊗ₖ (crJacTilde f w)ᵀ).submatrix (Equiv.prodAssoc ν ι ι)
      (Equiv.prodAssoc ν κ ι) * (crHess G (f w) ⊗ₖ (1 : Matrix ι ι ℝ)) * crHess f w

/-- HM, (3.55b)–(3.55d), (3.55g), p. 139: `B ⊗ I_{n(w)²}` with the index pairs re-associated. -/
def tsKron {ι κ ν : Type*} [DecidableEq ι] (B : Matrix ν κ ℝ) :
    Matrix ((ν × ι) × ι) ((κ × ι) × ι) ℝ :=
  (B ⊗ₖ (1 : Matrix (ι × ι) (ι × ι) ℝ)).submatrix (Equiv.prodAssoc ν ι ι)
    (Equiv.prodAssoc κ ι ι)

/-- **HM, (2.35)**, p. 104, regrouped: `p_www = tsFirst + tsMid + (g_s ⊗ I_{n(w)²})f_www`. -/
theorem ts_chain {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] {G : (κ → ℝ) → ν → ℝ} {f : (ι → ℝ) → κ → ℝ}
    (hG : ContDiff ℝ 3 G) (hf : ContDiff ℝ 3 f) (w : ι → ℝ) :
    crThird (fun w => G (f w)) w =
      tsFirst G f w + tsMid G f w + tsKron (crJac G (f w)) * crThird f w := by
  rw [eq_2_35 hG hf w, tsFirst, tsMid, tsKron]
  abel

omit [Fintype X] [Fintype Z] in
/-- A continuous linear functional has zero third partial derivatives. -/
theorem ts_pd3_clm (L : (X ⊕ Z → ℝ) →L[ℝ] ℝ) (j k l : X ⊕ Z) (w : X ⊕ Z → ℝ) :
    crPd l (crPd k (crPd j (fun w => L w))) w = 0 := by
  have h : crPd k (crPd j (fun w => L w)) = fun _ => 0 := funext (so_pd2_clm L j k)
  rw [h]
  simp [crPd]

omit [DecidableEq Y] [Fintype E] [DecidableEq E] [Fintype X] [Fintype Z] in
/-- If `F` vanishes identically, so does its third-order derivative matrix. -/
theorem ts_crThird_zero {F : (X ⊕ Z → ℝ) → E → ℝ} (hF : ∀ w, F w = 0) (w : X ⊕ Z → ℝ) :
    crThird F w = 0 := by
  have h : F = fun _ => 0 := funext hF
  ext ⟨⟨e, j⟩, k⟩ l
  simp only [crThird, Matrix.zero_apply]
  rw [h]
  exact ts_pd3_clm 0 j k l w

omit [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] [Fintype X] in
/-- **HM, p. 141**: `u_www = [h^x_www; 0]`: the `z`-rows of `u_www` vanish. -/
theorem ts_u_third_z (hx : (X ⊕ Z → ℝ) → X → ℝ) (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) (m : Z)
    (j k l : X ⊕ Z) : crThird (soU hx R) w ((Sum.inr m, j), k) l = 0 := by
  simp only [crThird, soU, Sum.elim_inr]
  rw [so_lin_R R m]
  exact ts_pd3_clm _ j k l w

omit [Fintype E] [DecidableEq E] in
/-- **HM, (3.57)**, p. 141: at a point with `u(w̄) = w̄`,
`P₆ = (h^y ∘ u)_www = S₁h^y_wwwS₂ + [terms 2–4 of (2.35)] + S₃h^x_www`. -/
theorem eq_3_57 {hx : (X ⊕ Z → ℝ) → X → ℝ} {hy : (X ⊕ Z → ℝ) → Y → ℝ}
    (hhx : ContDiff ℝ 3 hx) (hhy : ContDiff ℝ 3 hy) (R : Matrix Z Z ℝ) {w : X ⊕ Z → ℝ}
    (hfix : soU hx R w = w) :
    crThird (fun w => hy (soU hx R w)) w =
      ((1 : Matrix Y Y ℝ) ⊗ₖ (crJac (soU hx R) w)ᵀ ⊗ₖ (crJac (soU hx R) w)ᵀ) *
          crThird hy w * crJac (soU hx R) w +
        tsMid hy (soU hx R) w + tsKron ((crJac hy w).submatrix id Sum.inl) * crThird hx w := by
  rw [ts_chain hhy (so_soU_contDiff hhx R) w, tsFirst]
  rw [hfix]
  congr 1
  ext ⟨⟨y, j⟩, k⟩ l
  rw [tsKron, tsKron, cr_entry_BII, cr_entry_BII, Fintype.sum_sum_type]
  simp only [ts_u_third_z, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

omit [Fintype E] [DecidableEq E] in
/-- **HM, (3.56)**, p. 140: `(g_s ⊗ I_{n(w)²})f_www = Q₁h^x_www + Q₂P₆ + Q₃h^y_www` with
`Q₁ = g_x' ⊗ I`, `Q₂ = g_y' ⊗ I`, `Q₃ = g_y ⊗ I`, `P₆ = (h^y ∘ u)_www`; the `z'`-, `x`- and
`z`-rows of `f_www` vanish. -/
theorem eq_3_56 (g : (soState X Z Y → ℝ) → E → ℝ) (hx : (X ⊕ Z → ℝ) → X → ℝ)
    (hy : (X ⊕ Z → ℝ) → Y → ℝ) (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) :
    tsKron (crJac g (soF hx hy R w)) * crThird (soF hx hy R) w =
      tsKron ((crJac g (soF hx hy R w)).submatrix id fun i => Sum.inl (Sum.inl i)) *
          crThird hx w +
        tsKron ((crJac g (soF hx hy R w)).submatrix id fun i => Sum.inl (Sum.inr (Sum.inr i))) *
          crThird (fun w => hy (soU hx R w)) w +
        tsKron ((crJac g (soF hx hy R w)).submatrix id fun i => Sum.inr (Sum.inr (Sum.inr i))) *
          crThird hy w := by
  ext ⟨⟨e, j⟩, k⟩ l
  simp only [Matrix.add_apply, tsKron]
  rw [cr_entry_BII, cr_entry_BII, cr_entry_BII, cr_entry_BII]
  have hz' : ∀ m, crThird (soF hx hy R) w ((Sum.inl (Sum.inr (Sum.inl m)), j), k) l = 0 :=
    fun m => by
      simp only [crThird, soF, Sum.elim_inl, Sum.elim_inr]
      rw [so_lin_R R m]
      exact ts_pd3_clm _ j k l w
  have hx0 : ∀ i, crThird (soF hx hy R) w ((Sum.inr (Sum.inl i), j), k) l = 0 := fun i =>
    ts_pd3_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Z => ℝ) (Sum.inl i)) j k l w
  have hz0 : ∀ m, crThird (soF hx hy R) w ((Sum.inr (Sum.inr (Sum.inl m)), j), k) l = 0 :=
    fun m =>
      ts_pd3_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Z => ℝ) (Sum.inr m)) j k l w
  simp only [Fintype.sum_sum_type, hz', hx0, hz0, mul_zero, Finset.sum_const_zero,
    zero_add, submatrix_apply, id]
  rfl

/-- **HM, (3.55a)**, p. 139 (Binning 2013): if `g(f(w)) = 0` for all `w` and `u(w̄) = w̄`, then
at `w̄` `−(P₁ + P₂ + P₃ + P₄ + P₅) = Q₃h^y_www + Q₂S₁h^y_wwwS₂ + (Q₁ + Q₂S₃)h^x_www`, with
`P₁ = tsFirst`, `P₂ + P₃ + P₄ = tsMid` (for `g ∘ f`), `P₅ = Q₂·tsMid` (for `h^y ∘ u`),
`S₁ = I ⊗ S₂ᵀ ⊗ S₂ᵀ`, `S₂ = u_w`, `S₃ = h^y_x ⊗ I_{n(w)²}`. -/
theorem eq_3_55a {g : (soState X Z Y → ℝ) → E → ℝ} (hg : ContDiff ℝ 3 g)
    {hx : (X ⊕ Z → ℝ) → X → ℝ} {hy : (X ⊕ Z → ℝ) → Y → ℝ} (hhx : ContDiff ℝ 3 hx)
    (hhy : ContDiff ℝ 3 hy) (R : Matrix Z Z ℝ) (heq : ∀ w, g (soF hx hy R w) = 0)
    {w : X ⊕ Z → ℝ} (hfix : soU hx R w = w) :
    -(tsFirst g (soF hx hy R) w + tsMid g (soF hx hy R) w +
        tsKron ((crJac g (soF hx hy R w)).submatrix id fun i => Sum.inl (Sum.inr (Sum.inr i))) *
          tsMid hy (soU hx R) w) =
      tsKron ((crJac g (soF hx hy R w)).submatrix id fun i => Sum.inr (Sum.inr (Sum.inr i))) *
          crThird hy w +
        tsKron ((crJac g (soF hx hy R w)).submatrix id fun i => Sum.inl (Sum.inr (Sum.inr i))) *
          (((1 : Matrix Y Y ℝ) ⊗ₖ (crJac (soU hx R) w)ᵀ ⊗ₖ (crJac (soU hx R) w)ᵀ) *
            crThird hy w * crJac (soU hx R) w) +
        (tsKron ((crJac g (soF hx hy R w)).submatrix id fun i => Sum.inl (Sum.inl i)) +
          tsKron ((crJac g (soF hx hy R w)).submatrix id fun i =>
              Sum.inl (Sum.inr (Sum.inr i))) *
            tsKron ((crJac hy w).submatrix id Sum.inl)) * crThird hx w := by
  have h0 := ts_chain hg (so_soF_contDiff hhx hhy R) w
  rw [ts_crThird_zero heq w, eq_3_56, eq_3_57 hhx hhy R hfix] at h0
  rw [eq_neg_of_add_eq_zero_left h0.symm]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, neg_add, neg_neg]
  abel

end HM.PerturbationSolutions
