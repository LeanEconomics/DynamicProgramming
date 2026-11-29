/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Derivatives of composite functions: tensor notation and matrix chain rules

HM, §2.6.2–§2.6.3, pp. 98–106. For `f : ℝ^{n(w)} → ℝ^{n(f)}` and `g : ℝ^{n(f)} → ℝ^{n(g)}`, the
composite `p = g ∘ f` of (2.26). Variables are indexed by arbitrary finite types (`ι` for `w`,
`κ` for `s`, `ν` for the equations), so the blocks `(x, z, σ)` of Chapter 3 can be index types
`Fin n(x) ⊕ Fin n(z) ⊕ Unit`. `crPd j F w = ∂F/∂w_j(w)` (`crPd`); second and third partials are
iterated: `∂²F/∂w_j∂w_k = crPd k (crPd j F)`, `∂³F/∂w_j∂w_k∂w_l = crPd l (crPd k (crPd j F))`.
All functions are `Cⁿ` on the whole space.

**Tensor chain rules.**
* (2.27) `pⁱ_j = ∑ᵣ gⁱ_{s_r} f^r_{w_j}` (`eq_2_27`);
* (2.28) `pⁱ_{jk} = ∑ᵣ gⁱ_r f^r_{jk} + ∑ᵣ₁ᵣ₂ gⁱ_{r₁r₂} f^{r₂}_k f^{r₁}_j` (`eq_2_28`);
* (2.29a) the third-order rule with its five terms (`eq_2_29a`);
* Young's theorem (p. 100): `p_{jk} = p_{kj}`, `p_{jkl} = p_{jlk} = p_{lkj}` (`young_two`,
  `young_three`).

**Matrix layouts (2.33), (2.36), (2.37)** (`crJac`, `crHess`, `crThird`, `crHessTilde`,
`crJacTilde`), with rows and columns indexed by pairs in the book's lexicographic order (Mathlib's
Kronecker product `⊗ₖ` uses the same order; `eq_2_36`).

**Matrix chain rules.**
* (2.34), Magnus–Neudecker: `p_ww = (I ⊗ f_wᵀ)g_ss f_w + (g_s ⊗ I)f_ww` (`eq_2_34`);
* (2.35), Binning's Theorem 1: the five-term third-order rule (`eq_2_35`), with the
  re-association of index pairs made explicit by `Matrix.submatrix (Equiv.prodAssoc …)`;
* (2.38): `p_σσw` with `w = (w', σ)` (`eq_2_38`), from its entrywise form (`eq_2_38_entry`).

**Correction.** Footnote 17 (p. 105) says the third and fourth sums of (2.29a) coincide for
`w_j = w_k = σ` "since we can always interchange the order of summation". Interchanging the
summation turns `g_{r₁r₂}` into `g_{r₂r₁}`; the equality also needs the symmetry of `g_ss`
(Young's theorem for `g`). The same symmetry is used for the fourth term of (2.35) and for (2.38)
(`eq_2_35`, `eq_2_38` assume `g` is `C³`, as the text does).
-/

namespace HM.PerturbationTools

open Matrix

open scoped Kronecker

variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- HM, p. 98: the partial derivative `∂F/∂w_j` at `w`. -/
noncomputable def crPd (j : ι) (F : (ι → ℝ) → ℝ) (w : ι → ℝ) : ℝ :=
  fderiv ℝ F w (Pi.single j 1)

omit [DecidableEq ι] in
/-- A linear map on `ℝ^ι` is determined by its values on the unit vectors. -/
theorem cr_clm_apply (L : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) [DecidableEq ι] :
    L v = ∑ j, v j * L (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show Pi.single j (v j) = v j • (Pi.single j 1 : ι → ℝ) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The component `r` of the derivative of `f : ℝ^ι → ℝ^κ` is the derivative of `fʳ`. -/
theorem cr_fderiv_component [Finite ι] {f : (ι → ℝ) → κ → ℝ} {w : ι → ℝ}
    (hf : DifferentiableAt ℝ f w)
    (v : ι → ℝ) (r : κ) : fderiv ℝ f w v r = fderiv ℝ (fun w => f w r) w v := by
  have := Fintype.ofFinite ι
  have h := (hasFDerivAt_pi'.1 hf.hasFDerivAt) r
  rw [h.fderiv]
  rfl

omit [Fintype ι] in
/-- **HM, (2.27)**, p. 98: the first-order chain rule `pⁱ_{w_j} = ∑ᵣ gⁱ_{s_r} f^r_{w_j}` for
`p = g ∘ f` (here for one component `G = gⁱ`). -/
theorem eq_2_27 [Finite ι] {G : (κ → ℝ) → ℝ} {f : (ι → ℝ) → κ → ℝ} {w : ι → ℝ}
    (hG : DifferentiableAt ℝ G (f w)) (hf : DifferentiableAt ℝ f w) (j : ι) :
    crPd j (fun w => G (f w)) w = ∑ r, crPd r G (f w) * crPd j (fun w => f w r) w := by
  have := Fintype.ofFinite ι
  have hc : fderiv ℝ (fun w => G (f w)) w = (fderiv ℝ G (f w)).comp (fderiv ℝ f w) :=
    fderiv_comp w hG hf
  rw [crPd, hc, ContinuousLinearMap.comp_apply, cr_clm_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [cr_fderiv_component hf, mul_comm]
  rfl

/-- Smoothness of partial derivatives: if `F` is `C^{n+1}` then `∂F/∂w_j` is `Cⁿ`. -/
theorem cr_contDiff_pd {n : ℕ} {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ (n + 1) F) (j : ι) :
    ContDiff ℝ n (crPd j F) :=
  (hF.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

omit [Fintype ι] in
/-- The product rule for a finite sum of products. -/
theorem cr_pd_sum_mul [Finite ι] {σ : Type*} [Fintype σ] {A B : σ → (ι → ℝ) → ℝ} {w : ι → ℝ}
    (hA : ∀ r, DifferentiableAt ℝ (A r) w) (hB : ∀ r, DifferentiableAt ℝ (B r) w) (k : ι) :
    crPd k (fun w => ∑ r, A r w * B r w) w =
      ∑ r, (crPd k (A r) w * B r w + A r w * crPd k (B r) w) := by
  have := Fintype.ofFinite ι
  have h : HasFDerivAt (fun w => ∑ r, A r w * B r w)
      (∑ r, (A r w • fderiv ℝ (B r) w + B r w • fderiv ℝ (A r) w)) w :=
    HasFDerivAt.fun_sum fun r _ => (hA r).hasFDerivAt.fun_mul (hB r).hasFDerivAt
  rw [crPd, h.fderiv, _root_.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, crPd]
  ring

omit [Fintype ι] in
/-- The product rule for a finite double sum of triple products. -/
theorem cr_pd_sum2_mul3 [Finite ι] {σ τ : Type*} [Fintype σ] [Fintype τ] {A : σ → τ → (ι → ℝ) → ℝ}
    {B : τ → (ι → ℝ) → ℝ} {C : σ → (ι → ℝ) → ℝ} {w : ι → ℝ}
    (hA : ∀ r s, DifferentiableAt ℝ (A r s) w) (hB : ∀ s, DifferentiableAt ℝ (B s) w)
    (hC : ∀ r, DifferentiableAt ℝ (C r) w) (k : ι) :
    crPd k (fun w => ∑ r, ∑ s, A r s w * B s w * C r w) w =
      ∑ r, ∑ s, (crPd k (A r s) w * B s w * C r w + A r s w * crPd k (B s) w * C r w +
        A r s w * B s w * crPd k (C r) w) := by
  have := Fintype.ofFinite ι
  have h : HasFDerivAt (fun w => ∑ r, ∑ s, A r s w * B s w * C r w)
      (∑ r, ∑ s, ((A r s w * B s w) • fderiv ℝ (C r) w + C r w • (A r s w • fderiv ℝ (B s) w +
        B s w • fderiv ℝ (A r s) w))) w :=
    HasFDerivAt.fun_sum fun r _ => HasFDerivAt.fun_sum fun s _ =>
      ((hA r s).hasFDerivAt.fun_mul (hB s).hasFDerivAt).fun_mul (hC r).hasFDerivAt
  rw [crPd, h.fderiv, _root_.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, crPd]
  ring

omit [Fintype ι] in
/-- (2.27) as an identity of functions (for everywhere differentiable `g`, `f`). -/
theorem eq_2_27_fun [Finite ι] {G : (κ → ℝ) → ℝ} {f : (ι → ℝ) → κ → ℝ} (hG : Differentiable ℝ G)
    (hf : Differentiable ℝ f) (j : ι) :
    crPd j (fun w => G (f w)) = fun w => ∑ r, crPd r G (f w) * crPd j (fun w => f w r) w := by
  have := Fintype.ofFinite ι
  exact funext fun w => eq_2_27 (hG (f w)) (hf w) j

/-- **HM, (2.28)**, p. 99: the second-order chain rule
`pⁱ_{jk} = ∑ᵣ gⁱ_{s_r} f^r_{w_jw_k} + ∑ᵣ₁∑ᵣ₂ gⁱ_{s_{r₁}s_{r₂}} f^{r₂}_{w_k} f^{r₁}_{w_j}`
(for `C²` maps `g`, `f`; `gⁱ_{s_{r₁}s_{r₂}} = crPd r₂ (crPd r₁ G)`). -/
theorem eq_2_28 {G : (κ → ℝ) → ℝ} {f : (ι → ℝ) → κ → ℝ} (hG : ContDiff ℝ 2 G)
    (hf : ContDiff ℝ 2 f) (j k : ι) (w : ι → ℝ) :
    crPd k (crPd j (fun w => G (f w))) w =
      ∑ r, crPd r G (f w) * crPd k (crPd j (fun w => f w r)) w +
        ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd k (fun w => f w r2) w *
          crPd j (fun w => f w r1) w := by
  have hG1 : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfr : ∀ r, ContDiff ℝ 2 fun w => f w r := fun r => contDiff_pi.1 hf r
  have hGr : ∀ r, ContDiff ℝ 1 (crPd r G) := fun r => cr_contDiff_pd (n := 1) hG r
  have hfrj : ∀ r, ContDiff ℝ 1 (crPd j fun w => f w r) := fun r =>
    cr_contDiff_pd (n := 1) (hfr r) j
  rw [eq_2_27_fun hG1 hf1 j]
  rw [cr_pd_sum_mul (A := fun r w => crPd r G (f w)) (B := fun r => crPd j fun w => f w r)
    (fun r => ((hGr r).differentiable one_ne_zero (f w)).comp w (hf1 w))
    (fun r => (hfrj r).differentiable one_ne_zero w)]
  rw [Finset.sum_add_distrib, add_comm]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [eq_2_27 (((hGr r).differentiable one_ne_zero) (f w)) (hf1 w), Finset.sum_mul]

omit [Fintype ι] in
/-- The partial derivative of a sum. -/
theorem cr_pd_add [Finite ι] {A B : (ι → ℝ) → ℝ} {w : ι → ℝ} (hA : DifferentiableAt ℝ A w)
    (hB : DifferentiableAt ℝ B w) (k : ι) :
    crPd k (fun w => A w + B w) w = crPd k A w + crPd k B w := by
  have := Fintype.ofFinite ι
  rw [crPd, (hA.hasFDerivAt.fun_add hB.hasFDerivAt).fderiv]
  rfl

/-- **HM, (2.29a)**, p. 99: the third-order chain rule (for `C³` maps `g`, `f`):
`pⁱ_{jkl} = ∑ᵣ gⁱ_r f^r_{jkl} + ∑ᵣ₁ᵣ₂ gⁱ_{r₁r₂} f^{r₁}_{jk} f^{r₂}_l
+ ∑ᵣ₁ᵣ₂ gⁱ_{r₁r₂} f^{r₂}_k f^{r₁}_{jl} + ∑ᵣ₁ᵣ₂ gⁱ_{r₁r₂} f^{r₂}_{kl} f^{r₁}_j
+ ∑ᵣ₁ᵣ₂ᵣ₃ gⁱ_{r₁r₂r₃} f^{r₃}_l f^{r₂}_k f^{r₁}_j`. -/
theorem eq_2_29a {G : (κ → ℝ) → ℝ} {f : (ι → ℝ) → κ → ℝ} (hG : ContDiff ℝ 3 G)
    (hf : ContDiff ℝ 3 f) (j k l : ι) (w : ι → ℝ) :
    crPd l (crPd k (crPd j (fun w => G (f w)))) w =
      ∑ r, crPd r G (f w) * crPd l (crPd k (crPd j (fun w => f w r))) w +
      ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd k (crPd j (fun w => f w r1)) w *
        crPd l (fun w => f w r2) w +
      ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd k (fun w => f w r2) w *
        crPd l (crPd j (fun w => f w r1)) w +
      ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd l (crPd k (fun w => f w r2)) w *
        crPd j (fun w => f w r1) w +
      ∑ r1, ∑ r2, ∑ r3, crPd r3 (crPd r2 (crPd r1 G)) (f w) * crPd l (fun w => f w r3) w *
        crPd k (fun w => f w r2) w * crPd j (fun w => f w r1) w := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfr : ∀ r, ContDiff ℝ 3 fun w => f w r := fun r => contDiff_pi.1 hf r
  have hGr : ∀ r, ContDiff ℝ 2 (crPd r G) := fun r => cr_contDiff_pd (n := 2) hG r
  have hGrr : ∀ r1 r2, ContDiff ℝ 1 (crPd r2 (crPd r1 G)) := fun r1 r2 =>
    cr_contDiff_pd (n := 1) (hGr r1) r2
  have hfj : ∀ (i : ι) r, ContDiff ℝ 2 (crPd i fun w => f w r) := fun i r =>
    cr_contDiff_pd (n := 2) (hfr r) i
  have hfjk : ∀ r, ContDiff ℝ 1 (crPd k (crPd j fun w => f w r)) := fun r =>
    cr_contDiff_pd (n := 1) (hfj j r) k
  have dA : ∀ r, Differentiable ℝ fun w => crPd r G (f w) := fun r =>
    ((hGr r).differentiable (by norm_num)).comp hf1
  have dAA : ∀ r1 r2, Differentiable ℝ fun w => crPd r2 (crPd r1 G) (f w) := fun r1 r2 =>
    ((hGrr r1 r2).differentiable one_ne_zero).comp hf1
  have dB : ∀ r, Differentiable ℝ (crPd k (crPd j fun w => f w r)) := fun r =>
    (hfjk r).differentiable one_ne_zero
  have dk : ∀ (i : ι) r, Differentiable ℝ (crPd i fun w => f w r) := fun i r =>
    (hfj i r).differentiable (by norm_num)
  have h28 : crPd k (crPd j (fun w => G (f w))) = fun w =>
      (∑ r, crPd r G (f w) * crPd k (crPd j (fun w => f w r)) w) +
        ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd k (fun w => f w r2) w *
          crPd j (fun w => f w r1) w :=
    funext fun w => eq_2_28 (hG.of_le (by norm_num)) (hf.of_le (by norm_num)) j k w
  rw [h28, cr_pd_add (DifferentiableAt.fun_sum fun r _ => (dA r w).fun_mul (dB r w))
    (DifferentiableAt.fun_sum fun r1 _ => DifferentiableAt.fun_sum fun r2 _ =>
      ((dAA r1 r2 w).fun_mul (dk k r2 w)).fun_mul (dk j r1 w)),
    cr_pd_sum_mul (A := fun r w => crPd r G (f w))
      (B := fun r => crPd k (crPd j fun w => f w r)) (fun r => dA r w) (fun r => dB r w),
    cr_pd_sum2_mul3 (A := fun r1 r2 w => crPd r2 (crPd r1 G) (f w))
      (B := fun r2 => crPd k fun w => f w r2) (C := fun r1 => crPd j fun w => f w r1)
      (fun r1 r2 => dAA r1 r2 w) (fun r2 => dk k r2 w) (fun r1 => dk j r1 w)]
  simp only [Finset.sum_add_distrib]
  have eX : ∑ r, crPd l (fun w => crPd r G (f w)) w * crPd k (crPd j (fun w => f w r)) w =
      ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd k (crPd j (fun w => f w r1)) w *
        crPd l (fun w => f w r2) w := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [eq_2_27 ((hGr r).differentiable (by norm_num) (f w)) (hf1 w), Finset.sum_mul]
    refine Finset.sum_congr rfl fun r2 _ => ?_
    ring
  have eP : ∑ r1, ∑ r2, crPd l (fun w => crPd r2 (crPd r1 G) (f w)) w *
      crPd k (fun w => f w r2) w * crPd j (fun w => f w r1) w =
      ∑ r1, ∑ r2, ∑ r3, crPd r3 (crPd r2 (crPd r1 G)) (f w) * crPd l (fun w => f w r3) w *
        crPd k (fun w => f w r2) w * crPd j (fun w => f w r1) w := by
    refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
    rw [eq_2_27 ((hGrr r1 r2).differentiable one_ne_zero (f w)) (hf1 w), Finset.sum_mul,
      Finset.sum_mul]
  rw [eX, eP]
  ring

/-- The second partial `∂²F/∂w_j∂w_k` is the second Fréchet derivative applied to `(e_k, e_j)`. -/
theorem cr_pd2_eq {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (j k : ι) (w : ι → ℝ) :
    crPd k (crPd j F) w = fderiv ℝ (fderiv ℝ F) w (Pi.single k 1) (Pi.single j 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) w :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero w
  have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ)) w)
  rw [crPd]
  change fderiv ℝ (fun y => fderiv ℝ F y (Pi.single j 1)) w (Pi.single k 1) = _
  rw [h.fderiv]
  simp

/-- **Young's theorem** (HM, p. 100) for `C²` functions: `∂²F/∂w_j∂w_k = ∂²F/∂w_k∂w_j`. -/
theorem young_two {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (j k : ι) (w : ι → ℝ) :
    crPd k (crPd j F) w = crPd j (crPd k F) w := by
  rw [cr_pd2_eq hF, cr_pd2_eq hF]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- **Young's theorem** (HM, p. 100) for `C³` functions: the third partials are symmetric,
`p_{jkl} = p_{jlk} = p_{lkj}` (and hence invariant under all six permutations of `j, k, l`). -/
theorem young_three {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (j k l : ι) (w : ι → ℝ) :
    crPd l (crPd k (crPd j F)) w = crPd k (crPd l (crPd j F)) w ∧
      crPd l (crPd k (crPd j F)) w = crPd j (crPd k (crPd l F)) w := by
  have h2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hswap : ∀ a b : ι, crPd b (crPd a F) = crPd a (crPd b F) := fun a b =>
    funext fun w => young_two h2 a b w
  have hj : ContDiff ℝ 2 (crPd j F) := cr_contDiff_pd (n := 2) hF j
  have hl : ContDiff ℝ 2 (crPd l F) := cr_contDiff_pd (n := 2) hF l
  have hk : ContDiff ℝ 2 (crPd k F) := cr_contDiff_pd (n := 2) hF k
  have e1 : crPd l (crPd k (crPd j F)) w = crPd k (crPd l (crPd j F)) w := young_two hj k l w
  refine ⟨e1, ?_⟩
  -- jkl → kjl → klj → lkj
  calc crPd l (crPd k (crPd j F)) w = crPd l (crPd j (crPd k F)) w := by rw [hswap j k]
    _ = crPd j (crPd l (crPd k F)) w := young_two hk j l w
    _ = crPd j (crPd k (crPd l F)) w := by rw [hswap k l]

/-! ### Matrix layouts (2.33), (2.36), (2.37) -/

/-- **HM, (2.33a)**, p. 104: the Jacobian `f_w`, `n(f) × n(w)`, entry `(r, j)` = `∂fʳ/∂w_j`. -/
noncomputable def crJac (F : (ι → ℝ) → κ → ℝ) (w : ι → ℝ) : Matrix κ ι ℝ :=
  fun r j => crPd j (fun w => F w r) w

/-- **HM, (2.33b)**, p. 104: the Hessian matrix `f_ww`, the Hessians `fʳ_ww` stacked
vertically: row `(r, j)`, column `k` holds `∂²fʳ/∂w_j∂w_k`. -/
noncomputable def crHess (F : (ι → ℝ) → κ → ℝ) (w : ι → ℝ) : Matrix (κ × ι) ι ℝ :=
  fun p k => crPd k (crPd p.2 (fun w => F w p.1)) w

/-- **HM, (2.33c)**, p. 104: the third-order matrix `f_www`: row `((r, j), k)`, column `l` holds
`∂³fʳ/∂w_j∂w_k∂w_l`. -/
noncomputable def crThird (F : (ι → ℝ) → κ → ℝ) (w : ι → ℝ) : Matrix ((κ × ι) × ι) ι ℝ :=
  fun p l => crPd l (crPd p.2 (crPd p.1.2 (fun w => F w p.1.1))) w

/-- **HM, (2.37)**, p. 105: `f̃_ww`, each Hessian `fʳ_ww` arranged in one row (column `(j, k)`). -/
noncomputable def crHessTilde (F : (ι → ℝ) → κ → ℝ) (w : ι → ℝ) : Matrix κ (ι × ι) ℝ :=
  fun r q => crPd q.2 (crPd q.1 (fun w => F w r)) w

/-- The block pattern of (2.36): row `(r, k')`, column `(j, k'')` holds `δ_{k'j} A_{rk''}`. -/
def crTildeOf {α : Type*} [DecidableEq α] (A : Matrix κ α ℝ) : Matrix (κ × α) (α × α) ℝ :=
  fun p q => if p.2 = q.1 then A p.1 q.2 else 0

/-- **HM, (2.36)**, p. 105: `f̃_w`, the blocks `I_{n(w)} ⊗ [fʳ_{w_1} … fʳ_{w_{n(w)}}]` stacked. -/
noncomputable def crJacTilde (F : (ι → ℝ) → κ → ℝ) (w : ι → ℝ) : Matrix (κ × ι) (ι × ι) ℝ :=
  crTildeOf (crJac F w)

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- **HM, (2.36)**, p. 105: block `r` of `f̃_w` is the Kronecker product
`I_{n(w)} ⊗ [fʳ_{w_1} … fʳ_{w_{n(w)}}]`. -/
theorem eq_2_36 (F : (ι → ℝ) → κ → ℝ) (w : ι → ℝ) (r : κ) :
    (crJacTilde F w).submatrix (fun k => (r, k)) id =
      ((1 : Matrix ι ι ℝ) ⊗ₖ replicateRow Unit (crJac F w r)).submatrix (fun k => (k, ())) id := by
  ext k q
  simp [crJacTilde, crTildeOf, one_apply]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- HM, (2.37), p. 105: row `r` of `f̃_ww` lists block `r` of `f_ww` row by row. -/
theorem eq_2_37 (F : (ι → ℝ) → κ → ℝ) (w : ι → ℝ) (r : κ) (j k : ι) :
    crHessTilde F w r (j, k) = crHess F w (r, j) k := rfl

/-! ### Entries of the Kronecker terms -/

variable [Fintype ν] [DecidableEq ν]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- `((I ⊗ Aᵀ)HC)_{(i,j),k} = ∑ᵣ₁ᵣ₂ H_{(i,r₁),r₂} C_{r₂k} A_{r₁j}`. -/
theorem cr_entry_IAH {α γ : Type*} (A : Matrix κ α ℝ) (H : Matrix (ν × κ) κ ℝ)
    (C : Matrix κ γ ℝ) (i : ν) (j : α) (k : γ) :
    (((1 : Matrix ν ν ℝ) ⊗ₖ Aᵀ) * H * C) (i, j) k =
      ∑ r1, ∑ r2, H (i, r1) r2 * C r2 k * A r1 j := by
  simp only [mul_apply, kroneckerMap_apply, one_apply, transpose_apply, ite_mul, one_mul, zero_mul,
    Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
  ring

omit [DecidableEq κ] [Fintype ν] [DecidableEq ν] in
/-- `((B ⊗ I)H)_{(i,j),k} = ∑ᵣ B_{ir} H_{(r,j),k}`. -/
theorem cr_entry_BI {γ : Type*} (B : Matrix ν κ ℝ) (H : Matrix (κ × ι) γ ℝ) (i : ν) (j : ι)
    (k : γ) : ((B ⊗ₖ (1 : Matrix ι ι ℝ)) * H) (i, j) k = ∑ r, B i r * H (r, j) k := by
  simp [mul_apply, one_apply, Fintype.sum_prod_type]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- `((I ⊗ Aᵀ ⊗ Bᵀ)H₃C)_{((i,j),k),l} = ∑ᵣ₁ᵣ₂ᵣ₃ H₃_{((i,r₁),r₂),r₃} C_{r₃l} B_{r₂k} A_{r₁j}`. -/
theorem cr_entry_IAB {α β γ : Type*} (A : Matrix κ α ℝ) (B : Matrix κ β ℝ)
    (H : Matrix ((ν × κ) × κ) κ ℝ) (C : Matrix κ γ ℝ) (i : ν) (j : α) (k : β) (l : γ) :
    (((1 : Matrix ν ν ℝ) ⊗ₖ Aᵀ ⊗ₖ Bᵀ) * H * C) ((i, j), k) l =
      ∑ r1, ∑ r2, ∑ r3, H ((i, r1), r2) r3 * C r3 l * B r2 k * A r1 j := by
  simp only [mul_apply, kroneckerMap_apply, one_apply, transpose_apply, ite_mul, one_mul, zero_mul,
    Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r3 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r1 _ => ?_
  refine Finset.sum_congr rfl fun r2 _ => ?_
  ring

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- The second term of (2.35): `((I ⊗ Tᵀ)HC)` with rows re-associated,
`= ∑ᵣ₁ᵣ₂ H_{(i,r₁),r₂} T_{r₁,(j,k)} C_{r₂l}`. -/
theorem cr_entry_ITH {γ : Type*} (T : Matrix κ (ι × ι) ℝ) (H : Matrix (ν × κ) κ ℝ)
    (C : Matrix κ γ ℝ) (i : ν) (j k : ι) (l : γ) :
    (((1 : Matrix ν ν ℝ) ⊗ₖ Tᵀ).submatrix (Equiv.prodAssoc ν ι ι) id * H * C) ((i, j), k) l =
      ∑ r1, ∑ r2, H (i, r1) r2 * T r1 (j, k) * C r2 l := by
  simp only [mul_apply, submatrix_apply, Equiv.prodAssoc_apply, id_eq, kroneckerMap_apply,
    one_apply, transpose_apply, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
  ring

omit [DecidableEq κ] in
/-- The third term of (2.35): `((I ⊗ Aᵀ) ⊗ I)(H ⊗ I)H₂`, entry
`∑ᵣ₁ᵣ₂ H_{(i,r₁),r₂} (H₂)_{(r₂,k),l} A_{r₁j}`. -/
theorem cr_entry_IAI {α γ : Type*} (A : Matrix κ α ℝ) (H : Matrix (ν × κ) κ ℝ)
    (H2 : Matrix (κ × ι) γ ℝ) (i : ν) (j : α) (k : ι) (l : γ) :
    ((((1 : Matrix ν ν ℝ) ⊗ₖ Aᵀ) ⊗ₖ (1 : Matrix ι ι ℝ)) * (H ⊗ₖ (1 : Matrix ι ι ℝ)) * H2)
        ((i, j), k) l = ∑ r1, ∑ r2, H (i, r1) r2 * H2 (r2, k) l * A r1 j := by
  simp only [mul_apply, kroneckerMap_apply, one_apply, transpose_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
  ring

omit [DecidableEq κ] in
/-- The fourth term of (2.35): `(I ⊗ f̃_wᵀ)(H ⊗ I)H₂` with re-associated indices, entry
`∑ᵣ₁ᵣ₂ H_{(i,r₁),r₂} A_{r₁k} (H₂)_{(r₂,j),l}`. -/
theorem cr_entry_ITI {γ : Type*} (A : Matrix κ ι ℝ) (H : Matrix (ν × κ) κ ℝ)
    (H2 : Matrix (κ × ι) γ ℝ) (i : ν) (j k : ι) (l : γ) :
    (((1 : Matrix ν ν ℝ) ⊗ₖ (crTildeOf A)ᵀ).submatrix (Equiv.prodAssoc ν ι ι)
        (Equiv.prodAssoc ν κ ι) * (H ⊗ₖ (1 : Matrix ι ι ℝ)) * H2) ((i, j), k) l =
      ∑ r1, ∑ r2, H (i, r1) r2 * A r1 k * H2 (r2, j) l := by
  simp only [mul_apply, submatrix_apply, Equiv.prodAssoc_apply, kroneckerMap_apply, one_apply,
    transpose_apply, crTildeOf, mul_ite, ite_mul, one_mul, zero_mul, mul_zero, mul_one,
    Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
  ring

omit [DecidableEq κ] [Fintype ν] [DecidableEq ν] in
/-- The fifth term of (2.35): `(g_s ⊗ I_{n(w)²})f_www` with re-associated indices, entry
`∑ᵣ B_{ir} (H₃)_{((r,j),k),l}`. -/
theorem cr_entry_BII {γ : Type*} (B : Matrix ν κ ℝ) (H : Matrix ((κ × ι) × ι) γ ℝ) (i : ν)
    (j k : ι) (l : γ) :
    ((B ⊗ₖ (1 : Matrix (ι × ι) (ι × ι) ℝ)).submatrix (Equiv.prodAssoc ν ι ι)
        (Equiv.prodAssoc κ ι ι) * H) ((i, j), k) l = ∑ r, B i r * H ((r, j), k) l := by
  simp [mul_apply, one_apply, Fintype.sum_prod_type, ite_and]

/-! ### Matrix chain rules (2.34), (2.35), (2.38) -/

/-- **HM, (2.34)**, p. 104 (Magnus and Neudecker, Theorem 9): the Hessian of `p = g ∘ f`,
`p_ww = (I_{n(g)} ⊗ f_wᵀ) g_ss f_w + (g_s ⊗ I_{n(w)}) f_ww` (for `C²` maps). -/
theorem eq_2_34 {G : (κ → ℝ) → ν → ℝ} {f : (ι → ℝ) → κ → ℝ} (hG : ContDiff ℝ 2 G)
    (hf : ContDiff ℝ 2 f) (w : ι → ℝ) :
    crHess (fun w => G (f w)) w =
      ((1 : Matrix ν ν ℝ) ⊗ₖ (crJac f w)ᵀ) * crHess G (f w) * crJac f w +
        (crJac G (f w) ⊗ₖ (1 : Matrix ι ι ℝ)) * crHess f w := by
  ext ⟨i, j⟩ k
  rw [Matrix.add_apply, cr_entry_IAH, cr_entry_BI]
  have h := eq_2_28 (G := fun s => G s i) (contDiff_pi.1 hG i) hf j k w
  simp only [crHess, crJac]
  rw [h, add_comm]

/-- **HM, (2.35)**, p. 104 (Binning 2013, Theorem 1): the third-order matrix of `p = g ∘ f`,
`p_www = (I ⊗ f_wᵀ ⊗ f_wᵀ) g_sss f_w + (I ⊗ f̃_wwᵀ) g_ss f_w + ((I ⊗ f_wᵀ) ⊗ I) (g_ss ⊗ I) f_ww
+ (I ⊗ f̃_wᵀ) (g_ss ⊗ I) f_ww + (g_s ⊗ I_{n(w)²}) f_www` (for `C³` maps), with the
`(i, (j, k))` index pairs of the second, fourth and fifth terms re-associated to `((i, j), k)`. -/
theorem eq_2_35 {G : (κ → ℝ) → ν → ℝ} {f : (ι → ℝ) → κ → ℝ} (hG : ContDiff ℝ 3 G)
    (hf : ContDiff ℝ 3 f) (w : ι → ℝ) :
    crThird (fun w => G (f w)) w =
      ((1 : Matrix ν ν ℝ) ⊗ₖ (crJac f w)ᵀ ⊗ₖ (crJac f w)ᵀ) * crThird G (f w) * crJac f w +
      ((1 : Matrix ν ν ℝ) ⊗ₖ (crHessTilde f w)ᵀ).submatrix (Equiv.prodAssoc ν ι ι) id *
        crHess G (f w) * crJac f w +
      (((1 : Matrix ν ν ℝ) ⊗ₖ (crJac f w)ᵀ) ⊗ₖ (1 : Matrix ι ι ℝ)) *
        (crHess G (f w) ⊗ₖ (1 : Matrix ι ι ℝ)) * crHess f w +
      ((1 : Matrix ν ν ℝ) ⊗ₖ (crJacTilde f w)ᵀ).submatrix (Equiv.prodAssoc ν ι ι)
        (Equiv.prodAssoc ν κ ι) * (crHess G (f w) ⊗ₖ (1 : Matrix ι ι ℝ)) * crHess f w +
      (crJac G (f w) ⊗ₖ (1 : Matrix (ι × ι) (ι × ι) ℝ)).submatrix (Equiv.prodAssoc ν ι ι)
        (Equiv.prodAssoc κ ι ι) * crThird f w := by
  ext ⟨⟨i, j⟩, k⟩ l
  have hGi : ContDiff ℝ 3 (fun s => G s i) := contDiff_pi.1 hG i
  have hsym : ∀ r1 r2, crPd r2 (crPd r1 (fun s => G s i)) (f w) =
      crPd r1 (crPd r2 (fun s => G s i)) (f w) := fun r1 r2 =>
    young_two (hGi.of_le (by norm_num)) r1 r2 (f w)
  simp only [Matrix.add_apply, crJacTilde]
  rw [cr_entry_IAB, cr_entry_ITH, cr_entry_IAI, cr_entry_ITI, cr_entry_BII]
  have h := eq_2_29a hGi hf j k l w
  simp only [crThird, crHess, crJac, crHessTilde]
  rw [h]
  have e3 : ∑ r1, ∑ r2, crPd r2 (crPd r1 (fun s => G s i)) (f w) *
      crPd k (fun w => f w r2) w * crPd l (crPd j fun w => f w r1) w =
      ∑ r1, ∑ r2, crPd r2 (crPd r1 (fun s => G s i)) (f w) * crPd k (fun w => f w r1) w *
        crPd l (crPd j fun w => f w r2) w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
    rw [hsym]
  rw [e3]
  ring

/-! ### The `σσw` rule (2.38) -/

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Fintype ν] [DecidableEq ν] in
/-- Reversing the order of a triple sum. -/
theorem cr_sum3_rev (X : κ → κ → κ → ℝ) :
    ∑ a, ∑ b, ∑ c, X a b c = ∑ c, ∑ b, ∑ a, X a b c := by
  calc ∑ a, ∑ b, ∑ c, X a b c = ∑ a, ∑ c, ∑ b, X a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, X a b c := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, X a b c := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- **HM, p. 105**, (2.38) entrywise: putting `w_j = w_k = σ` (any coordinate `a`) in (2.29a),
`pⁱ_{σσl} = ∑ᵣ gⁱ_r f^r_{σσl} + ∑ᵣ₁ᵣ₂ gⁱ_{r₁r₂} f^{r₂}_{σσ} f^{r₁}_l
+ 2∑ᵣ₁ᵣ₂ gⁱ_{r₁r₂} f^{r₂}_σ f^{r₁}_{σl} + ∑ᵣ₁ᵣ₂ᵣ₃ gⁱ_{r₁r₂r₃} f^{r₃}_σ f^{r₂}_σ f^{r₁}_l`
(the third and fourth sums of (2.29a) coincide by the symmetry of `g_ss`, footnote 17). -/
theorem eq_2_38_entry {G : (κ → ℝ) → ℝ} {f : (ι → ℝ) → κ → ℝ} (hG : ContDiff ℝ 3 G)
    (hf : ContDiff ℝ 3 f) (a l : ι) (w : ι → ℝ) :
    crPd l (crPd a (crPd a (fun w => G (f w)))) w =
      ∑ r, crPd r G (f w) * crPd l (crPd a (crPd a (fun w => f w r))) w +
      ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd a (crPd a (fun w => f w r2)) w *
        crPd l (fun w => f w r1) w +
      2 * ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd a (fun w => f w r2) w *
        crPd l (crPd a (fun w => f w r1)) w +
      ∑ r1, ∑ r2, ∑ r3, crPd r3 (crPd r2 (crPd r1 G)) (f w) * crPd a (fun w => f w r3) w *
        crPd a (fun w => f w r2) w * crPd l (fun w => f w r1) w := by
  have hsym : ∀ r1 r2, crPd r2 (crPd r1 G) (f w) = crPd r1 (crPd r2 G) (f w) := fun r1 r2 =>
    young_two (hG.of_le (by norm_num)) r1 r2 (f w)
  have hsym3 : ∀ r1 r2 r3, crPd r3 (crPd r2 (crPd r1 G)) (f w) =
      crPd r1 (crPd r2 (crPd r3 G)) (f w) := fun r1 r2 r3 => (young_three hG r1 r2 r3 (f w)).2
  rw [eq_2_29a hG hf a a l w]
  have e2 : ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd a (crPd a fun w => f w r1) w *
      crPd l (fun w => f w r2) w = ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) *
        crPd a (crPd a (fun w => f w r2)) w * crPd l (fun w => f w r1) w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
    rw [hsym]
  have e4 : ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) * crPd l (crPd a fun w => f w r2) w *
      crPd a (fun w => f w r1) w = ∑ r1, ∑ r2, crPd r2 (crPd r1 G) (f w) *
        crPd a (fun w => f w r2) w * crPd l (crPd a (fun w => f w r1)) w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
    rw [hsym]
    ring
  have e5 : ∑ r1, ∑ r2, ∑ r3, crPd r3 (crPd r2 (crPd r1 G)) (f w) *
      crPd l (fun w => f w r3) w * crPd a (fun w => f w r2) w * crPd a (fun w => f w r1) w =
      ∑ r1, ∑ r2, ∑ r3, crPd r3 (crPd r2 (crPd r1 G)) (f w) * crPd a (fun w => f w r3) w *
        crPd a (fun w => f w r2) w * crPd l (fun w => f w r1) w := by
    rw [cr_sum3_rev]
    refine Finset.sum_congr rfl fun r3 _ => Finset.sum_congr rfl fun r2 _ =>
      Finset.sum_congr rfl fun r1 _ => ?_
    rw [hsym3 r1 r2 r3]
    ring
  rw [e2, e4, e5]
  ring

variable {ι' : Type*} [Fintype ι'] [DecidableEq ι']

/-- HM, p. 106: `f_w` with respect to `w' = (x, z)` only (`w = (w', σ)`, `σ` the last
coordinate). -/
noncomputable def crJacW (F : (ι' ⊕ Unit → ℝ) → κ → ℝ) (w : ι' ⊕ Unit → ℝ) : Matrix κ ι' ℝ :=
  fun r l => crPd (Sum.inl l) (fun w => F w r) w

/-- HM, p. 105: `f_σ`, the column of derivatives with respect to `σ`. -/
noncomputable def crSig (F : (ι' ⊕ Unit → ℝ) → κ → ℝ) (w : ι' ⊕ Unit → ℝ) : Matrix κ Unit ℝ :=
  fun r _ => crPd (Sum.inr ()) (fun w => F w r) w

/-- HM, p. 105: `f_σσ`. -/
noncomputable def crSigSig (F : (ι' ⊕ Unit → ℝ) → κ → ℝ) (w : ι' ⊕ Unit → ℝ) :
    Matrix κ Unit ℝ :=
  fun r _ => crPd (Sum.inr ()) (crPd (Sum.inr ()) (fun w => F w r)) w

/-- HM, p. 106: `f_σw` (`n(f) × (n(w) − 1)`), entry `(r, l)` = `∂²fʳ/∂σ∂w_l`. -/
noncomputable def crSigW (F : (ι' ⊕ Unit → ℝ) → κ → ℝ) (w : ι' ⊕ Unit → ℝ) : Matrix κ ι' ℝ :=
  fun r l => crPd (Sum.inl l) (crPd (Sum.inr ()) (fun w => F w r)) w

/-- HM, p. 106: `f_σσw`, the column with entries `∂³fʳ/∂σ∂σ∂w_l` in the order `(r, l)`. -/
noncomputable def crSigSigW (F : (ι' ⊕ Unit → ℝ) → κ → ℝ) (w : ι' ⊕ Unit → ℝ) :
    Matrix (κ × ι') Unit ℝ :=
  fun p _ => crPd (Sum.inl p.2) (crPd (Sum.inr ()) (crPd (Sum.inr ()) (fun w => F w p.1))) w

omit [Fintype ι] [DecidableEq ι] in
/-- **HM, (2.38)**, p. 105: with `w = (w', σ)`,
`p_σσw = (g_s ⊗ I_{n(w)−1}) f_σσw + (I ⊗ f_wᵀ) g_ss f_σσ + 2(I ⊗ f_σwᵀ) g_ss f_σ
+ (I ⊗ f_wᵀ ⊗ f_σᵀ) g_sss f_σ` (for `C³` maps; the trailing singleton index of the last term
is dropped). -/
theorem eq_2_38 {G : (κ → ℝ) → ν → ℝ} {f : (ι' ⊕ Unit → ℝ) → κ → ℝ} (hG : ContDiff ℝ 3 G)
    (hf : ContDiff ℝ 3 f) (w : ι' ⊕ Unit → ℝ) :
    crSigSigW (fun w => G (f w)) w =
      (crJac G (f w) ⊗ₖ (1 : Matrix ι' ι' ℝ)) * crSigSigW f w +
      ((1 : Matrix ν ν ℝ) ⊗ₖ (crJacW f w)ᵀ) * crHess G (f w) * crSigSig f w +
      (2 : ℝ) • (((1 : Matrix ν ν ℝ) ⊗ₖ (crSigW f w)ᵀ) * crHess G (f w) * crSig f w) +
      (((1 : Matrix ν ν ℝ) ⊗ₖ (crJacW f w)ᵀ ⊗ₖ (crSig f w)ᵀ) * crThird G (f w) *
        crSig f w).submatrix (fun p => (p, ())) id := by
  ext ⟨i, l⟩ u
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, submatrix_apply, id]
  rw [cr_entry_BI, cr_entry_IAH, cr_entry_IAH, cr_entry_IAB]
  have h := eq_2_38_entry (G := fun s => G s i) (contDiff_pi.1 hG i) hf (Sum.inr ())
    (Sum.inl l) w
  simp only [crSigSigW, crHess, crJac, crJacW, crSig, crSigSig, crSigW, crThird]
  rw [h]

end HM.PerturbationTools
