/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Vec
import HMPerturbationTools.ChainRules

/-!
# Second order: the coefficients of the state variables

HM, §3.3.1–§3.3.2, (3.31)–(3.45), pp. 131–135. The second-order coefficients `h^x_ww`, `h^y_ww`
solve the linear system (3.42), obtained by differentiating the equilibrium conditions
`g(f(w)) = 0` twice with the chain rule (2.34) (`HM.PerturbationTools.eq_2_34`).

Setting (`σ` a parameter, set to `0` as in §3.3.2, so that the expectation drops out): states
`x ∈ ℝ^X`, shocks `z ∈ ℝ^Z`, jumps `y ∈ ℝ^Y`, `w = (x, z)`, equations indexed by `E`; the
arguments of `g` are `s = (x', z', y', x, z, y)` (type `soState`); policy functions
`h^x : ℝ^W → ℝ^X`, `h^y : ℝ^W → ℝ^Y` (`C²`); `u(w) = (h^x(w), Rz)` (3.33) (`soU`) and
`f(w) = (h^x(w), Rz, h^y(u(w)), x, z, h^y(w))` (3.32b) (`soF`). Derivatives are those of
`HM.PerturbationTools` (`crJac`, `crHess`, in the layouts (2.33)). The stationary point `w̄`
satisfies `u(w̄) = w̄`.

* (3.35): the block rows of `f_w` (`eq_3_35`).
* (3.36): `u_w = [[h^x_x, h^x_z], [0, R]]` (`eq_3_36`), and the chain rule
  `(h^y ∘ u)_w = h^y_wu_w` (`eq_3_36_chain`).
* (3.38): `u_ww = [h^x_ww; 0]` (`eq_3_38_x`, `eq_3_38_z`).
* (3.37): `(h^y ∘ u)_ww = (I ⊗ u_wᵀ)h^y_wwu_w + (h^y_x ⊗ I)h^x_ww` (`eq_3_37`).
* (3.39): the blocks of `f_ww` (`eq_3_39_xprime`, `eq_3_39_lin`, `eq_3_39_yprime`, `eq_3_39_y`).
* (3.34) and (3.40)–(3.42): `g ∘ f ≡ 0` implies
  `−A₁ = B₁h^y_ww + B₃C₁h^y_wwC₂ + (B₂ + B₃C₃)h^x_ww` (`eq_3_42`).
* (3.43): its vec form (`eq_3_43`); (3.44)–(3.45): as a generalised Sylvester equation
  `AR − LB = C`, `DR − LE = F` (`eq_3_45`); the sizes quoted on p. 135 (`eq_3_43_sizes`).
-/

namespace HM.PerturbationSolutions

open Matrix HM.PerturbationTools
open scoped Kronecker

variable {X Z Y E : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Y]
  [DecidableEq Y] [Fintype E] [DecidableEq E]

/-- HM, (3.32a), p. 132: the arguments `s = (x', z', y', x, z, y)` of `g`. -/
abbrev soState (X Z Y : Type*) : Type _ := (X ⊕ Z ⊕ Y) ⊕ (X ⊕ Z ⊕ Y)

/-- **HM, (3.33)**, p. 132 (at `σ = 0`): `u(w) = (h^x(w), Rz)`. -/
def soU (hx : (X ⊕ Z → ℝ) → X → ℝ) (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) : X ⊕ Z → ℝ :=
  Sum.elim (hx w) (R *ᵥ fun m => w (Sum.inr m))

/-- **HM, (3.32b)**, p. 132 (at `σ = 0`): `f(w) = (h^x(w), Rz, h^y(u(w)), x, z, h^y(w))`. -/
def soF (hx : (X ⊕ Z → ℝ) → X → ℝ) (hy : (X ⊕ Z → ℝ) → Y → ℝ) (R : Matrix Z Z ℝ)
    (w : X ⊕ Z → ℝ) : soState X Z Y → ℝ :=
  Sum.elim (Sum.elim (hx w) (Sum.elim (R *ᵥ fun m => w (Sum.inr m)) (hy (soU hx R w))))
    (Sum.elim (fun i => w (Sum.inl i)) (Sum.elim (fun m => w (Sum.inr m)) (hy w)))

omit [Fintype X] [Fintype Z] in
/-- The partial derivative of a continuous linear functional is its value on the unit vector. -/
theorem so_pd_clm (L : (X ⊕ Z → ℝ) →L[ℝ] ℝ) (j : X ⊕ Z) (w : X ⊕ Z → ℝ) :
    crPd j (fun w => L w) w = L (Pi.single j 1) := by
  simp only [crPd, ContinuousLinearMap.fderiv]

omit [Fintype X] [Fintype Z] in
/-- A continuous linear functional has zero second partial derivatives. -/
theorem so_pd2_clm (L : (X ⊕ Z → ℝ) →L[ℝ] ℝ) (j k : X ⊕ Z) (w : X ⊕ Z → ℝ) :
    crPd k (crPd j (fun w => L w)) w = 0 := by
  have h : crPd j (fun w => L w) = fun _ => L (Pi.single j 1) := funext (so_pd_clm L j)
  rw [h]
  simp only [crPd, fderiv_const_apply, _root_.zero_apply]

omit [Fintype X] [DecidableEq X] [DecidableEq Z] in
/-- The `z`-component `w ↦ (Rz)_m` of `u` as a continuous linear functional. -/
theorem so_lin_R (R : Matrix Z Z ℝ) (m : Z) :
    (fun w : X ⊕ Z → ℝ => (R *ᵥ fun k => w (Sum.inr k)) m) =
      fun w => (∑ k, R m k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Z => ℝ)
        (Sum.inr k)) w := by
  funext w
  simp [mulVec, dotProduct]

omit [DecidableEq X] [DecidableEq Z] in
/-- The policy map `u` of (3.33) is `Cⁿ` when `h^x` is. -/
theorem so_soU_contDiff {n : WithTop ℕ∞} {hx : (X ⊕ Z → ℝ) → X → ℝ} (hhx : ContDiff ℝ n hx)
    (R : Matrix Z Z ℝ) : ContDiff ℝ n (soU hx R) := by
  refine contDiff_pi.2 fun r => ?_
  rcases r with i | m
  · exact contDiff_pi.1 hhx i
  · simp only [soU, Sum.elim_inr]
    rw [so_lin_R R m]
    exact ContinuousLinearMap.contDiff _

omit [DecidableEq Y] [DecidableEq X] [DecidableEq Z] in
/-- The map `f` of (3.32b) is `Cⁿ` when `h^x`, `h^y` are. -/
theorem so_soF_contDiff {n : WithTop ℕ∞} {hx : (X ⊕ Z → ℝ) → X → ℝ} {hy : (X ⊕ Z → ℝ) → Y → ℝ}
    (hhx : ContDiff ℝ n hx) (hhy : ContDiff ℝ n hy) (R : Matrix Z Z ℝ) :
    ContDiff ℝ n (soF hx hy R) := by
  refine contDiff_pi.2 fun r => ?_
  rcases r with (i | m | y) | (i | m | y)
  · exact contDiff_pi.1 hhx i
  · simp only [soF, Sum.elim_inl, Sum.elim_inr]
    rw [so_lin_R R m]
    exact ContinuousLinearMap.contDiff _
  · exact (contDiff_pi.1 hhy y).comp (so_soU_contDiff hhx R)
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Z => ℝ) (Sum.inl i)).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Z => ℝ) (Sum.inr m)).contDiff
  · exact contDiff_pi.1 hhy y

omit [Fintype X] in
/-- **HM, (3.36)**, p. 133: `u_w = [[h^x_x, h^x_z], [0, R]]`: the `x`-rows of `u_w` are those of
`h^x_w`, the `z`-rows are `[0 R]`. -/
theorem eq_3_36 (hx : (X ⊕ Z → ℝ) → X → ℝ) (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) :
    (∀ i j, crJac (soU hx R) w (Sum.inl i) j = crJac hx w i j) ∧
      (∀ m i, crJac (soU hx R) w (Sum.inr m) (Sum.inl i) = 0) ∧
      ∀ m k, crJac (soU hx R) w (Sum.inr m) (Sum.inr k) = R m k := by
  classical
  refine ⟨fun i j => rfl, fun m i => ?_, fun m k => ?_⟩
  · simp only [crJac, soU, Sum.elim_inr]
    rw [so_lin_R R m, so_pd_clm]
    simp
  · simp only [crJac, soU, Sum.elim_inr]
    rw [so_lin_R R m, so_pd_clm]
    simp [Pi.single_apply]

omit [DecidableEq Y] in
/-- **HM, (3.36)**, p. 133: `(h^y ∘ u)_w = h^y_w u_w`, the third block row of `f_w` (3.35). -/
theorem eq_3_36_chain {hx : (X ⊕ Z → ℝ) → X → ℝ} {hy : (X ⊕ Z → ℝ) → Y → ℝ}
    (hhx : ContDiff ℝ 2 hx) (hhy : ContDiff ℝ 2 hy) (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) :
    crJac (fun w => hy (soU hx R w)) w = crJac hy (soU hx R w) * crJac (soU hx R) w := by
  ext y j
  simp only [crJac, mul_apply]
  exact eq_2_27 ((contDiff_pi.1 hhy y).differentiable (by norm_num)).differentiableAt
    ((so_soU_contDiff hhx R).differentiable (by simp)).differentiableAt j

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
/-- **HM, (3.35)**, p. 133: the block rows of `f_w`: `h^x_w`, `[0 R]` (the `z`-rows of `u_w`),
`(h^y ∘ u)_w`, `[I 0]`, `[0 I]`, `h^y_w`. -/
theorem eq_3_35 (hx : (X ⊕ Z → ℝ) → X → ℝ) (hy : (X ⊕ Z → ℝ) → Y → ℝ) (R : Matrix Z Z ℝ)
    (w : X ⊕ Z → ℝ) :
    (∀ i j, crJac (soF hx hy R) w (Sum.inl (Sum.inl i)) j = crJac hx w i j) ∧
      (∀ m j, crJac (soF hx hy R) w (Sum.inl (Sum.inr (Sum.inl m))) j =
        crJac (soU hx R) w (Sum.inr m) j) ∧
      (∀ y j, crJac (soF hx hy R) w (Sum.inl (Sum.inr (Sum.inr y))) j =
        crJac (fun w => hy (soU hx R w)) w y j) ∧
      (∀ i j, crJac (soF hx hy R) w (Sum.inr (Sum.inl i)) j = (Pi.single j 1 : X ⊕ Z → ℝ)
        (Sum.inl i)) ∧
      (∀ m j, crJac (soF hx hy R) w (Sum.inr (Sum.inr (Sum.inl m))) j =
        (Pi.single j 1 : X ⊕ Z → ℝ) (Sum.inr m)) ∧
      ∀ y j, crJac (soF hx hy R) w (Sum.inr (Sum.inr (Sum.inr y))) j = crJac hy w y j :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun i j => so_pd_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Z => ℝ)
      (Sum.inl i)) j w,
    fun m j => so_pd_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Z => ℝ)
      (Sum.inr m)) j w, fun _ _ => rfl⟩

omit [Fintype X] in
/-- **HM, (3.38)**, p. 133: the `x`-rows of `u_ww` are `h^x_ww`. -/
theorem eq_3_38_x (hx : (X ⊕ Z → ℝ) → X → ℝ) (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) (i : X)
    (j k : X ⊕ Z) : crHess (soU hx R) w (Sum.inl i, j) k = crHess hx w (i, j) k := rfl

omit [Fintype X] in
/-- **HM, (3.38)**, p. 133: the `z`-rows of `u_ww` are zero. -/
theorem eq_3_38_z (hx : (X ⊕ Z → ℝ) → X → ℝ) (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) (m : Z)
    (j k : X ⊕ Z) : crHess (soU hx R) w (Sum.inr m, j) k = 0 := by
  simp only [crHess, soU, Sum.elim_inr]
  rw [so_lin_R R m]
  exact so_pd2_clm _ j k w

/-- **HM, (3.37)–(3.38)**, p. 133: at a point with `u(w̄) = w̄`,
`(h^y ∘ u)_ww = (I ⊗ u_wᵀ)h^y_wwu_w + (h^y_x ⊗ I)h^x_ww`. -/
theorem eq_3_37 {hx : (X ⊕ Z → ℝ) → X → ℝ} {hy : (X ⊕ Z → ℝ) → Y → ℝ}
    (hhx : ContDiff ℝ 2 hx) (hhy : ContDiff ℝ 2 hy) (R : Matrix Z Z ℝ) {w : X ⊕ Z → ℝ}
    (hfix : soU hx R w = w) :
    crHess (fun w => hy (soU hx R w)) w =
      ((1 : Matrix Y Y ℝ) ⊗ₖ (crJac (soU hx R) w)ᵀ) * crHess hy w * crJac (soU hx R) w +
        ((crJac hy w).submatrix id Sum.inl ⊗ₖ (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℝ)) *
          crHess hx w := by
  rw [eq_2_34 hhy (so_soU_contDiff hhx R) w, hfix]
  congr 1
  ext ⟨y, j⟩ k
  rw [cr_entry_BI, cr_entry_BI, Fintype.sum_sum_type]
  simp only [eq_3_38_z, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

omit [Fintype X] [Fintype Z] [Fintype E] [DecidableEq E] in
/-- If `F` vanishes identically, its Hessian matrix vanishes. -/
theorem so_crHess_zero {F : (X ⊕ Z → ℝ) → E → ℝ} (hF : ∀ w, F w = 0) (w : X ⊕ Z → ℝ) :
    crHess F w = 0 := by
  have h : F = fun _ => 0 := funext hF
  have h1 : ∀ j : X ⊕ Z, crPd j (fun _ : X ⊕ Z → ℝ => (0 : ℝ)) = fun _ => 0 :=
    fun j => funext fun v => by simp [crPd]
  ext ⟨e, j⟩ k
  simp only [crHess, Matrix.zero_apply]
  rw [h]
  change crPd k (crPd j (fun _ : X ⊕ Z → ℝ => (0 : ℝ))) w = 0
  rw [h1]
  simp [crPd]

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
/-- **HM, (3.39)**, p. 134: the `x'`-rows of `f_ww` are `h^x_ww`. -/
theorem eq_3_39_xprime (hx : (X ⊕ Z → ℝ) → X → ℝ) (hy : (X ⊕ Z → ℝ) → Y → ℝ)
    (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) (i : X) (j k : X ⊕ Z) :
    crHess (soF hx hy R) w (Sum.inl (Sum.inl i), j) k = crHess hx w (i, j) k := rfl

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
/-- **HM, (3.39)**, p. 134: the `y`-rows of `f_ww` are `h^y_ww`. -/
theorem eq_3_39_y (hx : (X ⊕ Z → ℝ) → X → ℝ) (hy : (X ⊕ Z → ℝ) → Y → ℝ)
    (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) (y : Y) (j k : X ⊕ Z) :
    crHess (soF hx hy R) w (Sum.inr (Sum.inr (Sum.inr y)), j) k = crHess hy w (y, j) k := rfl

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
/-- **HM, (3.39)**, p. 134: the `y'`-rows of `f_ww` are `(h^y ∘ u)_ww`. -/
theorem eq_3_39_yprime (hx : (X ⊕ Z → ℝ) → X → ℝ) (hy : (X ⊕ Z → ℝ) → Y → ℝ)
    (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) (y : Y) (j k : X ⊕ Z) :
    crHess (soF hx hy R) w (Sum.inl (Sum.inr (Sum.inr y)), j) k =
      crHess (fun w => hy (soU hx R w)) w (y, j) k := rfl

omit [Fintype Y] [DecidableEq Y] [Fintype X] in
/-- **HM, (3.39)**, p. 134: the `z'`-, `x`- and `z`-rows of `f_ww` are zero
(`f^i_ww = 0` for the linear components). -/
theorem eq_3_39_lin (hx : (X ⊕ Z → ℝ) → X → ℝ) (hy : (X ⊕ Z → ℝ) → Y → ℝ)
    (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) (j k : X ⊕ Z) :
    (∀ m, crHess (soF hx hy R) w (Sum.inl (Sum.inr (Sum.inl m)), j) k = 0) ∧
      (∀ i, crHess (soF hx hy R) w (Sum.inr (Sum.inl i), j) k = 0) ∧
      ∀ m, crHess (soF hx hy R) w (Sum.inr (Sum.inr (Sum.inl m)), j) k = 0 := by
  refine ⟨fun m => ?_, fun i => ?_, fun m => ?_⟩
  · simp only [crHess, soF, Sum.elim_inl, Sum.elim_inr]
    rw [so_lin_R R m]
    exact so_pd2_clm _ j k w
  · exact so_pd2_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Z => ℝ)
      (Sum.inl i)) j k w
  · exact so_pd2_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Z => ℝ)
      (Sum.inr m)) j k w

/-- **HM, (3.34) and (3.40)–(3.42)**, pp. 133–134: if the policy functions solve the
(deterministic, `σ = 0`) equilibrium conditions, `g(f(w)) = 0` for all `w`, and `u(w̄) = w̄`, then
at `w̄`, with `A₁ = (I ⊗ f_wᵀ)g_ssf_w`, `B₁ = g_y ⊗ I`, `B₂ = g_x' ⊗ I`, `B₃ = g_y' ⊗ I`,
`C₁ = I ⊗ C₂ᵀ`, `C₂ = u_w`, `C₃ = h^y_x ⊗ I`:
`−A₁ = B₁h^y_ww + B₃C₁h^y_wwC₂ + (B₂ + B₃C₃)h^x_ww`. -/
theorem eq_3_42 {g : (soState X Z Y → ℝ) → E → ℝ} (hg : ContDiff ℝ 2 g)
    {hx : (X ⊕ Z → ℝ) → X → ℝ} {hy : (X ⊕ Z → ℝ) → Y → ℝ} (hhx : ContDiff ℝ 2 hx)
    (hhy : ContDiff ℝ 2 hy) (R : Matrix Z Z ℝ) (heq : ∀ w, g (soF hx hy R w) = 0)
    {w : X ⊕ Z → ℝ} (hfix : soU hx R w = w) :
    -(((1 : Matrix E E ℝ) ⊗ₖ (crJac (soF hx hy R) w)ᵀ) * crHess g (soF hx hy R w) *
        crJac (soF hx hy R) w) =
      ((crJac g (soF hx hy R w)).submatrix id (fun i => Sum.inr (Sum.inr (Sum.inr i))) ⊗ₖ
          (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℝ)) * crHess hy w +
        ((crJac g (soF hx hy R w)).submatrix id (fun i => Sum.inl (Sum.inr (Sum.inr i))) ⊗ₖ
          (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℝ)) *
          (((1 : Matrix Y Y ℝ) ⊗ₖ (crJac (soU hx R) w)ᵀ) * crHess hy w *
            crJac (soU hx R) w) +
        ((crJac g (soF hx hy R w)).submatrix id (fun i => Sum.inl (Sum.inl i)) ⊗ₖ
          (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℝ) +
          ((crJac g (soF hx hy R w)).submatrix id (fun i => Sum.inl (Sum.inr (Sum.inr i))) ⊗ₖ
            (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℝ)) *
          ((crJac hy w).submatrix id Sum.inl ⊗ₖ (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℝ))) *
          crHess hx w := by
  have h0 := eq_2_34 hg (so_soF_contDiff hhx hhy R) w
  rw [so_crHess_zero heq w] at h0
  rw [← eq_neg_of_add_eq_zero_right h0.symm]
  have hyp := eq_3_37 hhx hhy R hfix
  ext ⟨e, j⟩ k
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_mul, Matrix.add_apply,
    Matrix.mul_assoc _ _ (crHess hx w), cr_entry_BI, cr_entry_BI, cr_entry_BI, cr_entry_BI,
    cr_entry_BI]
  obtain ⟨l1, l2, l3⟩ := eq_3_39_lin hx hy R w j k
  simp only [Fintype.sum_sum_type, eq_3_39_xprime, eq_3_39_y, eq_3_39_yprime, hyp,
    Matrix.add_apply, submatrix_apply, id, mul_add, Finset.sum_add_distrib, l1, l2, l3,
    mul_zero, Finset.sum_const_zero, zero_add]
  ring

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] in
/-- **HM, (3.43)**, p. 134: with (12.21c), the system (3.42)
`B₁h^y_ww + B₃C₁h^y_wwC₂ + Dh^x_ww` (`D = B₂ + B₃C₃`) in vec form is
`[I ⊗ B₁ + C₂ᵀ ⊗ B₃C₁, I ⊗ D][vec h^y_ww; vec h^x_ww]`. -/
theorem eq_3_43 {P Q Qx Wd : Type*} [Fintype Q] [Fintype Qx] [Fintype Wd] [DecidableEq Wd]
    (B1 B3C1 : Matrix P Q ℝ) (D : Matrix P Qx ℝ) (Hy : Matrix Q Wd ℝ) (Hx : Matrix Qx Wd ℝ)
    (C2 : Matrix Wd Wd ℝ) :
    vec (B1 * Hy + B3C1 * Hy * C2 + D * Hx) =
      fromCols ((1 : Matrix Wd Wd ℝ) ⊗ₖ B1 + C2ᵀ ⊗ₖ B3C1) ((1 : Matrix Wd Wd ℝ) ⊗ₖ D) *ᵥ
        Sum.elim (vec Hy) (vec Hx) := by
  rw [fromCols_mulVec_sumElim, add_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec,
    kronecker_mulVec_vec, transpose_one, transpose_transpose, Matrix.mul_one, Matrix.mul_one,
    vec_add, vec_add]

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] in
/-- **HM, (3.44)–(3.45)**, p. 135: (3.42), `−A₁ = B₁h^y_ww + B₃C₁h^y_wwC₂ + Dh^x_ww`, is the
generalised Sylvester equation (Kågström and Poromaa) `AR − LB = C`, `DR − LE = F` (3.44) with
`A = [B₁, D]`, `R = [h^y_ww; h^x_ww]`, `B = −C₂`, `C = −A₁`, `D = [B₃C₁, 0]`, `E = I`, `F = 0`:
the second equation defines `L`. -/
theorem eq_3_45 {P Q Qx Wd : Type*} [Fintype Q] [Fintype Qx] [Fintype Wd] [DecidableEq Wd]
    (B1 B3C1 : Matrix P Q ℝ) (D : Matrix P Qx ℝ) (A1 : Matrix P Wd ℝ) (Hy : Matrix Q Wd ℝ)
    (Hx : Matrix Qx Wd ℝ) (C2 : Matrix Wd Wd ℝ) :
    -A1 = B1 * Hy + B3C1 * Hy * C2 + D * Hx ↔
      ∃ L : Matrix P Wd ℝ, fromCols B1 D * fromRows Hy Hx - L * (-C2) = -A1 ∧
        fromCols B3C1 (0 : Matrix P Qx ℝ) * fromRows Hy Hx - L * (1 : Matrix Wd Wd ℝ) = 0 := by
  simp only [fromCols_mul_fromRows, Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.mul_neg,
    sub_neg_eq_add, sub_eq_zero]
  constructor
  · intro h
    exact ⟨B3C1 * Hy, by rw [h]; abel, rfl⟩
  · rintro ⟨L, h1, h2⟩
    rw [← h1, ← h2]
    abel

omit [DecidableEq X] [DecidableEq Z] [DecidableEq Y] [Fintype E] [DecidableEq E] in
/-- HM, p. 135: the vec system (3.43) has `(n(x) + n(y))n(w)²` equations (rows indexed by
`w × (e × w)`), while `A` in (3.45) is `(n(x) + n(y))n(w)` square. -/
theorem eq_3_43_card :
    Fintype.card ((X ⊕ Z) × ((X ⊕ Y) × (X ⊕ Z))) =
        (Fintype.card X + Fintype.card Y) * (Fintype.card X + Fintype.card Z) ^ 2 ∧
      Fintype.card ((X ⊕ Y) × (X ⊕ Z)) =
        (Fintype.card X + Fintype.card Y) * (Fintype.card X + Fintype.card Z) := by
  constructor
  · simp only [Fintype.card_prod, Fintype.card_sum]
    ring
  · simp only [Fintype.card_prod, Fintype.card_sum]

/-- HM, p. 135: the sizes quoted for Example 1.6.1 (`n(x) = n(z) = 1`, `n(y) = 7`: `32 × 32`
and `16 × 16`) and the Smets–Wouters model (`n(x) = 9`, `n(z) = 6`, `n(y) = 24`: `7425 × 7425`
and `495 × 495`), and the memory factor `225`. -/
theorem eq_3_43_sizes :
    (1 + 7) * (1 + 1) ^ 2 = 32 ∧ (1 + 7) * (1 + 1) = 16 ∧ (9 + 24) * (9 + 6) ^ 2 = 7425 ∧
      (9 + 24) * (9 + 6) = 495 ∧ 7425 ^ 2 = 225 * 495 ^ 2 := by
  norm_num

end HM.PerturbationSolutions
