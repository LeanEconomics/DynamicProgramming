/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Taylor's theorem

HM, §13.3, pp. 749–752.

* **Theorem 13.3.1** (`theorem_13_3_1`): the one-variable Lagrange form
  `f(x̄ + h) = ∑_{i ≤ k} f⁽ⁱ⁾(x̄) hⁱ/i! + f⁽ᵏ⁺¹⁾(ξ) hᵏ⁺¹/(k + 1)!` with `ξ` strictly between `x̄`
  and `x̄ + h`, for `f` of class `Cᵏ⁺¹` on an open set containing the segment.
* **Theorem 13.3.2** (`taylor_line`, `theorem_13_3_2`): the `n`-variable version
  `f(x + h) = ∑_{j ≤ k} Dʲf(x)(h, …, h)/j! + Dᵏ⁺¹f(x + λh)(h, …, h)/(k + 1)!` with `λ ∈ (0, 1)`,
  in any normed space, and on `ℝⁿ` in the book's form with the sums over `i₁, …, iⱼ` of
  `∂ʲf/∂x_{i₁}⋯∂x_{iⱼ} · h_{i₁}⋯h_{iⱼ}` (`taylor_multilinear_expand`).
* (13.5)–(13.6): the Hessian form `D²f(x)(h, h) = hᵀH(x)h` (`eq_13_5`) and the quadratic
  approximation with error `o(‖h‖²)` (`eq_13_6`); (13.7): the linear approximation with error
  `o(‖h‖)` (`eq_13_7`); (13.9)–(13.10): the Jacobian matrix, its entries `∂fⁱ/∂xⱼ` and the linear
  approximation of a map `ℝⁿ → ℝᵐ` (`eq_13_10_entry`, `eq_13_9`).

Departures. Theorem 13.3.1 prints the last term of the polynomial as `f⁽ⁿ⁾(x̄)hᵏ/k!`; it is
`f⁽ᵏ⁾(x̄)hᵏ/k!`. The book's `λ ∈ [0, 1]` is sharpened to `λ ∈ (0, 1)`. Both theorems assume `f` of
class `Cᵏ⁺¹` on an open set containing the closed segment `[x, x + h]`, as the book's setting `U`
open provides. The partial derivative `∂ʲf/∂x_{i₁}⋯∂x_{iⱼ}(x)` is read as the `j`-th Fréchet
derivative applied to the unit vectors `e_{i₁}, …, e_{iⱼ}`.
-/

namespace HM.FunctionApproximation

open Finset Nat Filter Topology Asymptotics

/-- **Theorem 13.3.1** (HM, p. 750): if `f` is `k + 1` times continuously differentiable on an
open set containing the segment from `x̄` to `x̄ + h`, `h ≠ 0`, then for some `ξ` strictly between
`x̄` and `x̄ + h`,
`f(x̄ + h) = ∑_{i=0}^{k} f⁽ⁱ⁾(x̄) hⁱ/i! + f⁽ᵏ⁺¹⁾(ξ) hᵏ⁺¹/(k + 1)!`. -/
theorem theorem_13_3_1 {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {k : ℕ}
    (hf : ContDiffOn ℝ (k + 1) f U) {x h : ℝ} (hh : h ≠ 0) (hseg : Set.uIcc x (x + h) ⊆ U) :
    ∃ ξ ∈ Set.uIoo x (x + h), f (x + h) =
      (∑ i ∈ range (k + 1), iteratedDeriv i f x * h ^ i / i !) +
        iteratedDeriv (k + 1) f ξ * h ^ (k + 1) / (k + 1)! := by
  have hne : x ≠ x + h := by intro e; apply hh; linarith
  obtain ⟨ξ, hξ, hT⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne (hf.mono hseg)
  refine ⟨ξ, hξ, ?_⟩
  rw [taylor_within_apply] at hT
  have hxU : x ∈ U := hseg Set.left_mem_uIcc
  have key : ∑ i ∈ range (k + 1), ((i ! : ℝ)⁻¹ * (x + h - x) ^ i) •
      iteratedDerivWithin i f (Set.uIcc x (x + h)) x =
      ∑ i ∈ range (k + 1), iteratedDeriv i f x * h ^ i / i ! := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hik : i ≤ k + 1 := by simp only [Finset.mem_range] at hi; omega
    have hcd : ContDiffAt ℝ i f x :=
      (hf.contDiffAt (hU.mem_nhds hxU)).of_le (by exact_mod_cast hik)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) hcd Set.left_mem_uIcc,
      smul_eq_mul, add_sub_cancel_left]
    ring
  rw [key, add_sub_cancel_left] at hT
  linarith

/-- The `j`-th derivative of `t ↦ f(x + t h)` on the open set where `x + t h ∈ U` is
`Dʲf(x + t h)(h, …, h)`. -/
theorem taylor_iteratedDeriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) {k : ℕ} (hf : ContDiffOn ℝ k f U) (x h : E)
    {t : ℝ} (ht : x + t • h ∈ U) {j : ℕ} (hj : j ≤ k) :
    iteratedDeriv j (fun s : ℝ => f (x + s • h)) t =
      iteratedFDeriv ℝ j f (x + t • h) (fun _ => h) := by
  set L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight h with hL
  have hLt : ∀ s, L s = s • h := fun s => rfl
  set V : Set E := {z | x + z ∈ U} with hV
  have hVo : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  set g₀ : E → ℝ := fun z => f (x + z) with hg0
  have hg0c : ContDiffOn ℝ k g₀ V :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun z hz => hz)
  have hT : IsOpen (L ⁻¹' V) := hVo.preimage L.continuous
  have htT : t ∈ L ⁻¹' V := by change x + L t ∈ U; rw [hLt]; exact ht
  have hcomp : (fun s : ℝ => f (x + s • h)) = g₀ ∘ L := by funext s; simp [hg0, hLt]
  rw [iteratedDeriv_eq_iteratedFDeriv, hcomp,
    ← iteratedFDerivWithin_of_isOpen j hT htT,
    L.iteratedFDerivWithin_comp_right hg0c hVo.uniqueDiffOn hT.uniqueDiffOn htT
      (by exact_mod_cast hj),
    iteratedFDerivWithin_of_isOpen j hVo htT, hg0, iteratedFDeriv_comp_add_left]
  simp [hLt]

/-- **Theorem 13.3.2** (HM, p. 750), coordinate-free: if `f : E → ℝ` is `k + 1` times continuously
differentiable on an open `U` containing `x + t h` for all `t ∈ [0, 1]`, then for some
`λ ∈ (0, 1)`, `f(x + h) = ∑_{j ≤ k} Dʲf(x)(h, …, h)/j! + Dᵏ⁺¹f(x + λh)(h, …, h)/(k + 1)!`. -/
theorem taylor_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {U : Set E} (hU : IsOpen U) {k : ℕ} (hf : ContDiffOn ℝ (k + 1) f U) (x h : E)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ U) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, f (x + h) =
      (∑ j ∈ range (k + 1), iteratedFDeriv ℝ j f x (fun _ => h) / j !) +
        iteratedFDeriv ℝ (k + 1) f (x + lam • h) (fun _ => h) / (k + 1)! := by
  set g : ℝ → ℝ := fun s => f (x + s • h) with hg
  set T : Set ℝ := {s | x + s • h ∈ U} with hTdef
  have hTo : IsOpen T :=
    hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hgc : ContDiffOn ℝ (k + 1) g T :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn (fun s hs => hs)
  have hseg' : Set.uIcc (0 : ℝ) (0 + 1) ⊆ T := by
    rw [zero_add, Set.uIcc_of_le zero_le_one]; exact fun s hs => hseg s hs
  obtain ⟨lam, hlam, heq⟩ := theorem_13_3_1 hTo hgc one_ne_zero hseg'
  rw [zero_add, Set.uIoo_of_le zero_le_one] at hlam
  refine ⟨lam, hlam, ?_⟩
  have hg1 : g (0 + 1) = f (x + h) := by simp [hg]
  rw [hg1] at heq
  rw [heq]
  have hd : ∀ {s : ℝ} (hs : x + s • h ∈ U) {j : ℕ}, j ≤ k + 1 →
      iteratedDeriv j g s = iteratedFDeriv ℝ j f (x + s • h) (fun _ => h) :=
    fun hs _ hj => taylor_iteratedDeriv_line hU hf x h hs hj
  have h0 : x + (0 : ℝ) • h ∈ U := hseg 0 ⟨le_rfl, zero_le_one⟩
  congr 1
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjk : j ≤ k + 1 := by simp only [Finset.mem_range] at hj; omega
    rw [hd h0 hjk]
    simp
  · rw [hd (hseg lam ⟨hlam.1.le, hlam.2.le⟩) le_rfl]
    simp

/-- HM, p. 750, the multi-index form: on `ℝⁿ`, a `j`-linear map applied to `(h, …, h)` is
`∑_{i₁, …, iⱼ} h_{i₁}⋯h_{iⱼ} · M(e_{i₁}, …, e_{iⱼ})`. -/
theorem taylor_multilinear_expand {n j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => Fin n → ℝ) ℝ) (h : Fin n → ℝ) :
    M (fun _ => h) = ∑ i : Fin j → Fin n, (∏ l, h (i l)) * M (fun l => Pi.single (i l) 1) := by
  have hh : h = ∑ a, h a • (Pi.single a 1 : Fin n → ℝ) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hh]
  rw [M.map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [M.map_smul_univ, smul_eq_mul]

/-- The partial derivative `∂ʲf(x)/∂x_{i₁}⋯∂x_{iⱼ}` of HM p. 750, the `j`-th derivative of `f`
at `x` applied to the unit vectors `e_{i₁}, …, e_{iⱼ}`. -/
noncomputable def taylorPartial {n : ℕ} (f : (Fin n → ℝ) → ℝ) (j : ℕ) (x : Fin n → ℝ)
    (i : Fin j → Fin n) : ℝ :=
  iteratedFDeriv ℝ j f x (fun l => Pi.single (i l) 1)

/-- **Theorem 13.3.2** (HM, p. 750), in the book's form on `ℝⁿ`: for `f` of class `Cᵏ⁺¹` on an
open `X` containing the segment from `x` to `x + h` there is `λ ∈ (0, 1)` with
`f(x + h) = ∑_{j ≤ k} (1/j!) ∑_{i₁…iⱼ} ∂ʲf(x)/∂x_{i₁}⋯∂x_{iⱼ} h_{i₁}⋯h_{iⱼ}`
`+ (1/(k + 1)!) ∑_{i₁…i_{k+1}} ∂ᵏ⁺¹f(x + λh)/∂x_{i₁}⋯∂x_{i_{k+1}} h_{i₁}⋯h_{i_{k+1}}`. -/
theorem theorem_13_3_2 {n : ℕ} {f : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)} (hX : IsOpen X)
    {k : ℕ} (hf : ContDiffOn ℝ (k + 1) f X) (x h : Fin n → ℝ)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ X) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, f (x + h) =
      (∑ j ∈ range (k + 1), (1 / (j ! : ℝ)) *
        ∑ i : Fin j → Fin n, taylorPartial f j x i * ∏ l, h (i l)) +
      (1 / ((k + 1)! : ℝ)) * ∑ i : Fin (k + 1) → Fin n,
        taylorPartial f (k + 1) (x + lam • h) i * ∏ l, h (i l) := by
  obtain ⟨lam, hlam, heq⟩ := taylor_line hX hf x h hseg
  refine ⟨lam, hlam, ?_⟩
  rw [heq, taylor_multilinear_expand]
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [taylor_multilinear_expand, div_eq_mul_one_div, mul_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [taylorPartial, mul_comm]
  · rw [div_eq_mul_one_div, mul_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [taylorPartial, mul_comm]

/-- HM, (13.5), p. 751: with the Hessian `H(x)ᵢⱼ = ∂²f(x)/∂xᵢ∂xⱼ`, the second-order term is the
quadratic form `D²f(x)(h, h) = ∑ᵢ ∑ⱼ hᵢ H(x)ᵢⱼ hⱼ = hᵀH(x)h`. -/
theorem eq_13_5 {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x h : Fin n → ℝ) :
    iteratedFDeriv ℝ 2 f x (fun _ => h) =
      ∑ a, ∑ b, h a * taylorPartial f 2 x ![a, b] * h b := by
  rw [taylor_multilinear_expand, ← Fintype.sum_prod_type',
    ← (piFinTwoEquiv fun _ => Fin n).symm.sum_comp]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have hp : ((piFinTwoEquiv fun _ => Fin n).symm p) = ![p.1, p.2] := by
    funext i; fin_cases i <;> rfl
  rw [hp, taylorPartial, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have : (fun l : Fin 2 => (Pi.single (![p.1, p.2] l) (1 : ℝ) : Fin n → ℝ)) =
      fun l => Pi.single (![p.1, p.2] l) 1 := rfl
  rw [this]
  ring

/-- HM, (13.6), p. 751: the quadratic approximation. If `f` is twice continuously differentiable
on an open set containing `x`, the error
`φ(h) = f(x + h) − f(x) − ∇f(x)ᵀh − ½ D²f(x)(h, h)` is `o(‖h‖²)` as `h → 0`. -/
theorem eq_13_6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : x ∈ U) :
    (fun h => f (x + h) - f x - fderiv ℝ f x h - iteratedFDeriv ℝ 2 f x (fun _ => h) / 2)
      =o[𝓝 0] fun h => ‖h‖ ^ 2 := by
  have hcont : ContinuousAt (iteratedFDeriv ℝ 2 f) x := by
    have h1 : ContinuousOn (iteratedFDerivWithin ℝ 2 f U) U :=
      hf.continuousOn_iteratedFDerivWithin le_rfl hU.uniqueDiffOn
    have h2 : ContinuousOn (iteratedFDeriv ℝ 2 f) U :=
      h1.congr (fun y hy => (iteratedFDerivWithin_of_isOpen 2 hU hy).symm)
    exact h2.continuousAt (hU.mem_nhds hx)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hev := Metric.continuousAt_iff.mp hcont (2 * c) (by positivity)
  obtain ⟨δ', hδ', hδ'c⟩ := hev
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ δ', lt_min hδ hδ', fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ U := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    calc t * ‖h‖ ≤ 1 * ‖h‖ := by gcongr; exact ht.2
      _ < δ := by rw [one_mul]; exact lt_of_lt_of_le hh (min_le_left _ _)
  have hf2 : ContDiffOn ℝ ((1 : ℕ) + 1) f U := by
    rw [Nat.cast_one, one_add_one_eq_two]; exact hf
  obtain ⟨lam, hlam, heq⟩ := taylor_line hU hf2 x h hseg
  have hs : ∑ j ∈ range (1 + 1), iteratedFDeriv ℝ j f x (fun _ => h) / (j ! : ℝ) =
      f x + fderiv ℝ f x h := by
    simp [Finset.sum_range_succ, iteratedFDeriv_one_apply]
  rw [hs] at heq
  have hR : f (x + h) - f x - fderiv ℝ f x h - iteratedFDeriv ℝ 2 f x (fun _ => h) / 2 =
      (iteratedFDeriv ℝ 2 f (x + lam • h) - iteratedFDeriv ℝ 2 f x) (fun _ => h) / 2 := by
    rw [heq, show (iteratedFDeriv ℝ 2 f (x + lam • h) - iteratedFDeriv ℝ 2 f x) (fun _ => h) =
      iteratedFDeriv ℝ 2 f (x + lam • h) (fun _ => h) - iteratedFDeriv ℝ 2 f x (fun _ => h)
      from rfl]
    norm_num
    ring
  have hnn : 0 ≤ ‖h‖ ^ 2 := by positivity
  rw [hR, norm_div, Real.norm_two, Real.norm_of_nonneg hnn]
  have hclose : ‖iteratedFDeriv ℝ 2 f (x + lam • h) - iteratedFDeriv ℝ 2 f x‖ < 2 * c := by
    rw [← dist_eq_norm]
    apply hδ'c
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hlam.1]
    calc lam * ‖h‖ ≤ 1 * ‖h‖ := by gcongr; exact hlam.2.le
      _ < δ' := by rw [one_mul]; exact lt_of_lt_of_le hh (min_le_right _ _)
  have hop := (iteratedFDeriv ℝ 2 f (x + lam • h) - iteratedFDeriv ℝ 2 f x).le_opNorm
    (fun _ => h)
  rw [Fin.prod_const] at hop
  calc ‖(iteratedFDeriv ℝ 2 f (x + lam • h) - iteratedFDeriv ℝ 2 f x) (fun _ => h)‖ / 2
      ≤ ‖iteratedFDeriv ℝ 2 f (x + lam • h) - iteratedFDeriv ℝ 2 f x‖ * ‖h‖ ^ 2 / 2 := by
        gcongr
    _ ≤ 2 * c * ‖h‖ ^ 2 / 2 := by gcongr
    _ = c * ‖h‖ ^ 2 := by ring

/-- HM, (13.7), p. 751: the linear approximation. If `f` is differentiable at `x`, the error
`φ(h) = f(x + h) − f(x) − ∇f(x)ᵀh` is `o(‖h‖)` as `h → 0`. -/
theorem eq_13_7 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    (fun h => f (x + h) - f x - fderiv ℝ f x h) =o[𝓝 0] fun h => h :=
  hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt

/-- The Jacobian matrix of HM (13.10), p. 752: the matrix of the derivative of `f : ℝⁿ → ℝᵐ`. -/
noncomputable def jacobian {n m : ℕ} (f : (Fin n → ℝ) → Fin m → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ f x : (Fin n → ℝ) →ₗ[ℝ] Fin m → ℝ)

/-- HM, (13.10), p. 752: the `(i, j)` entry of the Jacobian is the partial derivative
`∂fⁱ(x)/∂xⱼ`. -/
theorem eq_13_10_entry {n m : ℕ} {f : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin m) (j : Fin n) :
    jacobian f x i j = fderiv ℝ (fun y => f y i) x (Pi.single j 1) := by
  have hc := (hasFDerivAt_apply i (f x)).comp x hf.hasFDerivAt
  have hd : fderiv ℝ (fun y => f y i) x =
      (ContinuousLinearMap.proj i).comp (fderiv ℝ f x) := hc.fderiv
  rw [hd, jacobian, LinearMap.toMatrix'_apply]
  simp

/-- HM, (13.9), p. 751: the linear approximation of a map `f : ℝⁿ → ℝᵐ`,
`f(x + h) ≈ f(x) + J(x)h`, with error `o(‖h‖)`. -/
theorem eq_13_9 {n m : ℕ} {f : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    (fun h => f (x + h) - f x - Matrix.mulVec (jacobian f x) h) =o[𝓝 0] fun h => h := by
  have := hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt
  refine this.congr_left (fun h => ?_)
  rw [jacobian, LinearMap.toMatrix'_mulVec]
  rfl

end HM.FunctionApproximation
