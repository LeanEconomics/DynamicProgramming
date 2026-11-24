/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMDifferentiationIntegration.GaussQuadrature
import HMFunctionApproximation.Lagrange
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The remainder of Gaussian quadrature

HM, p. 800 (Gauss–Chebyshev) and (14.30), p. 805 (Gauss–Hermite) state remainders of the form
`c · f⁽²ᵐ⁾(ξ)/(2m)!`. Following the proposal (decision 5) we prove the general remainder of an
`m`-point Gaussian rule, through Hermite interpolation on the doubled nodes.

* `gr_hermite_unique`, `gr_hermite_exists`: for distinct nodes there is a polynomial of degree
  `< 2m` with prescribed values and derivatives at the nodes (and only one);
* `gr_monic_iterate`: the `N`-th derivative of a monic polynomial of degree `N` is `N!`;
* `gr_hermite_error`: the Hermite interpolation error
  `f(t) − p(t) = f⁽²ᵐ⁾(ξ)/(2m)! · ∏ᵢ (t − xᵢ)²`, `ξ` in any interval containing `t` and the nodes
  (Rolle once, then the iterated Rolle theorem `lagrange_rolle_iter` of Chapter 13);
* `gr_mean_value`: a mean value theorem for integrals against a nonnegative weight, with values in
  an interval;
* `gr_remainder`: for a Gaussian rule `(w, x)` (Miao's `nqIsGaussRule`) and `f ∈ C²ᵐ`,
  `∫ f ω dμ − ∑ᵢ wᵢ f(xᵢ) = (∫ ∏ᵢ (y − xᵢ)² ω dμ) · f⁽²ᵐ⁾(ξ)/(2m)!` with `ξ` in any interval
  carrying `μ` and containing the nodes.
-/

namespace HM.DifferentiationIntegration

open Polynomial MeasureTheory Finset Nat

/-- A polynomial of degree `< 2m` with double zeros at `m` distinct points vanishes. -/
theorem gr_hermite_unique {m : ℕ} {x : Fin m → ℝ} (hx : Function.Injective x) {p : ℝ[X]}
    (hp : p.degree < ((2 * m : ℕ) : WithBot ℕ)) (h0 : ∀ i, p.eval (x i) = 0)
    (h1 : ∀ i, (derivative p).eval (x i) = 0) : p = 0 := by
  by_contra hne
  have hdvd : ∀ i ∈ (univ : Finset (Fin m)), (X - C (x i)) ^ 2 ∣ p := by
    intro i _
    have h := (one_lt_rootMultiplicity_iff_isRoot hne).mpr ⟨h0 i, h1 i⟩
    exact (pow_dvd_pow _ h).trans (pow_rootMultiplicity_dvd p (x i))
  have hcop : ((univ : Finset (Fin m)) : Set (Fin m)).Pairwise
      (Function.onFun IsCoprime fun i => (X - C (x i)) ^ 2) := by
    intro i _ j _ hij
    exact (pairwise_coprime_X_sub_C hx hij).pow
  have hd := Finset.prod_dvd_of_coprime hcop hdvd
  have hle := natDegree_le_of_dvd hd hne
  rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow 2)] at hle
  simp only [natDegree_pow, natDegree_X_sub_C, sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hle
  have hlt := (natDegree_lt_iff_degree_lt hne).mpr hp
  omega

/-- Hermite interpolation: for distinct nodes `x₁, …, x_m` and any values `aᵢ`, slopes `bᵢ` there
is a polynomial of degree `< 2m` with `p(xᵢ) = aᵢ` and `p′(xᵢ) = bᵢ`. -/
theorem gr_hermite_exists {m : ℕ} {x : Fin m → ℝ} (hx : Function.Injective x) (a b : Fin m → ℝ) :
    ∃ p : ℝ[X], p.degree < ((2 * m : ℕ) : WithBot ℕ) ∧ (∀ i, p.eval (x i) = a i) ∧
      ∀ i, (derivative p).eval (x i) = b i := by
  set V := degreeLT ℝ (2 * m) with hV
  have hfd : FiniteDimensional ℝ V :=
    LinearEquiv.finiteDimensional (degreeLTEquiv ℝ (2 * m)).symm
  let Φ : V →ₗ[ℝ] (Fin m → ℝ) × (Fin m → ℝ) :=
    LinearMap.prod (LinearMap.pi fun i => (leval (x i)).comp V.subtype)
      (LinearMap.pi fun i => (leval (x i)).comp (derivative.comp V.subtype))
  have hΦ : ∀ p : V, Φ p = (fun i => (p : ℝ[X]).eval (x i),
      fun i => (derivative (p : ℝ[X])).eval (x i)) := fun p => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    rw [hΦ, Prod.mk_eq_zero] at hp
    exact Subtype.ext (gr_hermite_unique hx (mem_degreeLT.mp p.2)
      (fun i => congrFun hp.1 i) (fun i => congrFun hp.2 i))
  have hfin : Module.finrank ℝ V = Module.finrank ℝ ((Fin m → ℝ) × (Fin m → ℝ)) := by
    rw [(degreeLTEquiv ℝ (2 * m)).finrank_eq, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
    ring
  obtain ⟨p, hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj (a, b)
  rw [hΦ, Prod.mk.injEq] at hp
  exact ⟨p, mem_degreeLT.mp p.2, fun i => congrFun hp.1 i, fun i => congrFun hp.2 i⟩

/-- The `N`-th derivative of a monic polynomial of degree `N` is the constant `N!`. -/
theorem gr_monic_iterate {q : ℝ[X]} (hq : q.Monic) :
    derivative^[q.natDegree] q = C (q.natDegree ! : ℝ) := by
  have h := natDegree_iterate_derivative q q.natDegree
  have hle : (derivative^[q.natDegree] q).natDegree ≤ 0 := by omega
  rw [eq_C_of_natDegree_le_zero hle, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    hq.coeff_natDegree, nsmul_eq_mul, mul_one]

/-- HM, p. 800 and (14.30), p. 805 (the Hermite interpolation error behind the Gaussian
remainders): if `p` (degree `< 2n + 2`) matches `f` and `f′` at the distinct nodes
`x₀, …, x_n` and `f ∈ C²ⁿ⁺²`, then for every `t` in an interval `U` containing the nodes there is
`ξ ∈ U` with `f(t) − p(t) = f⁽²ⁿ⁺²⁾(ξ)/(2n + 2)! · ∏ᵢ (t − xᵢ)²`. -/
theorem gr_hermite_error {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (2 * n + 2) f)
    {x : Fin (n + 1) → ℝ} (hx : Function.Injective x) {p : ℝ[X]} (hp : p.natDegree < 2 * n + 2)
    (h0 : ∀ i, p.eval (x i) = f (x i)) (h1 : ∀ i, (derivative p).eval (x i) = deriv f (x i))
    {U : Set ℝ} (hU : U.OrdConnected) (hxU : ∀ i, x i ∈ U) {t : ℝ} (ht : t ∈ U) :
    ∃ ξ ∈ U, f t - p.eval t =
      iteratedDeriv (2 * n + 2) f ξ / (2 * n + 2)! * (∏ i, (t - x i)) ^ 2 := by
  classical
  by_cases htn : ∃ i, x i = t
  · obtain ⟨i, hi⟩ := htn
    refine ⟨t, ht, ?_⟩
    rw [← hi, h0 i, sub_self, Finset.prod_eq_zero (mem_univ i) (sub_self _)]
    ring
  push Not at htn
  set ω : ℝ[X] := ∏ i, (X - C (x i)) with hω
  have hωm : ω.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)
  have hωe : ∀ s, ω.eval s = ∏ i, (s - x i) := fun s => by simp [hω, eval_prod]
  have hz : ∀ i, ∏ j, (x i - x j) = 0 := fun i => Finset.prod_eq_zero (mem_univ i) (sub_self _)
  set W : ℝ[X] := ω ^ 2 with hW
  have hWm : W.Monic := hωm.pow 2
  have hWdeg : W.natDegree = 2 * n + 2 := by
    rw [hW, natDegree_pow, hω, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ,
      Fintype.card_fin]
    ring
  have hWt : W.eval t ≠ 0 := by
    rw [hW, eval_pow, hωe]
    exact pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (htn i).symm)
  set K : ℝ := (f t - p.eval t) / W.eval t with hK
  set P : ℝ[X] := p + C K * W with hP
  set F : ℝ → ℝ := fun s => f s - P.eval s with hF
  have hPs : ContDiff ℝ (2 * n + 2) (fun s => P.eval s) := by
    exact_mod_cast HM.FunctionApproximation.lagrange_contDiff_eval P (2 * n + 2)
  have hFc : ContDiff ℝ (2 * n + 2) F := hf.sub hPs
  -- zeros of `F`
  have hFx : ∀ i, F (x i) = 0 := by
    intro i
    simp only [hF, hP, eval_add, eval_mul, eval_C, hW, eval_pow, hωe,
      hz i, h0 i]
    ring
  have hFt : F t = 0 := by
    simp only [hF, hP, eval_add, eval_mul, eval_C, hK]
    field_simp
    ring
  have hdF : ∀ s, deriv F s = deriv f s - (derivative P).eval s := by
    intro s
    rw [hF, deriv_fun_sub (hf.differentiable (by norm_num) s) (P.differentiable s),
      Polynomial.deriv]
  have hdFx : ∀ i, deriv F (x i) = 0 := by
    intro i
    rw [hdF, hP, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, hW,
      derivative_pow]
    simp only [eval_add, eval_mul, eval_C, eval_pow, hωe,
      hz i, h1 i]
    ring
  -- the points `Z = {x₀, …, x_n, t}` in increasing order
  set Z : Finset ℝ := insert t (univ.image x) with hZ
  have hZc : Z.card = n + 2 := by
    rw [hZ, card_insert_of_notMem (by simpa using fun i => htn i),
      card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  set z := Z.orderEmbOfFin hZc with hz
  have hzZ : ∀ k, z k ∈ Z := fun k => orderEmbOfFin_mem Z hZc k
  have hZz : ∀ v ∈ Z, ∃ k, z k = v := by
    intro v hv
    have : v ∈ Set.range z := by rw [hz, range_orderEmbOfFin]; exact hv
    exact this
  have hFz : ∀ k, F (z k) = 0 := by
    intro k
    rcases mem_insert.mp (hzZ k) with h | h
    · rw [h]; exact hFt
    · obtain ⟨i, -, hi⟩ := mem_image.mp h; rw [← hi]; exact hFx i
  -- Rolle on each gap
  have hrolle : ∀ k : Fin (n + 1), ∃ η ∈ Set.Ioo (z k.castSucc) (z k.succ), deriv F η = 0 := by
    intro k
    exact exists_deriv_eq_zero (z.strictMono Fin.castSucc_lt_succ)
      hFc.continuous.continuousOn (by rw [hFz, hFz])
  choose η hη hηF using hrolle
  have hηinj : Function.Injective η := by
    intro k l hkl
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : z k.succ ≤ z l.castSucc := z.monotone (by
        rw [Fin.le_iff_val_le_val]; simp; omega)
      linarith [(hη k).2, (hη l).1]
    · have : z l.succ ≤ z k.castSucc := z.monotone (by
        rw [Fin.le_iff_val_le_val]; simp; omega)
      linarith [(hη l).2, (hη k).1]
  have hdisj : Disjoint (univ.image x) (univ.image η) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    obtain ⟨k, -, hk⟩ := mem_image.mp hv'
    obtain ⟨j, hj⟩ := hZz (x i) (mem_insert_of_mem (mem_image_of_mem x (mem_univ i)))
    have h1 := (hη k).1
    have h2 := (hη k).2
    rw [hk, ← hj] at h1 h2
    have a1 := z.lt_iff_lt.mp h1
    have a2 := z.lt_iff_lt.mp h2
    rw [Fin.lt_def] at a1 a2
    simp at a1 a2
    omega
  set Y : Finset ℝ := univ.image x ∪ univ.image η with hY
  have hYc : Y.card = 2 * n + 2 := by
    rw [hY, card_union_of_disjoint hdisj, card_image_of_injective _ hx,
      card_image_of_injective _ hηinj, Finset.card_univ, Fintype.card_fin]
    ring
  set y := Y.orderEmbOfFin hYc with hy
  have hdFy : ∀ j, deriv F (y j) = 0 := by
    intro j
    rcases mem_union.mp (orderEmbOfFin_mem Y hYc j) with h | h
    · obtain ⟨i, -, hi⟩ := mem_image.mp h; rw [← hi]; exact hdFx i
    · obtain ⟨k, -, hk⟩ := mem_image.mp h; rw [← hk]; exact hηF k
  have hdFc : ContDiff ℝ (2 * n + 1) (deriv F) := by
    have : ContDiff ℝ ((2 * n + 1 : ℕ) + 1) F := by exact_mod_cast hFc
    exact (contDiff_succ_iff_deriv.mp this).2.2
  obtain ⟨ξ, hξ, hξ0⟩ := HM.FunctionApproximation.lagrange_rolle_iter (2 * n)
    (G := deriv F) hdFc y y.strictMono hdFy
  rw [← iteratedDeriv_succ'] at hξ0
  -- `ξ` lies in `U`
  have hZb : ∀ v ∈ Z, z 0 ≤ v ∧ v ≤ z (Fin.last (n + 1)) := by
    intro v hv
    obtain ⟨k, rfl⟩ := hZz v hv
    exact ⟨z.monotone (Fin.zero_le k), z.monotone (Fin.le_last k)⟩
  have hYb : ∀ v ∈ Y, z 0 ≤ v ∧ v ≤ z (Fin.last (n + 1)) := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact hZb v (mem_insert_of_mem h)
    · obtain ⟨k, -, rfl⟩ := mem_image.mp h
      have a := hZb _ (hzZ k.castSucc)
      have b := hZb _ (hzZ k.succ)
      exact ⟨a.1.trans (hη k).1.le, (hη k).2.le.trans b.2⟩
  have hZU : ∀ v ∈ Z, v ∈ U := by
    intro v hv
    rcases mem_insert.mp hv with h | h
    · rw [h]; exact ht
    · obtain ⟨i, -, rfl⟩ := mem_image.mp h; exact hxU i
  have hξU : ξ ∈ U := by
    have a := hYb _ (orderEmbOfFin_mem Y hYc 0)
    have b := hYb _ (orderEmbOfFin_mem Y hYc (Fin.last _))
    exact hU.out (hZU _ (hzZ 0)) (hZU _ (hzZ _)) ⟨a.1.trans hξ.1.le, hξ.2.le.trans b.2⟩
  refine ⟨ξ, hξU, ?_⟩
  -- the `(2n + 2)`-th derivative of `F`
  have hiter : iteratedDeriv (2 * n + 2) F ξ =
      iteratedDeriv (2 * n + 2) f ξ - K * (2 * n + 2)! := by
    have hPc : ContDiffAt ℝ (2 * n + 2) (fun s => P.eval s) ξ := hPs.contDiffAt
    have e := iteratedDeriv_sub (hf.contDiffAt (x := ξ)) hPc
    have hFe : F = f - fun s => P.eval s := rfl
    have hW' : derivative^[2 * n + 2] W = C ((2 * n + 2)! : ℝ) := by
      rw [← hWdeg]; exact gr_monic_iterate hWm
    rw [hFe, e, HM.FunctionApproximation.lagrange_iteratedDeriv_eval]
    beta_reduce
    rw [hP, iterate_map_add, iterate_derivative_C_mul, iterate_derivative_eq_zero hp, zero_add,
      hW']
    simp
  rw [hiter] at hξ0
  have hKv : K = iteratedDeriv (2 * n + 2) f ξ / (2 * n + 2)! := by
    have : ((2 * n + 2)! : ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  have e2 : f t - p.eval t = K * W.eval t := by rw [hK]; field_simp
  rw [e2, hKv, hW, eval_pow, hωe]

/-- A mean value theorem for integrals: if `F = r_y · V` pointwise on a set `U` carrying `μ`, with
`V ≥ 0` on `U`, `∫ V dμ > 0` and every `r_y` in an interval `R`, then `∫ F dμ / ∫ V dμ ∈ R`. -/
theorem gr_mean_value {μ : Measure ℝ} {U R : Set ℝ} (hR : R.OrdConnected) {F V : ℝ → ℝ}
    (hF : Integrable F μ) (hV : Integrable V μ) (hU : ∀ᵐ y ∂μ, y ∈ U)
    (hV0 : ∀ y ∈ U, 0 ≤ V y) (hVpos : 0 < ∫ y, V y ∂μ)
    (hFV : ∀ y ∈ U, ∃ r ∈ R, F y = r * V y) :
    (∫ y, F y ∂μ) / (∫ y, V y ∂μ) ∈ R := by
  set A := (∫ y, F y ∂μ) / (∫ y, V y ∂μ) with hA
  have hAV : A * ∫ y, V y ∂μ = ∫ y, F y ∂μ := by rw [hA]; field_simp
  have hVz : ¬ (V =ᵐ[μ] 0) := by
    intro h
    rw [integral_eq_zero_of_ae h] at hVpos
    exact lt_irrefl 0 hVpos
  have lower : ∃ r ∈ R, r ≤ A := by
    by_contra hc
    push Not at hc
    have hH0 : 0 ≤ᵐ[μ] fun y => F y - A * V y := by
      filter_upwards [hU] with y hy
      obtain ⟨r, hr, e⟩ := hFV y hy
      rw [e]
      exact mul_nonneg (sub_nonneg.mpr (hc r hr).le) (hV0 y hy) |>.trans_eq (by ring)
    have hHi : Integrable (fun y => F y - A * V y) μ := hF.sub (hV.const_mul A)
    have hint : ∫ y, (F y - A * V y) ∂μ = 0 := by
      rw [integral_sub hF (hV.const_mul A), integral_const_mul, hAV, sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg_ae hH0 hHi).mp hint
    refine hVz ?_
    filter_upwards [hU, hae] with y hy hz
    obtain ⟨r, hr, e⟩ := hFV y hy
    have : (r - A) * V y = 0 := by
      have : F y - A * V y = 0 := hz
      rw [e] at this; linarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (hc r hr).ne')
  have upper : ∃ r ∈ R, A ≤ r := by
    by_contra hc
    push Not at hc
    have hH0 : 0 ≤ᵐ[μ] fun y => A * V y - F y := by
      filter_upwards [hU] with y hy
      obtain ⟨r, hr, e⟩ := hFV y hy
      rw [e]
      exact mul_nonneg (sub_nonneg.mpr (hc r hr).le) (hV0 y hy) |>.trans_eq (by ring)
    have hHi : Integrable (fun y => A * V y - F y) μ := (hV.const_mul A).sub hF
    have hint : ∫ y, (A * V y - F y) ∂μ = 0 := by
      rw [integral_sub (hV.const_mul A) hF, integral_const_mul, hAV, sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg_ae hH0 hHi).mp hint
    refine hVz ?_
    filter_upwards [hU, hae] with y hy hz
    obtain ⟨r, hr, e⟩ := hFV y hy
    have : (A - r) * V y = 0 := by
      have : A * V y - F y = 0 := hz
      rw [e] at this; linarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (hc r hr).ne')
  obtain ⟨r₁, h₁, hr₁⟩ := lower
  obtain ⟨r₂, h₂, hr₂⟩ := upper
  exact hR.out h₁ h₂ ⟨hr₁, hr₂⟩

/-- HM, p. 800 and (14.30), p. 805 (the remainder of Gaussian quadrature, in general): let
`(w, x)` be an `(n + 1)`-point Gaussian rule for `ω dμ` with distinct nodes, `ω ≥ 0`, the moment
functional positive, `μ` carried by an interval `U` containing the nodes, and `f ∈ C²ⁿ⁺²` with
`f ω` integrable. Then for some `ξ ∈ U`
`∫ f ω dμ − ∑ᵢ wᵢ f(xᵢ) = (∫ ∏ᵢ (y − xᵢ)² ω dμ) · f⁽²ⁿ⁺²⁾(ξ)/(2n + 2)!`. -/
theorem gr_remainder {μ : Measure ℝ} {ω : ℝ → ℝ}
    (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ) (hω : ∀ y, 0 ≤ ω y)
    (hpos : gqPositive μ ω) {n : ℕ} {w x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (hG : Miao.NumericalMethods.nqIsGaussRule μ ω w x) {U : Set ℝ} (hU : U.OrdConnected)
    (hxU : ∀ i, x i ∈ U) (hμU : ∀ᵐ y ∂μ, y ∈ U) {f : ℝ → ℝ} (hf : ContDiff ℝ (2 * n + 2) f)
    (hfi : Integrable (fun y => f y * ω y) μ) :
    ∃ ξ ∈ U, ∫ y, f y * ω y ∂μ - ∑ i, w i * f (x i) =
      (∫ y, (∏ i, (y - x i)) ^ 2 * ω y ∂μ) * iteratedDeriv (2 * n + 2) f ξ / (2 * n + 2)! := by
  classical
  obtain ⟨p, hpd, hp0, hp1⟩ := gr_hermite_exists hx (fun i => f (x i)) (fun i => deriv f (x i))
  have hpn : p.natDegree < 2 * n + 2 := by
    by_cases hp : p = 0
    · rw [hp, natDegree_zero]; omega
    · have := (natDegree_lt_iff_degree_lt hp).mpr hpd; omega
  have hex := Miao.NumericalMethods.nq_gauss_exact hG (p := p) (by omega)
  rw [Miao.NumericalMethods.nqQuad] at hex
  have hsum : ∑ i, w i * f (x i) = ∫ y, p.eval y * ω y ∂μ := by
    rw [hex]; exact Finset.sum_congr rfl fun i _ => by rw [hp0]
  set ωp : ℝ[X] := ∏ i, (X - C (x i)) with hωp
  have hωe : ∀ s, (ωp ^ 2).eval s = (∏ i, (s - x i)) ^ 2 := fun s => by
    simp [hωp, eval_prod]
  have hWi : Integrable (fun y => (∏ i, (y - x i)) ^ 2 * ω y) μ := by
    have := gq_integrable hI (ωp ^ 2)
    simp_rw [hωe] at this
    exact this
  have hK0 : 0 < ∫ y, (∏ i, (y - x i)) ^ 2 * ω y ∂μ := by
    have hne : ωp ^ 2 ≠ 0 :=
      pow_ne_zero 2 (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)).ne_zero
    have := hpos _ hne fun y => by rw [hωe]; positivity
    simp_rw [hωe] at this
    exact this
  set N : ℝ := ((2 * n + 2)! : ℝ) with hN
  have hN0 : 0 < N := by positivity
  set R := iteratedDeriv (2 * n + 2) f '' U with hR
  have hRc : R.OrdConnected := by
    rw [← isPreconnected_iff_ordConnected]
    exact hU.isPreconnected.image _ (hf.continuous_iteratedDeriv _ le_rfl).continuousOn
  have hFi : Integrable (fun y => (f y - p.eval y) * ω y) μ := by
    have := hfi.sub (gq_integrable hI p)
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply]; ring
  have hVi : Integrable (fun y => (∏ i, (y - x i)) ^ 2 * ω y / N) μ := hWi.div_const N
  have hmv := gr_mean_value hRc hFi hVi hμU
    (fun y _ => div_nonneg (mul_nonneg (by positivity) (hω y)) hN0.le)
    (by rw [integral_div]; exact div_pos hK0 hN0)
    (fun y hy => by
      obtain ⟨ξ, hξ, e⟩ := gr_hermite_error hf hx hpn hp0 hp1 hU hxU hy
      refine ⟨iteratedDeriv (2 * n + 2) f ξ, ⟨ξ, hξ, rfl⟩, ?_⟩
      rw [e, hN]; ring)
  obtain ⟨ξ, hξU, hξ⟩ := hmv
  refine ⟨ξ, hξU, ?_⟩
  rw [hξ, integral_div, hsum, ← integral_sub hfi (gq_integrable hI p)]
  have e : ∫ y, (f y * ω y - p.eval y * ω y) ∂μ = ∫ y, (f y - p.eval y) * ω y ∂μ := by
    congr 1; funext y; ring
  rw [e]
  field_simp

end HM.DifferentiationIntegration
