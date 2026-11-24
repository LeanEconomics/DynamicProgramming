/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMNonlinearEquations.NewtonSystems
import HMNonlinearEquations.Broyden
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Newton's method for minimisation and the BFGS update

HM, §15.4.3, pp. 835–838, Algorithm 15.4.3.

* Newton's method (15.29): with the quadratic model `f̂(x⁰ + h) = f(x⁰) + ∇fᵀh + ½hᵀHh`
  (`qnModel`), the step `Hh = −∇f` satisfies `f̂(x¹) − f(x⁰) = −½hᵀHh` (`eq_15_29_decrease`),
  which is negative for positive definite `H` and `∇f ≠ 0` (a descent direction), and then `h`
  is the unique minimiser of the model (`eq_15_29_min`). Footnote 19: the iterations are
  Newton–Raphson on `∇f = 0`, so Theorem 15.3.1 gives local quadratic convergence
  (`eq_15_29_converges`).
* Second-order conditions (p. 835, corrected): with `f′(x*) = 0`, `f″ ≥ 0` on a neighbourhood
  is *sufficient* for a local minimum (`second_order_sufficient`), but it is not *necessary*:
  `f(x, y) = (y − x²)²` has a global minimum at `0` while `∂²f/∂x²(0, t) = −4t < 0` for
  every `t > 0` (`second_order_nbhd_not_necessary`).
* BFGS (15.30d) (`bfgsUpdate`): the secant condition `H_{k+1}w_k = z_k` (`bfgs_secant`),
  symmetry (`bfgs_symmetric`), and positive definiteness is preserved when `z_kᵀw_k > 0`
  (`bfgs_posDef`).
* (15.31) (`bfgsInvUpdate`) is the inverse of (15.30d) when `A_k = H_k⁻¹` (`eq_15_31`).

Departures. (1) "The second-order conditions for a local minimum require the Hessian matrix to be
positive semidefinite in a neighborhood of `x*`": the necessary condition is positive
semidefiniteness at `x*`; on a neighbourhood it is sufficient, not necessary (above).
(2) (15.31) prints `(zₖAₖzₖ)` and `(Azₖ)ᵀ` for `zₖᵀAₖzₖ` and `(Aₖzₖ)ᵀ`. (3) Algorithm 15.4.3,
Step 5: "(15.30d) or (15.31) to obtain `A_{k+1}` or `H_{k+1}`, respectively" has the order
reversed: (15.30d) gives `H_{k+1}` and (15.31) gives `A_{k+1}`. (4) "Theorem 9.51" of Dennis and
Schnabel is Theorem 9.5.1. Not formalised: Theorem 15.4.1 (local superlinear convergence of BFGS,
Dennis–Schnabel Theorems 9.1.2 and 9.3.1) and Powell's global convergence theorem, beyond the
text and deferred.
-/

namespace HM.NonlinearEquations

open Filter Topology Matrix

variable {n : ℕ}

/-- HM, p. 835: the quadratic model `f̂(x⁰ + h) = f(x⁰) + ∇f(x⁰)ᵀh + ½hᵀH(x⁰)h`. -/
noncomputable def qnModel (f0 : ℝ) (g : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (h : Fin n → ℝ) : ℝ :=
  f0 + g ⬝ᵥ h + (1 / 2) * (h ⬝ᵥ (H *ᵥ h))

/-- For symmetric `H`, `(Ha)ᵀb = aᵀ(Hb)`. -/
theorem qn_dot_sym {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) (a b : Fin n → ℝ) :
    (H *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (H *ᵥ b) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hH]

/-- HM, p. 835: the Newton step `H(x⁰)h = −∇f(x⁰)` gives `f̂(x¹) − f(x⁰) = −½hᵀH(x⁰)h`. -/
theorem eq_15_29_decrease (f0 : ℝ) {g h : Fin n → ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hN : H *ᵥ h = -g) : qnModel f0 g H h - f0 = -(1 / 2) * (h ⬝ᵥ (H *ᵥ h)) := by
  have hg : g = -(H *ᵥ h) := by rw [hN, neg_neg]
  rw [qnModel, hg, neg_dotProduct, dotProduct_comm (H *ᵥ h) h]
  ring

/-- HM, (15.29), p. 835: for symmetric positive definite `H`, the Newton step `Hh = −∇f` is the
unique minimiser of the quadratic model, and the model decreases strictly unless `∇f = 0`. -/
theorem eq_15_29_min (f0 : ℝ) {g h : Fin n → ℝ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H)
    (hpd : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ (H *ᵥ v)) (hN : H *ᵥ h = -g) :
    (∀ k, k ≠ h → qnModel f0 g H h < qnModel f0 g H k) ∧ (g ≠ 0 → qnModel f0 g H h < f0) := by
  have hg : g = -(H *ᵥ h) := by rw [hN, neg_neg]
  constructor
  · intro k hk
    have hdiff : qnModel f0 g H k - qnModel f0 g H h = (1 / 2) * ((k - h) ⬝ᵥ (H *ᵥ (k - h))) := by
      simp only [qnModel, hg, mulVec_sub, dotProduct_sub, sub_dotProduct, neg_dotProduct]
      rw [qn_dot_sym hH h k, dotProduct_comm (H *ᵥ h) h]
      have hs : k ⬝ᵥ (H *ᵥ h) = h ⬝ᵥ (H *ᵥ k) := by rw [dotProduct_comm, qn_dot_sym hH]
      rw [hs]
      ring
    have := hpd (k - h) (sub_ne_zero.2 hk)
    linarith
  · intro hg0
    have hh : h ≠ 0 := by
      rintro rfl
      rw [mulVec_zero] at hN
      exact hg0 (neg_eq_zero.1 hN.symm)
    have := eq_15_29_decrease f0 hN
    have := hpd h hh
    linarith

/-- HM, (15.29) and footnote 19, p. 835: Newton's method for minimisation is Newton–Raphson on
the first-order conditions `∇f(x) = 0`; with the Hessian `H` Lipschitz on `N(x*, r)` and
`H(x*)` invertible, Theorem 15.3.1 gives local quadratic convergence. -/
theorem eq_15_29_converges {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {grad : E → E} {H : E → E →L[ℝ] E} {xs : E} {r β γ : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hgrad : ∀ x ∈ Metric.ball xs r, HasFDerivAt grad (H x) x) (hfoc : grad xs = 0)
    (hinv : (H xs).IsInvertible) (hβn : ‖(H xs).inverse‖ ≤ β)
    (hL : ∀ x ∈ Metric.ball xs r, ∀ y ∈ Metric.ball xs r, ‖H x - H y‖ ≤ γ * ‖x - y‖) :
    ∃ ε > 0, ∀ x0 ∈ Metric.ball xs ε,
      (∀ s, ‖newtonSeq grad H x0 (s + 1) - xs‖ ≤ β * γ * ‖newtonSeq grad H x0 s - xs‖ ^ 2) ∧
      Tendsto (newtonSeq grad H x0) atTop (𝓝 xs) := by
  obtain ⟨ε, hε, h⟩ := theorem_15_3_1 hr hβ hγ hgrad hfoc hinv hβn hL
  exact ⟨ε, hε, fun x0 hx0 => ⟨(h x0 hx0).2.1, (h x0 hx0).2.2⟩⟩

/-- HM, p. 835, corrected: with `f′(x*) = 0` and `f″ ≥ 0` on a neighbourhood `(x* − r, x* + r)`,
`x*` is a local minimum (positive semidefiniteness on a neighbourhood is sufficient). -/
theorem second_order_sufficient {f f' f'' : ℝ → ℝ} {xs r : ℝ} (hr : 0 < r)
    (hf : ∀ x ∈ Set.Ioo (xs - r) (xs + r), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Ioo (xs - r) (xs + r), HasDerivAt f' (f'' x) x)
    (hpsd : ∀ x ∈ Set.Ioo (xs - r) (xs + r), 0 ≤ f'' x) (hfoc : f' xs = 0) :
    IsLocalMin f xs := by
  set I := Set.Ioo (xs - r) (xs + r)
  have hxs : xs ∈ I := ⟨by linarith, by linarith⟩
  have hmono' : MonotoneOn f' I := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun x hx => (hf' x hx).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]; exact fun x hx => (hf' x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]; intro x hx; rw [(hf' x hx).deriv]; exact hpsd x hx
  refine Filter.mem_of_superset (Ioo_mem_nhds (by linarith : xs - r < xs)
    (by linarith : xs < xs + r)) (fun x hx => ?_)
  rcases le_total xs x with hle | hle
  · -- on `[x*, x]`, `f′ ≥ f′(x*) = 0`
    have hmono : MonotoneOn f (Set.Icc xs x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · exact fun t ht => (hf t ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩).continuousAt
          |>.continuousWithinAt
      · rw [interior_Icc]
        exact fun t ht => (hf t ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        have htI : t ∈ I := ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩
        rw [(hf t htI).deriv, ← hfoc]
        exact hmono' hxs htI ht.1.le
    exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  · -- on `[x, x*]`, `f′ ≤ f′(x*) = 0`
    have hanti : AntitoneOn f (Set.Icc x xs) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · exact fun t ht => (hf t ⟨by linarith [ht.1, hx.1], by linarith [ht.2]⟩).continuousAt
          |>.continuousWithinAt
      · rw [interior_Icc]
        exact fun t ht => (hf t ⟨by linarith [ht.1, hx.1], by linarith [ht.2]⟩).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        have htI : t ∈ I := ⟨by linarith [ht.1, hx.1], by linarith [ht.2]⟩
        rw [(hf t htI).deriv, ← hfoc]
        exact hmono' htI hxs ht.2.le
    exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

/-- HM, p. 835, correction: positive semidefiniteness of the Hessian on a neighbourhood is not
necessary for a minimum. `f(x, y) = (y − x²)²` attains its global minimum `0` at the origin, yet
for every `t > 0` the second derivative of `x ↦ f(x, t)` at `x = 0` is `−4t < 0`, so the Hessian
at `(0, t)` is not positive semidefinite, at points arbitrarily close to the origin. -/
theorem second_order_nbhd_not_necessary :
    (∀ x y : ℝ, (0 - 0 ^ 2 : ℝ) ^ 2 ≤ (y - x ^ 2) ^ 2) ∧
      ∀ t : ℝ, 0 < t →
        HasDerivAt (fun x : ℝ => (t - x ^ 2) ^ 2) 0 0 ∧
        HasDerivAt (fun x : ℝ => -4 * x * (t - x ^ 2)) (-4 * t) 0 ∧
        (∀ x, HasDerivAt (fun x : ℝ => (t - x ^ 2) ^ 2) (-4 * x * (t - x ^ 2)) x) ∧
        -4 * t < 0 := by
  refine ⟨fun x y => by norm_num; positivity, fun t ht => ?_⟩
  have hd : ∀ x, HasDerivAt (fun x : ℝ => (t - x ^ 2) ^ 2) (-4 * x * (t - x ^ 2)) x := by
    intro x
    have := ((hasDerivAt_pow 2 x).const_sub t).pow 2
    convert this using 1
    push_cast
    ring
  refine ⟨by simpa using hd 0, ?_, hd, by linarith⟩
  have h1 := (hasDerivAt_id (0 : ℝ)).const_mul (-4)
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_sub t
  convert h1.mul h2 using 1
  · funext x; simp
  · simp

/-- HM, (15.30d), p. 836: the BFGS update
`H_{k+1} = H_k + z_kz_kᵀ/(z_kᵀw_k) − H_kw_kw_kᵀH_kᵀ/(w_kᵀH_kw_k)`. -/
noncomputable def bfgsUpdate (H : Matrix (Fin n) (Fin n) ℝ) (w z : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  H + (1 / (z ⬝ᵥ w)) • vecMulVec z z - (1 / (w ⬝ᵥ (H *ᵥ w))) • vecMulVec (H *ᵥ w) (H *ᵥ w)

/-- The BFGS update acts by
`H⁺v = Hv + (zᵀv/zᵀw) z − ((Hw)ᵀv/wᵀHw) Hw`. -/
theorem bfgsUpdate_mulVec (H : Matrix (Fin n) (Fin n) ℝ) (w z v : Fin n → ℝ) :
    bfgsUpdate H w z *ᵥ v = H *ᵥ v + ((z ⬝ᵥ v) / (z ⬝ᵥ w)) • z -
      (((H *ᵥ w) ⬝ᵥ v) / (w ⬝ᵥ (H *ᵥ w))) • (H *ᵥ w) := by
  rw [bfgsUpdate, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, broyden_outer_mulVec,
    broyden_outer_mulVec, smul_smul, smul_smul, one_div_mul_eq_div, one_div_mul_eq_div]

/-- HM, (15.30), p. 836: the BFGS update satisfies the secant condition `H_{k+1}w_k = z_k`. -/
theorem bfgs_secant (H : Matrix (Fin n) (Fin n) ℝ) {w z : Fin n → ℝ} (hzw : z ⬝ᵥ w ≠ 0)
    (hwHw : w ⬝ᵥ (H *ᵥ w) ≠ 0) : bfgsUpdate H w z *ᵥ w = z := by
  rw [bfgsUpdate_mulVec, div_self hzw, dotProduct_comm (H *ᵥ w) w, div_self hwHw, one_smul,
    one_smul]
  abel

/-- HM, (15.30d), p. 836: the BFGS update of a symmetric matrix is symmetric. -/
theorem bfgs_symmetric {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) (w z : Fin n → ℝ) :
    (bfgsUpdate H w z)ᵀ = bfgsUpdate H w z := by
  simp only [bfgsUpdate, transpose_sub, transpose_add, transpose_smul, transpose_vecMulVec, hH]

/-- HM, p. 836: the BFGS update preserves positive definiteness: if `H_k` is symmetric positive
definite and `z_kᵀw_k > 0`, then `H_{k+1}` is positive definite. -/
theorem bfgs_posDef {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H)
    (hpd : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ (H *ᵥ v)) {w z : Fin n → ℝ} (hw : w ≠ 0)
    (hzw : 0 < z ⬝ᵥ w) (v : Fin n → ℝ) (hv : v ≠ 0) :
    0 < v ⬝ᵥ (bfgsUpdate H w z *ᵥ v) := by
  have hc : 0 < w ⬝ᵥ (H *ᵥ w) := hpd w hw
  set c := w ⬝ᵥ (H *ᵥ w)
  set b := (H *ᵥ w) ⬝ᵥ v
  set t := b / c
  have hb' : v ⬝ᵥ (H *ᵥ w) = b := by rw [dotProduct_comm]
  have hval : v ⬝ᵥ (bfgsUpdate H w z *ᵥ v) =
      v ⬝ᵥ (H *ᵥ v) - b ^ 2 / c + (z ⬝ᵥ v) ^ 2 / (z ⬝ᵥ w) := by
    rw [bfgsUpdate_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, dotProduct_comm v z, hb']
    ring
  -- `vᵀHv − b²/c = (v − tw)ᵀH(v − tw) ≥ 0`
  have hrest : v ⬝ᵥ (H *ᵥ v) - b ^ 2 / c = (v - t • w) ⬝ᵥ (H *ᵥ (v - t • w)) := by
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    have hwv : w ⬝ᵥ (H *ᵥ v) = b := by rw [← qn_dot_sym hH w v]
    have hcdef : w ⬝ᵥ (H *ᵥ w) = c := rfl
    rw [hb', hwv, hcdef]
    simp only [t]
    field_simp
    ring
  rw [hval, hrest]
  by_cases hvt : v - t • w = 0
  · have hvw : v = t • w := sub_eq_zero.1 hvt
    have ht : t ≠ 0 := by rintro h; rw [h, zero_smul] at hvw; exact hv hvw
    rw [hvt, mulVec_zero, dotProduct_zero, zero_add, hvw, dotProduct_smul, smul_eq_mul]
    have : 0 < (t * (z ⬝ᵥ w)) ^ 2 := by positivity
    positivity
  · have h1 := hpd _ hvt
    have h2 : 0 ≤ (z ⬝ᵥ v) ^ 2 / (z ⬝ᵥ w) := by positivity
    linarith

/-- HM, (15.31), p. 837: the BFGS update of the inverse `A_k = H_k⁻¹`:
`A_{k+1} = A_k + w_kw_kᵀ/(w_kᵀz_k) − (A_kz_k)(A_kz_k)ᵀ/(z_kᵀA_kz_k) + (z_kᵀA_kz_k)u_ku_kᵀ`,
`u_k = w_k/(w_kᵀz_k) − A_kz_k/(z_kᵀA_kz_k)`. -/
noncomputable def bfgsInvUpdate (A : Matrix (Fin n) (Fin n) ℝ) (w z : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A + (1 / (w ⬝ᵥ z)) • vecMulVec w w - (1 / (z ⬝ᵥ (A *ᵥ z))) • vecMulVec (A *ᵥ z) (A *ᵥ z) +
    (z ⬝ᵥ (A *ᵥ z)) • vecMulVec ((1 / (w ⬝ᵥ z)) • w - (1 / (z ⬝ᵥ (A *ᵥ z))) • (A *ᵥ z))
      ((1 / (w ⬝ᵥ z)) • w - (1 / (z ⬝ᵥ (A *ᵥ z))) • (A *ᵥ z))

/-- HM, (15.31), p. 837: if `H_k` is symmetric and invertible with `A_k = H_k⁻¹`, and
`w_kᵀz_k`, `z_kᵀA_kz_k`, `w_kᵀH_kw_k` are nonzero, then (15.31) is the inverse of the BFGS
update (15.30d): `A_{k+1} = H_{k+1}⁻¹`. -/
theorem eq_15_31 {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) (hdet : IsUnit H.det)
    {w z : Fin n → ℝ} (hwz : w ⬝ᵥ z ≠ 0) (hzAz : z ⬝ᵥ (H⁻¹ *ᵥ z) ≠ 0)
    (hwHw : w ⬝ᵥ (H *ᵥ w) ≠ 0) :
    (bfgsUpdate H w z)⁻¹ = bfgsInvUpdate H⁻¹ w z := by
  set A := H⁻¹
  have hA : Aᵀ = A := by simp only [A]; rw [transpose_nonsing_inv, hH]
  have hHA : ∀ v, H *ᵥ (A *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, mul_nonsing_inv H hdet, one_mulVec]
  refine inv_eq_right_inv ?_
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, one_mulVec, ← mulVec_mulVec]
  set a := w ⬝ᵥ z
  set b := z ⬝ᵥ (A *ᵥ z)
  set c := w ⬝ᵥ (H *ᵥ w)
  set s := w ⬝ᵥ v
  set q := z ⬝ᵥ (A *ᵥ v)
  set k := (a + b) * s / a ^ 2 - q / a
  have hAzv : (A *ᵥ z) ⬝ᵥ v = q := by rw [qn_dot_sym hA]
  have hza : z ⬝ᵥ w = a := dotProduct_comm z w
  -- the inverse update acts by `A⁺v = Av + k w − (s/a) Az`
  have hAplus : bfgsInvUpdate A w z *ᵥ v = A *ᵥ v + k • w - (s / a) • (A *ᵥ z) := by
    rw [bfgsInvUpdate, add_mulVec, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
      smul_mulVec, broyden_outer_mulVec, broyden_outer_mulVec, broyden_outer_mulVec, hAzv,
      sub_dotProduct, smul_dotProduct, smul_dotProduct, hAzv, smul_eq_mul, smul_eq_mul]
    have hcoef1 : b * (1 / a * s - 1 / b * q) * (1 / a) + 1 / a * s = k := by
      simp only [k]; field_simp; ring
    have hcoef2 : b * (1 / a * s - 1 / b * q) * (1 / b) + 1 / b * q = s / a := by
      field_simp; ring
    calc A *ᵥ v + (1 / a) • (s • w) - (1 / b) • (q • (A *ᵥ z)) +
          b • ((1 / a * s - 1 / b * q) • ((1 / a) • w - (1 / b) • (A *ᵥ z)))
        = A *ᵥ v + (b * (1 / a * s - 1 / b * q) * (1 / a) + 1 / a * s) • w -
            (b * (1 / a * s - 1 / b * q) * (1 / b) + 1 / b * q) • (A *ᵥ z) := by module
      _ = A *ᵥ v + k • w - (s / a) • (A *ᵥ z) := by rw [hcoef1, hcoef2]
  rw [hAplus, bfgsUpdate_mulVec]
  set u := A *ᵥ v + k • w - (s / a) • (A *ᵥ z)
  have hHu : H *ᵥ u = v + k • (H *ᵥ w) - (s / a) • z := by
    simp only [u, mulVec_add, mulVec_sub, mulVec_smul, hHA]
  have hzu : z ⬝ᵥ u = s := by
    simp only [u, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hza]
    simp only [k]
    field_simp
    ring
  have hHwu : (H *ᵥ w) ⬝ᵥ u = k * c := by
    rw [qn_dot_sym hH, hHu, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    have haw : w ⬝ᵥ z = a := rfl
    rw [haw]
    field_simp
    ring
  rw [hHu, hzu, hHwu, hza, mul_div_assoc, div_self hwHw, mul_one]
  module

end HM.NonlinearEquations
