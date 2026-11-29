/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Trust region and the dogleg step

HM, §15.3.2, pp. 827–828 (Dennis and Schnabel 1983, pp. 130ff.). At `xˢ` with `F = f(xˢ)`,
Jacobian `J` and gradient `∇g = JᵀF`, the model is `ĝ(w) = ½(F + Jw)ᵀ(F + Jw)` on the ball
`‖w‖₂ ≤ δ` (`trModel`).

* The Cauchy step: `mu = ‖∇g‖²/(∇gᵀJᵀJ∇g)` minimises `ĝ` along `−∇g` (`cauchy_step_min`), and
  `x^{SD₂} = xˢ − δ∇g/‖∇g‖₂` lies on the boundary (`sd2_on_boundary`).
* The dogleg point `w^{DL} = w^{SD} + λ(w^{NR} − w^{SD})` is on the boundary exactly when `λ`
  solves the printed quadratic (`dogleg_quadratic`); when `w^{SD}` is inside and `w^{NR}` outside,
  it has a root in `[0, 1]` (`dogleg_root_exists`), the only nonnegative one when `w^{SD}` is
  strictly inside (`dogleg_root_unique`).
* Along the dogleg segment `‖w^{SD} + λ(w^{NR} − w^{SD})‖` is nondecreasing in `λ ≥ 0` (a
  Cauchy–Schwarz argument, Dennis–Schnabel Lemma 6.4.2), so the path meets the boundary once
  (`dogleg_norm_monotone`).

Departure: the printed quadratic reads `0 = λˢ + …`; the leading term is `λ²`.
Not formalised: the radius-update heuristics of `hybrd1` (implementation description).
-/

namespace HM.NonlinearEquations

open Matrix

variable {n : ℕ}

/-- Cauchy–Schwarz for the dot product. -/
theorem tr_cauchy_schwarz (a b : Fin n → ℝ) : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

/-- HM, p. 827: the trust-region model `ĝ(w) = ½(F + Jw)ᵀ(F + Jw)`. -/
noncomputable def trModel (J : Matrix (Fin n) (Fin n) ℝ) (F w : Fin n → ℝ) : ℝ :=
  (1 / 2) * ((F + J *ᵥ w) ⬝ᵥ (F + J *ᵥ w))

/-- HM, p. 828: the step `mu = ‖∇g‖₂²/(∇gᵀJᵀJ∇g)`, with `∇g = JᵀF`, minimises the model along the
steepest-descent direction: `ĝ(−mu∇g) ≤ ĝ(−t∇g)` for every `t`. -/
theorem cauchy_step_min (J : Matrix (Fin n) (Fin n) ℝ) (F : Fin n → ℝ)
    (hJg : J *ᵥ (Jᵀ *ᵥ F) ≠ 0) (t : ℝ) :
    trModel J F (-(((Jᵀ *ᵥ F) ⬝ᵥ (Jᵀ *ᵥ F)) /
        ((J *ᵥ (Jᵀ *ᵥ F)) ⬝ᵥ (J *ᵥ (Jᵀ *ᵥ F)))) • (Jᵀ *ᵥ F)) ≤
      trModel J F (-t • (Jᵀ *ᵥ F)) := by
  set gr := Jᵀ *ᵥ F
  set u := J *ᵥ gr
  set G := gr ⬝ᵥ gr
  set H := u ⬝ᵥ u
  have hH : 0 < H := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i)))
    (Ne.symm (fun h0 => hJg (dotProduct_self_eq_zero.1 h0)))
  have hFu : F ⬝ᵥ u = G := by
    simp only [u, G]
    rw [dotProduct_mulVec, show F ᵥ* J = gr from (mulVec_transpose J F).symm]
  have hval : ∀ s : ℝ,
      trModel J F (-s • gr) = (1 / 2) * (F ⬝ᵥ F) - s * G + (1 / 2) * s ^ 2 * H := by
    intro s
    simp only [trModel, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm u F, hFu]
    simp only [u] at *
    ring
  rw [hval, hval]
  have key : (1 / 2) * (F ⬝ᵥ F) - t * G + (1 / 2) * t ^ 2 * H -
      ((1 / 2) * (F ⬝ᵥ F) - G / H * G + (1 / 2) * (G / H) ^ 2 * H) =
      (1 / 2) * H * (t - G / H) ^ 2 := by
    field_simp
    ring
  nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hH.le)
    (sq_nonneg (t - G / H))]

/-- HM, p. 828: `x^{SD₂} − xˢ = −δ∇g/‖∇g‖₂` has Euclidean length `δ` (it lies on the boundary of
`N(xˢ, δ)`), for `∇g ≠ 0` and `δ ≥ 0`. -/
theorem sd2_on_boundary {gr : Fin n → ℝ} (hg : gr ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.sqrt ((-(δ / Real.sqrt (gr ⬝ᵥ gr)) • gr) ⬝ᵥ (-(δ / Real.sqrt (gr ⬝ᵥ gr)) • gr)) = δ := by
  have hG : 0 < gr ⬝ᵥ gr := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (gr i)))
    (Ne.symm (fun h0 => hg (dotProduct_self_eq_zero.1 h0)))
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  set G := gr ⬝ᵥ gr
  set s := Real.sqrt G
  have hs : s ^ 2 = G := Real.sq_sqrt hG.le
  have hs0 : 0 < s := Real.sqrt_pos.2 hG
  have : -(δ / s) * (-(δ / s) * G) = δ ^ 2 := by
    rw [← hs]
    field_simp
  rw [this, Real.sqrt_sq hδ]

/-- HM, p. 828: with `α = (w^{NR} − w^{SD})ᵀ(w^{NR} − w^{SD}) ≠ 0`, the dogleg point
`w^{SD} + λ(w^{NR} − w^{SD})` has squared length `δ²` exactly when
`0 = λ² + λ(2/α)(w^{NR} − w^{SD})ᵀw^{SD} + ((w^{SD})ᵀw^{SD} − δ²)/α` (printed with `λˢ` for
`λ²`). -/
theorem dogleg_quadratic {wSD wNR : Fin n → ℝ} (hα : (wNR - wSD) ⬝ᵥ (wNR - wSD) ≠ 0)
    (δ lam : ℝ) :
    (wSD + lam • (wNR - wSD)) ⬝ᵥ (wSD + lam • (wNR - wSD)) = δ ^ 2 ↔
      0 = lam ^ 2 + lam * (2 / ((wNR - wSD) ⬝ᵥ (wNR - wSD))) * ((wNR - wSD) ⬝ᵥ wSD) +
        (wSD ⬝ᵥ wSD - δ ^ 2) / ((wNR - wSD) ⬝ᵥ (wNR - wSD)) := by
  set d := wNR - wSD
  have hexp : (wSD + lam • d) ⬝ᵥ (wSD + lam • d) =
      wSD ⬝ᵥ wSD + 2 * lam * (d ⬝ᵥ wSD) + lam ^ 2 * (d ⬝ᵥ d) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm wSD d]
    ring
  rw [hexp]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    field_simp at h
    linarith

/-- HM, p. 828: if the steepest-descent point is inside the trust region
(`(w^{SD})ᵀw^{SD} ≤ δ²`) and the Newton point outside (`δ² ≤ (w^{NR})ᵀw^{NR}`), the dogleg
quadratic has a root `λ ∈ [0, 1]`. -/
theorem dogleg_root_exists {wSD wNR : Fin n → ℝ} {δ : ℝ} (hin : wSD ⬝ᵥ wSD ≤ δ ^ 2)
    (hout : δ ^ 2 ≤ wNR ⬝ᵥ wNR) :
    ∃ lam ∈ Set.Icc (0 : ℝ) 1,
      (wSD + lam • (wNR - wSD)) ⬝ᵥ (wSD + lam • (wNR - wSD)) = δ ^ 2 := by
  set p : ℝ → ℝ := fun lam => (wSD + lam • (wNR - wSD)) ⬝ᵥ (wSD + lam • (wNR - wSD))
  have hp : Continuous p := by
    simp only [p, dotProduct]
    fun_prop
  have h0 : p 0 = wSD ⬝ᵥ wSD := by simp [p]
  have h1 : p 1 = wNR ⬝ᵥ wNR := by simp [p]
  obtain ⟨lam, hlam, hval⟩ := intermediate_value_Icc (zero_le_one' ℝ) hp.continuousOn
    (show δ ^ 2 ∈ Set.Icc (p 0) (p 1) by rw [h0, h1]; exact ⟨hin, hout⟩)
  exact ⟨lam, hlam, hval⟩

/-- HM, p. 828: when `w^{SD}` lies strictly inside the trust region, the dogleg quadratic has at
most one nonnegative root ("the positive root"): its constant term is negative. -/
theorem dogleg_root_unique {B C l1 l2 : ℝ} (hC : C < 0) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2)
    (e1 : l1 ^ 2 + l1 * B + C = 0) (e2 : l2 ^ 2 + l2 * B + C = 0) : l1 = l2 := by
  by_contra hne
  have hsum : l1 + l2 + B = 0 := by
    have : (l1 - l2) * (l1 + l2 + B) = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have hprod : l1 * l2 = C := by
    have hB : B = -(l1 + l2) := by linarith
    rw [hB] at e1
    linarith
  nlinarith [mul_nonneg h1 h2]

/-- HM, p. 828 (Dennis and Schnabel 1983, Lemma 6.4.2): with `Jw^{NR} = −F`,
`w^{SD} = −mu∇g`, `∇g = JᵀF` and `mu` the Cauchy step, `(w^{SD})ᵀ(w^{NR} − w^{SD}) ≥ 0`, so the
squared length of `w^{SD} + λ(w^{NR} − w^{SD})` is nondecreasing in `λ ≥ 0`: the dogleg path
leaves the trust region at most once. -/
theorem dogleg_norm_monotone (J : Matrix (Fin n) (Fin n) ℝ) (F wNR : Fin n → ℝ)
    (hNR : J *ᵥ wNR = -F) :
    let gr := Jᵀ *ᵥ F
    let wSD := -((gr ⬝ᵥ gr) / ((J *ᵥ gr) ⬝ᵥ (J *ᵥ gr))) • gr
    0 ≤ wSD ⬝ᵥ (wNR - wSD) ∧
      ∀ l1 l2 : ℝ, 0 ≤ l1 → l1 ≤ l2 →
        (wSD + l1 • (wNR - wSD)) ⬝ᵥ (wSD + l1 • (wNR - wSD)) ≤
          (wSD + l2 • (wNR - wSD)) ⬝ᵥ (wSD + l2 • (wNR - wSD)) := by
  intro gr wSD
  set u := J *ᵥ gr
  set G := gr ⬝ᵥ gr
  set H := u ⬝ᵥ u
  set mu := G / H
  have hG0 : 0 ≤ G := Finset.sum_nonneg (fun i _ => mul_self_nonneg (gr i))
  have hH0 : 0 ≤ H := Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))
  have hFu : F ⬝ᵥ u = G := by
    simp only [u, G]
    rw [dotProduct_mulVec, show F ᵥ* J = gr from (mulVec_transpose J F).symm]
  have hgNR : gr ⬝ᵥ wNR = -(F ⬝ᵥ F) := by
    simp only [gr, mulVec_transpose, ← dotProduct_mulVec, hNR, dotProduct_neg]
  have hcs : G ^ 2 ≤ (F ⬝ᵥ F) * H := by
    rw [← hFu]; exact tr_cauchy_schwarz F u
  have hkey : 0 ≤ wSD ⬝ᵥ (wNR - wSD) := by
    have hexp : wSD ⬝ᵥ (wNR - wSD) = mu * (F ⬝ᵥ F) - mu ^ 2 * G := by
      simp only [wSD, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hgNR]
      simp only [mu, G, H, u]
      ring
    rw [hexp]
    rcases hH0.eq_or_lt with hH | hH
    · simp [mu, ← hH]
    · have hmu : mu * (F ⬝ᵥ F) - mu ^ 2 * G = G / H ^ 2 * ((F ⬝ᵥ F) * H - G ^ 2) := by
        simp only [mu]
        field_simp
      rw [hmu]
      exact mul_nonneg (div_nonneg hG0 (sq_nonneg _)) (by linarith)
  refine ⟨hkey, fun l1 l2 hl1 hl12 => ?_⟩
  set d := wNR - wSD
  have hexp : ∀ l : ℝ, (wSD + l • d) ⬝ᵥ (wSD + l • d) =
      wSD ⬝ᵥ wSD + 2 * l * (wSD ⬝ᵥ d) + l ^ 2 * (d ⬝ᵥ d) := by
    intro l
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm d wSD]
    ring
  rw [hexp, hexp]
  have hdd : 0 ≤ d ⬝ᵥ d := Finset.sum_nonneg (fun i _ => mul_self_nonneg (d i))
  nlinarith [mul_nonneg (sub_nonneg.2 hl12) hkey, mul_nonneg (sub_nonneg.2 hl12) hdd,
    mul_nonneg (mul_nonneg (sub_nonneg.2 hl12) hdd) hl1]

end HM.NonlinearEquations
