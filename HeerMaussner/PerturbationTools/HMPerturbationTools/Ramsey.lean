/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Perturbation of the deterministic Ramsey model

HM, §2.3.2, pp. 82–88. The equilibrium conditions (2.3)
`g¹ = K_{t+1} − f(K_t) + C_t = 0`, `g² = u'(C_t) − βu'(C_{t+1})f'(K_{t+1}) = 0`, the stationary
solution (2.4) `K = f(K) − C`, `1 = βf'(K)`, and the two ways of solving the model near it.

**The saddle path via the Jacobian.**
* The partial derivatives of `g¹`, `g²` at `(K, C, K, C)` (`eq_2_6_partials`), and the Jacobian
  (2.6) `J = −(D_{t+1}g)⁻¹D_tg = [[1/β, −1], [−u'f''/u'', 1 + βu'f''/u'']]` (`eq_2_6`).
* `det J = 1/β`, `tr J = Δ = 1 + 1/β + βu'f''/u''` (`ramsey_det`, `ramsey_trace`), the
  characteristic polynomial `λ² − Δλ + 1/β` (`ramsey_charpoly`); with `u' > 0`, `u'' < 0`,
  `f'' < 0`: `Δ > 1 + 1/β` (`ramsey_delta_gt`).
* Figure 2.1: `φ(λ) = λ + (1/β)/λ = Δ` iff `λ` is an eigenvalue (`ramsey_phi_iff`); `φ` has its
  minimum at `λ_min = 1/√β > 1` (`ramsey_phi_min`, `ramsey_lammin_gt_one`), `φ(1) = 1 + 1/β`;
  hence the eigenvalues are real with `0 < λ₁ < 1 < λ₂` (`ramsey_eigenvalues`), and every root
  of the characteristic polynomial is `λ₁` or `λ₂` (`ramsey_root_cases`).
* Eigenvectors `(1, 1/β − λ)` (`ramsey_eigenvector`) and the explicit Schur factorisation
  `J = TST⁻¹`, `S = [[λ₁, −1], [0, λ₂]]` (`ramsey_schur`).
* (2.7)–(2.9) for any `2 × 2` Schur factorisation: `y_{t+1} = Sy_t` (`eq_2_7`),
  `y_{2t} = λ₂ᵗy_{20}` diverges unless `y_{20} = 0` (`schur_unstable_diverges`); on the stable
  eigenspace (2.8a), the consumption rule (2.9a) and the savings rule (2.9b) (`eq_2_8a`,
  `eq_2_9a`, `eq_2_9b`); for the Ramsey model `C_t − C = (1/β − λ₁)(K_t − K)`
  (`ramsey_policy_linear`).

**The implicit function theorem route.**
* Differentiating the two identities `h(K) − f(K) + g(K) = 0`,
  `u'(g(K)) − βu'(g(h(K)))f'(h(K)) = 0` at `K` gives the first-order system of Problem 2.2
  (`ramsey_first_order_system`), hence the quadratic (2.11) in `h'(K)` (`eq_2_11`); its roots are
  the eigenvalues (Vieta), and `h'(K) = λ₁` exactly when `h'(K) < 1` (`eq_2_11_stable_root`).

**Corrections.** The text (p. 87) says the IFT policy "coincides with equation (2.9a)" and
speaks of "the approximate savings function (2.9a)"; `h'(K) = λ₁` is the savings rule (2.9b).
The quadratic (2.11) has two roots; the text's "the solution is, thus, `h'(K) = λ₁`" needs the
selection of the stable root (`eq_2_11_stable_root`).
-/

namespace HM.PerturbationTools

open Matrix Filter Topology

/-- HM, (2.6), p. 83: the Jacobian of the Ramsey model at the stationary solution,
`J = [[1/β, −1], [−u'f''/u'', 1 + βu'f''/u'']]`, with `u1 = u'(C)`, `u2 = u''(C)`,
`f2 = f''(K)`. -/
noncomputable def ramseyJac (β u1 u2 f2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / β, -1; -(u1 * f2 / u2), 1 + β * u1 * f2 / u2]

/-- HM, p. 84: `Δ = 1 + 1/β + βu'f''/u''`, the trace of `J`. -/
noncomputable def ramseyDelta (β u1 u2 f2 : ℝ) : ℝ := 1 + 1 / β + β * u1 * f2 / u2

/-- HM, (2.6), p. 83: the matrix of partial derivatives of `(g¹, g²)` with respect to
`(K_{t+1}, C_{t+1})` at the stationary point, `[[1, 0], [−βu'f'', −u'']]`. -/
def ramseyDnext (β u1 u2 f2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -(β * u1 * f2), -u2]

/-- HM, (2.6), p. 83: the matrix of partial derivatives of `(g¹, g²)` with respect to
`(K_t, C_t)` at the stationary point, `[[−1/β, 1], [0, u'']]`. -/
noncomputable def ramseyDnow (β u2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-(1 / β), 1; 0, u2]

/-- HM, (2.3) and (2.6), p. 83: the partial derivatives of
`g¹ = K_{t+1} − f(K_t) + C_t` and `g² = u'(C_t) − βu'(C_{t+1})f'(K_{t+1})` at `(K, C, K, C)`
with `βf'(K) = 1`: `g¹_{K_{t+1}} = 1`, `g¹_{C_{t+1}} = 0`, `g¹_{K_t} = −1/β`, `g¹_{C_t} = 1`,
`g²_{K_{t+1}} = −βu'f''`, `g²_{C_{t+1}} = −u''`, `g²_{K_t} = 0`, `g²_{C_t} = u''` (the entries of
`ramseyDnext` and `ramseyDnow`). Here `fp = f'`, `up = u'`. -/
theorem eq_2_6_partials {f fp up : ℝ → ℝ} {β K C f2 u2 : ℝ} (hβ : β * fp K = 1)
    (hf : HasDerivAt f (fp K) K) (hfp : HasDerivAt fp f2 K) (hup : HasDerivAt up u2 C) :
    HasDerivAt (fun k' => k' - f K + C) 1 K ∧ HasDerivAt (fun _ : ℝ => K - f K + C) 0 C ∧
    HasDerivAt (fun k => K - f k + C) (-(1 / β)) K ∧ HasDerivAt (fun c => K - f K + c) 1 C ∧
    HasDerivAt (fun k' => up C - β * up C * fp k') (-(β * up C * f2)) K ∧
    HasDerivAt (fun c' => up C - β * up c' * fp K) (-u2) C ∧
    HasDerivAt (fun _ : ℝ => up C - β * up C * fp K) 0 K ∧
    HasDerivAt (fun c => up c - β * up C * fp K) u2 C := by
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ
  have hfpK : fp K = 1 / β := by field_simp; linarith
  refine ⟨?_, hasDerivAt_const _ _, ?_, ?_, ?_, ?_, hasDerivAt_const _ _, ?_⟩
  · exact HasDerivAt.congr_deriv (HasDerivAt.fun_add (HasDerivAt.fun_sub (hasDerivAt_id' K)
      (hasDerivAt_const K (f K))) (hasDerivAt_const K C)) (by ring)
  · exact HasDerivAt.congr_deriv (HasDerivAt.fun_add (HasDerivAt.fun_sub (hasDerivAt_const K K)
      hf) (hasDerivAt_const K C)) (by rw [hfpK]; ring)
  · exact HasDerivAt.congr_deriv (HasDerivAt.fun_add (hasDerivAt_const C (K - f K))
      (hasDerivAt_id' C)) (by ring)
  · exact HasDerivAt.congr_deriv (HasDerivAt.fun_sub (hasDerivAt_const K (up C))
      (HasDerivAt.const_mul (β * up C) hfp)) (by ring)
  · exact HasDerivAt.congr_deriv (HasDerivAt.fun_sub (hasDerivAt_const C (up C))
      (HasDerivAt.mul_const (HasDerivAt.const_mul β hup) (fp K))) (by
        rw [mul_comm β u2, mul_assoc, hβ]; ring)
  · exact HasDerivAt.congr_deriv (HasDerivAt.fun_sub hup
      (hasDerivAt_const C (β * up C * fp K))) (by ring)

/-- **HM, (2.6)**, p. 83: `J = −(D_{t+1}g)⁻¹(D_tg)` equals the printed matrix
`[[1/β, −1], [−u'f''/u'', 1 + βu'f''/u'']]` (for `β ≠ 0`, `u'' ≠ 0`). -/
theorem eq_2_6 {β u1 u2 f2 : ℝ} (hβ : β ≠ 0) (hu2 : u2 ≠ 0) :
    ramseyJac β u1 u2 f2 = -((ramseyDnext β u1 u2 f2)⁻¹ * ramseyDnow β u2) := by
  have hdet : IsUnit (ramseyDnext β u1 u2 f2).det := by
    rw [isUnit_iff_ne_zero, ramseyDnext, det_fin_two_of]
    simpa using hu2
  have hmul : ramseyDnext β u1 u2 f2 * ramseyJac β u1 u2 f2 = -ramseyDnow β u2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ramseyDnext, ramseyJac, ramseyDnow, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  rw [← Matrix.mul_neg, ← hmul, Matrix.nonsing_inv_mul_cancel_left _ _ hdet]

/-- HM, p. 84: `det J = 1/β = λ₁λ₂`. -/
theorem ramsey_det {β u1 u2 f2 : ℝ} (hβ : β ≠ 0) (hu2 : u2 ≠ 0) :
    (ramseyJac β u1 u2 f2).det = 1 / β := by
  rw [ramseyJac, det_fin_two_of]
  field_simp
  ring

/-- HM, p. 84: `tr J = Δ = 1 + 1/β + βu'f''/u'' = λ₁ + λ₂`. -/
theorem ramsey_trace (β u1 u2 f2 : ℝ) :
    (ramseyJac β u1 u2 f2).trace = ramseyDelta β u1 u2 f2 := by
  rw [ramseyJac, trace_fin_two_of, ramseyDelta]
  ring

/-- HM, p. 84 (via (12.29)): the characteristic polynomial of `J` is `λ² − Δλ + 1/β`. -/
theorem ramsey_charpoly {β u1 u2 f2 : ℝ} (hβ : β ≠ 0) (hu2 : u2 ≠ 0) (lam : ℝ) :
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - ramseyJac β u1 u2 f2).det =
      lam ^ 2 - ramseyDelta β u1 u2 f2 * lam + 1 / β := by
  rw [ramseyJac, ramseyDelta, det_fin_two]
  simp
  field_simp
  ring

/-- HM, p. 84: with `β > 0`, `u' > 0`, `u'' < 0` and `f'' < 0`, `βu'f''/u'' > 0`, so
`Δ > 1 + 1/β = φ(1)`. -/
theorem ramsey_delta_gt {β u1 u2 f2 : ℝ} (hβ : 0 < β) (hu1 : 0 < u1) (hu2 : u2 < 0)
    (hf2 : f2 < 0) : 1 + 1 / β < ramseyDelta β u1 u2 f2 := by
  have : 0 < β * u1 * f2 / u2 := div_pos_of_neg_of_neg (by nlinarith [mul_pos hβ hu1]) hu2
  rw [ramseyDelta]
  linarith

/-- HM, p. 84: `φ(λ) = λ + (1/β)/λ`. -/
noncomputable def ramseyPhi (β lam : ℝ) : ℝ := lam + 1 / β / lam

/-- HM, p. 84: for `λ ≠ 0`, `φ(λ) = Δ` iff `λ² − Δλ + 1/β = 0`, i.e. iff `λ` is an eigenvalue
of `J` (the intersections in Figure 2.1). -/
theorem ramsey_phi_iff {β D lam : ℝ} (hlam : lam ≠ 0) :
    ramseyPhi β lam = D ↔ lam ^ 2 - D * lam + 1 / β = 0 := by
  rw [ramseyPhi]
  constructor
  · intro h
    rw [← h]
    field_simp
    ring
  · intro h
    field_simp
    linear_combination h

/-- HM, p. 84: `φ'(λ) = 1 − (1/β)λ⁻²` (for `λ ≠ 0`), which vanishes at `λ_min = 1/√β`. -/
theorem ramsey_phi_min {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) :
    HasDerivAt (ramseyPhi β) (1 - 1 / β * (lam ^ 2)⁻¹) lam ∧
      (1 - 1 / β * ((1 / Real.sqrt β) ^ 2)⁻¹ = 0) := by
  constructor
  · have h := HasDerivAt.fun_add (hasDerivAt_id' lam) (HasDerivAt.const_mul (1 / β)
      (hasDerivAt_inv hlam))
    have e : ramseyPhi β = fun x => x + 1 / β * x⁻¹ := by
      funext x; simp [ramseyPhi, div_eq_mul_inv]
    rw [e]
    exact HasDerivAt.congr_deriv h (by ring)
  · rw [div_pow, Real.sq_sqrt hβ.le]
    field_simp
    simp

/-- HM, p. 84: `λ_min = 1/√β > 1` when `0 < β < 1`. -/
theorem ramsey_lammin_gt_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : 1 < 1 / Real.sqrt β := by
  have hs : Real.sqrt β < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hβ1
  rw [lt_div_iff₀ (Real.sqrt_pos.2 hβ0)]
  simpa using hs

/-- The smaller root `λ₁ = (Δ − √(Δ² − 4/β))/2` of `λ² − Δλ + 1/β`. -/
noncomputable def ramseyLam1 (β D : ℝ) : ℝ := (D - Real.sqrt (D ^ 2 - 4 / β)) / 2

/-- The larger root `λ₂ = (Δ + √(Δ² − 4/β))/2` of `λ² − Δλ + 1/β`. -/
noncomputable def ramseyLam2 (β D : ℝ) : ℝ := (D + Real.sqrt (D ^ 2 - 4 / β)) / 2

/-- HM, p. 84, the saddle-point property: if `0 < β < 1` and `Δ > 1 + 1/β` then the
characteristic polynomial `λ² − Δλ + 1/β` has the two real roots `λ₁`, `λ₂` with
`0 < λ₁ < 1 < λ₂`, `λ₁ + λ₂ = Δ` and `λ₁λ₂ = 1/β`. -/
theorem ramsey_eigenvalues {β D : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hD : 1 + 1 / β < D) :
    0 < ramseyLam1 β D ∧ ramseyLam1 β D < 1 ∧ 1 < ramseyLam2 β D ∧
      ramseyLam1 β D + ramseyLam2 β D = D ∧ ramseyLam1 β D * ramseyLam2 β D = 1 / β ∧
      ramseyLam1 β D ^ 2 - D * ramseyLam1 β D + 1 / β = 0 ∧
      ramseyLam2 β D ^ 2 - D * ramseyLam2 β D + 1 / β = 0 := by
  have hib : 1 < 1 / β := by rw [lt_div_iff₀ hβ0]; linarith
  have hD2 : 2 < D := by linarith
  have hq : 0 < 1 / β := by positivity
  have hdisc : 0 < D ^ 2 - 4 / β := by
    have : 4 / β = 4 * (1 / β) := by ring
    nlinarith [sq_nonneg (1 - 1 / β)]
  set s := Real.sqrt (D ^ 2 - 4 / β) with hs
  have hss : s ^ 2 = D ^ 2 - 4 / β := Real.sq_sqrt hdisc.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsD : s < D := by
    rw [hs, Real.sqrt_lt' (by linarith)]
    have : 0 < 4 / β := by positivity
    linarith
  have hsD2 : D - 2 < s := by
    rw [hs, Real.lt_sqrt (by linarith)]
    have : 4 / β = 4 * (1 / β) := by ring
    nlinarith
  unfold ramseyLam1 ramseyLam2
  rw [← hs]
  refine ⟨by linarith, by linarith, by linarith, by ring, ?_, ?_, ?_⟩
  · have : 4 / β = 4 * (1 / β) := by ring
    nlinarith
  · have : 4 / β = 4 * (1 / β) := by ring
    nlinarith
  · have : 4 / β = 4 * (1 / β) := by ring
    nlinarith

/-- HM, p. 84: every root of `λ² − Δλ + 1/β` is `λ₁` or `λ₂` (so `J` has exactly the two
eigenvalues `λ₁ < 1 < λ₂`). -/
theorem ramsey_root_cases {β D lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hD : 1 + 1 / β < D)
    (hlam : lam ^ 2 - D * lam + 1 / β = 0) : lam = ramseyLam1 β D ∨ lam = ramseyLam2 β D := by
  obtain ⟨-, -, -, hsum, hprod, -, -⟩ := ramsey_eigenvalues hβ0 hβ1 hD
  have : (lam - ramseyLam1 β D) * (lam - ramseyLam2 β D) = 0 := by
    have e : (lam - ramseyLam1 β D) * (lam - ramseyLam2 β D) =
        lam ^ 2 - (ramseyLam1 β D + ramseyLam2 β D) * lam +
          ramseyLam1 β D * ramseyLam2 β D := by ring
    rw [e, hsum, hprod, hlam]
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- HM, p. 84: for every root `λ` of `λ² − Δλ + 1/β`, `(1, 1/β − λ)` is an eigenvector of `J`
with eigenvalue `λ`. -/
theorem ramsey_eigenvector {β u1 u2 f2 lam : ℝ} (hβ : β ≠ 0)
    (hlam : lam ^ 2 - ramseyDelta β u1 u2 f2 * lam + 1 / β = 0) :
    ramseyJac β u1 u2 f2 *ᵥ ![1, 1 / β - lam] = lam • ![1, 1 / β - lam] := by
  rw [ramseyDelta] at hlam
  ext i
  fin_cases i
  · simp [ramseyJac, mulVec, dotProduct, Fin.sum_univ_two]
  · have hb : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ
    simp [ramseyJac, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination hlam + (u1 * f2 * u2⁻¹) * hb

/-- HM, p. 85 (footnote 7, (12.33)): an explicit real Schur factorisation of the Ramsey
Jacobian. With `T = [[1, 0], [1/β − λ₁, 1]]` (first column the `λ₁`-eigenvector, `det T = 1`),
`T⁻¹ = [[1, 0], [−(1/β − λ₁), 1]]` and `S = [[λ₁, −1], [0, λ₂]]` where `λ₂ = Δ − λ₁`:
`TT⁻¹ = I`, `T⁻¹T = I` and `J = TST⁻¹`. -/
theorem ramsey_schur {β u1 u2 f2 lam1 : ℝ} (hβ : β ≠ 0)
    (hlam : lam1 ^ 2 - ramseyDelta β u1 u2 f2 * lam1 + 1 / β = 0) :
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1 / β - lam1, 1]
    let Ti : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -(1 / β - lam1), 1]
    T * Ti = 1 ∧ Ti * T = 1 ∧
      ramseyJac β u1 u2 f2 = T * !![lam1, -1; 0, ramseyDelta β u1 u2 f2 - lam1] * Ti := by
  intro T Ti
  have hb : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ
  rw [ramseyDelta] at hlam
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [T, Ti, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [T, Ti, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [ramseyJac, one_div, Fin.zero_eta, Fin.isValue, Fin.mk_one, of_apply, cons_val',
        cons_val_zero, cons_val_one, cons_val_fin_one, ramseyDelta, cons_mul,
        Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons, one_smul, tail_cons, zero_smul,
        empty_vecMul, add_zero, smul_cons, smul_eq_mul, mul_neg, mul_one, neg_sub, smul_empty,
        add_cons, sub_add_sub_cancel', empty_add_empty, empty_mul, Equiv.symm_apply_apply,
        Matrix.mul_apply, Fin.sum_univ_two, neg_mul, one_mul, add_sub_cancel, mul_zero, zero_add, T,
        Ti] <;>
      first
        | ring1
        | linear_combination hlam + (u1 * f2 * u2⁻¹) * hb

/-- The entries of `Mv` for a `2 × 2` matrix `M`. -/
theorem mulVec2_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (i : Fin 2) :
    (M *ᵥ v) i = M i 0 * v 0 + M i 1 * v 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The first entry of `[[a, b], [c, d]]v`. -/
theorem mat2_mulVec_zero (a b c d : ℝ) (v : Fin 2 → ℝ) :
    (!![a, b; c, d] *ᵥ v) 0 = a * v 0 + b * v 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The second entry of `[[a, b], [c, d]]v`. -/
theorem mat2_mulVec_one (a b c d : ℝ) (v : Fin 2 → ℝ) :
    (!![a, b; c, d] *ᵥ v) 1 = c * v 0 + d * v 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- **HM, (2.7)**, p. 85: if `J = TST⁻¹` (with `TT⁻¹ = T⁻¹T = I`) and `x̄_{t+1} = Jx̄_t`, the
new variables `y_t = T⁻¹x̄_t` satisfy `y_{t+1} = Sy_t`. -/
theorem eq_2_7 {J T Ti S : Matrix (Fin 2) (Fin 2) ℝ} (hT : Ti * T = 1) (hJ : J = T * S * Ti)
    {xd : ℕ → Fin 2 → ℝ} (hrec : ∀ t, xd (t + 1) = J *ᵥ xd t) (t : ℕ) :
    Ti *ᵥ xd (t + 1) = S *ᵥ (Ti *ᵥ xd t) := by
  rw [hrec, hJ, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT,
    Matrix.one_mul]

/-- HM, p. 85: with `S = [[λ₁, s₁₂], [0, λ₂]]` the second line of `y_{t+1} = Sy_t` is
`y_{2,t+1} = λ₂y_{2t}`, so `y_{2t} = λ₂ᵗy_{20}`; if `|λ₂| > 1` and `y_{20} ≠ 0` then `|y_{2t}|`
diverges. -/
theorem schur_unstable_diverges {J T Ti : Matrix (Fin 2) (Fin 2) ℝ} {lam1 lam2 s12 : ℝ}
    (hT : Ti * T = 1) (hJ : J = T * !![lam1, s12; 0, lam2] * Ti)
    {xd : ℕ → Fin 2 → ℝ} (hrec : ∀ t, xd (t + 1) = J *ᵥ xd t) :
    (∀ t, (Ti *ᵥ xd t) 1 = lam2 ^ t * (Ti *ᵥ xd 0) 1) ∧
      (1 < |lam2| → (Ti *ᵥ xd 0) 1 ≠ 0 →
        Tendsto (fun t => |(Ti *ᵥ xd t) 1|) atTop atTop) := by
  have hstep : ∀ t, (Ti *ᵥ xd (t + 1)) 1 = lam2 * (Ti *ᵥ xd t) 1 := by
    intro t
    rw [eq_2_7 hT hJ hrec t, mat2_mulVec_one]
    ring
  have hform : ∀ t, (Ti *ᵥ xd t) 1 = lam2 ^ t * (Ti *ᵥ xd 0) 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [hstep, ih, pow_succ]; ring
  refine ⟨hform, fun hl hy => ?_⟩
  have e : (fun t => |(Ti *ᵥ xd t) 1|) = fun t => |lam2| ^ t * |(Ti *ᵥ xd 0) 1| :=
    funext fun t => by rw [hform t, abs_mul, abs_pow]
  rw [e]
  exact (tendsto_pow_atTop_atTop_of_one_lt hl).atTop_mul_const (abs_pos.2 hy)

/-- **HM, (2.8a)**, p. 85: on the stable eigenspace (`y_{20} = 0`) every period has
`y_{2t} = 0`, i.e. `t²¹x̄_{1t} + t²²x̄_{2t} = 0` (`T⁻¹ = (tⁱʲ)`). -/
theorem eq_2_8a {J T Ti : Matrix (Fin 2) (Fin 2) ℝ} {lam1 lam2 s12 : ℝ}
    (hT : Ti * T = 1) (hJ : J = T * !![lam1, s12; 0, lam2] * Ti)
    {xd : ℕ → Fin 2 → ℝ} (hrec : ∀ t, xd (t + 1) = J *ᵥ xd t) (h0 : (Ti *ᵥ xd 0) 1 = 0)
    (t : ℕ) : Ti 1 0 * xd t 0 + Ti 1 1 * xd t 1 = 0 := by
  have := (schur_unstable_diverges hT hJ hrec).1 t
  rw [h0, mul_zero, mulVec2_apply] at this
  exact this

/-- **HM, (2.9a)**, p. 85: the linearised consumption rule on the stable eigenspace,
`C_t − C = −(t²¹/t²²)(K_t − K)` (`x̄ = (K_t − K, C_t − C)`, `t²² ≠ 0`). -/
theorem eq_2_9a {J T Ti : Matrix (Fin 2) (Fin 2) ℝ} {lam1 lam2 s12 : ℝ}
    (hT : Ti * T = 1) (hJ : J = T * !![lam1, s12; 0, lam2] * Ti)
    {xd : ℕ → Fin 2 → ℝ} (hrec : ∀ t, xd (t + 1) = J *ᵥ xd t) (h0 : (Ti *ᵥ xd 0) 1 = 0)
    (h22 : Ti 1 1 ≠ 0) (t : ℕ) : xd t 1 = -(Ti 1 0 / Ti 1 1) * xd t 0 := by
  have := eq_2_8a hT hJ hrec h0 t
  field_simp
  linarith

/-- **HM, (2.8b) and (2.9b)**, p. 85: on the stable eigenspace
`y_{1t} = (t¹¹ − t¹²t²¹/t²²)x̄_{1t}` and, via `y_{1,t+1} = λ₁y_{1t}`, the linearised savings rule
`K_{t+1} − K = λ₁(K_t − K)`. -/
theorem eq_2_9b {J T Ti : Matrix (Fin 2) (Fin 2) ℝ} {lam1 lam2 s12 : ℝ}
    (hT : Ti * T = 1) (hJ : J = T * !![lam1, s12; 0, lam2] * Ti)
    {xd : ℕ → Fin 2 → ℝ} (hrec : ∀ t, xd (t + 1) = J *ᵥ xd t) (h0 : (Ti *ᵥ xd 0) 1 = 0)
    (h22 : Ti 1 1 ≠ 0) (t : ℕ) :
    (Ti *ᵥ xd t) 0 = (Ti 0 0 - Ti 0 1 * (Ti 1 0 / Ti 1 1)) * xd t 0 ∧
      xd (t + 1) 0 = lam1 * xd t 0 := by
  have hdet : Ti.det ≠ 0 := by
    intro h
    have := congrArg det hT
    rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  have hc : Ti 0 0 - Ti 0 1 * (Ti 1 0 / Ti 1 1) ≠ 0 := by
    rw [det_fin_two] at hdet
    intro h
    apply hdet
    field_simp at h
    linarith
  have hy1 : ∀ s, (Ti *ᵥ xd s) 0 = (Ti 0 0 - Ti 0 1 * (Ti 1 0 / Ti 1 1)) * xd s 0 := by
    intro s
    have := eq_2_9a hT hJ hrec h0 h22 s
    simp only [mulVec, dotProduct, Fin.sum_univ_two]
    rw [this]
    ring
  refine ⟨hy1 t, ?_⟩
  have hstep := congrFun (eq_2_7 hT hJ hrec t) 0
  have h2 := (schur_unstable_diverges hT hJ hrec).1 t
  rw [h0, mul_zero] at h2
  have : (!![lam1, s12; 0, lam2] *ᵥ (Ti *ᵥ xd t)) 0 = lam1 * (Ti *ᵥ xd t) 0 := by
    rw [mat2_mulVec_zero, h2]
    ring
  rw [this, hy1, hy1] at hstep
  exact mul_left_cancel₀ hc (by rw [hstep]; ring)

/-- HM, (2.9a), p. 85, for the Ramsey model with the Schur factorisation of `ramsey_schur`:
on the saddle path `C_t − C = (1/β − λ₁)(K_t − K)` and `K_{t+1} − K = λ₁(K_t − K)`. -/
theorem ramsey_policy_linear {β u1 u2 f2 lam1 : ℝ} (hβ : β ≠ 0)
    (hlam : lam1 ^ 2 - ramseyDelta β u1 u2 f2 * lam1 + 1 / β = 0)
    {xd : ℕ → Fin 2 → ℝ} (hrec : ∀ t, xd (t + 1) = ramseyJac β u1 u2 f2 *ᵥ xd t)
    (h0 : xd 0 1 = (1 / β - lam1) * xd 0 0) (t : ℕ) :
    xd t 1 = (1 / β - lam1) * xd t 0 ∧ xd (t + 1) 0 = lam1 * xd t 0 := by
  obtain ⟨-, hT, hJ⟩ := ramsey_schur hβ hlam
  have hy0 : (!![1, 0; -(1 / β - lam1), 1] *ᵥ xd 0) 1 = 0 := by
    simp [mulVec, dotProduct, Fin.sum_univ_two, h0]
    ring
  have ha := eq_2_9a hT hJ hrec hy0 (by simp) t
  have hb := (eq_2_9b hT hJ hrec hy0 (by simp) t).2
  refine ⟨?_, hb⟩
  rw [ha]
  simp

/-- HM, p. 87 and Problem 2.2, p. 116: differentiating the identities
`h(K) − f(K) + g(K) = 0` and `u'(g(K)) − βu'(g(h(K)))f'(h(K)) = 0` (valid near the stationary
`K`, `h(K) = K`, `g(K) = C`) at `K` gives
`h' − f' + g' = 0` and `u''g' − βu'f''h' − βu''f'h'g' = 0`. Here `fp = f'`, `up = u'`, and the
derivatives `h' = h1`, `g' = g1`, `f' = fp K`, `f'' = f2`, `u' = up C`, `u'' = u2`. -/
theorem ramsey_first_order_system {h g f fp up : ℝ → ℝ} {β K C h1 g1 f2 u2 : ℝ}
    (hhK : h K = K) (hgK : g K = C) (hh : HasDerivAt h h1 K) (hg : HasDerivAt g g1 K)
    (hf : HasDerivAt f (fp K) K) (hfp : HasDerivAt fp f2 K) (hup : HasDerivAt up u2 C)
    (hE1 : ∀ᶠ k in 𝓝 K, h k - f k + g k = 0)
    (hE2 : ∀ᶠ k in 𝓝 K, up (g k) - β * up (g (h k)) * fp (h k) = 0) :
    h1 - fp K + g1 = 0 ∧
      u2 * g1 - β * up C * f2 * h1 - β * u2 * fp K * h1 * g1 = 0 := by
  constructor
  · have hd := (hh.sub hf).add hg
    exact hd.unique ((hasDerivAt_const K (0 : ℝ)).congr_of_eventuallyEq hE1)
  · have hgh : HasDerivAt (fun k => g (h k)) (g1 * h1) K := by
      have h1' : HasDerivAt g g1 (h K) := by rw [hhK]; exact hg
      exact h1'.comp K hh
    have hupg : HasDerivAt (fun k => up (g k)) (u2 * g1) K :=
      (by rw [hgK]; exact hup : HasDerivAt up u2 (g K)).comp K hg
    have hupgh : HasDerivAt (fun k => up (g (h k))) (u2 * (g1 * h1)) K := by
      have h1' : HasDerivAt up u2 (g (h K)) := by rw [hhK, hgK]; exact hup
      exact h1'.comp K hgh
    have hfph : HasDerivAt (fun k => fp (h k)) (f2 * h1) K := by
      have h1' : HasDerivAt fp f2 (h K) := by rw [hhK]; exact hfp
      exact h1'.comp K hh
    have hd := hupg.sub ((hupgh.const_mul β).mul hfph)
    have h0 := hd.unique ((hasDerivAt_const K (0 : ℝ)).congr_of_eventuallyEq hE2)
    simp only [hhK, hgK] at h0
    linear_combination h0

/-- **HM, (2.11)**, p. 87: from the first-order system at the stationary point (`βf' = 1`,
`u'' ≠ 0`), `h'` solves `(h')² − (1 + 1/β + βu'f''/u'')h' + 1/β = 0`. -/
theorem eq_2_11 {β u1 u2 f1 f2 h1 g1 : ℝ} (hβ : β * f1 = 1) (hu2 : u2 ≠ 0)
    (e1 : h1 - f1 + g1 = 0) (e2 : u2 * g1 - β * u1 * f2 * h1 - β * u2 * f1 * h1 * g1 = 0) :
    h1 ^ 2 - ramseyDelta β u1 u2 f2 * h1 + 1 / β = 0 := by
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ
  have hf1 : f1 = 1 / β := by field_simp; linarith
  have hg1 : g1 = 1 / β - h1 := by linarith
  rw [ramseyDelta]
  rw [hg1, hf1] at e2
  field_simp at e2 ⊢
  linear_combination e2

/-- HM, p. 87: by Vieta the roots of (2.11) are the eigenvalues `λ₁ < 1 < λ₂` of `J`; the
policy slope is `h'(K) = λ₁` exactly when the stable root is selected (`h'(K) < 1`). The
text's "the solution is, thus, given by `h'(K) = λ₁`" presupposes this selection. -/
theorem eq_2_11_stable_root {β D h1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hD : 1 + 1 / β < D)
    (h : h1 ^ 2 - D * h1 + 1 / β = 0) : h1 = ramseyLam1 β D ↔ h1 < 1 := by
  obtain ⟨-, h1lt, h2gt, -, -, -, -⟩ := ramsey_eigenvalues hβ0 hβ1 hD
  constructor
  · rintro rfl; exact h1lt
  · intro hlt
    rcases ramsey_root_cases hβ0 hβ1 hD h with e | e
    · exact e
    · exact absurd (e ▸ hlt) (not_lt.2 h2gt.le)

end HM.PerturbationTools
