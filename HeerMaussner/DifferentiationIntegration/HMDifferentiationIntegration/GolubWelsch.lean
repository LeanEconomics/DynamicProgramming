/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMDifferentiationIntegration.GaussHermite
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Golub–Welsch: Gaussian nodes and weights from the Jacobi matrix

HM, §14.4.2, pp. 805–806 (Golub and Welsch (1969)). Let `φ₀ = 1`, `φ₁ = a₁x + b₁` and
`φₖ = (aₖx + bₖ)φₖ₋₁ − cₖφₖ₋₂` (13.22), with `aₖ > 0` and `cₖ > 0` (`k ≥ 2`). Put
`αₖ = −bₖ/aₖ`, `βₖ = √(c_{k+1}/(aₖa_{k+1}))` and let `J` be the symmetric tridiagonal `m × m`
matrix with diagonal `α₁, …, α_m` and off-diagonal `β₁, …, β_{m−1}` (`gwJ`). With
`dⱼ = ∏_{l ≤ j} a_lβ_l` and `qⱼ = φⱼ/dⱼ` (`gwQ`):

* `gw_three_term`: `x qᵢ = βᵢqᵢ₋₁ + α_{i+1}qᵢ + β_{i+1}q_{i+1}` (the symmetrised recurrence);
* `gw_mulVec`: the rows of `J v`;
* `gw_eigen_of_root`: every zero `x` of `φ_m` is an eigenvalue of `J`, with eigenvector
  `(q₀(x), …, q_{m−1}(x))`;
* `gw_root_of_eigen`: every eigenvalue of `J` is a zero of `φ_m`, and its eigenvectors are
  multiples of that vector — so the nodes of the Gaussian rule are exactly the eigenvalues of `J`;
* `gw_weight`: if the `φⱼ` are orthogonal for `ω dμ` and `(w, x)` is the Gaussian rule on the
  zeros of `φ_m`, then `wₖ = µ₀ v₀²/‖v‖²` for every eigenvector `v` of `J` for `xₖ`, where
  `µ₀ = ∫ ω dμ`: the weights are `µ₀` times the squared first components of the orthonormal
  eigenvectors;
* `eq_14_32`: for the Hermite polynomials `aᵢ = 2`, `bᵢ = 0`, `cᵢ = 2(i − 1)`, so `αᵢ = 0` and
  `βᵢ = √(i/2)`; `eq_14_32_nodes_weights`: the Gauss–Hermite nodes are the eigenvalues of this `J`
  and `ω̃ₖ = ωₖ/√π = v₀²/‖v‖²`.
-/

namespace HM.DifferentiationIntegration

open Polynomial MeasureTheory Finset Matrix Real

/-- HM, p. 805: `αₖ = −bₖ/aₖ`. -/
noncomputable def gwAlpha (a b : ℕ → ℝ) (k : ℕ) : ℝ := -b k / a k

/-- HM, p. 805: `βₖ = √(c_{k+1}/(aₖ a_{k+1}))`. -/
noncomputable def gwBeta (a c : ℕ → ℝ) (k : ℕ) : ℝ := √(c (k + 1) / (a k * a (k + 1)))

/-- The entries of the Jacobi matrix, 0-based: `J i i = α_{i+1}` and
`J i (i+1) = J (i+1) i = β_{i+1}`. -/
noncomputable def gwJfun (a b c : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if j = i then gwAlpha a b (i + 1) else if j = i + 1 then gwBeta a c (i + 1)
    else if i = j + 1 then gwBeta a c (j + 1) else 0

/-- HM, p. 805: the `m × m` Jacobi matrix `J`. -/
noncomputable def gwJ (a b c : ℕ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => gwJfun a b c i j

/-- The normalising constants `dⱼ = ∏_{l=1}^{j} a_l β_l`. -/
noncomputable def gwD (a c : ℕ → ℝ) (j : ℕ) : ℝ := ∏ l ∈ Ico 1 (j + 1), (a l * gwBeta a c l)

/-- The symmetrised polynomials `qⱼ = φⱼ/dⱼ`. -/
noncomputable def gwQ (a c : ℕ → ℝ) (φ : ℕ → ℝ[X]) (j : ℕ) : ℝ[X] := C (gwD a c j)⁻¹ * φ j

/-- The recurrence (13.22) with `φ₀ = 1`, `φ₁ = a₁x + b₁`. -/
def gwRec (a b c : ℕ → ℝ) (φ : ℕ → ℝ[X]) : Prop :=
  φ 0 = 1 ∧ φ 1 = C (a 1) * X + C (b 1) ∧
    ∀ k, φ (k + 2) = (C (a (k + 2)) * X + C (b (k + 2))) * φ (k + 1) - C (c (k + 2)) * φ k

variable {a b c : ℕ → ℝ} {φ : ℕ → ℝ[X]}

theorem gw_beta_pos (ha : ∀ k, 0 < a k) (hc : ∀ k, 2 ≤ k → 0 < c k) {k : ℕ} (hk : 1 ≤ k) :
    0 < gwBeta a c k :=
  Real.sqrt_pos.mpr (div_pos (hc _ (by omega)) (mul_pos (ha _) (ha _)))

theorem gw_beta_sq (ha : ∀ k, 0 < a k) (hc : ∀ k, 2 ≤ k → 0 < c k) {k : ℕ} (hk : 1 ≤ k) :
    gwBeta a c k ^ 2 = c (k + 1) / (a k * a (k + 1)) :=
  Real.sq_sqrt (div_pos (hc _ (by omega)) (mul_pos (ha _) (ha _))).le

theorem gw_D_succ (j : ℕ) : gwD a c (j + 1) = gwD a c j * (a (j + 1) * gwBeta a c (j + 1)) := by
  rw [gwD, gwD, Finset.prod_Ico_succ_top (by omega)]

theorem gw_D_pos (ha : ∀ k, 0 < a k) (hc : ∀ k, 2 ≤ k → 0 < c k) (j : ℕ) : 0 < gwD a c j :=
  Finset.prod_pos fun l hl =>
    mul_pos (ha l) (gw_beta_pos ha hc (Finset.mem_Ico.mp hl).1)

/-- HM, p. 805 (the symmetrised three-term recurrence):
`X qᵢ = βᵢ qᵢ₋₁ + α_{i+1} qᵢ + β_{i+1} q_{i+1}`
(with no `qᵢ₋₁` term for `i = 0`). -/
theorem gw_three_term (ha : ∀ k, 0 < a k) (hc : ∀ k, 2 ≤ k → 0 < c k) (hφ : gwRec a b c φ)
    (i : ℕ) :
    X * gwQ a c φ i = (if i = 0 then 0 else C (gwBeta a c i) * gwQ a c φ (i - 1)) +
      C (gwAlpha a b (i + 1)) * gwQ a c φ i + C (gwBeta a c (i + 1)) * gwQ a c φ (i + 1) := by
  obtain ⟨h0, h1, hk⟩ := hφ
  have hD := gw_D_pos ha hc
  rcases i with _ | k
  · have hd1 : gwD a c 1 = a 1 * gwBeta a c 1 := by rw [gw_D_succ]; simp [gwD]
    have hb1 := (gw_beta_pos ha hc (le_refl 1)).ne'
    have ha1 := (ha 1).ne'
    simp only [↓reduceIte, zero_add, gwQ, h0, h1, hd1, gwAlpha]
    have hd0 : gwD a c 0 = 1 := by simp [gwD]
    rw [hd0]
    apply Polynomial.funext
    intro x
    simp only [eval_mul, eval_C, eval_X, eval_add, eval_one, inv_one]
    field_simp
    ring
  · have hb1 := (gw_beta_pos ha hc (show 1 ≤ k + 1 by omega)).ne'
    have hb2 := (gw_beta_pos ha hc (show 1 ≤ k + 2 by omega)).ne'
    have hsq := gw_beta_sq ha hc (show 1 ≤ k + 1 by omega)
    have hdk := (hD k).ne'
    have hk1 : gwD a c (k + 1) = gwD a c k * (a (k + 1) * gwBeta a c (k + 1)) := gw_D_succ k
    have hk2 : gwD a c (k + 2) = gwD a c (k + 1) * (a (k + 2) * gwBeta a c (k + 2)) :=
      gw_D_succ (k + 1)
    have ha1 := (ha (k + 1)).ne'
    have ha2 := (ha (k + 2)).ne'
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, gwQ, gwAlpha]
    rw [show k + 1 + 1 = k + 2 by ring, hk k, hk2, hk1]
    apply Polynomial.funext
    intro x
    simp only [eval_mul, eval_C, eval_X, eval_add, eval_sub]
    have hc' : c (k + 2) = gwBeta a c (k + 1) ^ 2 * (a (k + 1) * a (k + 2)) := by
      rw [hsq, show k + 1 + 1 = k + 2 by ring]; field_simp
    rw [hc']
    field_simp
    ring

/-- The rows of `J v` (with `w` the extension of `v` by zero):
`(Jv)ᵢ = βᵢ wᵢ₋₁ + α_{i+1} wᵢ + β_{i+1} w_{i+1}`. -/
theorem gw_mulVec {m : ℕ} (w : ℕ → ℝ) (hw : w m = 0) (i : Fin m) :
    (gwJ a b c m *ᵥ fun j : Fin m => w j) i =
      (if (i : ℕ) = 0 then 0 else gwBeta a c i * w (i - 1)) + gwAlpha a b (i + 1) * w i +
        gwBeta a c (i + 1) * w (i + 1) := by
  simp only [Matrix.mulVec, dotProduct, gwJ]
  rw [Fin.sum_univ_eq_sum_range (fun j => gwJfun a b c i j * w j) m]
  have e : ∀ j, gwJfun a b c i j * w j = (if j = i then gwAlpha a b (i + 1) * w j else 0) +
      (if j = i + 1 then gwBeta a c (i + 1) * w j else 0) +
      (if (i : ℕ) = j + 1 then gwBeta a c (j + 1) * w j else 0) := by
    intro j
    unfold gwJfun
    split_ifs <;> first | omega | ring
  simp_rw [e, Finset.sum_add_distrib]
  have hi := i.isLt
  rw [Finset.sum_ite_eq' (range m) (i : ℕ), Finset.sum_ite_eq' (range m) ((i : ℕ) + 1)]
  simp only [Finset.mem_range.mpr hi, ↓reduceIte]
  have h3 : ∑ j ∈ range m, (if (i : ℕ) = j + 1 then gwBeta a c (j + 1) * w j else 0) =
      if (i : ℕ) = 0 then 0 else gwBeta a c i * w (i - 1) := by
    split_ifs with h0
    · exact Finset.sum_eq_zero fun j _ => by
        have : ¬ ((i : ℕ) = j + 1) := by omega
        simp only [this, ↓reduceIte]
    · obtain ⟨p, hp⟩ : ∃ p, (i : ℕ) = p + 1 := ⟨(i : ℕ) - 1, by omega⟩
      rw [hp]
      simp_rw [Nat.add_right_cancel_iff]
      rw [Finset.sum_ite_eq (range m) p]
      have hp' : p ∈ range m := Finset.mem_range.mpr (by omega)
      simp only [hp', ↓reduceIte, Nat.add_sub_cancel]
  rw [h3]
  by_cases hm : (i : ℕ) + 1 < m
  · simp only [Finset.mem_range.mpr hm, ↓reduceIte]; ring
  · have : (i : ℕ) + 1 = m := by omega
    have hn : ¬ ((i : ℕ) + 1 ∈ range m) := by simpa using hm
    simp only [hn, ↓reduceIte]
    rw [this, hw]; ring

/-- HM, p. 805 (Golub–Welsch): every zero `x` of `φ_m` (`m ≥ 1`) is an eigenvalue of `J`, with
the nonzero eigenvector `(q₀(x), …, q_{m−1}(x))`. -/
theorem gw_eigen_of_root (ha : ∀ k, 0 < a k) (hc : ∀ k, 2 ≤ k → 0 < c k) (hφ : gwRec a b c φ)
    {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : (φ m).eval x = 0) :
    gwJ a b c m *ᵥ (fun j : Fin m => (gwQ a c φ j).eval x) =
        x • (fun j : Fin m => (gwQ a c φ j).eval x) ∧
      (fun j : Fin m => (gwQ a c φ j).eval x) ≠ 0 := by
  have hqm : (gwQ a c φ m).eval x = 0 := by simp [gwQ, hx]
  constructor
  · funext i
    rw [gw_mulVec (fun j => (gwQ a c φ j).eval x) hqm i]
    have h := congrArg (Polynomial.eval x) (gw_three_term ha hc hφ i)
    simp only [eval_mul, eval_X, eval_add, eval_C] at h
    rw [Pi.smul_apply, smul_eq_mul, h]
    split_ifs <;> simp
  · intro h
    have := congrFun h ⟨0, by omega⟩
    simp only [Pi.zero_apply, gwQ, hφ.1, gwD] at this
    simp at this

/-- HM, p. 805 (Golub–Welsch, converse): if `J v = λ v` with `v ≠ 0`, then `φ_m(λ) = 0` and
`vᵢ = v₀ qᵢ(λ)` for all `i`: the eigenvalues of `J` are exactly the zeros of `φ_m` and each
eigenspace is spanned by `(q₀(λ), …, q_{m−1}(λ))`. -/
theorem gw_root_of_eigen (ha : ∀ k, 0 < a k) (hc : ∀ k, 2 ≤ k → 0 < c k) (hφ : gwRec a b c φ)
    {m : ℕ} {lam : ℝ} {v : Fin m → ℝ} (hv : v ≠ 0) (hJ : gwJ a b c m *ᵥ v = lam • v) :
    (φ m).eval lam = 0 ∧ ∀ i : Fin m, v i = v ⟨0, by
      by_contra h; exact hv (funext fun i => absurd i.isLt (by omega))⟩ *
        (gwQ a c φ i).eval lam := by
  have hm : 0 < m := by
    by_contra h; exact hv (funext fun i => absurd i.isLt (by omega))
  set w : ℕ → ℝ := fun j => if h : j < m then v ⟨j, h⟩ else 0 with hw
  have hwm : w m = 0 := by simp [hw]
  have hvw : v = fun j : Fin m => w j := by funext j; simp [hw, j.isLt]
  set Q : ℕ → ℝ := fun j => (gwQ a c φ j).eval lam with hQ
  have hQ0 : Q 0 = 1 := by simp [hQ, gwQ, hφ.1, gwD]
  have hrow : ∀ i, i < m → (if i = 0 then 0 else gwBeta a c i * w (i - 1)) +
      gwAlpha a b (i + 1) * w i + gwBeta a c (i + 1) * w (i + 1) = lam * w i := by
    intro i hi
    have h := congrFun hJ ⟨i, hi⟩
    rw [hvw, gw_mulVec w hwm] at h
    simpa [hw, hi] using h
  have hQrow : ∀ i, (if i = 0 then 0 else gwBeta a c i * Q (i - 1)) +
      gwAlpha a b (i + 1) * Q i + gwBeta a c (i + 1) * Q (i + 1) = lam * Q i := by
    intro i
    rcases i with _ | k
    · have h := congrArg (Polynomial.eval lam) (gw_three_term ha hc hφ 0)
      simp only [↓reduceIte, zero_add, eval_mul, eval_X, eval_add, eval_C] at h
      simp only [↓reduceIte, zero_add, hQ]
      linarith
    · have h := congrArg (Polynomial.eval lam) (gw_three_term ha hc hφ (k + 1))
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eval_mul, eval_X,
        eval_add, eval_C] at h
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hQ]
      linarith
  -- `w i = w 0 · Q i` for `i ≤ m`, two steps at a time
  have key : ∀ i, i + 1 ≤ m → w i = w 0 * Q i ∧ w (i + 1) = w 0 * Q (i + 1) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨by rw [hQ0, mul_one], ?_⟩
      have r := hrow 0 hm
      have q := hQrow 0
      simp only [↓reduceIte, zero_add] at r q
      have hb := (gw_beta_pos ha hc (le_refl 1)).ne'
      have : gwBeta a c 1 * (w 1 - w 0 * Q 1) = 0 := by
        rw [hQ0] at q; linear_combination r - w 0 * q
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨h2, ?_⟩
      have r := hrow (k + 1) (by omega)
      have q := hQrow (k + 1)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at r q
      have hb := (gw_beta_pos ha hc (show 1 ≤ k + 1 + 1 by omega)).ne'
      have : gwBeta a c (k + 1 + 1) * (w (k + 1 + 1) - w 0 * Q (k + 1 + 1)) = 0 := by
        rw [h1, h2] at r; linear_combination r - w 0 * q
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
  have hall : ∀ i : Fin m, v i = v ⟨0, hm⟩ * Q i := by
    intro i
    have := (key i (by omega)).1
    rw [hvw]
    simpa [hw, i.isLt, hm] using this
  refine ⟨?_, fun i => hall i⟩
  have hlast := (key (m - 1) (by omega)).2
  rw [show m - 1 + 1 = m by omega, hwm] at hlast
  have hv0 : v ⟨0, hm⟩ ≠ 0 := by
    intro h0
    apply hv
    funext i
    rw [hall i, h0, zero_mul]; rfl
  have hw0 : w 0 = v ⟨0, hm⟩ := by simp [hw, hm]
  rw [hw0] at hlast
  have hQm : Q m = 0 := (mul_eq_zero.mp hlast.symm).resolve_left hv0
  simp only [hQ, gwQ, eval_mul, eval_C] at hQm
  exact (mul_eq_zero.mp hQm).resolve_left (inv_ne_zero (gw_D_pos ha hc m).ne')

/-- `deg φⱼ ≤ j` under the recurrence. -/
theorem gw_natDegree_le (hφ : gwRec a b c φ) : ∀ j, (φ j).natDegree ≤ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rcases j with _ | _ | k
  · rw [hφ.1]; simp
  · rw [hφ.2.1]
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
      (by simp))
  · rw [hφ.2.2 k]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have h1 : (C (a (k + 2)) * X + C (b (k + 2))).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
          (by simp))
      have := ih (k + 1) (by omega)
      omega
    · exact (natDegree_C_mul_le _ _).trans ((ih k (by omega)).trans (by omega))

/-- The moment functional `L(p) = ∫ p ω dμ` as a linear map (all moments finite). -/
noncomputable def gwL {μ : Measure ℝ} {ω : ℝ → ℝ}
    (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ y, p.eval y * ω y ∂μ
  map_add' p q := by
    simp only [eval_add, add_mul]
    exact integral_add (gq_integrable hI p) (gq_integrable hI q)
  map_smul' r p := by
    simp only [eval_smul, smul_eq_mul, mul_assoc, RingHom.id_apply]
    exact integral_const_mul r _

theorem gwL_apply {μ : Measure ℝ} {ω : ℝ → ℝ}
    (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ) (p : ℝ[X]) :
    gwL hI p = ∫ y, p.eval y * ω y ∂μ := rfl

/-- The `qⱼ` have equal norms: `∫ qⱼ² ω dμ = ∫ ω dμ` for all `j`, when the `φⱼ` are orthogonal. -/
theorem gw_norms (ha : ∀ k, 0 < a k) (hc : ∀ k, 2 ≤ k → 0 < c k) (hφ : gwRec a b c φ)
    {μ : Measure ℝ} {ω : ℝ → ℝ} (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ)
    (horth : ∀ i j, i ≠ j → gwL hI (φ i * φ j) = 0) :
    (∀ i j, i ≠ j → gwL hI (gwQ a c φ i * gwQ a c φ j) = 0) ∧
      ∀ j, gwL hI (gwQ a c φ j * gwQ a c φ j) = gwL hI 1 := by
  have hq : ∀ i j, i ≠ j → gwL hI (gwQ a c φ i * gwQ a c φ j) = 0 := by
    intro i j hij
    have : gwQ a c φ i * gwQ a c φ j = C ((gwD a c i)⁻¹ * (gwD a c j)⁻¹) * (φ i * φ j) := by
      simp only [gwQ, C_mul]; ring
    rw [this, C_mul', map_smul, horth i j hij, smul_zero]
  refine ⟨hq, fun j => ?_⟩
  induction j with
  | zero => simp [gwQ, hφ.1, gwD]
  | succ k ih =>
    rw [← ih]
    have hb := (gw_beta_pos ha hc (show 1 ≤ k + 1 by omega)).ne'
    have hLhs : gwL hI ((X * gwQ a c φ k) * gwQ a c φ (k + 1)) =
        gwBeta a c (k + 1) * gwL hI (gwQ a c φ (k + 1) * gwQ a c φ (k + 1)) := by
      rw [gw_three_term ha hc hφ k, add_mul, add_mul, map_add, map_add]
      have e1 : gwL hI ((if k = 0 then 0 else C (gwBeta a c k) * gwQ a c φ (k - 1)) *
          gwQ a c φ (k + 1)) = 0 := by
        split_ifs with h0
        · simp
        · rw [mul_assoc, C_mul', map_smul, hq (k - 1) (k + 1) (by omega), smul_zero]
      have e2 : gwL hI (C (gwAlpha a b (k + 1)) * gwQ a c φ k * gwQ a c φ (k + 1)) = 0 := by
        rw [mul_assoc, C_mul', map_smul, hq k (k + 1) (by omega), smul_zero]
      rw [e1, e2, mul_assoc, C_mul', map_smul, smul_eq_mul]
      ring
    have hRhs : gwL hI (gwQ a c φ k * (X * gwQ a c φ (k + 1))) =
        gwBeta a c (k + 1) * gwL hI (gwQ a c φ k * gwQ a c φ k) := by
      rw [gw_three_term ha hc hφ (k + 1)]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [mul_add, mul_add, map_add, map_add]
      have e2 : gwL hI (gwQ a c φ k * (C (gwAlpha a b (k + 1 + 1)) * gwQ a c φ (k + 1))) = 0 := by
        rw [mul_left_comm, C_mul', map_smul, hq k (k + 1) (by omega), smul_zero]
      have e3 : gwL hI (gwQ a c φ k * (C (gwBeta a c (k + 1 + 1)) * gwQ a c φ (k + 1 + 1))) =
          0 := by
        rw [mul_left_comm, C_mul', map_smul, hq k (k + 1 + 1) (by omega), smul_zero]
      rw [e2, e3, mul_left_comm, C_mul', map_smul, smul_eq_mul]
      ring
    have hcomm : gwL hI ((X * gwQ a c φ k) * gwQ a c φ (k + 1)) =
        gwL hI (gwQ a c φ k * (X * gwQ a c φ (k + 1))) := by
      congr 1; ring
    rw [hLhs, hRhs] at hcomm
    exact mul_left_cancel₀ hb hcomm

/-- HM, p. 806 (Golub–Welsch weights): let the `φⱼ` be orthogonal for `ω dμ`, `µ₀ = ∫ ω dμ > 0`,
and `(w, x)` an `m`-point Gaussian rule. Then for every node `xₖ` that is an eigenvalue of `J`
(by `gw_eigen_of_root` every zero of `φ_m` is) and every eigenvector `v` of `J` for `xₖ`,
`wₖ = µ₀ v₀²/‖v‖²`: the weight is `µ₀` times the
squared first component of the normalised eigenvector. -/
theorem gw_weight (ha : ∀ k, 0 < a k) (hc : ∀ k, 2 ≤ k → 0 < c k) (hφ : gwRec a b c φ)
    {μ : Measure ℝ} {ω : ℝ → ℝ} (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ)
    (horth : ∀ i j, i ≠ j → gwL hI (φ i * φ j) = 0) (hmu : 0 < ∫ y, ω y ∂μ) {m : ℕ}
    {w x : Fin m → ℝ} (hG : Miao.NumericalMethods.nqIsGaussRule μ ω w x)
    (k : Fin m) {v : Fin m → ℝ} (hv : v ≠ 0)
    (hJ : gwJ a b c m *ᵥ v = x k • v) :
    w k = (∫ y, ω y ∂μ) * v ⟨0, Fin.pos k⟩ ^ 2 / ∑ i, v i ^ 2 := by
  have hm : 0 < m := Fin.pos k
  have hL1 : gwL hI 1 = ∫ y, ω y ∂μ := by rw [gwL_apply]; simp
  obtain ⟨hq, hN⟩ := gw_norms ha hc hφ hI horth
  set mu0 := ∫ y, ω y ∂μ with hmu0
  -- exactness on products `qᵢqⱼ`, `i, j < m`
  have hex : ∀ i j : Fin m, ∑ l, w l * ((gwQ a c φ i).eval (x l) * (gwQ a c φ j).eval (x l)) =
      if i = j then mu0 else 0 := by
    intro i j
    have hdeg : (gwQ a c φ i * gwQ a c φ j).natDegree < 2 * m := by
      refine natDegree_mul_le.trans_lt ?_
      have h1 : (gwQ a c φ i).natDegree ≤ i :=
        (natDegree_C_mul_le _ _).trans (gw_natDegree_le hφ i)
      have h2 : (gwQ a c φ j).natDegree ≤ j :=
        (natDegree_C_mul_le _ _).trans (gw_natDegree_le hφ j)
      have := i.isLt; have := j.isLt; omega
    have h := Miao.NumericalMethods.nq_gauss_exact hG hdeg
    rw [Miao.NumericalMethods.nqQuad] at h
    rw [show (∑ l, w l * ((gwQ a c φ i).eval (x l) * (gwQ a c φ j).eval (x l))) =
      ∑ l, w l * (gwQ a c φ i * gwQ a c φ j).eval (x l) by simp only [eval_mul], ← h,
      ← gwL_apply hI]
    split_ifs with hij
    · rw [hij, hN, hL1]
    · exact hq i j (fun e => hij (Fin.ext e))
  -- the Christoffel identity `wₖ ∑ⱼ qⱼ(xₖ)² = µ₀`
  set A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j l => (gwQ a c φ j).eval (x l)
  set B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun l j => w l * (gwQ a c φ j).eval (x l) / mu0
  have hAB : A * B = 1 := by
    ext i j
    simp only [A, B, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply]
    have := hex i j
    have e : ∑ l, (gwQ a c φ i).eval (x l) * (w l * (gwQ a c φ j).eval (x l) / mu0) =
        (∑ l, w l * ((gwQ a c φ i).eval (x l) * (gwQ a c φ j).eval (x l))) / mu0 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [e, this]
    split_ifs
    · exact div_self hmu.ne'
    · exact zero_div _
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  have hchr : w k * ∑ j : Fin m, (gwQ a c φ j).eval (x k) ^ 2 = mu0 := by
    have := congrFun (congrFun hBA k) k
    simp only [A, B, Matrix.mul_apply, Matrix.one_apply_eq, Matrix.of_apply] at this
    rw [Finset.mul_sum]
    have e : ∑ j : Fin m, w k * (gwQ a c φ j).eval (x k) / mu0 * (gwQ a c φ j).eval (x k) =
        (∑ j : Fin m, w k * (gwQ a c φ j).eval (x k) ^ 2) / mu0 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, div_eq_one_iff_eq hmu.ne'] at this
    exact this
  -- the eigenvector is a multiple of `(qⱼ(xₖ))ⱼ`
  obtain ⟨-, hvq⟩ := gw_root_of_eigen ha hc hφ hv hJ
  have hv0 : v ⟨0, hm⟩ ≠ 0 := by
    intro h0; apply hv; funext i; rw [hvq i, h0, zero_mul]; rfl
  have hsum : ∑ i, v i ^ 2 = v ⟨0, hm⟩ ^ 2 * ∑ j : Fin m, (gwQ a c φ j).eval (x k) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hvq i]; ring
  have hSpos : ∑ j : Fin m, (gwQ a c φ j).eval (x k) ^ 2 ≠ 0 := by
    intro h; rw [h, mul_zero] at hchr; exact hmu.ne' hchr.symm
  rw [hsum]
  field_simp
  linear_combination hchr

/-- HM, p. 805, (13.23) in the form (13.22): the Hermite polynomials satisfy the recurrence with
`aᵢ = 2`, `bᵢ = 0`, `cᵢ = 2(i − 1)`. -/
theorem gw_hermite_rec :
    gwRec (fun _ => 2) (fun _ => 0) (fun i => 2 * ((i : ℝ) - 1))
      Miao.NumericalMethods.ni_hermite := by
  obtain ⟨h0, h1, h2⟩ := HM.FunctionApproximation.eq_13_23
  refine ⟨h0, ?_, fun k => ?_⟩
  · rw [h1, map_zero, add_zero, map_ofNat C 2]
  · rw [h2 k]
    beta_reduce
    rw [show (2 : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) = 2 * ((k : ℝ) + 1) by push_cast; ring,
      map_zero, add_zero, map_ofNat C 2]

/-- **(14.32)** (HM, p. 806): for the Hermite polynomials `αᵢ = 0` and `βᵢ = √(i/2)` (`i ≥ 1`). -/
theorem eq_14_32 (i : ℕ) :
    gwAlpha (fun _ => 2) (fun _ => 0) i = 0 ∧
      gwBeta (fun _ => 2) (fun i => 2 * ((i : ℝ) - 1)) i = √(i / 2) := by
  refine ⟨by simp [gwAlpha], ?_⟩
  rw [gwBeta]
  congr 1
  push_cast
  ring

/-- HM, pp. 805–806 (Golub–Welsch for Gauss–Hermite): for `m ≥ 1`, the nodes of the `m`-point
Gauss–Hermite rule are exactly the eigenvalues of the matrix `J` of (14.32), and the weights
`ω̃ₖ = ωₖ/√π` are the squared first components of the normalised eigenvectors. -/
theorem eq_14_32_nodes_weights {m : ℕ} (hm : 1 ≤ m) :
    ∃ z : Fin m → ℝ, StrictMono z ∧
      Miao.NumericalMethods.nqIsGaussRule volume (fun y => Real.exp (-y ^ 2))
        (gqWeight volume (fun y => Real.exp (-y ^ 2)) z) z ∧
      (∀ k, ∃ v : Fin m → ℝ, v ≠ 0 ∧
        gwJ (fun _ => 2) (fun _ => 0) (fun i => 2 * ((i : ℝ) - 1)) m *ᵥ v = z k • v) ∧
      (∀ (lam : ℝ) (v : Fin m → ℝ), v ≠ 0 →
        gwJ (fun _ => 2) (fun _ => 0) (fun i => 2 * ((i : ℝ) - 1)) m *ᵥ v = lam • v →
          ∃ k, lam = z k) ∧
      ∀ (k : Fin m) (v : Fin m → ℝ), v ≠ 0 →
        gwJ (fun _ => 2) (fun _ => 0) (fun i => 2 * ((i : ℝ) - 1)) m *ᵥ v = z k • v →
          gqWeight volume (fun y => Real.exp (-y ^ 2)) z k / √π =
            v ⟨0, Fin.pos k⟩ ^ 2 / ∑ i, v i ^ 2 := by
  have ha : ∀ k : ℕ, (0 : ℝ) < (fun _ => (2 : ℝ)) k := fun _ => two_pos
  have hc : ∀ k : ℕ, 2 ≤ k → (0 : ℝ) < (fun i : ℕ => 2 * ((i : ℝ) - 1)) k := by
    intro k hk
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    simp only; linarith
  obtain ⟨z, hmono, hroot, -, hG⟩ := gh_exists m
  refine ⟨z, hmono, hG, fun k => ?_, fun lam v hv hJ => ?_, fun k v hv hJ => ?_⟩
  · exact ⟨_, (gw_eigen_of_root ha hc gw_hermite_rec hm (hroot k)).2,
      (gw_eigen_of_root ha hc gw_hermite_rec hm (hroot k)).1⟩
  · have h := (gw_root_of_eigen ha hc gw_hermite_rec hv hJ).1
    rw [gh_hermite_eq_prod hmono.injective hroot, eval_mul, eval_C, eval_prod] at h
    have h2 : ∏ k, (Polynomial.eval lam (X - C (z k))) = 0 :=
      (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ two_ne_zero)
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.mp h2
    simp only [eval_sub, eval_X, eval_C] at hk
    exact ⟨k, sub_eq_zero.mp hk⟩
  · have horth : ∀ i j, i ≠ j →
        gwL gh_moments (Miao.NumericalMethods.ni_hermite i *
          Miao.NumericalMethods.ni_hermite j) = 0 := by
      intro i j hij
      rw [gwL_apply]
      have h := HM.FunctionApproximation.eq_13_24 i j
      simp only [hij, ↓reduceIte] at h
      rw [← h]
      congr 1; funext y; rw [eval_mul]; ring
    have hmu : 0 < ∫ y : ℝ, Real.exp (-y ^ 2) := by
      rw [Miao.NumericalMethods.nq_integral_exp_neg_sq]; positivity
    have h := gw_weight ha hc gw_hermite_rec gh_moments horth hmu hG k hv hJ
    rw [h, Miao.NumericalMethods.nq_integral_exp_neg_sq]
    have : (√π : ℝ) ≠ 0 := by positivity
    field_simp

end HM.DifferentiationIntegration
