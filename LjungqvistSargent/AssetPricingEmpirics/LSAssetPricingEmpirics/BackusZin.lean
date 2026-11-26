/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.AffineRiskPrices
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# A lognormal bond pricing model (Backus–Zin)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Appendix C of Chapter 14,
pp. 602–610.

`log m_{t+1} = −δ − e_z z_{t+1}`, `z_{t+1} = A_z z_t + C_z w_{t+1}` (14.C.1), with `w` vectors of
independent `N(0, 1)` shocks.

* (14.C.2): `log E_t m_{t+1} = −δ − e_zA_z z_t + e_zC_zC_z′e_z′/2` (`eq_14_C_2`).
* The mapping into §14.11.2 (p. 603): with `µ = 0`, `φ = A_z`, `C = C_z`, `λ₀′ = e_zC_z`,
  `λ_z = 0`, `δ₁′ = e_zA_z` and `δ₀ + λ₀′λ₀/2 = δ`, the exponential quadratic discount factor
  (14.11.4) is (14.C.1) (`bz_mapping`).
* (14.C.3): the pathwise sum `−∑_{j=1}^n log m_{t+j} = nδ + e_z(A_z + ⋯ + A_z^n)z_t +
  ∑_i e_z(I + ⋯ + A_z^{n−1−i})C_z w_{t+1+i}` (`bz_path_eq`, `eq_14_C_3`).
* (14.C.4)–(14.C.5): `σ_n²` (`bz_sigma2`) with (14.C.4b)–(14.C.4c) (`eq_14_C_4b`, `eq_14_C_4c`),
  `log E_t[m_{t+1}⋯m_{t+n}] = µ_{nt} + σ_n²/2` (`eq_14_C_4`) and the yields
  `y_t(n) = δ − σ_n²/(2n) + n^{−1}e_z(A_z + ⋯ + A_z^n)z_t` (`eq_14_C_5`).
* (14.C.6): the expectations-theory yield is the average of `E_t(−log m_{t+j}) = δ + e_zA_z^jz_t`,
  `j = 1, …, n` (`bz_expected_logm`, `eq_14_C_6`); the expected future one-period *yield* is
  `δ − σ₁²/2 + e_zA_z^{j+1}z_t` (`bz_expected_short_yield`).
* §14.C.1: with `E z = 0` the mean term structure is `δ − σ_n²/(2n)` (`bz_mean_yield`), rising
  from `j` to `j + 1` iff `σ_{j+1}²/(j+1) < σ_j²/j` (`bz_slope`); (14.C.8) and
  `σ₁² > σ₂²/2 ⇒ cov_t(log m_{t+1}, log m_{t+2}) < 0` (`eq_14_C_8`, `bz_cov_logm`,
  `bz_upward_slope_neg_cov`).
* (14.C.7): the state-space form with `X = [1; z]`, `A_o = diag(1, A_z)` (`bz_Ao`,
  `eq_14_C_7`); `A_o` always has the eigenvalue `1` (`bz_Ao_eigenvalue_one`).
* §14.C.2: the Backus–Zin matrix `A_z` (`bz_Az`) has characteristic polynomial
  `(λ² − φ₁λ − φ₂)λ³` (`bz_charpoly`), so its eigenvalues do not depend on `θ(L)`; for the
  estimated `φ(L)` its real eigenvalues lie in `(−1, 1)` (`bz_eigenvalues_lt_one`), and the zeros
  of `φ` and the real zeros of `θ` exceed one in modulus (`bz_phi_zeros`, `bz_theta_real_zeros`).
  The state must be `x_t = −log m_t − δ`, not `log m_t` (`bz_state_label_printed`,
  `bz_arma_state`).

Departures: the printed mapping lists five values for six slots; the printed claim that the
zeros of `φ(L)` and `θ(L)` make all eigenvalues of `A_o` less than one is false (`A_o` has the
eigenvalue `1`, and `θ` does not affect the eigenvalues of `A_z`); the state's first component
is `−log m_t − δ`; `E_t y_{1,t+j}` is `δ − σ₁²/2 + e_zA_z^{j+1}z_t`, not `δ + e_zA_z^jz_t`.
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `e·(C_z w) = (C_z′e)·w`. -/
theorem bz_dot_mulVec (e : ι → ℝ) (Cz : Matrix ι κ ℝ) (w : κ → ℝ) :
    e ⬝ᵥ (Cz *ᵥ w) = (Czᵀ *ᵥ e) ⬝ᵥ w := by
  rw [dotProduct_mulVec, mulVec_transpose]

/-- `|C_z′e|² = e C_zC_z′ e′`. -/
theorem bz_norm_sq (e : ι → ℝ) (Cz : Matrix ι κ ℝ) :
    (Czᵀ *ᵥ e) ⬝ᵥ (Czᵀ *ᵥ e) = e ⬝ᵥ ((Cz * Czᵀ) *ᵥ e) := by
  rw [← mulVec_mulVec, bz_dot_mulVec e Cz (Czᵀ *ᵥ e)]

/-- LS, (14.C.2), p. 603: `log E_t m_{t+1} = −δ − e_zA_z z_t + e_zC_zC_z′e_z′/2`. -/
theorem eq_14_C_2 {w : κ → Ω → ℝ} (hind : iIndepFun w P)
    (hlaw : ∀ k, HasLaw (w k) (gaussianReal 0 1) P) (δ : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ)
    (Cz : Matrix ι κ ℝ) :
    Real.log (∫ ω, Real.exp (-δ - e ⬝ᵥ (Az *ᵥ z + Cz *ᵥ fun k => w k ω)) ∂P) =
      -δ - e ⬝ᵥ (Az *ᵥ z) + e ⬝ᵥ ((Cz * Czᵀ) *ᵥ e) / 2 := by
  have h : ∀ ω, -δ - e ⬝ᵥ (Az *ᵥ z + Cz *ᵥ fun k => w k ω) =
      (-δ - e ⬝ᵥ (Az *ᵥ z)) + (-(Czᵀ *ᵥ e)) ⬝ᵥ fun k => w k ω := by
    intro ω
    rw [dotProduct_add, bz_dot_mulVec e Cz, neg_dotProduct]
    ring
  simp only [h]
  rw [affine_integral_exp hind hlaw, Real.log_exp, neg_dotProduct, dotProduct_neg, neg_neg,
    bz_norm_sq]

/-- LS, p. 603, the mapping into the §14.11.2 model (corrected): with `δ₁ = A_z′e_z′`,
`λ₀ = C_z′e_z′`, `λ_z = 0` and `δ₀ = δ − λ₀′λ₀/2`, the exponential quadratic discount factor
`−(δ₀ + δ₁′z) − λ₀′λ₀/2 − λ₀′w′` equals `−δ − e_z(A_z z + C_z w′)`. -/
theorem bz_mapping (δ : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (w : κ → ℝ) :
    -((δ - (Czᵀ *ᵥ e) ⬝ᵥ (Czᵀ *ᵥ e) / 2) + (Azᵀ *ᵥ e) ⬝ᵥ z) -
        (Czᵀ *ᵥ e) ⬝ᵥ (Czᵀ *ᵥ e) / 2 - (Czᵀ *ᵥ e) ⬝ᵥ w =
      -δ - e ⬝ᵥ (Az *ᵥ z + Cz *ᵥ w) := by
  rw [dotProduct_add, bz_dot_mulVec e Cz w, bz_dot_mulVec e Az z]
  ring

variable [DecidableEq ι]

/-- `S_j = I + A_z + ⋯ + A_z^{j−1}`. -/
def bz_S (Az : Matrix ι ι ℝ) (j : ℕ) : Matrix ι ι ℝ := ∑ l ∈ Finset.range j, Az ^ l

/-- The state path `z_{t+j}` driven by the shocks `W i = w_{t+1+i}`: `z_{t+j+1} = A_z z_{t+j} +
C_z W j` (14.C.1b). -/
def bz_path (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (z : ι → ℝ) (W : ℕ → κ → ℝ) : ℕ → ι → ℝ
  | 0 => z
  | j + 1 => Az *ᵥ bz_path Az Cz z W j + Cz *ᵥ W j

/-- LS, p. 603: iterating (14.C.1b), `z_{t+j} = A_z^jz_t + ∑_{i<j} A_z^{j−1−i}C_z w_{t+1+i}`. -/
theorem bz_path_eq (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (z : ι → ℝ) (W : ℕ → κ → ℝ)
    (j : ℕ) :
    bz_path Az Cz z W j = Az ^ j *ᵥ z + ∑ i ∈ Finset.range j, (Az ^ (j - 1 - i) * Cz) *ᵥ W i := by
  induction j with
  | zero => simp [bz_path]
  | succ j ih =>
    rw [bz_path, ih, mulVec_add, mulVec_mulVec, ← pow_succ', mulVec_sum, Finset.sum_range_succ,
      add_assoc]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
      congr 3
      omega
    · simp

/-- LS, (14.C.3), p. 603: `∑_{j=1}^n e_z z_{t+j} = e_z(A_z + ⋯ + A_z^n)z_t +
∑_{i<n} e_z S_{n−i} C_z w_{t+1+i}` with `S_k = I + ⋯ + A_z^{k−1}`; hence
`−∑_{j=1}^n log m_{t+j} = nδ + ∑_{j=1}^n e_z z_{t+j}`. -/
theorem eq_14_C_3 (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (e z : ι → ℝ) (W : ℕ → κ → ℝ)
    (n : ℕ) :
    ∑ j ∈ Finset.range n, e ⬝ᵥ bz_path Az Cz z W (j + 1) =
      e ⬝ᵥ ((∑ j ∈ Finset.range n, Az ^ (j + 1)) *ᵥ z) +
        ∑ i ∈ Finset.range n, e ⬝ᵥ ((bz_S Az (n - i) * Cz) *ᵥ W i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, bz_path_eq, Finset.sum_range_succ (fun j => Az ^ (j + 1)),
      add_mulVec, dotProduct_add, dotProduct_add, dotProduct_sum]
    have hsplit : ∀ i ∈ Finset.range (n + 1), e ⬝ᵥ ((bz_S Az (n + 1 - i) * Cz) *ᵥ W i) =
        e ⬝ᵥ ((bz_S Az (n - i) * Cz) *ᵥ W i) + e ⬝ᵥ ((Az ^ (n + 1 - 1 - i) * Cz) *ᵥ W i) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [show n + 1 - i = (n - i) + 1 by omega, bz_S, Finset.sum_range_succ, ← bz_S,
        Matrix.add_mul,
        add_mulVec, dotProduct_add, show n + 1 - 1 - i = n - i by omega]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_range_succ
      (fun i => e ⬝ᵥ ((bz_S Az (n - i) * Cz) *ᵥ W i))]
    simp only [Nat.sub_self, bz_S, Finset.range_zero, Finset.sum_empty, Matrix.zero_mul,
      zero_mulVec, dotProduct_zero, add_zero]
    ring

/-- LS, (14.C.4), p. 603: `u_j = C_z′S_j′e_z′`, so that `e_zS_jC_zC_z′S_j′e_z′ = u_j·u_j`. -/
def bz_u (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (e : ι → ℝ) (j : ℕ) : κ → ℝ :=
  Czᵀ *ᵥ ((bz_S Az j)ᵀ *ᵥ e)

/-- LS, (14.C.4b)–(14.C.4c), p. 603: `σ_n² = ∑_{j=1}^n e_zS_jC_zC_z′S_j′e_z′`. -/
def bz_sigma2 (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (e : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, bz_u Az Cz e (j + 1) ⬝ᵥ bz_u Az Cz e (j + 1)

/-- `u_j·u_j = e_z S_jC_zC_z′S_j′ e_z′`. -/
theorem bz_u_sq (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (e : ι → ℝ) (j : ℕ) :
    bz_u Az Cz e j ⬝ᵥ bz_u Az Cz e j =
      e ⬝ᵥ ((bz_S Az j * Cz * Czᵀ * (bz_S Az j)ᵀ) *ᵥ e) := by
  unfold bz_u
  rw [bz_norm_sq, ← bz_dot_mulVec e (bz_S Az j) ((Cz * Czᵀ) *ᵥ ((bz_S Az j)ᵀ *ᵥ e)),
    mulVec_mulVec, mulVec_mulVec]
  simp only [Matrix.mul_assoc]

/-- LS, (14.C.4b), p. 603: `σ₁² = e_zC_zC_z′e_z′`. -/
theorem eq_14_C_4b (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (e : ι → ℝ) :
    bz_sigma2 Az Cz e 1 = e ⬝ᵥ ((Cz * Czᵀ) *ᵥ e) := by
  simp [bz_sigma2, bz_u, bz_S, bz_norm_sq]

/-- LS, (14.C.4c), p. 603: `σ_{n+1}² = σ_n² + e_z(I + ⋯ + A_z^n)C_zC_z′(I + ⋯ + A_z^n)′e_z′`. -/
theorem eq_14_C_4c (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (e : ι → ℝ) (n : ℕ) :
    bz_sigma2 Az Cz e (n + 1) = bz_sigma2 Az Cz e n +
      e ⬝ᵥ ((bz_S Az (n + 1) * Cz * Czᵀ * (bz_S Az (n + 1))ᵀ) *ᵥ e) := by
  rw [bz_sigma2, Finset.sum_range_succ, ← bz_sigma2, bz_u_sq]

/-- The shocks of periods `t+1, …, t+n` as a sequence (zero beyond `n`). -/
noncomputable def bz_W {n : ℕ} (w : Fin n × κ → Ω → ℝ) (ω : Ω) : ℕ → κ → ℝ :=
  fun i k => if h : i < n then w (⟨i, h⟩, k) ω else 0

/-- LS, (14.C.3)–(14.C.4), p. 603: the conditional distribution of `log m_{t+1} + ⋯ +
log m_{t+n}` is `N(µ_{nt}, σ_n²)`; in particular
`log E_t[m_{t+1}⋯m_{t+n}] = µ_{nt} + σ_n²/2` with
`µ_{nt} = −[nδ + e_z(A_z + ⋯ + A_z^n)z_t]`. -/
theorem eq_14_C_4 {n : ℕ} {w : Fin n × κ → Ω → ℝ} (hind : iIndepFun w P)
    (hlaw : ∀ p, HasLaw (w p) (gaussianReal 0 1) P) (δ : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ)
    (Cz : Matrix ι κ ℝ) :
    Real.log (∫ ω, Real.exp (∑ j ∈ Finset.range n,
        (-δ - e ⬝ᵥ bz_path Az Cz z (bz_W w ω) (j + 1))) ∂P) =
      -(n * δ + e ⬝ᵥ ((∑ j ∈ Finset.range n, Az ^ (j + 1)) *ᵥ z)) +
        bz_sigma2 Az Cz e n / 2 := by
  set a : Fin n × κ → ℝ := fun p => bz_u Az Cz e (n - p.1) p.2
  have hshock : ∀ ω, ∑ i ∈ Finset.range n, e ⬝ᵥ ((bz_S Az (n - i) * Cz) *ᵥ bz_W w ω i) =
      ∑ p, a p * w p ω := by
    intro ω
    rw [← Fin.sum_univ_eq_sum_range (fun i => e ⬝ᵥ ((bz_S Az (n - i) * Cz) *ᵥ bz_W w ω i)),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mulVec_mulVec, bz_dot_mulVec e (bz_S Az (n - i)) (Cz *ᵥ bz_W w ω i),
      bz_dot_mulVec ((bz_S Az (n - i))ᵀ *ᵥ e) Cz (bz_W w ω i)]
    simp only [dotProduct, bz_W, i.isLt, ↓reduceDIte, Fin.eta, a, bz_u]
  have hexp : ∀ ω, ∑ j ∈ Finset.range n, (-δ - e ⬝ᵥ bz_path Az Cz z (bz_W w ω) (j + 1)) =
      -(n * δ + e ⬝ᵥ ((∑ j ∈ Finset.range n, Az ^ (j + 1)) *ᵥ z)) + ∑ p, (-a p) * w p ω := by
    intro ω
    rw [Finset.sum_sub_distrib, eq_14_C_3, hshock]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, neg_mul,
      Finset.sum_neg_distrib]
    ring
  simp only [hexp]
  rw [lognormal_integral_exp_shocks hind hlaw, Real.log_exp]
  congr 2
  rw [Fintype.sum_prod_type]
  simp only [neg_sq, a]
  rw [bz_sigma2, ← Finset.sum_range_reflect]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ k, bz_u Az Cz e (n - i) k ^ 2) n]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show n - 1 - j + 1 = n - j by omega]
  simp only [dotProduct, sq]

/-- LS, (14.C.5), p. 604: the yield `y_t(n) = −n^{−1}log E_t[m_{t+1}⋯m_{t+n}]` is
`δ − σ_n²/(2n) + n^{−1}e_z(A_z + ⋯ + A_z^n)z_t`. -/
theorem eq_14_C_5 {n : ℕ} (hn : n ≠ 0) {w : Fin n × κ → Ω → ℝ} (hind : iIndepFun w P)
    (hlaw : ∀ p, HasLaw (w p) (gaussianReal 0 1) P) (δ : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ)
    (Cz : Matrix ι κ ℝ) :
    -Real.log (∫ ω, Real.exp (∑ j ∈ Finset.range n,
        (-δ - e ⬝ᵥ bz_path Az Cz z (bz_W w ω) (j + 1))) ∂P) / n =
      δ - bz_sigma2 Az Cz e n / (2 * n) +
        e ⬝ᵥ ((∑ j ∈ Finset.range n, Az ^ (j + 1)) *ᵥ z) / n := by
  rw [eq_14_C_4 hind hlaw]
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  field_simp
  ring

omit [Fintype κ] in
/-- A coordinate of the shock sequence is integrable with mean zero. -/
theorem bz_W_mean [IsProbabilityMeasure P] {n : ℕ} {w : Fin n × κ → Ω → ℝ}
    (hlaw : ∀ p, HasLaw (w p) (gaussianReal 0 1) P) (i : ℕ) (k : κ) :
    Integrable (fun ω => bz_W w ω i k) P ∧ ∫ ω, bz_W w ω i k ∂P = 0 := by
  by_cases h : i < n
  · simp only [bz_W, h, ↓reduceDIte]
    have hl := hlaw (⟨i, h⟩, k)
    refine ⟨hl.integrable_comp (memLp_one_iff_integrable.1
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top)), ?_⟩
    rw [hl.integral_eq, integral_id_gaussianReal]
  · simp [bz_W, h]

/-- LS, p. 604: `E_t(−log m_{t+j}) = δ + e_zA_z^jz_t` (the shocks have mean zero). -/
theorem bz_expected_logm [IsProbabilityMeasure P] {n : ℕ} {w : Fin n × κ → Ω → ℝ}
    (hlaw : ∀ p, HasLaw (w p) (gaussianReal 0 1) P) (δ : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ)
    (Cz : Matrix ι κ ℝ) (j : ℕ) :
    ∫ ω, -(-δ - e ⬝ᵥ bz_path Az Cz z (bz_W w ω) j) ∂P = δ + e ⬝ᵥ (Az ^ j *ᵥ z) := by
  have e1 : ∀ ω, -(-δ - e ⬝ᵥ bz_path Az Cz z (bz_W w ω) j) =
      (δ + e ⬝ᵥ (Az ^ j *ᵥ z)) + ∑ i ∈ Finset.range j, ∑ k,
        ((Az ^ (j - 1 - i) * Cz)ᵀ *ᵥ e) k * bz_W w ω i k := by
    intro ω
    rw [bz_path_eq, dotProduct_add, dotProduct_sum, Finset.sum_congr rfl fun i _ =>
      bz_dot_mulVec e (Az ^ (j - 1 - i) * Cz) (bz_W w ω i)]
    simp only [dotProduct]
    ring
  simp only [e1]
  have hint : ∀ i k, Integrable (fun ω => ((Az ^ (j - 1 - i) * Cz)ᵀ *ᵥ e) k *
      bz_W w ω i k) P := fun i k => (bz_W_mean hlaw i k).1.const_mul _
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun k _ => hint i k), integral_const, integral_finsetSum _
    fun i _ => integrable_finsetSum _ fun k _ => hint i k]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  rw [Finset.sum_eq_zero fun i _ => by
    rw [integral_finsetSum _ fun k _ => hint i k]
    exact Finset.sum_eq_zero fun k _ => by
      rw [integral_const_mul, (bz_W_mean hlaw i k).2, mul_zero], add_zero]

/-- LS, p. 604 (corrected index): the one-period yield at `t + j`,
`y_{t+j}(1) = δ − σ₁²/2 + e_zA_z z_{t+j}` (14.C.5), has
`E_t y_{t+j}(1) = δ − σ₁²/2 + e_zA_z^{j+1}z_t`. -/
theorem bz_expected_short_yield [IsProbabilityMeasure P] {n : ℕ} {w : Fin n × κ → Ω → ℝ}
    (hlaw : ∀ p, HasLaw (w p) (gaussianReal 0 1) P) (δ : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ)
    (Cz : Matrix ι κ ℝ) (j : ℕ) :
    ∫ ω, (δ - bz_sigma2 Az Cz e 1 / 2 + e ⬝ᵥ (Az *ᵥ bz_path Az Cz z (bz_W w ω) j)) ∂P =
      δ - bz_sigma2 Az Cz e 1 / 2 + e ⬝ᵥ (Az ^ (j + 1) *ᵥ z) := by
  have h := bz_expected_logm hlaw (δ - bz_sigma2 Az Cz e 1 / 2) (Azᵀ *ᵥ e) z Az Cz j
  have e1 : ∀ ω, e ⬝ᵥ (Az *ᵥ bz_path Az Cz z (bz_W w ω) j) =
      (Azᵀ *ᵥ e) ⬝ᵥ bz_path Az Cz z (bz_W w ω) j := fun ω => bz_dot_mulVec e Az _
  simp only [e1]
  have e2 : (Azᵀ *ᵥ e) ⬝ᵥ (Az ^ j *ᵥ z) = e ⬝ᵥ (Az ^ (j + 1) *ᵥ z) := by
    rw [← bz_dot_mulVec, mulVec_mulVec, ← pow_succ']
  rw [← e2, ← h]
  congr 1
  funext ω
  ring

/-- LS, (14.C.6), p. 604: the expectations-theory yield is the average over `j = 1, …, n` of
`δ + e_zA_z^jz_t = E_t(−log m_{t+j})`, and it differs from (14.C.5) by the variance term
`σ_n²/(2n)`. -/
theorem eq_14_C_6 {n : ℕ} (hn : n ≠ 0) (δ σ2 : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ) :
    (∑ j ∈ Finset.range n, (δ + e ⬝ᵥ (Az ^ (j + 1) *ᵥ z))) / n =
        δ + e ⬝ᵥ ((∑ j ∈ Finset.range n, Az ^ (j + 1)) *ᵥ z) / n ∧
      (δ - σ2 / (2 * n) + e ⬝ᵥ ((∑ j ∈ Finset.range n, Az ^ (j + 1)) *ᵥ z) / n) -
        (δ + e ⬝ᵥ ((∑ j ∈ Finset.range n, Az ^ (j + 1)) *ᵥ z) / n) = -(σ2 / (2 * n)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨?_, by ring⟩
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_mulVec,
    dotProduct_sum]
  field_simp

/-- LS, (14.C.6), p. 604 (printed form): `E_t y_{1,t+j} = δ + e_zA_z^jz_t` is off by one period
and drops `−σ₁²/2`: with one state, `A_z = 0`, `C_z = 1`, `e_z = 1`, `z_t = 0`, `j = 0`, the
expected one-period yield is `δ − 1/2`, not `δ`. -/
theorem bz_short_yield_printed_counterexample (δ : ℝ) :
    let Az : Matrix Unit Unit ℝ := 0
    let Cz : Matrix Unit Unit ℝ := 1
    let e : Unit → ℝ := fun _ => 1
    δ - bz_sigma2 Az Cz e 1 / 2 + e ⬝ᵥ (Az ^ (0 + 1) *ᵥ fun _ => 0) ≠
      δ + e ⬝ᵥ (Az ^ 0 *ᵥ fun _ => 0) := by
  intro Az Cz e
  rw [eq_14_C_4b]
  simp [Az, Cz, e, dotProduct]

omit [DecidableEq ι] in
/-- LS, §14.C.1, p. 605: if the state has mean zero, the mean yield is `E y_t(n) = δ −
σ_n²/(2n)`. -/
theorem bz_mean_yield [IsProbabilityMeasure P] {Z : Ω → ι → ℝ}
    (hZ : ∀ i, Integrable (fun ω => Z ω i) P) (hZ0 : ∀ i, ∫ ω, Z ω i ∂P = 0) (δ c : ℝ)
    (g : ι → ℝ) (M : Matrix ι ι ℝ) :
    ∫ ω, (δ - c + g ⬝ᵥ (M *ᵥ Z ω)) ∂P = δ - c := by
  have e1 : ∀ ω, δ - c + g ⬝ᵥ (M *ᵥ Z ω) = (δ - c) + ∑ i, (Mᵀ *ᵥ g) i * Z ω i := by
    intro ω
    rw [bz_dot_mulVec]
    rfl
  simp only [e1]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => (hZ i).const_mul _),
    integral_const, integral_finsetSum _ fun i _ => (hZ i).const_mul _]
  simp [integral_const_mul, hZ0]

/-- LS, §14.C.1, p. 605: the mean term structure rises from `j` to `j + 1` iff
`σ_{j+1}²/(j+1) < σ_j²/j`. -/
theorem bz_slope (δ s₁ s₂ : ℝ) (j : ℕ) :
    δ - s₁ / (2 * j) < δ - s₂ / (2 * (j + 1)) ↔ s₂ / (j + 1) < s₁ / j := by
  constructor <;> intro h
  · have : s₂ / (2 * (j + 1)) < s₁ / (2 * j) := by linarith
    rw [mul_comm 2, mul_comm 2, ← div_div, ← div_div] at this
    linarith
  · have : s₂ / (j + 1) / 2 < s₁ / j / 2 := by linarith
    rw [div_div, div_div, mul_comm _ (2 : ℝ), mul_comm _ (2 : ℝ)] at this
    linarith

/-- LS, (14.C.4) at `n = 2`: `σ₂² = u·u + (u + v)·(u + v)` with `u = C_z′e_z′`,
`v = C_z′A_z′e_z′`. -/
theorem bz_sigma2_two (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (e : ι → ℝ) :
    bz_sigma2 Az Cz e 2 = (Czᵀ *ᵥ e) ⬝ᵥ (Czᵀ *ᵥ e) +
      (Czᵀ *ᵥ e + Czᵀ *ᵥ (Azᵀ *ᵥ e)) ⬝ᵥ (Czᵀ *ᵥ e + Czᵀ *ᵥ (Azᵀ *ᵥ e)) := by
  have h1 : bz_u Az Cz e 1 = Czᵀ *ᵥ e := by simp [bz_u, bz_S]
  have h2 : bz_u Az Cz e 2 = Czᵀ *ᵥ e + Czᵀ *ᵥ (Azᵀ *ᵥ e) := by
    simp only [bz_u, bz_S, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      pow_one, transpose_add, transpose_one, add_mulVec, one_mulVec, mulVec_add]
  simp only [bz_sigma2, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    h1, h2]

/-- `cov(c₁ + a·ξ, c₂ + b·ξ) = a·b` for independent standard normal shocks. -/
theorem bz_cov_affine [IsProbabilityMeasure P] {ν : Type*} [Fintype ν] {ξ : ν → Ω → ℝ}
    (hind : iIndepFun ξ P) (hlaw : ∀ p, HasLaw (ξ p) (gaussianReal 0 1) P) (c₁ c₂ : ℝ)
    (a b : ν → ℝ) :
    cov[fun ω => c₁ + ∑ p, a p * ξ p ω, fun ω => c₂ + ∑ p, b p * ξ p ω; P] = ∑ p, a p * b p := by
  have hL : ∀ p, MemLp (ξ p) 2 P := fun p => (hlaw p).memLp (memLp_id_gaussianReal 2)
  have hI : ∀ c : ν → ℝ, Integrable (fun ω => ∑ p, c p * ξ p ω) P := fun c =>
    integrable_finsetSum _ fun p _ => ((hL p).integrable one_le_two).const_mul (c p)
  rw [covariance_const_add_left (hI a), covariance_const_add_right (hI b),
    lognormal_cov_shocks hind hlaw]

omit [DecidableEq ι] in
/-- The two log discount factors `log m_{t+1}`, `log m_{t+2}` written on the shocks
`ξ (0, ·) = w_{t+1}`, `ξ (1, ·) = w_{t+2}`. -/
theorem bz_logm_two (δ : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ)
    (ξ : Fin 2 × κ → ℝ) :
    -δ - e ⬝ᵥ (Az *ᵥ z + Cz *ᵥ fun k => ξ (0, k)) =
        (-δ - e ⬝ᵥ (Az *ᵥ z)) +
          ∑ p, (if p.1 = 0 then -(Czᵀ *ᵥ e) p.2 else 0) * ξ p ∧
      -δ - e ⬝ᵥ (Az *ᵥ (Az *ᵥ z + Cz *ᵥ fun k => ξ (0, k)) + Cz *ᵥ fun k => ξ (1, k)) =
        (-δ - e ⬝ᵥ (Az *ᵥ (Az *ᵥ z))) +
          ∑ p, (if p.1 = 0 then -(Czᵀ *ᵥ (Azᵀ *ᵥ e)) p.2 else -(Czᵀ *ᵥ e) p.2) * ξ p := by
  have h10 : ¬((1 : Fin 2) = 0) := by decide
  constructor
  · rw [dotProduct_add, bz_dot_mulVec e Cz, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [dotProduct, ↓reduceIte, h10, zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
      Finset.sum_neg_distrib]
    ring
  · rw [mulVec_add, dotProduct_add, dotProduct_add, bz_dot_mulVec e Cz,
      bz_dot_mulVec e Az (Cz *ᵥ _), bz_dot_mulVec (Azᵀ *ᵥ e) Cz, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    simp only [dotProduct, ↓reduceIte, h10, neg_mul, Finset.sum_neg_distrib]
    ring

omit [DecidableEq ι] in
/-- LS, p. 605: for the two-period shocks, `var_t log m_{t+1} = u·u`,
`var_t log m_{t+2} = u·u + v·v` and `cov_t(log m_{t+1}, log m_{t+2}) = u·v`
(`u = C_z′e_z′`, `v = C_z′A_z′e_z′`). -/
theorem bz_cov_logm [IsProbabilityMeasure P] {ξ : Fin 2 × κ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ p, HasLaw (ξ p) (gaussianReal 0 1) P) (δ : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ)
    (Cz : Matrix ι κ ℝ) :
    let m1 := fun ω => -δ - e ⬝ᵥ (Az *ᵥ z + Cz *ᵥ fun k => ξ (0, k) ω)
    let m2 := fun ω => -δ - e ⬝ᵥ (Az *ᵥ (Az *ᵥ z + Cz *ᵥ fun k => ξ (0, k) ω) +
      Cz *ᵥ fun k => ξ (1, k) ω)
    cov[m1, m1; P] = (Czᵀ *ᵥ e) ⬝ᵥ (Czᵀ *ᵥ e) ∧
      cov[m2, m2; P] = (Czᵀ *ᵥ e) ⬝ᵥ (Czᵀ *ᵥ e) +
        (Czᵀ *ᵥ (Azᵀ *ᵥ e)) ⬝ᵥ (Czᵀ *ᵥ (Azᵀ *ᵥ e)) ∧
      cov[m1, m2; P] = (Czᵀ *ᵥ e) ⬝ᵥ (Czᵀ *ᵥ (Azᵀ *ᵥ e)) := by
  intro m1 m2
  have h1 : m1 = fun ω => (-δ - e ⬝ᵥ (Az *ᵥ z)) +
      ∑ p, (if p.1 = 0 then -(Czᵀ *ᵥ e) p.2 else 0) * ξ p ω :=
    funext fun ω => (bz_logm_two δ e z Az Cz fun p => ξ p ω).1
  have h2 : m2 = fun ω => (-δ - e ⬝ᵥ (Az *ᵥ (Az *ᵥ z))) +
      ∑ p, (if p.1 = 0 then -(Czᵀ *ᵥ (Azᵀ *ᵥ e)) p.2 else -(Czᵀ *ᵥ e) p.2) * ξ p ω :=
    funext fun ω => (bz_logm_two δ e z Az Cz fun p => ξ p ω).2
  rw [h1, h2, bz_cov_affine hind hlaw, bz_cov_affine hind hlaw, bz_cov_affine hind hlaw]
  have h10 : ¬((1 : Fin 2) = 0) := by decide
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte, h10, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, dotProduct, neg_mul_neg]
  refine ⟨trivial, ?_, trivial⟩
  ring

/-- LS, (14.C.8), p. 605: `var_t(log m_{t+1} + log m_{t+2}) = var_t log m_{t+1} +
var_t log m_{t+2} + 2cov_t(log m_{t+1}, log m_{t+2})`, and this is `σ₂²` of (14.C.4). -/
theorem eq_14_C_8 [IsProbabilityMeasure P] {ξ : Fin 2 × κ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ p, HasLaw (ξ p) (gaussianReal 0 1) P) (δ : ℝ) (e z : ι → ℝ) (Az : Matrix ι ι ℝ)
    (Cz : Matrix ι κ ℝ) :
    let m1 := fun ω => -δ - e ⬝ᵥ (Az *ᵥ z + Cz *ᵥ fun k => ξ (0, k) ω)
    let m2 := fun ω => -δ - e ⬝ᵥ (Az *ᵥ (Az *ᵥ z + Cz *ᵥ fun k => ξ (0, k) ω) +
      Cz *ᵥ fun k => ξ (1, k) ω)
    cov[m1, m1; P] + cov[m2, m2; P] + 2 * cov[m1, m2; P] = bz_sigma2 Az Cz e 2 := by
  intro m1 m2
  obtain ⟨h1, h2, h3⟩ := bz_cov_logm hind hlaw δ e z Az Cz
  rw [h1, h2, h3, bz_sigma2_two]
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm (Czᵀ *ᵥ (Azᵀ *ᵥ e)) (Czᵀ *ᵥ e)]
  ring

/-- LS, p. 605: a mean term structure rising from one to two periods (`σ₁² > σ₂²/2`) can occur
only if `cov_t(log m_{t+1}, log m_{t+2}) < 0`: the log discount factor is negatively serially
correlated. -/
theorem bz_upward_slope_neg_cov [IsProbabilityMeasure P] {ξ : Fin 2 × κ → Ω → ℝ}
    (hind : iIndepFun ξ P) (hlaw : ∀ p, HasLaw (ξ p) (gaussianReal 0 1) P) (δ : ℝ)
    (e z : ι → ℝ) (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ)
    (h : bz_sigma2 Az Cz e 2 / 2 < bz_sigma2 Az Cz e 1) :
    cov[fun ω => -δ - e ⬝ᵥ (Az *ᵥ z + Cz *ᵥ fun k => ξ (0, k) ω),
      fun ω => -δ - e ⬝ᵥ (Az *ᵥ (Az *ᵥ z + Cz *ᵥ fun k => ξ (0, k) ω) +
        Cz *ᵥ fun k => ξ (1, k) ω); P] < 0 := by
  obtain ⟨-, -, h3⟩ := bz_cov_logm hind hlaw δ e z Az Cz
  rw [h3]
  rw [bz_sigma2_two, eq_14_C_4b, ← bz_norm_sq] at h
  have hv : 0 ≤ (Czᵀ *ᵥ (Azᵀ *ᵥ e)) ⬝ᵥ (Czᵀ *ᵥ (Azᵀ *ᵥ e)) :=
    Finset.sum_nonneg fun k _ => mul_self_nonneg _
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm (Czᵀ *ᵥ (Azᵀ *ᵥ e)) (Czᵀ *ᵥ e)]
    at h
  linarith

/-- LS, (14.C.7), p. 604: `A_o = diag(1, A_z)` on the augmented state `X = [1; z]`. -/
def bz_Ao (Az : Matrix ι ι ℝ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := fromBlocks 1 0 0 Az

/-- LS, (14.C.7), p. 604: the augmented state `X_t = [1; z_t]`. -/
def bz_X (z : ι → ℝ) : Unit ⊕ ι → ℝ := Sum.elim (fun _ => 1) z

/-- LS, (14.C.7), p. 604: `C = [0; C_z]`. -/
def bz_C (Cz : Matrix ι κ ℝ) : Matrix (Unit ⊕ ι) κ ℝ := fromRows 0 Cz

omit [DecidableEq ι] in
/-- LS, (14.C.7), p. 604: the state-space form `X_{t+1} = A_oX_t + Cw_{t+1}` reproduces
(14.C.1b), and each yield (and `log m_t`) is a linear function `G_n X_t` of the augmented state. -/
theorem eq_14_C_7 (Az : Matrix ι ι ℝ) (Cz : Matrix ι κ ℝ) (z : ι → ℝ) (w : κ → ℝ) :
    bz_Ao Az *ᵥ bz_X z + bz_C Cz *ᵥ w = bz_X (Az *ᵥ z + Cz *ᵥ w) ∧
      ∀ (a : ℝ) (g : ι → ℝ), Sum.elim (fun _ => a) g ⬝ᵥ bz_X z = a + g ⬝ᵥ z := by
  refine ⟨?_, fun a g => ?_⟩
  · funext x
    rcases x with u | i
    · simp [bz_Ao, bz_X, bz_C, fromBlocks_mulVec, fromRows_mulVec]
    · simp [bz_Ao, bz_X, bz_C, fromBlocks_mulVec, fromRows_mulVec]
  · simp [bz_X, dotProduct, Fintype.sum_sum_type]

omit [DecidableEq ι] in
/-- LS, p. 606 (printed error): `A_o` always has the eigenvalue `1` (eigenvector `[1; 0]`, the
constant state), so its eigenvalues are never all less than one in modulus. -/
theorem bz_Ao_eigenvalue_one (Az : Matrix ι ι ℝ) :
    bz_Ao Az *ᵥ bz_X 0 = bz_X 0 ∧ bz_X (0 : ι → ℝ) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · have := (eq_14_C_7 Az (0 : Matrix ι Unit ℝ) 0 0).1
    simpa [bz_C] using this
  · have := congrFun h (Sum.inl ())
    simp [bz_X] at this

/-- LS, §14.C.2, p. 606: Backus and Zin's `A_z` for the state
`[x_t, x_{t−1}, w_t, w_{t−1}, w_{t−2}]` (blocks `Fin 2 ⊕ Fin 3`). -/
def bz_Az (φ₁ φ₂ θ₁ θ₂ θ₃ σ : ℝ) : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ :=
  fromBlocks !![φ₁, φ₂; 1, 0] !![θ₁ * σ, θ₂ * σ, θ₃ * σ; 0, 0, 0] 0
    !![0, 0, 0; 1, 0, 0; 0, 1, 0]

/-- LS, §14.C.2, p. 606: the characteristic polynomial of Backus and Zin's `A_z` is
`(λ² − φ₁λ − φ₂)λ³`: its eigenvalues are `0` and the reciprocals of the zeros of `φ`, and do not
depend on `θ(L)`. -/
theorem bz_charpoly (φ₁ φ₂ θ₁ θ₂ θ₃ σ l : ℝ) :
    (l • (1 : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ) - bz_Az φ₁ φ₂ θ₁ θ₂ θ₃ σ).det =
      (l ^ 2 - φ₁ * l - φ₂) * l ^ 3 := by
  have h : l • (1 : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ) - bz_Az φ₁ φ₂ θ₁ θ₂ θ₃ σ =
      fromBlocks (l • 1 - !![φ₁, φ₂; 1, 0]) (-!![θ₁ * σ, θ₂ * σ, θ₃ * σ; 0, 0, 0]) 0
        (l • 1 - !![0, 0, 0; 1, 0, 0; 0, 1, 0]) := by
    rw [← fromBlocks_one, fromBlocks_smul, bz_Az, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [sub_eq_add_neg]
  rw [h, det_fromBlocks_zero₂₁, det_fin_two, det_fin_three]
  simp
  ring

/-- LS, §14.C.2, p. 606: with Backus and Zin's `φ(L) = 1 − 1.031253L + .073191L²`
(`φ₁ = 1.031253`, `φ₂ = −.073191`), every real eigenvalue of `A_z` lies in `(−1, 1)`, whatever
`θ(L)` and `σ`. -/
theorem bz_eigenvalues_lt_one (θ₁ θ₂ θ₃ σ l : ℝ)
    (h : (l • (1 : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ) -
      bz_Az 1.031253 (-0.073191) θ₁ θ₂ θ₃ σ).det = 0) : |l| < 1 := by
  rw [bz_charpoly] at h
  rcases mul_eq_zero.1 h with h | h
  · rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (l - 0.5)]
  · have : l = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h
    rw [this, abs_zero]
    norm_num

/-- LS, §14.C.3, p. 606: the zeros of Backus and Zin's `φ(z) = 1 − 1.031253z + .073191z²` are
real (positive discriminant) and exceed one in modulus. -/
theorem bz_phi_zeros :
    0 < (1.031253 : ℝ) ^ 2 - 4 * 0.073191 ∧
      ∀ x : ℝ, 1 - 1.031253 * x + 0.073191 * x ^ 2 = 0 → 1 < |x| := by
  refine ⟨by norm_num, fun x hx => ?_⟩
  by_contra hc
  rw [not_lt, abs_le] at hc
  nlinarith [mul_nonneg (sub_nonneg.2 hc.2) (by linarith : (0 : ℝ) ≤ x + 1)]

/-- LS, §14.C.3, p. 606: the real zeros of Backus and Zin's
`θ(z) = 1 − 1.031448z + .073011z² + .000322z³` exceed one in modulus. -/
theorem bz_theta_real_zeros (x : ℝ)
    (hx : 1 - 1.031448 * x + 0.073011 * x ^ 2 + 0.000322 * x ^ 3 = 0) : 1 < |x| := by
  by_contra hc
  rw [not_lt, abs_le] at hc
  have h1 : 0 ≤ 1 - x := by linarith [hc.2]
  have h2 : 0 ≤ x + 1 := by linarith [hc.1]
  nlinarith [mul_nonneg h1 h2, mul_nonneg (mul_nonneg h1 h2) h2, mul_nonneg h1 (sq_nonneg x)]

/-- LS, §14.C.2, p. 606 (printed error): with the first state labelled `log m_t` and
`e_z = [1 0 0 0 0]`, (14.C.1a) `log m_t = −δ − e_z z_t` forces `log m_t = −δ/2`, a constant: the
first state must be `x_t = −log m_t − δ`. -/
theorem bz_state_label_printed {δ lm s : ℝ} (hs : s = lm) (h : lm = -δ - s) : lm = -δ / 2 := by
  subst hs
  linarith

/-- LS, §14.C.2, pp. 605–606: with `x_t = −log m_t − δ`, the ARMA
`−φ(L)log m_{t+1} = φ(1)δ + θ(L)σw_{t+1}` is the first row of `z_{t+1} = A_zz_t + C_zw_{t+1}`:
`x_{t+1} = φ₁x_t + φ₂x_{t−1} + σw_{t+1} + θ₁σw_t + θ₂σw_{t−1} + θ₃σw_{t−2}`. -/
theorem bz_arma_state (δ φ₁ φ₂ θ₁ θ₂ θ₃ σ m₁ m₀ mm1 w₁ w₀ wm1 wm2 : ℝ) :
    -(m₁ - φ₁ * m₀ - φ₂ * mm1) = (1 - φ₁ - φ₂) * δ +
        σ * (w₁ + θ₁ * w₀ + θ₂ * wm1 + θ₃ * wm2) ↔
      (-m₁ - δ) = φ₁ * (-m₀ - δ) + φ₂ * (-mm1 - δ) + σ * w₁ + θ₁ * σ * w₀ + θ₂ * σ * wm1 +
        θ₃ * σ * wm2 := by
  constructor <;> intro h <;> linarith

/-- LS, §14.C.2, p. 606: the rows of `z' = A_zz + C_zw'` with `C_z = [σ 0 1 0 0]′`: the first
row is the ARMA recursion of `bz_arma_state`, the others shift the lags. -/
theorem bz_Az_rows (φ₁ φ₂ θ₁ θ₂ θ₃ σ w' : ℝ) (z : Fin 2 ⊕ Fin 3 → ℝ) :
    let z' := bz_Az φ₁ φ₂ θ₁ θ₂ θ₃ σ *ᵥ z + Sum.elim ![σ * w', 0] ![w', 0, 0]
    z' (Sum.inl 0) = φ₁ * z (Sum.inl 0) + φ₂ * z (Sum.inl 1) + θ₁ * σ * z (Sum.inr 0) +
        θ₂ * σ * z (Sum.inr 1) + θ₃ * σ * z (Sum.inr 2) + σ * w' ∧
      z' (Sum.inl 1) = z (Sum.inl 0) ∧ z' (Sum.inr 0) = w' ∧
      z' (Sum.inr 1) = z (Sum.inr 0) ∧ z' (Sum.inr 2) = z (Sum.inr 1) := by
  intro z'
  simp only [z', bz_Az, fromBlocks_mulVec, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, mulVec,
    dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Function.comp_apply]
  simp
  ring

end LS.AssetPricingEmpirics
