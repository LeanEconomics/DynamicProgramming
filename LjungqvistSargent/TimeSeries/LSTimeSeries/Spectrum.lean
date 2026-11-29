/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSTimeSeries.Jovanovic
import AKMMRealBusinessCycles.Spectral

/-!
# The spectrum

Ljungqvist and Sargent (LS), §2.11, pp. 68–72.

* (2.11.1) (`spec_density`): the spectral density matrix `S(ω) = Σ_τ C(τ)e^{−iωτ}` of a
  covariogram `C : ℤ → ℝ^{n×n}`; entrywise it is `2π` times AKMM's spectrum `specC`
  (`spec_density_apply`).
* The inversion formula (p. 69, beyond the text's proof; reusing AKMM, Appendix 14.A): for an
  absolutely summable covariogram, `C(τ) = (1/2π)∫_{−π}^{π} S(ω)e^{iωτ}dω` (`spec_inversion`),
  in particular `C(0) = (1/2π)∫S` (`spec_variance`); and `S(0) = Σ_τ C(τ)` (`spec_zero`).
* (2.11.2) (`eq_2_11_2`): for `x_{t+1} = Ax_t + Cw_{t+1}` with `A` stable and the stationary
  covariogram `C(τ) = A^τΣ∞`, `C(−τ) = Σ∞A'^τ` (`spec_cov`), the spectral density is
  `(I − Ae^{−iω})⁻¹CC'(I − A'e^{iω})⁻¹`. The proof sums the two Neumann series
  `Σ_k zᵏMᵏ = (I − zM)⁻¹` (`spec_neumann`) and uses the Lyapunov equation `Σ∞ = AΣ∞A' + CC'`.
* §2.11.1, corrections: for `(1 − .98L)y_t = (1 − .7L)w_t` (Figure 2.11.4) the impulse response
  after the first lag declines as `.98ʲ`, not `.99ʲ` (`spec_fig_2_11_4`); for `(1 − .8L⁴)y_t = w_t`
  (Figure 2.11.3) the spectrum `1/|1 − .8e^{−4iω}|²` peaks at `ω = 0` as well as at `π/2` and `π`
  (`spec_fig_2_11_3`).
* The squared gain of `1 ± L` (used in Exercise 2.15): `|1 + e^{−iω}|² = 2 + 2cos ω`,
  `|1 − e^{−iω}|² = 2 − 2cos ω` (`spec_normSq_one_add_exp`, `spec_normSq_one_sub_exp`).

**Departures.** (2.11.2) is proved for stable `A` (Condition A1); footnote 25's case of a unit
eigenvalue for the constant is not treated. The figures and their qualitative descriptions are
not formalised beyond the two corrections.
-/

namespace LS.TimeSeries

open Complex Matrix Filter Topology MeasureTheory

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### (2.11.1) and the inversion formula -/

/-- LS, (2.11.1), p. 69: the spectral density matrix `S(ω) = Σ_τ C(τ)e^{−iωτ}`. -/
noncomputable def spec_density (Cv : ℤ → Matrix n n ℝ) (ω : ℝ) : Matrix n n ℂ :=
  Matrix.of fun i j => ∑' τ : ℤ, (Cv τ i j : ℂ) * Complex.exp (((-(τ * ω) : ℝ) : ℂ) * I)

omit [Fintype n] [DecidableEq n] in
/-- Entrywise, `S(ω)` is `2π` times AKMM's spectrum `s(ω) = (1/2π)Σₖγₖe^{−ikω}`. -/
theorem spec_density_apply (Cv : ℤ → Matrix n n ℝ) (ω : ℝ) (i j : n) :
    spec_density Cv ω i j = (2 * Real.pi : ℂ) * AKMM.RealBusinessCycles.specC (fun τ => Cv τ i j) ω
    := by
  simp only [spec_density, of_apply, AKMM.RealBusinessCycles.specC]
  have : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_pos; exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rw [← mul_assoc, mul_one_div_cancel this, one_mul]

omit [Fintype n] [DecidableEq n] in
/-- LS, p. 69 (the Fourier inversion formula): if `Σ_τ |C_{ij}(τ)| < ∞`, then
`C_{ij}(τ) = (1/2π)∫_{−π}^{π} S_{ij}(ω)e^{iωτ}dω`. -/
theorem spec_inversion (Cv : ℤ → Matrix n n ℝ) (i j : n) (hs : Summable fun τ => |Cv τ i j|)
    (τ : ℤ) :
    ∫ ω in (-Real.pi)..Real.pi,
        (1 / (2 * Real.pi) : ℂ) * spec_density Cv ω i j * Complex.exp ((((τ : ℝ) * ω : ℝ) : ℂ) * I)
      = Cv τ i j := by
  have h := AKMM.RealBusinessCycles.appx_inversion (fun τ => Cv τ i j) hs τ
  rw [← h]
  congr 1

omit [Fintype n] [DecidableEq n] in
/-- LS, p. 69: setting `τ = 0`, `C(0) = (1/2π)∫_{−π}^{π} S(ω)dω`: the spectral density
decomposes the covariance across frequencies. -/
theorem spec_variance (Cv : ℤ → Matrix n n ℝ) (i j : n) (hs : Summable fun τ => |Cv τ i j|) :
    ∫ ω in (-Real.pi)..Real.pi, (1 / (2 * Real.pi) : ℂ) * spec_density Cv ω i j = Cv 0 i j := by
  have := spec_inversion Cv i j hs 0
  simpa using this

omit [Fintype n] [DecidableEq n] in
/-- LS, p. 69: at `ω = 0`, `S(0) = Σ_τ C(τ)`. -/
theorem spec_zero (Cv : ℤ → Matrix n n ℝ) (i j : n) :
    spec_density Cv 0 i j = ∑' τ : ℤ, (Cv τ i j : ℂ) := by
  simp [spec_density]

/-! ### Neumann series -/

/-- Entries of the powers of a stable matrix decay geometrically: `|(Mᵏ)ᵢⱼ| ≤ caᵏ`. -/
theorem spec_entry_bound {M : Matrix n n ℝ} (hM : lss_IsStable M) :
    ∃ c a : ℝ, 0 ≤ c ∧ 0 ≤ a ∧ a < 1 ∧ ∀ k i j, |(M ^ k) i j| ≤ c * a ^ k := by
  obtain ⟨c, a, ha0, ha1, hc, hd⟩ := Miao.PartialInformation.hasGeomDecay_of_isStableMatrix M hM
  refine ⟨c, a, hc, ha0, ha1, fun k i j => ?_⟩
  have h1 := hd k (Pi.single j 1)
  have h2 : (M ^ k *ᵥ Pi.single j (1 : ℝ)) i = (M ^ k) i j := by simp [mulVec_single]
  have h3 : ‖(Pi.single j (1 : ℝ) : n → ℝ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2
    fun l => by by_cases h : l = j <;> simp [h]
  calc |(M ^ k) i j| = ‖(M ^ k *ᵥ Pi.single j (1 : ℝ)) i‖ := by rw [h2, Real.norm_eq_abs]
    _ ≤ ‖M ^ k *ᵥ Pi.single j (1 : ℝ)‖ := norm_le_pi_norm _ i
    _ ≤ c * a ^ k * ‖(Pi.single j (1 : ℝ) : n → ℝ)‖ := h1
    _ ≤ c * a ^ k := by
        have : 0 ≤ c * a ^ k := mul_nonneg hc (pow_nonneg ha0 k)
        nlinarith

/-- The Neumann series of the resolvent: if `|(Mᵏ)ᵢⱼ| ≤ caᵏ` with `a < 1` and `‖z‖ ≤ 1`, then
`T = Σₖ zᵏMᵏ` (entrywise) satisfies `(I − zM)T = I`. -/
theorem spec_neumann {M : Matrix n n ℝ} {c a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb : ∀ k i j, |(M ^ k) i j| ≤ c * a ^ k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∀ i j, Summable fun k : ℕ => z ^ k * ((M ^ k) i j : ℂ)) ∧
      (1 - z • M.map Complex.ofRealHom) *
        Matrix.of (fun i j => ∑' k : ℕ, z ^ k * ((M ^ k) i j : ℂ)) = 1 := by
  have hs : ∀ i j, Summable fun k : ℕ => z ^ k * ((M ^ k) i j : ℂ) := fun i j =>
    Summable.of_norm_bounded ((summable_geometric_of_lt_one ha0 ha1).mul_left c) fun k => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc ‖z‖ ^ k * |(M ^ k) i j| ≤ 1 * (c * a ^ k) :=
            mul_le_mul (pow_le_one₀ (norm_nonneg z) hz) (hb k i j) (abs_nonneg _) zero_le_one
        _ = c * a ^ k := one_mul _
  refine ⟨hs, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, of_apply,
    smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ l, (1 : Matrix n n ℂ) i l * ∑' k : ℕ, z ^ k * ((M ^ k) l j : ℂ) =
      ∑' k : ℕ, z ^ k * ((M ^ k) i j : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [one_apply, Ne.symm hb]
    · simp
  have h2 : ∑ l, z * (Complex.ofRealHom (M i l)) * ∑' k : ℕ, z ^ k * ((M ^ k) l j : ℂ) =
      ∑' k : ℕ, z ^ (k + 1) * ((M ^ (k + 1)) i j : ℂ) := by
    have e : ∀ l, z * (Complex.ofRealHom (M i l)) * ∑' k : ℕ, z ^ k * ((M ^ k) l j : ℂ) =
        ∑' k : ℕ, z ^ (k + 1) * ((M i l : ℂ) * ((M ^ k) l j : ℂ)) := fun l => by
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      simp only [Complex.ofRealHom_eq_coe, pow_succ]
      ring
    rw [Finset.sum_congr rfl fun l _ => e l, ← Summable.tsum_finsetSum]
    · refine tsum_congr fun k => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [pow_succ' M k, Matrix.mul_apply]
      push_cast
      rfl
    · intro l _
      refine ((hs l j).mul_left (z * (M i l : ℂ))).congr fun k => ?_
      ring
  rw [h1, h2, (hs i j).tsum_eq_zero_add]
  rw [add_sub_cancel_right]
  by_cases hij : i = j
  · subst hij; simp
  · simp [one_apply, hij]

/-! ### (2.11.2) -/

/-- The stationary covariogram of `x_{t+1} = Ax_t + Cw_{t+1}` (LS, (2.4.11), p. 47):
`C(τ) = A^τΣ∞` for `τ ≥ 0` and `C(τ) = Σ∞(A')^{−τ}` for `τ < 0`. -/
def spec_cov (A Sg : Matrix n n ℝ) (τ : ℤ) : Matrix n n ℝ :=
  if 0 ≤ τ then A ^ τ.toNat * Sg else Sg * Aᵀ ^ (-τ).toNat

/-- The algebra behind (2.11.2), part 1. -/
theorem spec_alg0 {X Y Sc : Matrix n n ℂ} (hX : IsUnit X.det) (hY : IsUnit Y.det) :
    X⁻¹ * (Sc * Y + X * Sc - X * Sc * Y) * Y⁻¹ = X⁻¹ * Sc + Sc * (Y⁻¹ - 1) := by
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hY, Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_left _ _ hX]
  abel

/-- The algebra behind (2.11.2), part 2: with `zw = 1` and `Σ = AΣB + P`,
`(I − zA)⁻¹Σ + Σ((I − wB)⁻¹ − I) = (I − zA)⁻¹P(I − wB)⁻¹`. -/
theorem spec_alg {Sc Ac Bc P : Matrix n n ℂ} {z w : ℂ} (hzw : z * w = 1)
    (hS : Sc = Ac * Sc * Bc + P) (hX : IsUnit (1 - z • Ac).det) (hY : IsUnit (1 - w • Bc).det) :
    (1 - z • Ac)⁻¹ * Sc + Sc * ((1 - w • Bc)⁻¹ - 1) =
      (1 - z • Ac)⁻¹ * P * (1 - w • Bc)⁻¹ := by
  rw [← spec_alg0 hX hY]
  congr 2
  have hP : P = Sc - Ac * Sc * Bc := eq_sub_of_add_eq' hS.symm
  rw [hP]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, smul_sub, mul_comm w z, hzw, one_smul, Matrix.mul_assoc]
  abel

/-- The nonnegative lags of the spectral sum. -/
theorem spec_pos_hasSum (A Sg : Matrix n n ℝ) (ω : ℝ) (i j : n)
    (hsz : ∀ i l, Summable fun m : ℕ => Complex.exp (-(ω * I)) ^ m * ((A ^ m) i l : ℂ)) :
    HasSum (fun m : ℕ => ((spec_cov A Sg (m : ℤ)) i j : ℂ) *
        Complex.exp (((-((m : ℤ) * ω) : ℝ) : ℂ) * I))
      (∑ l, (∑' m : ℕ, Complex.exp (-(ω * I)) ^ m * ((A ^ m) i l : ℂ)) * (Sg l j : ℂ)) := by
  have e : ∀ m : ℕ, ((spec_cov A Sg (m : ℤ)) i j : ℂ) *
      Complex.exp (((-((m : ℤ) * ω) : ℝ) : ℂ) * I) =
      ∑ l, Complex.exp (-(ω * I)) ^ m * ((A ^ m) i l : ℂ) * (Sg l j : ℂ) := fun m => by
    have hexp : Complex.exp (((-((m : ℤ) * ω) : ℝ) : ℂ) * I) = Complex.exp (-(ω * I)) ^ m := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp only [spec_cov, Nat.cast_nonneg, ite_true, Int.toNat_natCast, mul_apply, hexp]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [e]
  exact hasSum_sum fun l _ => ((hsz i l).hasSum.mul_right _)

/-- The negative lags of the spectral sum. -/
theorem spec_neg_hasSum (A Sg : Matrix n n ℝ) (ω : ℝ) (i j : n)
    (hsw : ∀ l j, Summable fun m : ℕ => Complex.exp (ω * I) ^ m * (((Aᵀ) ^ m) l j : ℂ)) :
    HasSum (fun m : ℕ => ((spec_cov A Sg (-((m : ℤ) + 1))) i j : ℂ) *
        Complex.exp (((-((-((m : ℤ) + 1) : ℤ) * ω) : ℝ) : ℂ) * I))
      (∑ l, (Sg i l : ℂ) *
        ∑' m : ℕ, Complex.exp (ω * I) ^ (m + 1) * (((Aᵀ) ^ (m + 1)) l j : ℂ)) := by
  have e : ∀ m : ℕ, ((spec_cov A Sg (-((m : ℤ) + 1))) i j : ℂ) *
      Complex.exp (((-((-((m : ℤ) + 1) : ℤ) * ω) : ℝ) : ℂ) * I) =
      ∑ l, (Sg i l : ℂ) * (Complex.exp (ω * I) ^ (m + 1) * (((Aᵀ) ^ (m + 1)) l j : ℂ)) :=
        fun m => by
    have hexp : Complex.exp (((-((-((m : ℤ) + 1) : ℤ) * ω) : ℝ) : ℂ) * I) =
        Complex.exp (ω * I) ^ (m + 1) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hnn : ¬ (0 ≤ -((m : ℤ) + 1)) := by omega
    have htn : (-(-((m : ℤ) + 1))).toNat = m + 1 := by omega
    simp only [spec_cov, hnn, ite_false, htn, mul_apply, hexp]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [e]
  exact hasSum_sum fun l _ => (((summable_nat_add_iff 1).2 (hsw l j)).hasSum.mul_left _)

/-- The entries of `TΣ + Σ(T' − I)` with the two Neumann series `T`, `T'`. -/
theorem spec_match (A Sg : Matrix n n ℝ) (ω : ℝ)
    (hsw : ∀ l j, Summable fun m : ℕ => Complex.exp (ω * I) ^ m * (((Aᵀ) ^ m) l j : ℂ))
    (i j : n) :
    ((Matrix.of fun i j => ∑' m : ℕ, Complex.exp (-(ω * I)) ^ m * ((A ^ m) i j : ℂ)) *
        Sg.map Complex.ofRealHom + Sg.map Complex.ofRealHom *
          ((Matrix.of fun i j => ∑' m : ℕ, Complex.exp (ω * I) ^ m * (((Aᵀ) ^ m) i j : ℂ)) - 1))
        i j =
      ∑ l, (∑' m : ℕ, Complex.exp (-(ω * I)) ^ m * ((A ^ m) i l : ℂ)) * (Sg l j : ℂ) +
        ∑ l, (Sg i l : ℂ) *
          ∑' m : ℕ, Complex.exp (ω * I) ^ (m + 1) * (((Aᵀ) ^ (m + 1)) l j : ℂ) := by
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.sub_apply, of_apply, Matrix.map_apply, (hsw l j).tsum_eq_zero_add]
  congr 1
  by_cases hlj : l = j
  · subst hlj; simp
  · simp [one_apply, hlj]

/-- LS, (2.11.2), p. 69: for stable `A` and `Σ∞ = AΣ∞A' + CC'`, the spectral density of the
stationary distribution of (2.4.1) is `S(ω) = (I − Ae^{−iω})⁻¹CC'(I − A'e^{iω})⁻¹`. -/
theorem eq_2_11_2 {k : Type*} [Fintype k] {A : Matrix n n ℝ} (hA : lss_IsStable A)
    (C : Matrix n k ℝ) {Sg : Matrix n n ℝ} (hSg : Sg = A * Sg * Aᵀ + C * Cᵀ) (ω : ℝ) :
    spec_density (spec_cov A Sg) ω =
      (1 - Complex.exp (-(ω * I)) • A.map Complex.ofRealHom)⁻¹ *
        (C * Cᵀ).map Complex.ofRealHom *
          (1 - Complex.exp (ω * I) • Aᵀ.map Complex.ofRealHom)⁻¹ := by
  obtain ⟨c, a, -, ha0, ha1, hb⟩ := spec_entry_bound hA
  have hbT : ∀ k i j, |((Aᵀ) ^ k) i j| ≤ c * a ^ k := fun k i j => by
    rw [← transpose_pow, transpose_apply]; exact hb k j i
  have hzn : ‖Complex.exp (-(ω * I))‖ = 1 := by
    rw [show -(ω * I) = ((-ω : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hwn : ‖Complex.exp (ω * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I ω
  have hzw : Complex.exp (-(ω * I)) * Complex.exp (ω * I) = 1 := by
    rw [← Complex.exp_add]; simp
  obtain ⟨hsz, hTz⟩ := spec_neumann ha0 ha1 hb hzn.le
  obtain ⟨hsw, hTw⟩ := spec_neumann ha0 ha1 hbT hwn.le
  have hXu := Matrix.isUnit_det_of_right_inverse hTz
  have hYu := Matrix.isUnit_det_of_right_inverse hTw
  have hSc : Sg.map Complex.ofRealHom = A.map Complex.ofRealHom * Sg.map Complex.ofRealHom *
      Aᵀ.map Complex.ofRealHom + (C * Cᵀ).map Complex.ofRealHom := by
    conv_lhs => rw [hSg]
    rw [Matrix.map_add _ (fun a b => map_add Complex.ofRealHom a b), Matrix.map_mul,
      Matrix.map_mul]
  rw [← spec_alg hzw hSc hXu hYu, Matrix.inv_eq_right_inv hTz, Matrix.inv_eq_right_inv hTw]
  ext i j
  rw [spec_match A Sg ω hsw i j]
  simp only [spec_density, of_apply]
  exact (HasSum.of_nat_of_neg_add_one
    (f := fun τ : ℤ => ((spec_cov A Sg τ) i j : ℂ) * Complex.exp (((-(τ * ω) : ℝ) : ℂ) * I))
    (spec_pos_hasSum A Sg ω i j hsz) (spec_neg_hasSum A Sg ω i j hsw)).tsum_eq

/-! ### Examples of §2.11.1: two corrections -/

/-- The impulse response of `(1 − .98L)y_t = (1 − .7L)w_t`: `h₀ = 1`, `h₁ = .98 − .7`,
`h_{j+1} = .98hⱼ` for `j ≥ 1`. -/
noncomputable def spec_h : ℕ → ℝ
  | 0 => 1
  | 1 => 0.98 - 0.7
  | j + 2 => 0.98 * spec_h (j + 1)

/-- Correction to p. 72 (Figure 2.11.4): `spec_h` is the impulse response of
`(1 − .98L)y_t = (1 − .7L)w_t` (it solves `hⱼ − .98h_{j−1} = δ_{j0} − .7δ_{j1}`), and after the
first lag it declines as `.98ʲ`: `hⱼ = .28·.98^{j−1}`, so `h_{j+1}/hⱼ = .98 ≠ .99` (printed). -/
theorem spec_fig_2_11_4 :
    spec_h 0 = 1 ∧ spec_h 1 - 0.98 * spec_h 0 = -0.7 ∧
      (∀ j, spec_h (j + 2) - 0.98 * spec_h (j + 1) = 0) ∧
      (∀ j, spec_h (j + 1) = 0.28 * 0.98 ^ j) ∧ ∀ j, spec_h (j + 2) ≠ 0.99 * spec_h (j + 1) := by
  have hclosed : ∀ j, spec_h (j + 1) = 0.28 * 0.98 ^ j := by
    intro j
    induction j with
    | zero => simp [spec_h]; norm_num
    | succ j ih => rw [spec_h, ih, pow_succ]; ring
  refine ⟨rfl, by simp [spec_h], fun j => by simp [spec_h], hclosed, fun j => ?_⟩
  rw [hclosed, hclosed, pow_succ]
  intro h
  have hp : (0 : ℝ) < 0.98 ^ j := by positivity
  nlinarith

/-- `|1 − ae^{−4iω}|² = 1 + a² − 2a cos 4ω`. -/
theorem spec_normSq_ar4 (a ω : ℝ) :
    Complex.normSq (1 - a * Complex.exp (-(4 * ω * I))) = 1 + a ^ 2 - 2 * a * Real.cos (4 * ω) := by
  have e : Complex.exp (-(4 * ω * I)) = Real.cos (4 * ω) - Real.sin (4 * ω) * I := by
    rw [show -(4 * ω * I) = ((-(4 * ω) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [e, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re,
    Complex.I_im]
  simp
  nlinarith [Real.sin_sq_add_cos_sq (4 * ω)]

/-- Correction to p. 72 (Figure 2.11.3): the spectrum `S(ω) = 1/|1 − .8e^{−4iω}|²` of
`(1 − .8L⁴)y_t = w_t` attains its maximum `25` at `ω = 0` as well as at `ω = π/2` and `ω = π`. -/
theorem spec_fig_2_11_3 :
    (∀ ω : ℝ, 1 / Complex.normSq (1 - 0.8 * Complex.exp (-(4 * ω * I))) ≤ 25) ∧
      1 / Complex.normSq (1 - 0.8 * Complex.exp (-(4 * (0 : ℝ) * I))) = 25 ∧
      1 / Complex.normSq (1 - 0.8 * Complex.exp (-(4 * (Real.pi / 2) * I))) = 25 ∧
      1 / Complex.normSq (1 - 0.8 * Complex.exp (-(4 * Real.pi * I))) = 25 := by
  have h8 : ((0.8 : ℝ) : ℂ) = (0.8 : ℂ) := by push_cast; rfl
  have hS : ∀ ω : ℝ, Complex.normSq (1 - 0.8 * Complex.exp (-(4 * ω * I))) =
      1 + 0.8 ^ 2 - 2 * 0.8 * Real.cos (4 * ω) := by
    intro ω; rw [← spec_normSq_ar4 0.8 ω, h8]
  refine ⟨fun ω => ?_, ?_, ?_, ?_⟩
  · rw [hS]
    have := Real.cos_le_one (4 * ω)
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  · have := hS 0; simp only [mul_zero, Real.cos_zero] at this
    rw [show (4 * (0 : ℝ) : ℂ) = 4 * ((0 : ℝ) : ℂ) by push_cast; ring] at *
    rw [this]; norm_num
  · rw [show (4 * (Real.pi / 2) : ℂ) = 4 * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, hS]
    rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.cos_two_pi]; norm_num
  · rw [show (4 * Real.pi : ℂ) = 4 * ((Real.pi : ℝ) : ℂ) by ring, hS]
    rw [show 4 * Real.pi = (2 : ℕ) * (2 * Real.pi) by push_cast; ring, Real.cos_nat_mul_two_pi]
    norm_num

/-- `|1 + e^{−iω}|² = 2 + 2cos ω` (the squared gain of a two-period moving sum). -/
theorem spec_normSq_one_add_exp (ω : ℝ) :
    Complex.normSq (1 + Complex.exp (-(ω * I))) = 2 + 2 * Real.cos ω := by
  rw [show -(ω * I) = ((-ω : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.mul_im]
  simp only [Real.cos_neg, Real.sin_neg]
  nlinarith [Real.sin_sq_add_cos_sq ω]

/-- `|1 − e^{−iω}|² = 2 − 2cos ω` (the squared gain of the first difference). -/
theorem spec_normSq_one_sub_exp (ω : ℝ) :
    Complex.normSq (1 - Complex.exp (-(ω * I))) = 2 - 2 * Real.cos ω := by
  rw [show -(ω * I) = ((-ω : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
  simp only [Real.cos_neg, Real.sin_neg]
  nlinarith [Real.sin_sq_add_cos_sq ω]

end LS.TimeSeries
