/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSTimeSeries.Spectrum
import Mathlib.Analysis.Convex.Jensen

/-!
# The LQ permanent income model

Ljungqvist and Sargent (LS), §2.12, pp. 72–82, proved locally.

The endowment is `z_{t+1} = A z_t + C w_{t+1}`, `y_t = U·z_t` (2.12.3); the budget constraint
is `c_t + b_t = β b_{t+1} + y_t` (2.12.2, with `R⁻¹ = β`). `M` is any left inverse of
`I − βA`, i.e. `M = (I − βA)⁻¹` (it exists when `βA` is stable, `pih_pv`).

* (2.12.7) (`pih_forward_finite`, `eq_2_12_7`): solving the budget constraint forward,
  `b_t = Σ_{j<T} βʲ(y_{t+j} − c_{t+j}) + β^T b_{t+T}`, and `b_t = Σⱼ βʲ(y_{t+j} − c_{t+j})`
  when `β^T b_{t+T} → 0`.
* (2.12.8)–(2.12.10) (`eq_2_12_8_iff_9`, `eq_2_12_10`): the equivalent forms of the
  consumption rule `c_t = (1 − β)(W_t − b_t)`, `W_t = E_tΣβʲy_{t+j}`.
* The perfect-foresight uniqueness behind (2.12.4) and (2.12.28) (`pih_unique_jump`): along a
  constant-consumption (Euler) path, `β^T b_T → 0` if and only if `c = (1 − β)(W_0 − b_0)`.
* The expected present values on p. 77 (`pih_pv`): `Σⱼ βʲAʲv = (I − βA)⁻¹v` for stable `βA`.
* (2.12.18) (`pih_z`, `pih_c`, `pih_b`): the decision rule. It satisfies the budget constraint
  (`pih_budget`), the consumption rule (2.12.9) (`eq_2_12_9`), the Euler equation (2.12.6)
  `E_t c_{t+1} = c_t` (`eq_2_12_6`), the random walk (2.12.18a) (`eq_2_12_18a`), the
  innovation formula (2.12.14)–(2.12.15) with `d(β) = Σβʲ U AʲC` (`eq_2_12_14`, `eq_2_12_15`),
  the debt equation (2.12.11) (`eq_2_12_11`), cointegration (2.12.19) (`eq_2_12_19`) and debt
  dynamics (2.12.20) (`eq_2_12_20`); the impulse response of `c` is a box (`pih_box`).
* §2.12.4 (`pih_var_linear`, `pih_var_tendsto`): the variance of `c_t` grows linearly in `t`.
* Examples 1 and 2 (`eq_2_12_21`, `eq_2_12_22`, `eq_2_12_23`, `eq_2_12_24`, `eq_2_12_25`).
* Footnote 30, corrected (`pih_fn30`, `pih_fn30_counterexample`): it is `u‴ > 0` (convex `u′`)
  that gives `E_t u′(c_{t+1}) ≥ u′(E_t c_{t+1})` and so `E_t c_{t+1} ≥ c_t`.

**Departures.** The conditional expectations `E_t` of the text are, for the linear state space,
the closed forms `E_t z_{t+j} = Aʲz_t` (2.4.17); the rule is verified along every shock path
and the Euler equation is the integral over `w_{t+1}`. The variance growth is the `(c, c)`
entry of the covariance recursion (2.4.11) for the state `(c_t, z_t)`. The invariant subspace
formula (2.12.28) is represented by the uniqueness theorem `pih_unique_jump`; its eigenvector
form is not formalised (and it is (5.5.11), not (5.5.12), that the text uses).
-/

namespace LS.TimeSeries

open Matrix Filter Topology MeasureTheory

/-! ### Solving the budget constraint forward -/

/-- LS, (2.12.7), p. 74 (finite horizon): the budget constraint `c_t + b_t = βb_{t+1} + y_t`
solved forward `T` periods. -/
theorem pih_forward_finite {β : ℝ} {b c y : ℕ → ℝ}
    (hbc : ∀ t, c t + b t = β * b (t + 1) + y t) (t T : ℕ) :
    b t = ∑ j ∈ Finset.range T, β ^ j * (y (t + j) - c (t + j)) + β ^ T * b (t + T) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [ih, Finset.sum_range_succ, show t + (T + 1) = t + T + 1 by ring, pow_succ]
    have := hbc (t + T)
    linear_combination (β ^ T) * this

/-- LS, (2.12.7), p. 74: if `β^T b_{t+T} → 0`, then `b_t = Σⱼ βʲ(y_{t+j} − c_{t+j})` (as the limit
of the partial sums). -/
theorem eq_2_12_7 {β : ℝ} {b c y : ℕ → ℝ} (hbc : ∀ t, c t + b t = β * b (t + 1) + y t) (t : ℕ)
    (hT : Tendsto (fun T => β ^ T * b (t + T)) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ j ∈ Finset.range T, β ^ j * (y (t + j) - c (t + j))) atTop
      (𝓝 (b t)) := by
  have h := (tendsto_const_nhds (x := b t)).sub hT
  rw [sub_zero] at h
  refine h.congr fun T => ?_
  rw [pih_forward_finite hbc t T]; ring

/-- LS, (2.12.8)–(2.12.9), p. 74: with `W = E_tΣβʲy_{t+j}`, `b = W − c/(1 − β)` if and only if
`c = (1 − β)(W − b)`. -/
theorem eq_2_12_8_iff_9 {β W b c : ℝ} (hβ : β < 1) :
    b = W - c / (1 - β) ↔ c = (1 - β) * (W - b) := by
  have h : (1 - β) ≠ 0 := by linarith
  constructor
  · intro e; rw [e]; field_simp; ring
  · intro e; rw [e]; field_simp; ring

/-- LS, (2.12.10), p. 74: with `β = 1/(1 + r)`, `1 − β = r/(1 + r)`, so (2.12.9) reads
`c = (r/(1 + r))(W − b)`. -/
theorem eq_2_12_10 {r W b : ℝ} (hr : 0 < r) :
    (1 - 1 / (1 + r)) * (W - b) = r / (1 + r) * (W - b) := by
  have : (1 + r) ≠ 0 := by linarith
  field_simp; ring

/-- LS, (2.12.4) and (2.12.28), pp. 73 and 81 (perfect-foresight form): along a path satisfying
the budget constraint with constant consumption `c` (the Euler equation (2.12.6) without
uncertainty) and endowment present value `W = Σⱼ βʲy_j`, the no-Ponzi limit `β^T b_T → 0`
holds if and only if `c = (1 − β)(W − b_0)`: the jump variable `c` is uniquely determined by
the state. -/
theorem pih_unique_jump {β c W : ℝ} {b y : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hbc : ∀ t, c + b t = β * b (t + 1) + y t)
    (hW : Tendsto (fun T => ∑ j ∈ Finset.range T, β ^ j * y j) atTop (𝓝 W)) :
    Tendsto (fun T => β ^ T * b T) atTop (𝓝 0) ↔ c = (1 - β) * (W - b 0) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hgeo : Tendsto (fun T => β ^ T) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1
  have key : ∀ T, β ^ T * b T =
      b 0 - ∑ j ∈ Finset.range T, β ^ j * y j + c * (1 - β ^ T) / (1 - β) := by
    intro T
    have h := pih_forward_finite (c := fun _ => c) hbc 0 T
    simp only [zero_add] at h
    have hg : ∑ j ∈ Finset.range T, β ^ j * (y j - c) =
        ∑ j ∈ Finset.range T, β ^ j * y j - c * ∑ j ∈ Finset.range T, β ^ j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hs : ∑ j ∈ Finset.range T, β ^ j = (1 - β ^ T) / (1 - β) := by
      have hb1 : β - 1 ≠ 0 := by linarith
      rw [geom_sum_eq (by linarith : β ≠ 1), div_eq_div_iff hb1 h1]; ring
    rw [hg, hs] at h
    field_simp at h ⊢
    linarith
  have hlim : Tendsto (fun T => β ^ T * b T) atTop (𝓝 (b 0 - W + c * (1 - 0) / (1 - β))) := by
    refine Tendsto.congr (fun T => (key T).symm) ?_
    exact ((tendsto_const_nhds.sub hW).add
      (((tendsto_const_nhds.sub hgeo).const_mul c).div_const _))
  constructor
  · intro h0
    have e := tendsto_nhds_unique hlim h0
    field_simp at e ⊢
    linarith
  · intro e
    convert hlim using 2
    rw [e]; field_simp; ring

/-! ### Expected present values and the decision rule (2.12.18) -/

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

omit [Fintype k] in
/-- LS, p. 77: `E_tΣⱼβʲz_{t+j} = Σⱼ βʲAʲz_t = (I − βA)⁻¹z_t` when `βA` is stable. -/
theorem pih_pv {β : ℝ} {A : Matrix n n ℝ} (hβA : lss_IsStable (β • A)) (v : n → ℝ) :
    HasSum (fun j : ℕ => β ^ j • (A ^ j *ᵥ v)) ((1 - β • A)⁻¹ *ᵥ v) := by
  refine (lss_neumann hβA v).2.congr_fun fun j => ?_
  rw [smul_pow, smul_mulVec]

omit [Fintype k] in
/-- LS, p. 77, dotted with the selection vector: `Σⱼ βʲ U·Aʲv = U·(I − βA)⁻¹v`. -/
theorem pih_pv_dot {β : ℝ} {A : Matrix n n ℝ} (hβA : lss_IsStable (β • A)) (U v : n → ℝ) :
    HasSum (fun j : ℕ => β ^ j * (U ⬝ᵥ (A ^ j *ᵥ v))) (U ⬝ᵥ ((1 - β • A)⁻¹ *ᵥ v)) := by
  have h := pih_pv hβA v
  have hs := hasSum_sum fun i (_ : i ∈ Finset.univ) => (Pi.hasSum.1 h i).mul_left (U i)
  refine hs.congr_fun fun j => ?_
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- LS, (2.12.18d) / (2.12.3a), p. 77: `z_{t+1} = Az_t + Cw_{t+1}`. -/
def pih_z (A : Matrix n n ℝ) (C : Matrix n k ℝ) (z0 : n → ℝ) (w : ℕ → k → ℝ) : ℕ → n → ℝ
  | 0 => z0
  | t + 1 => A *ᵥ pih_z A C z0 w t + C *ᵥ w (t + 1)

/-- LS, (2.12.18a), p. 77: `c_{t+1} = c_t + (1 − β)U(I − βA)⁻¹Cw_{t+1}` (with `M = (I − βA)⁻¹`). -/
def pih_c (β : ℝ) (U : n → ℝ) (M : Matrix n n ℝ) (C : Matrix n k ℝ) (c0 : ℝ) (w : ℕ → k → ℝ) :
    ℕ → ℝ
  | 0 => c0
  | t + 1 => pih_c β U M C c0 w t + (1 - β) * (U ⬝ᵥ (M *ᵥ (C *ᵥ w (t + 1))))

/-- LS, (2.12.18b), p. 77: `b_t = U(I − βA)⁻¹z_t − c_t/(1 − β)`. -/
noncomputable def pih_b (β : ℝ) (U : n → ℝ) (M A : Matrix n n ℝ) (C : Matrix n k ℝ)
    (z0 : n → ℝ) (c0 : ℝ) (w : ℕ → k → ℝ) (t : ℕ) : ℝ :=
  U ⬝ᵥ (M *ᵥ pih_z A C z0 w t) - pih_c β U M C c0 w t / (1 - β)

variable {β : ℝ} {U : n → ℝ} {M A : Matrix n n ℝ} {C : Matrix n k ℝ} {z0 : n → ℝ} {c0 : ℝ}
  {w : ℕ → k → ℝ}

omit [DecidableEq n] in
/-- LS, (2.12.18a), p. 77: consumption is a random walk with innovation
`(1 − β)U(I − βA)⁻¹Cw_{t+1}`. -/
theorem eq_2_12_18a (t : ℕ) :
    pih_c β U M C c0 w (t + 1) - pih_c β U M C c0 w t =
      (1 - β) * (U ⬝ᵥ (M *ᵥ (C *ᵥ w (t + 1)))) := by
  simp only [pih_c]; ring

omit [DecidableEq n] in
/-- LS, (2.12.9), p. 74, along the rule (2.12.18): `c_t = (1 − β)(U(I − βA)⁻¹z_t − b_t)`. -/
theorem eq_2_12_9 (hβ : β < 1) (t : ℕ) :
    pih_c β U M C c0 w t = (1 - β) * (U ⬝ᵥ (M *ᵥ pih_z A C z0 w t) - pih_b β U M A C z0 c0 w t)
    := by
  have : (1 - β) ≠ 0 := by linarith
  simp only [pih_b]; field_simp; ring

omit [DecidableEq n] in
/-- LS, (2.12.19), p. 78 (cointegration): `(1 − β)b_t + c_t = (1 − β)U(I − βA)⁻¹z_t`, a
stationary process when `z` is. -/
theorem eq_2_12_19 (hβ : β < 1) (t : ℕ) :
    (1 - β) * pih_b β U M A C z0 c0 w t + pih_c β U M C c0 w t =
      (1 - β) * (U ⬝ᵥ (M *ᵥ pih_z A C z0 w t)) := by
  rw [eq_2_12_9 (A := A) (z0 := z0) hβ t]; ring

/-- LS, (2.12.2), p. 73: the rule (2.12.18) satisfies the budget constraint
`c_t + b_t = βb_{t+1} + y_t`, `y_t = U·z_t`, whenever `M(I − βA) = I`. -/
theorem pih_budget (hβ : β < 1) (hM : M * (1 - β • A) = 1) (t : ℕ) :
    pih_c β U M C c0 w t + pih_b β U M A C z0 c0 w t =
      β * pih_b β U M A C z0 c0 w (t + 1) + U ⬝ᵥ pih_z A C z0 w t := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hM' : M = β • (M * A) + 1 := by
    rw [← hM, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]; abel
  have hz : U ⬝ᵥ (M *ᵥ pih_z A C z0 w t) =
      β * (U ⬝ᵥ (M *ᵥ (A *ᵥ pih_z A C z0 w t))) + U ⬝ᵥ pih_z A C z0 w t := by
    conv_lhs => rw [hM']
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  simp only [pih_b, pih_c, pih_z, Matrix.mulVec_add, dotProduct_add]
  rw [hz]
  field_simp
  ring

/-- LS, (2.12.20), p. 78 (debt dynamics): `b_{t+1} − b_t = U(I − βA)⁻¹(A − I)z_t`. -/
theorem eq_2_12_20 (hβ : β < 1) (t : ℕ) :
    pih_b β U M A C z0 c0 w (t + 1) - pih_b β U M A C z0 c0 w t =
      U ⬝ᵥ (M *ᵥ ((A - 1) *ᵥ pih_z A C z0 w t)) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  simp only [pih_b, pih_c, pih_z, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, dotProduct_add, dotProduct_sub]
  field_simp
  ring

/-- LS, (2.12.11), p. 75: `b_{t+1} = b_t + (β⁻¹ − 1)W_t − β⁻¹y_t` with
`W_t = E_tΣβʲy_{t+j} = U(I − βA)⁻¹z_t`. -/
theorem eq_2_12_11 (hβ0 : 0 < β) (hβ : β < 1) (hM : M * (1 - β • A) = 1) (t : ℕ) :
    pih_b β U M A C z0 c0 w (t + 1) = pih_b β U M A C z0 c0 w t +
      (β⁻¹ - 1) * (U ⬝ᵥ (M *ᵥ pih_z A C z0 w t)) - β⁻¹ * (U ⬝ᵥ pih_z A C z0 w t) := by
  have hb := pih_budget (U := U) (C := C) (z0 := z0) (c0 := c0) (w := w) hβ hM t
  rw [eq_2_12_9 (A := A) (z0 := z0) hβ t] at hb
  have : β ≠ 0 := hβ0.ne'
  field_simp
  linear_combination (-1 : ℝ) * hb

/-- LS, (2.12.14), p. 76: `E_{t+1}z_{t+j+1} − E_tz_{t+j+1} = Aʲz_{t+1} − A^{j+1}z_t = AʲCw_{t+1}`,
hence `E_{t+1}y_{t+j+1} − E_ty_{t+j+1} = d_jw_{t+1}` with `d_j = U·AʲC`. -/
theorem eq_2_12_14 (t j : ℕ) :
    U ⬝ᵥ (A ^ j *ᵥ pih_z A C z0 w (t + 1)) - U ⬝ᵥ (A ^ (j + 1) *ᵥ pih_z A C z0 w t) =
      U ⬝ᵥ (A ^ j *ᵥ (C *ᵥ w (t + 1))) := by
  rw [pih_z, Matrix.mulVec_add, pow_succ, ← Matrix.mulVec_mulVec, dotProduct_add]; ring

/-- LS, (2.12.12) and (2.12.15), p. 76: with `d(β) = Σⱼ βʲd_j`, `d_j = U·AʲC`,
`c_{t+1} − c_t = (1 − β)Σⱼ βʲ(E_{t+1}y_{t+j+1} − E_ty_{t+j+1}) = (1 − β)d(β)w_{t+1}`. -/
theorem eq_2_12_15 (hβA : lss_IsStable (β • A)) (t : ℕ) :
    HasSum (fun j : ℕ => (1 - β) * (β ^ j * (U ⬝ᵥ (A ^ j *ᵥ pih_z A C z0 w (t + 1)) -
        U ⬝ᵥ (A ^ (j + 1) *ᵥ pih_z A C z0 w t))))
      (pih_c β U (1 - β • A)⁻¹ C c0 w (t + 1) - pih_c β U (1 - β • A)⁻¹ C c0 w t) := by
  rw [eq_2_12_18a]
  refine ((pih_pv_dot hβA U (C *ᵥ w (t + 1))).mul_left (1 - β)).congr_fun fun j => ?_
  rw [eq_2_12_14]

omit [DecidableEq n] in
/-- LS, p. 78, point (3): the impulse response of `c` is a box: for every `j ≥ 1`,
`c_{t+j} − c_t` responds to `w_{t+1}` by `(1 − β)d(β)` (with later shocks zero). -/
theorem pih_box (t j : ℕ) (hw : ∀ s, t + 1 < s → w s = 0) :
    pih_c β U M C c0 w (t + 1 + j) - pih_c β U M C c0 w t =
      (1 - β) * (U ⬝ᵥ (M *ᵥ (C *ᵥ w (t + 1)))) := by
  induction j with
  | zero => rw [add_zero, eq_2_12_18a]
  | succ j ih =>
    rw [← add_assoc, pih_c, hw _ (by omega), Matrix.mulVec_zero, Matrix.mulVec_zero,
      dotProduct_zero, mul_zero, add_zero, ih]

omit [DecidableEq n] in
/-- LS, (2.12.6), p. 73: the rule satisfies the Euler equation `E_tc_{t+1} = c_t`: integrating
`c_{t+1}` over a mean-zero shock `w_{t+1} ∼ μ` gives `c_t`. -/
theorem eq_2_12_6 (μ : Measure (k → ℝ)) [IsProbabilityMeasure μ]
    (hint : ∀ i, Integrable (fun v : k → ℝ => v i) μ) (hmean : ∀ i, ∫ v, v i ∂μ = 0) (c : ℝ) :
    ∫ v, (c + (1 - β) * (U ⬝ᵥ (M *ᵥ (C *ᵥ v)))) ∂μ = c := by
  have e : ∀ v : k → ℝ, (1 - β) * (U ⬝ᵥ (M *ᵥ (C *ᵥ v))) =
      ∑ i, (1 - β) * ((U ᵥ* (M * C)) i * v i) := by
    intro v
    rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, dotProduct, Finset.mul_sum]
  simp_rw [e]
  rw [integral_add (integrable_const c)
      (integrable_finsetSum _ fun i _ => ((hint i).const_mul _).const_mul _),
    integral_const, integral_finsetSum _ fun i _ => ((hint i).const_mul _).const_mul _]
  simp [integral_const_mul, hmean]

/-! ### §2.12.4: the cross-section spreads out -/

/-- LS, §2.12.4, p. 80: the `(c, c)` entry of the covariance recursion (2.4.11) for the state
`(c_t, z_t)` is `v_{t+1} = v_t + g·g` with `g = (1 − β)U(I − βA)⁻¹C` (the `c` row of the
transition matrix is the unit vector of `c`); hence `Var c_t = Var c_0 + t(g·g)`. -/
theorem pih_var_linear {s : ℝ} {v : ℕ → ℝ} (hv : ∀ t, v (t + 1) = v t + s) (t : ℕ) :
    v t = v 0 + t * s := by
  induction t with
  | zero => simp
  | succ t ih => rw [hv, ih]; push_cast; ring

/-- LS, §2.12.4, p. 80: if `g ≠ 0`, the variance of `c_t` grows without bound. -/
theorem pih_var_tendsto {g : k → ℝ} (hg : g ≠ 0) {v : ℕ → ℝ}
    (hv : ∀ t, v (t + 1) = v t + g ⬝ᵥ g) : Tendsto v atTop atTop := by
  have hs : 0 < g ⬝ᵥ g := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hg
    have h1 : ∀ j ∈ Finset.univ, 0 ≤ g j * g j := fun j _ => mul_self_nonneg _
    have h2 : 0 < g i * g i := mul_self_pos.2 hi
    exact lt_of_lt_of_le h2 (Finset.single_le_sum h1 (Finset.mem_univ i))
  have e : v = fun t : ℕ => v 0 + t * (g ⬝ᵥ g) := funext (pih_var_linear hv)
  rw [e]
  exact tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const hs)

/-! ### Two classic examples (§2.12.3) -/

/-- The inverse of `I − βA₁` for Example 1, `A₁ = diag(1, 0)`. -/
noncomputable def pih_M1 (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 / (1 - β), 0; 0, 1]

theorem pih_M1_inv {β : ℝ} (hβ : β < 1) :
    pih_M1 β * (1 - β • !![1, 0; 0, 0]) = 1 := by
  have : (1 - β) ≠ 0 := by linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pih_M1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  field_simp

/-- LS, (2.12.21), p. 79 (Example 1, `y = z₁ + z₂`, `z₁` permanent, `z₂` transitory):
`c_{t+1} − c_t = σ₁w_{1,t+1} + (1 − β)σ₂w_{2,t+1}`. -/
theorem eq_2_12_21 (hβ : β < 1) (σ₁ σ₂ c0 : ℝ) (w : ℕ → Fin 2 → ℝ) (t : ℕ) :
    pih_c β ![1, 1] (pih_M1 β) !![σ₁, 0; 0, σ₂] c0 w (t + 1) -
      pih_c β ![1, 1] (pih_M1 β) !![σ₁, 0; 0, σ₂] c0 w t =
      σ₁ * w (t + 1) 0 + (1 - β) * (σ₂ * w (t + 1) 1) := by
  have : (1 - β) ≠ 0 := by linarith
  rw [eq_2_12_18a]
  simp [pih_M1, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
  field_simp

/-- LS, (2.12.22), p. 79 (Example 1): `b_{t+1} − b_t = −z_{2t}`, and `z_{2t} = σ₂w_{2t}`. -/
theorem eq_2_12_22 (hβ : β < 1) (σ₁ σ₂ c0 : ℝ) (z0 : Fin 2 → ℝ) (w : ℕ → Fin 2 → ℝ) (t : ℕ) :
    pih_b β ![1, 1] (pih_M1 β) !![1, 0; 0, 0] !![σ₁, 0; 0, σ₂] z0 c0 w (t + 1) -
      pih_b β ![1, 1] (pih_M1 β) !![1, 0; 0, 0] !![σ₁, 0; 0, σ₂] z0 c0 w t =
      -pih_z !![1, 0; 0, 0] !![σ₁, 0; 0, σ₂] z0 w t 1 ∧
    pih_z !![1, 0; 0, 0] !![σ₁, 0; 0, σ₂] z0 w (t + 1) 1 = σ₂ * w (t + 1) 1 := by
  refine ⟨?_, ?_⟩
  · rw [eq_2_12_20 hβ]
    simp [pih_M1, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
  · simp [pih_z, dotProduct, Fin.sum_univ_two]

/-- The inverse of `I − βA₂` for Example 2, `A₂ = [[1, −(1 − K)], [0, 0]]`. -/
noncomputable def pih_M2 (β K : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / (1 - β), -(β * (1 - K)) / (1 - β); 0, 1]

theorem pih_M2_inv {β : ℝ} (hβ : β < 1) (K : ℝ) :
    pih_M2 β K * (1 - β • !![1, -(1 - K); 0, 0]) = 1 := by
  have : (1 - β) ≠ 0 := by linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pih_M2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    field_simp
  ring

/-- LS, (2.12.23), p. 80 (Example 2, the innovations representation of §2.10.1):
`c_{t+1} − c_t = [1 − β(1 − K)]a_{t+1}`. -/
theorem eq_2_12_23 (hβ : β < 1) (K c0 : ℝ) (a : ℕ → Fin 1 → ℝ) (t : ℕ) :
    pih_c β ![1, 0] (pih_M2 β K) !![1; 1] c0 a (t + 1) -
      pih_c β ![1, 0] (pih_M2 β K) !![1; 1] c0 a t = (1 - β * (1 - K)) * a (t + 1) 0 := by
  have : (1 - β) ≠ 0 := by linarith
  rw [eq_2_12_18a]
  simp [pih_M2, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
  field_simp; ring

/-- LS, (2.12.24), p. 80 (Example 2): `y_{t+1} − y_t = a_{t+1} − (1 − K)a_t`, with the state
`(y_t, a_t)`, `a_t` the second coordinate (`t ≥ 1`). -/
theorem eq_2_12_24 (K : ℝ) (z0 : Fin 2 → ℝ) (a : ℕ → Fin 1 → ℝ) (t : ℕ) :
    pih_z !![1, -(1 - K); 0, 0] !![1; 1] z0 a (t + 2) 0 -
      pih_z !![1, -(1 - K); 0, 0] !![1; 1] z0 a (t + 1) 0 =
      a (t + 2) 0 - (1 - K) * a (t + 1) 0 := by
  simp [pih_z, dotProduct, Fin.sum_univ_two]; ring

/-- LS, (2.12.25), p. 80 (Example 2): `b_{t+1} − b_t = (K − 1)a_t` (`t ≥ 1`). -/
theorem eq_2_12_25 (hβ : β < 1) (K c0 : ℝ) (z0 : Fin 2 → ℝ) (a : ℕ → Fin 1 → ℝ) (t : ℕ) :
    pih_b β ![1, 0] (pih_M2 β K) !![1, -(1 - K); 0, 0] !![1; 1] z0 c0 a (t + 2) -
      pih_b β ![1, 0] (pih_M2 β K) !![1, -(1 - K); 0, 0] !![1; 1] z0 c0 a (t + 1) =
      (K - 1) * a (t + 1) 0 := by
  have : (1 - β) ≠ 0 := by linarith
  rw [eq_2_12_20 hβ]
  simp [pih_M2, pih_z, dotProduct, Fin.sum_univ_two, Matrix.mulVec]
  field_simp; ring

/-! ### Footnote 30, corrected -/

/-- LS, footnote 30, p. 74, corrected: if `u′` is convex (`u‴ > 0`) and strictly decreasing
(`u″ < 0`), then the Euler equation `Σᵢ pᵢu′(cᵢ') = u′(c)` (finitely many states) implies
`E c' = Σᵢ pᵢcᵢ' ≥ c`: consumption is a submartingale. -/
theorem pih_fn30 {ι : Type*} {s : Finset ι} {p c' : ι → ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hanti : StrictAnti g) (hp0 : ∀ i ∈ s, 0 ≤ p i)
    (hp1 : ∑ i ∈ s, p i = 1) (heul : ∑ i ∈ s, p i * g (c' i) = g c) :
    c ≤ ∑ i ∈ s, p i * c' i := by
  have hJ := hg.map_sum_le hp0 hp1 fun i _ => Set.mem_univ (c' i)
  simp only [smul_eq_mul] at hJ
  rw [heul] at hJ
  by_contra h
  exact absurd (hanti (lt_of_not_ge h)) (not_lt.2 hJ)

/-- LS, footnote 30, p. 74: the printed direction is false: with `u′(c) = 10 − c²/2` (so
`u‴ = −1 < 0`) and `c' ∈ {0, 2}` equally likely, `E u′(c') = 9 < 9.5 = u′(E c')`. -/
theorem pih_fn30_counterexample :
    (1 / 2 : ℝ) * (10 - 0 ^ 2 / 2) + 1 / 2 * (10 - 2 ^ 2 / 2) <
      10 - ((1 / 2 : ℝ) * 0 + 1 / 2 * 2) ^ 2 / 2 := by norm_num

end LS.TimeSeries
