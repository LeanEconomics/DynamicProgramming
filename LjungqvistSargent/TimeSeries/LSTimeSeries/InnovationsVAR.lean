/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSTimeSeries.KalmanFilter

/-!
# Vector autoregressions and the Kalman filter

Ljungqvist and Sargent (LS), §2.9, pp. 62–64.

* (2.9.1) gives `x̂_{t+1} = (A − KG)x̂_t + Ky_t` (`ivar_closed_loop`), and, from any start,
  `x̂_{t+1} = Σ_{j≤t}(A − KG)ʲKy_{t−j} + (A − KG)^{t+1}x̂₀` (`ivar_finite_lag`).
* (2.9.2) (`eq_2_9_2`): for bounded two-sided sequences and stable `A − KG`,
  `x̂_{t+1} = Σⱼ(A − KG)ʲKy_{t−j}`; then (2.9.3) (`eq_2_9_3`), the vector autoregression
  `y_t = GΣⱼ(A − KG)ʲKy_{t−j−1} + a_t`.
* (2.9.4) (`eq_2_9_4`): for the Kalman filter of §2.7 from date `0`, the innovation `a_t` is
  orthogonal to every earlier observation, `Ea_ty_s' = 0` for `s < t` (and to the earlier
  forecasts `x̂_s`, `ivar_innov_xpred`).

**Departures.** The book conditions on the semi-infinite past; that Hilbert-space construction
(the Wold decomposition, fundamentalness) is beyond the text and deferred. What is proved: the
algebraic inversion (2.9.2)–(2.9.3) for bounded two-sided paths, and the orthogonality (2.9.4)
for the filter that starts at date `0`, which is the time-`t` Kalman filter of §2.7.
-/

namespace LS.TimeSeries

open Matrix MeasureTheory Filter Topology
open Miao.PartialInformation

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq n] [DecidableEq m] in
/-- LS, p. 62: (2.9.1) gives `x̂_{t+1} = (A − KG)x̂_t + Ky_t`. -/
theorem ivar_closed_loop (A : Matrix n n ℝ) (K : Matrix n m ℝ) (G : Matrix m n ℝ)
    (xh xh' : n → ℝ) (y a : m → ℝ) (h1 : xh' = A *ᵥ xh + K *ᵥ a) (h2 : y = G *ᵥ xh + a) :
    xh' = (A - K * G) *ᵥ xh + K *ᵥ y := by
  rw [h1, h2, mulVec_add, sub_mulVec, ← mulVec_mulVec]
  abel

omit [DecidableEq m] in
/-- LS, p. 62: iterating `x̂_{t+1} = Mx̂_t + Ky_t` from date `0`,
`x̂_{t+1} = Σ_{j≤t} MʲKy_{t−j} + M^{t+1}x̂₀`. -/
theorem ivar_finite_lag (M : Matrix n n ℝ) (K : Matrix n m ℝ) {xh : ℕ → n → ℝ} {y : ℕ → m → ℝ}
    (h : ∀ t, xh (t + 1) = M *ᵥ xh t + K *ᵥ y t) (t : ℕ) :
    xh (t + 1) = ∑ j ∈ Finset.range (t + 1), (M ^ j * K) *ᵥ y (t - j) + M ^ (t + 1) *ᵥ xh 0 := by
  set e : ℕ → m → ℝ := fun r => y (r - 1) with he
  have hrec : ∀ s, xh (s + 1) = M *ᵥ xh s + K *ᵥ e (s + 1) := fun s => by
    simp [he, h s]
  have hma := var_ma_shift hrec 0 (t + 1)
  simp only [zero_add] at hma
  rw [hma, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 1
  simp only [he]
  congr 1
  omega

omit [DecidableEq m] in
/-- The finite-lag form for two-sided sequences: `x̂_{t+1} = Σ_{j<N} MʲKy_{t−j} + Mᴺx̂_{t+1−N}`. -/
theorem ivar_lag_int (M : Matrix n n ℝ) (K : Matrix n m ℝ) {xh : ℤ → n → ℝ} {y : ℤ → m → ℝ}
    (h : ∀ t, xh (t + 1) = M *ᵥ xh t + K *ᵥ y t) (t : ℤ) (N : ℕ) :
    xh (t + 1) = ∑ j ∈ Finset.range N, (M ^ j * K) *ᵥ y (t - j) + M ^ N *ᵥ xh (t + 1 - N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.sum_range_succ]
    have hx : xh (t + 1 - (N : ℤ)) = M *ᵥ xh (t + 1 - ((N + 1 : ℕ) : ℤ)) +
        K *ᵥ y (t + 1 - ((N + 1 : ℕ) : ℤ)) := by
      rw [← h]; congr 1; push_cast; ring
    rw [hx, mulVec_add, mulVec_mulVec, ← pow_succ, mulVec_mulVec]
    have : t + 1 - ((N + 1 : ℕ) : ℤ) = t - N := by push_cast; ring
    rw [this]
    abel

omit [DecidableEq m] in
/-- LS, (2.9.2), p. 63: if `M = A − KG` is stable and `x̂`, `y` are bounded two-sided sequences
with `x̂_{t+1} = Mx̂_t + Ky_t`, then `x̂_{t+1} = Σⱼ MʲKy_{t−j}`. -/
theorem eq_2_9_2 {M : Matrix n n ℝ} (hM : lss_IsStable M) (K : Matrix n m ℝ) {xh : ℤ → n → ℝ}
    {y : ℤ → m → ℝ} (h : ∀ t, xh (t + 1) = M *ᵥ xh t + K *ᵥ y t) {Bx By : ℝ}
    (hBx : ∀ t, ‖xh t‖ ≤ Bx) (hBy : ∀ t, ‖y t‖ ≤ By) (t : ℤ) :
    HasSum (fun j : ℕ => (M ^ j * K) *ᵥ y (t - j)) (xh (t + 1)) := by
  obtain ⟨c, a, ha0, ha1, hc, hd⟩ := hasGeomDecay_of_isStableMatrix M hM
  set L := LinearMap.toContinuousLinearMap (Matrix.mulVecLin K) with hL
  have hKy : ∀ s, ‖K *ᵥ y s‖ ≤ ‖L‖ * By := fun s => by
    have := L.le_opNorm (y s)
    exact this.trans (mul_le_mul_of_nonneg_left (hBy s) (norm_nonneg _))
  have hterm : ∀ j : ℕ, ‖(M ^ j * K) *ᵥ y (t - j)‖ ≤ c * ‖L‖ * By * a ^ j := fun j => by
    rw [← mulVec_mulVec]
    refine (hd j _).trans ?_
    calc c * a ^ j * ‖K *ᵥ y (t - j)‖ ≤ c * a ^ j * (‖L‖ * By) :=
          mul_le_mul_of_nonneg_left (hKy _) (mul_nonneg hc (pow_nonneg ha0 j))
      _ = c * ‖L‖ * By * a ^ j := by ring
  have hsum : Summable fun j : ℕ => (M ^ j * K) *ᵥ y (t - j) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one ha0 ha1).mul_left _) hterm
  have htail : Tendsto (fun N : ℕ => M ^ N *ᵥ xh (t + 1 - N)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ => c * Bx * a ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).const_mul (c * Bx)
    refine squeeze_zero_norm (fun N => ?_) hlim
    refine (hd N _).trans ?_
    calc c * a ^ N * ‖xh (t + 1 - N)‖ ≤ c * a ^ N * Bx :=
          mul_le_mul_of_nonneg_left (hBx _) (mul_nonneg hc (pow_nonneg ha0 N))
      _ = c * Bx * a ^ N := by ring
  have hpart := hsum.hasSum.tendsto_sum_nat
  have heq : (fun N : ℕ => ∑ j ∈ Finset.range N, (M ^ j * K) *ᵥ y (t - j)) =
      fun N : ℕ => xh (t + 1) - M ^ N *ᵥ xh (t + 1 - (N : ℤ)) := by
    funext N
    rw [ivar_lag_int M K h t N]
    abel
  rw [heq] at hpart
  have hlim2 : Tendsto (fun N : ℕ => xh (t + 1) - M ^ N *ᵥ xh (t + 1 - N)) atTop
      (𝓝 (xh (t + 1))) := by simpa using tendsto_const_nhds.sub htail
  have hval := tendsto_nhds_unique hpart hlim2
  rw [← hval]
  exact hsum.hasSum

omit [DecidableEq m] in
/-- LS, (2.9.3), p. 63: the vector autoregression `y_t = GΣⱼ(A − KG)ʲKy_{t−j−1} + a_t`, for
bounded two-sided paths of the time-invariant innovations representation (2.9.1) with stable
`A − KG`. -/
theorem eq_2_9_3 {A : Matrix n n ℝ} {K : Matrix n m ℝ} {G : Matrix m n ℝ}
    (hM : lss_IsStable (A - K * G)) {xh : ℤ → n → ℝ} {y a : ℤ → m → ℝ}
    (h1 : ∀ t, xh (t + 1) = A *ᵥ xh t + K *ᵥ a t) (h2 : ∀ t, y t = G *ᵥ xh t + a t)
    {Bx By : ℝ} (hBx : ∀ t, ‖xh t‖ ≤ Bx) (hBy : ∀ t, ‖y t‖ ≤ By) (t : ℤ) :
    HasSum (fun j : ℕ => (G * ((A - K * G) ^ j * K)) *ᵥ y (t - 1 - j)) (y t - a t) := by
  have hcl : ∀ s, xh (s + 1) = (A - K * G) *ᵥ xh s + K *ᵥ y s := fun s =>
    ivar_closed_loop A K G _ _ _ _ (h1 s) (h2 s)
  have h := eq_2_9_2 hM K hcl hBx hBy (t - 1)
  rw [sub_add_cancel] at h
  have hG := h.map (Matrix.mulVecLin G) (Matrix.mulVecLin G).continuous_of_finiteDimensional
  have : y t - a t = G *ᵥ xh t := by rw [h2 t]; abel
  rw [this]
  refine hG.congr_fun fun j => ?_
  simp [mulVec_mulVec]

/-! ### (2.9.4): the innovations are orthogonal to the past -/

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- LS, p. 60 and (2.9.4): the innovation `a_t` is orthogonal to the earlier forecasts:
`Ea_tx̂_s' = 0` for `s ≤ t`. -/
theorem ivar_innov_xpred [IsProbabilityMeasure μ] {A : Matrix n n ℝ} {C : Matrix n p ℝ}
    {G : Matrix m n ℝ} {D : Matrix m q ℝ} {xh0 : n → ℝ} {S0 : Matrix n n ℝ}
    {x : ℕ → Ω → n → ℝ} {y : ℕ → Ω → m → ℝ} {ε : ℕ → Ω → p ⊕ q → ℝ} (u : ℕ → Ω → Empty → ℝ)
    (hx : ∀ t, x (t + 1) = kf_app A (x t) + kf_app C fun ω => ε (t + 1) ω ∘ Sum.inl)
    (hy : ∀ t, y t = kf_app G (x t) + kf_app D fun ω => ε t ω ∘ Sum.inr)
    (hL0 : kf_L2 μ (x 0)) (hLε : ∀ t, kf_L2 μ (ε t)) (hm0 : kf_mean μ (x 0) = xh0)
    (hmε : ∀ t, kf_mean μ (ε t) = 0)
    (hSx : var_mom μ (x 0 - fun _ => xh0) (x 0 - fun _ => xh0) = S0)
    (hεε : ∀ s t, var_mom μ (ε s) (ε t) = if s = t then 1 else 0)
    (h0ε : ∀ t, var_mom μ (x 0 - fun _ => xh0) (ε t) = 0) (hS0 : S0.PosSemidef)
    (hR : (D * Dᵀ).PosDef) (t : ℕ) :
    ∀ s, s ≤ t → kf_L2 μ ((kal_sys A C G D xh0 S0).xpred y 0 u s) ∧
      var_mom μ ((kal_sys A C G D xh0 S0).innov y 0 u t)
        ((kal_sys A C G D xh0 S0).xpred y 0 u s) = 0 := by
  classical
  obtain ⟨hx', hy'⟩ := kal_model (xh0 := xh0) (S0 := S0) u hx hy
  have hΩ : ∀ t, IsUnit ((kal_sys A C G D xh0 S0).Om t).det := fun t => by
    rw [(kal_gain_eq A C G D xh0 hS0 hR t).2]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (kal_Om_posDef A C G hS0 hR t).isUnit
  have hI := fun s => KFSystem.kf_innov_L2 _ μ hx' hy' hL0 hLε hm0 hmε hSx hεε h0ε hΩ s
  have horth := (kal_innov_orth u hx hy hL0 hLε hm0 hmε hSx hεε h0ε hS0 hR).1
  intro s hs
  induction s with
  | zero =>
    refine ⟨kf_L2_const xh0, ?_⟩
    change var_mom μ _ (fun _ => xh0) = 0
    rw [kf_mom_const_right, (hI t).2]
    ext i j; simp
  | succ s ih =>
    obtain ⟨hL, hm⟩ := ih (by omega)
    rw [(eq_2_8_1 A C G D xh0 hS0 hR y u s).1]
    have hLa := (hI s).1
    refine ⟨kf_L2_add (kf_L2_app hL A) (kf_L2_app hLa _), ?_⟩
    rw [kf_mom_add_right (kf_L2_app hL A) (kf_L2_app hLa _) (hI t).1,
      kf_mom_app_right hL (hI t).1, kf_mom_app_right hLa (hI t).1, hm, horth s t (by omega)]
    simp

/-- LS, (2.9.4), p. 63: `Ea_ty_s' = 0` for every `s < t`: the innovation `a_t` is orthogonal to
the observations `y_s` that precede it, which identifies the autoregression (2.9.3). -/
theorem eq_2_9_4 [IsProbabilityMeasure μ] {A : Matrix n n ℝ} {C : Matrix n p ℝ}
    {G : Matrix m n ℝ} {D : Matrix m q ℝ} {xh0 : n → ℝ} {S0 : Matrix n n ℝ}
    {x : ℕ → Ω → n → ℝ} {y : ℕ → Ω → m → ℝ} {ε : ℕ → Ω → p ⊕ q → ℝ} (u : ℕ → Ω → Empty → ℝ)
    (hx : ∀ t, x (t + 1) = kf_app A (x t) + kf_app C fun ω => ε (t + 1) ω ∘ Sum.inl)
    (hy : ∀ t, y t = kf_app G (x t) + kf_app D fun ω => ε t ω ∘ Sum.inr)
    (hL0 : kf_L2 μ (x 0)) (hLε : ∀ t, kf_L2 μ (ε t)) (hm0 : kf_mean μ (x 0) = xh0)
    (hmε : ∀ t, kf_mean μ (ε t) = 0)
    (hSx : var_mom μ (x 0 - fun _ => xh0) (x 0 - fun _ => xh0) = S0)
    (hεε : ∀ s t, var_mom μ (ε s) (ε t) = if s = t then 1 else 0)
    (h0ε : ∀ t, var_mom μ (x 0 - fun _ => xh0) (ε t) = 0) (hS0 : S0.PosSemidef)
    (hR : (D * Dᵀ).PosDef) (s t : ℕ) (hst : s < t) :
    var_mom μ ((kal_sys A C G D xh0 S0).innov y 0 u t) (y s) = 0 := by
  classical
  obtain ⟨hx', hy'⟩ := kal_model (xh0 := xh0) (S0 := S0) u hx hy
  have hΩ : ∀ t, IsUnit ((kal_sys A C G D xh0 S0).Om t).det := fun t => by
    rw [(kal_gain_eq A C G D xh0 hS0 hR t).2]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (kal_Om_posDef A C G hS0 hR t).isUnit
  have hI := fun s => KFSystem.kf_innov_L2 _ μ hx' hy' hL0 hLε hm0 hmε hSx hεε h0ε hΩ s
  obtain ⟨hL, hm⟩ := ivar_innov_xpred u hx hy hL0 hLε hm0 hmε hSx hεε h0ε hS0 hR t s hst.le
  rw [(eq_2_8_1 A C G D xh0 hS0 hR y u s).2,
    kf_mom_add_right (kf_L2_app hL G) (hI s).1 (hI t).1, kf_mom_app_right hL (hI t).1, hm,
    (kal_innov_orth u hx hy hL0 hLε hm0 hmε hSx hεε h0ε hS0 hR).1 s t hst]
  simp

end LS.TimeSeries
