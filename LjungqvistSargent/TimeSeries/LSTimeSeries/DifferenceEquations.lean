/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSTimeSeries.PermanentIncome

/-!
# Linear difference equations

Ljungqvist and Sargent (LS), Appendix 2.A, pp. 82–84.

* (2.A.1)–(2.A.2) (`de_lag`, `eq_2_A_2`): for `|λ| < 1` and bounded `u`, the distributed lag
  `y_t = Σⱼ λʲu_{t−j} + kλᵗ` solves `(1 − λL)y_t = u_t` for every `k`; the lag is bounded
  (`de_lag_bound`).
* (2.A.3)–(2.A.5) (`de_lead`, `eq_2_A_5`): for `|λ| > 1`, the distributed lead
  `y_t = −Σⱼ λ^{−(j+1)}u_{t+j+1} + kλᵗ` solves (2.A.1).
* p. 83: every solution differs from a particular one by `kλᵗ` (`de_homog`), and for `|λ| ≠ 1`
  the bounded solution is unique (`de_bounded_unique`), so `k = 0` picks it; the lag may diverge
  for `|λ| > 1` and the lead for `|λ| < 1` (`de_lag_diverges`, `de_lead_diverges`).
* (2.A.6)–(2.A.7) (`eq_2_A_7`, `de2_y`, `de2_solves`, `de2_bounded`): for
  `(1 − λ₁L)(1 − λ₂L)y_{t+1} = u_t` with `|λ₂| > 1`, every bounded solution satisfies
  `y_{t+1} = λ₁y_t − λ₂⁻¹Σⱼ λ₂^{−j}u_{t+j+1}` ("stable roots backward, unstable roots forward"),
  and conversely this recursion, started at any `y₀`, gives a solution that is bounded when
  `|λ₁| < 1`.

**Departures.** The first-order equation is stated on `ℤ` and needs `λ ≠ 0` for the
homogeneous term `kλᵗ` at negative `t`; the second-order equation is stated for `t ≥ 1` (on `ℕ`,
with the initial condition `y₀`).
-/

namespace LS.TimeSeries

open Filter Topology

/-- Geometric domination: `|r| < 1` and `|v_j| ≤ B` give a summable `Σ rʲv_j`. -/
theorem de_summable {r B : ℝ} (hr : |r| < 1) {v : ℕ → ℝ} (hv : ∀ j, |v j| ≤ B) :
    Summable fun j => r ^ j * v j := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg r) hr).mul_right B) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (hv j) (by positivity)

/-- LS, (2.A.2), p. 82: the distributed lag `(1 − λL)⁻¹u_t = Σⱼ λʲu_{t−j}`. -/
noncomputable def de_lag (lam : ℝ) (u : ℤ → ℝ) (t : ℤ) : ℝ :=
  ∑' j : ℕ, lam ^ j * u (t - j)

/-- LS, (2.A.2), p. 82: for `|λ| < 1`, `λ ≠ 0` and bounded `u`, `y_t = Σⱼ λʲu_{t−j} + kλᵗ` solves
`(1 − λL)y_t = u_t` for every `k`. -/
theorem eq_2_A_2 {lam B : ℝ} (hl : |lam| < 1) (hl0 : lam ≠ 0) {u : ℤ → ℝ} (hu : ∀ t, |u t| ≤ B)
    (k : ℝ) (t : ℤ) :
    (de_lag lam u t + k * lam ^ t) - lam * (de_lag lam u (t - 1) + k * lam ^ (t - 1)) = u t := by
  have hs : Summable fun j : ℕ => lam ^ j * u (t - j) := de_summable hl fun j => hu _
  have e : de_lag lam u t = u t + lam * de_lag lam u (t - 1) := by
    unfold de_lag
    rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
    congr 1
    · simp
    · refine tsum_congr fun j => ?_
      rw [pow_succ]; push_cast; ring_nf
  rw [e, zpow_sub_one₀ hl0]
  field_simp
  ring

/-- The distributed lag is bounded by `B/(1 − |λ|)`. -/
theorem de_lag_bound {lam B : ℝ} (hl : |lam| < 1) {u : ℤ → ℝ} (hu : ∀ t, |u t| ≤ B) (t : ℤ) :
    |de_lag lam u t| ≤ B * (1 - |lam|)⁻¹ := by
  have hg := (hasSum_geometric_of_lt_one (abs_nonneg lam) hl).mul_left B
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hg fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hu _) (by positivity)

/-- LS, (2.A.5), p. 83: the distributed lead
`−λ⁻¹(1 − λ⁻¹L⁻¹)⁻¹u_{t+1} = −Σⱼ λ^{−(j+1)}u_{t+j+1}`. -/
noncomputable def de_lead (lam : ℝ) (u : ℤ → ℝ) (t : ℤ) : ℝ :=
  -∑' j : ℕ, lam⁻¹ ^ (j + 1) * u (t + j + 1)

/-- LS, (2.A.3)–(2.A.5), p. 83: for `|λ| > 1` and bounded `u`,
`y_t = −Σⱼ λ^{−(j+1)}u_{t+j+1} + kλᵗ` solves `(1 − λL)y_t = u_t` for every `k`. -/
theorem eq_2_A_5 {lam B : ℝ} (hl : 1 < |lam|) {u : ℤ → ℝ} (hu : ∀ t, |u t| ≤ B) (k : ℝ)
    (t : ℤ) :
    (de_lead lam u t + k * lam ^ t) - lam * (de_lead lam u (t - 1) + k * lam ^ (t - 1)) = u t
    := by
  have hl0 : lam ≠ 0 := by intro h; rw [h, abs_zero] at hl; linarith
  have hi : |lam⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hl
  have hs : Summable fun j : ℕ => lam⁻¹ ^ j * u (t - 1 + j + 1) := de_summable hi fun j => hu _
  have e : de_lead lam u (t - 1) = lam⁻¹ * (de_lead lam u t - u t) := by
    unfold de_lead
    have h1 : ∑' j : ℕ, lam⁻¹ ^ (j + 1) * u (t - 1 + j + 1) =
        lam⁻¹ * ∑' j : ℕ, lam⁻¹ ^ j * u (t - 1 + j + 1) := by
      rw [← tsum_mul_left]; exact tsum_congr fun j => by ring
    rw [h1, hs.tsum_eq_zero_add]
    have h2 : ∑' j : ℕ, lam⁻¹ ^ (j + 1) * u (t - 1 + ((j + 1 : ℕ) : ℤ) + 1) =
        ∑' j : ℕ, lam⁻¹ ^ (j + 1) * u (t + j + 1) :=
      tsum_congr fun j => by congr 2; push_cast; ring
    rw [h2]
    simp only [pow_zero, one_mul, CharP.cast_eq_zero, add_zero, sub_add_cancel]
    ring
  rw [e, zpow_sub_one₀ hl0]
  field_simp
  ring

/-- LS, p. 83: the solutions of (2.A.1) differ by `kλᵗ`: if `d_t = λd_{t−1}` for all `t`, then
`d_t = d_0λᵗ`. -/
theorem de_homog {lam : ℝ} (hl0 : lam ≠ 0) {d : ℤ → ℝ} (hd : ∀ t, d t = lam * d (t - 1))
    (t : ℤ) : d t = d 0 * lam ^ t := by
  induction t using Int.induction_on with
  | zero => simp
  | succ i ih => rw [hd, add_sub_cancel_right, ih, zpow_add_one₀ hl0]; ring
  | pred i ih =>
    have h := hd (-(i : ℤ))
    rw [ih] at h
    rw [zpow_sub_one₀ hl0, ← mul_assoc, h]
    field_simp

/-- LS, p. 83: for `|λ| ≠ 1` the bounded solution of (2.A.1) is unique: a bounded solution of
the homogeneous equation `d_t = λd_{t−1}` is zero (so `k = 0` in (2.A.2) for `|λ| < 1` and in
(2.A.5) for `|λ| > 1`). -/
theorem de_bounded_unique {lam B : ℝ} (hl : |lam| ≠ 1) {d : ℤ → ℝ}
    (hd : ∀ t, d t = lam * d (t - 1)) (hB : ∀ t, |d t| ≤ B) : d = 0 := by
  by_cases hl0 : lam = 0
  · funext t; have := hd t; rw [hl0, zero_mul] at this; exact this
  have hh := de_homog hl0 hd
  have h0 : d 0 = 0 := by
    rcases lt_or_gt_of_ne hl with h | h
    · -- `|d 0| = |λ|ⁿ|d(−n)| ≤ |λ|ⁿB → 0`
      have hle : ∀ m : ℕ, |d 0| ≤ |lam| ^ m * B := by
        intro m
        have e : d 0 = lam ^ m * d (-(m : ℤ)) := by
          rw [hh (-(m : ℤ)), zpow_neg, zpow_natCast]; field_simp
        rw [e, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
      have ht : Tendsto (fun m : ℕ => |lam| ^ m * B) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg lam) h).mul_const B
      exact abs_nonpos_iff.1 (ge_of_tendsto' ht hle)
    · have hle : ∀ m : ℕ, |d 0| ≤ |lam|⁻¹ ^ m * B := by
        intro m
        have e : d 0 = lam⁻¹ ^ m * d m := by
          rw [hh m, zpow_natCast, inv_pow]; field_simp
        rw [e, abs_mul, abs_pow, abs_inv]
        exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
      have hi : |lam|⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
      have ht : Tendsto (fun m : ℕ => |lam|⁻¹ ^ m * B) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hi).mul_const B
      exact abs_nonpos_iff.1 (ge_of_tendsto' ht hle)
  funext t; rw [hh, h0, zero_mul]; rfl

/-- LS, p. 83: "when `|λ| > 1`, the distributed lag in `u` in (2.A.2) may diverge": `λ = 2`,
`u ≡ 1`. -/
theorem de_lag_diverges : ¬ Summable fun j : ℕ => (2 : ℝ) ^ j * 1 := by
  intro h
  simp only [mul_one] at h
  exact absurd (h.tendsto_atTop_zero) fun ht => by
    have := ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 this
    have h1 := hN N le_rfl
    have h2 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    linarith

/-- LS, p. 83: "the distributed lead in `u` in (2.A.5) need not converge when `|λ| < 1`":
`λ = 1/2`, `u ≡ 1`. -/
theorem de_lead_diverges : ¬ Summable fun j : ℕ => (1 / 2 : ℝ)⁻¹ ^ (j + 1) * 1 := by
  intro h
  have h' : Summable fun j : ℕ => (2 : ℝ) ^ j * 1 := by
    refine (h.mul_left (1 / 2)).congr fun j => ?_
    rw [pow_succ]; norm_num; ring
  exact de_lag_diverges h'

/-! ### The second-order equation -/

/-- LS, (2.A.7), p. 83: the feed-forward part `−λ₂⁻¹Σⱼ λ₂^{−j}u_{t+j+1}`. -/
noncomputable def de2_ff (l2 : ℝ) (u : ℕ → ℝ) (t : ℕ) : ℝ :=
  -∑' j : ℕ, l2⁻¹ ^ (j + 1) * u (t + j + 1)

/-- The feed-forward part satisfies `f_{t+1} − λ₂f_t = u_{t+1}`. -/
theorem de2_ff_rec {l2 B : ℝ} (hl : 1 < |l2|) {u : ℕ → ℝ} (hu : ∀ t, |u t| ≤ B) (t : ℕ) :
    de2_ff l2 u (t + 1) - l2 * de2_ff l2 u t = u (t + 1) := by
  have hl0 : l2 ≠ 0 := by intro h; rw [h, abs_zero] at hl; linarith
  have hi : |l2⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hl
  have hs : Summable fun j : ℕ => l2⁻¹ ^ j * u (t + j + 1) := de_summable hi fun j => hu _
  have h1 : ∑' j : ℕ, l2⁻¹ ^ (j + 1) * u (t + j + 1) =
      l2⁻¹ * ∑' j : ℕ, l2⁻¹ ^ j * u (t + j + 1) := by
    rw [← tsum_mul_left]; exact tsum_congr fun j => by ring
  have h2 : ∑' j : ℕ, l2⁻¹ ^ (j + 1) * u (t + (j + 1) + 1) =
      ∑' j : ℕ, l2⁻¹ ^ (j + 1) * u (t + 1 + j + 1) :=
    tsum_congr fun j => by congr 3; ring
  unfold de2_ff
  rw [h1, hs.tsum_eq_zero_add, h2]
  simp only [pow_zero, one_mul, add_zero]
  field_simp
  ring

/-- LS, (2.A.6)–(2.A.7), p. 83: if `|λ₂| > 1`, `u` is bounded and `y` is a bounded solution of
`(1 − λ₁L)(1 − λ₂L)y_{t+1} = u_t` (`t ≥ 1`), then `y_{t+1} = λ₁y_t − λ₂⁻¹Σⱼ λ₂^{−j}u_{t+j+1}`
for every `t ≥ 0`. -/
theorem eq_2_A_7 {l1 l2 B By : ℝ} (hl : 1 < |l2|) {u y : ℕ → ℝ} (hu : ∀ t, |u t| ≤ B)
    (hy : ∀ t, |y t| ≤ By)
    (heq : ∀ t, y (t + 2) - (l1 + l2) * y (t + 1) + l1 * l2 * y t = u (t + 1)) (t : ℕ) :
    y (t + 1) = l1 * y t + de2_ff l2 u t := by
  have hl0 : l2 ≠ 0 := by intro h; rw [h, abs_zero] at hl; linarith
  have hi : |l2⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hl
  set x : ℕ → ℝ := fun s => y (s + 1) - l1 * y s with hx
  have hxrec : ∀ s, x s = l2⁻¹ * (x (s + 1) - u (s + 1)) := by
    intro s; simp only [hx]; rw [← heq s]; field_simp; ring
  -- iterate forward `N` periods
  have hit : ∀ N s, x s = l2⁻¹ ^ N * x (s + N) -
      ∑ j ∈ Finset.range N, l2⁻¹ ^ (j + 1) * u (s + j + 1) := by
    intro N
    induction N with
    | zero => intro s; simp
    | succ N ih =>
      intro s
      rw [ih s, hxrec (s + N), Finset.sum_range_succ, ← add_assoc]
      ring
  have hxB : ∀ s, |x s| ≤ By + |l1| * By := by
    intro s
    calc |x s| ≤ |y (s + 1)| + |l1 * y s| := abs_sub _ _
      _ ≤ By + |l1| * By := by
        rw [abs_mul]; exact add_le_add (hy _) (mul_le_mul_of_nonneg_left (hy _) (abs_nonneg _))
  have hs : Summable fun j : ℕ => l2⁻¹ ^ (j + 1) * u (t + j + 1) := by
    have := (de_summable hi (v := fun j => u (t + j + 1)) fun j => hu _).mul_left l2⁻¹
    exact this.congr fun j => by ring
  have hlim1 : Tendsto (fun N => l2⁻¹ ^ N * x (t + N)) atTop (𝓝 0) := by
    have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hi
    refine squeeze_zero_norm (fun N => ?_)
      (by have h := hg.mul_const (By + |l1| * By); rwa [zero_mul] at h)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (hxB _) (by positivity)
  have hlim : Tendsto (fun N => l2⁻¹ ^ N * x (t + N) -
      ∑ j ∈ Finset.range N, l2⁻¹ ^ (j + 1) * u (t + j + 1)) atTop
      (𝓝 (0 - ∑' j : ℕ, l2⁻¹ ^ (j + 1) * u (t + j + 1))) :=
    hlim1.sub hs.hasSum.tendsto_sum_nat
  have hconst : Tendsto (fun N => l2⁻¹ ^ N * x (t + N) -
      ∑ j ∈ Finset.range N, l2⁻¹ ^ (j + 1) * u (t + j + 1)) atTop (𝓝 (x t)) :=
    tendsto_const_nhds.congr fun N => hit N t
  have e := tendsto_nhds_unique hconst hlim
  simp only [hx, zero_sub] at e
  unfold de2_ff
  linarith

/-- LS, (2.A.7), p. 83: the recursion `y_{t+1} = λ₁y_t + f_t` from the initial condition `y₀`. -/
noncomputable def de2_y (l1 l2 y0 : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => y0
  | t + 1 => l1 * de2_y l1 l2 y0 u t + de2_ff l2 u t

/-- LS, (2.A.6)–(2.A.7), p. 83: the recursion (2.A.7) solves (2.A.6). -/
theorem de2_solves {l1 l2 B y0 : ℝ} (hl : 1 < |l2|) {u : ℕ → ℝ} (hu : ∀ t, |u t| ≤ B) (t : ℕ) :
    de2_y l1 l2 y0 u (t + 2) - (l1 + l2) * de2_y l1 l2 y0 u (t + 1) +
      l1 * l2 * de2_y l1 l2 y0 u t = u (t + 1) := by
  have h := de2_ff_rec hl hu t
  simp only [de2_y] at h ⊢
  linear_combination h

/-- LS, (2.A.6)–(2.A.7), p. 83: with `|λ₁| < 1` the solution (2.A.7) is bounded. -/
theorem de2_bounded {l1 l2 B y0 : ℝ} (hl1 : |l1| < 1) (hl : 1 < |l2|) {u : ℕ → ℝ}
    (hu : ∀ t, |u t| ≤ B) (t : ℕ) :
    |de2_y l1 l2 y0 u t| ≤ |y0| + B * (|l2|⁻¹ * (1 - |l2|⁻¹)⁻¹) * (1 - |l1|)⁻¹ := by
  have hi : |l2|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl
  have hi0 : 0 ≤ |l2|⁻¹ := by positivity
  set F := B * (|l2|⁻¹ * (1 - |l2|⁻¹)⁻¹) with hF
  have hfB : ∀ s, |de2_ff l2 u s| ≤ F := by
    intro s
    have hg := ((hasSum_geometric_of_lt_one hi0 hi).mul_left |l2|⁻¹).mul_left B
    unfold de2_ff
    rw [abs_neg, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded hg fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_inv, pow_succ]
    nlinarith [hu (s + j + 1), pow_nonneg hi0 j, abs_nonneg (u (s + j + 1)),
      mul_nonneg (pow_nonneg hi0 j) hi0]
  have h1 : 0 < 1 - |l1| := by linarith
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hfB 0)
  induction t with
  | zero =>
    simp only [de2_y]
    have : 0 ≤ F * (1 - |l1|)⁻¹ := by positivity
    linarith
  | succ t ih =>
    simp only [de2_y]
    have key : |l1| * (|y0| + F * (1 - |l1|)⁻¹) + F ≤ |y0| + F * (1 - |l1|)⁻¹ := by
      have e : F * (1 - |l1|)⁻¹ = |l1| * (F * (1 - |l1|)⁻¹) + F := by field_simp; ring
      nlinarith [abs_nonneg l1, abs_nonneg y0]
    calc |l1 * de2_y l1 l2 y0 u t + de2_ff l2 u t|
        ≤ |l1| * |de2_y l1 l2 y0 u t| + |de2_ff l2 u t| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |l1| * (|y0| + F * (1 - |l1|)⁻¹) + F :=
          add_le_add (mul_le_mul_of_nonneg_left ih (abs_nonneg _)) (hfB t)
      _ ≤ _ := key

end LS.TimeSeries
