/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination

/-!
# The linear approximation and its lag-operator solution (LS §11.10, pp. 418–422)

The linearised Euler equation (11.10.2) `φ₀k_{t+2} + φ₁k_{t+1} + φ₂k_t = b_t`, with
`b_t = A₀ + A₁z_t + A₂z_{t+1}` and `φ(L) = φ₀(1 − λ₁L)(1 − λ₂L)` (11.10.4). We prove:

* the factorisation (11.10.4)–(11.10.5) and the roots `1/λᵢ` of `φ` (`eq_11_10_4`,
  `eq_11_10_4_coeffs`, `eq_11_10_5`, `la_roots`), and footnote 19 (`footnote_19`);
* **existence** (11.10.7)–(11.10.8): inverting `(1 − λ₁L)` forward, the path
  `k_{t+1} = λ₂k_t − (φ₀λ₁)⁻¹∑_j λ₁^{−j}b_{t+j}` solves (11.10.2) whenever the forward sums
  converge (`eq_11_10_8`), and for `b` in weighted `ℓ²(β)` and `βλ₁² > 1 > βλ₂²` it lies in
  `ℓ²(β)` (`la_solution_wl2`), as claimed on p. 421 (`la_forcing_wl2`, `la_p421_claim`);
* **uniqueness** (beyond the text, proposal decision 5): with `βλ₁² > 1`, two solutions in
  `ℓ²(β)` with the same `k₀` coincide (`la_unique`), so with split roots (11.10.8) is the unique
  `ℓ²(β)` solution (`la_split_exists_unique`);
* the root classification of §11.10.2: both roots small gives a solution in `ℓ²(β)` for every
  `k₁` (`la_both_small`, a continuum); both roots large gives at most one solution in `ℓ²(β)`,
  whatever `k₀` (`la_both_large_unique`), hence none when `b = 0` and `k₀ ≠ 0`
  (`la_both_large_none`) — but the book's "there exists no equilibrium allocation" is false as
  printed (`la_both_large_printed_false`);
* §11.10.1: `λ₁λ₂ = 1/β` puts one root on each side of `β^{−1/2}`, and `λ₁⁻¹ = βλ₂`
  (`la_planner_split`, `la_planner_inv`).

`ℓ²(β)` is `∑ βᵗx_t² < ∞` (`LaWL2`). The analytic engine is a pair of discrete Gronwall-type
estimates for `x_{t+1} = θx_t + w_t` and `y_t = w_t + θy_{t+1}` with `θ² < 1`.
-/

namespace LS.FiscalPoliciesGrowth

open Finset Filter Topology

/-- The linearised Euler equation (11.10.2) (LS, p. 419):
`φ₀k_{t+2} + φ₁k_{t+1} + φ₂k_t = b_t` for all `t`. -/
def LaSolves (φ0 φ1 φ2 : ℝ) (b k : ℕ → ℝ) : Prop :=
  ∀ t, φ0 * k (t + 2) + φ1 * k (t + 1) + φ2 * k t = b t

/-- The weighted square-summability `∑ βᵗx_t² < ∞` (LS, p. 421). -/
def LaWL2 (β : ℝ) (x : ℕ → ℝ) : Prop := Summable fun t => β ^ t * x t ^ 2

/-- A first-order recursion `k₀` given, `k_{t+1} = r k_t + y_t`. -/
def laPath (k0 r : ℝ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => k0
  | t + 1 => r * laPath k0 r y t + y t

/-- The forward sum `∑_j θʲw_{t+j}` (LS, (11.10.7)–(11.10.8), p. 420). -/
noncomputable def laFwd (θ : ℝ) (w : ℕ → ℝ) (t : ℕ) : ℝ := ∑' j, θ ^ j * w (t + j)

/-- **(11.10.4)** (LS, p. 419): with `φ₁ = −φ₀(λ₁ + λ₂)` and `φ₂ = φ₀λ₁λ₂`,
`φ₀ + φ₁x + φ₂x² = φ₀(1 − λ₁x)(1 − λ₂x)`. -/
theorem eq_11_10_4 {φ0 φ1 φ2 l1 l2 : ℝ} (hφ1 : φ1 = -φ0 * (l1 + l2)) (hφ2 : φ2 = φ0 * l1 * l2)
    (x : ℝ) : φ0 + φ1 * x + φ2 * x ^ 2 = φ0 * (1 - l1 * x) * (1 - l2 * x) := by
  rw [hφ1, hφ2]
  ring

/-- LS, p. 419: the factorisation (11.10.4) holds for all `x` exactly when
`φ₁ = −φ₀(λ₁ + λ₂)` and `φ₂ = φ₀λ₁λ₂`; in particular `φ₂ = λ₁λ₂φ₀`. -/
theorem eq_11_10_4_coeffs {φ0 φ1 φ2 l1 l2 : ℝ} :
    (∀ x : ℝ, φ0 + φ1 * x + φ2 * x ^ 2 = φ0 * (1 - l1 * x) * (1 - l2 * x)) ↔
      (φ1 = -φ0 * (l1 + l2) ∧ φ2 = φ0 * l1 * l2) := by
  constructor
  · intro h
    have h1 := h 1
    have h2 := h (-1)
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩ x
    exact eq_11_10_4 h1 h2 x

/-- **(11.10.5)** (LS, p. 419): `φ(x) = φ₂(x − 1/λ₁)(x − 1/λ₂)` when `λ₁, λ₂ ≠ 0`. -/
theorem eq_11_10_5 {φ0 φ1 φ2 l1 l2 : ℝ} (hφ1 : φ1 = -φ0 * (l1 + l2)) (hφ2 : φ2 = φ0 * l1 * l2)
    (h1 : l1 ≠ 0) (h2 : l2 ≠ 0) (x : ℝ) :
    φ0 + φ1 * x + φ2 * x ^ 2 = φ2 * (x - 1 / l1) * (x - 1 / l2) := by
  rw [eq_11_10_4 hφ1 hφ2, hφ2]
  field_simp
  ring

/-- LS, p. 419: `1/λ₁` and `1/λ₂` are the zeros of `φ`. -/
theorem la_roots {φ0 φ1 φ2 l1 l2 : ℝ} (hφ1 : φ1 = -φ0 * (l1 + l2)) (hφ2 : φ2 = φ0 * l1 * l2)
    (h1 : l1 ≠ 0) (h2 : l2 ≠ 0) :
    φ0 + φ1 * (1 / l1) + φ2 * (1 / l1) ^ 2 = 0 ∧ φ0 + φ1 * (1 / l2) + φ2 * (1 / l2) ^ 2 = 0 := by
  constructor <;> rw [eq_11_10_5 hφ1 hφ2 h1 h2] <;> ring

/-- LS, p. 420, footnote 19: `(1 − λ₁L) = −λ₁L(1 − λ₁⁻¹L⁻¹)` applied to a sequence:
`x_{t+1} − λ₁x_t = −λ₁(x_t − λ₁⁻¹x_{t+1})`. -/
theorem footnote_19 {l1 : ℝ} (h1 : l1 ≠ 0) (x : ℕ → ℝ) (t : ℕ) :
    x (t + 1) - l1 * x t = -l1 * (x t - l1⁻¹ * x (t + 1)) := by
  field_simp
  ring

/-- `laPath` starts at `k₀`. -/
theorem laPath_zero (k0 r : ℝ) (y : ℕ → ℝ) : laPath k0 r y 0 = k0 := rfl

/-- `laPath` satisfies its recursion. -/
theorem laPath_succ (k0 r : ℝ) (y : ℕ → ℝ) (t : ℕ) :
    laPath k0 r y (t + 1) = r * laPath k0 r y t + y t := rfl

/-- The forward sum satisfies `F_t = w_t + θF_{t+1}` when the series converge. -/
theorem la_fwd_step {θ : ℝ} {w : ℕ → ℝ} (hs : ∀ t, Summable fun j => θ ^ j * w (t + j)) (t : ℕ) :
    laFwd θ w t = w t + θ * laFwd θ w (t + 1) := by
  unfold laFwd
  rw [(hs t).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, one_mul, add_zero]
  congr 1
  refine tsum_congr fun j => ?_
  rw [pow_succ, show t + (j + 1) = t + 1 + j by ring]
  ring

/-- The forward series converge for bounded `w` and `|θ| < 1`. -/
theorem la_fwd_summable {θ M : ℝ} {w : ℕ → ℝ} (hθ : |θ| < 1) (hM : ∀ t, |w t| ≤ M) (t : ℕ) :
    Summable fun j => θ ^ j * w (t + j) := by
  refine Summable.of_norm_bounded (g := fun j => M * |θ| ^ j)
    ((summable_geometric_of_lt_one (abs_nonneg θ) hθ).mul_left M) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM (t + j)) (pow_nonneg (abs_nonneg θ) j)

/-- The forward sum of a bounded `w` is bounded by `M/(1 − |θ|)`. -/
theorem la_fwd_bound {θ M : ℝ} {w : ℕ → ℝ} (hθ : |θ| < 1) (hM : ∀ t, |w t| ≤ M) (t : ℕ) :
    |laFwd θ w t| ≤ M * (1 - |θ|)⁻¹ := by
  have hg : HasSum (fun j => M * |θ| ^ j) (M * (1 - |θ|)⁻¹) :=
    (hasSum_geometric_of_lt_one (abs_nonneg θ) hθ).mul_left M
  have := tsum_of_norm_bounded (f := fun j => θ ^ j * w (t + j)) hg fun j => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM (t + j)) (pow_nonneg (abs_nonneg θ) j)
  rwa [Real.norm_eq_abs] at this

/-- A square-summable sequence is bounded by `√(∑ w²)`. -/
theorem la_l2_bounded {w : ℕ → ℝ} (hw : Summable fun t => w t ^ 2) (t : ℕ) :
    |w t| ≤ Real.sqrt (∑' s, w s ^ 2) :=
  Real.abs_le_sqrt (hw.le_tsum t fun s _ => sq_nonneg (w s))

/-- The key one-step estimate: for `θ² < m² `, `0 < m < 1`,
`(θa + b)² ≤ (θ²/m)a² + b²/(1 − m)`. -/
theorem la_step_estimate {θ m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (a b : ℝ) :
    (θ * a + b) ^ 2 ≤ θ ^ 2 / m * a ^ 2 + b ^ 2 / (1 - m) := by
  have h1 : 0 < 1 - m := by linarith
  have : θ ^ 2 / m * a ^ 2 + b ^ 2 / (1 - m) - (θ * a + b) ^ 2 =
      ((1 - m) * θ * a - m * b) ^ 2 / (m * (1 - m)) := by
    field_simp
    ring
  have h2 : 0 ≤ ((1 - m) * θ * a - m * b) ^ 2 / (m * (1 - m)) := by positivity
  linarith

/-- Choice of `m` for the estimate: `|θ| < 1` gives `0 < m < 1` with `θ²/m < 1`. -/
theorem la_choose_m {θ : ℝ} (hθ : θ ^ 2 < 1) :
    ∃ m : ℝ, 0 < m ∧ m < 1 ∧ θ ^ 2 / m < 1 := by
  have habs : |θ| < 1 := (sq_lt_one_iff_abs_lt_one θ).mp hθ
  refine ⟨(1 + |θ|) / 2, by positivity, by linarith, ?_⟩
  have hm : 0 < (1 + |θ|) / 2 := by positivity
  rw [div_lt_one hm, ← sq_abs]
  nlinarith [abs_nonneg θ]

/-- **Backward stability in `ℓ²`**: if `x_{t+1} = θx_t + w_t` with `θ² < 1` and `w ∈ ℓ²`, then
`x ∈ ℓ²`. -/
theorem la_backward_l2 {θ : ℝ} {x w : ℕ → ℝ} (hθ : θ ^ 2 < 1)
    (hrec : ∀ t, x (t + 1) = θ * x t + w t) (hw : Summable fun t => w t ^ 2) :
    Summable fun t => x t ^ 2 := by
  obtain ⟨m, hm0, hm1, ha⟩ := la_choose_m hθ
  set a := θ ^ 2 / m
  set C := 1 / (1 - m)
  have hC : 0 ≤ C := by simp only [C]; exact (one_div_pos.mpr (by linarith)).le
  set W := ∑' t, w t ^ 2
  refine summable_of_sum_range_le (c := (x 0 ^ 2 + C * W) / (1 - a)) (fun t => sq_nonneg _)
    fun n => ?_
  have hstep : ∀ t, x (t + 1) ^ 2 ≤ a * x t ^ 2 + C * w t ^ 2 := by
    intro t
    rw [hrec t]
    have := la_step_estimate hm0 hm1 (θ := θ) (x t) (w t)
    simp only [a, C]
    rw [one_div_mul_eq_div]
    exact this
  have h1 : ∑ t ∈ range n, x (t + 1) ^ 2 ≤ a * ∑ t ∈ range n, x t ^ 2 + C * W := by
    calc ∑ t ∈ range n, x (t + 1) ^ 2 ≤ ∑ t ∈ range n, (a * x t ^ 2 + C * w t ^ 2) :=
          sum_le_sum fun t _ => hstep t
      _ = a * ∑ t ∈ range n, x t ^ 2 + C * ∑ t ∈ range n, w t ^ 2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ a * ∑ t ∈ range n, x t ^ 2 + C * W := by
          have := hw.sum_le_tsum (range n) fun t _ => sq_nonneg (w t)
          nlinarith
  have h2 : ∑ t ∈ range n, x t ^ 2 ≤ x 0 ^ 2 + ∑ t ∈ range n, x (t + 1) ^ 2 := by
    rw [add_comm, ← sum_range_succ' (fun t => x t ^ 2), sum_range_succ]
    nlinarith [sq_nonneg (x n)]
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **Forward stability in `ℓ²`**: if `y_t = w_t + θy_{t+1}` with `θ² < 1`, `y` bounded and
`w ∈ ℓ²`, then `y ∈ ℓ²`. -/
theorem la_forward_l2 {θ M : ℝ} {y w : ℕ → ℝ} (hθ : θ ^ 2 < 1)
    (hrec : ∀ t, y t = w t + θ * y (t + 1)) (hM : ∀ t, |y t| ≤ M)
    (hw : Summable fun t => w t ^ 2) : Summable fun t => y t ^ 2 := by
  obtain ⟨m, hm0, hm1, ha⟩ := la_choose_m hθ
  set a := θ ^ 2 / m
  have ha0 : 0 ≤ a := by positivity
  set C := 1 / (1 - m)
  set W := ∑' t, w t ^ 2
  refine summable_of_sum_range_le (c := (a * M ^ 2 + C * W) / (1 - a)) (fun t => sq_nonneg _)
    fun n => ?_
  have hstep : ∀ t, y t ^ 2 ≤ a * y (t + 1) ^ 2 + C * w t ^ 2 := by
    intro t
    rw [hrec t, add_comm]
    have := la_step_estimate hm0 hm1 (θ := θ) (y (t + 1)) (w t)
    simp only [a, C]
    rw [one_div_mul_eq_div]
    exact this
  have hMsq : y n ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM n) 2
  have h1 : ∑ t ∈ range n, y t ^ 2 ≤ a * ∑ t ∈ range n, y (t + 1) ^ 2 + C * W := by
    calc ∑ t ∈ range n, y t ^ 2 ≤ ∑ t ∈ range n, (a * y (t + 1) ^ 2 + C * w t ^ 2) :=
          sum_le_sum fun t _ => hstep t
      _ = a * ∑ t ∈ range n, y (t + 1) ^ 2 + C * ∑ t ∈ range n, w t ^ 2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ a * ∑ t ∈ range n, y (t + 1) ^ 2 + C * W := by
          have := hw.sum_le_tsum (range n) fun t _ => sq_nonneg (w t)
          have hC : 0 ≤ C := by simp only [C]; exact (one_div_pos.mpr (by linarith)).le
          nlinarith
  have h2 : ∑ t ∈ range n, y (t + 1) ^ 2 ≤ ∑ t ∈ range n, y t ^ 2 + M ^ 2 := by
    have : ∑ t ∈ range n, y (t + 1) ^ 2 + y 0 ^ 2 = ∑ t ∈ range n, y t ^ 2 + y n ^ 2 := by
      rw [← sum_range_succ' (fun t => y t ^ 2), sum_range_succ]
    nlinarith [sq_nonneg (y 0)]
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- Weighted square-summability is square-summability of `(√β)ᵗx_t`. -/
theorem la_wl2_iff_scaled {β : ℝ} (hβ : 0 ≤ β) (x : ℕ → ℝ) :
    LaWL2 β x ↔ Summable fun t => (Real.sqrt β ^ t * x t) ^ 2 := by
  unfold LaWL2
  have : ∀ t, (Real.sqrt β ^ t * x t) ^ 2 = β ^ t * x t ^ 2 := by
    intro t
    rw [mul_pow, ← pow_mul, mul_comm t 2, pow_mul, Real.sq_sqrt hβ]
  simp only [this]

/-- **Backward stability in `ℓ²(β)`**: if `x_{t+1} = rx_t + w_t` with `βr² < 1` and
`w ∈ ℓ²(β)`, then `x ∈ ℓ²(β)`. -/
theorem la_backward_wl2 {β r : ℝ} (hβ : 0 < β) {x w : ℕ → ℝ} (hr : β * r ^ 2 < 1)
    (hrec : ∀ t, x (t + 1) = r * x t + w t) (hw : LaWL2 β w) : LaWL2 β x := by
  set s := Real.sqrt β
  have hs : 0 < s := Real.sqrt_pos.mpr hβ
  rw [la_wl2_iff_scaled hβ.le] at hw ⊢
  have hθ : (s * r) ^ 2 < 1 := by rw [mul_pow, Real.sq_sqrt hβ.le]; exact hr
  refine la_backward_l2 (θ := s * r) (w := fun t => s * (s ^ t * w t)) hθ (fun t => ?_) ?_
  · rw [hrec t, pow_succ]
    ring
  · have := hw.mul_left (s ^ 2)
    simpa [mul_pow] using this

/-- If `x_t = rᵗx₀` with `βr² > 1` and `x ∈ ℓ²(β)`, then `x₀ = 0`. -/
theorem la_geom_wl2_zero {β r : ℝ} {x : ℕ → ℝ} (hr : 1 < β * r ^ 2)
    (hx : ∀ t, x t = r ^ t * x 0) (hw : LaWL2 β x) : x 0 = 0 := by
  have hlim := hw.tendsto_atTop_zero
  have hle : ∀ t, x 0 ^ 2 ≤ β ^ t * x t ^ 2 := by
    intro t
    rw [hx t, mul_pow, ← pow_mul, mul_comm t 2, pow_mul, ← mul_assoc, ← mul_pow]
    have : 1 ≤ (β * r ^ 2) ^ t := one_le_pow₀ hr.le
    nlinarith [sq_nonneg (x 0)]
  have := ge_of_tendsto' hlim hle
  have h0 : x 0 ^ 2 = 0 := le_antisymm this (sq_nonneg _)
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h0

/-- `ℓ²(β)` is closed under differences. -/
theorem la_wl2_sub {β : ℝ} (hβ : 0 ≤ β) {x y : ℕ → ℝ} (hx : LaWL2 β x) (hy : LaWL2 β y) :
    LaWL2 β (fun t => x t - y t) := by
  unfold LaWL2 at *
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hβ t) (sq_nonneg _))
    (fun t => ?_) ((hx.mul_left 2).add (hy.mul_left 2))
  have hb : 0 ≤ β ^ t := pow_nonneg hβ t
  nlinarith [sq_nonneg (x t + y t)]

/-- `ℓ²(β)` is closed under addition. -/
theorem la_wl2_add {β : ℝ} (hβ : 0 ≤ β) {x y : ℕ → ℝ} (hx : LaWL2 β x) (hy : LaWL2 β y) :
    LaWL2 β (fun t => x t + y t) := by
  unfold LaWL2 at *
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hβ t) (sq_nonneg _))
    (fun t => ?_) ((hx.mul_left 2).add (hy.mul_left 2))
  have hb : 0 ≤ β ^ t := pow_nonneg hβ t
  nlinarith [sq_nonneg (x t - y t)]

/-- `ℓ²(β)` is closed under scalar multiplication. -/
theorem la_wl2_smul {β : ℝ} (c : ℝ) {x : ℕ → ℝ} (hx : LaWL2 β x) :
    LaWL2 β (fun t => c * x t) := by
  unfold LaWL2 at *
  have := hx.mul_left (c ^ 2)
  refine this.congr fun t => ?_
  ring

/-- `ℓ²(β)` is closed under the forward shift `x ↦ x_{t+1}` (for `β > 0`). -/
theorem la_wl2_shift {β : ℝ} (hβ : 0 < β) {x : ℕ → ℝ} (hx : LaWL2 β x) :
    LaWL2 β (fun t => x (t + 1)) := by
  unfold LaWL2 at *
  have h := ((summable_nat_add_iff 1).mpr hx).mul_left β⁻¹
  refine h.congr fun t => ?_
  rw [pow_succ]
  field_simp

/-- Constants lie in `ℓ²(β)` for `0 ≤ β < 1`. -/
theorem la_wl2_const {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (c : ℝ) : LaWL2 β (fun _ => c) := by
  unfold LaWL2
  exact (summable_geometric_of_lt_one hβ0 hβ1).mul_right _

/-- `ℓ²(β)` is closed under finite sums. -/
theorem la_wl2_sum {β : ℝ} (hβ : 0 ≤ β) {ι : Type*} (s : Finset ι) {x : ι → ℕ → ℝ}
    (hx : ∀ i ∈ s, LaWL2 β (x i)) : LaWL2 β (fun t => ∑ i ∈ s, x i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [LaWL2]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact la_wl2_add hβ (hx a (mem_insert_self a s))
      (ih fun i hi => hx i (mem_insert_of_mem hi))

/-- LS, p. 421: if every component of `z_t ∈ ℝᵐ` satisfies `∑ βᵗz_{it}² < ∞` (equivalently
`∑ βᵗz_t·z_t < ∞`) and `0 < β < 1`, the forcing `b_t = A₀ + A₁·z_t + A₂·z_{t+1}` lies in
`ℓ²(β)`. -/
theorem la_forcing_wl2 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {m : ℕ} (A0 : ℝ)
    (A1 A2 : Fin m → ℝ) {z : ℕ → Fin m → ℝ} (hz : ∀ i, LaWL2 β (fun t => z t i)) :
    LaWL2 β (fun t => A0 + A1 ⬝ᵥ z t + A2 ⬝ᵥ z (t + 1)) := by
  have hsh : ∀ i, LaWL2 β (fun t => z (t + 1) i) := fun i =>
    la_wl2_shift (x := fun t => z t i) hβ0 (hz i)
  have h1 : LaWL2 β (fun t => A1 ⬝ᵥ z t) := by
    have : LaWL2 β (fun t => ∑ i, A1 i * z t i) :=
      la_wl2_sum (x := fun i t => A1 i * z t i) hβ0.le Finset.univ
        fun i _ => la_wl2_smul (A1 i) (hz i)
    exact this
  have h2 : LaWL2 β (fun t => A2 ⬝ᵥ z (t + 1)) := by
    have : LaWL2 β (fun t => ∑ i, A2 i * z (t + 1) i) :=
      la_wl2_sum (x := fun i t => A2 i * z (t + 1) i) hβ0.le Finset.univ
        fun i _ => la_wl2_smul (A2 i) (hsh i)
    exact this
  exact la_wl2_add hβ0.le (la_wl2_add hβ0.le (la_wl2_const hβ0.le hβ1 A0) h1) h2

/-- The solution (11.10.8): `k₀` given and
`k_{t+1} = λ₂k_t − (φ₀λ₁)⁻¹∑_{j≥0} λ₁^{−j}b_{t+j}`. -/
noncomputable def laSolution (φ0 l1 l2 k0 : ℝ) (b : ℕ → ℝ) : ℕ → ℝ :=
  laPath k0 l2 (fun t => -(φ0 * l1)⁻¹ * laFwd l1⁻¹ b t)

/-- LS, p. 420: the coefficient `−λ₂φ₂⁻¹` of (11.10.8) is `−(φ₀λ₁)⁻¹` when `φ₂ = φ₀λ₁λ₂` and
`λ₂ ≠ 0`. -/
theorem la_coeff {φ0 φ2 l1 l2 : ℝ} (hφ2 : φ2 = φ0 * l1 * l2) (h2 : l2 ≠ 0) (hφ0 : φ0 ≠ 0)
    (h1 : l1 ≠ 0) : -l2 * φ2⁻¹ = -(φ0 * l1)⁻¹ := by
  rw [hφ2]
  field_simp

/-- **(11.10.7)–(11.10.8)** (LS, p. 420): if `φ₀, λ₁ ≠ 0` and the forward sums
`∑_j λ₁^{−j}b_{t+j}` converge, the path `laSolution` solves (11.10.2) from any `k₀`: the stable
root is solved backward and the unstable root forward. -/
theorem eq_11_10_8 {φ0 φ1 φ2 l1 l2 k0 : ℝ} {b : ℕ → ℝ} (hφ0 : φ0 ≠ 0) (h1 : l1 ≠ 0)
    (hφ1 : φ1 = -φ0 * (l1 + l2)) (hφ2 : φ2 = φ0 * l1 * l2)
    (hs : ∀ t, Summable fun j => l1⁻¹ ^ j * b (t + j)) :
    LaSolves φ0 φ1 φ2 b (laSolution φ0 l1 l2 k0 b) ∧ laSolution φ0 l1 l2 k0 b 0 = k0 := by
  refine ⟨fun t => ?_, rfl⟩
  subst hφ1 hφ2
  set y : ℕ → ℝ := fun t => -(φ0 * l1)⁻¹ * laFwd l1⁻¹ b t
  have key : φ0 * (y (t + 1) - l1 * y t) = b t := by
    simp only [y]
    rw [la_fwd_step hs t]
    field_simp
    ring
  have e1 : laSolution φ0 l1 l2 k0 b (t + 2) =
      l2 * laSolution φ0 l1 l2 k0 b (t + 1) + y (t + 1) := laPath_succ _ _ _ (t + 1)
  have e2 : laSolution φ0 l1 l2 k0 b (t + 1) = l2 * laSolution φ0 l1 l2 k0 b t + y t :=
    laPath_succ _ _ _ t
  linear_combination φ0 * e1 - φ0 * l1 * e2 + key

/-- LS, p. 421 (with the forward inversion of (11.10.7)): if `b ∈ ℓ²(β)`, `0 < β`,
`βλ₁² > 1` and `βλ₂² < 1`, the forward sums converge and the solution (11.10.8) lies in
`ℓ²(β)`. -/
theorem la_solution_wl2 {β φ0 l1 l2 k0 : ℝ} {b : ℕ → ℝ} (hβ : 0 < β) (h1 : 1 < β * l1 ^ 2)
    (h2 : β * l2 ^ 2 < 1) (hb : LaWL2 β b) :
    (∀ t, Summable fun j => l1⁻¹ ^ j * b (t + j)) ∧ LaWL2 β (laSolution φ0 l1 l2 k0 b) := by
  set s := Real.sqrt β
  have hs : 0 < s := Real.sqrt_pos.mpr hβ
  have hss : s ^ 2 = β := Real.sq_sqrt hβ.le
  have hl1 : l1 ≠ 0 := by
    rintro rfl
    simp at h1
    linarith
  set θ := (s * l1)⁻¹
  have hθ : θ ^ 2 < 1 := by
    simp only [θ]
    rw [inv_pow, mul_pow, hss]
    exact inv_lt_one_of_one_lt₀ h1
  have hθa : |θ| < 1 := (sq_lt_one_iff_abs_lt_one θ).mp hθ
  set B : ℕ → ℝ := fun t => s ^ t * b t
  have hB : Summable fun t => B t ^ 2 := (la_wl2_iff_scaled hβ.le b).mp hb
  set M := Real.sqrt (∑' t, B t ^ 2)
  have hBM : ∀ t, |B t| ≤ M := la_l2_bounded hB
  have hsG : ∀ t, Summable fun j => θ ^ j * B (t + j) := la_fwd_summable hθa hBM
  have hterm : ∀ t j, l1⁻¹ ^ j * b (t + j) = (s ^ t)⁻¹ * (θ ^ j * B (t + j)) := by
    intro t j
    simp only [θ, B, inv_pow, mul_pow, pow_add]
    field_simp
  have hsum : ∀ t, Summable fun j => l1⁻¹ ^ j * b (t + j) := by
    intro t
    simp only [hterm t]
    exact (hsG t).mul_left _
  refine ⟨hsum, ?_⟩
  have hF : ∀ t, laFwd l1⁻¹ b t = (s ^ t)⁻¹ * laFwd θ B t := by
    intro t
    unfold laFwd
    simp only [hterm t]
    rw [tsum_mul_left]
  -- the forward sum of `B` is in `ℓ²`
  have hG : Summable fun t => laFwd θ B t ^ 2 :=
    la_forward_l2 hθ (la_fwd_step hsG) (la_fwd_bound hθa hBM) hB
  -- the forcing of the backward recursion is in `ℓ²(β)`
  have hy : LaWL2 β (fun t => -(φ0 * l1)⁻¹ * laFwd l1⁻¹ b t) := by
    rw [la_wl2_iff_scaled hβ.le]
    have := hG.mul_left ((φ0 * l1)⁻¹ ^ 2)
    refine this.congr fun t => ?_
    rw [hF t]
    have : s ^ t ≠ 0 := pow_ne_zero t hs.ne'
    field_simp
    rfl
  exact la_backward_wl2 hβ h2 (fun t => laPath_succ _ _ _ t) hy

/-- **Uniqueness by forward inversion** (LS, §11.10.2, p. 422; beyond the text, proposal
decision 5): if `φ₀ ≠ 0`, the factorisation (11.10.4) holds and `βλ₁² > 1`, two solutions of
(11.10.2) in `ℓ²(β)` with the same `k₀` are equal. -/
theorem la_unique {β φ0 φ1 φ2 l1 l2 : ℝ} {b k k' : ℕ → ℝ} (hβ : 0 < β) (hφ0 : φ0 ≠ 0)
    (hφ1 : φ1 = -φ0 * (l1 + l2)) (hφ2 : φ2 = φ0 * l1 * l2) (h1 : 1 < β * l1 ^ 2)
    (hk : LaSolves φ0 φ1 φ2 b k) (hk' : LaSolves φ0 φ1 φ2 b k') (h0 : k 0 = k' 0)
    (hw : LaWL2 β k) (hw' : LaWL2 β k') : k = k' := by
  set d : ℕ → ℝ := fun t => k t - k' t
  have hd : LaWL2 β d := la_wl2_sub hβ.le hw hw'
  set e : ℕ → ℝ := fun t => d (t + 1) - l2 * d t
  have he_step : ∀ t, e (t + 1) = l1 * e t := by
    intro t
    have h := hk t
    have h' := hk' t
    rw [hφ1, hφ2] at h h'
    have : φ0 * (e (t + 1) - l1 * e t) = 0 := by
      simp only [e, d]
      rw [show t + 1 + 1 = t + 2 by ring]
      linear_combination h - h'
    rcases mul_eq_zero.mp this with h0' | h0'
    · exact absurd h0' hφ0
    · linarith
  have he_geom : ∀ t, e t = l1 ^ t * e 0 := by
    intro t
    induction t with
    | zero => simp
    | succ n ih => rw [he_step n, ih, pow_succ]; ring
  have hew : LaWL2 β e := by
    have := la_wl2_sub hβ.le (la_wl2_shift hβ hd) (la_wl2_smul l2 hd)
    exact this
  have he0 : e 0 = 0 := la_geom_wl2_zero h1 he_geom hew
  have hd_step : ∀ t, d (t + 1) = l2 * d t := by
    intro t
    have := he_geom t
    rw [he0, mul_zero] at this
    simp only [e] at this
    linarith
  have hd0 : ∀ t, d t = 0 := by
    intro t
    induction t with
    | zero => simp [d, h0]
    | succ n ih => rw [hd_step n, ih, mul_zero]
  funext t
  have := hd0 t
  simp only [d] at this
  linarith

/-- LS, §11.10.2, p. 422: when the roots split (`βλ₁² > 1 > βλ₂²`), for every `k₀` and every
`b ∈ ℓ²(β)` there is exactly one solution of (11.10.2) in `ℓ²(β)` starting at `k₀`, namely
(11.10.8). -/
theorem la_split_exists_unique {β φ0 φ1 φ2 l1 l2 k0 : ℝ} {b : ℕ → ℝ} (hβ : 0 < β)
    (hφ0 : φ0 ≠ 0) (hφ1 : φ1 = -φ0 * (l1 + l2)) (hφ2 : φ2 = φ0 * l1 * l2)
    (h1 : 1 < β * l1 ^ 2) (h2 : β * l2 ^ 2 < 1) (hb : LaWL2 β b) :
    ∃! k : ℕ → ℝ, LaSolves φ0 φ1 φ2 b k ∧ k 0 = k0 ∧ LaWL2 β k := by
  have hl1 : l1 ≠ 0 := by
    rintro rfl
    simp at h1
    linarith
  obtain ⟨hs, hw⟩ := la_solution_wl2 (φ0 := φ0) (k0 := k0) hβ h1 h2 hb
  obtain ⟨hsol, h0⟩ := eq_11_10_8 (k0 := k0) hφ0 hl1 hφ1 hφ2 hs
  refine ⟨laSolution φ0 l1 l2 k0 b, ⟨hsol, h0, hw⟩, fun k ⟨hk, hk0, hkw⟩ => ?_⟩
  exact la_unique hβ hφ0 hφ1 hφ2 h1 hk hsol (by rw [hk0, h0]) hkw hw

/-- LS, §11.10.2, p. 422: if both roots are below `β^{−1/2}` (`βλᵢ² < 1`), then for every `k₀`
and every `k₁` there is a solution of (11.10.2) in `ℓ²(β)`: a continuum of equilibria. -/
theorem la_both_small {β φ0 φ1 φ2 l1 l2 : ℝ} {b : ℕ → ℝ} (hβ : 0 < β) (hφ0 : φ0 ≠ 0)
    (hφ1 : φ1 = -φ0 * (l1 + l2)) (hφ2 : φ2 = φ0 * l1 * l2) (h1 : β * l1 ^ 2 < 1)
    (h2 : β * l2 ^ 2 < 1) (hb : LaWL2 β b) (k0 k1 : ℝ) :
    ∃ k : ℕ → ℝ, LaSolves φ0 φ1 φ2 b k ∧ k 0 = k0 ∧ k 1 = k1 ∧ LaWL2 β k := by
  set x := laPath (k1 - l2 * k0) l1 (fun t => b t / φ0)
  set k := laPath k0 l2 x
  have hx : LaWL2 β x := by
    refine la_backward_wl2 hβ h1 (fun t => laPath_succ _ _ _ t) ?_
    have := la_wl2_smul φ0⁻¹ hb
    refine this.congr fun t => ?_
    simp only [div_eq_inv_mul]
  refine ⟨k, fun t => ?_, rfl, ?_, la_backward_wl2 hβ h2 (fun t => laPath_succ _ _ _ t) hx⟩
  · have e1 : k (t + 2) = l2 * k (t + 1) + x (t + 1) := laPath_succ _ _ _ (t + 1)
    have e2 : k (t + 1) = l2 * k t + x t := laPath_succ _ _ _ t
    have e3 : x (t + 1) = l1 * x t + b t / φ0 := laPath_succ _ _ _ t
    rw [e1, e2, e3, hφ1, hφ2]
    field_simp
    ring
  · change l2 * k0 + x 0 = k1
    simp only [x, laPath_zero]
    ring

/-- LS, §11.10.2, p. 422: if both roots exceed `β^{−1/2}` (`βλᵢ² > 1`), there is at most one
solution of (11.10.2) in `ℓ²(β)` — whatever its initial value. -/
theorem la_both_large_unique {β φ0 φ1 φ2 l1 l2 : ℝ} {b k k' : ℕ → ℝ} (hβ : 0 < β)
    (hφ0 : φ0 ≠ 0) (hφ1 : φ1 = -φ0 * (l1 + l2)) (hφ2 : φ2 = φ0 * l1 * l2)
    (h1 : 1 < β * l1 ^ 2) (h2 : 1 < β * l2 ^ 2) (hk : LaSolves φ0 φ1 φ2 b k)
    (hk' : LaSolves φ0 φ1 φ2 b k') (hw : LaWL2 β k) (hw' : LaWL2 β k') : k = k' := by
  set d : ℕ → ℝ := fun t => k t - k' t
  have hd : LaWL2 β d := la_wl2_sub hβ.le hw hw'
  set e : ℕ → ℝ := fun t => d (t + 1) - l2 * d t
  have he_step : ∀ t, e (t + 1) = l1 * e t := by
    intro t
    have h := hk t
    have h' := hk' t
    rw [hφ1, hφ2] at h h'
    have : φ0 * (e (t + 1) - l1 * e t) = 0 := by
      simp only [e, d]
      rw [show t + 1 + 1 = t + 2 by ring]
      linear_combination h - h'
    rcases mul_eq_zero.mp this with h0' | h0'
    · exact absurd h0' hφ0
    · linarith
  have he_geom : ∀ t, e t = l1 ^ t * e 0 := by
    intro t
    induction t with
    | zero => simp
    | succ n ih => rw [he_step n, ih, pow_succ]; ring
  have he0 : e 0 = 0 :=
    la_geom_wl2_zero h1 he_geom (la_wl2_sub hβ.le (la_wl2_shift hβ hd) (la_wl2_smul l2 hd))
  have hd_geom : ∀ t, d t = l2 ^ t * d 0 := by
    intro t
    induction t with
    | zero => simp
    | succ n ih =>
      have := he_geom n
      rw [he0, mul_zero] at this
      simp only [e] at this
      rw [show d (n + 1) = l2 * d n by linarith, ih, pow_succ]
      ring
  have hd0 := la_geom_wl2_zero h2 hd_geom hd
  funext t
  have := hd_geom t
  rw [hd0, mul_zero] at this
  simp only [d] at this
  linarith

/-- LS, §11.10.2, p. 422 (corrected): with both roots above `β^{−1/2}` and `b = 0`, no solution
from `k₀ ≠ 0` lies in `ℓ²(β)`. -/
theorem la_both_large_none {β φ0 φ1 φ2 l1 l2 : ℝ} {k : ℕ → ℝ} (hβ : 0 < β) (hφ0 : φ0 ≠ 0)
    (hφ1 : φ1 = -φ0 * (l1 + l2)) (hφ2 : φ2 = φ0 * l1 * l2) (h1 : 1 < β * l1 ^ 2)
    (h2 : 1 < β * l2 ^ 2) (hk : LaSolves φ0 φ1 φ2 (fun _ => 0) k) (hk0 : k 0 ≠ 0) :
    ¬ LaWL2 β k := by
  intro hw
  have h0 : LaSolves φ0 φ1 φ2 (fun _ => 0) (fun _ => 0) := fun t => by simp
  have hw0 : LaWL2 β (fun _ => (0 : ℝ)) := by simp [LaWL2]
  have := la_both_large_unique hβ hφ0 hφ1 hφ2 h1 h2 hk h0 hw hw0
  exact hk0 (congrFun this 0)

/-- LS, §11.10.2, p. 422: the printed claim "if both `λᵢ`'s exceed `1/√β`, there exists no
equilibrium allocation for which `∑ βᵗk_t² < ∞`" is false as stated: with `β = 1/2`,
`λ₁ = λ₂ = 2`, `φ₀ = 1` and `b = 0`, the path `k ≡ 0` solves (11.10.2) and lies in `ℓ²(β)`. -/
theorem la_both_large_printed_false :
    ∃ (β φ0 φ1 φ2 l1 l2 : ℝ) (b k : ℕ → ℝ), 0 < β ∧ β < 1 ∧ φ0 ≠ 0 ∧
      φ1 = -φ0 * (l1 + l2) ∧ φ2 = φ0 * l1 * l2 ∧ 1 < β * l1 ^ 2 ∧ 1 < β * l2 ^ 2 ∧
      LaSolves φ0 φ1 φ2 b k ∧ LaWL2 β k := by
  refine ⟨1 / 2, 1, -4, 4, 2, 2, fun _ => 0, fun _ => 0, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, fun t => by simp, ?_⟩
  simp [LaWL2]

/-- §11.10.1 (LS, p. 421): if `λ₁λ₂ = 1/β` with `0 < λ₂ < λ₁` (and `0 < β < 1`), then
`λ₂ < β^{−1/2} < λ₁`, i.e. `βλ₂² < 1 < βλ₁²`, and `λ₁ > 1`. -/
theorem la_planner_split {β l1 l2 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (h2 : 0 < l2)
    (h12 : l2 < l1) (hprod : l1 * l2 = 1 / β) :
    β * l2 ^ 2 < 1 ∧ 1 < β * l1 ^ 2 ∧ 1 < l1 := by
  have hb : β * (l1 * l2) = 1 := by rw [hprod]; field_simp
  have h1 : 0 < l1 := by linarith
  have hgt : 1 < l1 * l2 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  by_contra h
  have h' : l1 ≤ 1 := not_lt.mp h
  nlinarith [mul_lt_mul_of_pos_left h12 h1, mul_le_mul h' h' h1.le zero_le_one]

/-- §11.10.1 (LS, p. 421): when `λ₁λ₂ = 1/β`, the feedforward decay rate is `λ₁⁻¹ = βλ₂`. -/
theorem la_planner_inv {β l1 l2 : ℝ} (hβ : β ≠ 0) (hprod : l1 * l2 = 1 / β) : l1⁻¹ = β * l2 := by
  have h1 : l1 ≠ 0 := by
    rintro rfl
    simp at hprod
    exact hβ (by simpa using hprod.symm)
  field_simp
  field_simp at hprod
  linarith

/-- LS, p. 421: the book's claim — with `λ₂ < β^{−1/2}` (and the split of §11.10.1) the
linear approximation satisfies `∑ βᵗk_t² < ∞` for all `z_t` with `∑ βᵗz_t·z_t < ∞`. -/
theorem la_p421_claim {β φ0 l1 l2 k0 A0 : ℝ} {m : ℕ} {A1 A2 : Fin m → ℝ}
    {z : ℕ → Fin m → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (h1 : 1 < β * l1 ^ 2)
    (h2 : β * l2 ^ 2 < 1) (hz : ∀ i, LaWL2 β (fun t => z t i)) :
    LaWL2 β (laSolution φ0 l1 l2 k0 (fun t => A0 + A1 ⬝ᵥ z t + A2 ⬝ᵥ z (t + 1))) :=
  (la_solution_wl2 hβ0 h1 h2 (la_forcing_wl2 hβ0 hβ1 A0 A1 A2 hz)).2

end LS.FiscalPoliciesGrowth
