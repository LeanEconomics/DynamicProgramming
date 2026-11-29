/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.StrongLaw
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Averages of short-sample covariances (consistency)

HM, §4.2.4 ("Consistency"), pp. 169–171. For one simulated sample `x_t, y_t`, `t = 1, …, T`, and
lag `k`, write `n = T − k` (the number of products). The book's estimators (4.25a)–(4.25c) are,
with the indices shifted to start at `0`, `x̄ = (1/n)Σ_{i<n}x_{i+k}`, `ȳ = (1/n)Σ_{i<n}y_i` and
`c_k = (1/(n − 1))Σ_{i<n}(x_{i+k} − x̄)(y_i − ȳ)`.

* `eq_4_26`: `c_k = (1/(n − 1))Σᵢx_{i+k}y_i − (1/(n(n − 1)))ΣᵢΣⱼx_{i+k}y_j`.
* `double_sum_diff`: `ΣᵢΣⱼf(i − j) = nf(0) + Σ_{s=1}^{n−1}(n − s)(f(s) + f(−s))`.
* `eq_4_27`, **corrected**: if `E x_ty_u = γ_{t−u} + μ_xμ_y` (covariance stationarity), then
  `E c_k = γ_k − Σ_{s=1}^{n−1}(n − s)(γ_{k+s} + γ_{k−s})/(n(n − 1))`. The book's (4.27) puts the
  weight `n − 1` on `γ_{k−s}` and no weight on `γ_{k+s}` (its own previous display has the
  right weight `T − s − k`); `eq_4_27_printed_false` shows the two differ for the AR(1)
  covariances `γ_m = (1/2)^{|m|}/(3/4)`, `T = 3`, `k = 0`, and `eq_4_27_biased` that `E c_k ≠ γ_k`
  there.
* `eq_4_27_plim`: by the strong law, the average `(1/N)Σᵢc_kⁱ` over iid simulations converges
  almost surely to `E c_k` (the book writes `Σᵢ plim c_kⁱ` for `plim (1/N)Σᵢc_kⁱ`).
* `grand_cov_identity`, `grand_cov_limit`, **corrected**: replacing `x̄ⁱ, ȳⁱ` by the grand means
  over all simulations, the estimator with divisor `d` converges almost surely to `nγ_k/d`;
  with the book's divisor `d = n − 1 = T − 1 − k` the limit is `(T − k)/(T − 1 − k)·γ_k`, not
  `γ_k` as the book claims; the divisor must be `T − k` (`grand_cov_consistent`).
-/

namespace HM.PerturbationApplications

open Finset Filter Topology MeasureTheory ProbabilityTheory

/-- HM, (4.25a), p. 169: `x̄ = (1/n)Σ_{i<n}x_{i+k}` (`n = T − k`). -/
noncomputable def xbarK (n k : ℕ) (x : ℕ → ℝ) : ℝ := (∑ i ∈ range n, x (i + k)) / n

/-- HM, (4.25b), p. 169: `ȳ = (1/n)Σ_{i<n}y_i`. -/
noncomputable def ybarK (n : ℕ) (y : ℕ → ℝ) : ℝ := (∑ i ∈ range n, y i) / n

/-- HM, (4.25c), p. 169: `c_k = (1/(n − 1))Σ_{i<n}(x_{i+k} − x̄)(y_i − ȳ)`. -/
noncomputable def sampCov (n k : ℕ) (x y : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range n, (x (i + k) - xbarK n k x) * (y i - ybarK n y)) / (n - 1)

/-- HM, p. 170: `c_k = (1/(n − 1))Σᵢx_{i+k}y_i − (1/(n(n − 1)))ΣᵢΣⱼx_{i+k}y_j`. -/
theorem eq_4_26 {n : ℕ} (hn : n ≠ 0) (k : ℕ) (x y : ℕ → ℝ) :
    sampCov n k x y = (∑ i ∈ range n, x (i + k) * y i) / (n - 1) -
      (∑ i ∈ range n, ∑ j ∈ range n, x (i + k) * y j) / (n * (n - 1)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold sampCov xbarK ybarK
  have e : ∑ i ∈ range n, (x (i + k) - (∑ i ∈ range n, x (i + k)) / n) *
      (y i - (∑ i ∈ range n, y i) / n) = ∑ i ∈ range n, x (i + k) * y i -
        (∑ i ∈ range n, ∑ j ∈ range n, x (i + k) * y j) / n := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_range,
      nsmul_eq_mul]
    field_simp
    ring
  rw [e, sub_div, div_div]

/-- `ΣᵢΣⱼf(i − j) = nf(0) + Σ_{s<n}(n − s − 1)(f(s + 1) + f(−(s + 1)))` (the double sum of a
function of the difference of the indices, grouped by the lag `s + 1`). -/
theorem double_sum_diff (f : ℤ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, f ((i : ℤ) - j) =
      n * f 0 + ∑ s ∈ range n, ((n : ℝ) - s - 1) * (f (s + 1) + f (-(s + 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), f ((i : ℤ) - j) =
        ∑ i ∈ range n, ∑ j ∈ range n, f ((i : ℤ) - j) + ∑ i ∈ range n, f ((i : ℤ) - n) +
          (∑ j ∈ range n, f ((n : ℤ) - j) + f 0) := by
      rw [sum_range_succ]
      simp only [sum_range_succ, sub_self, sum_add_distrib]
    have h2 : ∑ j ∈ range n, f ((n : ℤ) - j) = ∑ s ∈ range n, f (s + 1) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      congr 1
      omega
    have h3 : ∑ i ∈ range n, f ((i : ℤ) - n) = ∑ s ∈ range n, f (-(s + 1)) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      congr 1
      omega
    rw [h1, ih, h2, h3, sum_range_succ]
    push_cast
    have e : ∑ s ∈ range n, ((n : ℝ) + 1 - s - 1) * (f (s + 1) + f (-(s + 1))) =
        ∑ s ∈ range n, ((n : ℝ) - s - 1) * (f (s + 1) + f (-(s + 1))) +
          ∑ s ∈ range n, (f (s + 1) + f (-(s + 1))) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun s _ => by ring
    rw [e, sum_add_distrib]
    ring

/-- HM, (4.27), p. 171, **corrected**: the expected sample covariance
`E c_k = γ_k − Σ_{s=1}^{n−1}(n − s)(γ_{k+s} + γ_{k−s})/(n(n − 1))`, `n = T − k`, under
`E x_ty_u = γ_{t−u} + μ_xμ_y`. -/
noncomputable def eq_4_27_rhs (n k : ℕ) (γ : ℤ → ℝ) : ℝ :=
  γ k - (∑ s ∈ range n, ((n : ℝ) - s - 1) * (γ (k + (s + 1)) + γ (k + -(s + 1)))) /
    (n * (n - 1))

/-- **(4.27)** (HM, p. 171), **corrected**: for one covariance-stationary simulated sample, with
`E x_ty_u = γ_{t−u} + μ_xμ_y` and integrable products,
`E c_k = γ_k − Σ_{s=1}^{n−1}(n − s)(γ_{k+s} + γ_{k−s})/(n(n − 1))`. -/
theorem eq_4_27 {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (X Y : ℕ → Ω → ℝ) (γ : ℤ → ℝ) (μx μy : ℝ)
    (hint : ∀ t u, Integrable (fun ω => X t ω * Y u ω) μ)
    (hmom : ∀ t u : ℕ, ∫ ω, X t ω * Y u ω ∂μ = γ ((t : ℤ) - u) + μx * μy) :
    ∫ ω, sampCov n k (fun t => X t ω) (fun t => Y t ω) ∂μ = eq_4_27_rhs n k γ := by
  have hn0 : n ≠ 0 := by omega
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [eq_4_26 hn0]
  rw [integral_sub ((integrable_finsetSum _ fun i _ => hint _ _).div_const _)
      ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint _ _).div_const _),
    integral_div, integral_div, integral_finsetSum _ fun i _ => hint _ _,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint _ _]
  rw [sum_congr rfl fun i _ => integral_finsetSum (range n) fun j _ => hint (i + k) j]
  simp only [hmom]
  have hd := double_sum_diff (fun m => γ (k + m)) n
  have e1 : ∑ i ∈ range n, ∑ j ∈ range n, (γ (((i + k : ℕ) : ℤ) - (j : ℤ)) + μx * μy) =
      ∑ i ∈ range n, ∑ j ∈ range n, γ (k + ((i : ℤ) - j)) + n * n * (μx * μy) := by
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    congr 1
    · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      congr 1; push_cast; ring
    · ring
  have e2 : ∑ i ∈ range n, (γ (((i + k : ℕ) : ℤ) - (i : ℤ)) + μx * μy) =
      n * (γ k + μx * μy) := by
    have h : ∀ i : ℕ, γ (((i + k : ℕ) : ℤ) - (i : ℤ)) = γ k := fun i => by
      congr 1; push_cast; ring
    simp only [h, sum_const, card_range, nsmul_eq_mul]
  rw [e1, e2, hd]
  unfold eq_4_27_rhs
  simp only [add_zero]
  field_simp
  ring

/-- The book's printed right-hand side of (4.27) (p. 171), in the same indexing:
`γ_k − Σ_{s=1}^{n−1}(n − 1)γ_{k−s}/(n(n − 1)) − Σ_{s=1}^{n−1}γ_{k+s}/(n(n − 1))`. -/
noncomputable def eq_4_27_printed (n k : ℕ) (γ : ℤ → ℝ) : ℝ :=
  γ k - (∑ s ∈ range (n - 1), ((n : ℝ) - 1) * γ (k + -(s + 1))) / (n * (n - 1)) -
    (∑ s ∈ range (n - 1), γ (k + (s + 1))) / (n * (n - 1))

/-- The autocovariances `γ_m = (1/2)^{|m|}/(3/4)` of the AR(1) process `y_t = y_{t−1}/2 + ε_t`
with unit innovation variance. -/
noncomputable def ar1Half (m : ℤ) : ℝ := (1 / 2 : ℝ) ^ m.natAbs / (3 / 4)

/-- HM, (4.27), p. 171, **the printed formula is wrong**: for the AR(1) covariances
`γ_m = (1/2)^{|m|}/(3/4)`, `T = 3` and `k = 0` the correct expectation is `7/9` and the printed
formula gives `5/6`. -/
theorem eq_4_27_printed_false :
    eq_4_27_rhs 3 0 ar1Half = 7 / 9 ∧ eq_4_27_printed 3 0 ar1Half = 5 / 6 := by
  constructor
  · simp [eq_4_27_rhs, ar1Half, sum_range_succ]
    norm_num
  · simp [eq_4_27_printed, ar1Half, sum_range_succ]
    norm_num

/-- HM, p. 171: the average of short-sample covariances is biased: in the AR(1) example
`E c_0 = 7/9 ≠ γ_0 = 4/3`. -/
theorem eq_4_27_biased : eq_4_27_rhs 3 0 ar1Half ≠ ar1Half 0 := by
  rw [eq_4_27_printed_false.1]
  simp [ar1Half]
  norm_num

/-- HM, p. 170–171 (Khinchine/strong law): for iid simulations `i = 1, …, N` the average
`(1/N)Σᵢc_kⁱ` converges almost surely to `E c_k¹`, which by `eq_4_27` is not `γ_k` in general. -/
theorem eq_4_27_plim {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (C : ℕ → Ω → ℝ) (hint : Integrable (C 0) μ)
    (hindep : Pairwise (Function.onFun (fun f g => IndepFun f g μ) C))
    (hident : ∀ i, IdentDistrib (C i) (C 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ => (∑ i ∈ range N, C i ω) / N) atTop (𝓝 (∫ ω, C 0 ω ∂μ)) :=
  strong_law_ae_real C hint hindep hident

/-- HM, p. 171: the covariance estimator with the grand means `x̄ = (1/(Nn))ΣᵢΣₜx^i_{t+k}`,
`ȳ = (1/(Nn))ΣᵢΣₜy^i_t` and divisor `d`. -/
noncomputable def grandCov (N n k : ℕ) (d : ℝ) (x y : ℕ → ℕ → ℝ) : ℝ :=
  let xb := (∑ i ∈ range N, ∑ t ∈ range n, x i (t + k)) / (N * n)
  let yb := (∑ i ∈ range N, ∑ t ∈ range n, y i t) / (N * n)
  (∑ i ∈ range N, ∑ t ∈ range n, (x i (t + k) - xb) * (y i t - yb)) / (N * d)

/-- The grand-mean estimator in terms of the per-period averages over simulations:
`(1/d)[Σₜ Āₜ − n x̄ ȳ]`, `Āₜ = (1/N)Σᵢx^i_{t+k}y^i_t`. -/
theorem grand_cov_identity {N n : ℕ} (hN : N ≠ 0) (hn : n ≠ 0) (k : ℕ) (d : ℝ)
    (x y : ℕ → ℕ → ℝ) :
    grandCov N n k d x y = (∑ t ∈ range n, (∑ i ∈ range N, x i (t + k) * y i t) / N -
      n * ((∑ t ∈ range n, (∑ i ∈ range N, x i (t + k)) / N) / n) *
        ((∑ t ∈ range n, (∑ i ∈ range N, y i t) / N) / n)) / d := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold grandCov
  simp only []
  set Sxy := ∑ i ∈ range N, ∑ t ∈ range n, x i (t + k) * y i t with hSxy
  set Sx := ∑ i ∈ range N, ∑ t ∈ range n, x i (t + k) with hSx
  set Sy := ∑ i ∈ range N, ∑ t ∈ range n, y i t with hSy
  have h1 : ∑ t ∈ range n, (∑ i ∈ range N, x i (t + k) * y i t) / N = Sxy / N := by
    rw [← sum_div, sum_comm]
  have h2 : ∑ t ∈ range n, (∑ i ∈ range N, x i (t + k)) / N = Sx / N := by
    rw [← sum_div, sum_comm]
  have h3 : ∑ t ∈ range n, (∑ i ∈ range N, y i t) / N = Sy / N := by
    rw [← sum_div, sum_comm]
  have h4 : ∑ i ∈ range N, ∑ t ∈ range n, (x i (t + k) - Sx / (N * n)) * (y i t - Sy / (N * n))
      = Sxy - Sy / (N * n) * Sx - Sx / (N * n) * Sy + N * n * (Sx / (N * n)) * (Sy / (N * n)) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_range,
      nsmul_eq_mul]
    ring
  rw [h1, h2, h3, h4]
  field_simp
  ring

/-- HM, p. 171, **corrected**: if, for each `t`, the per-simulation sequences `x^i_{t+k}`,
`y^i_t` and `x^i_{t+k}y^i_t` are iid across simulations `i` with means `μ_x`, `μ_y` and
`γ_k + μ_xμ_y`, the grand-mean estimator with divisor `d ≠ 0` converges almost surely (as
`N → ∞`) to `nγ_k/d`. -/
theorem grand_cov_limit {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : n ≠ 0) (k : ℕ) {d : ℝ} (hd : d ≠ 0)
    (X Y : ℕ → ℕ → Ω → ℝ) (γk μx μy : ℝ)
    (hP : ∀ t, Integrable (fun ω => X 0 (t + k) ω * Y 0 t ω) μ ∧
      Pairwise (Function.onFun (fun f g => IndepFun f g μ)
        fun i ω => X i (t + k) ω * Y i t ω) ∧
      (∀ i, IdentDistrib (fun ω => X i (t + k) ω * Y i t ω) (fun ω => X 0 (t + k) ω * Y 0 t ω)
        μ μ) ∧ ∫ ω, X 0 (t + k) ω * Y 0 t ω ∂μ = γk + μx * μy)
    (hX : ∀ t, Integrable (X 0 (t + k)) μ ∧ Pairwise (Function.onFun (fun f g => IndepFun f g μ)
      fun i => X i (t + k)) ∧
      (∀ i, IdentDistrib (X i (t + k)) (X 0 (t + k)) μ μ) ∧ ∫ ω, X 0 (t + k) ω ∂μ = μx)
    (hY : ∀ t, Integrable (Y 0 t) μ ∧ Pairwise (Function.onFun (fun f g => IndepFun f g μ)
      fun i => Y i t) ∧
      (∀ i, IdentDistrib (Y i t) (Y 0 t) μ μ) ∧ ∫ ω, Y 0 t ω ∂μ = μy) :
    ∀ᵐ ω ∂μ, Tendsto (fun N => grandCov N n k d (fun i t => X i t ω) (fun i t => Y i t ω))
      atTop (𝓝 (n * γk / d)) := by
  have hPa : ∀ᵐ ω ∂μ, ∀ t, Tendsto (fun N : ℕ => (∑ i ∈ range N, X i (t + k) ω * Y i t ω) / N)
      atTop (𝓝 (γk + μx * μy)) := by
    rw [ae_all_iff]
    intro t
    obtain ⟨h1, h2, h3, h4⟩ := hP t
    have := strong_law_ae_real (fun i ω => X i (t + k) ω * Y i t ω) h1 h2 h3
    rw [h4] at this
    exact this
  have hXa : ∀ᵐ ω ∂μ, ∀ t, Tendsto (fun N : ℕ => (∑ i ∈ range N, X i (t + k) ω) / N)
      atTop (𝓝 μx) := by
    rw [ae_all_iff]
    intro t
    obtain ⟨h1, h2, h3, h4⟩ := hX t
    have := strong_law_ae_real (fun i => X i (t + k)) h1 h2 h3
    rw [h4] at this
    exact this
  have hYa : ∀ᵐ ω ∂μ, ∀ t, Tendsto (fun N : ℕ => (∑ i ∈ range N, Y i t ω) / N)
      atTop (𝓝 μy) := by
    rw [ae_all_iff]
    intro t
    obtain ⟨h1, h2, h3, h4⟩ := hY t
    have := strong_law_ae_real (fun i => Y i t) h1 h2 h3
    rw [h4] at this
    exact this
  filter_upwards [hPa, hXa, hYa] with ω hp hx hy
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hlim : Tendsto (fun N : ℕ => (∑ t ∈ range n, (∑ i ∈ range N, X i (t + k) ω * Y i t ω) / N -
      n * ((∑ t ∈ range n, (∑ i ∈ range N, X i (t + k) ω) / N) / n) *
        ((∑ t ∈ range n, (∑ i ∈ range N, Y i t ω) / N) / n)) / d) atTop
      (𝓝 ((∑ _t ∈ range n, (γk + μx * μy) - n * ((∑ _t ∈ range n, μx) / n) *
        ((∑ _t ∈ range n, μy) / n)) / d)) := by
    refine Tendsto.div_const (Tendsto.sub (tendsto_finsetSum _ fun t _ => hp t)
      ((tendsto_const_nhds.mul ((tendsto_finsetSum _ fun t _ => hx t).div_const _)).mul
        ((tendsto_finsetSum _ fun t _ => hy t).div_const _))) _
  have hval : (∑ _t ∈ range n, (γk + μx * μy) - n * ((∑ _t ∈ range n, μx) / n) *
      ((∑ _t ∈ range n, μy) / n)) / d = n * γk / d := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [grand_cov_identity (N := N) (by omega) hn k d]

/-- HM, p. 171, **correction**: with the book's divisor `T − 1 − k = n − 1` the grand-mean
estimator is not consistent: its limit `nγ_k/(n − 1)` differs from `γ_k` whenever `γ_k ≠ 0`;
with the divisor `T − k = n` it is consistent. -/
theorem grand_cov_consistent {n : ℕ} (hn : 2 ≤ n) (γk : ℝ) :
    (n * γk / (n - 1) = γk ↔ γk = 0) ∧ n * γk / n = γk := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  refine ⟨⟨fun h => ?_, fun h => by simp [h]⟩, by field_simp⟩
  rw [div_eq_iff hn1] at h
  linarith

end HM.PerturbationApplications
