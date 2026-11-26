/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.Tallarini
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exercises 14.9–14.10: long-run risk

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercises 14.9–14.10,
pp. 618–619. Consumption `c_{t+1} = µ + z_t + c_t + σ_cε_{t+1}`, `z_{t+1} = ρz_t + σ_zε_{t+1}`.

* Exercise 14.9 (CRRA): (a) `m' = β(C'/C)^{−γ} = β exp(−γ(µ + z + σ_cε'))` (`exercise_14_9_a`);
  (b) `E_tm' = β exp(−γ(µ + z_t) + γ²σ_c²/2)` (`exercise_14_9_b`); (c)
  `E_t(m'm'') = β² exp(−γ(2µ + (1 + ρ)z_t) + γ²((σ_c + σ_z)² + σ_c²)/2)` (`exercise_14_9_c`);
  (d) both yields rise with `z_t`, the two-period yield by `γ(1 + ρ)/2 < γ` per unit
  (`exercise_14_9_d`); (e) the closed forms of `z_t` and `c_t` (`ex149_z_closed`,
  `ex149_c_closed`), the moments `E_0 exp((1 − γ)c_t)` (`ex149_moment`), and the sufficient
  condition `β exp((1 − γ)µ + (1 − γ)²(σ_c + σ_z/(1 − ρ))²/2) < 1` for the series (1) to converge
  (`exercise_14_9_e`).
* Exercise 14.10 (risk-sensitive recursion (14.7.6)): (a) `U = k₀ + k₁c + k₂z` solves the
  recursion with `k₁ = 1/(1 − β)`, `k₂ = β/((1 − β)(1 − βρ))`,
  `k₀ = β/(1 − β)(k₁µ − (k₁σ_c + k₂σ_z)²/(2θ))` (`exercise_14_10_a`), and these are the only
  such coefficients (`exercise_14_10_a_unique`); (b) the discount factor is
  `β exp(−(c' − c)) exp(wε' − w²/2)` with `w = −(k₁σ_c + k₂σ_z)/θ` (`exercise_14_10_b`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, Exercise 14.9(a), p. 618: `β(C'/C)^{−γ} = β exp(−γ(c' − c))`, and with
`c' − c = µ + z + σ_cε'` this is `β exp(−γ(µ + z + σ_cε'))`. -/
theorem exercise_14_9_a (β γ μ z σ c e : ℝ) :
    β * (Real.exp (μ + z + c + σ * e) / Real.exp c) ^ (-γ) =
      β * Real.exp (-γ * (μ + z + σ * e)) := by
  rw [← Real.exp_sub, ← Real.exp_mul]
  congr 2
  ring

/-- LS, Exercise 14.9(b), p. 618: `E_tm' = β exp(−γ(µ + z_t) + γ²σ_c²/2)`; the short rate rises
with the predictable growth component `z_t`. -/
theorem exercise_14_9_b {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (β γ μ z σ : ℝ) :
    ∫ ω, β * Real.exp (-γ * (μ + z + σ * ε ω)) ∂P =
      β * Real.exp (-γ * (μ + z) + γ ^ 2 * σ ^ 2 / 2) := by
  have e : (fun ω => β * Real.exp (-γ * (μ + z + σ * ε ω))) =
      fun ω => β * Real.exp (-γ * (μ + z) + (-γ * σ) * ε ω) := by
    funext ω; congr 2; ring
  rw [e, integral_const_mul, lognormal_integral_exp_affine hε]
  congr 2
  ring

/-- LS, Exercise 14.9(c), p. 618: with `ε_{t+1} = ξ₀`, `ε_{t+2} = ξ₁` independent `N(0, 1)`,
`E_t(m_{t+1}m_{t+2}) = β² exp(−γ(2µ + (1 + ρ)z_t) + γ²((σ_c + σ_z)² + σ_c²)/2)`. -/
theorem exercise_14_9_c {ξ : Fin 2 → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (β γ μ ρ z σc σz : ℝ) :
    ∫ ω, β * Real.exp (-γ * (μ + z + σc * ξ 0 ω)) *
        (β * Real.exp (-γ * (μ + (ρ * z + σz * ξ 0 ω) + σc * ξ 1 ω))) ∂P =
      β ^ 2 * Real.exp (-γ * (2 * μ + (1 + ρ) * z) +
        γ ^ 2 * ((σc + σz) ^ 2 + σc ^ 2) / 2) := by
  have h := lognormal_integral_exp_shocks hind hlaw (-γ * (2 * μ + (1 + ρ) * z))
    ![-γ * (σc + σz), -γ * σc]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have e : (fun ω => β * Real.exp (-γ * (μ + z + σc * ξ 0 ω)) *
      (β * Real.exp (-γ * (μ + (ρ * z + σz * ξ 0 ω) + σc * ξ 1 ω)))) =
      fun ω => β ^ 2 * Real.exp (-γ * (2 * μ + (1 + ρ) * z) +
        (-γ * (σc + σz) * ξ 0 ω + -γ * σc * ξ 1 ω)) := by
    funext ω
    rw [show β * Real.exp (-γ * (μ + z + σc * ξ 0 ω)) *
      (β * Real.exp (-γ * (μ + (ρ * z + σz * ξ 0 ω) + σc * ξ 1 ω))) =
      β ^ 2 * (Real.exp (-γ * (μ + z + σc * ξ 0 ω)) *
        Real.exp (-γ * (μ + (ρ * z + σz * ξ 0 ω) + σc * ξ 1 ω))) by ring, ← Real.exp_add]
    congr 2
    ring
  rw [e, integral_const_mul, h]
  congr 2
  ring

/-- LS, Exercise 14.9(d), p. 618: the one-period yield `−log E_tm'` and the two-period yield
`−½ log E_t(m'm'')` both rise with `z_t`, by `γ` and by `γ(1 + ρ)/2 < γ` per unit: long yields
move with the slowly moving `z_t` but less than short yields. -/
theorem exercise_14_9_d {β γ ρ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hρ : ρ < 1) (μ σc σz z : ℝ) :
    -Real.log (β * Real.exp (-γ * (μ + z) + γ ^ 2 * σc ^ 2 / 2)) =
        -Real.log β + γ * μ - γ ^ 2 * σc ^ 2 / 2 + γ * z ∧
      -Real.log (β ^ 2 * Real.exp (-γ * (2 * μ + (1 + ρ) * z) +
          γ ^ 2 * ((σc + σz) ^ 2 + σc ^ 2) / 2)) / 2 =
        -Real.log β + γ * μ - γ ^ 2 * ((σc + σz) ^ 2 + σc ^ 2) / 4 + γ * (1 + ρ) / 2 * z ∧
      γ * (1 + ρ) / 2 < γ := by
  refine ⟨?_, ?_, by nlinarith⟩
  · rw [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  · rw [Real.log_mul (pow_pos hβ 2).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
    push_cast
    ring

/-- LS, Exercise 14.9: the state `z_{t+1} = ρz_t + σ_zx_t` from `z₀`. -/
def ex149_z (ρ σz z₀ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => z₀
  | n + 1 => ρ * ex149_z ρ σz z₀ x n + σz * x n

/-- LS, Exercise 14.9: log consumption `c_{t+1} = c_t + µ + z_t + σ_cx_t` from `c₀`. -/
def ex149_c (μ ρ σc σz c₀ z₀ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => c₀
  | n + 1 => ex149_c μ ρ σc σz c₀ z₀ x n + μ + ex149_z ρ σz z₀ x n + σc * x n

/-- `z_t = ρ^tz₀ + σ_z∑_{i<t}ρ^{t−1−i}x_i`. -/
theorem ex149_z_closed (ρ σz z₀ : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    ex149_z ρ σz z₀ x t = ρ ^ t * z₀ + σz * ∑ i ∈ Finset.range t, ρ ^ (t - 1 - i) * x i := by
  induction t with
  | zero => simp [ex149_z]
  | succ n ih =>
    rw [ex149_z, ih, Finset.sum_range_succ, show n + 1 - 1 - n = 0 by omega]
    have e : ∀ i ∈ Finset.range n, ρ ^ (n + 1 - 1 - i) * x i = ρ * (ρ ^ (n - 1 - i) * x i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, pow_succ]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    ring

/-- `c_t = c₀ + tµ + z₀G_t + ∑_{i<t}(σ_c + σ_zG_{t−1−i})x_i` with `G_n = ∑_{k<n}ρ^k`. -/
theorem ex149_c_closed (μ ρ σc σz c₀ z₀ : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    ex149_c μ ρ σc σz c₀ z₀ x t = c₀ + t * μ + z₀ * ∑ k ∈ Finset.range t, ρ ^ k +
      ∑ i ∈ Finset.range t, (σc + σz * ∑ k ∈ Finset.range (t - 1 - i), ρ ^ k) * x i := by
  induction t with
  | zero => simp [ex149_c]
  | succ n ih =>
    rw [ex149_c, ih, ex149_z_closed, Finset.sum_range_succ, Finset.sum_range_succ (fun i =>
      (σc + σz * ∑ k ∈ Finset.range (n + 1 - 1 - i), ρ ^ k) * x i),
      show n + 1 - 1 - n = 0 by omega]
    have e : ∀ i ∈ Finset.range n, (σc + σz * ∑ k ∈ Finset.range (n + 1 - 1 - i), ρ ^ k) * x i =
        (σc + σz * ∑ k ∈ Finset.range (n - 1 - i), ρ ^ k) * x i +
          σz * (ρ ^ (n - 1 - i) * x i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, Finset.sum_range_succ]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.range_zero, Finset.sum_empty]
    push_cast
    ring

/-- LS, Exercise 14.9(e): `E_0 exp((1 − γ)c_t) = exp((1 − γ)(c₀ + tµ + z₀G_t) + (1 − γ)²∑_{i<t}
a_{t,i}²/2)`, `a_{t,i} = σ_c + σ_zG_{t−1−i}`. -/
theorem ex149_moment {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (γ μ ρ σc σz c₀ z₀ : ℝ) (t : ℕ) :
    ∫ ω, Real.exp ((1 - γ) * ex149_c μ ρ σc σz c₀ z₀ (fun i => ξ i ω) t) ∂P =
      Real.exp ((1 - γ) * (c₀ + t * μ + z₀ * ∑ k ∈ Finset.range t, ρ ^ k) +
        (1 - γ) ^ 2 * (∑ i ∈ Finset.range t,
          (σc + σz * ∑ k ∈ Finset.range (t - 1 - i), ρ ^ k) ^ 2) / 2) := by
  have hind' : iIndepFun (fun i : Fin t => ξ i) P := hind.precomp Fin.val_injective
  have h := lognormal_integral_exp_shocks hind' (fun i => hlaw i)
    ((1 - γ) * (c₀ + t * μ + z₀ * ∑ k ∈ Finset.range t, ρ ^ k))
    (fun i : Fin t => (1 - γ) * (σc + σz * ∑ k ∈ Finset.range (t - 1 - (i : ℕ)), ρ ^ k))
  have e : ∀ ω, (1 - γ) * ex149_c μ ρ σc σz c₀ z₀ (fun i => ξ i ω) t =
      (1 - γ) * (c₀ + t * μ + z₀ * ∑ k ∈ Finset.range t, ρ ^ k) +
        ∑ i : Fin t, (1 - γ) * (σc + σz * ∑ k ∈ Finset.range (t - 1 - (i : ℕ)), ρ ^ k) * ξ i ω := by
    intro ω
    rw [ex149_c_closed, ← Fin.sum_univ_eq_sum_range (fun i =>
      (σc + σz * ∑ k ∈ Finset.range (t - 1 - i), ρ ^ k) * ξ i ω), mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [h]
  congr 2
  rw [← Fin.sum_univ_eq_sum_range (fun i =>
    (σc + σz * ∑ k ∈ Finset.range (t - 1 - i), ρ ^ k) ^ 2), Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `0 ≤ G_n ≤ 1/(1 − ρ)` for `0 ≤ ρ < 1`. -/
theorem ex149_geom_bound {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, ρ ^ k ∧ ∑ k ∈ Finset.range n, ρ ^ k ≤ 1 / (1 - ρ) := by
  refine ⟨Finset.sum_nonneg fun k _ => pow_nonneg h0 k, ?_⟩
  rw [one_div, ← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun k _ => pow_nonneg h0 k

/-- LS, Exercise 14.9(e), p. 618: with `σ_c, σ_z ≥ 0` and `0 ≤ ρ < 1`, the series
`∑β^tE_0C_t^{1−γ}` converges, so `U₀` in (1) exists, if
`β exp((1 − γ)µ + (1 − γ)²(σ_c + σ_z/(1 − ρ))²/2) < 1` (`0 ≤ β`). -/
theorem exercise_14_9_e {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) {β ρ σc σz : ℝ} (hβ : 0 ≤ β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hσc : 0 ≤ σc) (hσz : 0 ≤ σz) (γ μ c₀ z₀ : ℝ)
    (hA : β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * (σc + σz / (1 - ρ)) ^ 2 / 2) < 1) :
    Summable (fun t : ℕ => β ^ t *
      ∫ ω, Real.exp ((1 - γ) * ex149_c μ ρ σc σz c₀ z₀ (fun i => ξ i ω) t) ∂P) := by
  set r := β * Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * (σc + σz / (1 - ρ)) ^ 2 / 2)
  set K := Real.exp ((1 - γ) * c₀ + |1 - γ| * |z₀| * (1 / (1 - ρ)))
  have hr0 : 0 ≤ r := mul_nonneg hβ (Real.exp_pos _).le
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hβ t)
    (integral_nonneg fun _ => (Real.exp_pos _).le)) (fun t => ?_)
    ((summable_geometric_of_lt_one hr0 hA).mul_left K)
  rw [ex149_moment hind hlaw, show K * r ^ t = β ^ t * (K *
    Real.exp ((1 - γ) * μ + (1 - γ) ^ 2 * (σc + σz / (1 - ρ)) ^ 2 / 2) ^ t) by
      simp only [r]; rw [mul_pow]; ring]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ t)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hG := ex149_geom_bound hρ0 hρ1 t
  have hz : (1 - γ) * (z₀ * ∑ k ∈ Finset.range t, ρ ^ k) ≤ |1 - γ| * |z₀| * (1 / (1 - ρ)) := by
    calc (1 - γ) * (z₀ * ∑ k ∈ Finset.range t, ρ ^ k)
        ≤ |(1 - γ) * (z₀ * ∑ k ∈ Finset.range t, ρ ^ k)| := le_abs_self _
      _ = |1 - γ| * |z₀| * ∑ k ∈ Finset.range t, ρ ^ k := by
          rw [abs_mul, abs_mul, abs_of_nonneg hG.1, mul_assoc]
      _ ≤ |1 - γ| * |z₀| * (1 / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left hG.2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsq : ∑ i ∈ Finset.range t, (σc + σz * ∑ k ∈ Finset.range (t - 1 - i), ρ ^ k) ^ 2 ≤
      t * (σc + σz / (1 - ρ)) ^ 2 := by
    have : ∀ i ∈ Finset.range t, (σc + σz * ∑ k ∈ Finset.range (t - 1 - i), ρ ^ k) ^ 2 ≤
        (σc + σz / (1 - ρ)) ^ 2 := by
      intro i _
      have hG' := ex149_geom_bound hρ0 hρ1 (t - 1 - i)
      have h1 : 0 ≤ σc + σz * ∑ k ∈ Finset.range (t - 1 - i), ρ ^ k :=
        add_nonneg hσc (mul_nonneg hσz hG'.1)
      have h2 : σc + σz * ∑ k ∈ Finset.range (t - 1 - i), ρ ^ k ≤ σc + σz / (1 - ρ) := by
        have := mul_le_mul_of_nonneg_left hG'.2 hσz
        rw [mul_one_div] at this
        linarith
      exact pow_le_pow_left₀ h1 h2 2
    have := Finset.sum_le_sum this
    simpa using this
  have hsq' := mul_le_mul_of_nonneg_left hsq (sq_nonneg (1 - γ))
  nlinarith

/-- LS, Exercise 14.10(a), p. 619: with `U' = k₀ + k₁(µ + c + z + σ_cε) + k₂(ρz + σ_zε)`,
the guess `U = k₀ + k₁c + k₂z` solves `U = c − βθ log E exp(−U'/θ)` for all `(c, z)` when
`k₁ = 1/(1 − β)`, `k₂ = β/((1 − β)(1 − βρ))`, `k₀ = β/(1 − β)(k₁µ − (k₁σ_c + k₂σ_z)²/(2θ))`. -/
theorem exercise_14_10_a {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) {β θ ρ : ℝ}
    (hβ : β ≠ 1) (hβρ : β * ρ ≠ 1) (hθ : θ ≠ 0) (μ σc σz c z : ℝ) :
    let k₁ := 1 / (1 - β)
    let k₂ := β / ((1 - β) * (1 - β * ρ))
    let k₀ := β / (1 - β) * (k₁ * μ - (k₁ * σc + k₂ * σz) ^ 2 / (2 * θ))
    k₀ + k₁ * c + k₂ * z = c - β * θ * Real.log (∫ ω, Real.exp
      (-(k₀ + k₁ * (μ + c + z + σc * ε ω) + k₂ * (ρ * z + σz * ε ω)) / θ) ∂P) := by
  intro k₁ k₂ k₀
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have h2 : (1 - β * ρ) ≠ 0 := sub_ne_zero.2 (Ne.symm hβρ)
  have h := tallarini_rs_gaussian hε hθ (k₀ + k₁ * (μ + c + z) + k₂ * ρ * z) (k₁ * σc + k₂ * σz)
  unfold tallarini_rs at h
  have e : (fun ω => Real.exp (-(k₀ + k₁ * (μ + c + z + σc * ε ω) + k₂ * (ρ * z + σz * ε ω)) / θ))
      = fun ω => Real.exp (-(k₀ + k₁ * (μ + c + z) + k₂ * ρ * z + (k₁ * σc + k₂ * σz) * ε ω) / θ)
      := by funext ω; congr 2; ring
  rw [e]
  have h' : θ * Real.log (∫ ω, Real.exp
      (-(k₀ + k₁ * (μ + c + z) + k₂ * ρ * z + (k₁ * σc + k₂ * σz) * ε ω) / θ) ∂P) =
      -(k₀ + k₁ * (μ + c + z) + k₂ * ρ * z - (k₁ * σc + k₂ * σz) ^ 2 / (2 * θ)) := by linarith
  rw [mul_assoc, h']
  simp only [k₀, k₁, k₂]
  field_simp
  ring

/-- LS, Exercise 14.10(a): the coefficients are unique: if `U = k₀ + k₁c + k₂z` solves the
recursion for all `(c, z)`, then `(k₀, k₁, k₂)` are those of `exercise_14_10_a`. -/
theorem exercise_14_10_a_unique {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) {β θ ρ : ℝ}
    (hβ : β ≠ 1) (hβρ : β * ρ ≠ 1) (hθ : θ ≠ 0) (μ σc σz k₀ k₁ k₂ : ℝ)
    (h : ∀ c z, k₀ + k₁ * c + k₂ * z = c - β * θ * Real.log (∫ ω, Real.exp
      (-(k₀ + k₁ * (μ + c + z + σc * ε ω) + k₂ * (ρ * z + σz * ε ω)) / θ) ∂P)) :
    k₁ = 1 / (1 - β) ∧ k₂ = β / ((1 - β) * (1 - β * ρ)) ∧
      k₀ = β / (1 - β) * (k₁ * μ - (k₁ * σc + k₂ * σz) ^ 2 / (2 * θ)) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have h2 : (1 - β * ρ) ≠ 0 := sub_ne_zero.2 (Ne.symm hβρ)
  have key : ∀ c z, k₀ + k₁ * c + k₂ * z = c + β * (k₀ + k₁ * (μ + c + z) + k₂ * ρ * z -
      (k₁ * σc + k₂ * σz) ^ 2 / (2 * θ)) := by
    intro c z
    have hg := tallarini_rs_gaussian hε hθ (k₀ + k₁ * (μ + c + z) + k₂ * ρ * z)
      (k₁ * σc + k₂ * σz)
    unfold tallarini_rs at hg
    have e : (fun ω => Real.exp (-(k₀ + k₁ * (μ + c + z + σc * ε ω) +
        k₂ * (ρ * z + σz * ε ω)) / θ)) = fun ω => Real.exp (-(k₀ + k₁ * (μ + c + z) +
          k₂ * ρ * z + (k₁ * σc + k₂ * σz) * ε ω) / θ) := by
      funext ω; congr 2; ring
    have hb := congrArg (fun w => β * w) hg
    simp only at hb
    rw [h c z, e]
    linarith
  have hk₁ : k₁ = 1 / (1 - β) := by
    have := key 1 0
    have := key 0 0
    field_simp
    linarith
  have hk₂ : k₂ = β / ((1 - β) * (1 - β * ρ)) := by
    have e1 := key 0 1
    have e0 := key 0 0
    have : k₂ * (1 - β * ρ) = β * k₁ := by linarith
    rw [hk₁] at this
    have h3 : k₂ * ((1 - β) * (1 - β * ρ)) = β := by
      rw [← mul_assoc, mul_comm k₂, mul_assoc, this]; field_simp
    rw [eq_div_iff (mul_ne_zero h1 h2)]
    exact h3
  refine ⟨hk₁, hk₂, ?_⟩
  have := key 0 0
  rw [div_mul_eq_mul_div, eq_div_iff h1]
  linear_combination this

/-- LS, Exercise 14.10(b), p. 619: the likelihood ratio in the discount factor
`m' = β exp(−(c' − c)) exp(−U'/θ)/E exp(−U'/θ)` is `exp(wε' − w²/2)` with
`w = −(k₁σ_c + k₂σ_z)/θ`, for any `U' = a + (k₁σ_c + k₂σ_z)ε'`. -/
theorem exercise_14_10_b {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (θ : ℝ)
    (a k₁ k₂ σc σz x : ℝ) :
    Real.exp (-(a + (k₁ * σc + k₂ * σz) * x) / θ) /
        ∫ ω, Real.exp (-(a + (k₁ * σc + k₂ * σz) * ε ω) / θ) ∂P =
      lognormal_lr (-(k₁ * σc + k₂ * σz) / θ) x := by
  have e : ∀ y, -(a + (k₁ * σc + k₂ * σz) * y) / θ =
      -a / θ + (-(k₁ * σc + k₂ * σz) / θ) * y := fun y => by ring
  simp only [e]
  rw [lognormal_integral_exp_affine hε, ← Real.exp_sub, lognormal_lr]
  congr 1
  ring

end LS.AssetPricingEmpirics
