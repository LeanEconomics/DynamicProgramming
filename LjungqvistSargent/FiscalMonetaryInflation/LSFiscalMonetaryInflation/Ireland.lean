/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Time consistency of monetary policy: Ireland's model (LS §27.6.1–§27.6.3, pp. 1153–1160)

Ljungqvist and Sargent (LS), §27.6. Households with preferences `∑ βᵗ(c^γ/γ − n)` (27.6.1),
`0 < β, γ < 1`, set nominal wages for their labour types; output is the CES aggregate (27.6.2)
with `0 < α < 1`; money growth `x_t ∈ [β, x̄]` (27.6.4); a cash-in-advance constraint (27.6.5).
Write `A = (1 − α)/(1 + α)` and `K = Aβ`.

* (27.6.3): the marginal product of labour type `i` is `ŵ(y, n_i) = (y/n_i)^{2α/(1+α)}`, proved
  for a type of positive mass `w` facing an aggregate `A₀` of the others (`eq_27_6_3`); constant
  returns in the symmetric case, `y = n`, `ŵ = 1` (`ir_symmetric`).
* (27.6.8): the elasticity `ε = −(1 + α)/(2α)` (`ir_wage_deriv`, `ir_elasticity`) and the markup
  `ŵ = ((1 + α)/(1 − α))λ⁻¹ = λ⁻¹/(1 + ε⁻¹)` (`eq_27_6_8`); the returns (27.6.9) (`eq_27_6_9`,
  `ir_mu_pos_iff`).
* (27.6.10)–(27.6.11): the equilibrium Euler equation `c_t = K c_{t+1}^γ / x_{t+1}` and its log
  form (`eq_27_6_10`, `ir_log_form`). The forward solution `irCons` satisfies it
  (`ir_cons_rec`), and it is the only solution with `log c_t` bounded (`eq_27_6_11`, from the
  general `ir_forward_unique`). The book's "bounded" is not enough: `c_t = c̄ exp(−γ^{−t})` is a
  second bounded solution (`ir_eq_27_6_11_bounded_not_unique`).
* (27.6.12): `c ≤ c_t ≤ c̄ < 1` (`eq_27_6_12`), attained by constant money growth `x̄` and `β`
  (`ir_cons_const`, `ir_cons_xbar`, `ir_cons_beta`).
* §27.6.3, the Ramsey plan: the return `c^γ/γ − c` (27.6.13) is maximised at `c = 1`, strictly
  increasing on `[0, 1]` and strictly concave (`ir_u_le_one`, `ir_u_strictMonoOn`,
  `ir_u_strictConcave`); the Ramsey plan sets `x_{t+1} = β`, giving `c_t = c̄` (`ir_ramsey`);
  the markup wedge (27.6.14) (`eq_27_6_14`), its vanishing as `α → 0` (`ir_cbar_tendsto`); with a
  preset wage, `x_0 = w_0/M_0` attains the first best `c_0 = 1` (`ir_preset_wage`).
-/

namespace LS.FiscalMonetaryInflation

open Filter Topology

/-- `K = ((1 − α)/(1 + α))β`. -/
noncomputable def irK (α β : ℝ) : ℝ := (1 - α) / (1 + α) * β

/-- (27.6.11): equilibrium consumption when future gross money growth is
`z_j = x_{t+1+j}`: `exp(log K/(1 − γ) − ∑_j γʲ log z_j)`. -/
noncomputable def irCons (α β γ : ℝ) (z : ℕ → ℝ) : ℝ :=
  Real.exp (Real.log (irK α β) / (1 - γ) - ∑' j, γ ^ j * Real.log (z j))

/-- (27.6.12): the lower bound `c = ((β/x̄)(1 − α)/(1 + α))^{1/(1−γ)}`. -/
noncomputable def irClo (α β γ xbar : ℝ) : ℝ := (β / xbar * ((1 - α) / (1 + α))) ^ (1 / (1 - γ))

/-- (27.6.12): the upper bound `c̄ = ((1 − α)/(1 + α))^{1/(1−γ)}`. -/
noncomputable def irCbar (α γ : ℝ) : ℝ := ((1 - α) / (1 + α)) ^ (1 / (1 - γ))

/-- (27.6.13): the one-period return `c^γ/γ − c`. -/
noncomputable def irU (γ c : ℝ) : ℝ := c ^ γ / γ - c

theorem ir_A_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < (1 - α) / (1 + α) :=
  div_pos (by linarith) (by linarith)

theorem ir_A_lt_one {α : ℝ} (hα0 : 0 < α) : (1 - α) / (1 + α) < 1 := by
  rw [div_lt_one (by linarith)]; linarith

/-- LS, (27.6.3), p. 1154. For labour type `i` of mass `w > 0` supplying `n > 0`, with the other
types contributing `A₀ ≥ 0` to `∫ n^ρ`, `ρ = (1 − α)/(1 + α)`, output is
`y = (A₀ + w n^ρ)^{1/ρ}` and `∂y/∂n = w (y/n)^{2α/(1+α)}`: per unit mass, the marginal product
is `ŵ(y, n) = (y/n)^{2α/(1+α)}`. -/
theorem eq_27_6_3 {α A0 w n : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hA0 : 0 ≤ A0) (hw : 0 < w)
    (hn : 0 < n) :
    HasDerivAt (fun n => (A0 + w * n ^ ((1 - α) / (1 + α))) ^ (1 / ((1 - α) / (1 + α))))
      (w * ((A0 + w * n ^ ((1 - α) / (1 + α))) ^ (1 / ((1 - α) / (1 + α))) / n) ^
        (2 * α / (1 + α))) n := by
  set ρ := (1 - α) / (1 + α) with hρdef
  have hρ : 0 < ρ := ir_A_pos hα0 hα1
  have hq : 2 * α / (1 + α) = 1 - ρ := by rw [hρdef]; field_simp; ring
  have hS : 0 < A0 + w * n ^ ρ := by positivity
  have hin : HasDerivAt (fun n => A0 + w * n ^ ρ) (w * (ρ * n ^ (ρ - 1))) n :=
    ((Real.hasDerivAt_rpow_const (Or.inl hn.ne')).const_mul w).const_add A0
  have h := hin.rpow_const (p := 1 / ρ) (Or.inl hS.ne')
  convert h using 1
  rw [hq, Real.div_rpow (by positivity) hn.le, ← Real.rpow_mul hS.le,
    Real.rpow_sub hn, Real.rpow_one, Real.rpow_sub hS, Real.rpow_sub_one hn.ne']
  have : 1 / ρ * (1 - ρ) = 1 / ρ - 1 := by field_simp
  rw [this, Real.rpow_sub hS, Real.rpow_one]
  have : 0 < n ^ ρ := by positivity
  field_simp

/-- LS, p. 1154: constant returns in the symmetric case. If every type supplies `n > 0`
(the others contribute `(1 − w)n^ρ`), output is `y = n` and the marginal product is
`ŵ(n, n) = 1`. -/
theorem ir_symmetric {α w n : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hn : 0 < n) :
    ((1 - w) * n ^ ((1 - α) / (1 + α)) + w * n ^ ((1 - α) / (1 + α))) ^
        (1 / ((1 - α) / (1 + α))) = n ∧ (n / n) ^ (2 * α / (1 + α)) = 1 := by
  have hρ := (ir_A_pos hα0 hα1).ne'
  refine ⟨?_, by rw [div_self hn.ne', Real.one_rpow]⟩
  rw [show (1 - w) * n ^ ((1 - α) / (1 + α)) + w * n ^ ((1 - α) / (1 + α)) =
    n ^ ((1 - α) / (1 + α)) by ring, ← Real.rpow_mul hn.le, mul_one_div_cancel hρ,
    Real.rpow_one]

/-- LS, p. 1156: `∂ŵ/∂n = −q ŵ/n` for `ŵ(y, n) = (y/n)^q`, `q = 2α/(1 + α)`. -/
theorem ir_wage_deriv {y n q : ℝ} (hy : 0 < y) (hn : 0 < n) :
    HasDerivAt (fun n => (y / n) ^ q) (-q * (y / n) ^ q / n) n := by
  have e : (fun n => (y / n) ^ q) =ᶠ[𝓝 n] fun n => y ^ q * n ^ (-q) := by
    filter_upwards [lt_mem_nhds hn] with m hm
    rw [Real.div_rpow hy.le hm.le, Real.rpow_neg hm.le]
    ring
  have h := (Real.hasDerivAt_rpow_const (p := -q) (Or.inl hn.ne')).const_mul (y ^ q)
  refine (h.congr_of_eventuallyEq e).congr_deriv ?_
  rw [Real.div_rpow hy.le hn.le, Real.rpow_sub_one hn.ne', Real.rpow_neg hn.le]
  have : 0 < n ^ q := by positivity
  field_simp

/-- LS, (27.6.8), p. 1156: the elasticity of labour demand,
`ε = [(∂ŵ/∂n)(n/ŵ)]⁻¹ = −(1 + α)/(2α) < 0`. -/
theorem ir_elasticity {α y n : ℝ} (hα0 : 0 < α) (hy : 0 < y) (hn : 0 < n) :
    ((-(2 * α / (1 + α)) * (y / n) ^ (2 * α / (1 + α)) / n) *
        (n / (y / n) ^ (2 * α / (1 + α))))⁻¹ = -(1 + α) / (2 * α) ∧ -(1 + α) / (2 * α) < 0 := by
  have : 0 < (y / n) ^ (2 * α / (1 + α)) := by positivity
  refine ⟨?_, div_neg_of_neg_of_pos (by linarith) (by linarith)⟩
  have h1 : (1 + α) ≠ 0 := by linarith
  field_simp

/-- LS, (27.6.8), p. 1156: the first-order condition (27.6.7b) `−1 + λ(ŵ_n n + ŵ) = 0` with
`ŵ_n = −qŵ/n` (`q = 2α/(1 + α)`) gives the markup `ŵ = ((1 + α)/(1 − α))λ⁻¹`, which is
`λ⁻¹/(1 + ε⁻¹)` with `ε = −(1 + α)/(2α)`. -/
theorem eq_27_6_8 {α lam wh n : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : lam ≠ 0) (hn : n ≠ 0)
    (h7b : -1 + lam * (-(2 * α / (1 + α)) * wh / n * n + wh) = 0) :
    wh = (1 + α) / (1 - α) * lam⁻¹ ∧ (1 + α) / (1 - α) * lam⁻¹ =
      lam⁻¹ / (1 + (-(1 + α) / (2 * α))⁻¹) := by
  have h1 : 1 + α ≠ 0 := by linarith
  have h2 : 1 - α ≠ 0 := by linarith
  have h3 : α ≠ 0 := hα0.ne'
  constructor
  · field_simp at h7b ⊢
    linarith
  · rw [inv_div]
    have : 1 + 2 * α / -(1 + α) = (1 - α) / (1 + α) := by field_simp; ring
    rw [this]
    field_simp

/-- LS, (27.6.9a–b), p. 1157: from (27.6.7c) and (27.6.7d),
`p_t/p_{t+1} = λ_t/(β(λ_{t+1} + μ_{t+1}))` and `R_t = (λ_t + μ_t)/(β(λ_{t+1} + μ_{t+1}))`. -/
theorem eq_27_6_9 {β lam lam1 μ μ1 p0 p1 R : ℝ} (hβ : β ≠ 0) (hs1 : lam1 + μ1 ≠ 0)
    (hp0 : p0 ≠ 0) (hp1 : p1 ≠ 0) (hR : R ≠ 0)
    (h7c : -lam * (1 / p0) + β * (lam1 + μ1) * (1 / p1) = 0)
    (h7d : -(lam + μ) * (1 / R) + β * (lam1 + μ1) = 0) :
    p0 / p1 = lam / (β * (lam1 + μ1)) ∧ R = (lam + μ) / (β * (lam1 + μ1)) := by
  constructor
  · field_simp at h7c ⊢; linarith
  · field_simp at h7d ⊢; linarith

/-- LS, p. 1157: with `λ_t > 0` and `μ_t ≥ 0`, the return on money relative to bonds is
`R_{mt}/R_t = λ_t/(λ_t + μ_t)`, which is `< 1` (a positive nominal rate) iff `μ_t > 0`. -/
theorem ir_mu_pos_iff {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) :
    lam / (lam + μ) < 1 ↔ 0 < μ := by
  rw [div_lt_one (by linarith)]; constructor <;> intro h <;> linarith

/-- LS, (27.6.10), pp. 1157–1158: in the symmetric equilibrium (`ŵ = 1`, so
`λ = (1 + α)/(1 − α)` by (27.6.8); `λ_{t+1} + μ_{t+1} = c_{t+1}^{γ−1}` by (27.6.7a);
`p_t = M_{t+1}/c_t` by (27.6.10c); `M_{t+2} = x_{t+1}M_{t+1}`), (27.6.9a) gives
`c_t = ((1 − α)/(1 + α)) β c_{t+1}^γ / x_{t+1}`. -/
theorem eq_27_6_10 {α β γ c0 c1 x1 M1 M2 p0 p1 lam : ℝ} (hα1 : α < 1) (hα0 : 0 < α)
    (hβ : 0 < β) (hc0 : 0 < c0) (hc1 : 0 < c1) (hx1 : 0 < x1) (hM1 : 0 < M1)
    (hlam : lam = (1 + α) / (1 - α)) (h9a : p0 / p1 = lam / (β * c1 ^ (γ - 1)))
    (hp0 : p0 = M1 / c0) (hp1 : p1 = M2 / c1) (hM2 : M2 = x1 * M1) :
    c0 = (1 - α) / (1 + α) * β * c1 ^ γ / x1 := by
  rw [hp0, hp1, hM2, hlam, Real.rpow_sub_one hc1.ne'] at h9a
  have : 0 < c1 ^ γ := by positivity
  have h1 : 1 + α ≠ 0 := by linarith
  have h2 : 1 - α ≠ 0 := by linarith
  field_simp at h9a ⊢
  linarith

/-- LS, p. 1158: taking logs, `log c_t = log((1 − α)β/(1 + α)) + γ log c_{t+1} − log x_{t+1}`. -/
theorem ir_log_form {α β γ c0 c1 x1 : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hc1 : 0 < c1) (hx1 : 0 < x1) (h : c0 = (1 - α) / (1 + α) * β * c1 ^ γ / x1) :
    Real.log c0 = Real.log (irK α β) + γ * Real.log c1 - Real.log x1 := by
  have hK : 0 < irK α β := mul_pos (ir_A_pos hα0 hα1) hβ
  rw [h, Real.log_div (by positivity) hx1.ne', show (1 - α) / (1 + α) * β * c1 ^ γ =
    irK α β * c1 ^ γ by rfl, Real.log_mul hK.ne' (by positivity), Real.log_rpow hc1]

/-- Forward solution of `d_t = a_t + γ d_{t+1}` (LS, p. 1158, and Chapter 2's appendix): if
`|γ| < 1` and `a`, `d` are bounded, then `d_t = ∑_j γʲ a_{t+j}`. -/
theorem ir_forward_unique {γ B C : ℝ} {a d : ℕ → ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hd : ∀ t, |d t| ≤ B) (ha : ∀ t, |a t| ≤ C) (h : ∀ t, d t = a t + γ * d (t + 1)) (t : ℕ) :
    d t = ∑' j, γ ^ j * a (t + j) := by
  have hsum : Summable fun j => γ ^ j * a (t + j) := by
    refine ((summable_geometric_of_lt_one hγ0 hγ1).mul_left C).of_norm_bounded (fun j => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 j), mul_comm]
    exact mul_le_mul_of_nonneg_right (ha _) (pow_nonneg hγ0 j)
  have hiter : ∀ n s, d s = ∑ j ∈ Finset.range n, γ ^ j * a (s + j) + γ ^ n * d (s + n) := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [ih s, h (s + n), Finset.sum_range_succ]
      simp only [pow_succ, add_assoc]
      ring
  have hrem : Tendsto (fun n => γ ^ n * d (t + n)) atTop (𝓝 0) := by
    have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const B
    rw [zero_mul] at hg
    refine squeeze_zero_norm (fun n => ?_) hg
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 n)]
    exact mul_le_mul_of_nonneg_left (hd _) (pow_nonneg hγ0 n)
  have h1 : Tendsto (fun n => ∑ j ∈ Finset.range n, γ ^ j * a (t + j) + γ ^ n * d (t + n))
      atTop (𝓝 (∑' j, γ ^ j * a (t + j) + 0)) := hsum.hasSum.tendsto_sum_nat.add hrem
  have h2 : (fun n => ∑ j ∈ Finset.range n, γ ^ j * a (t + j) + γ ^ n * d (t + n)) =
      fun _ => d t := by funext n; exact (hiter n t).symm
  rw [h2, add_zero] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

/-- With `β ≤ z_j ≤ x̄` (`β > 0`), `|log z_j| ≤ |log β| + |log x̄|`. -/
theorem ir_log_abs_le {β xbar z : ℝ} (hβ : 0 < β) (h1 : β ≤ z) (h2 : z ≤ xbar) :
    |Real.log z| ≤ |Real.log β| + |Real.log xbar| := by
  have hz : 0 < z := by linarith
  have l1 := Real.log_le_log hβ h1
  have l2 := Real.log_le_log hz h2
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log β); have := abs_nonneg (Real.log xbar); linarith
  · have := le_abs_self (Real.log xbar); have := abs_nonneg (Real.log β); linarith

theorem ir_summable {β γ xbar : ℝ} {z : ℕ → ℝ} (hβ : 0 < β) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hz : ∀ j, β ≤ z j ∧ z j ≤ xbar) : Summable fun j => γ ^ j * Real.log (z j) := by
  refine ((summable_geometric_of_lt_one hγ0 hγ1).mul_left
    (|Real.log β| + |Real.log xbar|)).of_norm_bounded (fun j => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 j), mul_comm]
  exact mul_le_mul_of_nonneg_right (ir_log_abs_le hβ (hz j).1 (hz j).2) (pow_nonneg hγ0 j)

/-- `∑_j γʲ L = L/(1 − γ)`. -/
theorem ir_tsum_const {γ L : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∑' j : ℕ, γ ^ j * L = L / (1 - γ) := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_inv_mul]

/-- LS, (27.6.11), p. 1158: `irCons` solves the equilibrium difference equation,
`c_t = K c_{t+1}^γ / x_{t+1}` with `c_t = irCons(x_{t+1}, x_{t+2}, …)`. -/
theorem ir_cons_rec {α β γ xbar : ℝ} {z : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hz : ∀ j, β ≤ z j ∧ z j ≤ xbar) :
    irCons α β γ z = irK α β * irCons α β γ (fun j => z (j + 1)) ^ γ / z 0 := by
  have hK : 0 < irK α β := mul_pos (ir_A_pos hα0 hα1) hβ
  have hz0 : 0 < z 0 := by linarith [(hz 0).1]
  have hs := ir_summable hβ hγ0 hγ1 hz
  have hs' := ir_summable (z := fun j => z (j + 1)) hβ hγ0 hγ1 (fun j => hz (j + 1))
  have hsplit : ∑' j, γ ^ j * Real.log (z j) =
      Real.log (z 0) + γ * ∑' j, γ ^ j * Real.log (z (j + 1)) := by
    rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [pow_zero, one_mul, pow_succ]
    congr 1
    refine tsum_congr fun j => by ring
  have eK : ∀ X, irK α β * Real.exp X / z 0 =
      Real.exp (Real.log (irK α β) + X - Real.log (z 0)) := fun X => by
    rw [Real.exp_sub, Real.exp_add, Real.exp_log hK, Real.exp_log hz0]
  unfold irCons
  rw [← Real.exp_mul, eK, hsplit]
  congr 1
  have : 1 - γ ≠ 0 := by linarith
  field_simp
  ring

/-- LS, (27.6.11), p. 1158: the equilibrium consumption sequence. If `c_t > 0` solves
`c_t = K c_{t+1}^γ / x_{t+1}` for money growth `x_t ∈ [β, x̄]` and `log c_t` is bounded, then
`log c_t = log K/(1 − γ) − ∑_j γʲ log x_{t+1+j}`, i.e. `c_t = irCons(x_{t+1}, x_{t+2}, …)`. -/
theorem eq_27_6_11 {α β γ xbar B : ℝ} {x c : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hx : ∀ t, β ≤ x t ∧ x t ≤ xbar) (hc : ∀ t, 0 < c t)
    (hB : ∀ t, |Real.log (c t)| ≤ B) (h : ∀ t, c t = irK α β * c (t + 1) ^ γ / x (t + 1))
    (t : ℕ) :
    Real.log (c t) = Real.log (irK α β) / (1 - γ) - ∑' j, γ ^ j * Real.log (x (t + 1 + j)) ∧
      c t = irCons α β γ (fun j => x (t + 1 + j)) := by
  have hK : 0 < irK α β := mul_pos (ir_A_pos hα0 hα1) hβ
  have hrec : ∀ s, Real.log (c s) =
      (Real.log (irK α β) - Real.log (x (s + 1))) + γ * Real.log (c (s + 1)) := by
    intro s
    have hx1 : 0 < x (s + 1) := by linarith [(hx (s + 1)).1]
    have := ir_log_form hα0 hα1 hβ (hc (s + 1)) hx1 (h s)
    rw [this]; ring
  have hab : ∀ s, |Real.log (irK α β) - Real.log (x (s + 1))| ≤
      |Real.log (irK α β)| + (|Real.log β| + |Real.log xbar|) := by
    intro s
    refine (abs_sub _ _).trans ?_
    have := ir_log_abs_le hβ (hx (s + 1)).1 (hx (s + 1)).2
    linarith
  have hfw := ir_forward_unique hγ0 hγ1 hB hab hrec t
  have hs := ir_summable (z := fun j => x (t + 1 + j)) hβ hγ0 hγ1 (fun j => hx _)
  have hsk : Summable fun j : ℕ => γ ^ j * Real.log (irK α β) :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_right _
  have e : ∑' j, γ ^ j * (Real.log (irK α β) - Real.log (x (t + j + 1))) =
      Real.log (irK α β) / (1 - γ) - ∑' j, γ ^ j * Real.log (x (t + 1 + j)) := by
    rw [← ir_tsum_const hγ0 hγ1, ← hsk.tsum_sub hs]
    refine tsum_congr fun j => ?_
    rw [show t + 1 + j = t + j + 1 by ring]
    ring
  rw [e] at hfw
  refine ⟨hfw, ?_⟩
  unfold irCons
  rw [← hfw, Real.exp_log (hc t)]

/-- LS, (27.6.11), p. 1158: the book selects "the particular solution that yields a bounded
sequence", but boundedness of `c_t` does not single it out. With constant money growth
`x_t = β`, `c_t = c̄ exp(−γ^{−t})` solves `c_t = K c_{t+1}^γ / x_{t+1}`, is positive and bounded
by `c̄`, and differs from the stationary solution `c̄` (it tends to `0`). Uniqueness needs
`log c_t` bounded (`eq_27_6_11`). -/
theorem ir_eq_27_6_11_bounded_not_unique {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let c : ℕ → ℝ := fun t => irCbar α γ * Real.exp (-(γ⁻¹) ^ t)
    (∀ t, c t = irK α β * c (t + 1) ^ γ / β) ∧ (∀ t, 0 < c t ∧ c t ≤ irCbar α γ) ∧
      c 0 ≠ irCbar α γ := by
  intro c
  have hA := ir_A_pos hα0 hα1
  have hcb : 0 < irCbar α γ := Real.rpow_pos_of_pos hA _
  have hfix : irCbar α γ = (1 - α) / (1 + α) * irCbar α γ ^ γ := by
    unfold irCbar
    rw [← Real.rpow_mul hA.le]
    have e : (1 - α) / (1 + α) * ((1 - α) / (1 + α)) ^ (1 / (1 - γ) * γ) =
        ((1 - α) / (1 + α)) ^ (1 + 1 / (1 - γ) * γ) := by
      rw [Real.rpow_add hA, Real.rpow_one]
    rw [e]
    congr 1
    have : 1 - γ ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨fun t => ?_, fun t => ⟨by positivity, ?_⟩, ?_⟩
  · simp only [c]
    have hγ : γ ≠ 0 := hγ0.ne'
    have hexp : -(γ⁻¹) ^ (t + 1) * γ = -(γ⁻¹) ^ t := by
      rw [pow_succ]; field_simp
    rw [Real.mul_rpow hcb.le (Real.exp_pos _).le, ← Real.exp_mul, hexp]
    unfold irK
    have e : (1 - α) / (1 + α) * β * (irCbar α γ ^ γ * Real.exp (-(γ⁻¹) ^ t)) / β =
        (1 - α) / (1 + α) * irCbar α γ ^ γ * Real.exp (-(γ⁻¹) ^ t) := by
      field_simp
    rw [e, ← hfix]
  · simp only [c]
    have : Real.exp (-(γ⁻¹) ^ t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := pow_pos (inv_pos.2 hγ0) t; linarith
    nlinarith
  · simp only [c, pow_zero]
    intro h
    have : Real.exp (-1) = 1 := by
      have := mul_left_cancel₀ hcb.ne' (h.trans (mul_one _).symm)
      exact this
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
    linarith

/-- LS, (27.6.11)–(27.6.12): with constant money growth `x > 0`,
`c = (K/x)^{1/(1−γ)}`. -/
theorem ir_cons_const {α β γ x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hx : 0 < x) :
    irCons α β γ (fun _ => x) = (irK α β / x) ^ (1 / (1 - γ)) := by
  have hK : 0 < irK α β := mul_pos (ir_A_pos hα0 hα1) hβ
  unfold irCons
  rw [ir_tsum_const hγ0 hγ1, Real.rpow_def_of_pos (div_pos hK hx), Real.log_div hK.ne' hx.ne']
  congr 1
  ring

/-- LS, p. 1162: permanent money growth `x̄` gives the lower bound, `c = irClo`. -/
theorem ir_cons_xbar {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hx : 0 < xbar) : irCons α β γ (fun _ => xbar) = irClo α β γ xbar := by
  rw [ir_cons_const hα0 hα1 hβ hγ0 hγ1 hx]
  unfold irK irClo
  congr 1
  ring

/-- LS, p. 1159: money growth `β` (the Friedman rule) gives the upper bound, `c = c̄`. -/
theorem ir_cons_beta {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) : irCons α β γ (fun _ => β) = irCbar α γ := by
  rw [ir_cons_const hα0 hα1 hβ hγ0 hγ1 hβ]
  unfold irK irCbar
  congr 1
  field_simp

/-- LS, (27.6.12), p. 1158: for money growth in `[β, x̄]`, equilibrium consumption lies in
`[c, c̄]`, with `0 < c` and `c̄ < 1`. -/
theorem eq_27_6_12 {α β γ xbar : ℝ} {z : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hz : ∀ j, β ≤ z j ∧ z j ≤ xbar) :
    irClo α β γ xbar ≤ irCons α β γ z ∧ irCons α β γ z ≤ irCbar α γ ∧
      0 < irClo α β γ xbar ∧ irCbar α γ < 1 := by
  have hxb : 0 < xbar := by linarith [(hz 0).1, (hz 0).2]
  have hs := ir_summable hβ hγ0 hγ1 hz
  have hsc : ∀ L : ℝ, Summable fun j : ℕ => γ ^ j * L :=
    fun L => (summable_geometric_of_lt_one hγ0 hγ1).mul_right L
  have hlo : ∑' j, γ ^ j * Real.log (z j) ≤ Real.log xbar / (1 - γ) := by
    rw [← ir_tsum_const hγ0 hγ1]
    exact Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith [(hz j).1]) (hz j).2) (pow_nonneg hγ0 j)) hs (hsc _)
  have hhi : Real.log β / (1 - γ) ≤ ∑' j, γ ^ j * Real.log (z j) := by
    rw [← ir_tsum_const hγ0 hγ1]
    exact Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left
      (Real.log_le_log hβ (hz j).1) (pow_nonneg hγ0 j)) (hsc _) hs
  have hA := ir_A_pos hα0 hα1
  refine ⟨?_, ?_, Real.rpow_pos_of_pos (by positivity) _,
    Real.rpow_lt_one hA.le (ir_A_lt_one hα0) (by
      have : 0 < 1 - γ := by linarith
      positivity)⟩
  · rw [← ir_cons_xbar hα0 hα1 hβ hγ0 hγ1 hxb]
    unfold irCons
    rw [Real.exp_le_exp, ir_tsum_const hγ0 hγ1]
    linarith
  · rw [← ir_cons_beta hα0 hα1 hβ hγ0 hγ1]
    unfold irCons
    rw [Real.exp_le_exp, ir_tsum_const hγ0 hγ1]
    linarith

/-- LS, p. 1159: the one-period return (27.6.13) is maximised at `c = 1`: for `c ≥ 0`,
`c^γ/γ − c ≤ 1/γ − 1` (Bernoulli's inequality). -/
theorem ir_u_le_one {γ c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc : 0 ≤ c) :
    irU γ c ≤ irU γ 1 := by
  unfold irU
  have h := rpow_one_add_le_one_add_mul_self (s := c - 1) (by linarith) hγ0.le hγ1
  rw [show 1 + (c - 1) = c by ring] at h
  rw [Real.one_rpow]
  have : c ^ γ / γ ≤ (1 + γ * (c - 1)) / γ := div_le_div_of_nonneg_right h hγ0.le
  rw [show (1 + γ * (c - 1)) / γ = 1 / γ + (c - 1) by field_simp] at this
  linarith

/-- LS, p. 1159: the return `c^γ/γ − c` is strictly increasing on `[0, 1]` (its derivative
`c^{γ−1} − 1` is positive on `(0, 1)`). -/
theorem ir_u_strictMonoOn {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    StrictMonoOn (irU γ) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ (fun c hc => ?_)
  · exact (((Real.continuous_rpow_const hγ0.le).div_const γ).sub continuous_id).continuousOn
  · rw [interior_Icc] at hc
    have hd : HasDerivAt (irU γ) (γ * c ^ (γ - 1) / γ - 1) c :=
      ((Real.hasDerivAt_rpow_const (Or.inl hc.1.ne')).div_const γ).sub (hasDerivAt_id c)
    rw [hd.deriv]
    have : 1 < c ^ (γ - 1) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hc.1 hc.2 (by linarith)
    rw [mul_div_cancel_left₀ _ hγ0.ne']
    linarith

/-- LS, p. 1159: the return `c^γ/γ − c` is strictly concave on `[0, ∞)`. -/
theorem ir_u_strictConcave {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    StrictConcaveOn ℝ (Set.Ici 0) (irU γ) := by
  have h := (Real.strictConcaveOn_rpow hγ0 hγ1)
  have h2 : StrictConcaveOn ℝ (Set.Ici 0) fun c : ℝ => γ⁻¹ * c ^ γ := by
    refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have := h.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have hg : 0 < γ⁻¹ := inv_pos.2 hγ0
    nlinarith [mul_lt_mul_of_pos_left this hg]
  have h3 : ConcaveOn ℝ (Set.Ici 0) fun c : ℝ => -c := by
    exact (convexOn_id (𝕜 := ℝ) (convex_Ici (0 : ℝ))).neg
  have := h2.add_concaveOn h3
  convert this using 1
  funext c
  unfold irU
  simp only [Pi.add_apply]
  ring

/-- LS, §27.6.3, p. 1159, the Ramsey plan. For any money growth `x_t ∈ [β, x̄]`, equilibrium
consumption `c_t = irCons(x_{t+1}, …)` has `u(c_t) ≤ u(c̄)`, so welfare
`∑ βᵗu(c_t) ≤ u(c̄)/(1 − β)`; `x_{t+1} = β` for `t ≥ 0` (any `x_0`) gives `c_t = c̄` and attains
the bound. -/
theorem ir_ramsey {α β γ xbar : ℝ} {x : ℕ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hx : ∀ t, β ≤ x t ∧ x t ≤ xbar) :
    (∀ t, irU γ (irCons α β γ (fun j => x (t + 1 + j))) ≤ irU γ (irCbar α γ)) ∧
      ∑' t, β ^ t * irU γ (irCons α β γ (fun j => x (t + 1 + j))) ≤
        irU γ (irCbar α γ) / (1 - β) ∧
      ((∀ t, x (t + 1) = β) → (∀ t, irCons α β γ (fun j => x (t + 1 + j)) = irCbar α γ) ∧
        ∑' t, β ^ t * irU γ (irCons α β γ (fun j => x (t + 1 + j))) =
          irU γ (irCbar α γ) / (1 - β)) := by
  have hb : ∀ t, irClo α β γ xbar ≤ irCons α β γ (fun j => x (t + 1 + j)) ∧
      irCons α β γ (fun j => x (t + 1 + j)) ≤ irCbar α γ ∧ 0 < irClo α β γ xbar ∧
      irCbar α γ < 1 := fun t => eq_27_6_12 hα0 hα1 hβ hγ0.le hγ1 (fun j => hx _)
  have hle : ∀ t, irU γ (irCons α β γ (fun j => x (t + 1 + j))) ≤ irU γ (irCbar α γ) := by
    intro t
    obtain ⟨h1, h2, h3, h4⟩ := hb t
    exact (ir_u_strictMonoOn hγ0 hγ1).monotoneOn ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ h2
  have hbd : ∀ t, |irU γ (irCons α β γ (fun j => x (t + 1 + j)))| ≤ 1 / γ + 1 := by
    intro t
    obtain ⟨h1, h2, h3, h4⟩ := hb t
    set c := irCons α β γ (fun j => x (t + 1 + j))
    have hc0 : 0 ≤ c := by linarith
    have hc1 : c ≤ 1 := by linarith
    have hp : c ^ γ ≤ 1 := Real.rpow_le_one hc0 hc1 hγ0.le
    have hp0 : 0 ≤ c ^ γ := Real.rpow_nonneg hc0 _
    unfold irU
    rw [abs_le]
    have : c ^ γ / γ ≤ 1 / γ := div_le_div_of_nonneg_right hp hγ0.le
    have : 0 ≤ c ^ γ / γ := div_nonneg hp0 hγ0.le
    constructor <;> linarith
  have hsum : Summable fun t => β ^ t * irU γ (irCons α β γ (fun j => x (t + 1 + j))) := by
    refine ((summable_geometric_of_lt_one hβ.le hβ1).mul_left (1 / γ + 1)).of_norm_bounded
      (fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ.le t), mul_comm]
    exact mul_le_mul_of_nonneg_right (hbd t) (pow_nonneg hβ.le t)
  have hgeo : ∑' t : ℕ, β ^ t * irU γ (irCbar α γ) = irU γ (irCbar α γ) / (1 - β) :=
    ir_tsum_const hβ.le hβ1
  refine ⟨hle, ?_, fun hF => ?_⟩
  · rw [← hgeo]
    exact Summable.tsum_le_tsum (fun t => mul_le_mul_of_nonneg_left (hle t)
      (pow_nonneg hβ.le t)) hsum ((summable_geometric_of_lt_one hβ.le hβ1).mul_right _)
  · have hc : ∀ t, irCons α β γ (fun j => x (t + 1 + j)) = irCbar α γ := by
      intro t
      have : (fun j => x (t + 1 + j)) = fun _ => β := by
        funext j; rw [show t + 1 + j = (t + j) + 1 by ring, hF]
      rw [this, ir_cons_beta hα0 hα1 hβ hγ0.le hγ1]
    refine ⟨hc, ?_⟩
    simp_rw [hc]
    exact hgeo

/-- LS, (27.6.14), p. 1159: with real wage `ŵ = 1`, (27.6.8) gives `λ = (1 + α)/(1 − α)`, and
(27.6.7a) gives `c^{γ−1} = μ + (1 + α)/(1 − α) > 1` for `μ ≥ 0`: the monopoly markup keeps the
marginal utility of consumption above that of leisure (`= 1`). -/
theorem eq_27_6_14 {α γ c μ lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 ≤ μ)
    (h7a : c ^ (γ - 1) - μ - lam = 0) (h8 : 1 = (1 + α) / (1 - α) * lam⁻¹) :
    c ^ (γ - 1) = μ + (1 + α) / (1 - α) ∧ 1 < μ + (1 + α) / (1 - α) := by
  have h1 : 1 - α ≠ 0 := by linarith
  have hl : lam = (1 + α) / (1 - α) := by
    have hlam : lam ≠ 0 := by rintro rfl; simp at h8
    field_simp at h8 ⊢; linarith
  refine ⟨by rw [← hl]; linarith, ?_⟩
  have : 1 < (1 + α) / (1 - α) := by rw [one_lt_div (by linarith)]; linarith
  linarith

/-- LS, p. 1159: the Ramsey consumption converges to the first best as households' market power
vanishes: `c̄ = ((1 − α)/(1 + α))^{1/(1−γ)} → 1` as `α → 0`. -/
theorem ir_cbar_tendsto (γ : ℝ) : Tendsto (fun α => irCbar α γ) (𝓝 0) (𝓝 1) := by
  have h : ContinuousAt (fun α : ℝ => ((1 - α) / (1 + α)) ^ (1 / (1 - γ))) 0 := by
    refine ContinuousAt.rpow_const ?_ (Or.inl (by norm_num))
    exact (continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id)
      (by norm_num)
  have := h.tendsto
  simpa [irCbar] using this

/-- LS, p. 1160, the Ramsey plan with a preset wage `w_0 > 0`: choosing `x_0 = w_0/M_0` gives
`M_1 = w_0`, the price `p_0 = w_0` and `c_0 = M_1/p_0 = 1`, the first best, which maximises the
return (27.6.13). -/
theorem ir_preset_wage {γ w0 M0 : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hw : 0 < w0) (hM : 0 < M0) :
    w0 / M0 * M0 = w0 ∧ w0 / M0 * M0 / w0 = 1 ∧ ∀ c, 0 ≤ c → irU γ c ≤ irU γ 1 := by
  refine ⟨by field_simp, by field_simp, fun c hc => ir_u_le_one hγ0 hγ1 hc⟩

end LS.FiscalMonetaryInflation
