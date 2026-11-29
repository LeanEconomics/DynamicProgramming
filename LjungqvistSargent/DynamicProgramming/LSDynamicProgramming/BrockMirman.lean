/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSDynamicProgramming.Bellman
import HMBasicModels.LogExample
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Cobb–Douglas transition, logarithmic preferences

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §3.1.2 (pp. 109–110): the
Brock–Mirman problem `max ∑ βᵗ ln c_t` subject to `k_{t+1} + c_t = Ak_t^α`, `0 < α, β < 1`,
`A > 0`, solved by hand with value-function iteration and with guess and verify.

* **The key maximisation** (`bm_log_max`, `bm_log_max_eq`): for `c ≥ 0`, `y > 0`,
  `max_{0<k′<y} ln(y − k′) + c ln k′ = (1 + c) ln y + g(c)`, attained at `k′ = cy/(1 + c)`.
* **Value-function iteration from `v₀ = 0`** (`bmv`): `v_n(k) = a_n + b_n ln(Ak^α)` with
  `b_{n+1} = 1 + αβb_n` and `a_{n+1} = g(αβb_n) + β(a_n + b_n ln A)`; each step is a Bellman step
  (`bm_vfi_zero`, `bm_vfi_step`), the book's `v₁` and `v₂` (`bm_v1`, `bm_v2`), the coefficient of
  `ln k` is `αb_n = α∑_{j<n}(αβ)ʲ` (`bm_b_closed`), and the policies and values converge to
  `c = (1 − βα)Ak^α`, `k̃ = βαAk^α` and `v(k) = E + F ln k` (`bm_policy_limit`,
  `bm_value_limit`).
* **Guess and verify**: the first-order condition for the guess (3.1.12) gives (3.1.13)
  (`eq_3_1_13`); `E + F ln k` solves the Bellman equation iff `F = α/(1 − αβ)` and `E` is as printed
  (`eq_3_1_12`), with policy (3.1.14) (`eq_3_1_14`, `eq_3_1_12_bellman`); `F` is the geometric sum
  `α(1 + αβ + (αβ)² + …)` (`bmF_hasSum`).
* **Capital dynamics** (p. 110): `ln k_{t+1} = ln Aβα + α ln k_t`, `k_t → k_∞`,
  `k_∞ = Aβαk_∞^α`, `k_∞^{α−1} = (Aβα)⁻¹` (`bm_capital`).
* **The guessed function is the value of the sequence problem** (beyond the text, a verification
  theorem for unbounded log returns): the partial sums of every feasible plan, with or without
  shocks `y_{t+1} = Ak_{t+1}^α e^{ε_t}`, are bounded by the finite-horizon value
  (`bm_pathwise_bound`); hence every feasible plan's partial sums are eventually below
  `v(k₀) + ε`, and the policy (3.1.14) attains `v(k₀)` (`bm_optimal`). The book's argument relies
  on uniqueness of the solution of the Bellman equation, which fails for unbounded returns in
  general; the verification theorem replaces it.
-/

namespace LS.DynamicProgramming

open Filter Topology

/-- The constant `g(c) = ln(1/(1 + c)) + c ln(c/(1 + c))` of one Bellman step with log utility
(LS, p. 110). -/
noncomputable def bmg (c : ℝ) : ℝ := Real.log (1 / (1 + c)) + c * Real.log (c / (1 + c))

/-- The coefficient `b_n` of `ln(Ak^α)` in the `n`-th value-function iterate (LS, p. 110):
`b₀ = 0`, `b_{n+1} = 1 + αβb_n`. -/
noncomputable def bmb (α β : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 + α * β * bmb α β n

/-- The constant `a_n` of the `n`-th value-function iterate (LS, p. 110): `a₀ = 0`,
`a_{n+1} = g(αβb_n) + β(a_n + b_n ln A)`. -/
noncomputable def bma (A α β : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => bmg (α * β * bmb α β n) + β * (bma A α β n + bmb α β n * Real.log A)

/-- The value-function iterates `v_n(k) = a_n + b_n ln(Ak^α)` from `v₀ = 0` (LS, p. 110). -/
noncomputable def bmv (A α β : ℝ) (n : ℕ) (k : ℝ) : ℝ :=
  bma A α β n + bmb α β n * Real.log (A * k ^ α)

/-- `F = α/(1 − αβ)` (LS, p. 110). -/
noncomputable def bmF (α β : ℝ) : ℝ := α / (1 - α * β)

/-- `E = (1 − β)⁻¹[ln A(1 − αβ) + βα/(1 − αβ) ln Aβα]` (LS, p. 110). -/
noncomputable def bmE (A α β : ℝ) : ℝ :=
  (1 - β)⁻¹ * (Real.log (A * (1 - α * β)) + β * α / (1 - α * β) * Real.log (A * β * α))

/-! ### The key maximisation -/

/-- LS, p. 110: the value of `ln(y − k′) + c ln k′` at `k′ = cy/(1 + c)` is
`(1 + c) ln y + g(c)`. -/
theorem bm_log_max_eq {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    Real.log (y - c * y / (1 + c)) + c * Real.log (c * y / (1 + c)) =
      (1 + c) * Real.log y + bmg c := by
  have h1c : 0 < 1 + c := by linarith
  have e1 : y - c * y / (1 + c) = y * (1 / (1 + c)) := by field_simp; ring
  have e2 : c * y / (1 + c) = y * (c / (1 + c)) := by ring
  rw [e1, e2, Real.log_mul hy.ne' (by positivity), Real.log_mul hy.ne' (by positivity), bmg]
  ring

/-- LS, p. 110: **the key maximisation.** For `c ≥ 0`, `y > 0` and `0 < k′ < y`,
`ln(y − k′) + c ln k′ ≤ (1 + c) ln y + g(c)`. -/
theorem bm_log_max {c y k' : ℝ} (hc : 0 ≤ c) (hy : 0 < y) (hk : 0 < k') (hky : k' < y) :
    Real.log (y - k') + c * Real.log k' ≤ (1 + c) * Real.log y + bmg c := by
  rcases hc.eq_or_lt with h0 | hc
  · subst h0
    simp only [zero_mul, add_zero, bmg, add_zero, one_mul, div_one, Real.log_one]
    exact Real.log_le_log (by linarith) (by linarith)
  have h1c : 0 < 1 + c := by linarith
  have hs1 : 0 < y / (1 + c) := by positivity
  have hs2 : 0 < c * y / (1 + c) := by positivity
  have h1 : Real.log (y - k') - Real.log (y / (1 + c)) ≤ (y - k') / (y / (1 + c)) - 1 := by
    rw [← Real.log_div (by linarith) hs1.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (by linarith) hs1)
  have h2 : Real.log k' - Real.log (c * y / (1 + c)) ≤ k' / (c * y / (1 + c)) - 1 := by
    rw [← Real.log_div hk.ne' hs2.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hk hs2)
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  have hz : (y - k') / (y / (1 + c)) - 1 + c * (k' / (c * y / (1 + c)) - 1) = 0 := by
    field_simp; ring
  have heq := bm_log_max_eq hc hy
  have e1 : y - c * y / (1 + c) = y / (1 + c) := by field_simp; ring
  rw [e1] at heq
  rw [← heq]
  nlinarith

/-! ### Value-function iteration (p. 110) -/

theorem bmb_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) : 0 ≤ bmb α β n := by
  induction n with
  | zero => simp [bmb]
  | succ n ih => simp only [bmb]; positivity

theorem bmb_succ_pos {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) : 0 < bmb α β (n + 1) := by
  simp only [bmb]; have := bmb_nonneg hα hβ n; positivity

/-- LS, p. 110: `ln(Ak^α) = ln A + α ln k`. -/
theorem bm_log_Ak {A α k : ℝ} (hA : 0 < A) (hk : 0 < k) :
    Real.log (A * k ^ α) = Real.log A + α * Real.log k := by
  rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos hk α).ne', Real.log_rpow hk]

/-- LS, p. 110: `b_n = ∑_{j<n} (αβ)ʲ`, so the coefficient of `ln k` in `v_n` is
`αb_n = α∑_{j<n}(αβ)ʲ`. -/
theorem bm_b_closed (α β : ℝ) (n : ℕ) : bmb α β n = ∑ j ∈ Finset.range n, (α * β) ^ j := by
  induction n with
  | zero => simp [bmb]
  | succ n ih =>
    rw [bmb, ih, Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
    exact congrArg (· + 1) (Finset.sum_congr rfl fun j _ => by ring)

/-- LS, p. 110: **the first step of value-function iteration.** From `v₀ = 0`, the one-period
problem `max_{0 ≤ k̃ < Ak^α} ln(Ak^α − k̃)` is solved by `k̃ = 0`, `c = Ak^α`, with value
`v₁(k)`. -/
theorem bm_vfi_zero {A α β k : ℝ} (hA : 0 < A) (hk : 0 < k) :
    (∀ k' ∈ Set.Ico 0 (A * k ^ α),
      Real.log (A * k ^ α - k') + β * bmv A α β 0 k' ≤ bmv A α β 1 k) ∧
      Real.log (A * k ^ α - 0) + β * bmv A α β 0 0 = bmv A α β 1 k := by
  have hy : 0 < A * k ^ α := mul_pos hA (Real.rpow_pos_of_pos hk α)
  have h1 : bmv A α β 1 k = Real.log (A * k ^ α) := by
    simp [bmv, bma, bmb, bmg]
  have h0 : ∀ x, bmv A α β 0 x = 0 := fun x => by simp [bmv, bma, bmb]
  refine ⟨fun k' hk' => ?_, ?_⟩
  · rw [h0, h1, mul_zero, add_zero]
    exact Real.log_le_log (by linarith [hk'.2]) (by linarith [hk'.1])
  · rw [h0, h1, mul_zero, add_zero, sub_zero]

/-- LS, (3.1.10), p. 110: **one step of value-function iteration.** For every `n`, `k > 0` and
`0 < k̃ < Ak^α`, `ln(Ak^α − k̃) + βv_n(k̃) ≤ v_{n+1}(k)`, and for `n ≥ 1` the bound is attained at
`k̃ = αβb_n/(1 + αβb_n) Ak^α`. -/
theorem bm_vfi_step {A α β k : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (n : ℕ) :
    (∀ k' ∈ Set.Ioo 0 (A * k ^ α),
      Real.log (A * k ^ α - k') + β * bmv A α β n k' ≤ bmv A α β (n + 1) k) ∧
    (0 < n → Real.log (A * k ^ α - α * β * bmb α β n / (1 + α * β * bmb α β n) * (A * k ^ α)) +
        β * bmv A α β n (α * β * bmb α β n / (1 + α * β * bmb α β n) * (A * k ^ α)) =
      bmv A α β (n + 1) k) := by
  have hy : 0 < A * k ^ α := mul_pos hA (Real.rpow_pos_of_pos hk α)
  set c := α * β * bmb α β n with hcdef
  have hc0 : 0 ≤ c := by have := bmb_nonneg hα.le hβ.le n; positivity
  have hnext : bmv A α β (n + 1) k = (1 + c) * Real.log (A * k ^ α) + bmg c +
      β * (bma A α β n + bmb α β n * Real.log A) := by
    simp only [bmv, bma, bmb, ← hcdef]; ring
  have hval : ∀ k', 0 < k' → Real.log (A * k ^ α - k') + β * bmv A α β n k' =
      Real.log (A * k ^ α - k') + c * Real.log k' +
        β * (bma A α β n + bmb α β n * Real.log A) := fun k' hk' => by
    simp only [bmv, bm_log_Ak hA hk', hcdef]; ring
  refine ⟨fun k' hk' => ?_, fun hn => ?_⟩
  · rw [hval k' hk'.1, hnext]
    have := bm_log_max hc0 hy hk'.1 hk'.2
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hcp : 0 < c := mul_pos (mul_pos hα hβ) (bmb_succ_pos hα.le hβ.le m)
    have hpos : 0 < c / (1 + c) * (A * k ^ α) := by positivity
    rw [hval _ hpos, hnext]
    have e : c / (1 + c) * (A * k ^ α) = c * (A * k ^ α) / (1 + c) := by ring
    rw [e, bm_log_max_eq hcp hy]

/-- LS, p. 110: **`v₁`.** `v₁(k) = ln A + α ln k`. -/
theorem bm_v1 {A α β k : ℝ} (hA : 0 < A) (hk : 0 < k) :
    bmv A α β 1 k = Real.log A + α * Real.log k := by
  simp [bmv, bma, bmb, bmg, bm_log_Ak hA hk]

/-- LS, p. 110: **the second step.** At the second step `k̃ = βα/(1 + βα) Ak^α`,
`c = Ak^α/(1 + βα)`, and
`v₂(k) = ln(A/(1 + αβ)) + β ln A + αβ ln(αβA/(1 + αβ)) + α(1 + αβ) ln k`. -/
theorem bm_v2 {A α β k : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) :
    A * k ^ α - β * α / (1 + β * α) * (A * k ^ α) = A * k ^ α / (1 + β * α) ∧
    Real.log (A * k ^ α - β * α / (1 + β * α) * (A * k ^ α)) +
        β * bmv A α β 1 (β * α / (1 + β * α) * (A * k ^ α)) = bmv A α β 2 k ∧
    bmv A α β 2 k = Real.log (A / (1 + α * β)) + β * Real.log A +
      α * β * Real.log (α * β * A / (1 + α * β)) + α * (1 + α * β) * Real.log k := by
  have hq : 0 < α * β := mul_pos hα hβ
  have h1q : 0 < 1 + α * β := by linarith
  have hb1 : bmb α β 1 = 1 := by simp [bmb]
  refine ⟨by field_simp; ring, ?_, ?_⟩
  · have h := (bm_vfi_step hA hα hβ hk 1).2 one_pos
    rw [hb1, mul_one] at h
    rw [show β * α = α * β by ring]
    exact h
  · have ha2 : bma A α β 2 = bmg (α * β) + β * Real.log A := by
      simp [bma, bmb, bmg]
    have hb2 : bmb α β 2 = 1 + α * β := by simp [bmb]
    have l1 : Real.log (A / (1 + α * β)) = Real.log A - Real.log (1 + α * β) :=
      Real.log_div hA.ne' h1q.ne'
    have l2 : Real.log (α * β * A / (1 + α * β)) =
        Real.log (α * β) + Real.log A - Real.log (1 + α * β) := by
      rw [Real.log_div (by positivity) h1q.ne', Real.log_mul hq.ne' hA.ne']
    have l3 : Real.log (α * β / (1 + α * β)) = Real.log (α * β) - Real.log (1 + α * β) :=
      Real.log_div hq.ne' h1q.ne'
    have l4 : Real.log (1 / (1 + α * β)) = -Real.log (1 + α * β) := by
      rw [one_div, Real.log_inv]
    rw [bmv, ha2, hb2, bm_log_Ak hA hk, bmg, l1, l2, l3, l4]
    ring

/-- `b_n → 1/(1 − αβ)`. -/
theorem bmb_tendsto {α β : ℝ} (hq0 : 0 ≤ α * β) (hq1 : α * β < 1) :
    Tendsto (bmb α β) atTop (𝓝 (1 - α * β)⁻¹) := by
  have e : bmb α β = fun n => ∑ j ∈ Finset.range n, (α * β) ^ j := funext (bm_b_closed α β)
  rw [e]
  exact (hasSum_geometric_of_lt_one hq0 hq1).tendsto_sum_nat

/-- LS, p. 110: **the limiting policy functions.** The saving rate `αβb_n/(1 + αβb_n)` converges
to `βα` and the consumption rate `1/(1 + αβb_n)` to `1 − βα`, i.e. `k̃ = βαAk^α`,
`c = (1 − βα)Ak^α`. -/
theorem bm_policy_limit {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun n => α * β * bmb α β n / (1 + α * β * bmb α β n)) atTop (𝓝 (β * α)) ∧
      Tendsto (fun n => 1 / (1 + α * β * bmb α β n)) atTop (𝓝 (1 - β * α)) := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := by nlinarith
  have hb : Tendsto (bmb α β) atTop (𝓝 (1 - α * β)⁻¹) := bmb_tendsto hq.le hq1
  have hd : Tendsto (fun n => 1 + α * β * bmb α β n) atTop (𝓝 (1 + α * β * (1 - α * β)⁻¹)) :=
    (hb.const_mul _).const_add 1
  have hne : 1 + α * β * (1 - α * β)⁻¹ ≠ 0 := by
    have : 0 < (1 - α * β)⁻¹ := inv_pos.2 (by linarith)
    positivity
  have h1q : 1 - α * β ≠ 0 := by linarith
  have hu : (1 - α * β)⁻¹ * (1 - α * β) = 1 := inv_mul_cancel₀ h1q
  have hu0 : (1 - α * β)⁻¹ ≠ 0 := inv_ne_zero h1q
  generalize (1 - α * β)⁻¹ = u at hb hd hne hu hu0
  have e : 1 + α * β * u = u := by linear_combination -hu
  refine ⟨?_, ?_⟩
  · have := (hb.const_mul (α * β)).div hd hne
    have hl : α * β * u / u = β * α := by field_simp
    rw [e, hl] at this
    exact this
  · have := (tendsto_const_nhds (x := (1 : ℝ))).div hd hne
    have e2 : 1 / u = 1 - β * α := by
      rw [div_eq_iff hu0]; linear_combination -hu
    rw [e, e2] at this
    exact this

/-- `g` is continuous at every `c > 0`. -/
theorem bmg_continuousAt {c : ℝ} (hc : 0 < c) : ContinuousAt bmg c := by
  have h1 : 0 < 1 + c := by linarith
  have hd : ContinuousAt (fun y : ℝ => 1 + y) c := by fun_prop
  unfold bmg
  refine ContinuousAt.add ?_ ?_
  · exact (continuousAt_const.div hd h1.ne').log (one_div_pos.2 h1).ne'
  · exact continuousAt_id.mul ((continuousAt_id.div hd h1.ne').log (div_pos hc h1).ne')

/-- The limit of the forcing term `g(αβb_n) + βb_n ln A` of the recursion for `a_n`. -/
theorem bm_forcing_tendsto {A α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    Tendsto (fun n => bmg (α * β * bmb α β n) + β * (bmb α β n * Real.log A)) atTop
      (𝓝 (bmg (α * β / (1 - α * β)) + β * ((1 - α * β)⁻¹ * Real.log A))) := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := by nlinarith
  have hb : Tendsto (bmb α β) atTop (𝓝 (1 - α * β)⁻¹) := bmb_tendsto hq.le hq1
  have hc : Tendsto (fun n => α * β * bmb α β n) atTop (𝓝 (α * β / (1 - α * β))) := by
    have := hb.const_mul (α * β)
    simpa [div_eq_mul_inv] using this
  have hpos : 0 < α * β / (1 - α * β) := div_pos hq (by linarith)
  exact ((bmg_continuousAt hpos).tendsto.comp hc).add ((hb.mul_const _).const_mul β)

/-- The value of `g` at the limit: `g(αβ/(1 − αβ)) = ln(1 − αβ) + αβ/(1 − αβ) ln αβ`. -/
theorem bmg_limit {α β : ℝ} (hq1 : α * β < 1) :
    bmg (α * β / (1 - α * β)) =
      Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β) := by
  have h1q : 0 < 1 - α * β := by linarith
  have e1 : 1 + α * β / (1 - α * β) = 1 / (1 - α * β) := by field_simp; ring
  have e2 : α * β / (1 - α * β) / (1 / (1 - α * β)) = α * β := by field_simp
  rw [bmg, e1, e2, one_div_one_div]

/-- The constants `a_n` converge to `(g(αβ/(1 − αβ)) + βln A/(1 − αβ))/(1 − β)`. -/
theorem bma_tendsto {A α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (bma A α β) atTop
      (𝓝 ((bmg (α * β / (1 - α * β)) + β * ((1 - α * β)⁻¹ * Real.log A)) / (1 - β))) :=
  HM.BasicModels.lx_linear_rec_tendsto hβ0.le hβ1 (x := bma A α β)
    (fun n => by simp only [bma]; ring) (bm_forcing_tendsto (A := A) hα0 hα1 hβ0 hβ1)

/-- LS, p. 110: **the limiting value function.** For every `k > 0`, `v_n(k) → v(k) = E + F ln k`
with `E = (1 − β)⁻¹[ln A(1 − βα) + βα/(1 − βα) ln Aβα]` and `F = α/(1 − βα)`. -/
theorem bm_value_limit {A α β k : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hk : 0 < k) :
    Tendsto (fun n => bmv A α β n k) atTop (𝓝 (bmE A α β + bmF α β * Real.log k)) := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := by nlinarith
  have h1q : 0 < 1 - α * β := by linarith
  have hb : Tendsto (bmb α β) atTop (𝓝 (1 - α * β)⁻¹) := bmb_tendsto hq.le hq1
  have ha := bma_tendsto (A := A) hα0 hα1 hβ0 hβ1
  have h := ha.add (hb.mul_const (Real.log (A * k ^ α)))
  have l1 : Real.log (A * (1 - α * β)) = Real.log A + Real.log (1 - α * β) :=
    Real.log_mul hA.ne' h1q.ne'
  have l2 : Real.log (A * β * α) = Real.log A + Real.log β + Real.log α := by
    rw [Real.log_mul (mul_pos hA hβ0).ne' hα0.ne', Real.log_mul hA.ne' hβ0.ne']
  have l3 : Real.log (α * β) = Real.log α + Real.log β := Real.log_mul hα0.ne' hβ0.ne'
  have hval : (bmg (α * β / (1 - α * β)) + β * ((1 - α * β)⁻¹ * Real.log A)) / (1 - β) +
      (1 - α * β)⁻¹ * Real.log (A * k ^ α) = bmE A α β + bmF α β * Real.log k := by
    rw [bmg_limit hq1, bm_log_Ak hA hk, bmE, bmF, l1, l2, l3]
    have h1β : (1 : ℝ) - β ≠ 0 := by linarith
    field_simp
    ring
  rw [← hval]
  exact h

/-! ### Guess and verify (pp. 110) -/

/-- LS, (3.1.13), p. 110: **the first-order condition for the guess (3.1.12).** For `v = E + F ln k`
with `F > 0` and `0 < k̃ < Ak^α`, the derivative of `ln(Ak^α − k̃) + βv(k̃)` is
`−1/(Ak^α − k̃) + βF/k̃`; it vanishes iff `k̃ = βF/(1 + βF) Ak^α` (which maximises the right
side, `eq_3_1_13_max`). -/
theorem eq_3_1_13 {A α β E F k kt : ℝ} (hA : 0 < A) (hβ : 0 < β) (hF : 0 < F) (hk : 0 < k)
    (hkt : kt ∈ Set.Ioo 0 (A * k ^ α)) :
    HasDerivAt (fun k' => Real.log (A * k ^ α - k') + β * (E + F * Real.log k'))
        (-1 / (A * k ^ α - kt) + β * F / kt) kt ∧
      (-1 / (A * k ^ α - kt) + β * F / kt = 0 ↔ kt = β * F / (1 + β * F) * (A * k ^ α)) := by
  have hy : 0 < A * k ^ α := mul_pos hA (Real.rpow_pos_of_pos hk α)
  obtain ⟨h0, h1⟩ := hkt
  have hs : 0 < A * k ^ α - kt := by linarith
  have hc : 0 < β * F := mul_pos hβ hF
  refine ⟨?_, ?_⟩
  · have d1 : HasDerivAt (fun k' => Real.log (A * k ^ α - k')) (-1 / (A * k ^ α - kt)) kt := by
      have := ((hasDerivAt_id kt).const_sub (A * k ^ α)).log hs.ne'
      simpa [neg_div] using this
    have d2 : HasDerivAt (fun k' => β * (E + F * Real.log k')) (β * F / kt) kt := by
      have := (((Real.hasDerivAt_log h0.ne').const_mul F).const_add E).const_mul β
      convert this using 1
      field_simp
    exact d1.add d2
  · constructor
    · intro h
      field_simp at h
      field_simp
      nlinarith
    · intro h
      rw [h]
      field_simp
      ring

/-- LS, (3.1.13), p. 110: for `v = E + F ln k` with `F > 0`, the policy (3.1.13)
`k̃ = βF/(1 + βF) Ak^α` maximises `ln(Ak^α − k̃) + βv(k̃)` over `0 < k̃ < Ak^α`. -/
theorem eq_3_1_13_max {A α β E F k : ℝ} (hA : 0 < A) (hβ : 0 < β) (hF : 0 < F) (hk : 0 < k) :
    ∀ k' ∈ Set.Ioo 0 (A * k ^ α), Real.log (A * k ^ α - k') + β * (E + F * Real.log k') ≤
      Real.log (A * k ^ α - β * F / (1 + β * F) * (A * k ^ α)) +
        β * (E + F * Real.log (β * F / (1 + β * F) * (A * k ^ α))) := by
  intro k' hk'
  have hy : 0 < A * k ^ α := mul_pos hA (Real.rpow_pos_of_pos hk α)
  have hc : 0 < β * F := mul_pos hβ hF
  have key := bm_log_max hc.le hy hk'.1 hk'.2
  have heq := bm_log_max_eq hc hy
  have e : β * F / (1 + β * F) * (A * k ^ α) = β * F * (A * k ^ α) / (1 + β * F) := by ring
  rw [e]
  nlinarith

/-- LS, (3.1.12), p. 110: **guess and verify.** With `F > 0` and the policy (3.1.13), the guess
`v(k) = E + F ln k` reproduces itself under the Bellman equation for all `k > 0` iff
`F = α/(1 − αβ)` and `E = (1 − β)⁻¹[ln A(1 − αβ) + βα/(1 − αβ) ln Aβα]`. -/
theorem eq_3_1_12 {A α β E F : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hF : 0 < F) :
    (∀ k > 0, Real.log (A * k ^ α - β * F / (1 + β * F) * (A * k ^ α)) +
        β * (E + F * Real.log (β * F / (1 + β * F) * (A * k ^ α))) = E + F * Real.log k) ↔
      F = bmF α β ∧ E = bmE A α β := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := by nlinarith
  have h1q : 0 < 1 - α * β := by linarith
  have hc : 0 < β * F := mul_pos hβ0 hF
  -- the right side at the policy
  have hrhs : ∀ k > 0, Real.log (A * k ^ α - β * F / (1 + β * F) * (A * k ^ α)) +
      β * (E + F * Real.log (β * F / (1 + β * F) * (A * k ^ α))) =
      (1 + β * F) * (Real.log A + α * Real.log k) + bmg (β * F) + β * E := by
    intro k hk
    have hy : 0 < A * k ^ α := mul_pos hA (Real.rpow_pos_of_pos hk α)
    have e : β * F / (1 + β * F) * (A * k ^ α) = β * F * (A * k ^ α) / (1 + β * F) := by ring
    have := bm_log_max_eq hc hy
    rw [e, ← bm_log_Ak hA hk]
    linarith
  -- solving for `F` and `E`
  have hsolve : F = α * (1 + β * F) → E = (1 + β * F) * Real.log A + bmg (β * F) + β * E →
      F = bmF α β ∧ E = bmE A α β := by
    intro hF' hE'
    have hFv : F = bmF α β := by
      rw [bmF, eq_div_iff h1q.ne']; linarith
    refine ⟨hFv, ?_⟩
    have e1 : β * F = α * β / (1 - α * β) := by rw [hFv, bmF]; ring
    have e2 : 1 + β * F = 1 / (1 - α * β) := by rw [e1]; field_simp; ring
    rw [e1, bmg_limit hq1] at hE'
    have h1β : (1 : ℝ) - β ≠ 0 := by linarith
    rw [bmE, Real.log_mul hA.ne' h1q.ne', Real.log_mul (mul_pos hA hβ0).ne' hα0.ne',
      Real.log_mul hA.ne' hβ0.ne']
    rw [Real.log_mul hα0.ne' hβ0.ne'] at hE'
    have h1q' : 1 - β * α ≠ 0 := by linarith
    field_simp
    field_simp at hE'
    rw [show (1 : ℝ) - β * α = 1 - α * β by ring]
    linear_combination hE'
  constructor
  · intro h
    have k1 := h 1 one_pos
    have ke := h (Real.exp 1) (Real.exp_pos 1)
    rw [hrhs 1 one_pos, Real.log_one] at k1
    rw [hrhs _ (Real.exp_pos 1), Real.log_exp] at ke
    exact hsolve (by linarith) (by linarith)
  · rintro ⟨hFv, hEv⟩ k hk
    rw [hrhs k hk]
    have e1 : β * F = α * β / (1 - α * β) := by rw [hFv, bmF]; ring
    have e2 : 1 + β * F = 1 / (1 - α * β) := by rw [e1]; field_simp; ring
    rw [e1, bmg_limit hq1, ← e1, e2, hEv, hFv, bmE, bmF,
      Real.log_mul hA.ne' h1q.ne', Real.log_mul (mul_pos hA hβ0).ne' hα0.ne',
      Real.log_mul hA.ne' hβ0.ne', Real.log_mul hα0.ne' hβ0.ne']
    have h1β : (1 : ℝ) - β ≠ 0 := by linarith
    field_simp
    ring

/-- LS, (3.1.14), p. 110: with `F = α/(1 − αβ)`, the policy (3.1.13) is `k̃ = βαAk^α`. -/
theorem eq_3_1_14 {α β : ℝ} (hq1 : α * β < 1) (A k : ℝ) :
    β * bmF α β / (1 + β * bmF α β) * (A * k ^ α) = β * α * A * k ^ α := by
  have h1q : 1 - α * β ≠ 0 := by linarith
  have h1q' : 1 - β * α ≠ 0 := by linarith
  rw [bmF]
  field_simp
  ring

/-- LS, p. 110: **`F` is a geometric sum**, `F = α[1 + αβ + (αβ)² + …]`. -/
theorem bmF_hasSum {α β : ℝ} (hq0 : 0 ≤ α * β) (hq1 : α * β < 1) :
    HasSum (fun j : ℕ => α * (α * β) ^ j) (bmF α β) := by
  have := (hasSum_geometric_of_lt_one hq0 hq1).mul_left α
  simpa [bmF, div_eq_mul_inv] using this

/-- LS, (3.1.12)–(3.1.14), p. 110: **`v = E + F ln k` solves the Bellman equation** with the policy
`k̃ = βαAk^α`: for every `k > 0` and `0 < k̃ < Ak^α`,
`ln(Ak^α − k̃) + βv(k̃) ≤ v(k)`, with equality at `k̃ = βαAk^α`. -/
theorem eq_3_1_12_bellman {A α β k : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hk : 0 < k) :
    (∀ k' ∈ Set.Ioo 0 (A * k ^ α), Real.log (A * k ^ α - k') +
        β * (bmE A α β + bmF α β * Real.log k') ≤ bmE A α β + bmF α β * Real.log k) ∧
      Real.log (A * k ^ α - β * α * A * k ^ α) +
        β * (bmE A α β + bmF α β * Real.log (β * α * A * k ^ α)) =
      bmE A α β + bmF α β * Real.log k := by
  have hq1 : α * β < 1 := by nlinarith
  have hF : 0 < bmF α β := div_pos hα0 (by linarith)
  have hfix := (eq_3_1_12 (E := bmE A α β) hA hα0 hα1 hβ0 hβ1 hF).2 ⟨rfl, rfl⟩ k hk
  have hpol := eq_3_1_14 hq1 A k
  rw [hpol] at hfix
  refine ⟨fun k' hk' => ?_, ?_⟩
  · have := eq_3_1_13_max (E := bmE A α β) hA hβ0 hF hk k' hk'
    rw [hpol] at this
    linarith
  · have e : A * k ^ α - β * α * A * k ^ α = A * k ^ α - β * α * A * k ^ α := rfl
    rw [e]
    linarith

/-! ### Capital dynamics (p. 110) -/

/-- LS, p. 110: **convergence of capital.** Under `k_{t+1} = Aβαk_t^α` with `k₀ > 0`:
`ln k_{t+1} = ln Aβα + α ln k_t`; `k_t → k_∞ = (Aβα)^{1/(1−α)}`; `k_∞ = Aβαk_∞^α`; and
`k_∞^{α−1} = (Aβα)⁻¹`. -/
theorem bm_capital {A α β : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    {k : ℕ → ℝ} (hk0 : 0 < k 0) (hk : ∀ t, k (t + 1) = A * β * α * k t ^ α) :
    (∀ t, Real.log (k (t + 1)) = Real.log (A * β * α) + α * Real.log (k t)) ∧
      Tendsto k atTop (𝓝 ((A * β * α) ^ (1 / (1 - α)))) ∧
      A * β * α * ((A * β * α) ^ (1 / (1 - α))) ^ α = (A * β * α) ^ (1 / (1 - α)) ∧
      ((A * β * α) ^ (1 / (1 - α))) ^ (α - 1) = (A * β * α)⁻¹ := by
  have hq : 0 < A * β * α := by positivity
  have hpos : ∀ t, 0 < k t := fun t => by
    induction t with
    | zero => exact hk0
    | succ t ih => rw [hk]; exact mul_pos hq (Real.rpow_pos_of_pos ih α)
  have hK : ∀ t, k (t + 1) = α * (A * β) * k t ^ α := fun t => by rw [hk]; ring
  obtain ⟨hfix, hlim⟩ := HM.BasicModels.fig_1_4_converges hα0 hα1 (mul_pos hA hβ0) hk0 hK
  have e : α * (A * β) = A * β * α := by ring
  rw [e] at hfix hlim
  refine ⟨fun t => ?_, hlim, hfix, ?_⟩
  · rw [hk, Real.log_mul hq.ne' (Real.rpow_pos_of_pos (hpos t) α).ne', Real.log_rpow (hpos t)]
  · rw [← Real.rpow_mul hq.le]
    have h1α : (1 : ℝ) - α ≠ 0 := by linarith
    have : 1 / (1 - α) * (α - 1) = -1 := by field_simp; ring
    rw [this, Real.rpow_neg_one]

/-! ### The guessed function is the value of the sequence problem -/

/-- **A pathwise finite-horizon bound** (beyond the text; used for (3.1.3) in §3.1.2 and for
Exercise 3.1). Let `y_{t+1} = Ak_t^α e^{ε_t}` with `0 < k_t < y_t` (`k_t` is next period's capital,
`y_t − k_t` consumption). Then for every horizon `T`,
`∑_{t<T} βᵗ ln(y_t − k_t) ≤ a_T + b_T ln y₀ + ∑_{s<T} β^{s+1} b_{T−1−s} ε_s`. -/
theorem bm_pathwise_bound {A α β : ℝ} (hA : 0 < A) (hα : 0 ≤ α) (hβ : 0 ≤ β) (T : ℕ) :
    ∀ (y kk e : ℕ → ℝ), 0 < y 0 → (∀ t, 0 < kk t) → (∀ t, kk t < y t) →
      (∀ t, y (t + 1) = A * kk t ^ α * Real.exp (e t)) →
      ∑ t ∈ Finset.range T, β ^ t * Real.log (y t - kk t) ≤
        bma A α β T + bmb α β T * Real.log (y 0) +
          ∑ s ∈ Finset.range T, β ^ (s + 1) * bmb α β (T - 1 - s) * e s := by
  induction T with
  | zero => intro y kk e _ _ _ _; simp [bma, bmb]
  | succ T ih =>
    intro y kk e hy0 hk hky hy
    have hy1 : 0 < y 1 := by
      rw [hy 0]; exact mul_pos (mul_pos hA (Real.rpow_pos_of_pos (hk 0) α)) (Real.exp_pos _)
    have hIH := ih (fun t => y (t + 1)) (fun t => kk (t + 1)) (fun t => e (t + 1)) hy1
      (fun t => hk (t + 1)) (fun t => hky (t + 1)) (fun t => hy (t + 1))
    have hlog1 : Real.log (y 1) = Real.log A + α * Real.log (kk 0) + e 0 := by
      rw [hy 0, Real.log_mul (mul_pos hA (Real.rpow_pos_of_pos (hk 0) α)).ne'
        (Real.exp_pos _).ne', bm_log_Ak hA (hk 0), Real.log_exp]
    have hb0 := bmb_nonneg hα hβ T
    have hc : 0 ≤ α * β * bmb α β T := by positivity
    have hmax := bm_log_max hc hy0 (hk 0) (hky 0)
    -- split the sums at `t = 0`
    rw [Finset.sum_range_succ']
    rw [Finset.sum_range_succ' (fun s => β ^ (s + 1) * bmb α β (T + 1 - 1 - s) * e s)]
    have hsum1 : ∑ t ∈ Finset.range T, β ^ (t + 1) * Real.log (y (t + 1) - kk (t + 1)) =
        β * ∑ t ∈ Finset.range T, β ^ t * Real.log (y (t + 1) - kk (t + 1)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    have hsum2 : ∑ s ∈ Finset.range T, β ^ (s + 1 + 1) * bmb α β (T + 1 - 1 - (s + 1)) *
        e (s + 1) = β * ∑ s ∈ Finset.range T, β ^ (s + 1) * bmb α β (T - 1 - s) * e (s + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have : T + 1 - 1 - (s + 1) = T - 1 - s := by omega
      rw [this]; ring
    rw [hsum1, hsum2]
    have hstep := mul_le_mul_of_nonneg_left hIH hβ
    rw [hlog1] at hstep
    have ha : bma A α β (T + 1) = bmg (α * β * bmb α β T) +
        β * (bma A α β T + bmb α β T * Real.log A) := rfl
    have hbb : bmb α β (T + 1) = 1 + α * β * bmb α β T := rfl
    have hT : T + 1 - 1 - 0 = T := by omega
    rw [ha, hbb, hT]
    simp only [pow_zero, one_mul, zero_add, pow_one]
    nlinarith [hstep, hmax]

/-- A linear recursion `n_{t+1} = L + αn_t` has
`∑ βᵗn_t = n₀/(1 − αβ) + βL/((1 − β)(1 − αβ))` (used for the values of the policies
`k̃ = hAk^α`). -/
theorem bm_hasSum_linrec {α β L : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n : ℕ → ℝ} (hn : ∀ t, n (t + 1) = L + α * n t) :
    HasSum (fun t => β ^ t * n t)
      (n 0 / (1 - α * β) + β * L / ((1 - β) * (1 - α * β))) := by
  have h1α : (1 : ℝ) - α ≠ 0 := by linarith
  have hq1 : α * β < 1 := by nlinarith
  have hclosed : ∀ t, n t = α ^ t * (n 0 - L / (1 - α)) + L / (1 - α) := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [hn, ih, pow_succ]; field_simp; ring
  have h1 := (hasSum_geometric_of_lt_one (mul_nonneg hα0 hβ0) hq1).mul_right
    (n 0 - L / (1 - α))
  have h2 := (hasSum_geometric_of_lt_one hβ0 hβ1).mul_right (L / (1 - α))
  have h := h1.add h2
  convert h using 1
  · funext t; rw [hclosed t, mul_pow]; ring
  · have h1β : (1 : ℝ) - β ≠ 0 := by linarith
    have h1q : 1 - α * β ≠ 0 := by linarith
    field_simp
    ring

/-- LS, (3.1.3) and (3.1.14), p. 110 (beyond the text: a verification theorem for unbounded log
returns). For every feasible plan, `k_t > 0`, `c_t > 0`, `k_{t+1} + c_t = Ak_t^α`, the partial
sums `∑_{t<T} βᵗ ln c_t` are bounded by the finite-horizon values `v_T(k₀)`, which converge to
`v(k₀) = E + F ln k₀`; so every plan's partial sums are eventually below `v(k₀) + ε`, a plan whose
sum converges has sum at most `v(k₀)`, and the policy (3.1.14) attains `v(k₀)`. -/
theorem bm_optimal {A α β : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) {k c : ℕ → ℝ} (hk : ∀ t, 0 < k t) (hc : ∀ t, 0 < c t)
    (hkc : ∀ t, k (t + 1) + c t = A * k t ^ α) :
    (∀ T, ∑ t ∈ Finset.range T, β ^ t * Real.log (c t) ≤ bmv A α β T (k 0)) ∧
      (∀ ε > 0, ∀ᶠ T in atTop, ∑ t ∈ Finset.range T, β ^ t * Real.log (c t) ≤
        bmE A α β + bmF α β * Real.log (k 0) + ε) ∧
      (∀ L, HasSum (fun t => β ^ t * Real.log (c t)) L →
        L ≤ bmE A α β + bmF α β * Real.log (k 0)) ∧
      HasSum (fun t => β ^ t * Real.log ((1 - β * α) * A *
          ((fun s => (fun x => β * α * A * x ^ α)^[s] (k 0)) t) ^ α))
        (bmE A α β + bmF α β * Real.log (k 0)) := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := by nlinarith
  have hbound : ∀ T, ∑ t ∈ Finset.range T, β ^ t * Real.log (c t) ≤ bmv A α β T (k 0) := by
    intro T
    have hy0 : 0 < A * k 0 ^ α := mul_pos hA (Real.rpow_pos_of_pos (hk 0) α)
    have h := bm_pathwise_bound hA hα0.le hβ0.le T (fun t => A * k t ^ α) (fun t => k (t + 1))
      (fun _ => 0) hy0 (fun t => hk (t + 1)) (fun t => by linarith [hkc t, hc t])
      (fun t => by simp)
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at h
    have e : ∀ t, A * k t ^ α - k (t + 1) = c t := fun t => by linarith [hkc t]
    simp only [e] at h
    exact h
  have hlim := bm_value_limit hA hα0 hα1 hβ0 hβ1 (hk 0)
  refine ⟨hbound, fun ε hε => ?_, fun L hL => ?_, ?_⟩
  · filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with T hT
    exact (hbound T).trans hT.le
  · exact le_of_tendsto_of_tendsto' hL.tendsto_sum_nat hlim hbound
  · -- the policy plan
    set kp : ℕ → ℝ := fun s => (fun x => β * α * A * x ^ α)^[s] (k 0) with hkp
    have hkp_succ : ∀ t, kp (t + 1) = β * α * A * kp t ^ α := fun t => by
      simp only [hkp]; rw [Function.iterate_succ_apply']
    have hkp_pos : ∀ t, 0 < kp t := fun t => by
      induction t with
      | zero => simpa [hkp] using hk 0
      | succ t ih => rw [hkp_succ]; have := Real.rpow_pos_of_pos ih α; positivity
    have hn : ∀ t, Real.log (kp (t + 1)) = Real.log (β * α * A) + α * Real.log (kp t) :=
      fun t => by
        rw [hkp_succ, Real.log_mul (by positivity) (Real.rpow_pos_of_pos (hkp_pos t) α).ne',
          Real.log_rpow (hkp_pos t)]
    have hs := bm_hasSum_linrec (n := fun t => Real.log (kp t)) hα0.le hα1 hβ0.le hβ1 hn
    have hs1 := (hasSum_geometric_of_lt_one hβ0.le hβ1).mul_right
      (Real.log ((1 - β * α) * A))
    have h := hs1.add (hs.mul_left α)
    have h1q : 0 < 1 - α * β := by linarith
    have h1q' : 0 < 1 - β * α := by linarith
    convert h using 1
    · funext t
      have hp := Real.rpow_pos_of_pos (hkp_pos t) α
      rw [Real.log_mul (by positivity) hp.ne', Real.log_rpow (hkp_pos t)]
      ring
    · have hk0 : kp 0 = k 0 := rfl
      rw [hk0, bmE, bmF, Real.log_mul (by positivity) hA.ne', Real.log_mul hA.ne' h1q.ne',
        Real.log_mul (mul_pos hA hβ0).ne' hα0.ne', Real.log_mul hA.ne' hβ0.ne',
        Real.log_mul (mul_pos hβ0 hα0).ne' hA.ne', Real.log_mul hβ0.ne' hα0.ne',
        show (1 : ℝ) - β * α = 1 - α * β by ring]
      have h1β : (1 : ℝ) - β ≠ 0 := by linarith
      field_simp
      ring

/-- LS, (3.1.17), p. 111, in the Brock–Mirman example (§3.1.2): **an instance of the Euler
equation.** With `u = ln`, `f(k) = Ak^α`, `v = E + F ln k` and the policy `k̃ = βαAk^α`, the
hypotheses of `eq_3_1_17` hold at every `k > 0`, so
`1/(Ak^α − k̃) = β · 1/(Ak̃^α − k̂) · αAk̃^{α−1}` with `k̂ = βαAk̃^α`. -/
theorem eq_3_1_17_brock_mirman {A α β k : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hk : 0 < k) :
    (A * k ^ α - β * α * A * k ^ α)⁻¹ =
      β * (A * (β * α * A * k ^ α) ^ α - β * α * A * (β * α * A * k ^ α) ^ α)⁻¹ *
        (A * (α * (β * α * A * k ^ α) ^ (α - 1))) := by
  set kt := β * α * A * k ^ α with hkt
  set kh := β * α * A * kt ^ α with hkh
  set v : ℝ → ℝ := fun x => bmE A α β + bmF α β * Real.log x with hvdef
  have hq1 : β * α < 1 := by nlinarith
  have hkp : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  have hktp : 0 < kt := by positivity
  have hktp' : 0 < kt ^ α := Real.rpow_pos_of_pos hktp α
  have hkhp : 0 < kh := by positivity
  have hkt_lt : kt < A * k ^ α := by
    rw [hkt]; nlinarith [mul_pos hA hkp]
  have hkh_lt : kh < A * kt ^ α := by
    rw [hkh]; nlinarith [mul_pos hA hktp']
  have hfd : HasDerivAt (fun x : ℝ => A * x ^ α) (A * (α * kt ^ (α - 1))) kt :=
    (Real.hasDerivAt_rpow_const (Or.inl hktp.ne')).const_mul A
  have hdv : HasDerivAt v (bmF α β * kt⁻¹) kt :=
    ((Real.hasDerivAt_log hktp.ne').const_mul (bmF α β)).const_add (bmE A α β)
  have hu1 : HasDerivAt Real.log (A * k ^ α - kt)⁻¹ (A * k ^ α - kt) :=
    Real.hasDerivAt_log (by linarith)
  have hu2 : HasDerivAt Real.log (A * kt ^ α - kh)⁻¹ (A * kt ^ α - kh) :=
    Real.hasDerivAt_log (by linarith)
  obtain ⟨hb1, hb2⟩ := eq_3_1_12_bellman hA hα0 hα1 hβ0 hβ1 hk
  obtain ⟨-, hc2⟩ := eq_3_1_12_bellman hA hα0 hα1 hβ0 hβ1 hktp
  have hmax : IsLocalMax (fun k' => Real.log ((fun x : ℝ => A * x ^ α) k - k') + β * v k') kt := by
    filter_upwards [Ioo_mem_nhds hktp hkt_lt] with k' hk'
    have h1 := hb1 k' hk'
    simp only [hvdef]
    rw [← hkt] at hb2
    linarith
  have hle : ∀ᶠ k' in 𝓝 kt, Real.log ((fun x : ℝ => A * x ^ α) k' - kh) + β * v kh ≤ v k' := by
    have hcont : ContinuousAt (fun x : ℝ => A * x ^ α) kt := hfd.continuousAt
    filter_upwards [Ioi_mem_nhds hktp, hcont.eventually (lt_mem_nhds hkh_lt)] with k' hk' hk''
    exact (eq_3_1_12_bellman hA hα0 hα1 hβ0 hβ1 hk').1 kh ⟨hkhp, hk''⟩
  have heq : v kt = Real.log ((fun x : ℝ => A * x ^ α) kt - kh) + β * v kh := by
    simp only [hvdef]; rw [← hkh] at hc2; linarith
  exact eq_3_1_17 (u' := fun c => c⁻¹) (f := fun x => A * x ^ α)
    (f' := fun x => A * (α * x ^ (α - 1))) hu1 hu2 hfd hdv
    hmax hle heq

end LS.DynamicProgramming
