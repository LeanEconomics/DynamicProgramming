/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMBasicModels.AnalyticSolutions
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The stochastic Ramsey model

HM, §1.4, pp. 25–31. Expectations are over a finite set of next-period shocks `z_j` with
probabilities `p_j` (a row of the Markov transition matrix, p. 29).

* **Example 1.4.1** (`example_1_4_1`): the derivative of two-period expected utility with
  respect to `K₁`, and the first-order condition `u′(C₀) = βE₀[u′(C₁)Z₁f′(K₁)]`.
* **(1.25)–(1.27)** (`eq_1_27`): with `C_t > 0`, `K_{t+1} > 0` (so `µ_t = ω_{t+1} = 0`) and
  `λ = u′(C)` at `t` and in every state at `t + 1`, the first-order conditions give the
  stochastic Euler equation (1.27).
* **Stochastic dynamic programming** (§1.4.3, Problem 1.5): the envelope condition
  `v_K(K, z_i) = u′(C)(z_i f′(K) + 1 − δ)` (`sto_envelope`) and, with the first-order condition of
  the Bellman equation, the stochastic Euler equation (1.27) (`sto_euler_from_dp`).
* **Example 1.4.2** (`example_1_4_2`): with `u = ln`, `f(K) = K^α`, `δ = 1` and
  `K_{t+1} = AZ_tK_t^α`, the term inside the expectation of (1.27) equals `αβ/A` in every state;
  so (1.27) holds for every shock distribution iff `A = αβ` (`example_1_4_2_iff`).
* **The distribution of capital** (p. 31): for a fixed `Z` capital converges to
  `K(Z) = (αβZ)^{1/(1−α)}` (`sto_fixed_Z_converges`); `ln K` is linear in `ln Z`, so a stationary
  mean of `ln K` equals `(ln αβ + E ln Z)/(1 − α)` (`sto_mean_log_capital`), which lies strictly
  below `ln K*` whenever `Z` is nondegenerate with mean `1` (`sto_mean_log_capital_lt`): the
  distribution of capital is not centred at `K*`.

The transversality condition (1.28) and its necessity (Kamihigashi 2005) are cited by the book
and not formalised here (the deterministic case is `eq_1_14_necessary`).
-/

namespace HM.BasicModels

open Filter Topology

/-- HM, Example 1.4.1, p. 25: **the two-period stochastic farmer.** The derivative with respect
to `K₁` of `u(f(K₀) − K₁) + β(πu(Z f(K₁)) + (1 − π)u(Z̄ f(K₁)))` is
`−u′(C₀) + β(u′(Zf(K₁))Zf′(K₁)π + u′(Z̄f(K₁))Z̄f′(K₁)(1 − π))`; it vanishes iff
`u′(C₀) = βE₀[u′(C₁)Z₁f′(K₁)]`. -/
theorem example_1_4_1 {u u' f : ℝ → ℝ} {β π Z Zbar K0 K1 f'K1 : ℝ}
    (hu0 : HasDerivAt u (u' (f K0 - K1)) (f K0 - K1))
    (hu1 : HasDerivAt u (u' (Z * f K1)) (Z * f K1))
    (hu2 : HasDerivAt u (u' (Zbar * f K1)) (Zbar * f K1)) (hf : HasDerivAt f f'K1 K1) :
    HasDerivAt (fun k => u (f K0 - k) + β * (π * u (Z * f k) + (1 - π) * u (Zbar * f k)))
      (-u' (f K0 - K1) + β * (u' (Z * f K1) * Z * f'K1 * π +
        u' (Zbar * f K1) * Zbar * f'K1 * (1 - π))) K1 ∧
    (-u' (f K0 - K1) + β * (u' (Z * f K1) * Z * f'K1 * π +
        u' (Zbar * f K1) * Zbar * f'K1 * (1 - π)) = 0 ↔
      u' (f K0 - K1) = β * (u' (Z * f K1) * Z * f'K1 * π +
        u' (Zbar * f K1) * Zbar * f'K1 * (1 - π))) := by
  refine ⟨?_, by constructor <;> intro h <;> linarith⟩
  have h0 : HasDerivAt (fun k => u (f K0 - k)) (u' (f K0 - K1) * (-1)) K1 :=
    hu0.comp K1 (by simpa using (hasDerivAt_id K1).const_sub (f K0))
  have h1 : HasDerivAt (fun k => u (Z * f k)) (u' (Z * f K1) * (Z * f'K1)) K1 :=
    hu1.comp K1 (hf.const_mul Z)
  have h2 : HasDerivAt (fun k => u (Zbar * f k)) (u' (Zbar * f K1) * (Zbar * f'K1)) K1 :=
    hu2.comp K1 (hf.const_mul Zbar)
  convert h0.add (((h1.const_mul π).add (h2.const_mul (1 - π))).const_mul β) using 1
  ring

/-- HM, (1.25)–(1.27), pp. 27–28: **the stochastic Euler equation.** Let next period's shock
take values `z j` with probabilities `p j`. If `C_t > 0`, `K_{t+1} > 0`, `u′ > 0`, the
multipliers satisfy (1.26a) `u′(C_t) = λ_t − µ_t`, (1.26b)
`λ_t = β∑_j p_j λ_{t+1,j}(1 − δ + z_j f′(K_{t+1})) + ω_{t+1}`, (1.25c)–(1.25e), and next period
`λ_{t+1,j} = u′(C_{t+1,j})` with `C_{t+1,j} = z_j f(K_{t+1}) + (1 − δ)K_{t+1} − K_{t+2,j}`, then
(1.27) holds:
`1 = β∑_j p_j u′(C_{t+1,j})/u′(C_t) · (1 − δ + z_j f′(K_{t+1}))`, where
`C_t = Z_t f(K_t) + (1 − δ)K_t − K_{t+1}`. -/
theorem eq_1_27 {ι : Type*} [Fintype ι] {u' f : ℝ → ℝ} {β δ Zt Kt Kt1 Ct lamt μt ωt1 f'K : ℝ}
    {p z lam1 Kt2 : ι → ℝ} (hC : 0 < Ct) (hK : 0 < Kt1) (hu' : 0 < u' Ct)
    (h26a : u' Ct = lamt - μt)
    (h26b : lamt = β * ∑ j, p j * (lam1 j * (1 - δ + z j * f'K)) + ωt1)
    (h25c : 0 = lamt * (Zt * f Kt + (1 - δ) * Kt - Ct - Kt1)) (h25d : 0 = μt * Ct)
    (h25e : 0 = ωt1 * Kt1)
    (hlam1 : ∀ j, lam1 j = u' (z j * f Kt1 + (1 - δ) * Kt1 - Kt2 j)) :
    Ct = Zt * f Kt + (1 - δ) * Kt - Kt1 ∧
      1 = β * ∑ j, p j * (u' (z j * f Kt1 + (1 - δ) * Kt1 - Kt2 j) /
        u' (Zt * f Kt + (1 - δ) * Kt - Kt1) * (1 - δ + z j * f'K)) := by
  have hμ : μt = 0 := by
    rcases mul_eq_zero.1 h25d.symm with h | h
    · exact h
    · exact absurd h hC.ne'
  have hω : ωt1 = 0 := by
    rcases mul_eq_zero.1 h25e.symm with h | h
    · exact h
    · exact absurd h hK.ne'
  have hlam : lamt = u' Ct := by rw [h26a, hμ, sub_zero]
  have hbind : Ct = Zt * f Kt + (1 - δ) * Kt - Kt1 := by
    rcases mul_eq_zero.1 h25c.symm with h | h
    · exact absurd h (by rw [hlam]; exact hu'.ne')
    · linarith
  refine ⟨hbind, ?_⟩
  rw [← hbind]
  rw [hω, add_zero, hlam] at h26b
  have : ∑ j, p j * (u' (z j * f Kt1 + (1 - δ) * Kt1 - Kt2 j) / u' Ct * (1 - δ + z j * f'K)) =
      (∑ j, p j * (lam1 j * (1 - δ + z j * f'K))) / u' Ct := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [hlam1]; ring
  rw [this, mul_div_assoc', eq_div_iff hu'.ne', one_mul]
  exact h26b

/-- HM, §1.4.3, p. 29 (and Problem 1.5): **the stochastic envelope condition.** For a Markov
chain with states `z_i` and transition probabilities `P i j`, suppose the Bellman equation holds
as an identity near `K`:
`v_i(x) = u(z_i f(x) + (1 − δ)x − h_i(x)) + β∑_j P_{ij} v_j(h_i(x))`, all functions are
differentiable, and the first-order condition `u′(C) = β∑_j P_{ij} v_j′(h_i(K))` holds. Then
`v_i′(K) = u′(C)(z_i f′(K) + 1 − δ)`. -/
theorem sto_envelope {ι : Type*} [Fintype ι] {u f h vi : ℝ → ℝ} {v : ι → ℝ → ℝ} {P : ι → ℝ}
    {zi β δ K u'C f'K h'K v'K : ℝ} {v'h : ι → ℝ}
    (hid : ∀ᶠ x in 𝓝 K, vi x = u (zi * f x + (1 - δ) * x - h x) + β * ∑ j, P j * v j (h x))
    (hv : HasDerivAt vi v'K K) (hu : HasDerivAt u u'C (zi * f K + (1 - δ) * K - h K))
    (hf : HasDerivAt f f'K K) (hh : HasDerivAt h h'K K) (hvj : ∀ j, HasDerivAt (v j) (v'h j) (h K))
    (hfoc : u'C = β * ∑ j, P j * v'h j) : v'K = u'C * (zi * f'K + 1 - δ) := by
  have hC : HasDerivAt (fun x => zi * f x + (1 - δ) * x - h x) (zi * f'K + (1 - δ) * 1 - h'K) K :=
    ((hf.const_mul zi).add ((hasDerivAt_id K).const_mul (1 - δ))).sub hh
  have hS : HasDerivAt (fun x => ∑ j, P j * v j (h x)) (∑ j, P j * (v'h j * h'K)) K :=
    HasDerivAt.fun_sum fun j _ => ((hvj j).comp K hh).const_mul (P j)
  have hR := (hu.comp K hC).add (hS.const_mul β)
  have := hv.unique (hR.congr_of_eventuallyEq hid)
  rw [this]
  have e : ∑ j, P j * (v'h j * h'K) = (∑ j, P j * v'h j) * h'K := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, hfoc]
  ring

/-- HM, §1.4.3, p. 29, and Problem 1.5: **the stochastic Euler equation from dynamic
programming.** If the first-order condition of the Bellman equation holds in state `i`,
`u′(C_t) = β∑_j P_{ij} v_j′(K′)`, and the envelope condition holds in every state `j` at `K′`,
`v_j′(K′) = u′(C_{t+1,j})(z_j f′(K′) + 1 − δ)`, then (1.27):
`1 = β∑_j P_{ij} u′(C_{t+1,j})/u′(C_t) · (1 − δ + z_j f′(K′))`. -/
theorem sto_euler_from_dp {ι : Type*} [Fintype ι] {β δ u'Ct f'K : ℝ} {P z u'C1 v' : ι → ℝ}
    (hpos : 0 < u'Ct) (hfoc : u'Ct = β * ∑ j, P j * v' j)
    (henv : ∀ j, v' j = u'C1 j * (z j * f'K + 1 - δ)) :
    1 = β * ∑ j, P j * (u'C1 j / u'Ct * (1 - δ + z j * f'K)) := by
  have e : ∑ j, P j * (u'C1 j / u'Ct * (1 - δ + z j * f'K)) = (∑ j, P j * v' j) / u'Ct := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [henv]; ring
  rw [e, mul_div_assoc', ← hfoc, div_self hpos.ne']

/-- HM, Example 1.4.2, pp. 29–30: with `u = ln`, `f(K) = K^α`, `δ = 1` and the guess
`K_{t+1} = AZ_tK_t^α` (`0 < A < 1`), consumption is `C_t = (1 − A)Z_tK_t^α`, and for every
realisation `Z_{t+1} > 0` the term inside the expectation of (1.27) is
`β (C_t/C_{t+1}) αZ_{t+1}K_{t+1}^{α−1} = αβ/A`. -/
theorem example_1_4_2 {α β A Zt Zt1 Kt : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (hZt : 0 < Zt)
    (hZt1 : 0 < Zt1) (hKt : 0 < Kt) :
    Zt * Kt ^ α - A * Zt * Kt ^ α = (1 - A) * Zt * Kt ^ α ∧
      β * ((1 - A) * Zt * Kt ^ α / ((1 - A) * Zt1 * (A * Zt * Kt ^ α) ^ α)) *
        (α * Zt1 * (A * Zt * Kt ^ α) ^ (α - 1)) = α * β / A := by
  refine ⟨by ring, ?_⟩
  have hK1 : 0 < A * Zt * Kt ^ α := by positivity
  have h1A : (1 : ℝ) - A ≠ 0 := by linarith
  rw [Real.rpow_sub_one hK1.ne']
  have : (A * Zt * Kt ^ α) ^ α ≠ 0 := (Real.rpow_pos_of_pos hK1 _).ne'
  field_simp

/-- HM, Example 1.4.2, p. 30: **the stochastic Euler equation (1.27) holds for every shock
distribution iff `A = αβ`.** For probabilities `p_j ≥ 0` summing to one over realisations
`z_j > 0`, `β∑_j p_j (C_t/C_{t+1,j}) αz_jK_{t+1}^{α−1} = 1` iff `A = αβ`. -/
theorem example_1_4_2_iff {ι : Type*} [Fintype ι] {α β A Zt Kt : ℝ} {p z : ι → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA0 : 0 < A) (hA1 : A < 1) (hZt : 0 < Zt) (hKt : 0 < Kt)
    (hz : ∀ j, 0 < z j) (hp : ∑ j, p j = 1) :
    β * ∑ j, p j * ((1 - A) * Zt * Kt ^ α / ((1 - A) * z j * (A * Zt * Kt ^ α) ^ α) *
        (α * z j * (A * Zt * Kt ^ α) ^ (α - 1))) = 1 ↔ A = α * β := by
  have h : ∀ j, (1 - A) * Zt * Kt ^ α / ((1 - A) * z j * (A * Zt * Kt ^ α) ^ α) *
      (α * z j * (A * Zt * Kt ^ α) ^ (α - 1)) = α / A := fun j => by
    have := (example_1_4_2 (β := 1) (α := α) hA0 hA1 hZt (hz j) hKt).2
    rw [one_mul, mul_one] at this
    exact this
  simp only [h, ← Finset.sum_mul, hp, one_mul]
  constructor
  · intro h1
    field_simp at h1
    linarith
  · intro h1
    rw [h1]
    field_simp

/-- HM, p. 31: **for a fixed shock `Z > 0`, capital converges to `K(Z) = (αβZ)^{1/(1−α)}`**
under `K_{t+1} = αβZK_t^α`. -/
theorem sto_fixed_Z_converges {α β Z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hZ : 0 < Z)
    {K : ℕ → ℝ} (hK0 : 0 < K 0) (hK : ∀ t, K (t + 1) = α * β * Z * K t ^ α) :
    Tendsto K atTop (𝓝 ((α * β * Z) ^ (1 / (1 - α)))) := by
  have h := (fig_1_4_converges hα0 hα1 (mul_pos hβ0 hZ) hK0
    (fun t => by rw [hK]; ring)).2
  simpa only [mul_assoc] using h

/-- HM, p. 31: **the mean of log capital.** Under `K_{t+1} = αβZ_tK_t^α`,
`ln K_{t+1} = ln(αβ) + ln Z_t + α ln K_t`; hence if `ln K` has a stationary mean `m` and `ln Z`
has mean `µ` (so `m = ln(αβ) + µ + αm`), then `m = (ln(αβ) + µ)/(1 − α)`. -/
theorem sto_mean_log_capital {α β Zt Kt m μ : ℝ} (hα1 : α < 1) (hq : 0 < α * β) (hZt : 0 < Zt)
    (hKt : 0 < Kt) (hm : m = Real.log (α * β) + μ + α * m) :
    Real.log (α * β * Zt * Kt ^ α) = Real.log (α * β) + Real.log Zt + α * Real.log Kt ∧
      m = (Real.log (α * β) + μ) / (1 - α) := by
  refine ⟨?_, ?_⟩
  · rw [Real.log_mul (mul_pos hq hZt).ne' (Real.rpow_pos_of_pos hKt _).ne',
      Real.log_mul hq.ne' hZt.ne', Real.log_rpow hKt]
  · rw [eq_div_iff (by linarith)]; linarith

/-- HM, p. 31: **the distribution of capital is not centred at `K*`.** If `Z` takes two
distinct positive values with probabilities `π ∈ (0, 1)` and `1 − π` and mean `1`, then
`E ln Z < 0`, so the stationary mean of `ln K`, `(ln αβ + E ln Z)/(1 − α)`, is strictly below
`ln K* = ln(αβ)/(1 − α)`. -/
theorem sto_mean_log_capital_lt {α β π z₁ z₂ : ℝ} (hα1 : α < 1) (h : 0 < α * β) (hπ0 : 0 < π)
    (hπ1 : π < 1) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hne : z₁ ≠ z₂)
    (hmean : π * z₁ + (1 - π) * z₂ = 1) :
    (Real.log (α * β) + (π * Real.log z₁ + (1 - π) * Real.log z₂)) / (1 - α) <
      Real.log ((α * β) ^ (1 / (1 - α))) := by
  have hj := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 hz₁) (Set.mem_Ioi.2 hz₂) hne hπ0
    (by linarith : 0 < 1 - π) (by ring)
  simp only [smul_eq_mul, hmean, Real.log_one] at hj
  have h1α : (1 : ℝ) - α ≠ 0 := by linarith
  rw [Real.log_rpow h, div_lt_iff₀ (by linarith)]
  have e : 1 / (1 - α) * Real.log (α * β) * (1 - α) = Real.log (α * β) := by field_simp
  rw [e]
  linarith

end HM.BasicModels
