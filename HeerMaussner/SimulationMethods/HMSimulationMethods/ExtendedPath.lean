/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMSimulationMethods.FiniteHorizon
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The extended path method

HM, §6.2.1–6.2.3, pp. 316–323.

* AR(1) forecasts (p. 317): iterating (6.6) gives `z_{t+s} = ρˢz_t + Σ_{i<s} ρⁱε_{t+s−i}`
  (`ep_ar1_iterate`), and if the innovations are conditionally mean zero given the period-`t`
  information, `E_t z_{t+s} = ρˢz_t` (`ep_ar1_condexp`). The book prints both formulas without
  the factor `z_t` (`ep_printed_forecast_false`); (6.7a) has the same slip in its last factor
  and is stated correctly in `eq_6_7_unique` (module `FiniteHorizon`).
* The VAR(1) (6.8b): `z_{t+s} = Rˢz_t + σ Σ_{i<s} RⁱΩε_{t+s−i}` (`ep_var_iterate`); the
  expected path of Step 2.1 of Algorithm 6.2.1 is `Rˢz_t` for EVERY `σ` and `Ω`
  (`ep_certainty_equivalence`): this is the certainty equivalence of the extended path (p. 319).
* Equation and unknown counts. Algorithm 6.2.1, Step 2.2 (p. 321) has
  `T(n(x) + n(y)) + n(x)` equations (with `x_{t+T} = x̄`) in `Tn(x) + (T + 1)n(y)` unknowns;
  it is square iff `n(x) = n(y)` (`algorithm_6_2_1_count`); imposing `y_{t+T} = ȳ` as well always
  gives more equations than unknowns (`algorithm_6_2_1_more_equations`), as the book says. (6.7a)
  for `s = 0, …, T − 1` with (6.7b) gives `T + 1` equations in the `T` unknowns
  `K_{t+1}, …, K_{t+T}` (`eq_6_7_count`); (6.11) is square, `2T = 2T` (`eq_6_11_count`).
* The reduction (6.10) → (6.11) (p. 322): eliminating `c_t` through the resource constraint
  (6.10c) and `λ_t` through (6.10a), the static condition (6.10b) is (6.11a) and the Euler
  equation (6.10d) (perfect foresight) is (6.11b) (`eq_6_11a_iff`, `eq_6_11b_iff`).
-/

namespace HM.SimulationMethods

open Finset MeasureTheory

/-! ### AR(1) forecasts -/

/-- HM, p. 317, corrected: iterating `z_{n+1} = ρz_n + ε_{n+1}` (6.6) forward `s` periods gives
`z_{t+s} = ρˢz_t + Σ_{i=0}^{s−1} ρⁱε_{t+s−i}`. -/
theorem ep_ar1_iterate {ρ : ℝ} {z ε : ℕ → ℝ} (hz : ∀ n, z (n + 1) = ρ * z n + ε (n + 1))
    (t s : ℕ) : z (t + s) = ρ ^ s * z t + ∑ i ∈ range s, ρ ^ i * ε (t + s - i) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← add_assoc, hz, ih, sum_range_succ', pow_succ]
    simp only [pow_zero, one_mul, Nat.sub_zero]
    have : ∀ i ∈ range s, ρ ^ (i + 1) * ε (t + s + 1 - (i + 1)) = ρ * (ρ ^ i * ε (t + s - i)) :=
      fun i _ => by rw [show t + s + 1 - (i + 1) = t + s - i by omega, pow_succ]; ring
    rw [sum_congr rfl this, ← mul_sum]
    ring

/-- **HM, p. 317, corrected**: `E_t z_{t+s} = ρˢz_t`. Let `z_t` be `𝓕_t`-measurable and
integrable, `z_{n+1} = ρz_n + ε_{n+1}`, and let every future innovation `ε_{t+j}`, `j ≥ 1`, be
integrable with `E[ε_{t+j} | 𝓕_t] = 0` (true for iid mean-zero innovations independent of
`𝓕_t`). Then `E[z_{t+s} | 𝓕_t] = ρˢz_t` almost surely. -/
theorem ep_ar1_condexp {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {ρ : ℝ} {z ε : ℕ → Ω → ℝ}
    (hz : ∀ n, z (n + 1) = fun ω => ρ * z n ω + ε (n + 1) ω) {t : ℕ}
    (hzt : StronglyMeasurable[m] (z t)) (hzi : Integrable (z t) μ)
    (hεi : ∀ j, Integrable (ε (t + j + 1)) μ) (hε0 : ∀ j, μ[ε (t + j + 1) | m] =ᵐ[μ] 0)
    (s : ℕ) : μ[z (t + s) | m] =ᵐ[μ] fun ω => ρ ^ s * z t ω := by
  have key : ∀ s, Integrable (z (t + s)) μ ∧ μ[z (t + s) | m] =ᵐ[μ] fun ω => ρ ^ s * z t ω := by
    intro s
    induction s with
    | zero =>
      refine ⟨hzi, ?_⟩
      rw [add_zero, condExp_of_stronglyMeasurable hm hzt hzi]
      exact Filter.Eventually.of_forall fun ω => by simp
    | succ s ih =>
      have hrw : z (t + (s + 1)) = ρ • z (t + s) + ε (t + s + 1) := by
        rw [← add_assoc, hz]; rfl
      refine ⟨by rw [hrw]; exact (ih.1.smul ρ).add (hεi s), ?_⟩
      rw [hrw]
      filter_upwards [condExp_add (ih.1.smul ρ) (hεi s) m, condExp_smul (μ := μ) ρ (z (t + s)) m,
        ih.2, hε0 s] with ω h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul, pow_succ]
      simp only [Pi.zero_apply, add_zero]
      ring
  exact (key s).2

/-- **The forecast formula printed on p. 317 is false**: "`E_t z_{t+s} = ρ_zˢ`". The correct
forecast is `ρ_zˢ z_t` (`ep_ar1_condexp`); they differ for instance at `z_t = 0`, `ρ_z = 1/2`,
`s = 1`. -/
theorem ep_printed_forecast_false : ∃ ρ zt : ℝ, ∃ s : ℕ, ρ ^ s * zt ≠ ρ ^ s :=
  ⟨1 / 2, 0, 1, by norm_num⟩

/-! ### The VAR(1) and certainty equivalence -/

/-- HM, (6.8b), p. 320, and Step 2.1 of Algorithm 6.2.1: iterating
`z_{n+1} = Rz_n + σΩε_{n+1}` gives `z_{t+s} = Rˢz_t + σ Σ_{i<s} RⁱΩε_{t+s−i}`. -/
theorem ep_var_iterate {k : ℕ} {R Ωm : Matrix (Fin k) (Fin k) ℝ} {σ : ℝ}
    {z e : ℕ → Fin k → ℝ} (hz : ∀ n, z (n + 1) = R.mulVec (z n) + σ • Ωm.mulVec (e (n + 1)))
    (t s : ℕ) : z (t + s) = (R ^ s).mulVec (z t) +
      σ • ∑ i ∈ range s, (R ^ i * Ωm).mulVec (e (t + s - i)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← add_assoc, hz, ih, sum_range_succ', pow_succ', Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mulVec_sum]
    simp only [pow_zero, one_mul, Nat.sub_zero, Matrix.mulVec_mulVec, smul_add]
    have : ∀ i ∈ range s, (R ^ (i + 1) * Ωm).mulVec (e (t + s + 1 - (i + 1))) =
        (R * (R ^ i * Ωm)).mulVec (e (t + s - i)) := fun i _ => by
      rw [show t + s + 1 - (i + 1) = t + s - i by omega, pow_succ', Matrix.mul_assoc]
    rw [sum_congr rfl this]
    abel

/-- **Certainty equivalence of the extended path method** (HM, p. 319 and Step 2.1 of
Algorithm 6.2.1, p. 321). Along the path with no future innovations (`ε_{t+j} = 0`, the
unconditional mean), the shocks follow `z_{t+s} = Rˢz_t` whatever the scale `σ` and the loading
`Ω`: the system solved in Step 2.2 depends on the shock process only through `R` and `z_t`. -/
theorem ep_certainty_equivalence {k : ℕ} {R Ωm Ωm' : Matrix (Fin k) (Fin k) ℝ} {σ σ' : ℝ}
    {z z' e : ℕ → Fin k → ℝ}
    (hz : ∀ n, z (n + 1) = R.mulVec (z n) + σ • Ωm.mulVec (e (n + 1)))
    (hz' : ∀ n, z' (n + 1) = R.mulVec (z' n) + σ' • Ωm'.mulVec (e (n + 1)))
    {t : ℕ} (he : ∀ j, e (t + j + 1) = 0) (h0 : z t = z' t) (s : ℕ) :
    z (t + s) = (R ^ s).mulVec (z t) ∧ z' (t + s) = z (t + s) := by
  have hzero : ∀ (W : Matrix (Fin k) (Fin k) ℝ), ∑ i ∈ range s, (R ^ i * W).mulVec
      (e (t + s - i)) = 0 := fun W => sum_eq_zero fun i hi => by
    have hi' := mem_range.mp hi
    rw [show t + s - i = t + (s - i - 1) + 1 by omega, he, Matrix.mulVec_zero]
  have h1 := ep_var_iterate hz t s
  have h2 := ep_var_iterate hz' t s
  rw [hzero, smul_zero, add_zero] at h1 h2
  exact ⟨h1, by rw [h1, h2, h0]⟩

/-! ### Equation counts -/

/-- **HM, Algorithm 6.2.1, Step 2.2** (p. 321), corrected count. The equations
`0 = gᵢ(x_{t+s+1}, y_{t+s+1}, R^{s+1}z_t, x_{t+s}, y_{t+s}, Rˢz_t)`, `s = 0, …, T − 1`, together
with `x_{t+T} = x̄` are `T(n(x) + n(y)) + n(x)` equations; the unknowns `{x_{t+s}}_{s=1}^T` and
`{y_{t+s}}_{s=0}^T` number `Tn(x) + (T + 1)n(y)`. The system is square iff `n(x) = n(y)`. -/
theorem algorithm_6_2_1_count (T nx ny : ℕ) :
    T * (nx + ny) + nx = T * nx + (T + 1) * ny ↔ nx = ny := by
  constructor <;> intro h
  · nlinarith
  · subst h; ring

/-- HM, p. 321: "it is not possible to set `y_{t+T}` equal to `ȳ` in Step 2.2, since this would
yield a system with more equations than unknown variables": with the extra `n(y)` conditions the
system has `n(x) + n(y)` more equations than unknowns (`T(n(x)+n(y)) + n(x) + n(y)` equations,
`Tn(x) + Tn(y)` remaining unknowns). -/
theorem algorithm_6_2_1_more_equations (T nx ny : ℕ) :
    T * (nx + ny) + nx + ny = T * nx + T * ny + (nx + ny) := by ring

/-- **HM, (6.7a)–(6.7b)**, p. 317, count. As printed, (6.7a) for `s = 0, …, T − 1` plus (6.7b)
are `T + 1` equations, while the text says "a system of `T` equations that determines
`{K_{t+s}}_{s=1}^T`"; the last Euler equation (`s = T − 1`) also involves `K_{t+T+1}`. With
(6.7a) for `s = 0, …, T − 2` (as in (6.11b)) the count is `T` equations in `T` unknowns. -/
theorem eq_6_7_count {T : ℕ} (hT : 1 ≤ T) : T + 1 ≠ T ∧ (T - 1) + 1 = T := by omega

/-- HM, (6.11), p. 322: (6.11a) for `s = 0, …, T − 1`, (6.11b) for `s = 0, …, T − 2` and (6.11c)
are `2T` equations in the `2T` unknowns `{L_{t+s}}_{s=0}^{T−1}`, `{k_{t+s}}_{s=1}^T`; the
unreduced system (6.10) for `T = 150` has the `4T = 600` unknowns quoted on p. 322. -/
theorem eq_6_11_count {T : ℕ} (hT : 1 ≤ T) : T + (T - 1) + 1 = T + T ∧ 4 * 150 = 600 := by
  omega

/-! ### The reduction (6.10) → (6.11) -/

/-- HM, (6.10c), p. 322: consumption from the resource constraint,
`c = Zk^αL^{1−α} + (1 − δ)k − ak'`. -/
noncomputable def epCons (α δ a Z k L k' : ℝ) : ℝ :=
  Z * k ^ α * L ^ (1 - α) + (1 - δ) * k - a * k'

/-- **HM, (6.11a)**, p. 322: with `c` given by (6.10c), the static condition (6.10b),
`θc/(1 − L) = (1 − α)Zk^αL^{−α}`, is equivalent to (6.11a),
`0 = Zk^αL^{1−α} + (1 − δ)k − ak' − ((1 − L)/θ)(1 − α)Zk^αL^{−α}` (`L < 1`, `θ ≠ 0`). -/
theorem eq_6_11a_iff {α δ a θ Z k L k' : ℝ} (hL : L < 1) (hθ : θ ≠ 0) :
    θ * epCons α δ a Z k L k' / (1 - L) = (1 - α) * Z * k ^ α * L ^ (-α) ↔
      0 = epCons α δ a Z k L k' - (1 - L) / θ * ((1 - α) * Z * k ^ α * L ^ (-α)) := by
  have h1 : (1 - L) ≠ 0 := by linarith
  rw [div_eq_iff h1]
  constructor <;> intro h
  · have hc : epCons α δ a Z k L k' = (1 - α) * Z * k ^ α * L ^ (-α) * (1 - L) / θ := by
      rw [eq_div_iff hθ]; linarith
    rw [hc]; ring
  · have hc : epCons α δ a Z k L k' = (1 - L) / θ * ((1 - α) * Z * k ^ α * L ^ (-α)) := by
      linarith
    rw [hc]; field_simp

/-- **HM, (6.11b)**, p. 322: with `λ = c^{−η}(1 − L)^{θ(1−η)}` (6.10a) at `t` and `t + 1` and
`c, c'` from (6.10c), the perfect-foresight Euler equation (6.10d),
`λ = βa^{−η}λ'(1 − δ + αZ'k'^{α−1}L'^{1−α})`, is equivalent to (6.11b),
`0 = 1 − βa^{−η}(c'/c)^{−η}((1 − L')/(1 − L))^{θ(1−η)}(1 − δ + αZ'k'^{α−1}L'^{1−α})`
(`c, c' > 0`, `L, L' < 1`). -/
theorem eq_6_11b_iff {β η θ a c c' L L' R : ℝ} (hc : 0 < c) (hc' : 0 < c') (hL : L < 1)
    (hL' : L' < 1) :
    c ^ (-η) * (1 - L) ^ (θ * (1 - η)) =
        β * a ^ (-η) * (c' ^ (-η) * (1 - L') ^ (θ * (1 - η))) * R ↔
      0 = 1 - β * a ^ (-η) * (c' / c) ^ (-η) * ((1 - L') / (1 - L)) ^ (θ * (1 - η)) * R := by
  have h1 : 0 < 1 - L := by linarith
  have h1' : 0 < 1 - L' := by linarith
  have hlam : 0 < c ^ (-η) * (1 - L) ^ (θ * (1 - η)) :=
    mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos h1 _)
  rw [Real.div_rpow hc'.le hc.le, Real.div_rpow h1'.le h1.le]
  have e : β * a ^ (-η) * (c' ^ (-η) / c ^ (-η)) * ((1 - L') ^ (θ * (1 - η)) /
      (1 - L) ^ (θ * (1 - η))) * R = β * a ^ (-η) * (c' ^ (-η) * (1 - L') ^ (θ * (1 - η))) * R /
      (c ^ (-η) * (1 - L) ^ (θ * (1 - η))) := by
    field_simp
  rw [e]
  constructor <;> intro h
  · rw [← h, div_self hlam.ne']; ring
  · have : β * a ^ (-η) * (c' ^ (-η) * (1 - L') ^ (θ * (1 - η))) * R /
        (c ^ (-η) * (1 - L) ^ (θ * (1 - η))) = 1 := by linarith
    rw [div_eq_one_iff_eq hlam.ne'] at this
    exact this.symm

end HM.SimulationMethods
