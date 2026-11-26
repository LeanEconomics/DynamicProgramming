/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import AKMMFrictionalLaborMarkets.Lake

/-!
# A lake model (LS §6.4, pp. 171–172)

With separation rate `α` and job-finding rate `1 − F(w̄)` (here `f = F(w̄)`), the unemployment rate
obeys `U_{t+1} = α(1 − U_t) + F(w̄)U_t`. This is AKMM's lake model `lakeNext` with
`λ = 1 − F(w̄)` and `σ = α` (`lake_next_eq`).

* (6.4.1): the stationary rate is `U = α/(α + 1 − F(w̄))` (`eq_6_4_1`), the ratio of the mean
  unemployment duration `[1 − F(w̄)]⁻¹` to the sum of the mean durations of unemployment and
  employment `α⁻¹` (`eq_6_4_1_duration`).
* From any `U₀`, `U_t → U` (`lake_tendsto_U`), by AKMM's `lake_tendsto`.
-/

namespace LS.SearchUnemployment

open Filter Topology

/-- LS, p. 171: the law of motion `U_{t+1} = α(1 − U_t) + F(w̄)U_t`. -/
def lakeU (α f U : ℝ) : ℝ := α * (1 - U) + f * U

/-- LS, p. 171: `U_{t+1}` is AKMM's lake map with `λ = 1 − F(w̄)` and `σ = α`. -/
theorem lake_next_eq (α f U : ℝ) :
    lakeU α f U = AKMM.FrictionalLaborMarkets.lakeNext (1 - f) α U := by
  rw [lakeU, AKMM.FrictionalLaborMarkets.lakeNext]
  ring

/-- **(6.4.1)** (LS, p. 171): if `α + 1 − F(w̄) > 0`, the unique stationary unemployment rate is
`U = α/(α + 1 − F(w̄))`. -/
theorem eq_6_4_1 {α f : ℝ} (h : 0 < α + 1 - f) (U : ℝ) :
    lakeU α f U = U ↔ U = α / (α + 1 - f) := by
  rw [lake_next_eq, AKMM.FrictionalLaborMarkets.eq_20_2 (by linarith)]
  constructor <;> intro hU <;> rw [hU] <;> congr 1 <;> ring

/-- **(6.4.1)** (LS, p. 171), duration form: with `0 < α` and `F(w̄) < 1`,
`U = [1 − F(w̄)]⁻¹/([1 − F(w̄)]⁻¹ + α⁻¹)`. -/
theorem eq_6_4_1_duration {α f : ℝ} (hα : 0 < α) (hf : f < 1) :
    α / (α + 1 - f) = (1 - f)⁻¹ / ((1 - f)⁻¹ + α⁻¹) := by
  have h1 : 1 - f ≠ 0 := (sub_pos.2 hf).ne'
  have h2 : α + 1 - f ≠ 0 := (by linarith : 0 < α + 1 - f).ne'
  have h3 : (1 - f)⁻¹ + α⁻¹ ≠ 0 := (add_pos (inv_pos.2 (sub_pos.2 hf)) (inv_pos.2 hα)).ne'
  rw [div_eq_div_iff h2 h3]
  field_simp
  ring

/-- LS, p. 171: for `0 < α < 1` and `0 < F(w̄) < 1`, the unemployment rate converges to the
stationary rate (6.4.1) from any initial rate. -/
theorem lake_tendsto_U {α f : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hf0 : 0 < f) (hf1 : f < 1)
    {U : ℕ → ℝ} (hU : ∀ t, U (t + 1) = lakeU α f (U t)) :
    Tendsto U atTop (𝓝 (α / (α + 1 - f))) := by
  have h := AKMM.FrictionalLaborMarkets.lake_tendsto (lam := 1 - f) (σ := α) (by linarith)
    (by linarith) hα0 hα1 (u := U) fun t => by rw [hU t, lake_next_eq]
  have e : α / (1 - f + α) = α / (α + 1 - f) := by congr 1; ring
  rwa [e] at h

end LS.SearchUnemployment
