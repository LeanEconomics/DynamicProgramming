/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Complex numbers

HM, §12.2, pp. 727–729. A complex number `c = α + iβ`, its modulus `r = √(α² + β²)`, its
conjugate, sums and products, polar coordinates `c = r(cos θ + i sin θ)`, De Moivre's formula
(12.1) and the limit (12.2).

* `cn_modulus`: `|c| = √(α² + β²)`; `cn_polar`: every `c` is `|c|(cos θ + i sin θ)` with
  `θ = arg c`.
* `cn_add`, `cn_mul`, `cn_conj`: the component formulas for `c₁ + c₂`, `c₁c₂` and `c̄`.
* `cn_polar_mul`: `c₁c₂ = r₁r₂[cos(θ₁ + θ₂) + i sin(θ₁ + θ₂)]` (footnote 1).
* `eq_12_1`: De Moivre, `cᵗ = rᵗ[cos(tθ) + i sin(tθ)]`.
* `eq_12_2`: `|cᵗ| = rᵗ → 0` for `r ∈ (0, 1)`; `cn_pow_tendsto_zero_iff`: `cᵗ → 0` iff `c` lies
  inside the unit circle, the claim of the paragraph after (12.2).
-/

namespace HM.LinearAlgebra

open Complex Filter Topology

/-- HM, p. 728: the modulus of `c = α + iβ` is `r = √(α² + β²)`. -/
theorem cn_modulus (α β : ℝ) : ‖(α : ℂ) + β * I‖ = Real.sqrt (α ^ 2 + β ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp

/-- HM, p. 727, Figure 12.1: polar coordinates, `c = r(cos θ + i sin θ)` with `r = |c|` and
`θ = arg c`. -/
theorem cn_polar (c : ℂ) : c = ‖c‖ * (cos (arg c) + sin (arg c) * I) :=
  (norm_mul_cos_add_sin_mul_I c).symm

/-- HM, p. 728: `c₁ + c₂ = α₁ + α₂ + i(β₁ + β₂)`. -/
theorem cn_add (α₁ β₁ α₂ β₂ : ℝ) :
    ((α₁ : ℂ) + β₁ * I) + ((α₂ : ℂ) + β₂ * I) = ((α₁ + α₂ : ℝ) : ℂ) + ((β₁ + β₂ : ℝ) : ℂ) * I := by
  push_cast; ring

/-- HM, p. 728: `c₁c₂ = (α₁α₂ − β₁β₂) + i(α₁β₂ + α₂β₁)`. -/
theorem cn_mul (α₁ β₁ α₂ β₂ : ℝ) :
    ((α₁ : ℂ) + β₁ * I) * ((α₂ : ℂ) + β₂ * I) =
      ((α₁ * α₂ - β₁ * β₂ : ℝ) : ℂ) + ((α₁ * β₂ + α₂ * β₁ : ℝ) : ℂ) * I := by
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- HM, p. 728: the conjugate of `α + iβ` is `α − iβ`. -/
theorem cn_conj (α β : ℝ) : (starRingEnd ℂ) ((α : ℂ) + β * I) = (α : ℂ) - β * I := by
  simp [map_add, map_mul, conj_ofReal, conj_I]
  ring

/-- HM, p. 728 and footnote 1: in polar coordinates,
`c₁c₂ = r₁r₂[cos(θ₁ + θ₂) + i sin(θ₁ + θ₂)]`. -/
theorem cn_polar_mul (r₁ r₂ θ₁ θ₂ : ℝ) :
    ((r₁ : ℂ) * (cos θ₁ + sin θ₁ * I)) * ((r₂ : ℂ) * (cos θ₂ + sin θ₂ * I)) =
      (r₁ * r₂ : ℂ) * (cos ((θ₁ + θ₂ : ℝ) : ℂ) + sin ((θ₁ + θ₂ : ℝ) : ℂ) * I) := by
  push_cast
  rw [cos_add, sin_add]
  ring_nf
  rw [I_sq]
  ring

/-- **(12.1)** (HM, p. 728), De Moivre: `cᵗ = rᵗ[cos(tθ) + i sin(tθ)]` for every `t ∈ ℕ`. -/
theorem eq_12_1 (r θ : ℝ) (t : ℕ) :
    ((r : ℂ) * (cos θ + sin θ * I)) ^ t = (r : ℂ) ^ t * (cos (t * θ) + sin (t * θ) * I) := by
  rw [mul_pow, cos_add_sin_mul_I_pow]

/-- HM, p. 728: `|cᵗ| = rᵗ` for `c = r(cos θ + i sin θ)` with `r ≥ 0`. -/
theorem cn_norm_pow (r θ : ℝ) (hr : 0 ≤ r) (t : ℕ) :
    ‖((r : ℂ) * (cos θ + sin θ * I)) ^ t‖ = r ^ t := by
  rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
  have h1 : ‖cos (θ : ℂ) + sin θ * I‖ = 1 := by
    rw [← ofReal_cos, ← ofReal_sin, cn_modulus, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  rw [h1, mul_one]

/-- **(12.2)** (HM, p. 729): for `r ∈ (0, 1)`, `lim |cᵗ| = lim rᵗ = 0`. -/
theorem eq_12_2 (r θ : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun t : ℕ => ‖((r : ℂ) * (cos θ + sin θ * I)) ^ t‖) atTop (𝓝 0) := by
  simp only [cn_norm_pow r θ hr0.le]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1

/-- HM, p. 729: the sequence `cᵗ` converges to the origin exactly when `c` lies inside the unit
circle, `|c| < 1`. -/
theorem cn_pow_tendsto_zero_iff (c : ℂ) :
    Tendsto (fun t : ℕ => c ^ t) atTop (𝓝 0) ↔ ‖c‖ < 1 :=
  tendsto_pow_atTop_nhds_zero_iff_norm_lt_one

end HM.LinearAlgebra
