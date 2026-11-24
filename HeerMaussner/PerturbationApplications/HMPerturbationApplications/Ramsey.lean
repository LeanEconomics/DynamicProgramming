/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.Polynomial

/-!
# The third-order policy function of the Ramsey model (Figure 4.1)

HM, §4.2.4, pp. 166–167. With `Y = K^α`, log utility and full depreciation the policy function
is `K_{t+1} = g(K_t) = αβK_t^α` (1.20), with stationary point `K = (αβ)^{1/(1−α)}`. Its
third-order Taylor polynomial at `K` is
`ĥ(K_t) = K + a₁(K_t − K) + (a₂/2)(K_t − K)² + (a₃/6)(K_t − K)³`.

* `ramsey_fixed`, `ramsey_deriv1`–`ramsey_deriv3`, `ramsey_a1`–`ramsey_a3`: the printed
  coefficients `a₁ = α²βK^{α−1}`, `a₂ = (α − 1)α²βK^{α−2}`, `a₃ = (α − 2)(α − 1)α²βK^{α−3}` are
  the derivatives of `g` at `K`, and `a₁ = α`, `a₂ = α(α − 1)/K`, `a₃ = α(α − 1)(α − 2)/K²`.
* `hhat_strictMono`: `ĥ` is strictly increasing (its derivative has negative discriminant).
* `hhat_sub_self`, `hhat_K2`, `hhat_fixed_iff`: `ĥ(x) − x = (α − 1)(x − K)r((x − K)/K)` with a
  concave quadratic `r`; besides `K` there is exactly one further positive fixed point
  `K₂ > K` (and one negative one).
* `hhat_converges`: from every start in `(0, K₂)` the iterates of `ĥ` converge to `K`;
  `hhat_diverges`: from every start to the right of `K₂` they diverge to `+∞` (the book's
  claims about Figure 4.1, proved for all `α ∈ (0, 1)`, `β > 0`).
-/

namespace HM.PerturbationApplications

open Filter Topology Set

/-- The stationary capital stock `K = (αβ)^{1/(1−α)}` of the Ramsey model with `g(K) = αβK^α`. -/
noncomputable def ramseyK (α β : ℝ) : ℝ := (α * β) ^ (1 / (1 - α))

variable {α β : ℝ}

theorem ramseyK_pos (hα : 0 < α) (hβ : 0 < β) : 0 < ramseyK α β :=
  Real.rpow_pos_of_pos (mul_pos hα hβ) _

/-- `K^{α−1} = 1/(αβ)`. -/
theorem ramseyK_rpow (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    ramseyK α β ^ (α - 1) = (α * β)⁻¹ := by
  unfold ramseyK
  have h1 : (1 : ℝ) - α ≠ 0 := by linarith
  rw [← Real.rpow_mul (mul_pos hα hβ).le, show 1 / (1 - α) * (α - 1) = -1 by
    field_simp; ring, Real.rpow_neg_one]

/-- HM, p. 166: `K = (αβ)^{1/(1−α)}` is the stationary solution, `αβK^α = K`. -/
theorem ramsey_fixed (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    α * β * ramseyK α β ^ α = ramseyK α β := by
  have hK := ramseyK_pos hα hβ
  have h := ramseyK_rpow hα hα1 hβ
  rw [Real.rpow_sub hK, Real.rpow_one] at h
  have hαβ : α * β ≠ 0 := (mul_pos hα hβ).ne'
  field_simp at h
  linarith

/-- The first derivative of `g(x) = αβx^α`: `α²βx^{α−1}`. -/
theorem ramsey_deriv1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => α * β * y ^ α) (α ^ 2 * β * x ^ (α - 1)) x := by
  have := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')).const_mul (α * β)
  convert this using 1
  ring

/-- The second derivative: `(α − 1)α²βx^{α−2}`. -/
theorem ramsey_deriv2 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => α ^ 2 * β * y ^ (α - 1)) ((α - 1) * α ^ 2 * β * x ^ (α - 2)) x := by
  have := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hx.ne')).const_mul (α ^ 2 * β)
  convert this using 1
  rw [show α - 1 - 1 = α - 2 by ring]
  ring

/-- The third derivative: `(α − 2)(α − 1)α²βx^{α−3}`. -/
theorem ramsey_deriv3 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => (α - 1) * α ^ 2 * β * y ^ (α - 2))
      ((α - 2) * (α - 1) * α ^ 2 * β * x ^ (α - 3)) x := by
  have := (Real.hasDerivAt_rpow_const (p := α - 2) (Or.inl hx.ne')).const_mul
    ((α - 1) * α ^ 2 * β)
  convert this using 1
  rw [show α - 2 - 1 = α - 3 by ring]
  ring

/-- HM, p. 166: `a₁ = α²βK^{α−1} = α`. -/
theorem ramsey_a1 (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    α ^ 2 * β * ramseyK α β ^ (α - 1) = α := by
  rw [ramseyK_rpow hα hα1 hβ]
  field_simp

/-- HM, p. 166: `a₂ = (α − 1)α²βK^{α−2} = α(α − 1)/K`. -/
theorem ramsey_a2 (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    (α - 1) * α ^ 2 * β * ramseyK α β ^ (α - 2) = α * (α - 1) / ramseyK α β := by
  have hK := ramseyK_pos hα hβ
  rw [show α - 2 = (α - 1) - 1 by ring, Real.rpow_sub hK, Real.rpow_one,
    ramseyK_rpow hα hα1 hβ]
  field_simp

/-- HM, p. 166: `a₃ = (α − 2)(α − 1)α²βK^{α−3} = α(α − 1)(α − 2)/K²`. -/
theorem ramsey_a3 (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    (α - 2) * (α - 1) * α ^ 2 * β * ramseyK α β ^ (α - 3) =
      α * (α - 1) * (α - 2) / ramseyK α β ^ 2 := by
  have hK := ramseyK_pos hα hβ
  rw [show α - 3 = (α - 1) - 2 by ring, Real.rpow_sub hK, ramseyK_rpow hα hα1 hβ,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- HM, p. 166: the third-order approximate policy function
`ĥ(x) = K + α(x − K) + (a₂/2)(x − K)² + (a₃/6)(x − K)³`, with `a₂ = α(α − 1)/K`,
`a₃ = α(α − 1)(α − 2)/K²`, written in terms of `K` and `α`. -/
noncomputable def hhat (α K x : ℝ) : ℝ :=
  K + α * (x - K) + α * (α - 1) / K / 2 * (x - K) ^ 2 +
    α * (α - 1) * (α - 2) / K ^ 2 / 6 * (x - K) ^ 3

/-- The quadratic `r(u) = 1 + (α/2)u + (α(α − 2)/6)u²` that governs the fixed points. -/
noncomputable def hhatR (α u : ℝ) : ℝ := 1 + α / 2 * u + α * (α - 2) / 6 * u ^ 2

/-- `ĥ(x) − x = (α − 1)(x − K)r((x − K)/K)`. -/
theorem hhat_sub_self {K : ℝ} (hK : 0 < K) (x : ℝ) :
    hhat α K x - x = (α - 1) * (x - K) * hhatR α ((x - K) / K) := by
  unfold hhat hhatR
  field_simp
  ring

/-- The positive root `u₂ = (α/2 + √(α²/4 + 4c))/(2c)`, `c = α(2 − α)/6`, of `r`. -/
noncomputable def hhatU2 (α : ℝ) : ℝ :=
  (α / 2 + Real.sqrt (α ^ 2 / 4 + 4 * (α * (2 - α) / 6))) / (2 * (α * (2 - α) / 6))

theorem hhatU2_pos (hα : 0 < α) (hα1 : α < 1) : 0 < hhatU2 α := by
  unfold hhatU2
  have hc : 0 < α * (2 - α) / 6 := by nlinarith
  positivity

theorem hhatR_U2 (hα : 0 < α) (hα1 : α < 1) : hhatR α (hhatU2 α) = 0 := by
  have hc : 0 < α * (2 - α) / 6 := by nlinarith
  set c := α * (2 - α) / 6 with hcdef
  set s := Real.sqrt (α ^ 2 / 4 + 4 * c) with hs
  have hs2 : s ^ 2 = α ^ 2 / 4 + 4 * c := Real.sq_sqrt (by positivity)
  have hr : hhatR α (hhatU2 α) = 1 + α / 2 * hhatU2 α - c * hhatU2 α ^ 2 := by
    unfold hhatR; rw [hcdef]; ring
  rw [hr]
  unfold hhatU2
  rw [← hcdef, ← hs]
  field_simp
  nlinarith [hs2]

/-- `r(u) > 0` strictly between the roots: on `[−1, u₂)`. -/
theorem hhatR_pos {u : ℝ} (hα : 0 < α) (hα1 : α < 1) (hu1 : -1 ≤ u) (hu2 : u < hhatU2 α) :
    0 < hhatR α u := by
  have h2 := hhatR_U2 hα hα1
  have hU := hhatU2_pos hα hα1
  unfold hhatR at h2 ⊢
  have hm1 : 0 < 1 + α / 2 * (-1) + α * (α - 2) / 6 * (-1) ^ 2 := by nlinarith
  have hcon : α * (α - 2) / 6 < 0 := by nlinarith
  set v := hhatU2 α
  have key : (1 + α / 2 * u + α * (α - 2) / 6 * u ^ 2) * (v + 1) =
      α * (α - 2) / 6 * (u + 1) * (u - v) * (v + 1) +
        (1 + α / 2 * (-1) + α * (α - 2) / 6 * (-1) ^ 2) * (v - u) +
          (1 + α / 2 * v + α * (α - 2) / 6 * v ^ 2) * (u + 1) := by ring
  rw [h2, zero_mul, add_zero] at key
  have t1 : 0 ≤ α * (α - 2) / 6 * (u + 1) * (u - v) * (v + 1) := by
    have : 0 ≤ α * (α - 2) / 6 * (u + 1) * (u - v) :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hcon.le (by linarith))
        (by linarith)
    exact mul_nonneg this (by linarith)
  have t2 : 0 < (1 + α / 2 * (-1) + α * (α - 2) / 6 * (-1) ^ 2) * (v - u) :=
    mul_pos hm1 (by linarith)
  have hpos : 0 < (1 + α / 2 * u + α * (α - 2) / 6 * u ^ 2) * (v + 1) := by linarith
  exact pos_of_mul_pos_left hpos (by linarith)

/-- `r(u) < 0` to the right of `u₂`. -/
theorem hhatR_neg {u : ℝ} (hα : 0 < α) (hα1 : α < 1) (hu : hhatU2 α < u) : hhatR α u < 0 := by
  have h2 := hhatR_U2 hα hα1
  have hU := hhatU2_pos hα hα1
  unfold hhatR at h2 ⊢
  have hcon : α * (α - 2) / 6 < 0 := by nlinarith
  set v := hhatU2 α
  have key : (1 + α / 2 * u + α * (α - 2) / 6 * u ^ 2) * v =
      α * (α - 2) / 6 * u * (u - v) * v + (1 + α / 2 * 0 + α * (α - 2) / 6 * 0 ^ 2) * (v - u) +
        (1 + α / 2 * v + α * (α - 2) / 6 * v ^ 2) * u := by ring
  rw [h2, zero_mul, add_zero] at key
  have t1 : α * (α - 2) / 6 * u * (u - v) * v < 0 := by
    have : α * (α - 2) / 6 * u < 0 := mul_neg_of_neg_of_pos hcon (by linarith)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos this (by linarith)) hU
  have t2 : (1 + α / 2 * 0 + α * (α - 2) / 6 * 0 ^ 2) * (v - u) < 0 := by
    norm_num; linarith
  have hneg : (1 + α / 2 * u + α * (α - 2) / 6 * u ^ 2) * v < 0 := by linarith
  by_contra hc
  push Not at hc
  exact absurd hneg (not_lt.mpr (mul_nonneg hc hU.le))

/-- HM, p. 166: the second fixed point `K₂ = K(1 + u₂) > K` of the cubic `ĥ`. -/
noncomputable def hhatK2 (α K : ℝ) : ℝ := K * (1 + hhatU2 α)

/-- HM, p. 166: `K₂ > K` and `ĥ(K₂) = K₂`. -/
theorem hhat_K2 {K : ℝ} (hK : 0 < K) (hα : 0 < α) (hα1 : α < 1) :
    K < hhatK2 α K ∧ hhat α K (hhatK2 α K) = hhatK2 α K := by
  have hU := hhatU2_pos hα hα1
  refine ⟨by unfold hhatK2; nlinarith, ?_⟩
  have h := hhat_sub_self (α := α) hK (hhatK2 α K)
  rw [show (hhatK2 α K - K) / K = hhatU2 α by unfold hhatK2; field_simp; ring,
    hhatR_U2 hα hα1, mul_zero] at h
  linarith

/-- HM, p. 166: on the positive axis the fixed points of `ĥ` are exactly `K` and `K₂`. -/
theorem hhat_fixed_iff {K x : ℝ} (hK : 0 < K) (hα : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    hhat α K x = x ↔ x = K ∨ x = hhatK2 α K := by
  have h := hhat_sub_self (α := α) hK x
  constructor
  · intro hfix
    rw [hfix, sub_self] at h
    rcases lt_trichotomy x K with hlt | heq | hgt
    · have hr : 0 < hhatR α ((x - K) / K) := hhatR_pos hα hα1
        (by rw [le_div_iff₀ hK]; linarith) (by
          have := hhatU2_pos hα hα1
          rw [div_lt_iff₀ hK]; nlinarith)
      have : (α - 1) * (x - K) * hhatR α ((x - K) / K) ≠ 0 := by
        apply mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) hr.ne'
      exact absurd h.symm this
    · exact Or.inl heq
    · right
      rcases lt_trichotomy ((x - K) / K) (hhatU2 α) with h1 | h1 | h1
      · have hr := hhatR_pos hα hα1 (u := (x - K) / K)
          (by rw [le_div_iff₀ hK]; linarith) h1
        have : (α - 1) * (x - K) * hhatR α ((x - K) / K) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) hr.ne'
        exact absurd h.symm this
      · unfold hhatK2; rw [← h1]; field_simp; ring
      · have hr := hhatR_neg hα hα1 h1
        have : (α - 1) * (x - K) * hhatR α ((x - K) / K) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) hr.ne
        exact absurd h.symm this
  · rintro (rfl | rfl)
    · unfold hhat; ring
    · exact (hhat_K2 hK hα hα1).2

/-- The derivative of `ĥ`. -/
theorem hhat_hasDerivAt (K x : ℝ) :
    HasDerivAt (hhat α K) (α + α * (α - 1) / K * (x - K) +
      α * (α - 1) * (α - 2) / K ^ 2 / 2 * (x - K) ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ => y - K) 1 x := (hasDerivAt_id x).sub_const K
  have := (((h1.const_mul α).const_add K).add ((h1.pow 2).const_mul (α * (α - 1) / K / 2))).add
    ((h1.pow 3).const_mul (α * (α - 1) * (α - 2) / K ^ 2 / 6))
  convert this using 1
  · funext y; simp only [Pi.add_apply, Pi.pow_apply]; unfold hhat; ring
  · push_cast; ring

/-- HM, p. 166 (implicit in Figure 4.1): `ĥ` is strictly increasing, since
`ĥ'(x) = α[1 + (α − 1)u + ((α − 1)(α − 2)/2)u²]`, `u = (x − K)/K`, has negative discriminant
`(α − 1)(3 − α) < 0`. -/
theorem hhat_strictMono {K : ℝ} (hK : 0 < K) (hα : 0 < α) (hα1 : α < 1) :
    StrictMono (hhat α K) := by
  refine strictMono_of_deriv_pos fun x => ?_
  rw [(hhat_hasDerivAt K x).deriv]
  set u := (x - K) / K with hu
  have hxK : x - K = u * K := by rw [hu]; field_simp
  rw [hxK]
  have e : α + α * (α - 1) / K * (u * K) + α * (α - 1) * (α - 2) / K ^ 2 / 2 * (u * K) ^ 2 =
      α * (1 + (α - 1) * u + (α - 1) * (α - 2) / 2 * u ^ 2) := by field_simp
  rw [e]
  apply mul_pos hα
  have hc : 0 < (α - 1) * (α - 2) / 2 := by nlinarith
  nlinarith [sq_nonneg (2 * ((α - 1) * (α - 2) / 2) * u + (α - 1)),
    mul_pos_of_neg_of_neg (show α - 1 < 0 by linarith) (show α - 3 < 0 by linarith)]

/-- Iterates of a monotone continuous map that moves points of `[x₀, K)` up and fixes `K`
converge to `K`. -/
theorem iter_tendsto_of_up {f : ℝ → ℝ} (hmono : Monotone f) (hcont : Continuous f) {K x0 : ℝ}
    (hx0 : x0 ≤ K) (hK : f K = K) (hup : ∀ y, x0 ≤ y → y < K → y < f y) :
    Tendsto (fun n => f^[n] x0) atTop (𝓝 K) := by
  have hle : ∀ y, x0 ≤ y → y ≤ K → y ≤ f y := fun y h1 h2 => by
    rcases h2.lt_or_eq with h | h
    · exact (hup y h1 h).le
    · rw [h, hK]
  have hbd : ∀ n, x0 ≤ f^[n] x0 ∧ f^[n] x0 ≤ K := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, hx0⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.1.trans (hle _ ih.1 ih.2), hK ▸ hmono ih.2⟩
  have hm : Monotone fun n => f^[n] x0 := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']; exact hle _ (hbd n).1 (hbd n).2
  have hB : BddAbove (range fun n => f^[n] x0) := ⟨K, by rintro _ ⟨n, rfl⟩; exact (hbd n).2⟩
  have hlim := tendsto_atTop_ciSup hm hB
  set L := ⨆ n, f^[n] x0 with hL
  have hLK : L ≤ K := ciSup_le fun n => (hbd n).2
  have hx0L : x0 ≤ L := (hbd 0).1.trans (le_ciSup hB 0)
  have hfix : f L = L := by
    have h1 : Tendsto (fun n => f^[n + 1] x0) atTop (𝓝 L) := hlim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => f^[n + 1] x0) atTop (𝓝 (f L)) := by
      simp only [Function.iterate_succ_apply']
      exact (hcont.tendsto L).comp hlim
    exact tendsto_nhds_unique h2 h1
  rcases hLK.lt_or_eq with h | h
  · exact absurd hfix (hup L hx0L h).ne'
  · rwa [h] at hlim

/-- The mirror image: iterates of a monotone continuous map that moves points of `(K, x₀]` down
and fixes `K` converge to `K`. -/
theorem iter_tendsto_of_down {f : ℝ → ℝ} (hmono : Monotone f) (hcont : Continuous f) {K x0 : ℝ}
    (hx0 : K ≤ x0) (hK : f K = K) (hdn : ∀ y, K < y → y ≤ x0 → f y < y) :
    Tendsto (fun n => f^[n] x0) atTop (𝓝 K) := by
  have hle : ∀ y, K ≤ y → y ≤ x0 → f y ≤ y := fun y h1 h2 => by
    rcases h1.lt_or_eq with h | h
    · exact (hdn y h h2).le
    · rw [← h, hK]
  have hbd : ∀ n, K ≤ f^[n] x0 ∧ f^[n] x0 ≤ x0 := by
    intro n
    induction n with
    | zero => exact ⟨hx0, le_rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hK ▸ hmono ih.1, (hle _ ih.1 ih.2).trans ih.2⟩
  have hm : Antitone fun n => f^[n] x0 := antitone_nat_of_succ_le fun n => by
    rw [Function.iterate_succ_apply']; exact hle _ (hbd n).1 (hbd n).2
  have hB : BddBelow (range fun n => f^[n] x0) := ⟨K, by rintro _ ⟨n, rfl⟩; exact (hbd n).1⟩
  have hlim := tendsto_atTop_ciInf hm hB
  set L := ⨅ n, f^[n] x0 with hL
  have hLK : K ≤ L := le_ciInf fun n => (hbd n).1
  have hx0L : L ≤ x0 := (ciInf_le hB 0).trans (hbd 0).2
  have hfix : f L = L := by
    have h1 : Tendsto (fun n => f^[n + 1] x0) atTop (𝓝 L) := hlim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => f^[n + 1] x0) atTop (𝓝 (f L)) := by
      simp only [Function.iterate_succ_apply']
      exact (hcont.tendsto L).comp hlim
    exact tendsto_nhds_unique h2 h1
  rcases hLK.lt_or_eq with h | h
  · exact absurd hfix (hdn L h hx0L).ne
  · rwa [← h] at hlim

theorem hhat_continuous (K : ℝ) : Continuous (hhat α K) := by
  unfold hhat; fun_prop

/-- HM, p. 166: time paths computed with `ĥ` that start in `(0, K₂)` converge to the true
stationary solution `K`. -/
theorem hhat_converges {K x0 : ℝ} (hK : 0 < K) (hα : 0 < α) (hα1 : α < 1) (hx0 : 0 < x0)
    (hx2 : x0 < hhatK2 α K) :
    Tendsto (fun n => (hhat α K)^[n] x0) atTop (𝓝 K) := by
  have hmono := (hhat_strictMono hK hα hα1).monotone
  have hcont := hhat_continuous (α := α) K
  have hKfix : hhat α K K = K := by unfold hhat; ring
  rcases le_total x0 K with h | h
  · refine iter_tendsto_of_up hmono hcont h hKfix fun y hy1 hy2 => ?_
    have e := hhat_sub_self (α := α) hK y
    have hr : 0 < hhatR α ((y - K) / K) := hhatR_pos hα hα1
      (by rw [le_div_iff₀ hK]; linarith) (by
        have := hhatU2_pos hα hα1
        rw [div_lt_iff₀ hK]; nlinarith)
    have : 0 < (α - 1) * (y - K) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    nlinarith
  · refine iter_tendsto_of_down hmono hcont h hKfix fun y hy1 hy2 => ?_
    have e := hhat_sub_self (α := α) hK y
    have hy2' : (y - K) / K < hhatU2 α := by
      rw [div_lt_iff₀ hK]; unfold hhatK2 at hx2; nlinarith
    have hr := hhatR_pos hα hα1 (u := (y - K) / K) (by rw [le_div_iff₀ hK]; linarith) hy2'
    have : (α - 1) * (y - K) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    nlinarith

/-- HM, p. 166: paths starting to the right of `K₂` diverge (to `+∞`): an artefact of the
third-order approximation, since the exact policy converges from every `K₀ > 0`. -/
theorem hhat_diverges {K x0 : ℝ} (hK : 0 < K) (hα : 0 < α) (hα1 : α < 1)
    (hx2 : hhatK2 α K < x0) :
    Tendsto (fun n => (hhat α K)^[n] x0) atTop atTop := by
  have hmono := (hhat_strictMono hK hα hα1).monotone
  have hcont := hhat_continuous (α := α) K
  have hK2 := (hhat_K2 hK hα hα1).1
  have hup : ∀ y, hhatK2 α K < y → y < hhat α K y := fun y hy => by
    have e := hhat_sub_self (α := α) hK y
    have hr := hhatR_neg hα hα1 (u := (y - K) / K) (by
      rw [lt_div_iff₀ hK]; unfold hhatK2 at hy; nlinarith)
    have : (α - 1) * (y - K) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    nlinarith
  have hbd : ∀ n, x0 ≤ (hhat α K)^[n] x0 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hup _ (hx2.trans_le ih)).le
  have hm : Monotone fun n => (hhat α K)^[n] x0 := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']; exact (hup _ (hx2.trans_le (hbd n))).le
  refine tendsto_atTop_atTop_of_monotone' hm fun hB => ?_
  have hlim := tendsto_atTop_ciSup hm hB
  set L := ⨆ n, (hhat α K)^[n] x0
  have hx0L : x0 ≤ L := (hbd 0).trans (le_ciSup hB 0)
  have hfix : hhat α K L = L := by
    have h1 : Tendsto (fun n => (hhat α K)^[n + 1] x0) atTop (𝓝 L) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => (hhat α K)^[n + 1] x0) atTop (𝓝 (hhat α K L)) := by
      simp only [Function.iterate_succ_apply']
      exact (hcont.tendsto L).comp hlim
    exact tendsto_nhds_unique h2 h1
  exact absurd hfix (hup L (hx2.trans_le hx0L)).ne'

end HM.PerturbationApplications
