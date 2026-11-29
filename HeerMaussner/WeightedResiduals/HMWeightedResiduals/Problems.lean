/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMWeightedResiduals.RBCReduction
import HMWeightedResiduals.SearchMatching
import HMWeightedResiduals.AdjustmentCosts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Problems 5.1–5.4

HM, pp. 305–310: the analytic parts of the end-of-chapter Problems.

* **Problem 5.1** (finite elements for the benchmark model): the per-node recursion is
  (5.1b)–(5.1g) with `Z = e^z` (`problem_5_1_recursion`), and the residual `RE_ij` vanishes iff
  the Markov-chain Euler equation holds with `r' = αy'/k'` (`problem_5_1_residual_iff`). The
  rest (spline, solver) is computational.
* **Problem 5.2** (search with disutility of work): part 1, the envelope recursion
  `ψ = w − b − ν₀C^ηN^{ν₁} + (1 − ω − κ_w)E[M'ψ']` (the printed version again carries an extra
  `β`) (`problem_5_2_1`); part 2, the wage `w = ϕ(Z + cV/U) + (1 − ϕ)(b + ν₀C^ηN^{ν₁})`
  (`problem_5_2_2`), while the printed objective `ζ^{1−ϕ}ψ^{1−ϕ}` is maximised by the equal split
  for every `ϕ` (`problem_5_2_2_printed`); part 3, with `b̃ = b + ν₀C^ηN^{ν₁}` fixed the
  stationary `ζ̃` and `C` are those of the baseline model, and `b = b̃ − 1/3`
  (`problem_5_2_3`). Parts 4–8 are computational.
* **Problem 5.3** (oil price shocks): parts 1 and 4, the utilisation first-order condition
  `α(a_tL/k)^{1−α} = u^{γ−α} + pu^{ζ−α}` (`problem_5_3_foc`); for `γ, ζ > α` (Finn's values) it
  has exactly one root `u > 0` (`problem_5_3_unique`, `problem_5_3_finn`), and the root falls
  when the oil price rises (`problem_5_3_price`), which is the claim the Problem asks to verify.
  Parts 2 (the scaled system), 3, 5 and 6 are computational or routine.
* **Problem 5.4** (sticky wages and habits): part 2, `M' = βΛ'/Λ` prices shares
  (`problem_5_4_2`); part 3, `λ = (c − c^h)^{−η}(B + (1 − L − F^h)^ν)^{1−η}` is the marginal
  utility of consumption (`problem_5_4_3_lambda`), the scaled wage is
  `w_t = (a w_{t−1}/a_{t−1})^μ (w^f_t)^{1−μ}` — the printed version lacks `w_{t−1}`
  (`problem_5_4_3_wage`, `problem_5_4_3_wage_printed`) — and with `q' = 1/Φ'(x')` the bracket of
  the Euler equation is the return term of (5.65) (`problem_5_4_3_bracket`); part 4, the
  stationary habits `c^h = χ_Cc`, `F^h = χ_L(1 − L)` (`problem_5_4_4`), and the calibration
  condition is `Φ(a − 1 + δ) = a − 1 + δ`, not the printed `Φ(a − 1 − δ)`
  (`problem_5_4_phi_printed`); part 6 is `eq_5_45` and `eq_5_67` with `d = 0`. Parts 1, 5 and 7
  are derivations or computations not formalised further.
-/

namespace HM.WeightedResiduals

open Real

/-- **Problem 5.1**, p. 305: the per-node recursion `y = e^zk^αL^{1−α}`, `w = (1 − α)y/L`,
`c = (1 − L)w/θ`, `λ = c^{−η}(1 − L)^{θ(1−η)}`, `k' = (y + (1 − δ)k − c)/a` is the reduction
(5.1a)–(5.1g) with `Z = e^z`. -/
theorem problem_5_1_recursion {α δ η θ a k z L : ℝ} (hL1 : L < 1) (hθ : 0 < θ) (ha : a ≠ 0) :
    let y := Real.exp z * k ^ α * L ^ (1 - α)
    let w := (1 - α) * y / L
    let c := (1 - L) * w / θ
    0 = c ^ (-η) * (1 - L) ^ (θ * (1 - η)) - c ^ (-η) * (1 - L) ^ (θ * (1 - η)) ∧
      0 = θ * c - w * (1 - L) ∧ 0 = y - Real.exp z * k ^ α * L ^ (1 - α) ∧
      0 = w - (1 - α) * y / L ∧ 0 = α * y / k - α * y / k ∧ 0 = y - c - (y - c) ∧
      0 = a * ((y + (1 - δ) * k - c) / a) - (1 - δ) * k - (y - c) := by
  intro y w c
  have h := (eq_5_1_reduction (α := α) (δ := δ) (η := η) (k := k) (Z := Real.exp z) (y := y)
    (w := w) (r := α * y / k) (c := c) (i := y - c) (k' := (y + (1 - δ) * k - c) / a)
    (lam := c ^ (-η) * (1 - L) ^ (θ * (1 - η))) hL1 hθ ha).mpr
    ⟨rfl, rfl, rfl, by simp only [c]; ring, rfl, by ring, rfl⟩
  exact h

/-- **Problem 5.1**, p. 305: the residual
`RE_ij = 1 − βa^{−η}∑ₗ p_jl (λ_ij,l/λ_ij)(1 − δ + αy_ij,l/k'_ij)` vanishes iff the Euler equation
(5.1h) holds with the Markov-chain expectation and `r' = αy'/k'`. -/
theorem problem_5_1_residual_iff {m : ℕ} {β a η lam δ α k' : ℝ} (hlam : lam ≠ 0)
    (p lam' y' : Fin m → ℝ) :
    1 - β * a ^ (-η) * ∑ l, p l * (lam' l / lam) * (1 - δ + α * y' l / k') = 0 ↔
      lam = β * a ^ (-η) * ∑ l, p l * (lam' l * (1 - δ + α * y' l / k')) := by
  set S := ∑ l, p l * (lam' l * (1 - δ + α * y' l / k'))
  have e : ∑ l, p l * (lam' l / lam) * (1 - δ + α * y' l / k') = S / lam := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
  have e2 : 1 - β * a ^ (-η) * (S / lam) = (lam - β * a ^ (-η) * S) / lam := by
    field_simp
  rw [e, e2, div_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hlam
  · intro h
    exact Or.inl h

/-- **Problem 5.2.1**, p. 306: with `u(C, N) = (C^{1−η} − 1)/(1 − η) − ν₀N^{1+ν₁}/(1 + ν₁)`, the
envelope condition `J_N = C^{−η}(w − b) − ν₀N^{ν₁} + β(1 − ω − κ_w)∑ₛ pₛJ'_N(s)` gives, for
`ψ = J_N/C^{−η}` and `Mₛ = βC'ₛ^{−η}/C^{−η}`,
`ψ = w − b − ν₀C^ηN^{ν₁} + (1 − ω − κ_w)∑ₛ pₛMₛψ'ₛ` (no extra `β`, as for (5.30)). -/
theorem problem_5_2_1 {n : ℕ} {β C η w b ν₀ N ν₁ ω κ JN : ℝ} (p Cn JN' : Fin n → ℝ)
    (hC : 0 < C) (hCn : ∀ s, 0 < Cn s)
    (henv : JN = C ^ (-η) * (w - b) - ν₀ * N ^ ν₁ + β * (1 - ω - κ) * ∑ s, p s * JN' s) :
    JN / C ^ (-η) = w - b - ν₀ * C ^ η * N ^ ν₁ +
      (1 - ω - κ) * ∑ s, p s * (β * Cn s ^ (-η) / C ^ (-η)) * (JN' s / Cn s ^ (-η)) := by
  have hCe : 0 < C ^ (-η) := Real.rpow_pos_of_pos hC _
  have hinv : C ^ η * C ^ (-η) = 1 := by
    rw [← Real.rpow_add hC]
    simp
  have e : ∀ s, p s * (β * Cn s ^ (-η) / C ^ (-η)) * (JN' s / Cn s ^ (-η)) =
      β / C ^ (-η) * (p s * JN' s) := by
    intro s
    have := Real.rpow_pos_of_pos (hCn s) (-η)
    field_simp
  simp only [e, ← Finset.mul_sum]
  rw [henv]
  field_simp
  linear_combination (ν₀ * N ^ ν₁) * hinv

/-- **Problem 5.2.2**, p. 306: with `ψ^ϕ` in the Nash product the sharing rule
`ϕζ = (1 − ϕ)ψ` (now and next period), `c = κ_fζ̃` and `κ_wU = κ_fV` give
`w = ϕ(Z + cV/U) + (1 − ϕ)(b + ν₀C^ηN^{ν₁})`, i.e. (5.31g) with `b` replaced by the period value
of unemployment `b̃ = b + ν₀C^ηN^{ν₁}`. -/
theorem problem_5_2_2 {ϕ Z w ω ζt b d κw κf c U V X : ℝ} (hϕ1 : ϕ < 1) (hU : U ≠ 0)
    (hshare : ϕ * (Z - w + (1 - ω) * ζt) = (1 - ϕ) * (w - b - d + (1 - ω - κw) * X))
    (hX : X = ϕ / (1 - ϕ) * ζt) (hc : c = κf * ζt) (hmatch : κw * U = κf * V) :
    w = ϕ * (Z + c * V / U) + (1 - ϕ) * (b + d) := by
  have h := eq_5_31g (b := b + d) hϕ1 hU (by rw [hshare]; ring) hX hc hmatch
  rw [h]
  ring

/-- Correction to **Problem 5.2.2**, p. 306: the printed objective `ζ^{1−ϕ}ψ^{1−ϕ}` is
`(ζψ)^{1−ϕ}`; with `ζ = A − w`, `ψ = w − B` it is maximised at the equal split
`w = (A + B)/2` for every `ϕ < 1`, so it cannot give a wage that depends on `ϕ`. -/
theorem problem_5_2_2_printed {ϕ A B : ℝ} (hϕ : ϕ < 1) :
    IsMaxOn (fun w => (A - w) ^ (1 - ϕ) * (w - B) ^ (1 - ϕ)) {w | B ≤ w ∧ w ≤ A}
      ((A + B) / 2) := by
  intro w hw
  obtain ⟨h1, h2⟩ := hw
  change (A - w) ^ (1 - ϕ) * (w - B) ^ (1 - ϕ) ≤
    (A - (A + B) / 2) ^ (1 - ϕ) * ((A + B) / 2 - B) ^ (1 - ϕ)
  rw [← Real.mul_rpow (by linarith) (by linarith), ← Real.mul_rpow (by linarith) (by linarith)]
  exact Real.rpow_le_rpow (by nlinarith) (by nlinarith [sq_nonneg (w - (A + B) / 2)])
    (by linarith)

/-- **Problem 5.2.3**, pp. 306–307: in the stationary equilibrium the model with disutility of
work differs from the baseline only through `b̃ = b + ν₀C^ηN^{ν₁}`: (5.32f) holds with `b̃` and
consumption `C = N − cV = (1 − U) − κ_wUζ̃` is the baseline value when `b̃ = 0.85`; with
`ν₀C^ηN^{ν₁} = 1/3`, `b = b̃ − 1/3`. -/
theorem problem_5_2_3 {β ϕ bt ω ζ ζt w c κw κf U V N M C : ℝ} (hU : U ≠ 0) (hN : N ≠ 0)
    (hden : 1 - β * (1 - ω) + β * ϕ * κw ≠ 0)
    (hζt : ζt = β * ζ) (hζ : ζ = 1 - w + (1 - ω) * ζt)
    (hw : w = (1 - ϕ) * bt + ϕ * (1 + c * V / U)) (hc : c = κf * ζt)
    (hMU : M = κw * U) (hMV : M = κf * V) (hNs : N = (1 - ω) * N + M) (hNU : N = 1 - U)
    (hC : C = N - c * V) :
    ζt = β * (1 - ϕ) * (1 - bt) / (1 - β * (1 - ω) + β * ϕ * κw) ∧
      C = (1 - U) - κw * U * (β * (1 - ϕ) * (1 - bt) / (1 - β * (1 - ω) + β * ϕ * κw)) ∧
      ((0.85 : ℝ) - 1 / 3 + 1 / 3 = 0.85) := by
  have h := (eq_5_32 hU hN hden hζt hζ hw hc hMU hMV hNs).2
  refine ⟨h, ?_, by norm_num⟩
  rw [hC, hNU, ← h, hc]
  linear_combination ζt * (hMU.symm.trans hMV)

/-- **Problem 5.3.1/4**, pp. 307–308: with `δ(u) = u^γ/γ` and `Q = Ku^ζ/ζ`, the derivative of
output net of depreciation and oil costs, `(uK)^α X − δ(u)K − pQ(u)` (`X = (AL)^{1−α}`), with
respect to utilisation is `αu^{α−1}K^αX − u^{γ−1}K − pu^{ζ−1}K`; it vanishes iff
`αK^{α−1}X = u^{γ−α} + pu^{ζ−α}`, which with `A_t = a_tA_{t−1}`, `K = kA_{t−1}` is
`α(a_tL/k)^{1−α} = u^{γ−α} + pu^{ζ−α}`. -/
theorem problem_5_3_foc {α γ ζ p K X u : ℝ} (hK : 0 < K) (hu : 0 < u) (hγ : γ ≠ 0)
    (hζ : ζ ≠ 0) :
    HasDerivAt (fun v => (v * K) ^ α * X - v ^ γ / γ * K - p * (K * v ^ ζ / ζ))
      (α * u ^ (α - 1) * K ^ α * X - u ^ (γ - 1) * K - p * (u ^ (ζ - 1) * K)) u ∧
    (α * u ^ (α - 1) * K ^ α * X - u ^ (γ - 1) * K - p * (u ^ (ζ - 1) * K) = 0 ↔
      α * K ^ (α - 1) * X = u ^ (γ - α) + p * u ^ (ζ - α)) := by
  constructor
  · have h1 : HasDerivAt (fun v => (v * K) ^ α * X) (α * u ^ (α - 1) * K ^ α * X) u := by
      have h := (hasDerivAt_mul_const (x := u) K).rpow_const (p := α)
        (Or.inl (mul_pos hu hK).ne')
      have h' := h.mul_const X
      convert h' using 1
      rw [Real.mul_rpow hu.le hK.le, Real.rpow_sub hK, Real.rpow_one]
      have : 0 < K ^ α := Real.rpow_pos_of_pos hK _
      field_simp
    have h2 : HasDerivAt (fun v => v ^ γ / γ * K) (u ^ (γ - 1) * K) u := by
      have h := ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl hu.ne')).div_const γ).mul_const K
      convert h using 1
      field_simp
    have h3 : HasDerivAt (fun v => p * (K * v ^ ζ / ζ)) (p * (u ^ (ζ - 1) * K)) u := by
      have h := (((Real.hasDerivAt_rpow_const (p := ζ) (Or.inl hu.ne')).const_mul K).div_const
        ζ).const_mul p
      convert h using 1
      field_simp
    exact (h1.sub h2).sub h3
  · have hua : 0 < u ^ (α - 1) := Real.rpow_pos_of_pos hu _
    have hg : u ^ (γ - 1) = u ^ (γ - α) * u ^ (α - 1) := by
      rw [← Real.rpow_add hu]; ring_nf
    have hz : u ^ (ζ - 1) = u ^ (ζ - α) * u ^ (α - 1) := by
      rw [← Real.rpow_add hu]; ring_nf
    have hKa : K ^ α = K ^ (α - 1) * K := by
      rw [Real.rpow_sub hK, Real.rpow_one]; field_simp
    rw [hg, hz, hKa]
    constructor
    · intro h
      have h' : (u ^ (α - 1) * K) *
          (α * K ^ (α - 1) * X - (u ^ (γ - α) + p * u ^ (ζ - α))) = 0 := by
        linear_combination h
      have := (mul_eq_zero.mp h').resolve_left (mul_pos hua hK).ne'
      linarith
    · intro h
      linear_combination (u ^ (α - 1) * K) * h

/-- **Problem 5.3.4**, p. 308: for `γ > α`, `ζ > α`, `p > 0` and `c > 0`, the utilisation
equation `c = u^{γ−α} + pu^{ζ−α}` has exactly one root `u > 0` (its right side increases strictly
from `0` to `∞`). -/
theorem problem_5_3_unique {α γ ζ p c : ℝ} (hγ : α < γ) (hζ : α < ζ) (hp : 0 < p) (hc : 0 < c) :
    ∃! u, 0 < u ∧ u ^ (γ - α) + p * u ^ (ζ - α) = c := by
  set g := fun u : ℝ => u ^ (γ - α) + p * u ^ (ζ - α)
  have hg1 : 0 < γ - α := by linarith
  have hg2 : 0 < ζ - α := by linarith
  have hmono : StrictMonoOn g (Set.Ioi 0) := by
    intro x hx y hy hxy
    have h1 : x ^ (γ - α) < y ^ (γ - α) := Real.rpow_lt_rpow (le_of_lt hx) hxy hg1
    have h2 : x ^ (ζ - α) < y ^ (ζ - α) := Real.rpow_lt_rpow (le_of_lt hx) hxy hg2
    simp only [g]
    nlinarith
  -- a small `u₁` with `g u₁ < c`
  set r₁ := (c / 2) ^ (1 / (γ - α))
  set r₂ := (c / (2 * p)) ^ (1 / (ζ - α))
  have hr₁ : 0 < r₁ := Real.rpow_pos_of_pos (by positivity) _
  have hr₂ : 0 < r₂ := Real.rpow_pos_of_pos (by positivity) _
  set u₁ := min r₁ r₂ / 2
  have hu₁ : 0 < u₁ := by positivity
  have hgu₁ : g u₁ < c := by
    have hlt₁ : u₁ < r₁ := by
      have := min_le_left r₁ r₂
      simp only [u₁]; linarith [lt_min hr₁ hr₂]
    have hlt₂ : u₁ < r₂ := by
      have := min_le_right r₁ r₂
      simp only [u₁]; linarith [lt_min hr₁ hr₂]
    have e₁ : r₁ ^ (γ - α) = c / 2 := by
      simp only [r₁]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hg1.ne', Real.rpow_one]
    have e₂ : r₂ ^ (ζ - α) = c / (2 * p) := by
      simp only [r₂]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hg2.ne', Real.rpow_one]
    have a₁ : u₁ ^ (γ - α) < c / 2 := e₁ ▸ Real.rpow_lt_rpow hu₁.le hlt₁ hg1
    have a₂ : u₁ ^ (ζ - α) < c / (2 * p) := e₂ ▸ Real.rpow_lt_rpow hu₁.le hlt₂ hg2
    have a₃ : p * u₁ ^ (ζ - α) < c / 2 := by
      calc p * u₁ ^ (ζ - α) < p * (c / (2 * p)) := mul_lt_mul_of_pos_left a₂ hp
        _ = c / 2 := by field_simp
    simp only [g]
    linarith
  -- a large `u₂` with `c < g u₂`
  set u₂ := c ^ (1 / (γ - α)) + 1
  have hc' : 0 < c ^ (1 / (γ - α)) := Real.rpow_pos_of_pos hc _
  have hu₂ : 0 < u₂ := by positivity
  have hgu₂ : c < g u₂ := by
    have e : (c ^ (1 / (γ - α))) ^ (γ - α) = c := by
      rw [← Real.rpow_mul hc.le, one_div_mul_cancel hg1.ne', Real.rpow_one]
    have h1 : c < u₂ ^ (γ - α) := e ▸ Real.rpow_lt_rpow hc'.le (by simp only [u₂]; linarith) hg1
    have h2 : 0 < p * u₂ ^ (ζ - α) := mul_pos hp (Real.rpow_pos_of_pos hu₂ _)
    simp only [g]
    linarith
  have h12 : u₁ ≤ u₂ := by
    by_contra hcon
    have := hmono hu₂ hu₁ (lt_of_not_ge hcon)
    linarith
  have hcont : ContinuousOn g (Set.Icc u₁ u₂) := by
    have hpos : ∀ x ∈ Set.Icc u₁ u₂, x ≠ 0 := fun x hx => (lt_of_lt_of_le hu₁ hx.1).ne'
    refine ContinuousOn.add ?_ (ContinuousOn.mul continuousOn_const ?_)
    · exact continuousOn_id.rpow_const fun x hx => Or.inl (hpos x hx)
    · exact continuousOn_id.rpow_const fun x hx => Or.inl (hpos x hx)
  obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc h12 hcont ⟨hgu₁.le, hgu₂.le⟩
  have hupos : 0 < u := lt_of_lt_of_le hu₁ hu.1
  refine ⟨u, ⟨hupos, hgu⟩, ?_⟩
  rintro v ⟨hv, hgv⟩
  exact hmono.injOn hv hupos (hgv.trans hgu.symm)

/-- **Problem 5.3**, p. 307: Finn's values `α = 0.7`, `γ = 1.4435`, `ζ = 1.726` satisfy
`γ > α` and `ζ > α`, so the utilisation equation has a unique positive root for every positive
oil price. -/
theorem problem_5_3_finn : (0.7 : ℝ) < 1.4435 ∧ (0.7 : ℝ) < 1.726 := by norm_num

/-- **Problem 5.3**, p. 307 ("if the price of oil rises capital utilization will decrease"):
for `γ, ζ > α`, if `u₁` solves the utilisation equation at the oil price `p₁` and `u₂` at
`p₂ > p₁`, then `u₂ < u₁`. -/
theorem problem_5_3_price {α γ ζ p₁ p₂ c u₁ u₂ : ℝ} (hγ : α < γ) (hζ : α < ζ)
    (hp₁ : 0 ≤ p₁) (hp : p₁ < p₂) (hu₁ : 0 < u₁)
    (h₁ : u₁ ^ (γ - α) + p₁ * u₁ ^ (ζ - α) = c) (h₂ : u₂ ^ (γ - α) + p₂ * u₂ ^ (ζ - α) = c) :
    u₂ < u₁ := by
  by_contra hcon
  have hle : u₁ ≤ u₂ := le_of_not_gt hcon
  have a₁ : u₁ ^ (γ - α) ≤ u₂ ^ (γ - α) := Real.rpow_le_rpow hu₁.le hle (by linarith)
  have a₂ : u₁ ^ (ζ - α) ≤ u₂ ^ (ζ - α) := Real.rpow_le_rpow hu₁.le hle (by linarith)
  have a₃ : 0 < u₁ ^ (ζ - α) := Real.rpow_pos_of_pos hu₁ _
  have a₄ : p₂ * u₁ ^ (ζ - α) ≤ p₂ * u₂ ^ (ζ - α) := mul_le_mul_of_nonneg_left a₂ (by linarith)
  have a₅ : p₁ * u₁ ^ (ζ - α) < p₂ * u₁ ^ (ζ - α) := mul_lt_mul_of_pos_right hp a₃
  linarith

/-- **Problem 5.4.2**, p. 309: with `Λ` the multiplier of the budget constraint, the share
first-order condition `Λv = β∑ₛ qₛΛ'ₛ(d'ₛ + v'ₛ)` is `v = ∑ₛ qₛM'ₛ(d'ₛ + v'ₛ)` with
`M'ₛ = βΛ'ₛ/Λ`. -/
theorem problem_5_4_2 {n : ℕ} {β lam v : ℝ} (hlam : lam ≠ 0) (q lam' d' v' : Fin n → ℝ) :
    lam * v = β * ∑ s, q s * (lam' s * (d' s + v' s)) ↔
      v = ∑ s, q s * (β * lam' s / lam) * (d' s + v' s) := by
  have e : ∑ s, q s * (β * lam' s / lam) * (d' s + v' s) =
      β * (∑ s, q s * (lam' s * (d' s + v' s))) / lam := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp
  rw [e, eq_div_iff hlam]
  constructor <;> intro h <;> linarith

/-- **Problem 5.4.3**, p. 310: with the bundle `(C − C^h)(B + (1 − L − F^h)^ν)` and utility
`bundle^{1−η}/(1 − η)`, the marginal utility of consumption `bundle^{−η}(B + (1 − L − F^h)^ν)`
equals `(C − C^h)^{−η}(B + (1 − L − F^h)^ν)^{1−η}`, the printed `λ`. -/
theorem problem_5_4_3_lambda {η x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x * y) ^ (-η) * y = x ^ (-η) * y ^ (1 - η) := by
  rw [Real.mul_rpow hx.le hy.le, Real.rpow_sub hy, Real.rpow_one, Real.rpow_neg hy.le]
  have : 0 < y ^ η := Real.rpow_pos_of_pos hy _
  field_simp

/-- **Problem 5.4.3**, p. 310: dividing the wage rule `W_t = (aW_{t−1})^μ(W^f_t)^{1−μ}` by
`A_{t−1} = a_{t−1}A_{t−2}`, with `W_{t−1} = w_{t−1}A_{t−2}` and `W^f_t = w^f_tA_{t−1}`, gives
`w_t = (a w_{t−1}/a_{t−1})^μ(w^f_t)^{1−μ}`. -/
theorem problem_5_4_3_wage {a w₀ a₁ wf A μ : ℝ} (ha : 0 < a) (hw₀ : 0 < w₀) (ha₁ : 0 < a₁)
    (hwf : 0 < wf) (hA : 0 < A) :
    (a * (w₀ * A)) ^ μ * (wf * (a₁ * A)) ^ (1 - μ) / (a₁ * A) =
      (a * w₀ / a₁) ^ μ * wf ^ (1 - μ) := by
  have haA : 0 < a₁ * A := mul_pos ha₁ hA
  have e1 : a * (w₀ * A) = (a * w₀ / a₁) * (a₁ * A) := by field_simp
  rw [e1, Real.mul_rpow (by positivity) haA.le, Real.mul_rpow hwf.le haA.le]
  have e2 : (a₁ * A) ^ μ * (a₁ * A) ^ (1 - μ) = a₁ * A := by
    rw [← Real.rpow_add haA]; simp
  rw [show (a * w₀ / a₁) ^ μ * (a₁ * A) ^ μ * (wf ^ (1 - μ) * (a₁ * A) ^ (1 - μ)) =
      (a * w₀ / a₁) ^ μ * wf ^ (1 - μ) * ((a₁ * A) ^ μ * (a₁ * A) ^ (1 - μ)) by ring, e2,
    mul_div_assoc, div_self haA.ne', mul_one]

/-- Correction to **Problem 5.4.3**, p. 310: the printed scaled wage
`w_t = (a/a_{t−1})^μ(w^f_t)^{1−μ}` omits `w_{t−1}`: with `a = a_{t−1} = w^f_t = 1`, `w_{t−1} = 4`,
`μ = 1/2` the correct value is `2`, the printed one `1`. -/
theorem problem_5_4_3_wage_printed :
    ((1 : ℝ) * 4 / 1) ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 - 1 / 2 : ℝ) = 2 ∧
      ((1 : ℝ) / 1) ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 - 1 / 2 : ℝ) = 1 := by
  refine ⟨?_, by simp⟩
  rw [Real.one_rpow, mul_one, show (1 : ℝ) * 4 / 1 = 2 ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- **Problem 5.4.3 and 5.4.6**, p. 310: with `q' = 1/Φ'(x')`, `x' = i'/k'`, the bracket of the
Euler equation `αy'/k' + q'(1 − δ + Φ(x') − Φ'(x')x')` equals the return term
`αy'/k' − i'/k' + q'(1 − δ + Φ(x'))` of (5.65), so the return on equity is (5.67) with `d = 0`. -/
theorem problem_5_4_3_bracket {α y' k' i' q' δ Φx dΦ : ℝ} (hq : q' * dΦ = 1) :
    α * y' / k' + q' * (1 - δ + Φx - dΦ * (i' / k')) =
      α * y' / k' - i' / k' + q' * (1 - δ + Φx) := by
  have : q' * (dΦ * (i' / k')) = i' / k' := by rw [← mul_assoc, hq, one_mul]
  linear_combination -this

/-- **Problem 5.4.4**, p. 310: in the stationary solution (`a_t = a_{t−1} = a`) the habit laws
`c^h = (a/a)[(1 − λ_C)χ_Cc + λ_Cc^h]` and `F^h = (1 − λ_L)χ_L(1 − L) + λ_LF^h` give
`c^h = χ_Cc` and `F^h = χ_L(1 − L)` (for `λ_C, λ_L ≠ 1`). -/
theorem problem_5_4_4 {a lC χC c ch lL χL L Fh : ℝ} (ha : a ≠ 0) (hlC : lC ≠ 1) (hlL : lL ≠ 1)
    (hc : ch = a / a * ((1 - lC) * χC * c + lC * ch))
    (hF : Fh = (1 - lL) * χL * (1 - L) + lL * Fh) :
    ch = χC * c ∧ Fh = χL * (1 - L) := by
  rw [div_self ha, one_mul] at hc
  have h1 : 1 - lC ≠ 0 := sub_ne_zero.mpr (Ne.symm hlC)
  have h2 : 1 - lL ≠ 0 := sub_ne_zero.mpr (Ne.symm hlL)
  constructor
  · have : (1 - lC) * (ch - χC * c) = 0 := by linear_combination hc
    have := (mul_eq_zero.mp this).resolve_left h1
    linarith
  · have : (1 - lL) * (Fh - χL * (1 - L)) = 0 := by linear_combination hF
    have := (mul_eq_zero.mp this).resolve_left h2
    linarith

/-- Correction to **Problem 5.4**, p. 309: the parameters of (5.62) must give
`Φ(a − 1 + δ) = a − 1 + δ` (with `q = 1`, as in (5.63)); the printed `Φ(a − 1 − δ) = a − 1 + δ`
is incompatible with it for `δ > 0`, since `Φ` is strictly increasing:
`Φ(a − 1 − δ) < Φ(a − 1 + δ) = a − 1 + δ` when `a − 1 − δ > 0`. -/
theorem problem_5_4_phi_printed {κ a δ : ℝ} (hκ : κ ≠ 1) (hδ : 0 < δ) (hx : 0 < a - 1 - δ) :
    adjPhi ((a - 1 + δ) ^ κ) (κ / (κ - 1) * (a - 1 + δ)) κ (a - 1 - δ) < a - 1 + δ := by
  have hx' : 0 < a - 1 + δ := by linarith
  have h63 := (eq_5_63 (φ₁ := (a - 1 + δ) ^ κ) (φ₂ := κ / (κ - 1) * (a - 1 + δ)) hκ hx').mpr
    ⟨rfl, rfl⟩
  have hm := adj_strictMono (φ₂ := κ / (κ - 1) * (a - 1 + δ)) hκ (Real.rpow_pos_of_pos hx' κ)
  have := hm hx hx' (by linarith)
  rw [h63.1] at this
  exact this

end HM.WeightedResiduals
