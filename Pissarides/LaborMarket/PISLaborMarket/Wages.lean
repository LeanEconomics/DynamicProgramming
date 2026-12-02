/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISLaborMarket.Values
import SearchAndMatching.JDBasics

/-!
# §1.4: wage determination

Pissarides, §1.4, pp. 15–18.

* `eq_1_14_15`: for a wage `wᵢ`, `rJᵢ = p − wᵢ − λJᵢ` (1.14) and `rWᵢ = wᵢ − λ(Wᵢ − U)` (1.15)
  give `Jᵢ = (p − wᵢ)/(r + λ)` and `Wᵢ − U = (wᵢ − rU)/(r + λ)`.
* `eq_1_16_17`: the generalised Nash solution (1.16), `wᵢ = argmax (Wᵢ − U)^β(Jᵢ − V)^{1−β}` over
  wages giving both sides a nonnegative surplus, is characterised by the sharing rule
  `Wᵢ − U = β(Jᵢ + Wᵢ − V − U)` (1.17): the first-order condition is necessary and sufficient
  (Miao `jd_nash_iff`, imported).
* `eq_1_18`, `eq_1_19`, `eq_1_20`: the flow version `wᵢ = rU + β(p − rU)`, the reservation wage
  `rU = z + β/(1 − β) pcθ` and the aggregate wage equation `w = (1 − β)z + βp(1 + cθ)`;
  `wages_steadyState_system` derives (1.9), (1.19) and (1.20) from the asset equations at once.
* `wages_wageCurve_mono`, `wages_wageCurve_u`: the wage curve is upward sloping in `(θ, w)` space
  and, for given vacancies, downward sloping in unemployment (p. 17).
* `wages_w_ge_z`: `p ≥ z` is sufficient for `w ≥ z` (p. 14); `wages_surplus_requires`: a positive
  `J` in equilibrium requires `p > z` and `β < 1`; `wages_worker_surplus`: the worker's surplus
  `W − U = βJ/(1 − β)` is positive iff `β > 0`, and the total surplus is `J/(1 − β)` (p. 18).

Departure: the Nash problem is solved for `0 < β < 1`, the case the book adopts (p. 16).
-/

namespace Pissarides.LaborMarket

/-- Pissarides, (1.14)–(1.15), pp. 15–16: `rJᵢ = p − wᵢ − λJᵢ` gives `Jᵢ = (p − wᵢ)/(r + λ)` and
`rWᵢ = wᵢ − λ(Wᵢ − U)` gives `Wᵢ − U = (wᵢ − rU)/(r + λ)`. -/
theorem eq_1_14_15 {r lam p wi Ji Wi U : ℝ} (hrl : r + lam ≠ 0)
    (h14 : r * Ji = p - wi - lam * Ji) (h15 : r * Wi = wi - lam * (Wi - U)) :
    Ji = (p - wi) / (r + lam) ∧ Wi - U = (wi - r * U) / (r + lam) := by
  constructor
  · rw [eq_div_iff hrl]; linarith
  · rw [eq_div_iff hrl]; linarith

/-- Pissarides, (1.16)–(1.17), p. 16: with `Wᵢ − U = (wᵢ − rU)/(r + λ)` and
`Jᵢ − V = (p − wᵢ)/(r + λ) − V`, a wage `w` giving both sides nonnegative surpluses maximises the
Nash product `(Wᵢ − U)^β(Jᵢ − V)^{1−β}` over all such wages iff the sharing rule
`W − U = β(J + W − V − U)` (1.17) holds (`0 < β < 1`). -/
theorem eq_1_16_17 {r lam β p rU V w : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hW : 0 ≤ (w - rU) / (r + lam)) (hF : 0 ≤ (p - w) / (r + lam) - V) :
    (∀ w', 0 ≤ (w' - rU) / (r + lam) → 0 ≤ (p - w') / (r + lam) - V →
      ((w' - rU) / (r + lam)) ^ β * ((p - w') / (r + lam) - V) ^ (1 - β) ≤
        ((w - rU) / (r + lam)) ^ β * ((p - w) / (r + lam) - V) ^ (1 - β)) ↔
      (w - rU) / (r + lam) = β * (((p - w) / (r + lam) - V) + (w - rU) / (r + lam)) := by
  set k : ℝ := (r + lam)⁻¹ with hk
  have hk0 : 0 < k := inv_pos.mpr hrl
  set c : ℝ := p - (r + lam) * V with hc
  have eW : ∀ w' : ℝ, (w' - rU) / (r + lam) = k * (-rU + 1 * w') := fun w' => by
    rw [hk]; field_simp; ring
  have eF : ∀ w' : ℝ, (p - w') / (r + lam) - V = k * (c - w') := fun w' => by
    rw [hk, hc]; field_simp; ring
  have hkk : k ^ β * k ^ (1 - β) = k := by
    rw [← Real.rpow_add hk0]; simp
  have prod : ∀ w' : ℝ, 0 ≤ -rU + 1 * w' → 0 ≤ c - w' →
      (k * (-rU + 1 * w')) ^ β * (k * (c - w')) ^ (1 - β) =
        k * ((-rU + 1 * w') ^ β * (c - w') ^ (1 - β)) := fun w' h1 h2 => by
    rw [Real.mul_rpow hk0.le h1, Real.mul_rpow hk0.le h2]
    calc k ^ β * (-rU + 1 * w') ^ β * (k ^ (1 - β) * (c - w') ^ (1 - β))
        = (k ^ β * k ^ (1 - β)) * ((-rU + 1 * w') ^ β * (c - w') ^ (1 - β)) := by ring
      _ = _ := by rw [hkk]
  have nW : ∀ w' : ℝ, 0 ≤ (w' - rU) / (r + lam) ↔ 0 ≤ -rU + 1 * w' := fun w' => by
    rw [eW]; exact mul_nonneg_iff_of_pos_left hk0
  have nF : ∀ w' : ℝ, 0 ≤ (p - w') / (r + lam) - V ↔ 0 ≤ c - w' := fun w' => by
    rw [eF]; exact mul_nonneg_iff_of_pos_left hk0
  have key := Miao.SearchAndMatching.jd_nash_iff hβ0 hβ1 one_pos ((nW w).1 hW) ((nF w).1 hF)
  have hfoc : (w - rU) / (r + lam) = β * (((p - w) / (r + lam) - V) + (w - rU) / (r + lam)) ↔
      (1 - β) * (-rU + 1 * w) = β * 1 * (c - w) := by
    rw [eW, eF]
    constructor
    · intro h
      have : k * ((1 - β) * (-rU + 1 * w) - β * 1 * (c - w)) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 hk0.ne'
      · linarith
    · intro h; linear_combination k * h
  rw [hfoc, ← key]
  constructor
  · intro h w' h1 h2
    have := h w' ((nW w').2 h1) ((nF w').2 h2)
    rw [eW, eF, eW, eF, prod w' h1 h2, prod w ((nW w).1 hW) ((nF w).1 hF)] at this
    exact le_of_mul_le_mul_left this hk0
  · intro h w' h1 h2
    rw [eW, eF, eW, eF, prod w' ((nW w').1 h1) ((nF w').1 h2),
      prod w ((nW w).1 hW) ((nF w).1 hF)]
    exact mul_le_mul_of_nonneg_left (h w' ((nW w').1 h1) ((nF w').1 h2)) hk0.le

/-- Pissarides, (1.18), p. 16: substituting `Wᵢ` and `Jᵢ` from (1.15) and (1.14) into (1.17) with
`V = 0` gives the flow version `wᵢ = rU + β(p − rU)`. -/
theorem eq_1_18 {r lam β p wi Ji Wi U : ℝ}
    (h14 : r * Ji = p - wi - lam * Ji) (h15 : r * Wi = wi - lam * (Wi - U))
    (h17 : Wi - U = β * (Ji + Wi - 0 - U)) :
    wi = r * U + β * (p - r * U) := by
  have a1 : (r + lam) * Ji = p - wi := by linarith
  have a2 : (r + lam) * (Wi - U) = wi - r * U := by linarith
  have a3 : (1 - β) * (Wi - U) = β * Ji := by linarith
  have a4 : (1 - β) * (wi - r * U) = β * (p - wi) := by
    rw [← a1, ← a2]; linear_combination (r + lam) * a3
  linarith

/-- Pissarides, (1.19), p. 17: using (1.17) with `V = 0`, `(1 − β)(W − U) = βJ`, and the
equilibrium condition (1.7), `J = pc/q(θ)`, to substitute `W − U` out of (1.10) gives
`rU = z + β/(1 − β) pcθ`. -/
theorem eq_1_19 {r β p c z θ qθ J W U : ℝ} (hβ1 : β < 1) (hq : 0 < qθ)
    (h10 : r * U = z + θ * qθ * (W - U)) (h17 : W - U = β * (J + W - 0 - U))
    (h7 : J = p * c / qθ) :
    r * U = z + β / (1 - β) * p * c * θ := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have hWU : W - U = β / (1 - β) * J := by
    field_simp
    linarith
  rw [h10, hWU, h7]
  field_simp

/-- Pissarides, (1.20), p. 17: substituting (1.19) into (1.18) gives the aggregate wage equation
`w = (1 − β)z + βp(1 + cθ)`. -/
theorem eq_1_20 {r β p c z θ w U : ℝ} (hβ1 : β < 1) (h18 : w = r * U + β * (p - r * U))
    (h19 : r * U = z + β / (1 - β) * p * c * θ) :
    w = (1 - β) * z + β * p * (1 + c * θ) := by
  have h1β : (1 - β) ≠ 0 := by linarith
  rw [h18, h19]
  field_simp
  ring

/-- Pissarides, pp. 11–17: the steady-state asset equations (1.6) with free entry `V = 0`, (1.8),
(1.10), (1.11) and the sharing rule (1.17) imply the job creation condition (1.9), the reservation
wage (1.19) and the wage equation (1.20). -/
theorem wages_steadyState_system {r lam β p c z θ qθ w J W U : ℝ}
    (hβ1 : β < 1) (hq : 0 < qθ)
    (h6 : r * 0 = -(p * c) + qθ * (J - 0)) (h8 : r * J = p - w - lam * J)
    (h10 : r * U = z + θ * qθ * (W - U)) (h11 : r * W = w + lam * (U - W))
    (h17 : W - U = β * (J + W - 0 - U)) :
    p - w - (r + lam) * (p * c) / qθ = 0 ∧ r * U = z + β / (1 - β) * p * c * θ ∧
      w = (1 - β) * z + β * p * (1 + c * θ) := by
  have h7 := (eq_1_7 hq).1 h6
  have h15 : r * W = w - lam * (W - U) := by linarith
  have h18 := eq_1_18 h8 h15 h17
  have h19 := eq_1_19 hβ1 hq h10 h17 h7
  exact ⟨(eq_1_9 h7).1 h8, h19, eq_1_20 hβ1 h18 h19⟩

/-- Pissarides, p. 17: the wage curve `θ ↦ (1 − β)z + βp(1 + cθ)` is upward sloping in `(θ, w)`
space (for `β, p, c > 0`): "a higher `θ` ... leads to a higher wage rate". -/
theorem wages_wageCurve_mono {β p c z : ℝ} (hβ : 0 < β) (hp : 0 < p) (hc : 0 < c) :
    StrictMono (fun θ : ℝ => (1 - β) * z + β * p * (1 + c * θ)) := by
  intro x y hxy
  have : 0 < β * p * c := by positivity
  simp only
  nlinarith

/-- Pissarides, p. 17: "for given vacancies, a downward-sloping relation between wages and
unemployment": with `v > 0` fixed, `u ↦ (1 − β)z + βp(1 + cv/u)` is strictly decreasing on
`u > 0`. -/
theorem wages_wageCurve_u {β p c z v : ℝ} (hβ : 0 < β) (hp : 0 < p) (hc : 0 < c) (hv : 0 < v) :
    StrictAntiOn (fun u : ℝ => (1 - β) * z + β * p * (1 + c * (v / u))) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have h1 : v / y < v / x := div_lt_div_of_pos_left hv hx hxy
  have : 0 < β * p * c := by positivity
  simp only
  nlinarith

/-- Pissarides, p. 14: "a sufficient condition for [`w ≥ z`] is `p ≥ z`": under (1.20), with
`θ ≥ 0`, `c ≥ 0`, `p > 0` and `β ≥ 0`, `p ≥ z` implies `w ≥ z`. -/
theorem wages_w_ge_z {β p c z θ : ℝ} (hβ0 : 0 ≤ β) (hp : 0 < p) (hc : 0 ≤ c)
    (hθ : 0 ≤ θ) (hpz : z ≤ p) :
    z ≤ (1 - β) * z + β * p * (1 + c * θ) := by
  have : 0 ≤ β * (p * c * θ) := by positivity
  nlinarith

/-- Pissarides, p. 18: "From (1.14) and (1.20) it follows that the product `p` must be strictly
greater than the worker's nonmarket return, `z`, and labor's share `β` must be strictly less than
1": if the firm's surplus `J = (p − w)/(r + λ)` is positive with `w` given by (1.20), `θ ≥ 0`,
`p, c > 0` and `0 ≤ β ≤ 1`, then `z < p` and `β < 1`. -/
theorem wages_surplus_requires {r lam β p c z θ w J : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hp : 0 < p) (hc : 0 < c) (hθ : 0 ≤ θ) (hJ : 0 < J)
    (h14 : (r + lam) * J = p - w) (h20 : w = (1 - β) * z + β * p * (1 + c * θ)) :
    z < p ∧ β < 1 := by
  have hpos : 0 < (1 - β) * (p - z) - β * (p * c * θ) := by
    have : 0 < (r + lam) * J := mul_pos hrl hJ
    rw [h14, h20] at this; linarith
  have hb : 0 ≤ β * (p * c * θ) := by positivity
  have hβ : β < 1 := by
    rcases hβ1.lt_or_eq with h | h
    · exact h
    · rw [h] at hpos hb; linarith
  refine ⟨?_, hβ⟩
  by_contra hcon
  have : (1 - β) * (p - z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

/-- Pissarides, pp. 17–18: under the sharing rule (1.17) with `V = 0` and `β < 1`, the worker's
surplus is `W − U = βJ/(1 − β)` and the total surplus is `J + W − U = J/(1 − β)`; with `J > 0`
the worker's surplus is strictly positive iff `β > 0`, and `β = 0` is feasible with `W = U` (the
firm takes the entire surplus). -/
theorem wages_worker_surplus {β J W U : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hJ : 0 < J)
    (h17 : W - U = β * (J + W - 0 - U)) :
    W - U = β / (1 - β) * J ∧ J + (W - U) = J / (1 - β) ∧ (0 < W - U ↔ 0 < β) ∧
      (β = 0 → W = U) := by
  have h1β : 0 < 1 - β := by linarith
  have hWU : W - U = β / (1 - β) * J := by
    field_simp
    linarith
  refine ⟨hWU, ?_, ?_, fun h => ?_⟩
  · rw [hWU]; field_simp; ring
  · rw [hWU]
    constructor
    · intro h
      rcases hβ0.lt_or_eq with hb | hb
      · exact hb
      · rw [← hb] at h; simp at h
    · intro hb; positivity
  · rw [h] at hWU; simp at hWU; linarith

end Pissarides.LaborMarket
