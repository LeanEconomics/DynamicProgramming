/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISSearchIntensity.Matching
import PISLaborMarket.Values
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# §§5.2–5.3: the choice of search intensity and of job advertising

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §5.2, pp. 126–129, and §5.3,
pp. 129–131. Both choices have the same structure: an agent whose Poisson rate is linear in its
own intensity `x`, `kx`, pays a flow cost `C(x)` and has the asset equation
`rV = y − C(x) + kx(X − V)`, with the value `X` of the other state taken as given. For the worker
`x = sᵢ`, `y = z`, `C = σ(·, z)`, `X = W`, `k = m(su, av)/(su)`; for the firm `x = aⱼ`, `y = 0`,
`C = pc(·)`, `X = J`, `k = m(su, av)/(av)`.

* `choice_value`, `choice_value_eq`, `choice_value_hasDerivAt`: the value
  `V(x) = (y − C(x) + kxX)/(r + kx)` and its derivative `(−C′(x) + k(X − V(x)))/(r + kx)`.
* `choice_optimum_iff`, `choice_optimum_unique`: for convex `C` the first-order condition
  `−C′(x) + k(X − V(x)) = 0` holds iff `x` maximises `V`; for strictly convex `C` the maximiser is
  unique. `choice_linear`, `choice_linear_foc`, `choice_linear_example`: with linear cost
  (`σ_ss = 0`, allowed by (5.9)) `V` is constant or strictly monotone, and if the first-order
  condition holds anywhere every intensity is optimal, so (5.11) has no unique solution.
* Worker: (5.10)–(5.14) (`eq_5_10`, `eq_5_11`, `eq_5_12`, `eq_5_13`, `eq_5_14`); `choice_psi`:
  (5.14) multiplied by `r + λ + qʷ` is `ψ(s) = k(w − z + σ(s)) − σ′(s)(r + λ + ks) = 0`
  (`choice_psi_iff`), and `ψ` is strictly decreasing when `σ_ss > 0` (`choice_psi_strictAnti`).
* Partial statics of the solution of (5.14) (p. 128): it rises with `w`
  (`choice_statics_y`), falls with `r` and `λ` (`choice_statics_R`), rises with the rate per
  unit of search `k` (`choice_statics_k`), hence with `θ` and `a` (`choice_statics_theta`,
  `choice_statics_a`); it falls with `z` when `σ_sz ≥ 0` AND `σ_z ≤ 1`
  (`choice_statics_z`), and `choice_statics_z_counter` shows that `σ_sz ≥ 0` alone does not
  suffice.
* Firm: (5.15)–(5.22) (`eq_5_16`, `eq_5_17`, `eq_5_18`, `eq_5_19`, `eq_5_20`, `eq_5_21`,
  `eq_5_22`); partial statics of (5.20) in `p` (`choice_firm_statics_p`) and, through the generic
  results, in `w`, `r`, `λ`, `s`, `θ`; with free entry the advertising rule `c′(a)a = c(a)` has at
  most one solution (`choice_adv_unique`) and minimises the cost per efficiency unit `c(a)/a`
  (`choice_adv_min`).

Departures. The cost assumptions (5.9) and (5.15) are imposed as convexity on `x > 0` with a
derivative there; `σ_ss > 0` is strict convexity. The partial statics are statements about the
solution of the optimality condition holding the market variables (including the averages `s`,
`a`) fixed. (5.20) uses `rJ = p − w + λ(V − J)`, which is Ch. 1's (1.7)–(1.8) when `V = 0`.
-/

namespace Pissarides.SearchIntensity

open Miao.SearchAndMatching Filter Topology

/-- Pissarides, (5.10) and (5.16), pp. 127 and 129: the value `V(x) = (y − C(x) + kxX)/(r + kx)`
of an agent searching with intensity `x` at rate `kx`, flow income `y`, flow cost `C(x)` and value
`X` of a match. -/
noncomputable def choice_value (r y k X : ℝ) (C : ℝ → ℝ) (x : ℝ) : ℝ :=
  (y - C x + k * x * X) / (r + k * x)

/-- Pissarides, (5.10), p. 127: `V` solves the asset equation `rV = y − C(x) + kx(X − V)` iff it
is `choice_value`. -/
theorem choice_value_eq {r y k X V : ℝ} {C : ℝ → ℝ} {x : ℝ} (h : r + k * x ≠ 0) :
    r * V = y - C x + k * x * (X - V) ↔ V = choice_value r y k X C x := by
  rw [choice_value, eq_div_iff h]
  constructor <;> intro h' <;> linarith

/-- Pissarides, (5.11), p. 127: the derivative of the value in the own intensity,
`V′(x) = (−C′(x) + k(X − V(x)))/(r + kx)`. -/
theorem choice_value_hasDerivAt {r y k X x c' : ℝ} {C : ℝ → ℝ} (h : r + k * x ≠ 0)
    (hC : HasDerivAt C c' x) :
    HasDerivAt (choice_value r y k X C) ((-c' + k * (X - choice_value r y k X C x)) /
      (r + k * x)) x := by
  have hN : HasDerivAt (fun t ↦ y - C t + k * t * X) (-c' + k * X) x := by
    have h1 := ((hasDerivAt_const x y).sub hC).add
      (((hasDerivAt_id x).const_mul k).mul_const X)
    convert h1 using 1
    · funext t; simp only [Pi.add_apply, Pi.sub_apply, id]
    · ring
  have hD : HasDerivAt (fun t ↦ r + k * t) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).const_add r
  have hq := hN.div hD h
  have e : ((-c' + k * X) * (r + k * x) - (y - C x + k * x * X) * k) / (r + k * x) ^ 2 =
      (-c' + k * (X - choice_value r y k X C x)) / (r + k * x) := by
    rw [choice_value]
    field_simp
    ring
  rw [e] at hq
  exact hq

/-- Pissarides, (5.9), p. 127: a convex differentiable cost lies above its tangent lines,
`C(x₀) + C′(x₀)(x − x₀) ≤ C(x)` on `x, x₀ > 0`. -/
theorem choice_tangent {C : ℝ → ℝ} {x₀ x c' : ℝ} (hC : ConvexOn ℝ (Set.Ioi 0) C)
    (hx₀ : 0 < x₀) (hx : 0 < x) (hd : HasDerivAt C c' x₀) : C x₀ + c' * (x - x₀) ≤ C x := by
  rcases lt_trichotomy x₀ x with h | h | h
  · have hs := hC.le_slope_of_hasDerivAt hx₀ hx h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at hs
    linarith
  · rw [h]; simp
  · have hs := hC.slope_le_of_hasDerivAt hx hx₀ h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at hs
    linarith

/-- Pissarides, p. 128 (`σ_ss > 0`): a strictly convex cost lies strictly above its tangent lines
away from the point of tangency. -/
theorem choice_tangent_strict {C : ℝ → ℝ} {x₀ x c' : ℝ} (hC : StrictConvexOn ℝ (Set.Ioi 0) C)
    (hx₀ : 0 < x₀) (hx : 0 < x) (hne : x ≠ x₀) (hd : HasDerivAt C c' x₀) :
    C x₀ + c' * (x - x₀) < C x := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hs := hC.slope_lt_of_hasDerivAt hx hx₀ h hd
    rw [slope_def_field, div_lt_iff₀ (by linarith)] at hs
    linarith
  · have hs := hC.lt_slope_of_hasDerivAt hx₀ hx h hd
    rw [slope_def_field, lt_div_iff₀ (by linarith)] at hs
    linarith

/-- Pissarides, p. 128 (`σ_ss ≥ 0`, resp. `> 0`): the marginal cost of a convex cost is
nondecreasing, and strictly increasing for a strictly convex cost. -/
theorem choice_deriv_mono {C C' : ℝ → ℝ} {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx : x₁ < x₂)
    (hd : ∀ x, 0 < x → HasDerivAt C (C' x) x) :
    (ConvexOn ℝ (Set.Ioi 0) C → C' x₁ ≤ C' x₂) ∧
      (StrictConvexOn ℝ (Set.Ioi 0) C → C' x₁ < C' x₂) := by
  have hx₂ : (0 : ℝ) < x₂ := by linarith
  refine ⟨fun hC ↦ ?_, fun hC ↦ ?_⟩
  · exact (hC.le_slope_of_hasDerivAt hx₁ hx₂ hx (hd x₁ hx₁)).trans
      (hC.slope_le_of_hasDerivAt hx₁ hx₂ hx (hd x₂ hx₂))
  · exact (hC.lt_slope_of_hasDerivAt hx₁ hx₂ hx (hd x₁ hx₁)).trans
      (hC.slope_lt_of_hasDerivAt hx₁ hx₂ hx (hd x₂ hx₂))

/-- Pissarides, (5.11), p. 127 (sufficiency): with a convex cost, an intensity `x₀ > 0` at which
`−C′(x₀) + k(X − V(x₀)) = 0` maximises the value over all `x > 0`. -/
theorem choice_optimum {r y k X x₀ c' : ℝ} {C : ℝ → ℝ} (hr : 0 < r) (hk : 0 ≤ k)
    (hC : ConvexOn ℝ (Set.Ioi 0) C) (hx₀ : 0 < x₀) (hd : HasDerivAt C c' x₀)
    (hfoc : -c' + k * (X - choice_value r y k X C x₀) = 0) :
    ∀ x, 0 < x → choice_value r y k X C x ≤ choice_value r y k X C x₀ := by
  intro x hx
  set V₀ := choice_value r y k X C x₀ with hV₀
  have hD₀ : 0 < r + k * x₀ := by positivity
  have hD : 0 < r + k * x := by positivity
  have hdef : y - C x₀ + k * x₀ * X = V₀ * (r + k * x₀) := by
    rw [hV₀, choice_value]; field_simp
  have ht := choice_tangent hC hx₀ hx hd
  rw [choice_value, div_le_iff₀ hD]
  have hc' : c' = k * (X - V₀) := by linarith
  rw [hc'] at ht
  nlinarith

/-- Pissarides, p. 128: "the optimum in (5.11) is unique because the cost ... is increasing at the
margin": with a strictly convex cost (`σ_ss > 0`) every other intensity gives a strictly lower
value. -/
theorem choice_optimum_unique {r y k X x₀ c' : ℝ} {C : ℝ → ℝ} (hr : 0 < r) (hk : 0 ≤ k)
    (hC : StrictConvexOn ℝ (Set.Ioi 0) C) (hx₀ : 0 < x₀) (hd : HasDerivAt C c' x₀)
    (hfoc : -c' + k * (X - choice_value r y k X C x₀) = 0) :
    ∀ x, 0 < x → x ≠ x₀ → choice_value r y k X C x < choice_value r y k X C x₀ := by
  intro x hx hne
  set V₀ := choice_value r y k X C x₀ with hV₀
  have hD₀ : 0 < r + k * x₀ := by positivity
  have hD : 0 < r + k * x := by positivity
  have hdef : y - C x₀ + k * x₀ * X = V₀ * (r + k * x₀) := by
    rw [hV₀, choice_value]; field_simp
  have ht := choice_tangent_strict hC hx₀ hx hne hd
  rw [choice_value, div_lt_iff₀ hD]
  have hc' : c' = k * (X - V₀) := by linarith
  rw [hc'] at ht
  nlinarith

/-- Pissarides, (5.11), p. 127: with a convex cost the first-order condition
`−C′(x₀) + k(X − V(x₀)) = 0` is necessary and sufficient for `x₀ > 0` to maximise the value. -/
theorem choice_optimum_iff {r y k X x₀ c' : ℝ} {C : ℝ → ℝ} (hr : 0 < r) (hk : 0 ≤ k)
    (hC : ConvexOn ℝ (Set.Ioi 0) C) (hx₀ : 0 < x₀) (hd : HasDerivAt C c' x₀) :
    (∀ x, 0 < x → choice_value r y k X C x ≤ choice_value r y k X C x₀) ↔
      -c' + k * (X - choice_value r y k X C x₀) = 0 := by
  refine ⟨fun hmax ↦ ?_, choice_optimum hr hk hC hx₀ hd⟩
  have hD₀ : 0 < r + k * x₀ := by positivity
  have hloc : IsLocalMax (choice_value r y k X C) x₀ := by
    filter_upwards [Ioi_mem_nhds hx₀] with x hx
    exact hmax x hx
  have h0 := hloc.hasDerivAt_eq_zero (choice_value_hasDerivAt hD₀.ne' hd)
  rwa [div_eq_zero_iff, or_iff_left hD₀.ne'] at h0

/-- Pissarides, (5.9) and p. 128 (the degenerate case `σ_ss = 0`): with a linear cost
`C(x) = c₀ + c₁x` the value is constant or strictly monotone on `x > 0`, since
`V(x₂) − V(x₁) = (x₂ − x₁)((kX − c₁)r − (y − c₀)k)/((r + kx₁)(r + kx₂))`. -/
theorem choice_linear {r y k X c₀ c₁ : ℝ} (hr : 0 < r) (hk : 0 ≤ k) :
    (∀ x, 0 < x → choice_value r y k X (fun t ↦ c₀ + c₁ * t) x =
        choice_value r y k X (fun t ↦ c₀ + c₁ * t) 1) ∨
      StrictMonoOn (choice_value r y k X (fun t ↦ c₀ + c₁ * t)) (Set.Ioi 0) ∨
      StrictAntiOn (choice_value r y k X (fun t ↦ c₀ + c₁ * t)) (Set.Ioi 0) := by
  set g := (k * X - c₁) * r - (y - c₀) * k with hg
  have key : ∀ x₁ x₂ : ℝ, 0 < x₁ → 0 < x₂ →
      choice_value r y k X (fun t ↦ c₀ + c₁ * t) x₂ -
        choice_value r y k X (fun t ↦ c₀ + c₁ * t) x₁ =
        (x₂ - x₁) * g / ((r + k * x₁) * (r + k * x₂)) := by
    intro x₁ x₂ h₁ h₂
    have : 0 < r + k * x₁ := by positivity
    have : 0 < r + k * x₂ := by positivity
    simp only [choice_value, hg]
    field_simp
    ring
  rcases lt_trichotomy g 0 with hg0 | hg0 | hg0
  · refine Or.inr (Or.inr fun x₁ h₁ x₂ h₂ h ↦ ?_)
    have h₁' : (0 : ℝ) < x₁ := h₁
    have h₂' : (0 : ℝ) < x₂ := h₂
    have hk := key x₁ x₂ h₁' h₂'
    have : (x₂ - x₁) * g / ((r + k * x₁) * (r + k * x₂)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hg0) (by positivity)
    linarith
  · refine Or.inl fun x hx ↦ ?_
    have hk := key 1 x one_pos hx
    rw [hg0, mul_zero, zero_div] at hk
    linarith
  · refine Or.inr (Or.inl fun x₁ h₁ x₂ h₂ h ↦ ?_)
    have h₁' : (0 : ℝ) < x₁ := h₁
    have h₂' : (0 : ℝ) < x₂ := h₂
    have hk := key x₁ x₂ h₁' h₂'
    have : 0 < (x₂ - x₁) * g / ((r + k * x₁) * (r + k * x₂)) :=
      div_pos (mul_pos (by linarith) hg0) (by positivity)
    linarith

/-- Pissarides, p. 128 (the degenerate case `σ_ss = 0`): with a linear cost, if the first-order
condition (5.11) holds at one intensity then the value is the same at every intensity, so every
`x > 0` is optimal and the optimum is not unique. -/
theorem choice_linear_foc {r y k X c₀ c₁ x₀ : ℝ} (hr : 0 < r) (hk : 0 ≤ k) (hx₀ : 0 < x₀)
    (hfoc : -c₁ + k * (X - choice_value r y k X (fun t ↦ c₀ + c₁ * t) x₀) = 0) :
    ∀ x, 0 < x → choice_value r y k X (fun t ↦ c₀ + c₁ * t) x =
      choice_value r y k X (fun t ↦ c₀ + c₁ * t) x₀ := by
  intro x hx
  set V₀ := choice_value r y k X (fun t ↦ c₀ + c₁ * t) x₀ with hV₀
  have hD₀ : 0 < r + k * x₀ := by positivity
  have hD : 0 < r + k * x := by positivity
  have hdef : y - (c₀ + c₁ * x₀) + k * x₀ * X = V₀ * (r + k * x₀) := by
    rw [hV₀, choice_value]; field_simp
  rw [choice_value, div_eq_iff hD.ne']
  have hc : c₁ = k * (X - V₀) := by linarith
  rw [hc] at hdef ⊢
  linarith

/-- Pissarides, (5.9) and p. 128 (counterexample to uniqueness when only `σ_ss ≥ 0`): the cost
`σ(s) = s` satisfies (5.9) (`σ_s = 1 > 0`, `σ_ss = 0`); with `r = 1`, `k = 1`, `z = 1`, `W = 2`
the value is `U(s) = 1` for every `s > 0`, and the first-order condition (5.11) holds at every
`s`: every intensity is optimal. -/
theorem choice_linear_example :
    ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ 0 + 1 * t) ∧
      ∀ x : ℝ, 0 < x → choice_value 1 1 1 2 (fun t ↦ 0 + 1 * t) x = 1 ∧
        -1 + 1 * (2 - choice_value 1 1 1 2 (fun t ↦ 0 + 1 * t) x) = 0 := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · refine ⟨convex_Ioi 0, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith
  · have hv : choice_value 1 1 1 2 (fun t ↦ 0 + 1 * t) x = 1 := by
      have : (1 : ℝ) + 1 * x ≠ 0 := by positivity
      simp only [choice_value]
      field_simp
      ring
    refine ⟨hv, ?_⟩
    rw [hv]; norm_num

/-- Pissarides, (5.10), p. 127: the unemployed worker's asset equation
`rUᵢ = z − σ(sᵢ) + qᵢʷ(W − Uᵢ)` with `qᵢʷ` from (5.2) has the solution
`Uᵢ = (z − σ(sᵢ) + ksᵢW)/(r + ksᵢ)`, `k = m(su, av)/(su)`. -/
theorem eq_5_10 (MF : DMMatchingFn) {r z W U si s a u v : ℝ} {σ : ℝ → ℝ}
    (h : r + MF.M (s * u) (a * v) / (s * u) * si ≠ 0) :
    r * U = z - σ si + matching_qwi MF si s a u v * (W - U) ↔
      U = choice_value r z (MF.M (s * u) (a * v) / (s * u)) W σ si := by
  rw [(eq_5_2 MF si s a u v).1, ← choice_value_eq h]
  constructor <;> intro h' <;> linarith

/-- Pissarides, (5.11), p. 127: with a convex search cost, the intensity `sᵢ > 0` maximises
`Uᵢ` iff `−σ_s(sᵢ) + (∂qᵢʷ/∂sᵢ)(W − Uᵢ) = 0`, where `∂qᵢʷ/∂sᵢ = m(su, av)/(su)` (`eq_5_2`). -/
theorem eq_5_11 (MF : DMMatchingFn) {r z W si s a u v σs : ℝ} {σ : ℝ → ℝ} (hr : 0 < r)
    (hs : 0 < s) (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) (hσ : ConvexOn ℝ (Set.Ioi 0) σ)
    (hsi : 0 < si) (hd : HasDerivAt σ σs si) :
    (∀ x, 0 < x → choice_value r z (MF.M (s * u) (a * v) / (s * u)) W σ x ≤
        choice_value r z (MF.M (s * u) (a * v) / (s * u)) W σ si) ↔
      -σs + MF.M (s * u) (a * v) / (s * u) *
        (W - choice_value r z (MF.M (s * u) (a * v) / (s * u)) W σ si) = 0 := by
  have hk : 0 ≤ MF.M (s * u) (a * v) / (s * u) :=
    (div_pos (MF.pos _ _ (mul_pos hs hu) (mul_pos ha hv)) (mul_pos hs hu)).le
  exact choice_optimum_iff hr hk hσ hsi hd

/-- Pissarides, (5.12), p. 128: at `sᵢ = s`, `∂qᵢʷ/∂sᵢ = qʷ(s, a, θ)/s`, `θ = v/u`. -/
theorem eq_5_12 (MF : DMMatchingFn) {s a u v : ℝ} (hs : 0 < s) (ha : 0 < a) (hu : 0 < u)
    (hv : 0 < v) :
    HasDerivAt (fun x ↦ matching_qwi MF x s a u v) (matching_qw MF s a (v / u) / s) s := by
  have h := (eq_5_2 MF s s a u v).2
  have e : MF.M (s * u) (a * v) / (s * u) = matching_qw MF s a (v / u) / s := by
    rw [← (eq_5_4 MF hs ha hu hv).2]
    field_simp
  rwa [e] at h

/-- Pissarides, (5.13), p. 128: from `rU = z − σ + qʷ(W − U)` and `rW = w + λ(U − W)`,
`W − U = (w − z + σ)/(r + λ + qʷ)` (Ch. 1 (1.12)–(1.13), `eq_1_12_13`, with income `z − σ`). -/
theorem eq_5_13 {r lam z σ w qw U W : ℝ} (hs : 0 < r + lam + qw)
    (h10 : r * U = z - σ + qw * (W - U)) (h11 : r * W = w + lam * (U - W)) :
    W - U = (w - z + σ) / (r + lam + qw) := by
  have h := (Pissarides.LaborMarket.eq_1_12_13 hs h10 h11).1
  rw [h]
  ring

/-- Pissarides, (5.14), p. 128: substituting (5.12) and (5.13) into (5.11), the optimal intensity
satisfies `−σ_s(s) + ((w − z + σ(s))/(r + λ + qʷ)) qʷ/s = 0`. -/
theorem eq_5_14 {r lam z σ σs w qw s U W : ℝ} (hs : 0 < r + lam + qw)
    (h10 : r * U = z - σ + qw * (W - U)) (h11 : r * W = w + lam * (U - W)) :
    -σs + qw / s * (W - U) = 0 ↔ -σs + (w - z + σ) / (r + lam + qw) * (qw / s) = 0 := by
  rw [eq_5_13 hs h10 h11]
  constructor <;> intro h <;> linarith

/-- Pissarides, (5.14) and (5.20), pp. 128 and 130: the optimality condition multiplied by
`R + kx`, `ψ(x) = k(y + C(x)) − C′(x)(R + kx)`; for the worker `y = w − z`, `C = σ`,
`R = r + λ`, `k = qʷ/s`. -/
noncomputable def choice_psi (R y k : ℝ) (C C' : ℝ → ℝ) (x : ℝ) : ℝ :=
  k * (y + C x) - C' x * (R + k * x)

/-- Pissarides, (5.14), p. 128: with `qʷ = ks`, (5.14) holds iff `ψ(s) = 0`. -/
theorem choice_psi_iff {R y k s : ℝ} {C C' : ℝ → ℝ} (hs : 0 < s) (hD : 0 < R + k * s) :
    -C' s + (y + C s) / (R + k * s) * (k * s / s) = 0 ↔ choice_psi R y k C C' s = 0 := by
  rw [choice_psi]
  have e : -C' s + (y + C s) / (R + k * s) * (k * s / s) =
      (k * (y + C s) - C' s * (R + k * s)) / (R + k * s) := by
    field_simp
    ring
  rw [e, div_eq_zero_iff, or_iff_left hD.ne']

/-- Pissarides, p. 128: when the cost is strictly convex (`σ_ss > 0`), `ψ` is strictly decreasing
on `x > 0` (its derivative is `−C″(x)(R + kx)`), so (5.14) has at most one solution. -/
theorem choice_psi_strictAnti {R y k : ℝ} {C C' : ℝ → ℝ} (hR : 0 < R) (hk : 0 ≤ k)
    (hC : StrictConvexOn ℝ (Set.Ioi 0) C) (hd : ∀ x, 0 < x → HasDerivAt C (C' x) x) :
    StrictAntiOn (choice_psi R y k C C') (Set.Ioi 0) := by
  intro x₁ h₁ x₂ h₂ h
  have h₁' : (0 : ℝ) < x₁ := h₁
  have h₂' : (0 : ℝ) < x₂ := h₂
  have hm := (choice_deriv_mono h₁' h (fun x hx ↦ hd x hx)).2 hC
  have ht := choice_tangent hC.convexOn h₂' h₁' (hd x₂ h₂')
  simp only [choice_psi]
  have e1 : 0 ≤ k * (x₁ * (C' x₂ - C' x₁)) := mul_nonneg hk (mul_nonneg h₁'.le (by linarith))
  have e2 : 0 ≤ k * (C x₁ - C x₂ - C' x₂ * (x₁ - x₂)) := mul_nonneg hk (by linarith)
  nlinarith

/-- Pissarides, p. 128: the comparison principle behind the partial statics. If `Ψ` is strictly
decreasing on `x > 0`, `Ψ(x₂) = 0` and `Ψ(x₁) > 0`, then `x₁ < x₂`. -/
theorem choice_root_lt {Ψ : ℝ → ℝ} {x₁ x₂ : ℝ} (hΨ : StrictAntiOn Ψ (Set.Ioi 0)) (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂) (h₂ : Ψ x₂ = 0) (h₁ : 0 < Ψ x₁) : x₁ < x₂ := by
  by_contra hc
  rcases (not_lt.mp hc).lt_or_eq with h | h
  · have := hΨ hx₂ hx₁ h; linarith
  · rw [h] at h₂; linarith

/-- Pissarides, p. 128: the solution of (5.14) rises with the net return `y = w − z`, so "an
increase in the wage increases search intensity" (and, for the firm's (5.20) with `y = p − w`,
a lower wage raises advertising, p. 130). -/
theorem choice_statics_y {R k y₁ y₂ x₁ x₂ : ℝ} {C C' : ℝ → ℝ} (hR : 0 < R) (hk : 0 < k)
    (hC : StrictConvexOn ℝ (Set.Ioi 0) C) (hd : ∀ x, 0 < x → HasDerivAt C (C' x) x)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hy : y₁ < y₂) (h₁ : choice_psi R y₁ k C C' x₁ = 0)
    (h₂ : choice_psi R y₂ k C C' x₂ = 0) : x₁ < x₂ := by
  refine choice_root_lt (choice_psi_strictAnti hR hk.le hC hd) hx₁ hx₂ h₂ ?_
  simp only [choice_psi] at h₁ ⊢
  nlinarith

/-- Pissarides, pp. 128 and 130: the solution of (5.14) (and of (5.20)) falls when the rate of
discount `r` or of job loss `λ` rises, i.e. when `R = r + λ` rises (given `C′ > 0`). -/
theorem choice_statics_R {R₁ R₂ k y x₁ x₂ : ℝ} {C C' : ℝ → ℝ} (hR : 0 < R₁) (hk : 0 ≤ k)
    (hC : StrictConvexOn ℝ (Set.Ioi 0) C) (hd : ∀ x, 0 < x → HasDerivAt C (C' x) x)
    (hpos : ∀ x, 0 < x → 0 < C' x) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hRR : R₁ < R₂)
    (h₁ : choice_psi R₁ y k C C' x₁ = 0) (h₂ : choice_psi R₂ y k C C' x₂ = 0) : x₂ < x₁ := by
  refine choice_root_lt (choice_psi_strictAnti hR hk hC hd) hx₂ hx₁ h₁ ?_
  have hc := hpos x₂ hx₂
  simp only [choice_psi] at h₂ ⊢
  nlinarith

/-- Pissarides, pp. 128–130: the solution of (5.14) (and of (5.20)) rises with the rate `k` per
efficiency unit of search, since at a solution `y + C(x) − C′(x)x = C′(x)R/k > 0`. -/
theorem choice_statics_k {R k₁ k₂ y x₁ x₂ : ℝ} {C C' : ℝ → ℝ} (hR : 0 < R) (hk : 0 < k₁)
    (hC : StrictConvexOn ℝ (Set.Ioi 0) C) (hd : ∀ x, 0 < x → HasDerivAt C (C' x) x)
    (hpos : ∀ x, 0 < x → 0 < C' x) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hkk : k₁ < k₂)
    (h₁ : choice_psi R y k₁ C C' x₁ = 0) (h₂ : choice_psi R y k₂ C C' x₂ = 0) : x₁ < x₂ := by
  refine choice_root_lt (choice_psi_strictAnti hR (by linarith) hC hd) hx₁ hx₂ h₂ ?_
  have hc := hpos x₁ hx₁
  simp only [choice_psi] at h₁ ⊢
  have hpsi : 0 < k₂ * (y + C x₁) - C' x₁ * (R + k₂ * x₁) := by
    have e2 : (k₂ * (y + C x₁) - C' x₁ * (R + k₂ * x₁)) * k₁ = (k₂ - k₁) * (C' x₁ * R) := by
      linear_combination k₂ * h₁
    have : 0 < (k₂ - k₁) * (C' x₁ * R) := by
      have := mul_pos hc hR
      exact mul_pos (by linarith) this
    rw [← e2] at this
    exact pos_of_mul_pos_left this hk.le
  exact hpsi

/-- Pissarides, p. 128: "an increase in labor-market tightness increases the intensity of
search": with the market intensity `s` fixed, the rate per unit of search
`k = qʷ(s, a, θ)/s` rises with `θ`, and so does the solution of (5.14). -/
theorem choice_statics_theta (MF : DMMatchingFn) {R y s a θ₁ θ₂ x₁ x₂ : ℝ} {C C' : ℝ → ℝ}
    (hR : 0 < R) (hs : 0 < s) (ha : 0 < a) (hθ : 0 < θ₁) (hθθ : θ₁ < θ₂)
    (hC : StrictConvexOn ℝ (Set.Ioi 0) C) (hd : ∀ x, 0 < x → HasDerivAt C (C' x) x)
    (hpos : ∀ x, 0 < x → 0 < C' x) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (h₁ : choice_psi R y (matching_qw MF s a θ₁ / s) C C' x₁ = 0)
    (h₂ : choice_psi R y (matching_qw MF s a θ₂ / s) C C' x₂ = 0) : x₁ < x₂ :=
  choice_statics_k hR (div_pos (MF.pos _ _ hs (mul_pos ha hθ)) hs) hC hd hpos hx₁ hx₂
    (div_lt_div_of_pos_right ((matching_qw_mono MF hs ha hθ).2.2 θ₂ hθθ) hs) h₁ h₂

/-- Pissarides, p. 129: "the effect of job advertising on intensity": with `s` and `θ` fixed,
`k = qʷ(s, a, θ)/s` rises with `a`, and so does the solution of (5.14). -/
theorem choice_statics_a (MF : DMMatchingFn) {R y s a₁ a₂ θ x₁ x₂ : ℝ} {C C' : ℝ → ℝ}
    (hR : 0 < R) (hs : 0 < s) (ha : 0 < a₁) (hθ : 0 < θ) (haa : a₁ < a₂)
    (hC : StrictConvexOn ℝ (Set.Ioi 0) C) (hd : ∀ x, 0 < x → HasDerivAt C (C' x) x)
    (hpos : ∀ x, 0 < x → 0 < C' x) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (h₁ : choice_psi R y (matching_qw MF s a₁ θ / s) C C' x₁ = 0)
    (h₂ : choice_psi R y (matching_qw MF s a₂ θ / s) C C' x₂ = 0) : x₁ < x₂ :=
  choice_statics_k hR (div_pos (MF.pos _ _ hs (mul_pos ha hθ)) hs) hC hd hpos hx₁ hx₂
    (div_lt_div_of_pos_right ((matching_qw_mono MF hs ha hθ).2.1 a₂ haa) hs) h₁ h₂

/-- Pissarides, p. 128 (corrected): "an increase in unemployment income has the opposite effect
(under the assumption `σ_sz ≥ 0`)". The solution of (5.14), with cost `σ(s, z)`, does not rise
with `z` provided `σ_sz ≥ 0` (here: `σ_s(s, z₁) ≤ σ_s(s, z₂)`) AND `σ_z ≤ 1`
(`σ(s, z₂) − σ(s, z₁) ≤ z₂ − z₁`); it strictly falls if either inequality is strict at `s₂`. -/
theorem choice_statics_z {R w k z₁ z₂ x₁ x₂ : ℝ} {σ σs : ℝ → ℝ → ℝ} (hR : 0 < R) (hk : 0 < k)
    (hσ : StrictConvexOn ℝ (Set.Ioi 0) (fun s ↦ σ s z₁))
    (hd : ∀ x, 0 < x → HasDerivAt (fun s ↦ σ s z₁) (σs x z₁) x)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hz1 : σ x₂ z₂ - σ x₂ z₁ ≤ z₂ - z₁) (hsz : σs x₂ z₁ ≤ σs x₂ z₂)
    (h₁ : choice_psi R (w - z₁) k (fun s ↦ σ s z₁) (fun s ↦ σs s z₁) x₁ = 0)
    (h₂ : choice_psi R (w - z₂) k (fun s ↦ σ s z₂) (fun s ↦ σs s z₂) x₂ = 0) :
    x₂ ≤ x₁ ∧ (σ x₂ z₂ - σ x₂ z₁ < z₂ - z₁ ∨ σs x₂ z₁ < σs x₂ z₂ → x₂ < x₁) := by
  have hanti := choice_psi_strictAnti (y := w - z₁) hR hk.le hσ hd
  have hD : 0 < R + k * x₂ := by positivity
  have hdiff : choice_psi R (w - z₂) k (fun s ↦ σ s z₂) (fun s ↦ σs s z₂) x₂ -
      choice_psi R (w - z₁) k (fun s ↦ σ s z₁) (fun s ↦ σs s z₁) x₂ =
      -k * ((z₂ - z₁) - (σ x₂ z₂ - σ x₂ z₁)) - (σs x₂ z₂ - σs x₂ z₁) * (R + k * x₂) := by
    simp only [choice_psi]; ring
  have hle : -k * ((z₂ - z₁) - (σ x₂ z₂ - σ x₂ z₁)) - (σs x₂ z₂ - σs x₂ z₁) * (R + k * x₂) ≤ 0 := by
    have := mul_nonneg hk.le (by linarith : (0 : ℝ) ≤ (z₂ - z₁) - (σ x₂ z₂ - σ x₂ z₁))
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ σs x₂ z₂ - σs x₂ z₁) hD.le
    linarith
  have hweak : x₂ ≤ x₁ := by
    by_contra hc
    have hlt := hanti hx₁ hx₂ (not_le.mp hc)
    linarith
  refine ⟨hweak, fun hstr ↦ ?_⟩
  · have hlt :
        -k * ((z₂ - z₁) - (σ x₂ z₂ - σ x₂ z₁)) - (σs x₂ z₂ - σs x₂ z₁) * (R + k * x₂) < 0 := by
      rcases hstr with h | h
      · have := mul_pos hk (by linarith : (0 : ℝ) < (z₂ - z₁) - (σ x₂ z₂ - σ x₂ z₁))
        have := mul_nonneg (by linarith : (0 : ℝ) ≤ σs x₂ z₂ - σs x₂ z₁) hD.le
        linarith
      · have := mul_nonneg hk.le (by linarith : (0 : ℝ) ≤ (z₂ - z₁) - (σ x₂ z₂ - σ x₂ z₁))
        have := mul_pos (by linarith : (0 : ℝ) < σs x₂ z₂ - σs x₂ z₁) hD
        linarith
    rcases hweak.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at h₁
      linarith

/-- Pissarides, p. 128 (counterexample: `σ_sz ≥ 0` alone does not suffice). The cost
`σ(s, z) = 2z + s²/2` satisfies (5.9) (`σ_s = s > 0`, `σ_ss = 1`, `σ_z = 2 ≥ 0`, `σ_sz = 0`) but
`σ_z > 1`. With `r + λ = 1`, `k = 1`, `w = 1` the unique solution of (5.14) is `s = 1` at
`z = 1/2` and `s = 2` at `z = 3`: intensity rises with unemployment income. -/
theorem choice_statics_z_counter :
    (∀ z : ℝ, StrictConvexOn ℝ (Set.Ioi 0) (fun s : ℝ ↦ 2 * z + s ^ 2 / 2)) ∧
      (∀ z x : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * z + s ^ 2 / 2) x x) ∧
      choice_psi 1 (1 - 1 / 2) 1 (fun s ↦ 2 * (1 / 2) + s ^ 2 / 2) id 1 = 0 ∧
      choice_psi 1 (1 - 3) 1 (fun s ↦ 2 * 3 + s ^ 2 / 2) id 2 = 0 ∧
      (∀ x : ℝ, 0 < x → choice_psi 1 (1 - 1 / 2) 1 (fun s ↦ 2 * (1 / 2) + s ^ 2 / 2) id x = 0 →
        x = 1) ∧
      (∀ x : ℝ, 0 < x → choice_psi 1 (1 - 3) 1 (fun s ↦ 2 * 3 + s ^ 2 / 2) id x = 0 → x = 2) := by
  have hconv : ∀ z : ℝ, StrictConvexOn ℝ (Set.Ioi 0) (fun s : ℝ ↦ 2 * z + s ^ 2 / 2) := by
    intro z
    have h := (Even.strictConvexOn_pow (n := 2) even_two (by norm_num)).subset
      (Set.subset_univ (Set.Ioi (0 : ℝ))) (convex_Ioi 0)
    refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have h1 := h.2 hx hy hxy ha hb hab
    have h2 : a * (2 * z) + b * (2 * z) = 2 * z := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul] at h1 ⊢
    linarith
  have hder : ∀ z x : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * z + s ^ 2 / 2) x x := by
    intro z x
    have := ((hasDerivAt_pow 2 x).div_const 2).const_add (2 * z)
    convert this using 1
    simp
  have hroot : ∀ (z s₀ : ℝ), 0 < s₀ →
      choice_psi 1 (1 - z) 1 (fun s ↦ 2 * z + s ^ 2 / 2) id s₀ = 0 →
      ∀ x : ℝ, 0 < x → choice_psi 1 (1 - z) 1 (fun s ↦ 2 * z + s ^ 2 / 2) id x = 0 → x = s₀ := by
    intro z s₀ hs₀ h0 x hx h
    have hanti := choice_psi_strictAnti (y := 1 - z) (C' := id) one_pos zero_le_one (hconv z)
      (fun x _ ↦ hder z x)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := hanti hx hs₀ hl; linarith
    · have := hanti hs₀ hx hl; linarith
  have r1 : choice_psi 1 (1 - 1 / 2) 1 (fun s ↦ 2 * (1 / 2) + s ^ 2 / 2) id 1 = 0 := by
    norm_num [choice_psi]
  have r2 : choice_psi 1 (1 - 3) 1 (fun s ↦ 2 * 3 + s ^ 2 / 2) id 2 = 0 := by
    norm_num [choice_psi]
  exact ⟨hconv, hder, r1, r2, hroot (1 / 2) 1 one_pos r1, hroot 3 2 two_pos r2⟩

/-- Pissarides, (5.16), p. 129: the vacancy's asset equation `rVⱼ = −pc(aⱼ) + qⱼ(J − Vⱼ)` with
`qⱼ` from (5.3) has the solution `Vⱼ = (−pc(aⱼ) + κaⱼJ)/(r + κaⱼ)`, `κ = m(su, av)/(av)`. -/
theorem eq_5_16 (MF : DMMatchingFn) {r p J V aj s a u v : ℝ} {c : ℝ → ℝ}
    (h : r + MF.M (s * u) (a * v) / (a * v) * aj ≠ 0) :
    r * V = -(p * c aj) + matching_qj MF aj s a u v * (J - V) ↔
      V = choice_value r 0 (MF.M (s * u) (a * v) / (a * v)) J (fun x ↦ p * c x) aj := by
  rw [(eq_5_3 MF aj s a u v).1, ← choice_value_eq h]
  constructor <;> intro h' <;> linarith

/-- Pissarides, (5.15), p. 129: `p > 0` times a strictly convex advertising cost is strictly
convex. -/
theorem choice_strictConvex_mul {p : ℝ} {c : ℝ → ℝ} (hp : 0 < p)
    (hc : StrictConvexOn ℝ (Set.Ioi 0) c) : StrictConvexOn ℝ (Set.Ioi 0) (fun x ↦ p * c x) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := hc.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  nlinarith

/-- Pissarides, (5.17), p. 130: with a convex advertising cost, `aⱼ > 0` maximises `Vⱼ` iff
`−pc′(aⱼ) + (∂qⱼ/∂aⱼ)(J − Vⱼ) = 0`, where `∂qⱼ/∂aⱼ = κ = m(su, av)/(av)` (`eq_5_3`). -/
theorem eq_5_17 {r p J κ aj c' : ℝ} {c : ℝ → ℝ} (hr : 0 < r) (hp : 0 < p) (hκ : 0 ≤ κ)
    (hc : ConvexOn ℝ (Set.Ioi 0) c) (haj : 0 < aj) (hd : HasDerivAt c c' aj) :
    (∀ x, 0 < x → choice_value r 0 κ J (fun x ↦ p * c x) x ≤
        choice_value r 0 κ J (fun x ↦ p * c x) aj) ↔
      -(p * c') + κ * (J - choice_value r 0 κ J (fun x ↦ p * c x) aj) = 0 := by
  have hc' : ConvexOn ℝ (Set.Ioi 0) (fun x ↦ p * c x) := by
    simpa [smul_eq_mul] using hc.smul hp.le
  exact choice_optimum_iff hr hκ hc' haj (hd.const_mul p)

/-- Pissarides, (5.18), p. 130: at `aⱼ = a`, `∂qⱼ/∂aⱼ = q(s, a, θ)/a`, `θ = v/u`. -/
theorem eq_5_18 (MF : DMMatchingFn) {s a u v : ℝ} (hs : 0 < s) (ha : 0 < a) (hu : 0 < u)
    (hv : 0 < v) :
    HasDerivAt (fun x ↦ matching_qj MF x s a u v) (matching_q MF s a (v / u) / a) a := by
  have h := (eq_5_3 MF a s a u v).2
  have e : MF.M (s * u) (a * v) / (a * v) = matching_q MF s a (v / u) / a := by
    rw [← (eq_5_5 MF hs ha hu hv).2]
    field_simp
  rwa [e] at h

/-- Pissarides, (5.19), p. 130: by (5.18) the firm's first-order condition (5.17) at `aⱼ = a` is
`−pc′(a) + (q(s, a, θ)/a)(J − V) = 0`, and with a convex cost it characterises the optimum. -/
theorem eq_5_19 (MF : DMMatchingFn) {r p J s a u v c' : ℝ} {c : ℝ → ℝ} (hr : 0 < r)
    (hp : 0 < p) (hs : 0 < s) (ha : 0 < a) (hu : 0 < u) (hv : 0 < v)
    (hc : ConvexOn ℝ (Set.Ioi 0) c) (hd : HasDerivAt c c' a) :
    (∀ x, 0 < x → choice_value r 0 (matching_q MF s a (v / u) / a) J (fun x ↦ p * c x) x ≤
        choice_value r 0 (matching_q MF s a (v / u) / a) J (fun x ↦ p * c x) a) ↔
      -(p * c') + matching_q MF s a (v / u) / a *
        (J - choice_value r 0 (matching_q MF s a (v / u) / a) J (fun x ↦ p * c x) a) = 0 :=
  eq_5_17 hr hp (div_pos (MF.pos _ _ (div_pos hs (div_pos hv hu)) ha) ha).le hc ha hd

/-- Pissarides, (5.20), p. 130: from `rV = −pc(a) + q(J − V)` and `rJ = p − w + λ(V − J)`,
`J − V = (p − w + pc(a))/(r + λ + q)`, so (5.19) becomes
`−pc′(a) + ((p − w + pc(a))/(r + λ + q)) q/a = 0`. -/
theorem eq_5_20 {r lam p w ca c' q a J V : ℝ} (hs : 0 < r + lam + q)
    (h16 : r * V = -(p * ca) + q * (J - V)) (h8 : r * J = p - w + lam * (V - J)) :
    J - V = (p - w + p * ca) / (r + lam + q) ∧
      (-(p * c') + q / a * (J - V) = 0 ↔
        -(p * c') + (p - w + p * ca) / (r + lam + q) * (q / a) = 0) := by
  have hJV : J - V = (p - w + p * ca) / (r + lam + q) := by
    rw [eq_div_iff hs.ne']; linarith
  refine ⟨hJV, ?_⟩
  rw [hJV]
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 130: "an increase in the marginal product of labor, `p`, ... increases job
advertising". With `ψ(a) = κ(p − w + pc(a)) − pc′(a)(r + λ + κa)` (the form of (5.20)), its
solution rises with `p` when the wage is positive. -/
theorem choice_firm_statics_p {R κ w p₁ p₂ a₁ a₂ : ℝ} {c c' : ℝ → ℝ} (hR : 0 < R) (hκ : 0 < κ)
    (hw : 0 < w) (hp : 0 < p₁) (hpp : p₁ < p₂) (hc : StrictConvexOn ℝ (Set.Ioi 0) c)
    (hd : ∀ x, 0 < x → HasDerivAt c (c' x) x) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (h₁ : choice_psi R (p₁ - w) κ (fun x ↦ p₁ * c x) (fun x ↦ p₁ * c' x) a₁ = 0)
    (h₂ : choice_psi R (p₂ - w) κ (fun x ↦ p₂ * c x) (fun x ↦ p₂ * c' x) a₂ = 0) :
    a₁ < a₂ := by
  have hp₂ : 0 < p₂ := by linarith
  refine choice_root_lt (choice_psi_strictAnti hR hκ.le (choice_strictConvex_mul hp₂ hc)
    (fun x hx ↦ (hd x hx).const_mul p₂)) ha₁ ha₂ h₂ ?_
  simp only [choice_psi] at h₁ ⊢
  have e : (κ * (p₂ - w + p₂ * c a₁) - p₂ * c' a₁ * (R + κ * a₁)) * p₁ =
      κ * w * (p₂ - p₁) := by
    linear_combination p₂ * h₁
  have : 0 < κ * w * (p₂ - p₁) := mul_pos (mul_pos hκ hw) (by linarith)
  rw [← e] at this
  exact pos_of_mul_pos_left this hp.le

/-- Pissarides, (5.21), p. 131: with free entry, `Vⱼ = 0` in (5.16) gives `J = pc(aⱼ)/qⱼ`. -/
theorem eq_5_21 {r p ca qj J : ℝ} (hq : 0 < qj) :
    r * 0 = -(p * ca) + qj * (J - 0) ↔ J = p * ca / qj := by
  rw [eq_div_iff hq.ne']
  constructor <;> intro h <;> linarith

/-- Pissarides, (5.22), p. 131: with free entry (5.21) the first-order condition (5.19) at
`aⱼ = a` gives the unit-elasticity rule `c′(a)a/c(a) = 1`. -/
theorem eq_5_22 {p q a ca c' J : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hca : 0 < ca)
    (h19 : -(p * c') + q / a * (J - 0) = 0) (h21 : J = p * ca / q) : c' * a / ca = 1 := by
  rw [h21, sub_zero] at h19
  have e : q / a * (p * ca / q) = p * ca / a := by field_simp
  rw [e] at h19
  rw [div_eq_one_iff_eq hca.ne']
  have : p * (c' * a) = p * ca := by
    field_simp at h19
    linarith
  exact mul_left_cancel₀ hp.ne' this

/-- Pissarides, p. 131: with a strictly convex advertising cost the rule (5.22),
`c′(a)a = c(a)`, has at most one solution `a > 0` (`c(a) − ac′(a)` is strictly decreasing). -/
theorem choice_adv_unique {c c' : ℝ → ℝ} (hc : StrictConvexOn ℝ (Set.Ioi 0) c)
    (hd : ∀ x, 0 < x → HasDerivAt c (c' x) x) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (h₁ : c' a₁ * a₁ = c a₁) (h₂ : c' a₂ * a₂ = c a₂) : a₁ = a₂ := by
  have key : ∀ x₁ x₂ : ℝ, 0 < x₁ → x₁ < x₂ → c' x₁ * x₁ = c x₁ → c' x₂ * x₂ = c x₂ → False := by
    intro x₁ x₂ hx₁ hx h1 h2
    have hx₂ : 0 < x₂ := by linarith
    have hm := (choice_deriv_mono hx₁ hx hd).2 hc
    have ht := choice_tangent hc.convexOn hx₂ hx₁ (hd x₂ hx₂)
    nlinarith
  rcases lt_trichotomy a₁ a₂ with h | h | h
  · exact (key a₁ a₂ ha₁ h h₁ h₂).elim
  · exact h
  · exact (key a₂ a₁ ha₂ h h₂ h₁).elim

/-- Pissarides, p. 131: the firm "uses ... its level of advertising in order to minimize the
cost of each vacancy": with a convex cost, a solution of (5.22) minimises the cost per efficiency
unit `c(a)/a` over `a > 0`, independently of all market variables. -/
theorem choice_adv_min {c : ℝ → ℝ} {a₀ c' : ℝ} (hc : ConvexOn ℝ (Set.Ioi 0) c) (ha₀ : 0 < a₀)
    (hd : HasDerivAt c c' a₀) (h22 : c' * a₀ = c a₀) :
    ∀ a, 0 < a → c a₀ / a₀ ≤ c a / a := by
  intro a ha
  have ht := choice_tangent hc ha₀ ha hd
  rw [div_le_div_iff₀ ha₀ ha]
  nlinarith

end Pissarides.SearchIntensity
