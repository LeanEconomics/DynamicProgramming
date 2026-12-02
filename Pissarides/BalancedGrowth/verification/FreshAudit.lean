import PISLaborMarket.Capital
import SearchAndMatching.JDBasics
import AKMMContinuousTime.Mangasarian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import AKMMContinuousTime.SolowContinuous
import Solow1956.Growth.SolowGoldenRule
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import AKMMContinuousTime.Poisson
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §3.1: large firms

Pissarides, §3.1, pp. 68–70, and the growth version (3.22)–(3.26), p. 75. A firm with capital
`K`, employment `N`, vacancies `V`, labour-augmenting productivity `p` and a constant-returns
technology `F(K, pN)` maximises `∫_0^∞ e^{−rt}[F(K, pN) − wN − pcV − K̇ − δK]dt` (3.2) subject to
`Ṅ = q(θ)V − λN` (3.1).

* `eq_3_1_cost`, `largefirm_cost_mono`: the hiring cost is `[pc/q(θ)](Ṅ + λN)`, linear in `Ṅ`
  and increasing in tightness (p. 70).
* `eq_3_3_6`: the Euler condition (3.3) for capital is `F₁ = r + δ` (3.6).
* `largefirm_costate`, `eq_3_24`, `eq_3_7`: with `p(t) = e^{gt}p₀` (3.22) and constant `q(θ)`,
  (3.5) gives the costate `x = e^{(g − r)t}p₀c/q(θ)` and (3.4) is equivalent to
  `pF₂ − w − (r + λ − g)pc/q(θ) = 0` (the corrected (3.24); (3.7) at `g = 0`);
  `eq_3_24_printed_iff`: the printed (3.24), with `F₂` in place of `pF₂`, holds alongside it only
  when `p = 1` or `F₂ = 0`.
* `eq_3_8`: steady-state vacancies `V = λN/q(θ)`.
* `eq_3_9_11`: with constant returns, `F(K, L) = Lf(K/L)`, `F₁ = f′(k)`, `F₂ = f(k) − kf′(k)`;
  `largefirm_F1_ratio`: `F₁(K, pN) = F₁(k, 1)` (Miao's `jd_partial_homog_one`);
  `largefirm_same_ratio`: all firms choose the same `k` (p. 69).
* `eq_3_12_13`: (3.12) is (1.28) and (3.13) is (1.30); `eq_3_14`: aggregating (3.8) over firms
  gives (3.14) and the Beveridge curve (1.32).
* Optimality (decision 6): `largefirm_mangasarian` is a Mangasarian sufficiency theorem for this
  two-state, linear-control problem: if `F` lies below its tangent plane along a path satisfying
  (3.1), (3.3)–(3.5), then over `[0, T]` no competitor from the same initial state earns more
  than the candidate plus the boundary term `x(T)(N(T) − N′(T)) + e^{−rT}(K(T) − K′(T))`.
  `largefirm_optimal_growth`: on the balanced-growth path (`K = kpN`, `N` constant,
  `V = λN/q(θ)`, `g < r`) the boundary term vanishes and the path is catching-up optimal against
  nonnegative competitors; `largefirm_cd_support`, `largefirm_optimal_cd`: Cobb–Douglas `F`
  satisfies the hypotheses, so `g = 0` gives the steady state of (3.6)–(3.8).

Departures: the book takes the Euler conditions as necessary; necessity is not proved (Mathlib
has no Pontryagin principle), sufficiency is. AKMM's `mangasarian` treats one state and a
concave utility of consumption, so the argument is reproved here for two states and a control
entering linearly. The printed (3.24) omits the factor `p` on `F₂`.
-/

namespace Pissarides.BalancedGrowth

open Filter Topology MeasureTheory

/-- Pissarides, (3.2), p. 68: the discounted flow profit
`e^{−rt}[F(K, pN) − wN − pcV − K̇ − δK]` at date `t`, with `Kd` standing for `K̇`. -/
noncomputable def largefirm_profit (F : ℝ → ℝ → ℝ) (r δ c p w K N V Kd t : ℝ) : ℝ :=
  Real.exp (-r * t) * (F K (p * N) - w * N - p * c * V - Kd - δ * K)

/-- Pissarides, p. 70: by (3.1), `Ṅ = q(θ)V − λN`, the recruitment cost `pcV` is the cost of
adjustment `[pc/q(θ)](Ṅ + λN)`, linear in `Ṅ`. -/
theorem eq_3_1_cost {p c qθ V N Nd lam : ℝ} (hq : qθ ≠ 0) (h31 : Nd = qθ * V - lam * N) :
    p * c * V = p * c / qθ * (Nd + lam * N) := by
  rw [h31]
  field_simp
  ring

/-- Pissarides, p. 70: "the cost of adjustment depends on tightness: The firm can adjust
employment more cheaply when the market is less tight": with `q` positive and strictly
decreasing, the unit adjustment cost `pc/q(θ)` is strictly increasing in `θ`. -/
theorem largefirm_cost_mono {q : ℝ → ℝ} {p c θ₁ θ₂ : ℝ} (hpc : 0 < p * c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁)
    (hθ : θ₁ < θ₂) : p * c / q θ₁ < p * c / q θ₂ := by
  have h2 : 0 < q θ₂ := hq θ₂ (hθ₁.trans hθ)
  exact div_lt_div_of_pos_left hpc h2 (hanti hθ₁ (hθ₁.trans hθ) hθ)

/-- Pissarides, (3.3) and (3.6), p. 69: `d/dt(−e^{−rt}) = re^{−rt}`, so the Euler condition
`e^{−rt}[F₁ − δ] − d/dt(−e^{−rt}) = 0` (3.3) holds iff `F₁ − δ − r = 0` (3.6). -/
theorem eq_3_3_6 (r δ F1 t : ℝ) :
    HasDerivAt (fun s => -Real.exp (-r * s)) (r * Real.exp (-r * t)) t ∧
      (Real.exp (-r * t) * (F1 - δ) - r * Real.exp (-r * t) = 0 ↔ F1 - δ - r = 0) := by
  refine ⟨?_, ?_⟩
  · have h := (SargentStachurski.ContinuousTime.hasDerivAt_exp_mul (-r) 1 t).neg
    simp only [mul_one] at h
    convert h using 1
    ring
  · have he := Real.exp_pos (-r * t)
    constructor
    · intro h
      have : Real.exp (-r * t) * (F1 - δ - r) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' he.ne'
      · exact h'
    · intro h
      have : F1 - δ = r := by linarith
      rw [this]
      ring

/-- Pissarides, (3.5), p. 69, with productivity `p(t) = e^{gt}p₀` (3.22): the condition
`−e^{−rt}pc + q(θ)x = 0` determines the costate, `x(t) = e^{(g − r)t}p₀c/q(θ)`, so
`ẋ = (g − r)x`. -/
theorem largefirm_costate {r g c p₀ Q : ℝ} {x : ℝ → ℝ} (hQ : Q ≠ 0)
    (h35 : ∀ t, -Real.exp (-r * t) * (Real.exp (g * t) * p₀) * c + Q * x t = 0) :
    ∀ t, x t = Real.exp ((g - r) * t) * (p₀ * c / Q) ∧ HasDerivAt x ((g - r) * x t) t := by
  have hx : ∀ t, x t = Real.exp ((g - r) * t) * (p₀ * c / Q) := fun t => by
    have hQx : Q * x t = Real.exp (-r * t) * (Real.exp (g * t) * p₀) * c := by linarith [h35 t]
    have e : Real.exp ((g - r) * t) = Real.exp (-r * t) * Real.exp (g * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [e, ← mul_div_cancel_left₀ (x t) hQ, hQx]
    ring
  have hfun : x = fun t => Real.exp ((g - r) * t) * (p₀ * c / Q) := funext hx
  intro t
  refine ⟨hx t, ?_⟩
  rw [hfun]
  exact SargentStachurski.ContinuousTime.hasDerivAt_exp_mul (g - r) _ t

/-- Pissarides, (3.24), p. 75, corrected: with `p(t) = e^{gt}p₀`, constant `q(θ) = Q > 0` and
the costate of (3.5), the Euler condition (3.4),
`e^{−rt}[pF₂ − w] − λx + ẋ = 0`, holds at `t` iff `pF₂ − w − ((r + λ − g)/q(θ))pc = 0`. The
book prints `F₂` for `pF₂`. -/
theorem eq_3_24 {r lam g c p₀ Q : ℝ} {x F2 w : ℝ → ℝ} (hQ : 0 < Q)
    (h35 : ∀ t, -Real.exp (-r * t) * (Real.exp (g * t) * p₀) * c + Q * x t = 0) (t : ℝ) :
    (Real.exp (-r * t) * (Real.exp (g * t) * p₀ * F2 t - w t) - lam * x t + (g - r) * x t = 0 ↔
      Real.exp (g * t) * p₀ * F2 t - w t -
        (r + lam - g) / Q * (Real.exp (g * t) * p₀ * c) = 0) := by
  obtain ⟨hx, -⟩ := largefirm_costate hQ.ne' h35 t
  have he := Real.exp_pos (-r * t)
  have e : Real.exp ((g - r) * t) = Real.exp (-r * t) * Real.exp (g * t) := by
    rw [← Real.exp_add]; ring_nf
  have key : Real.exp (-r * t) * (Real.exp (g * t) * p₀ * F2 t - w t) - lam * x t +
      (g - r) * x t = Real.exp (-r * t) * (Real.exp (g * t) * p₀ * F2 t - w t -
        (r + lam - g) / Q * (Real.exp (g * t) * p₀ * c)) := by
    rw [hx, e]
    field_simp
    ring
  rw [key]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' he.ne'
    · exact h'
  · intro h
    rw [h, mul_zero]

/-- Pissarides, (3.4)–(3.7), p. 69: for constant `p` and `θ` (`q(θ) = Q > 0`), with the costate
of (3.5), the Euler condition (3.4) holds iff `pF₂ − w − ((r + λ)/q(θ))pc = 0` (3.7). -/
theorem eq_3_7 {r lam c p Q : ℝ} {x F2 w : ℝ → ℝ} (hQ : 0 < Q)
    (h35 : ∀ t, -Real.exp (-r * t) * p * c + Q * x t = 0) (t : ℝ) :
    (Real.exp (-r * t) * (p * F2 t - w t) - lam * x t + (0 - r) * x t = 0 ↔
      p * F2 t - w t - (r + lam) / Q * (p * c) = 0) := by
  have h35' : ∀ t, -Real.exp (-r * t) * (Real.exp (0 * t) * p) * c + Q * x t = 0 := fun t => by
    simpa using h35 t
  have h := eq_3_24 (lam := lam) (F2 := F2) (w := w) hQ h35' t
  simp only [zero_mul, Real.exp_zero, one_mul, sub_zero] at h
  exact h

/-- Pissarides, (3.24), p. 75, as printed, `F₂ − w − ((r + λ − g)/q(θ))pc = 0`: when the
corrected condition `pF₂ − w − ((r + λ − g)/q(θ))pc = 0` holds, the printed one holds as well
iff `p = 1` or `F₂ = 0`, so the printed form is false along any growing path with `F₂ > 0`. -/
theorem eq_3_24_printed_iff {p F2 w r lam g c Q : ℝ}
    (h : p * F2 - w - (r + lam - g) / Q * (p * c) = 0) :
    F2 - w - (r + lam - g) / Q * (p * c) = 0 ↔ p = 1 ∨ F2 = 0 := by
  have e : F2 - w - (r + lam - g) / Q * (p * c) = (1 - p) * F2 := by linarith
  rw [e, mul_eq_zero, sub_eq_zero, eq_comm]

/-- Pissarides, (3.8), p. 69: in a steady state, `Ṅ = q(θ)V − λN = 0` iff
`V = λN/q(θ)`. -/
theorem eq_3_8 {Q lam N V : ℝ} (hQ : Q ≠ 0) : Q * V - lam * N = 0 ↔ V = lam * N / Q := by
  rw [eq_div_iff hQ]
  constructor <;> intro h <;> linarith

/-- Pissarides, (3.9)–(3.11), p. 69: if `F` has constant returns to scale and `f(k) = F(k, 1)`
has derivative `f′` at `k = K/L` (with `L = pN > 0`), then `F(K, L) = Lf(K/L)` (3.9),
`F₁(K, L) = f′(k)` (3.10) and `F₂(K, L) = f(k) − kf′(k)` (3.11). -/
theorem eq_3_9_11 {F : ℝ → ℝ → ℝ} {f' : ℝ → ℝ} {K L : ℝ}
    (hF : ∀ a K L : ℝ, 0 < a → F (a * K) (a * L) = a * F K L) (hL : 0 < L)
    (hf : HasDerivAt (fun k => F k 1) (f' (K / L)) (K / L)) :
    F K L = L * F (K / L) 1 ∧ HasDerivAt (fun k => F k L) (f' (K / L)) K ∧
      HasDerivAt (fun l => F K l) (F (K / L) 1 - K / L * f' (K / L)) L := by
  have rep : ∀ k l : ℝ, 0 < l → F k l = l * F (k / l) 1 := fun k l hl => by
    have h := hF l (k / l) 1 hl
    rwa [mul_div_cancel₀ k hl.ne', mul_one] at h
  refine ⟨rep K L hL, ?_, ?_⟩
  · have e : (fun k => F k L) = fun k => L * F (k / L) 1 := funext fun k => rep k L hL
    rw [e]
    have h1 : HasDerivAt (fun k : ℝ => k / L) (1 / L) K := (hasDerivAt_id K).div_const L
    have h2 := (hf.comp K h1).const_mul L
    have h3 : HasDerivAt (fun k => L * F (k / L) 1) (L * (f' (K / L) * (1 / L))) K := h2
    convert h3 using 1
    field_simp
  · have h1 : HasDerivAt (fun l : ℝ => K / l) ((0 * L - K * 1) / L ^ 2) L :=
      (hasDerivAt_const L K).div (hasDerivAt_id L) hL.ne'
    have h2 : HasDerivAt (fun l => l * F (K / l) 1)
        (1 * F (K / L) 1 + L * (f' (K / L) * ((0 * L - K * 1) / L ^ 2))) L :=
      (hasDerivAt_id' L).mul (hf.comp L h1)
    have h3 : HasDerivAt (fun l => l * F (K / l) 1)
        (F (K / L) 1 - K / L * f' (K / L)) L := by
      convert h2 using 1
      field_simp
      ring
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hL] with l hl
    exact rep K l hl

/-- Pissarides, p. 69: "because `F(Kᵢ, pNᵢ)` is of constant returns to scale, we can re-express
`F₁(Kᵢ, pNᵢ)` ... as functions of one variable, `Kᵢ/pNᵢ`": `F₁(K, pN) = F₁(K/(pN), 1)`
(Miao's `jd_partial_homog_one`). -/
theorem largefirm_F1_ratio {F F₁ : ℝ → ℝ → ℝ}
    (hhom : ∀ t k l, 0 < t → 0 < k → 0 < l → F (t * k) (t * l) = t * F k l)
    (hd : ∀ k l, 0 < k → 0 < l → HasDerivAt (fun x => F x l) (F₁ k l) k) {K L : ℝ} (hK : 0 < K)
    (hL : 0 < L) : F₁ K L = F₁ (K / L) 1 := by
  have h := Miao.SearchAndMatching.jd_partial_homog_one hhom hd hL (div_pos hK hL) one_pos
  rwa [mul_div_cancel₀ K hL.ne', mul_one] at h

/-- Pissarides, p. 69: "Hence in the steady state all firms will have the same ratio `Kᵢ/pNᵢ`":
if `f′` is strictly decreasing, two firms satisfying (3.6)/(3.10), `f′(kᵢ) = r + δ`, have the
same `k` (Ch. 1, `eq_1_29`). -/
theorem largefirm_same_ratio {f' : ℝ → ℝ} {r δ k₁ k₂ : ℝ} (hanti : StrictAntiOn f' (Set.Ioi 0))
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (h₁ : f' k₁ = r + δ) (h₂ : f' k₂ = r + δ) : k₁ = k₂ :=
  (Pissarides.LaborMarket.eq_1_29 hanti hk₁ hk₂ h₁ h₂).1 rfl

/-- Pissarides, (3.12)–(3.13), p. 70: substituting (3.10)–(3.11) into (3.6)–(3.7) gives
`f′(k) = r + δ` (3.12, which is (1.28)) and `p[f(k) − kf′(k)] − w − ((r + λ)/q(θ))pc = 0`
(3.13), which "noting (3.12), is the job creation condition (1.30)",
`p[f(k) − (r + δ)k] − w − (r + λ)pc/q(θ) = 0`. -/
theorem eq_3_12_13 {r lam δ p c w Q k fk f'k F1 F2 : ℝ} (h310 : F1 = f'k)
    (h311 : F2 = fk - k * f'k) (h36 : F1 - δ - r = 0)
    (h37 : p * F2 - w - (r + lam) / Q * (p * c) = 0) :
    f'k = r + δ ∧ p * (fk - k * f'k) - w - (r + lam) / Q * (p * c) = 0 ∧
      p * (fk - (r + δ) * k) - w - (r + lam) * (p * c) / Q = 0 := by
  have h312 : f'k = r + δ := by linarith
  refine ⟨h312, by rw [← h311]; exact h37, ?_⟩
  have e : (r + lam) * (p * c) / Q = (r + lam) / Q * (p * c) := by ring
  rw [Pissarides.LaborMarket.capital_mpl h312, ← h311, e]
  exact h37

/-- Pissarides, (3.14), p. 70: if every firm `i` posts `Vᵢ = λNᵢ/q(θ)` (3.8), total vacancies
are `ΣVᵢ = θuL` and total employment `ΣNᵢ = (1 − u)L` with `L > 0`, `u < 1`, then
`θu/(1 − u) = λ/q(θ)` (3.14), and rearranging gives the Beveridge curve (1.32),
`u = λ/(λ + θq(θ))`. -/
theorem eq_3_14 {ι : Type*} (s : Finset ι) {V N : ι → ℝ} {lam Q θ u L : ℝ} (hQ : 0 < Q)
    (hlam : 0 < lam) (hθ : 0 ≤ θ) (hL : 0 < L) (hu : u < 1)
    (h38 : ∀ i ∈ s, V i = lam * N i / Q) (hV : ∑ i ∈ s, V i = θ * u * L)
    (hN : ∑ i ∈ s, N i = (1 - u) * L) :
    θ * u / (1 - u) = lam / Q ∧ u = lam / (lam + θ * Q) := by
  have hsum : ∑ i ∈ s, V i = lam / Q * ∑ i ∈ s, N i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h38 i hi]
    ring
  rw [hV, hN] at hsum
  have h1u : 0 < 1 - u := by linarith
  have key : θ * u = lam / Q * (1 - u) := by
    have := mul_right_cancel₀ hL.ne' (by linarith [hsum] : θ * u * L = lam / Q * (1 - u) * L)
    exact this
  refine ⟨by rw [div_eq_iff h1u.ne', key], ?_⟩
  have hden : 0 < lam + θ * Q := by positivity
  rw [eq_div_iff hden.ne']
  field_simp at key
  linarith

/-- **Mangasarian sufficiency for the large firm** (Pissarides, (3.1)–(3.5), pp. 68–69;
decision 6). Let the candidate `(K, N, V)` with costate `x` satisfy (3.1), (3.3) as
`F₁ = r + δ`, (3.4) as `ẋ = λx − e^{−rt}(pF₂ − w)` and (3.5) as `e^{−rt}pc = q(θ)x`, and let
`F(K′, pN′) ≤ F(K, pN) + F₁(K′ − K) + F₂(pN′ − pN)` along the path (concavity). Then any
competitor `(K′, N′, V′)` satisfying (3.1) from the same initial stocks earns over `[0, T]` at most
the candidate's profit plus `x(T)(N(T) − N′(T)) + e^{−rT}(K(T) − K′(T))`. -/
theorem largefirm_mangasarian {F : ℝ → ℝ → ℝ} {r δ lam c T : ℝ}
    {p w Q F1 F2 K N V Kd x K' N' V' Kd' : ℝ → ℝ} (hT : 0 ≤ T)
    (hconc : ∀ t, 0 ≤ t → F (K' t) (p t * N' t) ≤
      F (K t) (p t * N t) + F1 t * (K' t - K t) + F2 t * (p t * N' t - p t * N t))
    (h33 : ∀ t, 0 ≤ t → F1 t = r + δ)
    (h34 : ∀ t, 0 ≤ t → HasDerivAt x (lam * x t - Real.exp (-r * t) * (p t * F2 t - w t)) t)
    (h35 : ∀ t, 0 ≤ t → Real.exp (-r * t) * (p t * c) = Q t * x t)
    (hK : ∀ t, 0 ≤ t → HasDerivAt K (Kd t) t)
    (hN : ∀ t, 0 ≤ t → HasDerivAt N (Q t * V t - lam * N t) t)
    (hK' : ∀ t, 0 ≤ t → HasDerivAt K' (Kd' t) t)
    (hN' : ∀ t, 0 ≤ t → HasDerivAt N' (Q t * V' t - lam * N' t) t)
    (hK0 : K' 0 = K 0) (hN0 : N' 0 = N 0)
    (hπ : IntegrableOn (fun t => largefirm_profit F r δ c (p t) (w t) (K t) (N t) (V t) (Kd t) t)
      (Set.Icc 0 T))
    (hπ' : IntegrableOn
      (fun t => largefirm_profit F r δ c (p t) (w t) (K' t) (N' t) (V' t) (Kd' t) t)
      (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, largefirm_profit F r δ c (p t) (w t) (K' t) (N' t) (V' t) (Kd' t) t ≤
      (∫ t in (0 : ℝ)..T, largefirm_profit F r δ c (p t) (w t) (K t) (N t) (V t) (Kd t) t) +
        (x T * (N T - N' T) + Real.exp (-r * T) * (K T - K' T)) := by
  set B : ℝ → ℝ := fun t => x t * (N t - N' t) + Real.exp (-r * t) * (K t - K' t) with hB
  set B' : ℝ → ℝ := fun t => (lam * x t - Real.exp (-r * t) * (p t * F2 t - w t)) *
      (N t - N' t) + x t * ((Q t * V t - lam * N t) - (Q t * V' t - lam * N' t)) +
      (-r * Real.exp (-r * t)) * (K t - K' t) + Real.exp (-r * t) * (Kd t - Kd' t) with hB'
  have hBd : ∀ t, 0 ≤ t → HasDerivAt B (B' t) t := fun t ht => by
    have he : HasDerivAt (fun s => Real.exp (-r * s)) (-r * Real.exp (-r * t)) t := by
      have h := SargentStachurski.ContinuousTime.hasDerivAt_exp_mul (-r) 1 t
      simp only [mul_one] at h
      exact h
    have h := ((h34 t ht).mul ((hN t ht).sub (hN' t ht))).add
      (he.mul ((hK t ht).sub (hK' t ht)))
    exact h.congr_deriv (by simp only [hB', Pi.sub_apply]; ring)
  have hle : ∀ t, 0 ≤ t →
      largefirm_profit F r δ c (p t) (w t) (K' t) (N' t) (V' t) (Kd' t) t -
        largefirm_profit F r δ c (p t) (w t) (K t) (N t) (V t) (Kd t) t ≤ B' t := by
    intro t ht
    have he := Real.exp_pos (-r * t)
    have hc := mul_le_mul_of_nonneg_left (hconc t ht) he.le
    have h5 : Real.exp (-r * t) * (p t * c) * (V' t - V t) = Q t * x t * (V' t - V t) := by
      rw [h35 t ht]
    rw [h33 t ht] at hc
    simp only [largefirm_profit, hB']
    nlinarith [hc, h5]
  have hint : IntegrableOn (fun t =>
      largefirm_profit F r δ c (p t) (w t) (K' t) (N' t) (V' t) (Kd' t) t -
        largefirm_profit F r δ c (p t) (w t) (K t) (N t) (V t) (Kd t) t) (Set.Icc 0 T) :=
    hπ'.sub hπ
  have key := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hT
    (fun t ht => (hBd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hBd t ht.1.le).hasDerivWithinAt) hint (fun t ht => hle t ht.1.le)
  have hB0 : B 0 = 0 := by simp only [hB, hK0, hN0, sub_self, mul_zero, add_zero]
  have hii : ∀ {φ : ℝ → ℝ}, IntegrableOn φ (Set.Icc 0 T) →
      IntervalIntegrable φ volume 0 T := fun h =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (h.mono_set Set.Ioc_subset_Icc_self)
  rw [intervalIntegral.integral_sub (hii hπ') (hii hπ), hB0, sub_zero] at key
  simp only [hB] at key
  linarith

/-- Pissarides, p. 74 (the CRS supporting plane used by `largefirm_optimal_growth`): for
Cobb–Douglas `F(a, b) = a^α b^{1−α}` with `0 < α < 1` and `k > 0`, `F(a, b) ≤ F₁a + F₂b` for all
`a, b ≥ 0`, where `F₁ = αk^{α−1}` and `F₂ = (1 − α)k^α` are the partial derivatives at `(k, 1)`,
with equality `F(k, 1) = F₁k + F₂`; and `F` is homogeneous of degree one on `a, b ≥ 0`. -/
theorem largefirm_cd_support {α k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hk : 0 < k) :
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a ^ α * b ^ (1 - α) ≤ α * k ^ (α - 1) * a + (1 - α) * k ^ α * b) ∧
    k ^ α * (1 : ℝ) ^ (1 - α) = α * k ^ (α - 1) * k + (1 - α) * k ^ α ∧
    (∀ t a b : ℝ, 0 < t → 0 ≤ a → 0 ≤ b →
      (t * a) ^ α * (t * b) ^ (1 - α) = t * (a ^ α * b ^ (1 - α))) := by
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  have hk1 : k ^ (α - 1) = k ^ α / k := Real.rpow_sub_one hk.ne' α
  refine ⟨fun a b ha hb => ?_, ?_, fun t a b ht ha hb => ?_⟩
  · have h := Real.geom_mean_le_arith_mean2_weighted hα0.le (by linarith : (0 : ℝ) ≤ 1 - α)
      (div_nonneg ha hk.le) hb (by ring)
    rw [Real.div_rpow ha hk.le] at h
    have h2 := mul_le_mul_of_nonneg_left h hkα.le
    rw [hk1]
    calc a ^ α * b ^ (1 - α) = k ^ α * (a ^ α / k ^ α * b ^ (1 - α)) := by
          field_simp
      _ ≤ k ^ α * (α * (a / k) + (1 - α) * b) := h2
      _ = α * (k ^ α / k) * a + (1 - α) * k ^ α * b := by
          field_simp
  · rw [Real.one_rpow, hk1]
    field_simp
    ring
  · rw [Real.mul_rpow ht.le ha, Real.mul_rpow ht.le hb]
    have : t ^ α * t ^ (1 - α) = t := by
      rw [← Real.rpow_add ht]; simp
    calc t ^ α * a ^ α * (t ^ (1 - α) * b ^ (1 - α)) =
        (t ^ α * t ^ (1 - α)) * (a ^ α * b ^ (1 - α)) := by ring
      _ = t * (a ^ α * b ^ (1 - α)) := by rw [this]

/-- **Optimality of the balanced-growth path** (Pissarides, (3.6)–(3.8) and (3.22)–(3.26),
pp. 69, 75; decision 6). Let `F` be homogeneous of degree one on `a, b ≥ 0` and lie below the
plane `(r + δ)a + F₂b` there, touching it at `(k, 1)` (concavity with (3.6)/(3.12) at `k`). Let
`p(t) = e^{gt}p₀` with `g < r`, and let `w(t) = e^{gt}w₀` satisfy (3.24),
`p₀F₂ − w₀ − ((r + λ − g)/q(θ))p₀c = 0`. Then the path `K = kpN₀`, `N = N₀`,
`V = λN₀/q(θ)` (3.8), `K̇ = gK` is catching-up optimal: against every competitor with
`K′, N′ ≥ 0` satisfying (3.1) from the same initial stocks, for every `ε > 0` the candidate's
profit over `[0, T]` exceeds the competitor's minus `ε` for all large `T`. `g = 0` is the
steady state of (3.6)–(3.8). -/
theorem largefirm_optimal_growth {F : ℝ → ℝ → ℝ} {r δ lam c g p₀ Q k N₀ F2 w₀ : ℝ}
    (hg : g < r) (hQ : 0 < Q) (hp₀ : 0 < p₀) (hc : 0 ≤ c) (hk : 0 ≤ k) (hN₀ : 0 < N₀)
    (hhom : ∀ t a b : ℝ, 0 < t → 0 ≤ a → 0 ≤ b → F (t * a) (t * b) = t * F a b)
    (hsupp : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → F a b ≤ (r + δ) * a + F2 * b)
    (hF0 : F k 1 = (r + δ) * k + F2)
    (h324 : p₀ * F2 - w₀ - (r + lam - g) / Q * (p₀ * c) = 0)
    {K' N' V' Kd' : ℝ → ℝ} (hK'0 : ∀ t, 0 ≤ t → 0 ≤ K' t) (hN'0 : ∀ t, 0 ≤ t → 0 ≤ N' t)
    (hK' : ∀ t, 0 ≤ t → HasDerivAt K' (Kd' t) t)
    (hN' : ∀ t, 0 ≤ t → HasDerivAt N' (Q * V' t - lam * N' t) t)
    (hK0 : K' 0 = k * p₀ * N₀) (hN0 : N' 0 = N₀)
    (hπ' : ∀ T, 0 ≤ T → IntegrableOn (fun t => largefirm_profit F r δ c (Real.exp (g * t) * p₀)
      (Real.exp (g * t) * w₀) (K' t) (N' t) (V' t) (Kd' t) t) (Set.Icc 0 T)) :
    ∀ ε > 0, ∀ᶠ T in atTop,
      ∫ t in (0 : ℝ)..T, largefirm_profit F r δ c (Real.exp (g * t) * p₀)
        (Real.exp (g * t) * w₀) (K' t) (N' t) (V' t) (Kd' t) t ≤
      (∫ t in (0 : ℝ)..T, largefirm_profit F r δ c (Real.exp (g * t) * p₀)
        (Real.exp (g * t) * w₀) (k * (Real.exp (g * t) * p₀) * N₀) N₀ (lam * N₀ / Q)
        (g * (k * (Real.exp (g * t) * p₀) * N₀)) t) + ε := by
  intro ε hε
  set p : ℝ → ℝ := fun t => Real.exp (g * t) * p₀ with hp
  set x : ℝ → ℝ := fun t => Real.exp ((g - r) * t) * (p₀ * c / Q) with hx
  have hpos : ∀ t, 0 < p t := fun t => mul_pos (Real.exp_pos _) hp₀
  have hFc : ∀ t, F (k * p t * N₀) (p t * N₀) = p t * N₀ * F k 1 := fun t => by
    have h := hhom (p t * N₀) k 1 (mul_pos (hpos t) hN₀) hk zero_le_one
    rw [mul_one] at h
    rw [← h]
    ring_nf
  have hconc : ∀ t, 0 ≤ t → F (K' t) (p t * N' t) ≤ F (k * p t * N₀) (p t * N₀) +
      (r + δ) * (K' t - k * p t * N₀) + F2 * (p t * N' t - p t * N₀) := fun t ht => by
    have h := hsupp (K' t) (p t * N' t) (hK'0 t ht) (mul_nonneg (hpos t).le (hN'0 t ht))
    rw [hFc, hF0]
    nlinarith [h]
  have h34 : ∀ t, 0 ≤ t → HasDerivAt x
      (lam * x t - Real.exp (-r * t) * (p t * F2 - Real.exp (g * t) * w₀)) t := fun t _ => by
    have h := SargentStachurski.ContinuousTime.hasDerivAt_exp_mul (g - r) (p₀ * c / Q) t
    convert h using 1
    have e : Real.exp ((g - r) * t) = Real.exp (-r * t) * Real.exp (g * t) := by
      rw [← Real.exp_add]; ring_nf
    simp only [hx, hp]
    rw [e]
    have hw : w₀ = p₀ * F2 - (r + lam - g) / Q * (p₀ * c) := by linarith
    rw [hw]
    field_simp
    ring
  have h35 : ∀ t, 0 ≤ t → Real.exp (-r * t) * (p t * c) = Q * x t := fun t _ => by
    have e : Real.exp ((g - r) * t) = Real.exp (-r * t) * Real.exp (g * t) := by
      rw [← Real.exp_add]; ring_nf
    simp only [hx, hp]
    rw [e]
    field_simp
  have hKd : ∀ t, 0 ≤ t → HasDerivAt (fun s => k * p s * N₀) (g * (k * p t * N₀)) t :=
    fun t _ => by
      have h := (SargentStachurski.ContinuousTime.hasDerivAt_exp_mul g p₀ t).const_mul k
      have h2 := h.mul_const N₀
      convert h2 using 1
      simp only [hp]
      ring
  have hNd : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun _ : ℝ => N₀) (Q * (lam * N₀ / Q) - lam * N₀) t :=
    fun t _ => by
      rw [mul_div_cancel₀ _ hQ.ne', sub_self]
      exact hasDerivAt_const t N₀
  have hπ : ∀ T, IntegrableOn (fun t => largefirm_profit F r δ c (p t) (Real.exp (g * t) * w₀)
      (k * p t * N₀) N₀ (lam * N₀ / Q) (g * (k * p t * N₀)) t) (Set.Icc 0 T) := fun T => by
    have e : (fun t => largefirm_profit F r δ c (p t) (Real.exp (g * t) * w₀)
        (k * p t * N₀) N₀ (lam * N₀ / Q) (g * (k * p t * N₀)) t) = fun t =>
        Real.exp (-r * t) * (p t * N₀ * F k 1 - Real.exp (g * t) * w₀ * N₀ -
          p t * c * (lam * N₀ / Q) - g * (k * p t * N₀) - δ * (k * p t * N₀)) := by
      funext t
      simp only [largefirm_profit]
      rw [← hFc t]
    rw [e]
    exact (by simp only [hp]; fun_prop : Continuous _).integrableOn_Icc
  -- the boundary term tends to zero
  have hrg : 0 < r - g := by linarith
  set C : ℝ := p₀ * c / Q * N₀ + k * p₀ * N₀ with hC
  have hC0 : 0 ≤ C := by positivity
  have htend : Tendsto (fun T : ℝ => Real.exp (-(r - g) * T) * C) atTop (𝓝 0) := by
    simpa using (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hrg).mul_const C
  filter_upwards [htend.eventually (gt_mem_nhds hε), eventually_ge_atTop (0 : ℝ)] with T h1 h2
  have hM := largefirm_mangasarian (F := F) (δ := δ) (c := c) (p := p)
    (w := fun t => Real.exp (g * t) * w₀) (Q := fun _ => Q) (F1 := fun _ => r + δ)
    (F2 := fun _ => F2) (K := fun t => k * p t * N₀) (N := fun _ => N₀)
    (V := fun _ => lam * N₀ / Q) (Kd := fun t => g * (k * p t * N₀)) (x := x)
    (K' := K') (N' := N') (V' := V') (Kd' := Kd') h2 hconc (fun _ _ => rfl) h34 h35 hKd hNd hK'
    hN' (by rw [hK0]; simp only [hp, mul_zero, Real.exp_zero, one_mul]) hN0 (hπ T) (hπ' T h2)
  have hxT : x T * (N₀ - N' T) + Real.exp (-r * T) * (k * p T * N₀ - K' T) ≤
      Real.exp (-(r - g) * T) * C := by
    have hxT0 : 0 ≤ x T := by simp only [hx]; positivity
    have e1 : x T * N₀ + Real.exp (-r * T) * (k * p T * N₀) = Real.exp (-(r - g) * T) * C := by
      have e : Real.exp (-(r - g) * T) = Real.exp (-r * T) * Real.exp (g * T) := by
        rw [← Real.exp_add]; ring_nf
      simp only [hx, hp, hC]
      rw [show (g - r) * T = -(r - g) * T by ring, e]
      ring
    have h3 := mul_nonneg hxT0 (hN'0 T h2)
    have h4 := mul_nonneg (Real.exp_pos (-r * T)).le (hK'0 T h2)
    nlinarith
  simp only [p] at hM hxT
  linarith

/-- Pissarides, (3.6)–(3.8) and (3.22)–(3.26), pp. 69, 75 (the hypotheses of
`largefirm_optimal_growth` are satisfiable): for Cobb–Douglas `F(a, b) = a^α b^{1−α}` and `k > 0`
with `αk^{α−1} = r + δ` ((3.12)), the balanced-growth path with `F₂ = (1 − α)k^α` and `w₀` from
(3.24) is catching-up optimal. -/
theorem largefirm_optimal_cd {α r δ lam c g p₀ Q k N₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hg : g < r) (hQ : 0 < Q) (hp₀ : 0 < p₀) (hc : 0 ≤ c) (hk : 0 < k) (hN₀ : 0 < N₀)
    (h312 : α * k ^ (α - 1) = r + δ)
    {K' N' V' Kd' : ℝ → ℝ} (hK'0 : ∀ t, 0 ≤ t → 0 ≤ K' t) (hN'0 : ∀ t, 0 ≤ t → 0 ≤ N' t)
    (hK' : ∀ t, 0 ≤ t → HasDerivAt K' (Kd' t) t)
    (hN' : ∀ t, 0 ≤ t → HasDerivAt N' (Q * V' t - lam * N' t) t)
    (hK0 : K' 0 = k * p₀ * N₀) (hN0 : N' 0 = N₀)
    (hπ' : ∀ T, 0 ≤ T → IntegrableOn (fun t => largefirm_profit (fun a b => a ^ α * b ^ (1 - α))
      r δ c (Real.exp (g * t) * p₀)
      (Real.exp (g * t) * (p₀ * ((1 - α) * k ^ α) - (r + lam - g) / Q * (p₀ * c)))
      (K' t) (N' t) (V' t) (Kd' t) t) (Set.Icc 0 T)) :
    ∀ ε > 0, ∀ᶠ T in atTop,
      ∫ t in (0 : ℝ)..T, largefirm_profit (fun a b => a ^ α * b ^ (1 - α)) r δ c
        (Real.exp (g * t) * p₀)
        (Real.exp (g * t) * (p₀ * ((1 - α) * k ^ α) - (r + lam - g) / Q * (p₀ * c)))
        (K' t) (N' t) (V' t) (Kd' t) t ≤
      (∫ t in (0 : ℝ)..T, largefirm_profit (fun a b => a ^ α * b ^ (1 - α)) r δ c
        (Real.exp (g * t) * p₀)
        (Real.exp (g * t) * (p₀ * ((1 - α) * k ^ α) - (r + lam - g) / Q * (p₀ * c)))
        (k * (Real.exp (g * t) * p₀) * N₀) N₀ (lam * N₀ / Q)
        (g * (k * (Real.exp (g * t) * p₀) * N₀)) t) + ε := by
  obtain ⟨hs, he, hh⟩ := largefirm_cd_support hα0 hα1 hk
  refine largefirm_optimal_growth (F2 := (1 - α) * k ^ α) hg hQ hp₀ hc hk.le hN₀ hh
    (fun a b ha hb => by rw [← h312]; exact hs a b ha hb) (by rw [← h312]; exact he)
    (by ring) hK'0 hN'0 hK' hN' hK0 hN0 hπ'

end Pissarides.BalancedGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §3.2: unemployment income

Pissarides, §3.2, pp. 70–74. Imputed income during unemployment is a fraction `ζ` of permanent
income, `z = ζr(A + U)` (3.15), `0 < ζ < 1`. Write `y = f(k) − (r + δ)k`, which equals
`f(k) − kf′(k)` under (3.12).

* `eq_3_16_17`: with `A = 0` and (1.19), `rU = βpcθ/((1 − ζ)(1 − β))` (3.16) and
  `z = (ζ/(1 − ζ))(β/(1 − β))pcθ` (3.17).
* `eq_3_18`: (1.31) with (3.17) gives the corrected wage equation `w = β[y + cθ/(1 − ζ)]p`;
  `eq_3_18_assets`: the same from the asset equations of Ch. 1 with `z = ζrU`;
  `eq_3_18_printed_false`: the printed coefficient `ζ/(1 − ζ)` understates the wage by `βpcθ`.
* `eq_3_19_20`: with `A > 0`, (3.19) and the corrected (3.20),
  `w = ((1 − β)ζ/(1 − ζ))rA + β[y + cθ/(1 − ζ)]p`; `eq_3_20_printed_false`.
* `income_jc`: the job creation residual `(1 − β)y − βcθ/(1 − ζ) − ρc/q(θ)` with effective
  discount `ρ` (`ρ = r + λ` here, `r + λ − g` in (3.27), `f′(k) − δ + λ − g` in (3.30));
  `income_jc_strictAnti`, `income_jc_unique`, `income_jc_exists` (by reduction to Ch. 1's
  `equilibrium_gap`).
* `eq_3_21`: (3.13) with the wage (3.18) holds iff the corrected (3.21),
  `(1 − β)[f(k) − kf′(k)] − βcθ/(1 − ζ) − ((r + λ)/q(θ))c = 0`, holds; `eq_3_21_printed_false`:
  at any solution the printed left-hand side is strictly positive.
* `income_theta_indep_p`, `income_system`: the system (1.29), (1.30), (3.18), (1.32) has, for
  given `k`, exactly one `(u, θ, w)`; `u` and `θ` do not depend on `p` and `w` is proportional to
  `p` (pp. 73–74). `income_zeta_p`: the same with `z = ζp` (p. 74).
* `income_wage_factor_mono`, `income_statics_zeta`: the factor `w/p` rises with `θ` and `ζ`;
  a higher `ζ` lowers `θ`, raises wages and unemployment (p. 73).
* `income_nonhuman_wealth`: with `A > 0` the wage (3.20) makes `θ` increasing in `p`, so a fall
  in productivity lowers tightness and raises unemployment (p. 73).

Corrections: (3.18) as printed drops the `βpcθ` already in (1.31), so its coefficient on `cθ` is
`ζ/(1 − ζ)` instead of `1/(1 − ζ)`; the slip propagates to (3.20), (3.21) (which also carries a
spurious `β` on `(r + λ)c/q(θ)`), (3.27), (3.30), (3.41), (3.48)–(3.54) and (3.56).
-/

namespace Pissarides.BalancedGrowth

open Filter Topology Pissarides.LaborMarket

/-- Pissarides, (3.16)–(3.17), p. 72: with `z = ζrU` ((3.15) with `A = 0`) and (1.19),
`rU = z + (β/(1 − β))pcθ`, we get `rU = (β/((1 − ζ)(1 − β)))pcθ` and
`z = (ζ/(1 − ζ))(β/(1 − β))pcθ`. -/
theorem eq_3_16_17 {r ζ β p c θ z U : ℝ} (hζ1 : ζ < 1) (hβ1 : β < 1)
    (h315 : z = ζ * r * U) (h119 : r * U = z + β / (1 - β) * p * c * θ) :
    r * U = β / ((1 - ζ) * (1 - β)) * p * c * θ ∧
      z = ζ / (1 - ζ) * (β / (1 - β)) * p * c * θ := by
  have hζ : (1 - ζ) ≠ 0 := by linarith
  have hβ : (1 - β) ≠ 0 := by linarith
  have h1 : (1 - ζ) * (r * U) = β / (1 - β) * p * c * θ := by linarith
  have hrU : r * U = β / ((1 - ζ) * (1 - β)) * p * c * θ := by
    field_simp
    field_simp at h1
    linarith
  refine ⟨hrU, ?_⟩
  rw [h315, mul_assoc, hrU]
  field_simp

/-- Pissarides, (3.18), p. 72, corrected: substituting (3.17) into the wage equation with capital
(1.31), `w = (1 − β)z + βp[y + cθ]` with `y = f(k) − (r + δ)k`, gives
`w = β[y + cθ/(1 − ζ)]p`. -/
theorem eq_3_18 {ζ β p c θ z y w : ℝ} (hζ1 : ζ < 1) (hβ1 : β < 1)
    (h317 : z = ζ / (1 - ζ) * (β / (1 - β)) * p * c * θ)
    (h131 : w = (1 - β) * z + β * p * (y + c * θ)) :
    w = β * (y + c * θ / (1 - ζ)) * p := by
  have hζ : (1 - ζ) ≠ 0 := by linarith
  have hβ : (1 - β) ≠ 0 := by linarith
  rw [h131, h317]
  field_simp
  ring

/-- Pissarides, (3.15)–(3.18), pp. 72: from the asset equations with capital (Ch. 1, `eq_1_31`:
`rJ = py − w − λJ`, free entry `J = pc/q(θ)`, (1.10), (1.11), the sharing rule) and imputed
income `z = ζrU`, the wage is `w = β[y + cθ/(1 − ζ)]p`. -/
theorem eq_3_18_assets {r lam β ζ p c θ qθ y w z J W U : ℝ} (hβ1 : β < 1) (hζ1 : ζ < 1)
    (hq : 0 < qθ) (h27 : r * J = p * y - w - lam * J) (h7 : J = p * c / qθ)
    (h10 : r * U = z + θ * qθ * (W - U)) (h11 : r * W = w + lam * (U - W))
    (h17 : W - U = β * (J + W - 0 - U)) (h315 : z = ζ * r * U) :
    w = β * (y + c * θ / (1 - ζ)) * p := by
  have h131 := (eq_1_31 hβ1 hq h27 h7 h10 h11 h17).2
  have h119 := eq_1_19 (p := p) (c := c) hβ1 hq h10 h17 h7
  exact eq_3_18 hζ1 hβ1 (eq_3_16_17 hζ1 hβ1 h315 h119).2 h131

/-- Pissarides, (3.18), p. 72, as printed, `w = β[y + (ζ/(1 − ζ))cθ]p`: the true wage exceeds
the printed one by `βpcθ`, so the printed equation is false whenever `β, p, c, θ > 0`. -/
theorem eq_3_18_printed_false {ζ β p c θ y w : ℝ} (hζ1 : ζ < 1) (hβ : 0 < β) (hp : 0 < p)
    (hc : 0 < c) (hθ : 0 < θ) (h318 : w = β * (y + c * θ / (1 - ζ)) * p) :
    w - β * (y + ζ / (1 - ζ) * c * θ) * p = β * p * c * θ ∧
      w ≠ β * (y + ζ / (1 - ζ) * c * θ) * p := by
  have hζ : (1 - ζ) ≠ 0 := by linarith
  have e : w - β * (y + ζ / (1 - ζ) * c * θ) * p = β * p * c * θ := by
    rw [h318]
    field_simp
    ring
  refine ⟨e, fun h => ?_⟩
  have : 0 < β * p * c * θ := by positivity
  rw [h, sub_self] at e
  linarith

/-- Pissarides, (3.19)–(3.20), p. 72: with nonhuman wealth, `z = ζr(A + U)` (3.15) and (1.19)
give `z = (ζ/(1 − ζ))[rA + (β/(1 − β))pcθ]` (3.19), and with (1.31) the corrected (3.20),
`w = ((1 − β)ζ/(1 − ζ))rA + β[y + cθ/(1 − ζ)]p`. -/
theorem eq_3_19_20 {r ζ β p c θ z U A y w : ℝ} (hζ1 : ζ < 1) (hβ1 : β < 1)
    (h315 : z = ζ * r * (A + U)) (h119 : r * U = z + β / (1 - β) * p * c * θ)
    (h131 : w = (1 - β) * z + β * p * (y + c * θ)) :
    z = ζ / (1 - ζ) * (r * A + β / (1 - β) * p * c * θ) ∧
      w = (1 - β) * ζ / (1 - ζ) * (r * A) + β * (y + c * θ / (1 - ζ)) * p := by
  have hζ : (1 - ζ) ≠ 0 := by linarith
  have hβ : (1 - β) ≠ 0 := by linarith
  have hz : z = ζ / (1 - ζ) * (r * A + β / (1 - β) * p * c * θ) := by
    have h1 : (1 - ζ) * z = ζ * (r * A + β / (1 - β) * p * c * θ) := by
      linear_combination h315 + ζ * h119
    calc z = (1 - ζ) * z / (1 - ζ) := by field_simp
      _ = _ := by rw [h1]; ring
  refine ⟨hz, ?_⟩
  rw [h131, hz]
  field_simp
  ring

/-- Pissarides, (3.20), p. 72, as printed, with `ζ/(1 − ζ)` on `cθ`: the true wage exceeds it by
`βpcθ`. -/
theorem eq_3_20_printed_false {ζ β p c θ y w r A : ℝ} (hζ1 : ζ < 1)
    (h320 : w = (1 - β) * ζ / (1 - ζ) * (r * A) + β * (y + c * θ / (1 - ζ)) * p) :
    w - ((1 - β) * ζ / (1 - ζ) * (r * A) + β * (y + ζ / (1 - ζ) * c * θ) * p) =
      β * p * c * θ := by
  have hζ : (1 - ζ) ≠ 0 := by linarith
  rw [h320]
  field_simp
  ring

/-- Pissarides, (3.21), (3.27), (3.30), pp. 74–78: the job creation residual
`(1 − β)y − βcθ/(1 − ζ) − ρc/q(θ)`, with `y = f(k) − kf′(k)` and effective discount rate `ρ`. -/
noncomputable def income_jc (q : ℝ → ℝ) (ρ β ζ c y θ : ℝ) : ℝ :=
  (1 - β) * y - β * c * θ / (1 - ζ) - ρ * c / q θ

/-- Pissarides, p. 74: the residual `income_jc` is Ch. 1's `equilibrium_gap` (1.24) with
`β = 1/2`, `P = 2(1 − β)y`, `z = 0`, `K = 2βc/(1 − ζ)` and discount `ρ(1 − ζ)/(2β)`. -/
theorem income_jc_eq_gap {q : ℝ → ℝ} {ρ β ζ c y θ : ℝ} (hβ : 0 < β) (hζ1 : ζ < 1)
    (hq : q θ ≠ 0) :
    income_jc q ρ β ζ c y θ = equilibrium_gap q (ρ * (1 - ζ) / (2 * β)) 0 (1 / 2)
      (2 * ((1 - β) * y)) 0 (2 * β * c / (1 - ζ)) θ := by
  have hζ : (1 - ζ) ≠ 0 := by linarith
  rw [equilibrium_gap_eq hq, income_jc]
  field_simp
  ring

/-- Pissarides, p. 74 (as Figure 1.1): for `ρ > 0`, `β, c > 0`, `ζ < 1` and `q` positive and
strictly decreasing, `θ ↦ income_jc` is strictly decreasing on `θ > 0`. -/
theorem income_jc_strictAnti {q : ℝ → ℝ} {ρ β ζ c y : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hc : 0 < c)
    (hζ1 : ζ < 1) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) :
    StrictAntiOn (income_jc q ρ β ζ c y) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [income_jc]
  have h1 : ρ * c / q a < ρ * c / q b :=
    div_lt_div_of_pos_left (mul_pos hρ hc) (hq b hb) (hanti ha hb hab)
  have h2 : β * c * a / (1 - ζ) ≤ β * c * b / (1 - ζ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab.le (by positivity))
      (by linarith)
  linarith

/-- Pissarides, p. 74: at most one `θ > 0` solves `income_jc = 0`. -/
theorem income_jc_unique {q : ℝ → ℝ} {ρ β ζ c y θ₁ θ₂ : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (hc : 0 < c) (hζ1 : ζ < 1) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : income_jc q ρ β ζ c y θ₁ = 0)
    (h₂ : income_jc q ρ β ζ c y θ₂ = 0) : θ₁ = θ₂ :=
  (income_jc_strictAnti hρ hβ hc hζ1 hq hanti).injOn hθ₁ hθ₂ (h₁.trans h₂.symm)

/-- Pissarides, p. 74: if `(1 − β)y > 0` and `q` is positive and continuous on `θ > 0` with
`q(θ) → ∞` as `θ → 0⁺`, then `income_jc = 0` has a solution `θ > 0` (Ch. 1,
`equilibrium_theta_exists`). -/
theorem income_jc_exists {q : ℝ → ℝ} {ρ β ζ c y : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hζ1 : ζ < 1) (hy : 0 < y) (hq : ∀ θ > 0, 0 < q θ)
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃ θ > 0, income_jc q ρ β ζ c y θ = 0 := by
  have hζ : 0 < 1 - ζ := by linarith
  obtain ⟨θ, hθ, h⟩ := equilibrium_theta_exists (r := ρ * (1 - ζ) / (2 * β)) (lam := 0)
    (β := 1 / 2) (P := 2 * ((1 - β) * y)) (z := 0) (K := 2 * β * c / (1 - ζ))
    (by rw [add_zero]; positivity) (by norm_num) (by norm_num) (by positivity)
    (by have : 0 < (1 - β) * y := mul_pos (by linarith) hy; linarith) hq hcont hinada
  exact ⟨θ, hθ, by rw [income_jc_eq_gap hβ hζ1 (hq θ hθ).ne']; exact h⟩

/-- Pissarides, (3.21), p. 74, corrected: with `p > 0`, `q(θ) > 0`, (3.12) `f′(k) = r + δ`, the
job creation condition (3.13), `p[f(k) − kf′(k)] − w − ((r + λ)/q(θ))pc = 0`, with the wage
(3.18), `w = β[f(k) − (r + δ)k + cθ/(1 − ζ)]p`, holds iff
`(1 − β)[f(k) − kf′(k)] − βcθ/(1 − ζ) − ((r + λ)/q(θ))c = 0`. -/
theorem eq_3_21 {q : ℝ → ℝ} {r lam δ β ζ p c θ k fk f'k w : ℝ} (hp : 0 < p) (hq : 0 < q θ)
    (h312 : f'k = r + δ) (h318 : w = β * (fk - (r + δ) * k + c * θ / (1 - ζ)) * p) :
    p * (fk - k * f'k) - w - (r + lam) / q θ * (p * c) = 0 ↔
      income_jc q (r + lam) β ζ c (fk - k * f'k) θ = 0 := by
  have e : p * (fk - k * f'k) - w - (r + lam) / q θ * (p * c) =
      p * income_jc q (r + lam) β ζ c (fk - k * f'k) θ := by
    rw [h318, h312, income_jc]
    field_simp
    ring
  rw [e, mul_eq_zero]
  exact ⟨fun h => h.resolve_left hp.ne', Or.inr⟩

/-- Pissarides, (3.21), p. 74, as printed,
`(1 − β)[f − kf′] − (ζ/(1 − ζ))βcθ − β((r + λ)/q(θ))c = 0`: at any solution of the corrected
(3.21) with `0 < β < 1`, `c, θ > 0`, `r + λ > 0`, the printed left-hand side equals
`βcθ + (1 − β)(r + λ)c/q(θ) > 0`. -/
theorem eq_3_21_printed_false {q : ℝ → ℝ} {r lam β ζ c θ y : ℝ} (hrl : 0 < r + lam) (hβ : 0 < β)
    (hβ1 : β < 1) (hc : 0 < c) (hθ : 0 < θ) (hζ1 : ζ < 1) (hq : 0 < q θ)
    (h321 : income_jc q (r + lam) β ζ c y θ = 0) :
    (1 - β) * y - ζ / (1 - ζ) * β * c * θ - β * ((r + lam) / q θ) * c =
        β * c * θ + (1 - β) * (r + lam) * c / q θ ∧
      0 < (1 - β) * y - ζ / (1 - ζ) * β * c * θ - β * ((r + lam) / q θ) * c := by
  have hζ : (1 - ζ) ≠ 0 := by linarith
  have e : (1 - β) * y - ζ / (1 - ζ) * β * c * θ - β * ((r + lam) / q θ) * c =
      income_jc q (r + lam) β ζ c y θ + (β * c * θ + (1 - β) * (r + lam) * c / q θ) := by
    rw [income_jc]
    field_simp
    ring
  rw [e, h321, zero_add]
  refine ⟨rfl, ?_⟩
  have : 0 < (1 - β) * (r + lam) * c / q θ := by
    have : 0 < 1 - β := by linarith
    positivity
  positivity

/-- Pissarides, p. 74: "Labor-market tightness in the steady state is independent of
productivity `p`": if `θ₁, θ₂ > 0` solve (3.13) with the wage (3.18) at productivities
`p₁, p₂ > 0` (same `k`), then `θ₁ = θ₂`. -/
theorem income_theta_indep_p {q : ℝ → ℝ} {r lam δ β ζ c k fk f'k p₁ p₂ θ₁ θ₂ : ℝ}
    (hrl : 0 < r + lam) (hβ : 0 < β) (hc : 0 < c) (hζ1 : ζ < 1) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (h312 : f'k = r + δ)
    (h₁ : p₁ * (fk - k * f'k) - β * (fk - (r + δ) * k + c * θ₁ / (1 - ζ)) * p₁ -
      (r + lam) / q θ₁ * (p₁ * c) = 0)
    (h₂ : p₂ * (fk - k * f'k) - β * (fk - (r + δ) * k + c * θ₂ / (1 - ζ)) * p₂ -
      (r + lam) / q θ₂ * (p₂ * c) = 0) : θ₁ = θ₂ := by
  have e₁ := (eq_3_21 (lam := lam) hp₁ (hq θ₁ hθ₁) h312 rfl).1 h₁
  have e₂ := (eq_3_21 (lam := lam) hp₂ (hq θ₂ hθ₂) h312 rfl).1 h₂
  exact income_jc_unique hrl hβ hc hζ1 hq hanti hθ₁ hθ₂ e₁ e₂

/-- Pissarides, p. 74: "The wage equation (3.18) replaces (1.31) in the equilibrium set of
equations ... (1.29), (1.30), (3.18), and (1.32) ... general labor-augmenting productivity shocks
are fully absorbed by wages, so equilibrium unemployment does not respond to them": given `k`
with `y = f(k) − (r + δ)k > 0` and (3.12), there is `(u, θ)` with `θ > 0` such that for every
`p > 0` the triple `(u, θ, β[y + cθ/(1 − ζ)]p)` solves (1.30), (3.18), (1.32), and every
solution `(u′, θ′, w′)` at any `p > 0` has `u′ = u`, `θ′ = θ`. -/
theorem income_system {q : ℝ → ℝ} {r lam δ β ζ c k fk f'k : ℝ} (hrl : 0 < r + lam)
    (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hζ1 : ζ < 1) (h312 : f'k = r + δ)
    (hy : 0 < fk - (r + δ) * k) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃ u θ : ℝ, 0 < θ ∧ ∀ p > 0,
      (u = lam / (lam + θ * q θ) ∧
        p * (fk - (r + δ) * k) - β * (fk - (r + δ) * k + c * θ / (1 - ζ)) * p -
          (r + lam) * (p * c) / q θ = 0) ∧
      ∀ u' θ' w' : ℝ, 0 < θ' → u' = lam / (lam + θ' * q θ') →
        p * (fk - (r + δ) * k) - w' - (r + lam) * (p * c) / q θ' = 0 →
        w' = β * (fk - (r + δ) * k + c * θ' / (1 - ζ)) * p → u' = u ∧ θ' = θ := by
  have hmpl : fk - (r + δ) * k = fk - k * f'k := capital_mpl h312
  rw [hmpl] at hy ⊢
  obtain ⟨θ, hθ, hjc⟩ := income_jc_exists hrl hβ hβ1 hc hζ1 hy hq hcont hinada
  have hiff : ∀ p θ' w', 0 < p → 0 < θ' → w' = β * (fk - k * f'k + c * θ' / (1 - ζ)) * p →
      (p * (fk - k * f'k) - w' - (r + lam) * (p * c) / q θ' = 0 ↔
        income_jc q (r + lam) β ζ c (fk - k * f'k) θ' = 0) := by
    intro p θ' w' hp hθ' hw
    have e : (r + lam) * (p * c) / q θ' = (r + lam) / q θ' * (p * c) := by ring
    rw [e]
    exact eq_3_21 hp (hq θ' hθ') h312 (by rw [hw, ← hmpl])
  refine ⟨lam / (lam + θ * q θ), θ, hθ, fun p hp => ⟨⟨rfl, ?_⟩, ?_⟩⟩
  · exact (hiff p θ _ hp hθ rfl).2 hjc
  · intro u' θ' w' hθ' hu' hjc' hw'
    have h := (hiff p θ' w' hp hθ' hw').1 hjc'
    have he := income_jc_unique hrl hβ hc hζ1 hq hanti hθ' hθ h hjc
    subst he
    exact ⟨hu', rfl⟩

/-- Pissarides, p. 74: "a very similar but simpler wage equation can be derived by writing
`z = ζp`": then (1.31) gives `w = [(1 − β)ζ + β(y + cθ)]p`, proportional to `p`, and the job
creation condition (1.30) holds iff `(1 − β)(y − ζ) − βcθ − (r + λ)c/q(θ) = 0`, free of `p`. -/
theorem income_zeta_p {r lam β ζ p c θ qθ y w : ℝ} (hp : 0 < p)
    (h131 : w = (1 - β) * (ζ * p) + β * p * (y + c * θ)) :
    w = ((1 - β) * ζ + β * (y + c * θ)) * p ∧
      (p * y - w - (r + lam) * (p * c) / qθ = 0 ↔
        (1 - β) * (y - ζ) - β * c * θ - (r + lam) * c / qθ = 0) := by
  refine ⟨by rw [h131]; ring, ?_⟩
  have e : p * y - w - (r + lam) * (p * c) / qθ =
      p * ((1 - β) * (y - ζ) - β * c * θ - (r + lam) * c / qθ) := by
    rw [h131]; ring
  rw [e, mul_eq_zero]
  exact ⟨fun h => h.resolve_left hp.ne', Or.inr⟩

/-- Pissarides, p. 72 and p. 73: the factor of proportionality `w/p = β[y + cθ/(1 − ζ)]` in
(3.18) is strictly increasing in tightness `θ` and in the valuation of leisure `ζ ∈ (0, 1)`
(for `β, c > 0`, `θ > 0`). -/
theorem income_wage_factor_mono {β c y : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    (∀ ζ θ₁ θ₂, ζ < 1 → θ₁ < θ₂ →
      β * (y + c * θ₁ / (1 - ζ)) < β * (y + c * θ₂ / (1 - ζ))) ∧
    (∀ θ ζ₁ ζ₂, 0 < θ → ζ₁ < ζ₂ → ζ₂ < 1 →
      β * (y + c * θ / (1 - ζ₁)) < β * (y + c * θ / (1 - ζ₂))) := by
  refine ⟨fun ζ θ₁ θ₂ hζ hθ => ?_, fun θ ζ₁ ζ₂ hθ hζ hζ2 => ?_⟩
  · have : c * θ₁ / (1 - ζ) < c * θ₂ / (1 - ζ) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hθ hc) (by linarith)
    nlinarith
  · have : c * θ / (1 - ζ₁) < c * θ / (1 - ζ₂) :=
      div_lt_div_of_pos_left (mul_pos hc hθ) (by linarith) (by linarith)
    nlinarith

/-- Pissarides, p. 73: "higher valuation of leisure (higher `ζ`) implies higher wages. Through the
higher wages it also implies lower labor market tightness ... and so lower job creation and
higher unemployment": if `θᵢ > 0` solve the corrected (3.21) at `ζ₁ < ζ₂ < 1`, then `θ₂ < θ₁`,
the wage factor rises, and unemployment rises (for `θq(θ)` increasing). -/
theorem income_statics_zeta {q : ℝ → ℝ} {ρ lam β c y ζ₁ ζ₂ θ₁ θ₂ : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam)
    (hβ : 0 < β) (hc : 0 < c) (hζ : ζ₁ < ζ₂) (hζ2 : ζ₂ < 1) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : income_jc q ρ β ζ₁ c y θ₁ = 0)
    (h₂ : income_jc q ρ β ζ₂ c y θ₂ = 0) :
    θ₂ < θ₁ ∧ β * (y + c * θ₁ / (1 - ζ₁)) < β * (y + c * θ₂ / (1 - ζ₂)) ∧
      matching_ssUnemp q lam θ₁ < matching_ssUnemp q lam θ₂ := by
  have hζ1 : ζ₁ < 1 := hζ.trans hζ2
  have hlt : θ₂ < θ₁ := by
    by_contra h
    have hle : θ₁ ≤ θ₂ := not_lt.mp h
    have h3 : income_jc q ρ β ζ₂ c y θ₂ ≤ income_jc q ρ β ζ₂ c y θ₁ :=
      (income_jc_strictAnti hρ hβ hc hζ2 hq hanti).antitoneOn hθ₁ hθ₂ hle
    have h4 : income_jc q ρ β ζ₂ c y θ₁ < income_jc q ρ β ζ₁ c y θ₁ := by
      simp only [income_jc]
      have : β * c * θ₁ / (1 - ζ₁) < β * c * θ₁ / (1 - ζ₂) :=
        div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
      linarith
    linarith
  refine ⟨hlt, ?_, statics_u_anti hlam hq hmono hθ₂ hlt⟩
  -- wages: `βcθ/(1 − ζ) = (1 − β)y − ρc/q(θ)` and `q(θ₁) < q(θ₂)`
  simp only [income_jc] at h₁ h₂
  have hqq : q θ₁ < q θ₂ := hanti hθ₂ hθ₁ hlt
  have h5 : ρ * c / q θ₂ < ρ * c / q θ₁ := div_lt_div_of_pos_left (by positivity) (hq θ₁ hθ₁) hqq
  have e : ∀ ζ θ, β * (y + c * θ / (1 - ζ)) = β * y + β * c * θ / (1 - ζ) := fun ζ θ => by ring
  rw [e, e]
  linarith

/-- Pissarides, p. 73: with nonhuman wealth `A > 0` and the wage (3.20), the job creation
condition (3.13) reads `income_jc = ((1 − β)ζ/(1 − ζ))rA/p`, so tightness depends on `p`:
if `θᵢ > 0` solve it at `p₁ < p₂` (same `k`), then `θ₁ < θ₂`, and unemployment is higher at
the lower productivity ("a permanent fall in productivity `p` ... can increase unemployment"). -/
theorem income_nonhuman_wealth {q : ℝ → ℝ} {ρ lam β ζ c y r A p₁ p₂ θ₁ θ₂ : ℝ} (hρ : 0 < ρ)
    (hlam : 0 < lam) (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hrA : 0 < r * A) (hp₁ : 0 < p₁) (hp : p₁ < p₂) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : p₁ * y - ((1 - β) * ζ / (1 - ζ) * (r * A) + β * (y + c * θ₁ / (1 - ζ)) * p₁) -
      ρ / q θ₁ * (p₁ * c) = 0)
    (h₂ : p₂ * y - ((1 - β) * ζ / (1 - ζ) * (r * A) + β * (y + c * θ₂ / (1 - ζ)) * p₂) -
      ρ / q θ₂ * (p₂ * c) = 0) :
    θ₁ < θ₂ ∧ matching_ssUnemp q lam θ₂ < matching_ssUnemp q lam θ₁ := by
  have hp₂ : 0 < p₂ := hp₁.trans hp
  set a : ℝ := (1 - β) * ζ / (1 - ζ) * (r * A) with ha
  have ha0 : 0 < a := by
    have : 0 < 1 - β := by linarith
    have : 0 < 1 - ζ := by linarith
    positivity
  have key : ∀ p θ, 0 < p → (p * y - (a + β * (y + c * θ / (1 - ζ)) * p) -
      ρ / q θ * (p * c) = 0 ↔ income_jc q ρ β ζ c y θ = a / p) := by
    intro p θ hp
    have e : p * y - (a + β * (y + c * θ / (1 - ζ)) * p) - ρ / q θ * (p * c) =
        income_jc q ρ β ζ c y θ * p - a := by
      rw [income_jc]; ring
    rw [e, sub_eq_zero, eq_div_iff hp.ne']
  have e₁ := (key p₁ θ₁ hp₁).1 h₁
  have e₂ := (key p₂ θ₂ hp₂).1 h₂
  have hlt : a / p₂ < a / p₁ := div_lt_div_of_pos_left ha0 hp₁ hp
  have hθ : θ₁ < θ₂ := by
    by_contra h
    have h3 : income_jc q ρ β ζ c y θ₁ ≤ income_jc q ρ β ζ c y θ₂ :=
      (income_jc_strictAnti hρ hβ hc hζ1 hq hanti).antitoneOn hθ₂ hθ₁ (not_lt.mp h)
    linarith
  exact ⟨hθ, statics_u_anti hlam hq hmono hθ₁ hθ⟩

end Pissarides.BalancedGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §3.3: technological progress and the capitalization effect

Pissarides, §3.3, pp. 75–77. Labour-augmenting productivity grows at the rate `g < r`,
`p(t) = e^{gt}p₀` (3.22), the interest rate is exogenous.

* `eq_3_22`: `e^{gt}p₀` grows at the rate `g`, and a path growing at the constant rate `g` from
  `p₀` is `e^{gt}p₀`.
* `eq_3_25_26`: with constant returns the Euler conditions (3.23) and the corrected (3.24) give
  `f′(k) = r + δ` (3.25) and `f(k) − kf′(k) − w/p − ((r + λ − g)/q(θ))c = 0` (3.26).
* `eq_3_27`: with the wage (3.18), (3.26) holds iff the corrected (3.27),
  `(1 − β)[f(k) − kf′(k)] − βcθ/(1 − ζ) − ((r + λ − g)/q(θ))c = 0`;
  `eq_3_27_printed_false`: the printed coefficient `ζ/(1 − ζ)` leaves a residual `βcθ > 0`.
* `capitalization_balanced_path`: along the balanced path wages, the capital stock and the
  capital–labour ratio grow at the rate `g` (p. 76).
* `capitalization_z_growth`: if imputed income is literally `z = ζrU` (3.15) with `U` growing at
  `g`, the reservation-wage equation gives (3.17) with `ζ` replaced by `ζr/(r − g)`; the book's
  "(3.18) as before" holds when `z` is taken from (3.17), as it is in (3.45).
* `capitalization_existsUnique`: for `g < r + λ` there is exactly one `θ > 0` solving (3.27).
* `capitalization_theta_g`: "at higher `g`, `θ` is higher", with lower unemployment and more
  vacancies (p. 76), proved globally by comparing equilibria.
* `capitalization_r_minus_g`: with an endogenous interest rate the effect works through both
  `r − g` and `k`: if `r` and `r − g` both rise with `g`, `θ` falls; if `r` does not rise and
  `r − g` falls, `θ` rises. `capitalization_r_minus_g_counterexample`: the book's "it would also
  work if the difference `r − g` decreased in `g`" (p. 76) fails when `r` rises with `g`
  (through `k`), for `f(k) = √k`, `q(θ) = 1/θ`.
-/

namespace Pissarides.BalancedGrowth

open Filter Topology Pissarides.LaborMarket

/-- Pissarides, (3.22), p. 75: `p(t) = e^{gt}p₀` grows at the rate `g`, `ṗ = gp`; conversely a
path with `ṗ = gp` on `t ≥ 0` and `p(0) = p₀` is `e^{gt}p₀` there. -/
theorem eq_3_22 (g p₀ : ℝ) :
    (∀ t, HasDerivAt (fun s => Real.exp (g * s) * p₀) (g * (Real.exp (g * t) * p₀)) t) ∧
      ∀ p : ℝ → ℝ, p 0 = p₀ → (∀ t, 0 ≤ t → HasDerivAt p (g * p t) t) →
        ∀ t, 0 ≤ t → p t = Real.exp (g * t) * p₀ :=
  ⟨fun t => SargentStachurski.ContinuousTime.hasDerivAt_exp_mul g p₀ t,
    fun _ hp0 h _ ht => SargentStachurski.ContinuousTime.eq_exp_of_hasDerivAt hp0 h ht⟩

/-- Pissarides, (3.23)–(3.26), p. 75: with constant returns, `F₁ = f′(k)` and
`F₂ = f(k) − kf′(k)` (3.10)–(3.11), the Euler conditions (3.23), `F₁ − r − δ = 0`, and the
corrected (3.24), `pF₂ − w − ((r + λ − g)/q(θ))pc = 0`, are equivalent, for `p > 0`, to
`f′(k) − r − δ = 0` (3.25) and `f(k) − kf′(k) − w/p − ((r + λ − g)/q(θ))c = 0` (3.26). -/
theorem eq_3_25_26 {r lam δ g p c w Q k fk f'k F1 F2 : ℝ} (hp : 0 < p) (h310 : F1 = f'k)
    (h311 : F2 = fk - k * f'k) :
    (F1 - r - δ = 0 ∧ p * F2 - w - (r + lam - g) / Q * (p * c) = 0) ↔
      (f'k - r - δ = 0 ∧ fk - k * f'k - w / p - (r + lam - g) / Q * c = 0) := by
  rw [h310, h311]
  have e : p * (fk - k * f'k) - w - (r + lam - g) / Q * (p * c) =
      p * (fk - k * f'k - w / p - (r + lam - g) / Q * c) := by
    field_simp
  rw [e, mul_eq_zero]
  exact and_congr Iff.rfl ⟨fun h => h.resolve_left hp.ne', Or.inr⟩

/-- Pissarides, (3.27), p. 76, corrected: substituting the wage (3.18),
`w = β[f(k) − (r + δ)k + cθ/(1 − ζ)]p`, with (3.25) into (3.26) gives
`(1 − β)[f(k) − kf′(k)] − βcθ/(1 − ζ) − ((r + λ − g)/q(θ))c = 0`. -/
theorem eq_3_27 {q : ℝ → ℝ} {r lam δ g β ζ p c θ k fk f'k w : ℝ} (hp : 0 < p)
    (h325 : f'k - r - δ = 0) (h318 : w = β * (fk - (r + δ) * k + c * θ / (1 - ζ)) * p) :
    fk - k * f'k - w / p - (r + lam - g) / q θ * c = 0 ↔
      income_jc q (r + lam - g) β ζ c (fk - k * f'k) θ = 0 := by
  have hf : f'k = r + δ := by linarith
  have e : fk - k * f'k - w / p - (r + lam - g) / q θ * c =
      income_jc q (r + lam - g) β ζ c (fk - k * f'k) θ := by
    rw [h318, hf, income_jc]
    field_simp
    ring
  rw [e]

/-- Pissarides, (3.27), p. 76, as printed, with `ζ/(1 − ζ)` on `βcθ`: at a solution of the
corrected (3.27) the printed left-hand side equals `βcθ`, positive for `β, c, θ > 0`. -/
theorem eq_3_27_printed_false {q : ℝ → ℝ} {r lam g β ζ c θ y : ℝ} (hζ1 : ζ < 1)
    (h327 : income_jc q (r + lam - g) β ζ c y θ = 0) :
    (1 - β) * y - ζ / (1 - ζ) * β * c * θ - (r + lam - g) / q θ * c = β * c * θ := by
  have hζ : (1 - ζ) ≠ 0 := by linarith
  rw [income_jc] at h327
  have e : (1 - β) * y - ζ / (1 - ζ) * β * c * θ - (r + lam - g) / q θ * c =
      ((1 - β) * y - β * c * θ / (1 - ζ) - (r + lam - g) * c / q θ) + β * c * θ := by
    field_simp
    ring
  rw [e, h327, zero_add]

/-- Pissarides, p. 76: "The wage equation is, as before, (3.18) which, with constant `k`,
confirms that in the steady state wages grow at the rate `g`"; likewise the capital stock
`K = kpN` and the capital–labour ratio `K/N = kp` grow at the rate `g` ("the aggregate capital
stock, real wages, and the capital-labor ratio grow in the steady state"). -/
theorem capitalization_balanced_path (g p₀ a k N : ℝ) (t : ℝ) :
    HasDerivAt (fun s => a * (Real.exp (g * s) * p₀)) (g * (a * (Real.exp (g * t) * p₀))) t ∧
      HasDerivAt (fun s => k * (Real.exp (g * s) * p₀) * N)
        (g * (k * (Real.exp (g * t) * p₀) * N)) t := by
  have h := SargentStachurski.ContinuousTime.hasDerivAt_exp_mul g p₀ t
  refine ⟨?_, ?_⟩
  · convert h.const_mul a using 1; ring
  · convert (h.const_mul k).mul_const N using 1; ring

/-- Pissarides, p. 76 and (3.15)–(3.17): with growth, the asset value of search grows at `g`
(`U̇ = gU`), so the reservation wage equation (1.19) with the capital gain reads
`(r − g)U = z + (β/(1 − β))pcθ`. If imputed income is literally `z = ζrU` (3.15), then
`z = (ζ̃/(1 − ζ̃))(β/(1 − β))pcθ` with `ζ̃ = ζr/(r − g)` (provided `ζr < r − g`): (3.17), and
hence (3.18), hold "as before" only with `ζ` replaced by `ζ̃`. -/
theorem capitalization_z_growth {r g ζ β p c θ z U : ℝ} (hrg : 0 < r - g)
    (hζ : ζ * r < r - g) (hβ1 : β < 1) (h315 : z = ζ * r * U)
    (h119 : (r - g) * U = z + β / (1 - β) * p * c * θ) :
    z = ζ * r / (r - g) / (1 - ζ * r / (r - g)) * (β / (1 - β)) * p * c * θ := by
  have hd : 0 < r - g - ζ * r := by linarith
  have hd' : r - g - ζ * r ≠ 0 := hd.ne'
  have hrg' : r - g ≠ 0 := hrg.ne'
  have hβ : (1 - β) ≠ 0 := by linarith
  have hU : U * (r - g - ζ * r) = β / (1 - β) * p * c * θ := by
    rw [h315] at h119; linear_combination h119
  have hU' : U = β / (1 - β) * p * c * θ / (r - g - ζ * r) := by
    rw [eq_div_iff hd']; exact hU
  have e : 1 - ζ * r / (r - g) = (r - g - ζ * r) / (r - g) := by
    field_simp
  rw [h315, hU', e]
  field_simp

/-- Pissarides, p. 76: "The balanced growth equilibrium is the path for `k`, `θ` and `w`": for
`0 < r + λ − g`, `0 < β < 1`, `c > 0`, `ζ < 1`, `f(k) − kf′(k) > 0` and `q` positive, strictly
decreasing, continuous with `q(0⁺) = ∞`, exactly one `θ > 0` solves the corrected (3.27). -/
theorem capitalization_existsUnique {q : ℝ → ℝ} {r lam g β ζ c y : ℝ} (hrlg : 0 < r + lam - g)
    (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hζ1 : ζ < 1) (hy : 0 < y) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hcont : ContinuousOn q (Set.Ioi 0))
    (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃! θ : ℝ, 0 < θ ∧ income_jc q (r + lam - g) β ζ c y θ = 0 := by
  obtain ⟨θ, hθ, h⟩ := income_jc_exists hrlg hβ hβ1 hc hζ1 hy hq hcont hinada
  exact ⟨θ, ⟨hθ, h⟩, fun θ' h' => income_jc_unique hrlg hβ hc hζ1 hq hanti h'.1 hθ h'.2 h⟩

/-- Pissarides, p. 76: "By differentiation we find that at higher `g`, `θ` is higher. With higher
`θ`, wages and vacancies are both higher and unemployment lower" (the capitalization effect),
proved by comparing the equilibria at `g₁ < g₂` (same `r`, `k`): `θ₁ < θ₂`, `u₂ < u₁`,
`v₁ < v₂`, and the wage factor `β[y + cθ/(1 − ζ)]` is higher. -/
theorem capitalization_theta_g {q : ℝ → ℝ} {r lam g₁ g₂ β ζ c y θ₁ θ₂ : ℝ}
    (hrlg : 0 < r + lam - g₂) (hlam : 0 < lam) (hβ : 0 < β) (hc : 0 < c) (hζ1 : ζ < 1)
    (hg : g₁ < g₂) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : income_jc q (r + lam - g₁) β ζ c y θ₁ = 0)
    (h₂ : income_jc q (r + lam - g₂) β ζ c y θ₂ = 0) :
    θ₁ < θ₂ ∧ matching_ssUnemp q lam θ₂ < matching_ssUnemp q lam θ₁ ∧
      θ₁ * matching_ssUnemp q lam θ₁ < θ₂ * matching_ssUnemp q lam θ₂ ∧
      β * (y + c * θ₁ / (1 - ζ)) < β * (y + c * θ₂ / (1 - ζ)) := by
  have hlt : θ₁ < θ₂ := by
    by_contra h
    have hle : θ₂ ≤ θ₁ := not_lt.mp h
    have h3 : income_jc q (r + lam - g₂) β ζ c y θ₁ ≤ income_jc q (r + lam - g₂) β ζ c y θ₂ :=
      (income_jc_strictAnti hrlg hβ hc hζ1 hq hanti).antitoneOn hθ₂ hθ₁ hle
    have h4 : income_jc q (r + lam - g₁) β ζ c y θ₁ < income_jc q (r + lam - g₂) β ζ c y θ₁ := by
      simp only [income_jc]
      have : (r + lam - g₂) * c / q θ₁ < (r + lam - g₁) * c / q θ₁ :=
        div_lt_div_of_pos_right (by nlinarith) (hq θ₁ hθ₁)
      linarith
    linarith
  exact ⟨hlt, statics_u_anti hlam hq hmono hθ₁ hlt, statics_v_mono hlam hq hanti hθ₁ hlt,
    (income_wage_factor_mono hβ hc).1 ζ θ₁ θ₂ hζ1 hlt⟩

/-- Pissarides, p. 76: "In our model the capitalization effect is present because the interest
rate is exogenous. It would also work if the difference `r − g` decreased in `g` but not if
`r − g` increased in `g`." With an endogenous interest rate, `k` follows `f′(k) = r + δ`, so
`y(r) = f(k) − kf′(k)` is nonincreasing in `r` (`hy`). Compare equilibria `(rᵢ, gᵢ, θᵢ)` with
`yᵢ = y(rᵢ)`. (a) If `r₁ ≤ r₂` and `r₁ − g₁ < r₂ − g₂`, then `θ₂ < θ₁`. (b) If `r₂ ≤ r₁` and
`r₂ − g₂ < r₁ − g₁`, then `θ₁ < θ₂`. -/
theorem capitalization_r_minus_g {q : ℝ → ℝ} {lam β ζ c r₁ r₂ g₁ g₂ y₁ y₂ θ₁ θ₂ : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hζ1 : ζ < 1) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hρ₁ : 0 < r₁ + lam - g₁) (hρ₂ : 0 < r₂ + lam - g₂)
    (hy : r₁ ≤ r₂ → y₂ ≤ y₁) (hy' : r₂ ≤ r₁ → y₁ ≤ y₂)
    (h₁ : income_jc q (r₁ + lam - g₁) β ζ c y₁ θ₁ = 0)
    (h₂ : income_jc q (r₂ + lam - g₂) β ζ c y₂ θ₂ = 0) :
    (r₁ ≤ r₂ → r₁ - g₁ < r₂ - g₂ → θ₂ < θ₁) ∧ (r₂ ≤ r₁ → r₂ - g₂ < r₁ - g₁ → θ₁ < θ₂) := by
  have h1β : 0 < 1 - β := by linarith
  have key : ∀ {ra ga ya θa rb gb yb θb : ℝ}, 0 < θa → 0 < θb → 0 < rb + lam - gb →
      ya ≤ yb → rb - gb < ra - ga →
      income_jc q (ra + lam - ga) β ζ c ya θa = 0 → income_jc q (rb + lam - gb) β ζ c yb θb = 0 →
      θa < θb := by
    intro ra ga ya θa rb gb yb θb hθa hθb hρb hyy hrr ha hb
    by_contra h
    have hle : θb ≤ θa := not_lt.mp h
    have h3 : income_jc q (rb + lam - gb) β ζ c yb θa ≤ income_jc q (rb + lam - gb) β ζ c yb θb :=
      (income_jc_strictAnti hρb hβ hc hζ1 hq hanti).antitoneOn hθb hθa hle
    have h4 : income_jc q (ra + lam - ga) β ζ c ya θa <
        income_jc q (rb + lam - gb) β ζ c yb θa := by
      simp only [income_jc]
      have : (rb + lam - gb) * c / q θa < (ra + lam - ga) * c / q θa :=
        div_lt_div_of_pos_right (by nlinarith) (hq θa hθa)
      nlinarith
    linarith
  exact ⟨fun hr hrg => key hθ₂ hθ₁ hρ₁ (hy hr) hrg h₂ h₁,
    fun hr hrg => key hθ₁ hθ₂ hρ₂ (hy' hr) hrg h₁ h₂⟩

/-- Pissarides, p. 76, "It would also work if the difference `r − g` decreased in `g`", is false
when `r` itself rises with `g`: take `f(k) = √k` (so (3.25) gives `√k = 1/(2(r + δ))` and
`f(k) − kf′(k) = √k/2`), `q(θ) = 1/θ`, `δ = 0`, `λ = 1/200`, `β = 1/400`, `ζ = 1/2`, `c = 1`.
At `(g, r) = (0, 1/25)` with `k = (25/2)²` and at `(g, r) = (1/100, 49/1000)` with
`k = (500/49)²`, (3.25) and the corrected (3.27) hold at the stated `θ`; `r − g` falls from
`1/25` to `39/1000`, yet `θ` falls from `1995/16` to `35625/343`. -/
theorem capitalization_r_minus_g_counterexample :
    let q : ℝ → ℝ := fun θ => 1 / θ
    let f : ℝ → ℝ := fun k => Real.sqrt k
    let f' : ℝ → ℝ := fun k => 1 / (2 * Real.sqrt k)
    let k₁ : ℝ := (25 / 2) ^ 2
    let k₂ : ℝ := (500 / 49) ^ 2
    let θ₁ : ℝ := 1995 / 16
    let θ₂ : ℝ := 35625 / 343
    f' k₁ - 1 / 25 - 0 = 0 ∧ f' k₂ - 49 / 1000 - 0 = 0 ∧
      income_jc q (1 / 25 + 1 / 200 - 0) (1 / 400) (1 / 2) 1 (f k₁ - k₁ * f' k₁) θ₁ = 0 ∧
      income_jc q (49 / 1000 + 1 / 200 - 1 / 100) (1 / 400) (1 / 2) 1
        (f k₂ - k₂ * f' k₂) θ₂ = 0 ∧
      (49 / 1000 : ℝ) - 1 / 100 < 1 / 25 - 0 ∧ (1 / 25 : ℝ) < 49 / 1000 ∧ θ₂ < θ₁ := by
  intro q f f' k₁ k₂ θ₁ θ₂
  have s₁ : Real.sqrt k₁ = 25 / 2 := Real.sqrt_sq (by norm_num)
  have s₂ : Real.sqrt k₂ = 500 / 49 := Real.sqrt_sq (by norm_num)
  simp only [f, f', q, income_jc, s₁, s₂, k₁, k₂, θ₁, θ₂]
  norm_num

end Pissarides.BalancedGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §3.4: endogenous capital with a constant saving rate

Pissarides, §3.4, pp. 77–81, first model: national income `F(K, pN) = p(1 − u)f(k)`, saving
`s` of it finances net investment and vacancy costs `pcθu`. The technology `f` satisfies
Solow's assumptions (`Solow1956.Neoclassical.Technology`: strictly concave, Inada) and
`f′ = deriv f`.

* `eq_3_28`: the law of motion of `k = K/((1 − u)p)` (via AKMM's `eq_9_31`).
* `eq_3_29`: in the steady state `sf(k) − (g + δ)k = (u/(1 − u))cθ = λc/q(θ)`.
* `eq_3_31_32`: `k₀` (`sf′(k₀) = g + δ`) and `k₁` (`sf(k₁) = (g + δ)k₁`) exist and are unique,
  `k₀ < k₁`, and `k₀` uniquely maximises `sf(k) − (g + δ)k` (Solow1956 golden rule).
* `solow_KE_range`: a steady state with `θ > 0` has `k < k₁` and `λc/q(θ)` at most the maximum
  at `k₀` ("the maximum `θ` that can be supported"); `solow_KE_strictAnti`, `solow_KE_slope`: on
  `k ≥ k₀` the curve KE has negative slope.
* `solow_KE_two_roots`, `solow_KE_stability`: (3.29) alone does not force `k ≥ k₀`: for
  `f = √k`, `s = g + δ = 1` both `k = 1/16 < k₀ = 1/4` and `k = 9/16` solve it; the book's
  `k ∈ [k₀, k₁]` selects the root at which (3.28) is stable (`∂k̇/∂k < 0`).
* `eq_3_30`: (3.27) with `r = f′(k) − δ`; `solow_mpl_strictMono`, `solow_JC_slope`: the curve JC
  has positive slope.
* `solow_unique`: "Equilibrium is at the single intersection point of the two curves" (on
  `k ≥ k₀`).
* The classical case (KE vertical): `eq_3_33`, its Cobb–Douglas form `eq_3_34`,
  `solow_classical_instance` (the path `k₁(g) = (s/(g + δ))^{1/(1−α)}`), `eq_3_35`
  (`r = α(g + δ)/s − δ`, so `∂r/∂g = α/s`), `solow_classical_exceeds_unity` (`α/s > 1` iff
  `s < α`, so `r − g` rises with `g`) and `solow_classical_theta` (then `θ` falls with `g`).

Departure: the book's restriction to `[k₀, k₁]` ("in steady-state equilibrium, the capital stock
must take a value between `k₀` and `k₁`") is a selection of the stable root, not a consequence
of (3.29).
-/

namespace Pissarides.BalancedGrowth

open Filter Topology Pissarides.LaborMarket Solow1956.Neoclassical

/-- Pissarides, (3.28), p. 77: with labour force normalised to one, `k = K/((1 − u)p)` and
`ṗ = gp`, `k̇ = K̇/((1 − u)p) + (u̇/(1 − u) − g)k`; if `K̇ = s·p(1 − u)f(k) − δK − pcθu` (saving
finances net investment and vacancy costs) this is
`sf(k) − (δ + g − u̇/(1 − u))k − cθu/(1 − u)`. -/
theorem eq_3_28 {K u p : ℝ → ℝ} {Kd ud g t s δ c θ fk : ℝ} (hK : HasDerivAt K Kd t)
    (hu : HasDerivAt u ud t) (hp : HasDerivAt p (g * p t) t) (hK0 : 0 < K t) (hp0 : 0 < p t)
    (hu1 : u t < 1) :
    HasDerivAt (fun x => K x / (p x * (1 - u x)))
      (Kd / ((1 - u t) * p t) + (ud / (1 - u t) - g) * (K t / ((1 - u t) * p t))) t ∧
    (Kd = s * (p t * (1 - u t) * fk) - δ * K t - p t * c * θ * u t →
      Kd / ((1 - u t) * p t) + (ud / (1 - u t) - g) * (K t / ((1 - u t) * p t)) =
        s * fk - (δ + g - ud / (1 - u t)) * (K t / ((1 - u t) * p t)) -
          c * θ * (u t / (1 - u t))) := by
  have h1u : 0 < 1 - u t := by linarith
  have hL : HasDerivAt (fun x => 1 - u x) (-ud) t := hu.const_sub 1
  have h := AKMM.ContinuousTime.eq_9_31 hK hp hL hK0 hp0 h1u
  refine ⟨h.congr_deriv ?_, fun hKd => ?_⟩
  · field_simp
    ring
  · rw [hKd]
    field_simp
    ring

/-- Pissarides, (3.29), p. 78: in the steady state (`k̇ = u̇ = 0`)
`sf(k) − (g + δ)k = (u/(1 − u))cθ`, and with the Beveridge curve (3.14),
`θu/(1 − u) = λ/q(θ)`, this is `λc/q(θ)`. -/
theorem eq_3_29 {s fk g δ k c θ u lam qθ : ℝ}
    (h328 : s * fk - (δ + g - 0) * k - c * θ * (u / (1 - u)) = 0)
    (h314 : θ * u / (1 - u) = lam / qθ) :
    s * fk - (g + δ) * k = u / (1 - u) * c * θ ∧ s * fk - (g + δ) * k = lam * c / qθ := by
  have e1 : s * fk - (g + δ) * k = u / (1 - u) * c * θ := by linarith
  refine ⟨e1, ?_⟩
  rw [e1]
  calc u / (1 - u) * c * θ = θ * u / (1 - u) * c := by ring
    _ = lam * c / qθ := by rw [h314]; ring

/-- Pissarides, (3.31)–(3.32), p. 79 (Figure 3.1): for a neoclassical `f`, `0 < s` and
`g + δ > 0` there are unique `k₀ > 0` with `sf′(k₀) = g + δ` and `k₁ > 0` with
`sf(k₁) = (g + δ)k₁`; `k₀ < k₁`, and `k₀` is the unique maximiser of `sf(k) − (g + δ)k` on
`k ≥ 0` (Solow1956's golden rule). -/
theorem eq_3_31_32 {f : ℝ → ℝ} (h : Technology f) {s g δ : ℝ} (hs : 0 < s) (hgδ : 0 < g + δ) :
    ∃ k₀ k₁ : ℝ, 0 < k₀ ∧ s * deriv f k₀ = g + δ ∧ 0 < k₁ ∧ s * f k₁ = (g + δ) * k₁ ∧
      k₀ < k₁ ∧ (∀ k, 0 ≤ k → k ≠ k₀ → s * f k - (g + δ) * k < s * f k₀ - (g + δ) * k₀) ∧
      (∀ k, 0 < k → s * deriv f k = g + δ → k = k₀) ∧
      (∀ k, 0 < k → s * f k = (g + δ) * k → k = k₁) := by
  have hm : 0 < (g + δ) / s := div_pos hgδ hs
  obtain ⟨k₀, ⟨hk₀, hd₀⟩, hu₀⟩ := existsUnique_marginal_root h hm
  obtain ⟨k₁, ⟨hk₁, hr₁⟩, hu₁⟩ := existsUnique_steadyState h hs hgδ
  have hd₀' : s * deriv f k₀ = g + δ := by rw [hd₀]; field_simp
  have hr₁' : s * f k₁ = (g + δ) * k₁ := by simp only [rate] at hr₁; linarith
  have hgold : ∀ k, 0 ≤ k → k ≠ k₀ → s * f k - (g + δ) * k < s * f k₀ - (g + δ) * k₀ := by
    intro k hk hne
    have := golden_rule_maximizes h hk₀ hd₀ hk hne
    have e : ∀ x, s * f x - (g + δ) * x = s * (f x - (g + δ) / s * x) := fun x => by
      field_simp
    rw [e, e]
    exact mul_lt_mul_of_pos_left this hs
  have hne : k₁ ≠ k₀ := by
    intro he
    have hgap := h.output_gap hk₁
    rw [he] at hr₁'
    have : s * (deriv f k₀ * k₀) < s * f k₀ := mul_lt_mul_of_pos_left (he ▸ hgap) hs
    nlinarith
  have hpos : 0 < s * f k₀ - (g + δ) * k₀ := by
    have := hgold k₁ hk₁.le hne
    linarith
  have hlt : k₀ < k₁ := by
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have := rate_neg_above h hs hk₁ h1 hr₁
      simp only [rate] at this
      linarith
    · exact h1
  refine ⟨k₀, k₁, hk₀, hd₀', hk₁, hr₁', hlt, hgold, fun k hk hd => ?_, fun k hk hr => ?_⟩
  · refine hu₀ k ⟨hk, ?_⟩
    rw [eq_div_iff hs.ne']
    linarith
  · refine hu₁ k ⟨hk, ?_⟩
    simp only [rate]
    linarith

/-- Pissarides, p. 79: "in figure 3.1 equilibrium points for positive `θ` lie to the left of
`k₁` because savings have to exceed capital usage to finance the recruitment cost `c`. The
maximum `θ` that can be supported in an equilibrium is the one that gives a capital stock `k₀`":
if `k > 0` solves (3.29) with `λc/q(θ) > 0`, then `k < k₁` and `λc/q(θ)` is at most
`sf(k₀) − (g + δ)k₀`. -/
theorem solow_KE_range {f : ℝ → ℝ} (h : Technology f) {s g δ k₀ k₁ k X : ℝ} (hs : 0 < s)
    (hk₀ : 0 < k₀) (hd₀ : s * deriv f k₀ = g + δ) (hk₁ : 0 < k₁)
    (hr₁ : s * f k₁ = (g + δ) * k₁) (hk : 0 < k) (hX : 0 < X)
    (h329 : s * f k - (g + δ) * k = X) :
    k < k₁ ∧ X ≤ s * f k₀ - (g + δ) * k₀ := by
  have hr₁' : rate f s (g + δ) k₁ = 0 := by simp only [rate]; linarith
  refine ⟨?_, ?_⟩
  · by_contra hc
    rcases (not_lt.mp hc).lt_or_eq with h1 | h1
    · have := rate_neg_above h hs hk₁ h1 hr₁'
      simp only [rate] at this
      linarith
    · subst h1
      linarith
  · have hd₀' : deriv f k₀ = (g + δ) / s := by rw [eq_div_iff hs.ne']; linarith
    rcases eq_or_ne k k₀ with he | hne
    · rw [← he]; linarith
    · have := golden_rule_maximizes h hk₀ hd₀' hk.le hne
      have e : ∀ x, s * f x - (g + δ) * x = s * (f x - (g + δ) / s * x) := fun x => by
        field_simp
      rw [e] at h329 ⊢
      nlinarith

/-- Pissarides, p. 79: "In this range, `sf′(k) ≤ g + δ`": on `k ≥ k₀` the left-hand side of
(3.29), `sf(k) − (g + δ)k`, is strictly decreasing. -/
theorem solow_KE_strictAnti {f : ℝ → ℝ} (h : Technology f) {s g δ k₀ : ℝ} (hs : 0 < s)
    (hk₀ : 0 < k₀) (hd₀ : s * deriv f k₀ = g + δ) :
    StrictAntiOn (fun k => s * f k - (g + δ) * k) (Set.Ici k₀) := by
  have hsub : Set.Ici k₀ ⊆ Set.Ici 0 := fun x hx => le_trans hk₀.le hx
  apply strictAntiOn_of_deriv_neg (convex_Ici k₀)
  · exact ((h.continuous.mono hsub).const_smul s).sub
      ((continuous_const.mul continuous_id).continuousOn)
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hk₀.trans hx
    have hd := rate_hasDerivAt h s (g + δ) hx0
    have e : (fun k => s * f k - (g + δ) * k) = rate f s (g + δ) := rfl
    rw [e, hd.deriv]
    have := h.marginal_strictAnti hk₀ hx0 hx
    nlinarith

/-- Pissarides, p. 79: "the curve representing (3.29) in `θ, k` space has negative slope": if
`k₀ ≤ k₁′ < k₂′` and `θᵢ > 0` solve (3.29), `sf(kᵢ′) − (g + δ)kᵢ′ = λc/q(θᵢ)`, with `λc > 0`
and `q` positive and strictly decreasing, then `θ₂ < θ₁`. -/
theorem solow_KE_slope {f q : ℝ → ℝ} (h : Technology f) {s g δ k₀ lam c a b θ₁ θ₂ : ℝ}
    (hs : 0 < s) (hk₀ : 0 < k₀) (hd₀ : s * deriv f k₀ = g + δ) (hlc : 0 < lam * c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (ha : k₀ ≤ a) (hab : a < b)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : s * f a - (g + δ) * a = lam * c / q θ₁)
    (h₂ : s * f b - (g + δ) * b = lam * c / q θ₂) : θ₂ < θ₁ := by
  have hlt := solow_KE_strictAnti h hs hk₀ hd₀ (Set.mem_Ici.mpr ha)
    (Set.mem_Ici.mpr (ha.trans hab.le)) hab
  simp only at hlt
  rw [h₁, h₂] at hlt
  have hqq : q θ₁ < q θ₂ := by
    by_contra hc
    have : lam * c / q θ₁ ≤ lam * c / q θ₂ :=
      div_le_div_of_nonneg_left hlc.le (hq θ₂ hθ₂) (not_lt.mp hc)
    linarith
  by_contra hc
  rcases (not_lt.mp hc).lt_or_eq with h1 | h1
  · linarith [hanti hθ₁ hθ₂ h1]
  · rw [h1] at hqq; exact lt_irrefl _ hqq

/-- Pissarides, p. 79 ("in steady-state equilibrium, the capital stock must take a value between
`k₀` and `k₁`"): (3.29) does not imply `k ≥ k₀`. For `f(k) = √k`, `s = 1`, `g + δ = 1`:
`k₀ = 1/4` (`f′(1/4) = 1`), and both `k = 1/16 < k₀` and `k = 9/16` give
`sf(k) − (g + δ)k = 3/16`. -/
theorem solow_KE_two_roots :
    1 / (2 * Real.sqrt (1 / 4)) = (1 : ℝ) ∧
      Real.sqrt (1 / 16) - 1 / 16 = (3 / 16 : ℝ) ∧ Real.sqrt (9 / 16) - 9 / 16 = (3 / 16 : ℝ) ∧
      (1 / 16 : ℝ) < 1 / 4 := by
  have h1 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h2 : Real.sqrt (1 / 16) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h3 : Real.sqrt (9 / 16) = 3 / 4 := by
    rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [h1, h2, h3]
  norm_num

/-- Pissarides, (3.28) and p. 79: at fixed `u` and `θ`, `∂k̇/∂k = sf′(k) − (g + δ)`, which is
negative for `k > k₀` and positive for `0 < k < k₀`: the root of (3.29) in `(k₀, k₁)` is stable
and the root below `k₀` unstable, which is what the book's restriction to `[k₀, k₁]` selects. -/
theorem solow_KE_stability {f : ℝ → ℝ} (h : Technology f) {s g δ k₀ k : ℝ} (hs : 0 < s)
    (hk₀ : 0 < k₀) (hd₀ : s * deriv f k₀ = g + δ) (hk : 0 < k) :
    HasDerivAt (fun x => s * f x - (g + δ) * x) (s * deriv f k - (g + δ)) k ∧
      (k₀ < k → s * deriv f k - (g + δ) < 0) ∧ (k < k₀ → 0 < s * deriv f k - (g + δ)) := by
  refine ⟨rate_hasDerivAt h s (g + δ) hk, fun hlt => ?_, fun hlt => ?_⟩
  · have := h.marginal_strictAnti hk₀ hk hlt
    nlinarith
  · have := h.marginal_strictAnti hk hk₀ hlt
    nlinarith

/-- Pissarides, (3.30), p. 78: substituting (3.25), `r = f′(k) − δ`, into the corrected (3.27)
gives the job creation condition for an endogenous `r`,
`(1 − β)[f(k) − kf′(k)] − βcθ/(1 − ζ) − ((f′(k) − δ + λ − g)/q(θ))c = 0`. -/
theorem eq_3_30 {q : ℝ → ℝ} {r lam g δ β ζ c y θ f'k : ℝ} (h325 : f'k - r - δ = 0) :
    income_jc q (r + lam - g) β ζ c y θ = income_jc q (f'k - δ + lam - g) β ζ c y θ := by
  have : r = f'k - δ := by linarith
  rw [this]

/-- Pissarides, p. 79: for a neoclassical `f` the marginal product of labour per efficiency unit,
`f(k) − kf′(k)`, is strictly increasing in `k > 0`. -/
theorem solow_mpl_strictMono {f : ℝ → ℝ} (h : Technology f) :
    StrictMonoOn (fun k => f k - k * deriv f k) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  have hsl := h.concave.deriv_lt_slope (Set.mem_Ici.mpr ha'.le) (Set.mem_Ici.mpr hb'.le) hab
    (h.differentiable b hb')
  rw [slope_def_field, lt_div_iff₀ (by linarith)] at hsl
  have hd := h.marginal_strictAnti ha hb hab
  simp only
  nlinarith

/-- Pissarides, p. 79: "The second equilibrium relation, (3.30), has a positive slope": if
`(k₁′, θ₁)` and `(k₂′, θ₂)` with `0 < k₁′ < k₂′`, `θᵢ > 0` solve (3.30), with
`f′(kᵢ′) − δ + λ − g > 0`, then `θ₁ < θ₂`. -/
theorem solow_JC_slope {f q : ℝ → ℝ} (h : Technology f) {lam g δ β ζ c a b θ₁ θ₂ : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hζ1 : ζ < 1) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (ha : 0 < a) (hab : a < b) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (hρ₂ : 0 < deriv f b - δ + lam - g)
    (h₁ : income_jc q (deriv f a - δ + lam - g) β ζ c (f a - a * deriv f a) θ₁ = 0)
    (h₂ : income_jc q (deriv f b - δ + lam - g) β ζ c (f b - b * deriv f b) θ₂ = 0) :
    θ₁ < θ₂ := by
  have hb : 0 < b := ha.trans hab
  by_contra hc'
  have hle : θ₂ ≤ θ₁ := not_lt.mp hc'
  have h3 : income_jc q (deriv f b - δ + lam - g) β ζ c (f b - b * deriv f b) θ₁ ≤
      income_jc q (deriv f b - δ + lam - g) β ζ c (f b - b * deriv f b) θ₂ :=
    (income_jc_strictAnti hρ₂ hβ hc hζ1 hq hanti).antitoneOn hθ₂ hθ₁ hle
  have hy := solow_mpl_strictMono h ha hb hab
  have hd := h.marginal_strictAnti ha hb hab
  simp only at hy
  have h4 : income_jc q (deriv f a - δ + lam - g) β ζ c (f a - a * deriv f a) θ₁ <
      income_jc q (deriv f b - δ + lam - g) β ζ c (f b - b * deriv f b) θ₁ := by
    simp only [income_jc]
    have hq1 := hq θ₁ hθ₁
    have : (deriv f b - δ + lam - g) * c / q θ₁ < (deriv f a - δ + lam - g) * c / q θ₁ :=
      div_lt_div_of_pos_right (by nlinarith) hq1
    nlinarith
  linarith

/-- Pissarides, p. 79: "Equilibrium is at the single intersection point of the two curves": two
steady states `(kᵢ′, θᵢ)` with `kᵢ′ ≥ k₀`, `θᵢ > 0`, both solving (3.29) and (3.30) (with
`f′(kᵢ′) − δ + λ − g > 0`), coincide. -/
theorem solow_unique {f q : ℝ → ℝ} (h : Technology f) {s g δ k₀ lam β ζ c a b θ₁ θ₂ : ℝ}
    (hs : 0 < s) (hk₀ : 0 < k₀) (hd₀ : s * deriv f k₀ = g + δ) (hlam : 0 < lam)
    (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hζ1 : ζ < 1) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (ha : k₀ ≤ a) (hb : k₀ ≤ b) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (hρ₁ : 0 < deriv f a - δ + lam - g) (hρ₂ : 0 < deriv f b - δ + lam - g)
    (hKE₁ : s * f a - (g + δ) * a = lam * c / q θ₁)
    (hKE₂ : s * f b - (g + δ) * b = lam * c / q θ₂)
    (hJC₁ : income_jc q (deriv f a - δ + lam - g) β ζ c (f a - a * deriv f a) θ₁ = 0)
    (hJC₂ : income_jc q (deriv f b - δ + lam - g) β ζ c (f b - b * deriv f b) θ₂ = 0) :
    a = b ∧ θ₁ = θ₂ := by
  have hlc : 0 < lam * c := mul_pos hlam hc
  have ha0 : 0 < a := hk₀.trans_le ha
  have hb0 : 0 < b := hk₀.trans_le hb
  have hab : a = b := by
    rcases lt_trichotomy a b with h1 | h1 | h1
    · have e1 := solow_KE_slope h hs hk₀ hd₀ hlc hq hanti ha h1 hθ₁ hθ₂ hKE₁ hKE₂
      have e2 := solow_JC_slope h hβ hβ1 hc hζ1 hq hanti ha0 h1 hθ₁ hθ₂ hρ₂ hJC₁ hJC₂
      linarith
    · exact h1
    · have e1 := solow_KE_slope h hs hk₀ hd₀ hlc hq hanti hb h1 hθ₂ hθ₁ hKE₂ hKE₁
      have e2 := solow_JC_slope h hβ hβ1 hc hζ1 hq hanti hb0 h1 hθ₂ hθ₁ hρ₁ hJC₂ hJC₁
      linarith
  subst hab
  refine ⟨rfl, ?_⟩
  have hqq : q θ₁ = q θ₂ := by
    have := hKE₁.symm.trans hKE₂
    rw [div_eq_div_iff (hq θ₁ hθ₁).ne' (hq θ₂ hθ₂).ne'] at this
    exact (mul_left_cancel₀ hlc.ne' (by linarith : lam * c * q θ₂ = lam * c * q θ₁)).symm
  exact hanti.injOn hθ₁ hθ₂ hqq

/-- Pissarides, (3.33), p. 80: "In the classical case where the KE curve is vertical" (`k` solves
`sf(k) = (g + δ)k`, (3.32)), if `k(g)` is such a path, differentiable at `g` with
`sf′(k) − (g + δ) ≠ 0`, then `∂k/∂g = k/(sf′(k) − (g + δ))`. -/
theorem eq_3_33 {f : ℝ → ℝ} {k : ℝ → ℝ} {s δ g k' f'k : ℝ} (hk : HasDerivAt k k' g)
    (hf : HasDerivAt f f'k (k g)) (hD : s * f'k - (g + δ) ≠ 0)
    (h332 : ∀ᶠ x in 𝓝 g, s * f (k x) = (x + δ) * k x) :
    k' = k g / (s * f'k - (g + δ)) := by
  have h1 : HasDerivAt (fun x => s * f (k x) - (x + δ) * k x)
      (s * (f'k * k') - (1 * k g + (g + δ) * k')) g :=
    ((hf.comp g hk).const_mul s).sub (((hasDerivAt_id g).add_const δ).mul hk)
  have h0 : HasDerivAt (fun x => s * f (k x) - (x + δ) * k x) 0 g :=
    (hasDerivAt_const g (0 : ℝ)).congr_of_eventuallyEq
      (h332.mono fun x hx => by simp only; rw [hx, sub_self])
  have := h1.unique h0
  rw [eq_div_iff hD]
  linarith

/-- Pissarides, (3.34), p. 80: "given that in this case `g + δ = sf(k)/k` for a Cobb–Douglas
production function": with `f(k) = k^α`, `0 < α < 1`, (3.32) and (3.33) give
`∂k/∂g = −k^{2−α}/(s(1 − α))`. -/
theorem eq_3_34 {k : ℝ → ℝ} {s δ g α k' : ℝ} (hα1 : α < 1) (hs : 0 < s)
    (hk : HasDerivAt k k' g) (hk0 : 0 < k g)
    (h332 : ∀ᶠ x in 𝓝 g, s * k x ^ α = (x + δ) * k x) :
    k' = -(k g ^ (2 - α) / (s * (1 - α))) := by
  have hf : HasDerivAt (fun x : ℝ => x ^ α) (α * k g ^ (α - 1)) (k g) :=
    Real.hasDerivAt_rpow_const (Or.inl hk0.ne')
  have hgδ : g + δ = s * k g ^ (α - 1) := by
    have := h332.self_of_nhds
    rw [Real.rpow_sub_one hk0.ne']
    field_simp
    linarith
  have hD : s * (α * k g ^ (α - 1)) - (g + δ) = -((1 - α) * s * k g ^ (α - 1)) := by
    rw [hgδ]; ring
  have hpos : 0 < (1 - α) * s * k g ^ (α - 1) := by
    have := Real.rpow_pos_of_pos hk0 (α - 1)
    have : 0 < 1 - α := by linarith
    positivity
  have h := eq_3_33 (f := fun x : ℝ => x ^ α) hk hf (by rw [hD]; exact neg_ne_zero.mpr hpos.ne')
    h332
  rw [h, hD]
  have e : k g ^ (2 - α) = k g / k g ^ (α - 1) := by
    rw [show (2 - α) = 1 - (α - 1) by ring, Real.rpow_sub hk0, Real.rpow_one]
  rw [e]
  have h1 : (1 - α) ≠ 0 := by linarith
  have h2 : k g ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hk0 _).ne'
  field_simp

/-- Pissarides, (3.32)–(3.34), p. 80 (the hypotheses of `eq_3_34` are satisfiable): the path
`k₁(g) = (s/(g + δ))^{1/(1−α)}` is differentiable, positive and solves
`sk^α = (g + δ)k` for `g + δ > 0`. -/
theorem solow_classical_instance {s δ α : ℝ} (hs : 0 < s) (hα1 : α < 1) {g : ℝ}
    (hgδ : 0 < g + δ) :
    DifferentiableAt ℝ (fun x => (s / (x + δ)) ^ (1 / (1 - α))) g ∧
      0 < (s / (g + δ)) ^ (1 / (1 - α)) ∧
      ∀ᶠ x in 𝓝 g, s * ((s / (x + δ)) ^ (1 / (1 - α))) ^ α =
        (x + δ) * (s / (x + δ)) ^ (1 / (1 - α)) := by
  have h1α : 0 < 1 - α := by linarith
  refine ⟨?_, Real.rpow_pos_of_pos (div_pos hs hgδ) _, ?_⟩
  · have hd : DifferentiableAt ℝ (fun x => s / (x + δ)) g :=
      (differentiableAt_const s).div ((differentiableAt_id).add_const δ) hgδ.ne'
    exact hd.rpow_const (Or.inl (div_pos hs hgδ).ne')
  · filter_upwards [lt_mem_nhds (show -δ < g by linarith)] with x hx
    have hx' : 0 < x + δ := by linarith
    have hb : 0 < s / (x + δ) := div_pos hs hx'
    set B : ℝ := s / (x + δ) with hB
    rw [← Real.rpow_mul hb.le]
    have e : B ^ (1 / (1 - α)) = B ^ (1 / (1 - α) * α) * B := by
      rw [← Real.rpow_add_one hb.ne']
      congr 1
      field_simp
      ring
    rw [e, hB]
    field_simp

/-- Pissarides, (3.35), p. 80: along the classical path, (3.25) and (3.32) give
`r + δ = αk^{α−1} = α(g + δ)/s`, so `r(g) = α(g + δ)/s − δ` and `∂r/∂g = α/s`; this equals
`−α(1 − α)k^{α−2}∂k/∂g` with `∂k/∂g` from (3.34). -/
theorem eq_3_35 {s δ α k g : ℝ} (hs : 0 < s) (hα1 : α < 1) (hk : 0 < k)
    (h332 : s * k ^ α = (g + δ) * k) :
    α * k ^ (α - 1) - δ = α * (g + δ) / s - δ ∧
      HasDerivAt (fun x => α * (x + δ) / s - δ) (α / s) g ∧
      -(α * (1 - α) * k ^ (α - 2)) * -(k ^ (2 - α) / (s * (1 - α))) = α / s := by
  have hgδ : g + δ = s * k ^ (α - 1) := by
    rw [Real.rpow_sub_one hk.ne']
    field_simp
    linarith
  refine ⟨by rw [hgδ]; field_simp, ?_, ?_⟩
  · have h := (((hasDerivAt_id g).add_const δ).const_mul α).div_const s
    exact (h.sub_const δ).congr_deriv (by ring)
  · have h1 : k ^ (α - 2) * k ^ (2 - α) = 1 := by
      rw [← Real.rpow_add hk]; simp
    have h1α : (1 - α) ≠ 0 := by linarith
    field_simp
    linear_combination α * h1

/-- Pissarides, p. 80: "The plausible parameter values (e.g., `α` ... approximately 0.3; `s` ...
usually below 0.3) give an effect that exceeds unity, implying that `r − g` rises when `g`
rises": `∂r/∂g = α/s > 1` iff `s < α`, and then `r(g) − g = (α/s − 1)g + αδ/s − δ` is strictly
increasing. -/
theorem solow_classical_exceeds_unity {s α δ : ℝ} (hs : 0 < s) :
    (1 < α / s ↔ s < α) ∧
      (s < α → StrictMono fun g : ℝ => (α * (g + δ) / s - δ) - g) := by
  refine ⟨by rw [lt_div_iff₀ hs, one_mul], fun hsα g₁ g₂ hg => ?_⟩
  simp only
  have h : (α * (g₁ + δ) / s - δ) - g₁ - ((α * (g₂ + δ) / s - δ) - g₂) =
      (α / s - 1) * (g₁ - g₂) := by
    field_simp
    ring
  have h1 : 0 < α / s - 1 := by rw [sub_pos, lt_div_iff₀ hs, one_mul]; exact hsα
  nlinarith

/-- Pissarides, p. 80: "... implying that `r − g` rises when `g` rises and so `θ` falls" (the
classical case with Cobb–Douglas `f(k) = k^α` and `s < α`). If `kᵢ > 0` solve (3.32) at
`g₁ < g₂` (`g₁ + δ > 0`), `rᵢ = αkᵢ^{α−1} − δ` (3.25) and `θᵢ > 0` solve the corrected (3.27)
at `(rᵢ, gᵢ)` with `y = (1 − α)kᵢ^α` (`= f − kf′`), then `θ₂ < θ₁`. -/
theorem solow_classical_theta {q : ℝ → ℝ} {s α δ lam β ζ c g₁ g₂ k₁ k₂ θ₁ θ₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) (hsα : s < α) (hg : g₁ < g₂)
    (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hζ1 : ζ < 1) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (h₁ : s * k₁ ^ α = (g₁ + δ) * k₁) (h₂ : s * k₂ ^ α = (g₂ + δ) * k₂)
    (hρ₁ : 0 < α * k₁ ^ (α - 1) - δ + lam - g₁) (hρ₂ : 0 < α * k₂ ^ (α - 1) - δ + lam - g₂)
    (hJC₁ : income_jc q (α * k₁ ^ (α - 1) - δ + lam - g₁) β ζ c ((1 - α) * k₁ ^ α) θ₁ = 0)
    (hJC₂ : income_jc q (α * k₂ ^ (α - 1) - δ + lam - g₂) β ζ c ((1 - α) * k₂ ^ α) θ₂ = 0) :
    θ₂ < θ₁ := by
  have r₁ := (eq_3_35 hs hα1 hk₁ h₁).1
  have r₂ := (eq_3_35 hs hα1 hk₂ h₂).1
  -- `k^{α−1} = (g + δ)/s` is decreasing in `k`, so `k₂ < k₁`
  have e₁ : k₁ ^ (α - 1) = (g₁ + δ) / s := by
    rw [Real.rpow_sub_one hk₁.ne', eq_div_iff hs.ne']; field_simp; linarith
  have e₂ : k₂ ^ (α - 1) = (g₂ + δ) / s := by
    rw [Real.rpow_sub_one hk₂.ne', eq_div_iff hs.ne']; field_simp; linarith
  have hkk : k₂ < k₁ := by
    have : k₁ ^ (α - 1) < k₂ ^ (α - 1) := by
      rw [e₁, e₂]; exact div_lt_div_of_pos_right (by linarith) hs
    exact (Real.rpow_lt_rpow_iff_of_neg hk₁ hk₂ (by linarith)).mp this
  have hy : (1 - α) * k₂ ^ α ≤ (1 - α) * k₁ ^ α :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk₂.le hkk.le hα0.le) (by linarith)
  have hr : α * k₁ ^ (α - 1) - δ < α * k₂ ^ (α - 1) - δ := by
    rw [r₁, r₂]
    have := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (by linarith : g₁ + δ < g₂ + δ) hα0) hs
    linarith
  have hrg : α * k₁ ^ (α - 1) - δ - g₁ < α * k₂ ^ (α - 1) - δ - g₂ := by
    rw [r₁, r₂]
    have := (solow_classical_exceeds_unity (α := α) (δ := δ) hs).2 hsα hg
    simp only at this
    linarith
  exact (capitalization_r_minus_g hβ hβ1 hc hζ1 hq hanti hθ₁ hθ₂ hρ₁ hρ₂ (fun _ => hy)
    (fun h => absurd h (not_le.mpr hr)) hJC₁ hJC₂).1 hr.le hrg

end Pissarides.BalancedGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §3.4: the sign of the growth effect with a constant saving rate, (3.36)–(3.37)

Pissarides, pp. 80–81. Cobb–Douglas production `f(k) = k^α`, `0 < α < 1`, so (3.29) and (3.30)
read `sk^α − (g + δ)k = λc/q(θ)` and
`(1 − β)(1 − α)k^α − βcθ/(1 − ζ) − ((αk^{α−1} − δ + λ − g)/q(θ))c = 0`.

* `eq_3_36_linear`: differentiating both along a solution path `(k(g), θ(g))` gives the linear
  system `Dk′ + aθ′ = k`, `Pk′ + bθ′ = −c/q(θ)` with `D = αsk^{α−1} − (g + δ)`,
  `a = λcq′/q²`, `P = α(1 − α)k^{α−2}[(1 − β)k + c/q]`, `b = −βc/(1 − ζ) + ρcq′/q²`.
* `solow_cramer`, `eq_3_36`: on the KE branch (`D < 0`) the sign of `∂θ/∂g` is the sign of the
  corrected (3.36),
  `α(1 − α)(1 − β)k^α/D + ([α(1 − α + s)k^{α−1} − (g + δ)]/D)(c/q(θ))`;
  the printed first term lacks `(1 − β)` (`eq_3_36_printed`).
* `solow_growth_lowers_theta`: when `r = αk^{α−1} − δ > g` (the book's maintained `g < r`), both
  the corrected and the printed expressions are negative, so `∂θ/∂g < 0`;
  `solow_positive_effect`: a positive effect of growth on tightness needs `r ≤ g`.
* `eq_3_37`: `α(1 − α + s)k^{α−1} − (g + δ) = (1 − α + s)(r + δ) − (g + δ)`;
  `solow_plausible_values`: the book's values give `0.0145` and satisfy `k₀ < k < k₁`
  (`solow_plausible_range`), and `∂θ/∂g < 0` there (`solow_plausible_negative`).

Corrections: (3.36) lacks the factor `(1 − β)` in its first term. The book's remark that "a
positive effect ... is within the range of feasible parameter values" holds only with `r ≤ g`,
outside the maintained `g < r` of §3.3; a printed-sign counterexample (with `r < g`) is in
`SolowCounterexample`.
-/

namespace Pissarides.BalancedGrowth

open Filter Topology

/-- Pissarides, (3.36), p. 80 ("differentiation of (3.29) and (3.30)"): let `k(g) > 0` and
`θ(g)` be differentiable at `g` and solve (3.29) and (3.30) with `f(k) = k^α` for all growth
rates near `g`, with `q` differentiable at `θ(g)`, `q(θ(g)) ≠ 0`. Then
`(αsk^{α−1} − (g + δ))k′ + (λcq′/q²)θ′ = k` and
`[(1 − β)α(1 − α)k^{α−1} + α(1 − α)k^{α−2}(c/q)]k′ + (−βc/(1 − ζ) + ρcq′/q²)θ′ = −c/q`, with
`ρ = αk^{α−1} − δ + λ − g`. -/
theorem eq_3_36_linear {q k θ : ℝ → ℝ} {s δ lam β ζ c α g k' θ' q' : ℝ}
    (hk : HasDerivAt k k' g) (hθ : HasDerivAt θ θ' g) (hq : HasDerivAt q q' (θ g))
    (hk0 : 0 < k g) (hq0 : q (θ g) ≠ 0)
    (hKE : ∀ᶠ x in 𝓝 g, s * k x ^ α - (x + δ) * k x - lam * c / q (θ x) = 0)
    (hJC : ∀ᶠ x in 𝓝 g,
      income_jc q (α * k x ^ (α - 1) - δ + lam - x) β ζ c ((1 - α) * k x ^ α) (θ x) = 0) :
    (α * s * k g ^ (α - 1) - (g + δ)) * k' + lam * c * q' / q (θ g) ^ 2 * θ' = k g ∧
      ((1 - β) * (α * (1 - α) * k g ^ (α - 1)) +
          α * (1 - α) * k g ^ (α - 2) * (c / q (θ g))) * k' +
        (-(β * c / (1 - ζ)) + (α * k g ^ (α - 1) - δ + lam - g) * c * q' / q (θ g) ^ 2) * θ' =
        -(c / q (θ g)) := by
  have hkα : HasDerivAt (fun x => k x ^ α) (k' * α * k g ^ (α - 1)) g :=
    hk.rpow_const (Or.inl hk0.ne')
  have hkα1 : HasDerivAt (fun x => k x ^ (α - 1)) (k' * (α - 1) * k g ^ (α - 1 - 1)) g :=
    hk.rpow_const (Or.inl hk0.ne')
  have hqθ : HasDerivAt (fun x => q (θ x)) (q' * θ') g := hq.comp g hθ
  have hinv : HasDerivAt (fun x => (q (θ x))⁻¹) (-(q' * θ') / q (θ g) ^ 2) g := hqθ.inv hq0
  have e2 : α - 1 - 1 = α - 2 := by ring
  rw [e2] at hkα1
  refine ⟨?_, ?_⟩
  · have hD : HasDerivAt (fun x => s * k x ^ α - (x + δ) * k x - lam * c * (q (θ x))⁻¹)
        (s * (k' * α * k g ^ (α - 1)) - (1 * k g + (g + δ) * k') -
          lam * c * (-(q' * θ') / q (θ g) ^ 2)) g :=
      ((hkα.const_mul s).sub (((hasDerivAt_id g).add_const δ).mul hk)).sub
        (hinv.const_mul (lam * c))
    have h0 : HasDerivAt (fun x => s * k x ^ α - (x + δ) * k x - lam * c * (q (θ x))⁻¹) 0 g :=
      (hasDerivAt_const g (0 : ℝ)).congr_of_eventuallyEq
        (hKE.mono fun x hx => by rw [← hx]; ring)
    have := hD.unique h0
    linear_combination this
  · have hρ : HasDerivAt (fun x => (α * k x ^ (α - 1) - δ + lam - x) * c)
        ((α * (k' * (α - 1) * k g ^ (α - 2)) - 1) * c) g :=
      (((((hkα1.const_mul α).sub_const δ).add_const lam).sub (hasDerivAt_id g))).mul_const c
    have hD : HasDerivAt (fun x => (1 - β) * ((1 - α) * k x ^ α) - β * c * θ x / (1 - ζ) -
          (α * k x ^ (α - 1) - δ + lam - x) * c * (q (θ x))⁻¹)
        ((1 - β) * ((1 - α) * (k' * α * k g ^ (α - 1))) - β * c * θ' / (1 - ζ) -
          ((α * (k' * (α - 1) * k g ^ (α - 2)) - 1) * c * (q (θ g))⁻¹ +
            (α * k g ^ (α - 1) - δ + lam - g) * c * (-(q' * θ') / q (θ g) ^ 2))) g :=
      (((hkα.const_mul (1 - α)).const_mul (1 - β)).sub
        ((hθ.const_mul (β * c)).div_const (1 - ζ))).sub (hρ.mul hinv)
    have h0 : HasDerivAt (fun x => (1 - β) * ((1 - α) * k x ^ α) - β * c * θ x / (1 - ζ) -
        (α * k x ^ (α - 1) - δ + lam - x) * c * (q (θ x))⁻¹) 0 g :=
      (hasDerivAt_const g (0 : ℝ)).congr_of_eventuallyEq
        (hJC.mono fun x hx => by rw [← hx, income_jc]; ring)
    have := hD.unique h0
    linear_combination this

/-- Pissarides, (3.36), p. 80 (Cramer's rule): if `Dk′ + aθ′ = k` and `Pk′ + bθ′ = −X` with
`D < 0`, `a < 0`, `P > 0`, `b < 0`, then `θ′ = −D·E/(bD − aP)` where `E = (kP + DX)/D`, and
`bD − aP > 0`; so `θ′` has the sign of `E`. -/
theorem solow_cramer {D a P b k X k' θ' : ℝ} (hD : D < 0) (ha : a < 0) (hP : 0 < P) (hb : b < 0)
    (h1 : D * k' + a * θ' = k) (h2 : P * k' + b * θ' = -X) :
    0 < b * D - a * P ∧ θ' = -(D * ((k * P + D * X) / D)) / (b * D - a * P) ∧
      (0 < θ' ↔ 0 < (k * P + D * X) / D) ∧ (θ' < 0 ↔ (k * P + D * X) / D < 0) := by
  have hdet : 0 < b * D - a * P := by nlinarith
  have hθ : θ' * (b * D - a * P) = -(k * P + D * X) := by linear_combination (-P) * h1 + D * h2
  have hE : D * ((k * P + D * X) / D) = k * P + D * X := mul_div_cancel₀ _ hD.ne
  have hθ' : θ' = -(D * ((k * P + D * X) / D)) / (b * D - a * P) := by
    rw [hE, eq_div_iff hdet.ne', hθ]
  refine ⟨hdet, hθ', ?_, ?_⟩
  · rw [hθ', lt_div_iff₀ hdet, zero_mul, neg_pos]
    constructor
    · intro h; by_contra hc; nlinarith [not_lt.mp hc]
    · intro h; nlinarith
  · rw [hθ', div_lt_iff₀ hdet, zero_mul, neg_lt_zero]
    constructor
    · intro h; by_contra hc; nlinarith [not_lt.mp hc]
    · intro h; nlinarith

/-- Pissarides, (3.36), p. 80, corrected: for `f(k) = k^α`, `k > 0`,
`D = αsk^{α−1} − (g + δ)` and `P = (1 − β)α(1 − α)k^{α−1} + α(1 − α)k^{α−2}X`, the
quantity `(kP + DX)/D` is
`α(1 − α)(1 − β)k^α/D + ([α(1 − α + s)k^{α−1} − (g + δ)]/D)X` (real division, so the
identity holds also at `D = 0`). -/
theorem solow_corrected_form {α s g δ β k X : ℝ} (hk : 0 < k) :
    (k * ((1 - β) * (α * (1 - α) * k ^ (α - 1)) + α * (1 - α) * k ^ (α - 2) * X) +
        (α * s * k ^ (α - 1) - (g + δ)) * X) / (α * s * k ^ (α - 1) - (g + δ)) =
      α * (1 - α) * (1 - β) * k ^ α / (α * s * k ^ (α - 1) - (g + δ)) +
        (α * (1 - α + s) * k ^ (α - 1) - (g + δ)) / (α * s * k ^ (α - 1) - (g + δ)) * X := by
  have e1 : k * k ^ (α - 1) = k ^ α := by
    rw [Real.rpow_sub_one hk.ne']; field_simp
  have e2 : k * k ^ (α - 2) = k ^ (α - 1) := by
    rw [show α - 2 = α - 1 - 1 by ring, Real.rpow_sub_one hk.ne' (α - 1)]; field_simp
  rw [div_mul_eq_mul_div, ← add_div]
  congr 1
  linear_combination (1 - β) * α * (1 - α) * e1 + α * (1 - α) * X * e2

/-- Pissarides, (3.36), p. 80: along a solution path of (3.29)–(3.30) with `f(k) = k^α`, on the
KE branch `αsk^{α−1} < g + δ`, with `q′ < 0`, `λ, c, β > 0`, `β < 1`, `ζ < 1`, `q > 0` and
`ρ = αk^{α−1} − δ + λ − g ≥ 0`, the sign of `∂θ/∂g` is the sign of the corrected (3.36),
`α(1 − α)(1 − β)k^α/D + ([α(1 − α + s)k^{α−1} − (g + δ)]/D)(c/q(θ))`. -/
theorem eq_3_36 {q k θ : ℝ → ℝ} {s δ lam β ζ c α g k' θ' q' : ℝ}
    (hk : HasDerivAt k k' g) (hθ : HasDerivAt θ θ' g) (hq : HasDerivAt q q' (θ g))
    (hk0 : 0 < k g) (hq0 : 0 < q (θ g)) (hq' : q' < 0) (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) (hβ1 : β < 1) (hζ1 : ζ < 1)
    (hρ : 0 ≤ α * k g ^ (α - 1) - δ + lam - g) (hD : α * s * k g ^ (α - 1) < g + δ)
    (hKE : ∀ᶠ x in 𝓝 g, s * k x ^ α - (x + δ) * k x - lam * c / q (θ x) = 0)
    (hJC : ∀ᶠ x in 𝓝 g,
      income_jc q (α * k x ^ (α - 1) - δ + lam - x) β ζ c ((1 - α) * k x ^ α) (θ x) = 0) :
    (0 < θ' ↔ 0 < α * (1 - α) * (1 - β) * k g ^ α / (α * s * k g ^ (α - 1) - (g + δ)) +
        (α * (1 - α + s) * k g ^ (α - 1) - (g + δ)) / (α * s * k g ^ (α - 1) - (g + δ)) *
          (c / q (θ g))) ∧
    (θ' < 0 ↔ α * (1 - α) * (1 - β) * k g ^ α / (α * s * k g ^ (α - 1) - (g + δ)) +
        (α * (1 - α + s) * k g ^ (α - 1) - (g + δ)) / (α * s * k g ^ (α - 1) - (g + δ)) *
          (c / q (θ g)) < 0) := by
  obtain ⟨h1, h2⟩ := eq_3_36_linear hk hθ hq hk0 hq0.ne' hKE hJC
  have hD' : α * s * k g ^ (α - 1) - (g + δ) < 0 := by linarith
  have hq2 : 0 < q (θ g) ^ 2 := by positivity
  have ha : lam * c * q' / q (θ g) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hlam hc) hq') hq2
  have hP : 0 < (1 - β) * (α * (1 - α) * k g ^ (α - 1)) +
      α * (1 - α) * k g ^ (α - 2) * (c / q (θ g)) := by
    have : 0 < 1 - α := by linarith
    have : 0 < 1 - β := by linarith
    have := Real.rpow_pos_of_pos hk0 (α - 1)
    have := Real.rpow_pos_of_pos hk0 (α - 2)
    have : 0 < c / q (θ g) := div_pos hc hq0
    positivity
  have hb : -(β * c / (1 - ζ)) + (α * k g ^ (α - 1) - δ + lam - g) * c * q' / q (θ g) ^ 2 < 0 := by
    have h1 : 0 < β * c / (1 - ζ) := div_pos (mul_pos hβ hc) (by linarith)
    have h2 : (α * k g ^ (α - 1) - δ + lam - g) * c * q' / q (θ g) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hρ hc.le)
        hq'.le) hq2.le
    linarith
  obtain ⟨-, -, hpos, hneg⟩ := solow_cramer hD' ha hP hb h1 h2
  rw [solow_corrected_form hk0] at hpos hneg
  exact ⟨hpos, hneg⟩

/-- Pissarides, (3.36), p. 80, as printed: the printed expression (first term without `1 − β`)
exceeds the corrected one by `βα(1 − α)k^α/D`, which is negative on the KE branch `D < 0`. -/
theorem eq_3_36_printed {α β k D Y X : ℝ} (hD : D ≠ 0) :
    α * (1 - α) * k / D + Y / D * X - (α * (1 - α) * (1 - β) * k / D + Y / D * X) =
      β * (α * (1 - α) * k) / D := by
  field_simp
  ring

/-- Pissarides, pp. 80–81: if `r = αk^{α−1} − δ > g` (the maintained `g < r` of §3.3), and
(3.29) holds with `λc/q(θ) > 0` (so `sk^{α−1} > g + δ`), then
`α(1 − α + s)k^{α−1} − (g + δ) ≥ 0`; hence on the KE branch (`D < 0`) both the corrected and
the printed (3.36) are negative: growth lowers tightness. -/
theorem solow_growth_lowers_theta {α s g δ β k X : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hk : 0 < k)
    (hβ1 : β < 1) (hX : 0 ≤ X) (hr : g < α * k ^ (α - 1) - δ)
    (hKE : g + δ < s * k ^ (α - 1)) (hD : α * s * k ^ (α - 1) < g + δ) :
    0 ≤ α * (1 - α + s) * k ^ (α - 1) - (g + δ) ∧
      α * (1 - α) * (1 - β) * k ^ α / (α * s * k ^ (α - 1) - (g + δ)) +
        (α * (1 - α + s) * k ^ (α - 1) - (g + δ)) / (α * s * k ^ (α - 1) - (g + δ)) * X < 0 ∧
      α * (1 - α) * k ^ α / (α * s * k ^ (α - 1) - (g + δ)) +
        (α * (1 - α + s) * k ^ (α - 1) - (g + δ)) / (α * s * k ^ (α - 1) - (g + δ)) * X < 0 := by
  set K : ℝ := k ^ (α - 1) with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos hk _
  have hnum : 0 ≤ α * (1 - α + s) * K - (g + δ) := by
    by_contra hc
    have hc' : α * (1 - α + s) * K < g + δ := by linarith [not_le.mp hc]
    -- from `r > g`: `1 − α + s < 1`, i.e. `s < α`
    have h1 : s < α := by
      have : α * (1 - α + s) * K < α * K := by linarith
      have := lt_of_mul_lt_mul_right (by linarith : (1 - α + s) * (α * K) < 1 * (α * K))
        (by positivity)
      linarith
    -- from (3.29): `α(1 − α + s) < s`, i.e. `α < s`
    have h2 : α < s := by
      have : α * (1 - α + s) * K < s * K := by linarith
      have h3 := lt_of_mul_lt_mul_right this hK0.le
      nlinarith
    linarith
  have hD' : α * s * K - (g + δ) < 0 := by linarith
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk _
  have t1 : α * (1 - α) * (1 - β) * k ^ α / (α * s * K - (g + δ)) < 0 :=
    div_neg_of_pos_of_neg (by have : 0 < 1 - α := by linarith
                              have : 0 < 1 - β := by linarith
                              positivity) hD'
  have t1' : α * (1 - α) * k ^ α / (α * s * K - (g + δ)) < 0 :=
    div_neg_of_pos_of_neg (by have : 0 < 1 - α := by linarith
                              positivity) hD'
  have t2 : (α * (1 - α + s) * K - (g + δ)) / (α * s * K - (g + δ)) * X ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos hnum hD'.le) hX
  exact ⟨hnum, by linarith, by linarith⟩

/-- Pissarides, p. 81: "A positive effect, however, is within the range of feasible parameter
values": by `solow_growth_lowers_theta`, a positive corrected (3.36) on the KE branch with
(3.29) requires `r = αk^{α−1} − δ ≤ g`. -/
theorem solow_positive_effect {α s g δ β k X : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hk : 0 < k)
    (hβ1 : β < 1) (hX : 0 ≤ X) (hKE : g + δ < s * k ^ (α - 1))
    (hD : α * s * k ^ (α - 1) < g + δ)
    (hpos : 0 < α * (1 - α) * (1 - β) * k ^ α / (α * s * k ^ (α - 1) - (g + δ)) +
        (α * (1 - α + s) * k ^ (α - 1) - (g + δ)) / (α * s * k ^ (α - 1) - (g + δ)) * X) :
    α * k ^ (α - 1) - δ ≤ g := by
  by_contra h
  have := (solow_growth_lowers_theta hα0 hα1 hk hβ1 hX (not_le.mp h) hKE hD).2.1
  linarith

/-- Pissarides, (3.37), p. 80: with (3.25), `r + δ = αk^{α−1}`,
`α(1 − α + s)k^{α−1} − (g + δ) = (1 − α + s)(r + δ) − (g + δ)`. -/
theorem eq_3_37 {α s g δ r k : ℝ} (h325 : α * k ^ (α - 1) = r + δ) :
    α * (1 - α + s) * k ^ (α - 1) - (g + δ) = (1 - α + s) * (r + δ) - (g + δ) := by
  rw [← h325]; ring

/-- Pissarides, p. 81: "A plausible set of values that satisfies (3.31) and (3.32) is `α = 0.3`,
`s = 0.25`, `r = 0.04`, `δ = 0.07`, and `g = 0.02`. This set of parameter values gives 0.0145 for
the sum in (3.37)": exactly `29/2000`; and `s(r + δ) < g + δ < (s/α)(r + δ)` (which is
`k₀ < k < k₁`, `solow_plausible_range`), with `s < α`. -/
theorem solow_plausible_values :
    (1 - 3 / 10 + 1 / 4 : ℝ) * (1 / 25 + 7 / 100) - (1 / 50 + 7 / 100) = 29 / 2000 ∧
      (1 / 4 : ℝ) * (1 / 25 + 7 / 100) < 1 / 50 + 7 / 100 ∧
      (1 / 50 + 7 / 100 : ℝ) < (1 / 4) / (3 / 10) * (1 / 25 + 7 / 100) ∧
      (1 / 4 : ℝ) < 3 / 10 := by
  norm_num

/-- Pissarides, (3.31)–(3.32), p. 79, for `f(k) = k^α`: with `r + δ = αk^{α−1}` (3.25),
`sαk₀^{α−1} = g + δ` (3.31) and `sk₁^{α−1} = g + δ` (3.32), and all stocks positive,
`k₀ < k ↔ s(r + δ) < g + δ` and `k < k₁ ↔ g + δ < (s/α)(r + δ)`. -/
theorem solow_plausible_range {α s g δ r k k₀ k₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s)
    (hk : 0 < k) (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (h325 : α * k ^ (α - 1) = r + δ)
    (h331 : s * α * k₀ ^ (α - 1) = g + δ) (h332 : s * k₁ ^ (α - 1) = g + δ) :
    (k₀ < k ↔ s * (r + δ) < g + δ) ∧ (k < k₁ ↔ g + δ < s / α * (r + δ)) := by
  have hneg : α - 1 < 0 := by linarith
  have hsα : 0 < s * α := mul_pos hs hα0
  constructor
  · rw [← Real.rpow_lt_rpow_iff_of_neg hk hk₀ hneg, ← h325, ← h331]
    rw [show s * (α * k ^ (α - 1)) = s * α * k ^ (α - 1) by ring]
    constructor
    · intro h; exact mul_lt_mul_of_pos_left h hsα
    · intro h; by_contra hc
      have := mul_le_mul_of_nonneg_left (not_lt.mp hc) hsα.le
      linarith
  · rw [← Real.rpow_lt_rpow_iff_of_neg hk₁ hk hneg, ← h325, ← h332]
    have e : s / α * (α * k ^ (α - 1)) = s * k ^ (α - 1) := by field_simp
    rw [e]
    constructor
    · intro h; exact mul_lt_mul_of_pos_left h hs
    · intro h; by_contra hc
      have := mul_le_mul_of_nonneg_left (not_lt.mp hc) hs.le
      linarith

/-- Pissarides, p. 81: "This implies, as in the classical case, that plausible parameter values
give a negative effect of growth on job creation and unemployment": at `α = 0.3`, `s = 0.25`,
`r = 0.04`, `δ = 0.07`, `g = 0.02`, for any `k > 0` with `αk^{α−1} = r + δ` and any
`X = c/q(θ) ≥ 0`, the corrected (3.36) is negative. -/
theorem solow_plausible_negative {k β X : ℝ} (hk : 0 < k) (hβ1 : β < 1) (hX : 0 ≤ X)
    (h325 : (3 / 10 : ℝ) * k ^ ((3 / 10 : ℝ) - 1) = 1 / 25 + 7 / 100) :
    (3 / 10 : ℝ) * (1 - 3 / 10) * (1 - β) * k ^ (3 / 10 : ℝ) /
        (3 / 10 * (1 / 4) * k ^ ((3 / 10 : ℝ) - 1) - (1 / 50 + 7 / 100)) +
      (3 / 10 * (1 - 3 / 10 + 1 / 4) * k ^ ((3 / 10 : ℝ) - 1) - (1 / 50 + 7 / 100)) /
        (3 / 10 * (1 / 4) * k ^ ((3 / 10 : ℝ) - 1) - (1 / 50 + 7 / 100)) * X < 0 := by
  have hK : k ^ ((3 / 10 : ℝ) - 1) = 11 / 30 := by
    have : (3 / 10 : ℝ) * k ^ ((3 / 10 : ℝ) - 1) = 3 / 10 * (11 / 30) := by
      rw [h325]; norm_num
    exact mul_left_cancel₀ (by norm_num) this
  rw [hK]
  have hkα : 0 < k ^ (3 / 10 : ℝ) := Real.rpow_pos_of_pos hk _
  have hd : (3 / 10 * (1 / 4) * (11 / 30) - (1 / 50 + 7 / 100) : ℝ) < 0 := by norm_num
  have t1 : (3 / 10 : ℝ) * (1 - 3 / 10) * (1 - β) * k ^ (3 / 10 : ℝ) /
      (3 / 10 * (1 / 4) * (11 / 30) - (1 / 50 + 7 / 100)) < 0 :=
    div_neg_of_pos_of_neg (by have : 0 < 1 - β := by linarith
                              positivity) hd
  have t2 : (3 / 10 * (1 - 3 / 10 + 1 / 4) * (11 / 30) - (1 / 50 + 7 / 100) : ℝ) /
      (3 / 10 * (1 / 4) * (11 / 30) - (1 / 50 + 7 / 100)) * X ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by norm_num) hX
  linarith

end Pissarides.BalancedGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §3.4: a counterexample to the printed sign formula (3.36)

Pissarides, (3.36), p. 80. We exhibit an actual differentiable equilibrium path of (3.29)–(3.30)
along which tightness rises with the growth rate while the printed (3.36) predicts a fall.

Parameters: `f(k) = k^{1/4}`, `q(θ) = θ^{−1/2}`, `s = 3/5`, `δ = 1/5`, `λ = 2/5`, `β = 4/5`,
`ζ = 1/2`, `c = 3`. Writing `k = t⁴` and `y = √θ`, (3.29) gives
`g = (3/5)t^{−3} − (6/5)yt^{−4} − 1/5` and (3.30) becomes `A(t)y² + B(t)y − C(t) = 0` with
`A = 24/5 + (18/5)t^{−4}`, `B = 3(−(7/20)t^{−3} + 2/5)`, `C = (3/20)t`, so
`y(t) = (−B + √(B² + 4AC))/(2A)`. At `t = 1`: `y = 1/8`, `g = 1/4`, `y′ = −1/120`,
`dg/dt = −119/100 ≠ 0`; the inverse function theorem turns `t ↦ g` into a path `g ↦ (k, θ)`
near `g = 1/4`.

* `solowcex_root`: `y(t) > 0` is a root of `Ay² + By − C` for `t > 0`.
* `solowcex_derivs`: the strict derivatives of `y` and `g` at `t = 1`.
* `eq_3_36_printed_counterexample`: along the path, `k = 1` and `θ = 1/64` at `g = 1/4`,
  `∂θ/∂g > 0` (by the corrected `eq_3_36`, which gives the sign of the corrected expression
  `1/64`), while the printed (3.36) evaluates to `−31/64`. Here `r = 1/20 < g = 1/4`, as
  `solow_positive_effect` requires.
-/

namespace Pissarides.BalancedGrowth

open Filter Topology

/-- Pissarides, (3.30), p. 78, for the counterexample: `A(t) = 24/5 + (18/5)/t⁴`. -/
noncomputable def solowcex_A (t : ℝ) : ℝ := 24 / 5 + 18 / 5 / t ^ 4

/-- Pissarides, (3.30), p. 78, for the counterexample: `B(t) = 3(−(7/20)/t³ + 2/5)`. -/
noncomputable def solowcex_B (t : ℝ) : ℝ := 3 * (-(7 / 20) / t ^ 3 + 2 / 5)

/-- Pissarides, (3.30), p. 78, for the counterexample: `C(t) = (3/20)t`. -/
noncomputable def solowcex_C (t : ℝ) : ℝ := 3 / 20 * t

/-- Pissarides, (3.30), p. 78, for the counterexample: `y(t) = √θ`, the positive root. -/
noncomputable def solowcex_Y (t : ℝ) : ℝ :=
  (-solowcex_B t + Real.sqrt (solowcex_B t ^ 2 + 4 * solowcex_A t * solowcex_C t)) /
    (2 * solowcex_A t)

/-- Pissarides, (3.29), p. 78, for the counterexample: the growth rate at which `(t⁴, y(t)²)`
solves (3.29), `g(t) = (3/5)/t³ − (6/5)y(t)/t⁴ − 1/5`. -/
noncomputable def solowcex_G (t : ℝ) : ℝ := 3 / 5 / t ^ 3 - 6 / 5 * solowcex_Y t / t ^ 4 - 1 / 5

/-- Pissarides, (3.30), p. 78 (counterexample): for `t > 0`, `y(t) > 0` and
`A(t)y(t)² + B(t)y(t) − C(t) = 0`. -/
theorem solowcex_root {t : ℝ} (ht : 0 < t) :
    0 < solowcex_Y t ∧
      solowcex_A t * solowcex_Y t ^ 2 + solowcex_B t * solowcex_Y t - solowcex_C t = 0 := by
  have hA : 0 < solowcex_A t := by unfold solowcex_A; positivity
  have hC : 0 < solowcex_C t := by unfold solowcex_C; positivity
  set A := solowcex_A t
  set B := solowcex_B t
  set C := solowcex_C t
  have hD : 0 ≤ B ^ 2 + 4 * A * C := by positivity
  have hs := Real.sq_sqrt hD
  have hsB : |B| < Real.sqrt (B ^ 2 + 4 * A * C) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hpos : 0 < -B + Real.sqrt (B ^ 2 + 4 * A * C) := by
    have := le_abs_self B; linarith
  have hY : solowcex_Y t = (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) := rfl
  refine ⟨by rw [hY]; exact div_pos hpos (by positivity), ?_⟩
  have hA0 : A ≠ 0 := hA.ne'
  have e : A * solowcex_Y t ^ 2 + B * solowcex_Y t - C =
      (Real.sqrt (B ^ 2 + 4 * A * C) ^ 2 - (B ^ 2 + 4 * A * C)) / (4 * A) := by
    rw [hY]; field_simp; ring
  rw [e, hs, sub_self, zero_div]

/-- Pissarides, (3.36), p. 80 (counterexample): at `t = 1`, `y = 1/8`, `g = 1/4`, and `y` and `g`
have strict derivatives `−1/120` and `−119/100`. -/
theorem solowcex_derivs :
    solowcex_Y 1 = 1 / 8 ∧ solowcex_G 1 = 1 / 4 ∧ HasStrictDerivAt solowcex_Y (-1 / 120) 1 ∧
      HasStrictDerivAt solowcex_G (-119 / 100) 1 := by
  have hA1 : solowcex_A 1 = 42 / 5 := by unfold solowcex_A; norm_num
  have hB1 : solowcex_B 1 = 3 / 20 := by unfold solowcex_B; norm_num
  have hC1 : solowcex_C 1 = 3 / 20 := by unfold solowcex_C; norm_num
  have hs1 : Real.sqrt (solowcex_B 1 ^ 2 + 4 * solowcex_A 1 * solowcex_C 1) = 9 / 4 := by
    rw [hA1, hB1, hC1, show ((3 : ℝ) / 20) ^ 2 + 4 * (42 / 5) * (3 / 20) = (9 / 4) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hY1 : solowcex_Y 1 = 1 / 8 := by
    simp only [solowcex_Y]; rw [hs1, hB1, hA1]; norm_num
  have hp4 : HasStrictDerivAt (fun t : ℝ => t ^ 4) 4 1 :=
    (hasStrictDerivAt_pow 4 (1 : ℝ)).congr_deriv (by norm_num)
  have hp3 : HasStrictDerivAt (fun t : ℝ => t ^ 3) 3 1 :=
    (hasStrictDerivAt_pow 3 (1 : ℝ)).congr_deriv (by norm_num)
  have hAd : HasStrictDerivAt solowcex_A (-72 / 5) 1 := by
    have := ((hasStrictDerivAt_const (1 : ℝ) (18 / 5 : ℝ)).fun_div hp4 (by norm_num)).const_add
      (24 / 5 : ℝ)
    exact this.congr_deriv (by norm_num)
  have hBd : HasStrictDerivAt solowcex_B (63 / 20) 1 := by
    have := (((hasStrictDerivAt_const (1 : ℝ) (-(7 / 20) : ℝ)).fun_div hp3 (by norm_num)).add_const
      (2 / 5 : ℝ)).const_mul (3 : ℝ)
    exact this.congr_deriv (by norm_num)
  have hCd : HasStrictDerivAt solowcex_C (3 / 20) 1 := by
    have := (hasStrictDerivAt_id (1 : ℝ)).const_mul (3 / 20 : ℝ)
    exact this.congr_deriv (by norm_num)
  have hDd : HasStrictDerivAt (fun t => solowcex_B t ^ 2 + 4 * solowcex_A t * solowcex_C t)
      (-531 / 200) 1 := by
    have := (hBd.pow 2).add ((hAd.const_mul 4).mul hCd)
    refine this.congr_deriv ?_
    rw [hA1, hB1, hC1]; norm_num
  have hsq := hDd.sqrt (by rw [hA1, hB1, hC1]; norm_num)
  have hYd : HasStrictDerivAt solowcex_Y (-1 / 120) 1 := by
    have := (hBd.neg.add hsq).fun_div (hAd.const_mul 2) (by rw [hA1]; norm_num)
    refine this.congr_deriv ?_
    simp only [Pi.add_apply, Pi.neg_apply]
    rw [hs1, hA1, hB1]; norm_num
  have hGd : HasStrictDerivAt solowcex_G (-119 / 100) 1 := by
    have h1 := (hasStrictDerivAt_const (1 : ℝ) (3 / 5 : ℝ)).fun_div hp3 (by norm_num)
    have h2 := (hYd.const_mul (6 / 5 : ℝ)).fun_div hp4 (by norm_num)
    have := (h1.sub h2).sub (hasStrictDerivAt_const (1 : ℝ) (1 / 5 : ℝ))
    refine this.congr_deriv ?_
    rw [hY1]; norm_num
  refine ⟨hY1, ?_, hYd, hGd⟩
  simp only [solowcex_G]; rw [hY1]; norm_num

/-- Pissarides, (3.36), p. 80, as printed, is false. With `f(k) = k^{1/4}`,
`q(θ) = θ^{−1/2}`, `s = 3/5`, `δ = 1/5`, `λ = 2/5`, `β = 4/5`, `ζ = 1/2`, `c = 3`, there is a
path `g ↦ (k(g), θ(g))` solving (3.29) and (3.30) for all growth rates near `g = 1/4`, with
`k(1/4) = 1`, `θ(1/4) = 1/64` (so `r = 1/20 < g`), along which `∂θ/∂g > 0`; the corrected
(3.36) is `1/64 > 0` while the printed (3.36) is `−31/64 < 0`. -/
theorem eq_3_36_printed_counterexample :
    let q : ℝ → ℝ := fun x => x ^ (-1 / 2 : ℝ)
    ∃ (k θ : ℝ → ℝ) (θ' : ℝ), k (1 / 4) = 1 ∧ θ (1 / 4) = 1 / 64 ∧
      HasDerivAt θ θ' (1 / 4) ∧ 0 < θ' ∧
      (∀ᶠ x in 𝓝 (1 / 4 : ℝ), 0 < k x ∧
        3 / 5 * k x ^ (1 / 4 : ℝ) - (x + 1 / 5) * k x - 2 / 5 * 3 / q (θ x) = 0 ∧
        income_jc q (1 / 4 * k x ^ ((1 / 4 : ℝ) - 1) - 1 / 5 + 2 / 5 - x) (4 / 5) (1 / 2) 3
          ((1 - 1 / 4) * k x ^ (1 / 4 : ℝ)) (θ x) = 0) ∧
      1 / 4 * (1 - 1 / 4) * (1 - 4 / 5) * k (1 / 4) ^ (1 / 4 : ℝ) /
          (1 / 4 * (3 / 5) * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - (1 / 4 + 1 / 5)) +
        (1 / 4 * (1 - 1 / 4 + 3 / 5) * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - (1 / 4 + 1 / 5)) /
          (1 / 4 * (3 / 5) * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - (1 / 4 + 1 / 5)) *
          (3 / q (θ (1 / 4))) = 1 / 64 ∧
      1 / 4 * (1 - 1 / 4) * k (1 / 4) ^ (1 / 4 : ℝ) /
          (1 / 4 * (3 / 5) * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - (1 / 4 + 1 / 5)) +
        (1 / 4 * (1 - 1 / 4 + 3 / 5) * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - (1 / 4 + 1 / 5)) /
          (1 / 4 * (3 / 5) * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - (1 / 4 + 1 / 5)) *
          (3 / q (θ (1 / 4))) = -31 / 64 ∧
      1 / 4 * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - 1 / 5 < 1 / 4 := by
  intro q
  obtain ⟨hY1, hG1, hYd, hGd⟩ := solowcex_derivs
  have hne : (-119 / 100 : ℝ) ≠ 0 := by norm_num
  set Ti := hGd.localInverse solowcex_G (-119 / 100) 1 hne with hTi
  have hTid : HasStrictDerivAt Ti (-119 / 100)⁻¹ (solowcex_G 1) := hGd.to_localInverse hne
  have hright := hGd.eventually_right_inverse hne
  have hT1 : Ti (solowcex_G 1) = 1 := (hGd.eventually_left_inverse hne).self_of_nhds
  rw [hG1] at hTid hright hT1
  have hev : ∀ᶠ x in 𝓝 (1 / 4 : ℝ), 0 < Ti x := by
    have hc : Tendsto Ti (𝓝 (1 / 4)) (𝓝 1) := by
      have := hTid.hasDerivAt.continuousAt.tendsto; rwa [hT1] at this
    exact hc.eventually (lt_mem_nhds one_pos)
  -- rpow identities on the path
  have rk : ∀ T : ℝ, 0 < T → (T ^ 4) ^ (1 / 4 : ℝ) = T := fun T hT => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  have rk' : ∀ T : ℝ, 0 < T → (T ^ 4) ^ ((1 / 4 : ℝ) - 1) = 1 / T ^ 3 := fun T hT => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le, show ((4 : ℕ) : ℝ) * ((1 / 4 : ℝ) - 1) = -3 by
      norm_num, Real.rpow_neg hT.le]
    norm_num
  have rq : ∀ Y : ℝ, 0 < Y → q (Y ^ 2) = 1 / Y := fun Y hY => by
    simp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY.le, show ((2 : ℕ) : ℝ) * (-1 / 2 : ℝ) = -1 by
      norm_num, Real.rpow_neg_one, one_div]
  set k : ℝ → ℝ := fun x => Ti x ^ 4 with hk
  set θ : ℝ → ℝ := fun x => solowcex_Y (Ti x) ^ 2 with hθ
  have hk14 : k (1 / 4) = 1 := by simp only [hk, hT1]; norm_num
  have hθ14 : θ (1 / 4) = 1 / 64 := by simp only [hθ, hT1, hY1]; norm_num
  have hq64 : q (θ (1 / 4)) = 8 := by
    rw [hθ14, show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, rq _ (by norm_num)]; norm_num
  -- the path solves (3.29) and (3.30) near `g = 1/4`
  have hpath : ∀ᶠ x in 𝓝 (1 / 4 : ℝ), 0 < k x ∧
      3 / 5 * k x ^ (1 / 4 : ℝ) - (x + 1 / 5) * k x - 2 / 5 * 3 / q (θ x) = 0 ∧
      income_jc q (1 / 4 * k x ^ ((1 / 4 : ℝ) - 1) - 1 / 5 + 2 / 5 - x) (4 / 5) (1 / 2) 3
        ((1 - 1 / 4) * k x ^ (1 / 4 : ℝ)) (θ x) = 0 := by
    have kekey : ∀ T Y x : ℝ, 0 < T → 0 < Y → x = 3 / 5 / T ^ 3 - 6 / 5 * Y / T ^ 4 - 1 / 5 →
        3 / 5 * (T ^ 4) ^ (1 / 4 : ℝ) - (x + 1 / 5) * T ^ 4 - 2 / 5 * 3 / q (Y ^ 2) = 0 := by
      intro T Y x hT hY hx
      rw [rk T hT, rq Y hY, hx]
      field_simp
      ring
    have jckey : ∀ T Y x : ℝ, 0 < T → 0 < Y → x = 3 / 5 / T ^ 3 - 6 / 5 * Y / T ^ 4 - 1 / 5 →
        income_jc q (1 / 4 * (T ^ 4) ^ ((1 / 4 : ℝ) - 1) - 1 / 5 + 2 / 5 - x) (4 / 5) (1 / 2) 3
          ((1 - 1 / 4) * (T ^ 4) ^ (1 / 4 : ℝ)) (Y ^ 2) =
          -(solowcex_A T * Y ^ 2 + solowcex_B T * Y - solowcex_C T) := by
      intro T Y x hT hY hx
      simp only [income_jc, solowcex_A, solowcex_B, solowcex_C]
      rw [rk T hT, rk' T hT, rq Y hY, hx]
      field_simp
      ring
    filter_upwards [hev, hright] with x hx hgx
    obtain ⟨hY, hroot⟩ := solowcex_root hx
    have hgx' : x = 3 / 5 / Ti x ^ 3 - 6 / 5 * solowcex_Y (Ti x) / Ti x ^ 4 - 1 / 5 :=
      calc x = solowcex_G (Ti x) := hgx.symm
        _ = _ := rfl
    refine ⟨by simp only [hk]; positivity, ?_, ?_⟩
    · exact kekey _ _ _ hx hY hgx'
    · simp only [hk, hθ]
      rw [jckey _ _ _ hx hY hgx', hroot, neg_zero]
  -- derivatives along the path
  have hTd : HasDerivAt Ti (-100 / 119) (1 / 4) := by
    have := hTid.hasDerivAt; rwa [show ((-119 / 100 : ℝ))⁻¹ = -100 / 119 by norm_num] at this
  have hkd : HasDerivAt k (4 * Ti (1 / 4) ^ 3 * (-100 / 119)) (1 / 4) := by
    have := (hasDerivAt_pow 4 (Ti (1 / 4))).comp (1 / 4) hTd
    exact this.congr_deriv (by norm_num)
  have hYd' : HasDerivAt solowcex_Y (-1 / 120) (Ti (1 / 4)) := by rw [hT1]; exact hYd.hasDerivAt
  have hθd : HasDerivAt θ (2 * solowcex_Y (Ti (1 / 4)) * (-1 / 120 * (-100 / 119))) (1 / 4) := by
    have := (hasDerivAt_pow 2 (solowcex_Y (Ti (1 / 4)))).comp (1 / 4) (hYd'.comp (1 / 4) hTd)
    exact this.congr_deriv (by norm_num)
  have hqd : HasDerivAt q ((-1 / 2) * (1 / 64 : ℝ) ^ ((-1 / 2 : ℝ) - 1)) (θ (1 / 4)) := by
    rw [hθ14]; exact Real.hasDerivAt_rpow_const (Or.inl (by norm_num))
  have hq'neg : (-1 / 2) * (1 / 64 : ℝ) ^ ((-1 / 2 : ℝ) - 1) < 0 := by
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < 1 / 64 by norm_num) ((-1 / 2 : ℝ) - 1)
    linarith
  have h36 := eq_3_36 (s := 3 / 5) (δ := 1 / 5) (lam := 2 / 5) (β := 4 / 5) (ζ := 1 / 2) (c := 3)
    (α := 1 / 4) hkd hθd hqd (by rw [hk14]; norm_num) (by rw [hq64]; norm_num) hq'neg
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hk14, Real.one_rpow]; norm_num) (by rw [hk14, Real.one_rpow]; norm_num)
    (hpath.mono fun x hx => hx.2.1) (hpath.mono fun x hx => hx.2.2)
  have hEc : 1 / 4 * (1 - 1 / 4) * (1 - 4 / 5) * k (1 / 4) ^ (1 / 4 : ℝ) /
          (1 / 4 * (3 / 5) * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - (1 / 4 + 1 / 5)) +
        (1 / 4 * (1 - 1 / 4 + 3 / 5) * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - (1 / 4 + 1 / 5)) /
          (1 / 4 * (3 / 5) * k (1 / 4) ^ ((1 / 4 : ℝ) - 1) - (1 / 4 + 1 / 5)) *
          (3 / q (θ (1 / 4))) = 1 / 64 := by
    rw [hk14, Real.one_rpow, Real.one_rpow, hq64]; norm_num
  have hpos : 0 < 2 * solowcex_Y (Ti (1 / 4)) * (-1 / 120 * (-100 / 119)) :=
    h36.1.2 (by rw [hEc]; norm_num)
  refine ⟨k, θ, _, hk14, hθ14, hθd, hpos, hpath, hEc, ?_, ?_⟩
  · rw [hk14, Real.one_rpow, Real.one_rpow, hq64]; norm_num
  · rw [hk14, Real.one_rpow]; norm_num

end Pissarides.BalancedGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §3.4: endogenous capital with Ramsey consumers, (3.38)–(3.41)

Pissarides, pp. 81–82. A representative household with isoelastic utility
`(C^{1−γ} − γ)/(1 − γ)` and time preference `ρ` (written `rho`) chooses `Ċ/C = (r − ρ)/γ`
(3.38).

* `eq_3_38_39`: on a balanced path `Ċ = gC`, (3.38) gives `r = γg + ρ` (3.39), uniquely;
  `ramsey_dr_dg`: `∂r/∂g = γ`.
* `eq_3_40`: `f′(k) = γg + ρ + δ` has a unique solution `k > 0` (Solow1956), and `k` falls with
  `g` for `γ > 0`.
* `ramsey_existsUnique`: (3.30) then has a unique `θ > 0`.
* `ramsey_gamma_ge_one`: "a sufficient condition for a negative effect of growth on
  unemployment is `γ ≥ 1`", proved globally (`θ` falls with `g`).
* `eq_3_41`: differentiating (3.30) given (3.40) gives the corrected (3.41),
  `∂θ/∂g = −[(1 − β)kγ + (γ − 1)c/q(θ)]/[βc/(1 − ζ) + (r + λ − g)cη/(θq(θ))]`;
  `ramsey_instance` (satisfiable hypotheses, `f(k) = k − k²/2`, `q(θ) = 1/θ`) and
  `eq_3_41_printed_false`: the printed (3.41), with `(γ − 1)/q(θ)` and `ζβc/(1 − ζ)`, gives
  `−365/2816` where the derivative is `−435/7744`.
* `ramsey_gamma_threshold`: `∂θ/∂g < 0` iff `γ > γ* = (c/q)/((1 − β)k + c/q)`, and
  `0 < γ* < 1`: "even values of `γ` below 1 imply a negative effect", and "small values of `γ`
  ... can give a positive capitalization effect".
-/

namespace Pissarides.BalancedGrowth

open Filter Topology Pissarides.LaborMarket Solow1956.Neoclassical

/-- Pissarides, (3.38)–(3.39), p. 81: "In the steady state, with output per head growing at the
exogenous rate `g`, consumption also has to grow at rate `g`": if `C > 0`, `Ċ = gC` and
`Ċ/C = (r − ρ)/γ` (3.38) with `γ > 0`, then `r = γg + ρ` (3.39). -/
theorem eq_3_38_39 {C Cd g r rho γ : ℝ} (hC : 0 < C) (hγ : 0 < γ) (hg : Cd = g * C)
    (h338 : Cd / C = (r - rho) / γ) : r = γ * g + rho := by
  rw [hg, mul_div_assoc, div_self hC.ne', mul_one, eq_div_iff hγ.ne'] at h338
  linarith

/-- Pissarides, p. 81: "from (3.39) we immediately get `∂r/∂g = γ`". -/
theorem ramsey_dr_dg (γ rho g : ℝ) : HasDerivAt (fun x => γ * x + rho) γ g := by
  simpa using ((hasDerivAt_id g).const_mul γ).add_const rho

/-- Pissarides, (3.40), p. 81: "(3.25) then gives the steady-state capital stock
`f′(k) = γg + ρ + δ`": for a neoclassical `f` and `γg + ρ + δ > 0` there is exactly one `k > 0`;
and for `γ > 0` a higher `g` gives a lower `k` (Ch. 1, `eq_1_29`). -/
theorem eq_3_40 {f : ℝ → ℝ} (h : Technology f) {γ rho δ g : ℝ} (hpos : 0 < γ * g + rho + δ) :
    (∃! k : ℝ, 0 < k ∧ deriv f k = γ * g + rho + δ) ∧
      ∀ {g₁ g₂ k₁ k₂ : ℝ}, 0 < γ → g₁ < g₂ → 0 < k₁ → 0 < k₂ →
        deriv f k₁ = γ * g₁ + rho + δ → deriv f k₂ = γ * g₂ + rho + δ → k₂ < k₁ := by
  refine ⟨existsUnique_marginal_root h hpos, ?_⟩
  intro g₁ g₂ k₁ k₂ hγ hg hk₁ hk₂ h₁ h₂
  have h₁' : deriv f k₁ = (γ * g₁ + rho) + δ := h₁
  have h₂' : deriv f k₂ = (γ * g₂ + rho) + δ := h₂
  exact (eq_1_29 h.marginal_strictAnti hk₁ hk₂ h₁' h₂').2 (by nlinarith)

/-- Pissarides, p. 81: "As before, (3.30) gives `θ`": with `r = γg + ρ`, `r + λ − g > 0` and
the hypotheses of `capitalization_existsUnique`, exactly one `θ > 0` solves (3.30). -/
theorem ramsey_existsUnique {q : ℝ → ℝ} {γ rho lam g β ζ c y : ℝ}
    (hρ : 0 < γ * g + rho + lam - g) (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hζ1 : ζ < 1)
    (hy : 0 < y) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃! θ : ℝ, 0 < θ ∧ income_jc q (γ * g + rho + lam - g) β ζ c y θ = 0 :=
  capitalization_existsUnique hρ hβ hβ1 hc hζ1 hy hq hanti hcont hinada

/-- Pissarides, p. 81: "from the job creation condition (3.30), it follows that a sufficient
condition for a negative effect of growth on unemployment is `γ ≥ 1`": for a neoclassical `f`,
if `(kᵢ, θᵢ)` solve (3.40) and (3.30) at `g₁ < g₂` (with `γ ≥ 1`), then `θ₂ < θ₁` and
unemployment is higher at `g₂`. -/
theorem ramsey_gamma_ge_one {f q : ℝ → ℝ} (h : Technology f)
    {γ rho δ lam β ζ c g₁ g₂ k₁ k₂ θ₁ θ₂ : ℝ} (hγ : 1 ≤ γ) (hg : g₁ < g₂) (hlam : 0 < lam)
    (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hζ1 : ζ < 1) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hρ₂ : 0 < γ * g₂ + rho + lam - g₂)
    (h₁ : deriv f k₁ = γ * g₁ + rho + δ) (h₂ : deriv f k₂ = γ * g₂ + rho + δ)
    (hJC₁ : income_jc q (γ * g₁ + rho + lam - g₁) β ζ c (f k₁ - k₁ * deriv f k₁) θ₁ = 0)
    (hJC₂ : income_jc q (γ * g₂ + rho + lam - g₂) β ζ c (f k₂ - k₂ * deriv f k₂) θ₂ = 0) :
    θ₂ < θ₁ ∧ matching_ssUnemp q lam θ₁ < matching_ssUnemp q lam θ₂ := by
  have hkk : k₂ < k₁ := (eq_3_40 (g := g₁) h (rho := rho) (δ := δ)
    (by rw [← h₁]; exact h.marginal_positive k₁ hk₁)).2 (by linarith) hg hk₁ hk₂ h₁ h₂
  have hy : f k₂ - k₂ * deriv f k₂ < f k₁ - k₁ * deriv f k₁ := solow_mpl_strictMono h hk₂ hk₁ hkk
  have hlt : θ₂ < θ₁ := by
    by_contra hc'
    have hle : θ₁ ≤ θ₂ := not_lt.mp hc'
    have h3 : income_jc q (γ * g₂ + rho + lam - g₂) β ζ c (f k₂ - k₂ * deriv f k₂) θ₂ ≤
        income_jc q (γ * g₂ + rho + lam - g₂) β ζ c (f k₂ - k₂ * deriv f k₂) θ₁ :=
      (income_jc_strictAnti hρ₂ hβ hc hζ1 hq hanti).antitoneOn hθ₁ hθ₂ hle
    have h4 : income_jc q (γ * g₂ + rho + lam - g₂) β ζ c (f k₂ - k₂ * deriv f k₂) θ₁ <
        income_jc q (γ * g₁ + rho + lam - g₁) β ζ c (f k₁ - k₁ * deriv f k₁) θ₁ := by
      simp only [income_jc]
      have hm := mul_nonneg (mul_nonneg (sub_nonneg.2 hγ) (sub_nonneg.2 hg.le)) hc.le
      have : (γ * g₁ + rho + lam - g₁) * c / q θ₁ ≤ (γ * g₂ + rho + lam - g₂) * c / q θ₁ :=
        div_le_div_of_nonneg_right (by nlinarith [hm]) (hq θ₁ hθ₁).le
      have h1β : 0 < 1 - β := by linarith
      nlinarith
    linarith
  exact ⟨hlt, statics_u_anti hlam hq hmono hθ₂ hlt⟩

/-- Pissarides, (3.41), p. 81, corrected: let `k(g)`, `θ(g)` be differentiable at `g` and solve
(3.40), `f′(k) = γg + ρ + δ`, and (3.30) with `r = γg + ρ` for all growth rates near `g`, with
`f′` differentiable at `k(g)` (second derivative `f″`), `q` differentiable at `θ(g)`,
`q(θ), θ ≠ 0` and `η = −θq′/q`. Then `f″k′ = γ` and
`θ′[βc/(1 − ζ) + (r + λ − g)cη/(θq(θ))] = −[(1 − β)kγ + (γ − 1)c/q(θ)]`. -/
theorem eq_3_41 {f fd q k θ : ℝ → ℝ} {γ rho δ lam β ζ c g k' θ' f2 q' η : ℝ}
    (hk : HasDerivAt k k' g) (hθ : HasDerivAt θ θ' g) (hf : HasDerivAt f (fd (k g)) (k g))
    (hfd : HasDerivAt fd f2 (k g)) (hq : HasDerivAt q q' (θ g)) (hq0 : q (θ g) ≠ 0)
    (hθ0 : θ g ≠ 0) (hη : η = -(θ g) * q' / q (θ g))
    (h340 : ∀ᶠ x in 𝓝 g, fd (k x) = γ * x + rho + δ)
    (h330 : ∀ᶠ x in 𝓝 g,
      income_jc q (γ * x + rho + lam - x) β ζ c (f (k x) - k x * fd (k x)) (θ x) = 0) :
    f2 * k' = γ ∧
      θ' * (β * c / (1 - ζ) + (γ * g + rho + lam - g) * c * η / (θ g * q (θ g))) =
        -((1 - β) * k g * γ + (γ - 1) * c / q (θ g)) := by
  have hfdk : HasDerivAt (fun x => fd (k x)) (f2 * k') g := hfd.comp g hk
  have hγ : f2 * k' = γ := by
    have h1 : HasDerivAt (fun x => fd (k x)) γ g := by
      have := ((hasDerivAt_id g).const_mul γ).add_const (rho + δ)
      refine (this.congr_deriv (by simp)).congr_of_eventuallyEq ?_
      exact h340.mono fun x hx => by simp only [id]; rw [hx]; ring
    exact hfdk.unique h1
  refine ⟨hγ, ?_⟩
  have hy : HasDerivAt (fun x => f (k x) - k x * fd (k x))
      (fd (k g) * k' - (k' * fd (k g) + k g * (f2 * k'))) g :=
    (hf.comp g hk).sub (hk.mul hfdk)
  have hqθ : HasDerivAt (fun x => q (θ x)) (q' * θ') g := hq.comp g hθ
  have hinv : HasDerivAt (fun x => (q (θ x))⁻¹) (-(q' * θ') / q (θ g) ^ 2) g := hqθ.inv hq0
  have hρ : HasDerivAt (fun x => (γ * x + rho + lam - x) * c) ((γ * 1 - 1) * c) g :=
    (((((hasDerivAt_id g).const_mul γ).add_const rho).add_const lam).sub
      (hasDerivAt_id g)).mul_const c
  have hD : HasDerivAt (fun x => (1 - β) * (f (k x) - k x * fd (k x)) - β * c * θ x / (1 - ζ) -
        (γ * x + rho + lam - x) * c * (q (θ x))⁻¹)
      ((1 - β) * (fd (k g) * k' - (k' * fd (k g) + k g * (f2 * k'))) - β * c * θ' / (1 - ζ) -
        ((γ * 1 - 1) * c * (q (θ g))⁻¹ +
          (γ * g + rho + lam - g) * c * (-(q' * θ') / q (θ g) ^ 2))) g :=
    ((hy.const_mul (1 - β)).sub ((hθ.const_mul (β * c)).div_const (1 - ζ))).sub (hρ.mul hinv)
  have h0 : HasDerivAt (fun x => (1 - β) * (f (k x) - k x * fd (k x)) - β * c * θ x / (1 - ζ) -
      (γ * x + rho + lam - x) * c * (q (θ x))⁻¹) 0 g :=
    (hasDerivAt_const g (0 : ℝ)).congr_of_eventuallyEq
      (h330.mono fun x hx => by rw [← hx, income_jc]; ring)
  have key := hD.unique h0
  rw [hγ] at key
  have hη' : (γ * g + rho + lam - g) * c * η / (θ g * q (θ g)) =
      -((γ * g + rho + lam - g) * c * q' / q (θ g) ^ 2) := by
    rw [hη]
    field_simp
  rw [hη']
  linear_combination (-1 : ℝ) * key

/-- Pissarides, (3.41), p. 81 (the hypotheses of `eq_3_41` are satisfiable): with
`f(k) = k − k²/2` (`f′ = 1 − k`, `f″ = −1`), `q(θ) = 1/θ` (so `η = 1`), `γ = 1/2`,
`ρ = 1/20`, `δ = 1/5`, `λ = 1/20`, `β = ζ = 1/2`, `c = 2`, the path `k(g) = 3/4 − g/2`,
`θ(g) = k(g)²/(8(11/10 − g/2))` solves (3.40) and (3.30) near `g = 0`. -/
theorem ramsey_instance :
    let k : ℝ → ℝ := fun g => 3 / 4 - g / 2
    let θ : ℝ → ℝ := fun g => (3 / 4 - g / 2) ^ 2 / (8 * (11 / 10 - g / 2))
    let f : ℝ → ℝ := fun x => x - x * x / 2
    let fd : ℝ → ℝ := fun x => 1 - x
    let q : ℝ → ℝ := fun x => x⁻¹
    HasDerivAt k (-1 / 2) 0 ∧ DifferentiableAt ℝ θ 0 ∧ HasDerivAt f (fd (k 0)) (k 0) ∧
      HasDerivAt fd (-1) (k 0) ∧ HasDerivAt q (-(θ 0 ^ 2)⁻¹) (θ 0) ∧ q (θ 0) ≠ 0 ∧
      θ 0 ≠ 0 ∧ (1 : ℝ) = -(θ 0) * (-(θ 0 ^ 2)⁻¹) / q (θ 0) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), fd (k x) = 1 / 2 * x + 1 / 20 + 1 / 5) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), income_jc q (1 / 2 * x + 1 / 20 + 1 / 20 - x) (1 / 2) (1 / 2) 2
        (f (k x) - k x * fd (k x)) (θ x) = 0) := by
  intro k θ f fd q
  have hθ0 : θ 0 = 45 / 704 := by simp only [θ]; norm_num
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), x < 1 := gt_mem_nhds (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [k]
    exact (((hasDerivAt_id (0 : ℝ)).div_const 2).const_sub (3 / 4 : ℝ)).congr_deriv (by norm_num)
  · simp only [θ]; fun_prop (disch := norm_num)
  · simp only [f, fd]
    exact ((hasDerivAt_id' (k 0)).sub (((hasDerivAt_id' (k 0)).mul
      (hasDerivAt_id' (k 0))).div_const 2)).congr_deriv (by ring)
  · simp only [fd]
    simpa using (hasDerivAt_id (k 0)).const_sub (1 : ℝ)
  · simp only [q]
    rw [hθ0]
    exact hasDerivAt_inv (by norm_num)
  · simp only [q]; rw [hθ0]; norm_num
  · rw [hθ0]; norm_num
  · simp only [q]; rw [hθ0]; norm_num
  · exact Eventually.of_forall fun x => by simp only [fd, k]; ring
  · filter_upwards [hev] with x hx
    have h3 : (8 * (11 / 10 - x / 2) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < 8 * (11 / 10 - x / 2) := by linarith
      exact this.ne'
    have hθD : θ x * (8 * (11 / 10 - x / 2)) = (3 / 4 - x / 2) ^ 2 := div_mul_cancel₀ _ h3
    simp only [income_jc, q, f, fd, k, div_inv_eq_mul]
    linear_combination (-1 / 4 : ℝ) * hθD

/-- Pissarides, (3.41), p. 81, as printed,
`∂θ/∂g = −[(1 − β)kγ + (γ − 1)/q(θ)]/[ζβc/(1 − ζ) + (r + λ − g)cη/(θq(θ))]`, is false: on the
path of `ramsey_instance` the derivative at `g = 0` is `−435/7744` (as the corrected `eq_3_41`
gives), while the printed formula gives `−365/2816`. -/
theorem eq_3_41_printed_false :
    let k : ℝ → ℝ := fun g => 3 / 4 - g / 2
    let θ : ℝ → ℝ := fun g => (3 / 4 - g / 2) ^ 2 / (8 * (11 / 10 - g / 2))
    let q : ℝ → ℝ := fun x => x⁻¹
    ∃ θ' : ℝ, HasDerivAt θ θ' 0 ∧ θ' = -435 / 7744 ∧
      -((1 - 1 / 2) * k 0 * (1 / 2) + (1 / 2 - 1) / q (θ 0)) /
        (1 / 2 * (1 / 2) * 2 / (1 - 1 / 2) +
          (1 / 2 * 0 + 1 / 20 + 1 / 20 - 0) * 2 * 1 / (θ 0 * q (θ 0))) = -365 / 2816 ∧
      θ' ≠ -365 / 2816 := by
  intro k θ q
  obtain ⟨hk, hθd, hf, hfd, hq, hq0, hθ0, hη, h340, h330⟩ := ramsey_instance
  have h41 := (eq_3_41 (γ := 1 / 2) (rho := 1 / 20) (δ := 1 / 5) (lam := 1 / 20) (β := 1 / 2)
    (ζ := 1 / 2) (c := 2) (g := 0) (k' := -1 / 2) hk hθd.hasDerivAt hf hfd hq hq0 hθ0 hη
    h340 h330).2
  have hd : deriv θ 0 = -435 / 7744 := by
    simp only [θ] at h41 ⊢
    norm_num at h41 ⊢
    linarith
  refine ⟨deriv θ 0, hθd.hasDerivAt, hd, ?_, by rw [hd]; norm_num⟩
  simp only [k, θ, q]
  norm_num

/-- Pissarides, p. 82: "It is clear from (3.41) that even values of `γ` below 1 imply a negative
effect of growth on job creation ... Small values of `γ`, however, can give a positive
capitalization effect": if `θ′·Den = −[(1 − β)kγ + (γ − 1)X]` with `Den > 0`, `k, X > 0`
(`X = c/q(θ)`) and `β < 1`, then with `γ* = X/((1 − β)k + X) ∈ (0, 1)`, `θ′ < 0` iff `γ > γ*`
and `θ′ > 0` iff `γ < γ*`. -/
theorem ramsey_gamma_threshold {θ' Den k X β γ : ℝ} (hDen : 0 < Den) (hk : 0 < k)
    (hX : 0 < X) (hβ1 : β < 1) (h : θ' * Den = -((1 - β) * k * γ + (γ - 1) * X)) :
    0 < X / ((1 - β) * k + X) ∧ X / ((1 - β) * k + X) < 1 ∧
      (θ' < 0 ↔ X / ((1 - β) * k + X) < γ) ∧ (0 < θ' ↔ γ < X / ((1 - β) * k + X)) := by
  have hA : 0 < (1 - β) * k + X := by
    have : 0 < 1 - β := by linarith
    positivity
  have e : θ' * Den = -(((1 - β) * k + X) * (γ - X / ((1 - β) * k + X))) := by
    rw [h]; field_simp; ring
  refine ⟨div_pos hX hA, (div_lt_one hA).2 (by nlinarith), ?_, ?_⟩
  · constructor
    · intro h1
      by_contra h2
      have : 0 ≤ -(((1 - β) * k + X) * (γ - X / ((1 - β) * k + X))) :=
        neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith [not_lt.mp h2]))
      nlinarith
    · intro h1
      have : -(((1 - β) * k + X) * (γ - X / ((1 - β) * k + X))) < 0 :=
        neg_neg_of_pos (mul_pos hA (by linarith))
      by_contra h2
      nlinarith [not_lt.mp h2]
  · constructor
    · intro h1
      by_contra h2
      have : -(((1 - β) * k + X) * (γ - X / ((1 - β) * k + X))) ≤ 0 :=
        neg_nonpos.2 (mul_nonneg hA.le (by linarith [not_lt.mp h2]))
      nlinarith
    · intro h1
      have : 0 < -(((1 - β) * k + X) * (γ - X / ((1 - β) * k + X))) :=
        neg_pos.2 (mul_neg_of_pos_of_neg hA (by linarith))
      by_contra h2
      nlinarith [not_lt.mp h2]

end Pissarides.BalancedGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §3.5: creative job destruction — values, wages and the optimal life of a job

Pissarides, §3.5, pp. 82–86. Technology is embodied: a job created at `τ` (its vintage) produces
`p(τ)` for ever, while the frontier grows, `p(t) = e^{gt}p₀`. Values `J(τ, t)`, `W(τ, t)`,
`U(t)` solve (3.42)–(3.45); the Nash wage (3.46)–(3.47) is renegotiated at every `t`.
Write `b = βcθ/(1 − ζ)` and `ρ = r + λ`.

* `eq_3_47_gains`: the sharing rule (3.47), holding at every `t`, also holds for the capital
  gains.
* `eq_3_48`: the corrected wage `w(τ, t) = βp(τ) + βcθp(t)/(1 − ζ)`;
  `eq_3_48_printed_false`: the printed `ζ/(1 − ζ)` understates it by `βcθp(t)`.
* `eq_3_49`: `(r + λ)J = (1 − β)p(τ) − bp(t) + J̇`.
* `creative_value`: `J(t) = ∫_t^E [(1 − β)p(τ) − bp(s)]e^{−ρ(s − t)}ds` for a destruction date
  `E = τ + T`; `eq_3_50_solves`: it solves (3.49) with `J(E) = 0`;
  `eq_3_50_integrate`: every solution of (3.49) with `J(E) = 0` is this integral.
* `eq_3_51`: the value is maximised, uniquely, at the date `E*` where the firm's share of output
  equals the cost, `(1 − β)p(τ) = bp(E*)` (3.51), whatever the current date `t` (dynamic
  consistency), with derivative zero there and `J(τ, E*) = 0`.
* `eq_3_52`: with `E* = τ + T`, (3.51) is `1 − β − be^{gT} = 0`;
  `creative_life_mono`: the life `T` falls with `θ`, `g`, `ζ` and `β`.
* `creative_wages`: `w(τ, τ + T) = p(τ)`; beyond `τ + T` wages exceed the product; a worker
  moving to a new job gets a wage jump `β(p(t) − p(τ))`; wages in a job grow, but more slowly
  than `g`, the growth rate of wages in new jobs; profits become negative after `τ + T`.

Correction: (3.48)–(3.52) carry the coefficient `ζ/(1 − ζ)` of the printed (3.18); with (3.17)
the coefficient is `1/(1 − ζ)` (`b` above).
-/

namespace Pissarides.BalancedGrowth

open Filter Topology MeasureTheory

/-- Pissarides, (3.47), p. 84: "the sharing rule in (3.47) also holds for the capital gain
terms": if `βJ = (1 − β)(W − U)` near `t` and `J, W, U` are differentiable at `t`, then
`βJ̇ = (1 − β)(Ẇ − U̇)`. -/
theorem eq_3_47_gains {J W U : ℝ → ℝ} {β Jd Wd Ud t : ℝ} (hJ : HasDerivAt J Jd t)
    (hW : HasDerivAt W Wd t) (hU : HasDerivAt U Ud t)
    (h347 : ∀ᶠ s in 𝓝 t, β * J s = (1 - β) * (W s - U s)) :
    β * Jd = (1 - β) * (Wd - Ud) := by
  have h1 := hJ.const_mul β
  have h2 := (hW.sub hU).const_mul (1 - β)
  exact h1.unique (h2.congr_of_eventuallyEq h347)

/-- Pissarides, (3.42)–(3.48), p. 84, corrected: from the asset equations at `(τ, t)`,
`rJ = p(τ) − w − λJ + J̇` (3.42), `rW = w − λ(W − U) + Ẇ` (3.43),
`rU = z + θq(W₀ − U) + U̇` (3.45) with `W₀ = W(t, t)`, the sharing rule for levels and capital
gains at `(τ, t)` and for levels at `(t, t)` with `J(t, t) = cp(t)/q(θ)` (3.53), and
`z = (ζ/(1 − ζ))(β/(1 − β))cθp(t)` (3.17), the wage is `w = βp(τ) + βcθp(t)/(1 − ζ)`. -/
theorem eq_3_48 {r lam β ζ c θ qθ pτ pt z w J Jd W Wd U Ud W₀ J₀ : ℝ} (hβ1 : β < 1)
    (hζ1 : ζ < 1) (hq : qθ ≠ 0) (h342 : r * J = pτ - w - lam * J + Jd)
    (h343 : r * W = w - lam * (W - U) + Wd) (h345 : r * U = z + θ * qθ * (W₀ - U) + Ud)
    (h347 : β * J = (1 - β) * (W - U)) (h347d : β * Jd = (1 - β) * (Wd - Ud))
    (h347₀ : β * J₀ = (1 - β) * (W₀ - U)) (h353 : J₀ = c / qθ * pt)
    (h317 : z = ζ / (1 - ζ) * (β / (1 - β)) * c * θ * pt) :
    w = β * pτ + β * c * θ * pt / (1 - ζ) := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have h1ζ : (1 - ζ) ≠ 0 := by linarith
  -- `w = βp(τ) + (1 − β)(rU − U̇)`
  have hw : w = β * pτ + (1 - β) * (r * U - Ud) := by
    have a1 : (r + lam) * J - Jd = pτ - w := by linarith
    have a2 : (r + lam) * (W - U) - (Wd - Ud) = w - (r * U - Ud) := by linarith
    have : β * (pτ - w) = (1 - β) * (w - (r * U - Ud)) := by
      rw [← a1, ← a2]; linear_combination (r + lam) * h347 - h347d
    linarith
  -- `rU − U̇ = z + βcθp(t)/(1 − β)`
  have hU : r * U - Ud = z + β / (1 - β) * c * θ * pt := by
    have hWU : W₀ - U = β / (1 - β) * J₀ := by field_simp; linarith
    rw [h345, hWU, h353]
    field_simp
    ring
  rw [hw, hU, h317]
  field_simp
  ring

/-- Pissarides, (3.48), p. 84, as printed, `w = βp(τ) + (ζ/(1 − ζ))βcθp(t)`: the corrected wage
exceeds it by `βcθp(t)`. -/
theorem eq_3_48_printed_false {β ζ c θ pτ pt w : ℝ} (hζ1 : ζ < 1)
    (h348 : w = β * pτ + β * c * θ * pt / (1 - ζ)) :
    w - (β * pτ + ζ / (1 - ζ) * β * c * θ * pt) = β * c * θ * pt := by
  have h1ζ : (1 - ζ) ≠ 0 := by linarith
  rw [h348]
  field_simp
  ring

/-- Pissarides, (3.49), p. 85: substituting the wage (3.48) into (3.42) gives
`(r + λ)J = (1 − β)p(τ) − βcθp(t)/(1 − ζ) + J̇`. -/
theorem eq_3_49 {r lam β ζ c θ pτ pt w J Jd : ℝ} (h342 : r * J = pτ - w - lam * J + Jd)
    (h348 : w = β * pτ + β * c * θ * pt / (1 - ζ)) :
    (r + lam) * J = (1 - β) * pτ - β * c * θ * pt / (1 - ζ) + Jd := by
  rw [h348] at h342; linarith

/-- Pissarides, (3.50), p. 85: the value at date `t` of a job that produces `a = (1 − β)p(τ)`
and pays the cost `bp(s) = be^{gs}p₀` until it is destroyed at `E = τ + T`,
`∫_t^E [a − be^{gs}p₀]e^{−(r + λ)(s − t)}ds`. -/
noncomputable def creative_value (ρ a b g p₀ t E : ℝ) : ℝ :=
  ∫ s in t..E, (a - b * (Real.exp (g * s) * p₀)) * Real.exp (-ρ * (s - t))

/-- Pissarides, (3.49)–(3.50), p. 85: `J(t) = creative_value` solves the asset equation (3.49),
`J̇ = ρJ − [a − be^{gt}p₀]` with `ρ = r + λ`, and vanishes at the destruction date `E`. -/
theorem eq_3_50_solves (ρ a b g p₀ E t : ℝ) :
    HasDerivAt (fun x => creative_value ρ a b g p₀ x E)
      (ρ * creative_value ρ a b g p₀ t E - (a - b * (Real.exp (g * t) * p₀))) t ∧
      creative_value ρ a b g p₀ E E = 0 := by
  refine ⟨?_, intervalIntegral.integral_same⟩
  set φ : ℝ → ℝ := fun s => (a - b * (Real.exp (g * s) * p₀)) * Real.exp (-ρ * s) with hφ
  have hφc : Continuous φ := by simp only [hφ]; fun_prop
  have hrep : ∀ x, creative_value ρ a b g p₀ x E = Real.exp (ρ * x) * ∫ s in x..E, φ s := by
    intro x
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hφ]
    have : Real.exp (-ρ * (s - x)) = Real.exp (ρ * x) * Real.exp (-ρ * s) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  have hI : HasDerivAt (fun x => ∫ s in x..E, φ s) (-φ t) t :=
    intervalIntegral.integral_hasDerivAt_left (hφc.intervalIntegrable _ _)
      (hφc.stronglyMeasurableAtFilter _ _) hφc.continuousAt
  have he : HasDerivAt (fun x => Real.exp (ρ * x)) (ρ * Real.exp (ρ * t)) t := by
    simpa using SargentStachurski.ContinuousTime.hasDerivAt_exp_mul ρ 1 t
  have h := he.mul hI
  simp only [funext hrep]
  refine h.congr_deriv ?_
  rw [hrep t]
  simp only [hφ]
  have : Real.exp (ρ * t) * Real.exp (-ρ * t) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (-(a - b * (Real.exp (g * t) * p₀))) * this

/-- Pissarides, p. 85: "integrate (3.49) from the current time to `τ + T`": if `J` solves
(3.49), `J̇ = ρJ − [a − be^{gs}p₀]`, on `[t, E]` and `J(E) = 0`, then
`J(t) = ∫_t^E [a − be^{gs}p₀]e^{−ρ(s − t)}ds`. -/
theorem eq_3_50_integrate {J : ℝ → ℝ} {ρ a b g p₀ t E : ℝ} (htE : t ≤ E)
    (hJ : ∀ s ∈ Set.Icc t E, HasDerivAt J (ρ * J s - (a - b * (Real.exp (g * s) * p₀))) s)
    (hE : J E = 0) : J t = creative_value ρ a b g p₀ t E := by
  set φ : ℝ → ℝ := fun s => (a - b * (Real.exp (g * s) * p₀)) * Real.exp (-ρ * s) with hφ
  have hφc : Continuous φ := by simp only [hφ]; fun_prop
  have hG : ∀ s ∈ Set.uIcc t E, HasDerivAt (fun x => Real.exp (-ρ * x) * J x) (-φ s) s := by
    intro s hs
    rw [Set.uIcc_of_le htE] at hs
    have he : HasDerivAt (fun x => Real.exp (-ρ * x)) (-ρ * Real.exp (-ρ * s)) s := by
      simpa using SargentStachurski.ContinuousTime.hasDerivAt_exp_mul (-ρ) 1 s
    refine (he.mul (hJ s hs)).congr_deriv ?_
    simp only [hφ]
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hφc.neg.intervalIntegrable t E)
  rw [intervalIntegral.integral_neg, hE, mul_zero, zero_sub, neg_inj] at hint
  have hrep : creative_value ρ a b g p₀ t E = Real.exp (ρ * t) * ∫ s in t..E, φ s := by
    rw [creative_value, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hφ]
    have : Real.exp (-ρ * (s - t)) = Real.exp (ρ * t) * Real.exp (-ρ * s) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  rw [hrep, hint, ← mul_assoc, ← Real.exp_add]
  simp

/-- Pissarides, (3.50)–(3.51), p. 85: with `a, b, p₀ > 0` and `g > 0`, let `E*` satisfy
(3.51), `a = be^{gE*}p₀` (the firm's share of the product equals the costs at the end of the
horizon). Then for every current date `t` and every destruction date `E ≠ E*`,
`J(t; E) < J(t; E*)`: the optimal destruction date is `E*` whatever `t` ("dynamically
consistent"); the first-order condition holds, `∂J/∂E = 0` at `E*`; and `J(E*; E*) = 0`. -/
theorem eq_3_51 {ρ a b g p₀ Es : ℝ} (hb : 0 < b) (hp₀ : 0 < p₀) (hg : 0 < g)
    (h351 : a = b * (Real.exp (g * Es) * p₀)) (t : ℝ) :
    (∀ E, E ≠ Es → creative_value ρ a b g p₀ t E < creative_value ρ a b g p₀ t Es) ∧
      HasDerivAt (fun E => creative_value ρ a b g p₀ t E) 0 Es ∧
      creative_value ρ a b g p₀ Es Es = 0 := by
  set φ : ℝ → ℝ := fun s => (a - b * (Real.exp (g * s) * p₀)) * Real.exp (-ρ * (s - t)) with hφ
  have hφc : Continuous φ := by simp only [hφ]; fun_prop
  have hpos : ∀ s, s < Es → 0 < φ s := fun s hs => by
    simp only [hφ]
    have : Real.exp (g * s) < Real.exp (g * Es) := Real.exp_lt_exp.2 (by nlinarith)
    have : b * (Real.exp (g * s) * p₀) < a := by rw [h351]; gcongr
    exact mul_pos (by linarith) (Real.exp_pos _)
  have hneg : ∀ s, Es < s → φ s < 0 := fun s hs => by
    simp only [hφ]
    have : Real.exp (g * Es) < Real.exp (g * s) := Real.exp_lt_exp.2 (by nlinarith)
    have : a < b * (Real.exp (g * s) * p₀) := by rw [h351]; gcongr
    exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
  refine ⟨fun E hE => ?_, ?_, intervalIntegral.integral_same⟩
  · have hsub : creative_value ρ a b g p₀ t E - creative_value ρ a b g p₀ t Es =
        ∫ s in Es..E, φ s :=
      intervalIntegral.integral_interval_sub_left (hφc.intervalIntegrable _ _)
        (hφc.intervalIntegrable _ _)
    rcases lt_or_gt_of_ne hE with h | h
    · have : 0 < ∫ s in E..Es, φ s :=
        intervalIntegral.intervalIntegral_pos_of_pos_on (hφc.intervalIntegrable _ _)
          (fun s hs => hpos s hs.2) h
      rw [intervalIntegral.integral_symm] at hsub
      linarith
    · have : 0 < ∫ s in Es..E, -φ s :=
        intervalIntegral.intervalIntegral_pos_of_pos_on (hφc.neg.intervalIntegrable _ _)
          (fun s hs => neg_pos.2 (hneg s hs.1)) h
      rw [intervalIntegral.integral_neg] at this
      linarith
  · have h := intervalIntegral.integral_hasDerivAt_right (hφc.intervalIntegrable t Es)
      (hφc.stronglyMeasurableAtFilter _ _) hφc.continuousAt
    refine h.congr_deriv ?_
    simp only [hφ, h351, sub_self, zero_mul]

/-- Pissarides, (3.52), p. 86, corrected: with `p(s) = e^{gs}p₀`, `p₀ > 0`, and destruction at
`τ + T`, the first-order condition (3.51), `(1 − β)p(τ) − (βcθ/(1 − ζ))p(τ + T) = 0`, is
`1 − β − (βcθ/(1 − ζ))e^{gT} = 0`. -/
theorem eq_3_52 {β ζ c θ g p₀ τ T : ℝ} (hp₀ : 0 < p₀) :
    (1 - β) * (Real.exp (g * τ) * p₀) - β * c * θ / (1 - ζ) * (Real.exp (g * (τ + T)) * p₀) = 0 ↔
      1 - β - β * c * θ / (1 - ζ) * Real.exp (g * T) = 0 := by
  have e : (1 - β) * (Real.exp (g * τ) * p₀) -
      β * c * θ / (1 - ζ) * (Real.exp (g * (τ + T)) * p₀) =
      (Real.exp (g * τ) * p₀) * (1 - β - β * c * θ / (1 - ζ) * Real.exp (g * T)) := by
    rw [show g * (τ + T) = g * τ + g * T by ring, Real.exp_add]; ring
  rw [e, mul_eq_zero]
  have : Real.exp (g * τ) * p₀ ≠ 0 := (mul_pos (Real.exp_pos _) hp₀).ne'
  exact ⟨fun h => h.resolve_left this, Or.inr⟩

/-- Pissarides, p. 86: "From this we immediately find that the life of the job falls with
tightness ... Also, for given tightness, the optimal life is shorter when the rate of growth is
higher ... and when the value of leisure and the worker's share in the wage bargain are
higher": comparing solutions `Tᵢ` of (3.52), `1 − β = (βcθ/(1 − ζ))e^{gT}` (with `0 < β < 1`,
`c > 0`, `0 ≤ ζ < 1`, `θ > 0`, `g > 0`), a higher `θ`, `ζ` or `β` gives a shorter life, and a
higher `g` gives a shorter life when `T > 0`. -/
theorem creative_life_mono {c : ℝ} (hc : 0 < c) :
    (∀ {β ζ g θ₁ θ₂ T₁ T₂ : ℝ}, 0 < β → β < 1 → ζ < 1 → 0 < g → 0 < θ₁ → θ₁ < θ₂ →
      1 - β = β * c * θ₁ / (1 - ζ) * Real.exp (g * T₁) →
      1 - β = β * c * θ₂ / (1 - ζ) * Real.exp (g * T₂) → T₂ < T₁) ∧
    (∀ {β ζ θ g₁ g₂ T₁ T₂ : ℝ}, 0 < β → ζ < 1 → 0 < θ → 0 < g₁ → g₁ < g₂ → 0 < T₁ →
      1 - β = β * c * θ / (1 - ζ) * Real.exp (g₁ * T₁) →
      1 - β = β * c * θ / (1 - ζ) * Real.exp (g₂ * T₂) → T₂ < T₁) ∧
    (∀ {β g θ ζ₁ ζ₂ T₁ T₂ : ℝ}, 0 < β → β < 1 → 0 < g → 0 < θ → ζ₁ < ζ₂ → ζ₂ < 1 →
      1 - β = β * c * θ / (1 - ζ₁) * Real.exp (g * T₁) →
      1 - β = β * c * θ / (1 - ζ₂) * Real.exp (g * T₂) → T₂ < T₁) ∧
    (∀ {ζ g θ β₁ β₂ T₁ T₂ : ℝ}, 0 < β₁ → β₁ < β₂ → β₂ < 1 → ζ < 1 → 0 < g → 0 < θ →
      1 - β₁ = β₁ * c * θ / (1 - ζ) * Real.exp (g * T₁) →
      1 - β₂ = β₂ * c * θ / (1 - ζ) * Real.exp (g * T₂) → T₂ < T₁) := by
  -- if `A₁e^{x₁} = A₂e^{x₂}` with `0 < A₁ < A₂` (resp. equal positive left sides) then `x₂ < x₁`
  have key : ∀ {A₁ A₂ L₁ L₂ x₁ x₂ : ℝ}, 0 < A₁ → A₁ < A₂ → 0 < L₂ → L₂ ≤ L₁ →
      L₁ = A₁ * Real.exp x₁ → L₂ = A₂ * Real.exp x₂ → x₂ < x₁ := by
    intro A₁ A₂ L₁ L₂ x₁ x₂ hA₁ hA hL₂ hL h₁ h₂
    by_contra hc'
    have := Real.exp_le_exp.2 (not_lt.mp hc')
    have : A₁ * Real.exp x₁ < A₂ * Real.exp x₂ :=
      calc A₁ * Real.exp x₁ ≤ A₁ * Real.exp x₂ := by gcongr
        _ < A₂ * Real.exp x₂ := by gcongr
    linarith
  refine ⟨fun hβ hβ1 hζ hg hθ₁ hθ h₁ h₂ => ?_, fun hβ hζ hθ hg₁ hg hT₁ h₁ h₂ => ?_,
    fun hβ hβ1 hg hθ hζ hζ2 h₁ h₂ => ?_, fun hβ₁ hβ hβ2 hζ hg hθ h₁ h₂ => ?_⟩
  · have := key (div_pos (by positivity) (by linarith))
      (div_lt_div_of_pos_right (by gcongr) (by linarith)) (by linarith)
      le_rfl h₁ h₂
    exact lt_of_mul_lt_mul_left this hg.le
  · -- `θ` fixed: `g₁T₁ = g₂T₂`
    rename_i β ζ θ g₁ g₂ T₁ T₂
    have hA : β * c * θ / (1 - ζ) ≠ 0 := (div_pos (by positivity) (by linarith)).ne'
    have hx : g₁ * T₁ = g₂ * T₂ :=
      Real.exp_injective (mul_left_cancel₀ hA (h₁.symm.trans h₂))
    by_contra hc'
    nlinarith [not_lt.mp hc']
  · have := key (div_pos (by positivity) (by linarith))
      (div_lt_div_of_pos_left (by positivity) (by linarith)
      (by linarith)) (by linarith) le_rfl h₁ h₂
    exact lt_of_mul_lt_mul_left this hg.le
  · have := key (div_pos (by positivity) (by linarith))
      (div_lt_div_of_pos_right (by gcongr) (by linarith))
      (by linarith) (by linarith) h₁ h₂
    exact lt_of_mul_lt_mul_left this hg.le

/-- Pissarides, pp. 85–86: with the corrected wage `w(τ, t) = βp(τ) + bp(t)`, `b > 0`,
`p(t) = e^{gt}p₀` (`g, p₀ > 0`, `β > 0`) and `E* = τ + T` solving (3.51),
`(1 − β)p(τ) = bp(τ + T)`: (i) `w(τ, τ + T) = p(τ)` ("the wage rate has risen up to the value
of total product"); (ii) for `t > τ + T`, `w(τ, t) > p(τ)` and profits `p(τ) − w(τ, t)` are
negative; (iii) for `t > τ`, a worker moving to a new job gains `w(t, t) − w(τ, t) =
β(p(t) − p(τ)) > 0`; (iv) the wage in a job grows at `ẇ = gbp(t) < gw(τ, t)`, while wages in new
jobs `(β + b)p(t)` grow at the rate `g`. -/
theorem creative_wages {β b g p₀ τ T : ℝ} (hβ : 0 < β) (hb : 0 < b) (hg : 0 < g)
    (hp₀ : 0 < p₀)
    (h351 : (1 - β) * (Real.exp (g * τ) * p₀) = b * (Real.exp (g * (τ + T)) * p₀)) :
    β * (Real.exp (g * τ) * p₀) + b * (Real.exp (g * (τ + T)) * p₀) = Real.exp (g * τ) * p₀ ∧
      (∀ t, τ + T < t → Real.exp (g * τ) * p₀ < β * (Real.exp (g * τ) * p₀) +
        b * (Real.exp (g * t) * p₀)) ∧
      (∀ t, τ < t → 0 < (β * (Real.exp (g * t) * p₀) + b * (Real.exp (g * t) * p₀)) -
        (β * (Real.exp (g * τ) * p₀) + b * (Real.exp (g * t) * p₀))) ∧
      (∀ t, HasDerivAt (fun x => β * (Real.exp (g * τ) * p₀) + b * (Real.exp (g * x) * p₀))
          (g * (b * (Real.exp (g * t) * p₀))) t ∧
        g * (b * (Real.exp (g * t) * p₀)) <
          g * (β * (Real.exp (g * τ) * p₀) + b * (Real.exp (g * t) * p₀)) ∧
        HasDerivAt (fun x => (β + b) * (Real.exp (g * x) * p₀))
          (g * ((β + b) * (Real.exp (g * t) * p₀))) t) := by
  have hpτ : 0 < Real.exp (g * τ) * p₀ := mul_pos (Real.exp_pos _) hp₀
  refine ⟨by linarith, fun t ht => ?_, fun t ht => ?_, fun t => ⟨?_, ?_, ?_⟩⟩
  · have : Real.exp (g * (τ + T)) < Real.exp (g * t) := Real.exp_lt_exp.2 (by nlinarith)
    have : b * (Real.exp (g * (τ + T)) * p₀) < b * (Real.exp (g * t) * p₀) := by gcongr
    linarith
  · have : Real.exp (g * τ) < Real.exp (g * t) := Real.exp_lt_exp.2 (by nlinarith)
    have : β * (Real.exp (g * τ) * p₀) < β * (Real.exp (g * t) * p₀) := by gcongr
    linarith
  · have h := (SargentStachurski.ContinuousTime.hasDerivAt_exp_mul g p₀ t).const_mul b
    exact (h.const_add _).congr_deriv (by ring)
  · have : 0 < g * (β * (Real.exp (g * τ) * p₀)) := by positivity
    linarith
  · have h := (SargentStachurski.ContinuousTime.hasDerivAt_exp_mul g p₀ t).const_mul (β + b)
    exact h.congr_deriv (by ring)

end Pissarides.BalancedGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §3.5: creative job destruction — job creation, equilibrium and unemployment

Pissarides, §3.5, pp. 86–89. Notation as in `CreativeValues`: `b = βcθ/(1 − ζ)`,
`ρ = r + λ`, `p(t) = e^{gt}p₀`.

* `eq_3_53`: free entry, `rV = −cp(t) + q(θ)J(t, t) = 0` iff `J(t, t) = cp(t)/q(θ)`.
* `creative_J0`: `J⁰(T) = ∫_0^T [1 − β − be^{gs}]e^{−ρs}ds`; `eq_3_54`: the value of a new job
  is `J(t, t) = p(t)J⁰(T)` (the corrected (3.54), limits `0` and `T`);
  `eq_3_54_printed_false`: the printed integral over `[t, t + T]` is strictly smaller for every
  `t > 0`.
* `eq_3_55`: the job creation condition `J⁰ = c/q(θ)`; `creative_J0_max`: `J⁰` is maximised at
  the life `T` of (3.52); `creative_envelope`: `∂J⁰/∂T = 0` there ("`J⁰` is locally independent
  of `T` by the envelope theorem"); `creative_J0_anti`: the maximised `J⁰` decreases in `θ` and in
  `g`.
* `eq_3_56_57`: substituting (3.56), `b = (1 − β)e^{−gT}`, gives (3.57),
  `(1 − β)∫_0^T (1 − e^{−g(T − s)})e^{−ρs}ds = c/q(θ)`; `creative_L_mono`: the left-hand side
  increases in `T` and in `g`.
* `creative_unique`: "(3.52) and (3.55) are uniquely solved"; `creative_statics_g`: at a higher
  `g`, tightness and the life of jobs both fall (pp. 87–88).
* `creative_survival`, `eq_3_58_59`: with job creation `C = θq(θ)u` (3.58), employment
  `N(t) = ∫_{t−T}^t C(s)e^{−λ(t − s)}ds` (the cohorts younger than `T` that survived the shocks,
  survival `e^{−λa}` at age `a`) satisfies `Ṅ = C(t) − D(t)` with
  `D(t) = e^{−λT}C(t − T) + λN(t)` (3.59).
* `eq_3_60`: in the steady state `u = λ/(λ + (1 − e^{−λT})θq(θ))`; `creative_unemployment`:
  `u` falls with `T` and `θ`, so faster growth raises unemployment.
-/

namespace Pissarides.BalancedGrowth

open Filter Topology MeasureTheory Pissarides.LaborMarket

/-- Pissarides, (3.44) and (3.53), p. 86: "Job creation takes place until the value of a new
vacancy drops to zero": `−cp(t) + q(θ)J(t, t) = 0` iff `J(t, t) = (c/q(θ))p(t)`. -/
theorem eq_3_53 {c pt qθ J : ℝ} (hq : qθ ≠ 0) : -c * pt + qθ * J = 0 ↔ J = c / qθ * pt := by
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp; ring

/-- Pissarides, (3.54), p. 86: the integral
`J⁰(T) = ∫_0^T [1 − β − be^{gs}]e^{−ρs}ds`, with `b = βcθ/(1 − ζ)`. -/
noncomputable def creative_J0 (ρ β b g T : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T, (1 - β - b * Real.exp (g * s)) * Real.exp (-ρ * s)

/-- Pissarides, (3.54), p. 86, corrected: "The value equation (3.50) for `t = τ` and an optimal
`T`": a job created at `t` and destroyed at `t + T` has value
`J(t, t) = ∫_t^{t+T}[(1 − β)p(t) − bp(s)]e^{−ρ(s − t)}ds = p(t)∫_0^T [1 − β − be^{gs}]e^{−ρs}ds`.
The book prints the limits `t` and `t + T` with the integrand in `s`. -/
theorem eq_3_54 (ρ β b g p₀ t T : ℝ) :
    creative_value ρ ((1 - β) * (Real.exp (g * t) * p₀)) b g p₀ t (t + T) =
      Real.exp (g * t) * p₀ * creative_J0 ρ β b g T := by
  rw [creative_value, creative_J0, ← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_add_left (a := 0) (b := T)
    (fun s => ((1 - β) * (Real.exp (g * t) * p₀) - b * (Real.exp (g * s) * p₀)) *
      Real.exp (-ρ * (s - t))) t
  simp only [add_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [show g * (t + u) = g * t + g * u by ring, Real.exp_add, show t + u - t = u by ring]
  ring

/-- Pissarides, (3.54), p. 86, as printed, `p(t)∫_t^{t+T}[1 − β − be^{gs}]e^{−ρs}ds`: for every
`t > 0`, with `ρ > 0`, `g ≥ 0`, `b ≥ 0`, `T ≥ 0` and a job of positive value `J⁰(T) > 0`, the
printed expression is strictly smaller than `J(t, t) = p(t)J⁰(T)`. -/
theorem eq_3_54_printed_false {ρ β b g p₀ t T : ℝ} (hρ : 0 < ρ) (hg : 0 ≤ g) (hb : 0 ≤ b)
    (hp₀ : 0 < p₀) (ht : 0 < t) (hT : 0 ≤ T) (hJ : 0 < creative_J0 ρ β b g T) :
    Real.exp (g * t) * p₀ *
        ∫ s in t..t + T, (1 - β - b * Real.exp (g * s)) * Real.exp (-ρ * s) <
      Real.exp (g * t) * p₀ * creative_J0 ρ β b g T := by
  have hp : 0 < Real.exp (g * t) * p₀ := mul_pos (Real.exp_pos _) hp₀
  refine mul_lt_mul_of_pos_left ?_ hp
  set A : ℝ := ∫ u in (0 : ℝ)..T, (1 - β) * Real.exp (-ρ * u) with hA
  set B : ℝ := ∫ u in (0 : ℝ)..T, b * (Real.exp (g * u) * Real.exp (-ρ * u)) with hB
  have hc1 : Continuous fun u : ℝ => (1 - β) * Real.exp (-ρ * u) := by fun_prop
  have hc2 : Continuous fun u : ℝ => b * (Real.exp (g * u) * Real.exp (-ρ * u)) := by fun_prop
  have hJ0 : creative_J0 ρ β b g T = A - B := by
    rw [creative_J0, hA, hB, ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    ring
  have hP : ∫ s in t..t + T, (1 - β - b * Real.exp (g * s)) * Real.exp (-ρ * s) =
      Real.exp (-ρ * t) * (A - Real.exp (g * t) * B) := by
    have h := intervalIntegral.integral_comp_add_left (a := 0) (b := T)
      (fun s => (1 - β - b * Real.exp (g * s)) * Real.exp (-ρ * s)) t
    simp only [add_zero] at h
    have e : ∀ u : ℝ, (1 - β - b * Real.exp (g * (t + u))) * Real.exp (-ρ * (t + u)) =
        Real.exp (-ρ * t) * ((1 - β) * Real.exp (-ρ * u) -
          Real.exp (g * t) * (b * (Real.exp (g * u) * Real.exp (-ρ * u)))) := fun u => by
      rw [show g * (t + u) = g * t + g * u by ring, show -ρ * (t + u) = -ρ * t + -ρ * u by ring,
        Real.exp_add, Real.exp_add]
      ring
    rw [← h, intervalIntegral.integral_congr (fun u _ => e u), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
        ((hc2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      hA, hB, intervalIntegral.integral_const_mul (1 - β),
      intervalIntegral.integral_const_mul (Real.exp (g * t))]
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact intervalIntegral.integral_nonneg hT fun u _ => by positivity
  have he1 : 1 ≤ Real.exp (g * t) := Real.one_le_exp (by positivity)
  have he2 : Real.exp (-ρ * t) < 1 :=
    Real.exp_lt_one_iff.mpr (by have := mul_pos hρ ht; linarith)
  rw [hP, hJ0]
  rw [hJ0] at hJ
  rcases le_or_gt (A - Real.exp (g * t) * B) 0 with h | h
  · have : Real.exp (-ρ * t) * (A - Real.exp (g * t) * B) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h
    linarith
  · have h1 : Real.exp (-ρ * t) * (A - Real.exp (g * t) * B) < A - Real.exp (g * t) * B := by
      have := mul_lt_mul_of_pos_right he2 h
      linarith
    have h2 : A - Real.exp (g * t) * B ≤ A - B := by nlinarith
    linarith

/-- Pissarides, (3.53)–(3.55), p. 86: with `p(t) > 0`, free entry `J(t, t) = (c/q(θ))p(t)` and
`J(t, t) = p(t)J⁰` (3.54) give the job creation condition `J⁰ = c/q(θ)` (3.55). -/
theorem eq_3_55 {c qθ pt J J0 : ℝ} (hp : 0 < pt) (h353 : J = c / qθ * pt) (h354 : J = pt * J0) :
    J0 = c / qθ := by
  rw [h353] at h354
  exact (mul_left_cancel₀ hp.ne' (by linarith : pt * J0 = pt * (c / qθ)))

/-- Pissarides, p. 86: `J⁰(T)` is maximised at the optimal life: if `1 − β = be^{gT*}` (the
corrected (3.52)) with `b, g > 0`, then `J⁰(T) < J⁰(T*)` for every `T ≠ T*` (from `eq_3_51` at
`t = τ = 0`). -/
theorem creative_J0_max {ρ β b g Ts : ℝ} (hb : 0 < b) (hg : 0 < g)
    (h352 : 1 - β = b * Real.exp (g * Ts)) (T : ℝ) (hT : T ≠ Ts) :
    creative_J0 ρ β b g T < creative_J0 ρ β b g Ts := by
  have e : ∀ x, creative_J0 ρ β b g x =
      creative_value ρ ((1 - β) * (Real.exp (g * 0) * 1)) b g 1 0 (0 + x) := fun x => by
    rw [eq_3_54]; simp
  rw [e, e]
  have h351 : (1 - β) * (Real.exp (g * 0) * 1) = b * (Real.exp (g * Ts) * 1) := by
    simp [h352]
  have h := (eq_3_51 (ρ := ρ) hb one_pos hg h351 0).1
  rw [zero_add, zero_add]
  exact h T hT

/-- Pissarides, p. 86: "`J⁰` is (locally) independent of `T` by the envelope theorem":
`∂J⁰/∂T = [1 − β − be^{gT}]e^{−ρT}`, which vanishes at the optimal life (3.52). -/
theorem creative_envelope (ρ β b g T : ℝ) :
    HasDerivAt (creative_J0 ρ β b g) ((1 - β - b * Real.exp (g * T)) * Real.exp (-ρ * T)) T ∧
      (1 - β = b * Real.exp (g * T) → HasDerivAt (creative_J0 ρ β b g) 0 T) := by
  have hc : Continuous fun s : ℝ => (1 - β - b * Real.exp (g * s)) * Real.exp (-ρ * s) := by
    fun_prop
  have h : HasDerivAt (creative_J0 ρ β b g)
      ((1 - β - b * Real.exp (g * T)) * Real.exp (-ρ * T)) T :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 T)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine ⟨h, fun h352 => h.congr_deriv ?_⟩
  rw [h352, sub_self, zero_mul]

/-- Pissarides, p. 86: "It decreases in `θ`, since higher `θ` implies higher wages, and
decreases also in the growth rate": with optimal lives `Tᵢ` (corrected (3.52)), (i) for
`0 < b₁ < b₂` (`b = βcθ/(1 − ζ)` increasing in `θ`) and `T₂ > 0`, the maximised value falls,
`J⁰(b₂, T₂) < J⁰(b₁, T₁)`; (ii) for `b > 0`, `0 < g₁ < g₂` and `T₂ > 0`,
`J⁰(g₂, T₂) < J⁰(g₁, T₁)`. -/
theorem creative_J0_anti {ρ β : ℝ} :
    (∀ {g b₁ b₂ T₁ T₂ : ℝ}, 0 < g → 0 < b₁ → b₁ < b₂ → 0 < T₂ →
      1 - β = b₁ * Real.exp (g * T₁) → 1 - β = b₂ * Real.exp (g * T₂) →
      creative_J0 ρ β b₂ g T₂ < creative_J0 ρ β b₁ g T₁) ∧
    (∀ {b g₁ g₂ T₁ T₂ : ℝ}, 0 < b → 0 < g₁ → g₁ < g₂ → 0 < T₂ →
      1 - β = b * Real.exp (g₁ * T₁) → 1 - β = b * Real.exp (g₂ * T₂) →
      creative_J0 ρ β b g₂ T₂ < creative_J0 ρ β b g₁ T₁) := by
  have hle : ∀ {b g T₁ T₂ : ℝ}, 0 < b → 0 < g → 1 - β = b * Real.exp (g * T₁) →
      creative_J0 ρ β b g T₂ ≤ creative_J0 ρ β b g T₁ := by
    intro b g T₁ T₂ hb hg h
    rcases eq_or_ne T₂ T₁ with he | hne
    · rw [he]
    · exact (creative_J0_max hb hg h T₂ hne).le
  refine ⟨?_, ?_⟩
  · intro g b₁ b₂ T₁ T₂ hg hb₁ hb hT₂ h₁ _
    have hlt : creative_J0 ρ β b₂ g T₂ < creative_J0 ρ β b₁ g T₂ := by
      have hc : ∀ b' : ℝ, Continuous fun s : ℝ =>
          (1 - β - b' * Real.exp (g * s)) * Real.exp (-ρ * s) := fun b' => by fun_prop
      have hd : creative_J0 ρ β b₁ g T₂ - creative_J0 ρ β b₂ g T₂ =
          ∫ s in (0 : ℝ)..T₂, (b₂ - b₁) * Real.exp (g * s) * Real.exp (-ρ * s) := by
        rw [creative_J0, creative_J0, ← intervalIntegral.integral_sub
          ((hc b₁).intervalIntegrable _ _) ((hc b₂).intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun s _ => ?_
        ring
      have : 0 < ∫ s in (0 : ℝ)..T₂, (b₂ - b₁) * Real.exp (g * s) * Real.exp (-ρ * s) :=
        intervalIntegral.intervalIntegral_pos_of_pos_on
          ((Continuous.intervalIntegrable (by fun_prop)) _ _)
          (fun s _ => by have : 0 < b₂ - b₁ := by linarith
                         positivity) hT₂
      linarith
    exact hlt.trans_le (hle hb₁ hg h₁)
  · intro b g₁ g₂ T₁ T₂ hb hg₁ hg hT₂ h₁ h₂
    have hlt : creative_J0 ρ β b g₂ T₂ < creative_J0 ρ β b g₁ T₂ := by
      have hc : ∀ g' : ℝ, Continuous fun s : ℝ =>
          (1 - β - b * Real.exp (g' * s)) * Real.exp (-ρ * s) := fun g' => by fun_prop
      have hd : creative_J0 ρ β b g₁ T₂ - creative_J0 ρ β b g₂ T₂ =
          ∫ s in (0 : ℝ)..T₂, b * (Real.exp (g₂ * s) - Real.exp (g₁ * s)) * Real.exp (-ρ * s) := by
        rw [creative_J0, creative_J0, ← intervalIntegral.integral_sub
          ((hc g₁).intervalIntegrable _ _) ((hc g₂).intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun s _ => ?_
        ring
      have : 0 < ∫ s in (0 : ℝ)..T₂,
          b * (Real.exp (g₂ * s) - Real.exp (g₁ * s)) * Real.exp (-ρ * s) :=
        intervalIntegral.intervalIntegral_pos_of_pos_on
          ((Continuous.intervalIntegrable (by fun_prop)) _ _)
          (fun s hs => by
            have : Real.exp (g₁ * s) < Real.exp (g₂ * s) :=
              Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right hg hs.1)
            have : 0 < Real.exp (g₂ * s) - Real.exp (g₁ * s) := by linarith
            positivity) hT₂
      linarith
    exact hlt.trans_le (hle hb hg₁ h₁)

/-- Pissarides, (3.57), p. 87: the left-hand side
`L(T, g) = (1 − β)∫_0^T (1 − e^{−g(T − s)})e^{−ρs}ds`. -/
noncomputable def creative_L (ρ β g T : ℝ) : ℝ :=
  (1 - β) * ∫ s in (0 : ℝ)..T, (1 - Real.exp (-g * (T - s))) * Real.exp (-ρ * s)

/-- Pissarides, (3.56)–(3.57), p. 87: the corrected (3.52), `1 − β = be^{gT}`, is (3.56),
`b = (1 − β)e^{−gT}`, and substituting it into (3.54) gives `J⁰(T) = L(T, g)`; with (3.55),
`L(T, g) = c/q(θ)` (3.57). -/
theorem eq_3_56_57 {ρ β b g T c qθ : ℝ} (h352 : 1 - β = b * Real.exp (g * T)) :
    b = (1 - β) * Real.exp (-g * T) ∧ creative_J0 ρ β b g T = creative_L ρ β g T ∧
      (creative_J0 ρ β b g T = c / qθ → creative_L ρ β g T = c / qθ) := by
  have hb : b = (1 - β) * Real.exp (-g * T) := by
    rw [h352, mul_assoc, ← Real.exp_add]; simp
  have hJ : creative_J0 ρ β b g T = creative_L ρ β g T := by
    rw [creative_J0, creative_L, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hb, show -g * (T - s) = -g * T + g * s by ring, Real.exp_add]
    ring
  exact ⟨hb, hJ, fun h => hJ ▸ h⟩

/-- Pissarides, p. 88: a comparison lemma for (3.57): if `0 ≤ T < T′`, `0 < β < 1`, `g′ > 0`
and `g(T − s) ≤ g′(T′ − s)` on `[0, T]`, then `L(T, g) < L(T′, g′)`. -/
theorem creative_L_lt {ρ β g g' T T' : ℝ} (hβ1 : β < 1) (hT : 0 ≤ T) (hTT : T < T')
    (hg' : 0 < g') (hpt : ∀ s ∈ Set.Icc 0 T, g * (T - s) ≤ g' * (T' - s)) :
    creative_L ρ β g T < creative_L ρ β g' T' := by
  have hc : ∀ (a A : ℝ),
      Continuous fun s : ℝ => (1 - Real.exp (-a * (A - s))) * Real.exp (-ρ * s) :=
    fun a A => by fun_prop
  have hsplit : (∫ s in (0 : ℝ)..T, (1 - Real.exp (-g' * (T' - s))) * Real.exp (-ρ * s)) +
      (∫ s in T..T', (1 - Real.exp (-g' * (T' - s))) * Real.exp (-ρ * s)) =
      ∫ s in (0 : ℝ)..T', (1 - Real.exp (-g' * (T' - s))) * Real.exp (-ρ * s) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hc g' T').intervalIntegrable 0 T) ((hc g' T').intervalIntegrable T T')
  have hmono : (∫ s in (0 : ℝ)..T, (1 - Real.exp (-g * (T - s))) * Real.exp (-ρ * s)) ≤
      ∫ s in (0 : ℝ)..T, (1 - Real.exp (-g' * (T' - s))) * Real.exp (-ρ * s) :=
    intervalIntegral.integral_mono_on hT ((hc g T).intervalIntegrable _ _)
      ((hc g' T').intervalIntegrable _ _) fun s hs => by
        have : Real.exp (-g' * (T' - s)) ≤ Real.exp (-g * (T - s)) :=
          Real.exp_le_exp.2 (by linarith [hpt s hs])
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hpos : 0 < ∫ s in T..T', (1 - Real.exp (-g' * (T' - s))) * Real.exp (-ρ * s) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on ((hc g' T').intervalIntegrable _ _)
      (fun s hs => by
        have : Real.exp (-g' * (T' - s)) < 1 :=
          Real.exp_lt_one_iff.2 (by nlinarith [hs.2])
        exact mul_pos (by linarith) (Real.exp_pos _)) hTT
  rw [creative_L, creative_L]
  have h1β : 0 < 1 - β := by linarith
  exact mul_lt_mul_of_pos_left (by linarith) h1β

/-- Pissarides, p. 88: "The left-hand side [of (3.57)] is increasing in `T` and `g`": for
`0 < β < 1`, `L(T₁, g) < L(T₂, g)` when `0 ≤ T₁ < T₂`, `g > 0`, and `L(T, g₁) < L(T, g₂)` when
`T > 0`, `g₁ < g₂`. -/
theorem creative_L_mono {ρ β : ℝ} (hβ1 : β < 1) :
    (∀ {g T₁ T₂ : ℝ}, 0 < g → 0 ≤ T₁ → T₁ < T₂ → creative_L ρ β g T₁ < creative_L ρ β g T₂) ∧
    (∀ {T g₁ g₂ : ℝ}, 0 < T → g₁ < g₂ → creative_L ρ β g₁ T < creative_L ρ β g₂ T) := by
  refine ⟨fun hg hT₁ hT => creative_L_lt hβ1 hT₁ hT hg fun s _ => by nlinarith,
    fun hT hg => ?_⟩
  rename_i T g₁ g₂
  have hc : ∀ (a : ℝ), Continuous fun s : ℝ => (1 - Real.exp (-a * (T - s))) * Real.exp (-ρ * s) :=
    fun a => by fun_prop
  have hd : (∫ s in (0 : ℝ)..T, (1 - Real.exp (-g₂ * (T - s))) * Real.exp (-ρ * s)) -
      ∫ s in (0 : ℝ)..T, (1 - Real.exp (-g₁ * (T - s))) * Real.exp (-ρ * s) =
      ∫ s in (0 : ℝ)..T, (Real.exp (-g₁ * (T - s)) - Real.exp (-g₂ * (T - s))) *
        Real.exp (-ρ * s) := by
    rw [← intervalIntegral.integral_sub ((hc g₂).intervalIntegrable _ _)
      ((hc g₁).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    ring
  have hpos : 0 < ∫ s in (0 : ℝ)..T, (Real.exp (-g₁ * (T - s)) - Real.exp (-g₂ * (T - s))) *
      Real.exp (-ρ * s) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
          ((Continuous.intervalIntegrable (by fun_prop)) _ _) (fun s hs => by
      have : Real.exp (-g₂ * (T - s)) < Real.exp (-g₁ * (T - s)) :=
        Real.exp_lt_exp.2 (by nlinarith [hs.2])
      exact mul_pos (by linarith) (Real.exp_pos _)) hT
  rw [creative_L, creative_L]
  have h1β : 0 < 1 - β := by linarith
  exact mul_lt_mul_of_pos_left (by linarith) h1β

/-- Pissarides, p. 87: "Conditions (3.52) and (3.55) are uniquely solved for the optimal life of
a job and market tightness": two solutions `(Tᵢ, θᵢ)`, `Tᵢ ≥ 0`, `θᵢ > 0`, of the corrected
(3.52), `1 − β = (βcθ/(1 − ζ))e^{gT}`, and (3.57), `L(T, g) = c/q(θ)`, at the same `g > 0`
coincide (for `0 < β < 1`, `c > 0`, `ζ < 1`, `q` positive and strictly decreasing). -/
theorem creative_unique {q : ℝ → ℝ} {ρ β ζ c g T₁ T₂ θ₁ θ₂ : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hζ1 : ζ < 1) (hg : 0 < g) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (h₁ : 1 - β = β * c * θ₁ / (1 - ζ) * Real.exp (g * T₁))
    (h₂ : 1 - β = β * c * θ₂ / (1 - ζ) * Real.exp (g * T₂))
    (h₁' : creative_L ρ β g T₁ = c / q θ₁) (h₂' : creative_L ρ β g T₂ = c / q θ₂) :
    θ₁ = θ₂ ∧ T₁ = T₂ := by
  have key : ∀ {θa θb Ta Tb : ℝ}, 0 < θa → 0 < θb → 0 ≤ Ta → 0 ≤ Tb → θa < θb →
      1 - β = β * c * θa / (1 - ζ) * Real.exp (g * Ta) →
      1 - β = β * c * θb / (1 - ζ) * Real.exp (g * Tb) →
      creative_L ρ β g Ta = c / q θa → creative_L ρ β g Tb = c / q θb → False := by
    intro θa θb Ta Tb hθa hθb hTa hTb hlt ha hb ha' hb'
    have hTlt : Tb < Ta := (creative_life_mono hc).1 hβ hβ1 hζ1 hg hθa hlt ha hb
    have hL := (creative_L_mono (ρ := ρ) hβ1).1 hg hTb hTlt
    have hq' : c / q θb > c / q θa := div_lt_div_of_pos_left hc (hq θb hθb) (hanti hθa hθb hlt)
    linarith
  have hθ : θ₁ = θ₂ := by
    rcases lt_trichotomy θ₁ θ₂ with h | h | h
    · exact (key hθ₁ hθ₂ hT₁ hT₂ h h₁ h₂ h₁' h₂').elim
    · exact h
    · exact (key hθ₂ hθ₁ hT₂ hT₁ h h₂ h₁ h₂' h₁').elim
  subst hθ
  refine ⟨rfl, ?_⟩
  have hA : β * c * θ₁ / (1 - ζ) ≠ 0 := (div_pos (by positivity) (by linarith)).ne'
  have := Real.exp_injective (mul_left_cancel₀ hA (h₁.symm.trans h₂))
  exact mul_left_cancel₀ hg.ne' this

/-- Pissarides, pp. 87–88: "Market tightness (and so job creation) unambiguously falls. The
effect on the optimal horizon ... will also be negative": solutions `(Tᵢ, θᵢ)` with `Tᵢ > 0`,
`θᵢ > 0` of the corrected (3.52) and (3.57) at `0 < g₁ < g₂` satisfy `θ₂ < θ₁` and `T₂ < T₁`. -/
theorem creative_statics_g {q : ℝ → ℝ} {ρ β ζ c g₁ g₂ T₁ T₂ θ₁ θ₂ : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1) (hc : 0 < c) (hζ1 : ζ < 1) (hg₁ : 0 < g₁) (hg : g₁ < g₂)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : 1 - β = β * c * θ₁ / (1 - ζ) * Real.exp (g₁ * T₁))
    (h₂ : 1 - β = β * c * θ₂ / (1 - ζ) * Real.exp (g₂ * T₂))
    (h₁' : creative_L ρ β g₁ T₁ = c / q θ₁) (h₂' : creative_L ρ β g₂ T₂ = c / q θ₂) :
    θ₂ < θ₁ ∧ T₂ < T₁ := by
  have hg₂ : 0 < g₂ := hg₁.trans hg
  have hθ : θ₂ < θ₁ := by
    by_contra hc'
    have hle : θ₁ ≤ θ₂ := not_lt.mp hc'
    have hb : β * c * θ₁ / (1 - ζ) ≤ β * c * θ₂ / (1 - ζ) :=
      div_le_div_of_nonneg_right (by gcongr) (by linarith)
    have hb₁ : 0 < β * c * θ₁ / (1 - ζ) := div_pos (by positivity) (by linarith)
    have hexp : Real.exp (g₂ * T₂) ≤ Real.exp (g₁ * T₁) := by
      by_contra hc''
      have : β * c * θ₁ / (1 - ζ) * Real.exp (g₁ * T₁) <
          β * c * θ₂ / (1 - ζ) * Real.exp (g₂ * T₂) :=
        calc β * c * θ₁ / (1 - ζ) * Real.exp (g₁ * T₁)
            < β * c * θ₁ / (1 - ζ) * Real.exp (g₂ * T₂) :=
              mul_lt_mul_of_pos_left (not_le.mp hc'') hb₁
          _ ≤ β * c * θ₂ / (1 - ζ) * Real.exp (g₂ * T₂) := by gcongr
      linarith
    have hgT : g₂ * T₂ ≤ g₁ * T₁ := Real.exp_le_exp.1 hexp
    have hTT : T₂ < T₁ := by nlinarith
    have hL := creative_L_lt (ρ := ρ) (g := g₂) (g' := g₁) (T := T₂) (T' := T₁) hβ1 hT₂.le hTT
      hg₁ fun s hs => by nlinarith [hs.1]
    have hq' : c / q θ₁ ≤ c / q θ₂ := by
      rcases hle.lt_or_eq with h | h
      · exact (div_lt_div_of_pos_left hc (hq θ₂ hθ₂) (hanti hθ₁ hθ₂ h)).le
      · rw [h]
    linarith
  refine ⟨hθ, ?_⟩
  by_contra hc'
  have hle : T₁ ≤ T₂ := not_lt.mp hc'
  have h1 := (creative_L_mono (ρ := ρ) hβ1).2 hT₁ hg
  have h2 : creative_L ρ β g₂ T₁ ≤ creative_L ρ β g₂ T₂ := by
    rcases hle.lt_or_eq with h | h
    · exact ((creative_L_mono (ρ := ρ) hβ1).1 hg₂ hT₁.le h).le
    · rw [h]
  have hq' : c / q θ₂ < c / q θ₁ := div_lt_div_of_pos_left hc (hq θ₁ hθ₁) (hanti hθ₂ hθ₁ hθ)
  linarith

/-- Pissarides, p. 89: "Since the fraction of jobs of each cohort that survives to age `T` is
`e^{−λT}`, given the exogenous destruction rate `λ`": the Poisson probability of no shock in an
interval of length `T` (AKMM `poisson_survival_memoryless`). -/
theorem creative_survival (lam T : ℝ) :
    Real.exp (-(lam * T)) * (lam * T) ^ 0 / (Nat.factorial 0) = Real.exp (-lam * T) :=
  (AKMM.ContinuousTime.poisson_survival_memoryless lam 0 T).1

/-- Pissarides, (3.58)–(3.59), pp. 88–89: with job creation `C` continuous, employment is the
surviving part of the cohorts created in the last `T` years,
`N(t) = ∫_{t−T}^t C(s)e^{−λ(t − s)}ds`, and `Ṅ = C(t) − D(t)` with
`D(t) = e^{−λT}C(t − T) + λN(t)`: jobs reaching the age of obsolescence plus exogenous
destruction (3.59). With `u = 1 − N`, `u̇ = D − C`. -/
theorem eq_3_58_59 {C : ℝ → ℝ} (hC : Continuous C) (lam T t : ℝ) :
    HasDerivAt (fun x => ∫ s in x - T..x, C s * Real.exp (-lam * (x - s)))
      (C t - (Real.exp (-lam * T) * C (t - T) +
        lam * ∫ s in t - T..t, C s * Real.exp (-lam * (t - s)))) t := by
  set h : ℝ → ℝ := fun s => C s * Real.exp (lam * s) with hh
  have hc : Continuous h := by simp only [hh]; fun_prop
  set H : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, h s with hH
  have hHd : ∀ x, HasDerivAt H (h x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hrep : ∀ x, (∫ s in x - T..x, C s * Real.exp (-lam * (x - s))) =
      Real.exp (-lam * x) * (H x - H (x - T)) := by
    intro x
    rw [hH, intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hh]
    rw [show -lam * (x - s) = -lam * x + lam * s by ring, Real.exp_add]
    ring
  simp only [hrep]
  have he : HasDerivAt (fun x => Real.exp (-lam * x)) (-lam * Real.exp (-lam * t)) t := by
    simpa using SargentStachurski.ContinuousTime.hasDerivAt_exp_mul (-lam) 1 t
  have hHT : HasDerivAt (fun x => H (x - T)) (h (t - T) * 1) t := by
    rw [mul_one]; exact HasDerivAt.comp_sub_const t T (hHd (t - T))
  refine (he.mul ((hHd t).sub hHT)).congr_deriv ?_
  simp only [hh, Pi.sub_apply]
  have e1 : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (-lam * t) * Real.exp (lam * (t - T)) = Real.exp (-lam * T) := by
    rw [← Real.exp_add]; ring_nf
  linear_combination (C t) * e1 - C (t - T) * e2

/-- Pissarides, (3.60), p. 89: "In the steady state both `θ` and unemployment are constant.
Hence the steady-state unemployment rate that equates job creation and job destruction flows
is `u = λ/(λ + (1 − e^{−λT})θq(θ))`": from `C = θq(θ)u` (3.58) and
`C = e^{−λT}C + λ(1 − u)` (3.59 with constant flows). Also, with a constant creation flow `C`,
employment `∫_{t−T}^t Ce^{−λ(t−s)}ds` is `C(1 − e^{−λT})/λ` and the flows balance. -/
theorem eq_3_60 {lam T θ qθ u C : ℝ} (hlam : 0 < lam) (hθq : 0 ≤ θ * qθ) (hT : 0 ≤ T)
    (h358 : C = θ * qθ * u) (h359 : C = Real.exp (-lam * T) * C + lam * (1 - u)) :
    u = lam / (lam + (1 - Real.exp (-lam * T)) * (θ * qθ)) := by
  have he : Real.exp (-lam * T) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hden : 0 < lam + (1 - Real.exp (-lam * T)) * (θ * qθ) := by
    have : 0 ≤ (1 - Real.exp (-lam * T)) * (θ * qθ) := mul_nonneg (by linarith) hθq
    linarith
  rw [eq_div_iff hden.ne']
  rw [h358] at h359
  linarith

/-- Pissarides, (3.58)–(3.60), p. 89: with a constant creation flow `C`, steady-state
employment is `N = ∫_{t−T}^t Ce^{−λ(t − s)}ds = C(1 − e^{−λT})/λ`, so creation `C` equals
destruction `e^{−λT}C + λN`. -/
theorem creative_steady_flows {lam T C t : ℝ} (hlam : 0 < lam) :
    (∫ s in t - T..t, C * Real.exp (-lam * (t - s))) = C * (1 - Real.exp (-lam * T)) / lam ∧
      C = Real.exp (-lam * T) * C + lam * (C * (1 - Real.exp (-lam * T)) / lam) := by
  have hd : ∀ s ∈ Set.uIcc (t - T) t, HasDerivAt (fun x => C * Real.exp (-lam * (t - x)) / lam)
      (C * Real.exp (-lam * (t - s))) s := by
    intro s _
    have h := ((((hasDerivAt_id s).const_sub t).const_mul (-lam)).exp.const_mul C).div_const lam
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
  have hcont : Continuous fun s : ℝ => C * Real.exp (-lam * (t - s)) := by fun_prop
  refine ⟨?_, by field_simp; ring⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, show t - (t - T) = T by ring]
  field_simp

/-- Pissarides, p. 89: "The higher rate of obsolescence, shown by lower `T`, shifts this curve to
the right; it increases unemployment at given market tightness. Therefore the faster rate of
technological progress is unambiguously associated with higher unemployment": `u` of (3.60) is
strictly decreasing in `T` (at `θq(θ) > 0`) and in `θ` (with `θq(θ)` increasing), so `T₂ < T₁`
and `θ₂ < θ₁` (as at a higher `g`, `creative_statics_g`) give `u₁ < u₂`. -/
theorem creative_unemployment {q : ℝ → ℝ} {lam T₁ T₂ θ₁ θ₂ : ℝ} (hlam : 0 < lam)
    (hq : ∀ θ > 0, 0 < q θ) (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hT₂ : 0 < T₂) (hT : T₂ ≤ T₁) (hθ₂ : 0 < θ₂) (hθ : θ₂ < θ₁) :
    lam / (lam + (1 - Real.exp (-lam * T₁)) * (θ₁ * q θ₁)) <
      lam / (lam + (1 - Real.exp (-lam * T₂)) * (θ₂ * q θ₂)) := by
  have hθ₁ : 0 < θ₁ := hθ₂.trans hθ
  have h1 : Real.exp (-lam * T₁) ≤ Real.exp (-lam * T₂) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (-lam * T₂) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h3 : θ₂ * q θ₂ < θ₁ * q θ₁ := hmono hθ₂ hθ₁ hθ
  have h4 : 0 < θ₂ * q θ₂ := mul_pos hθ₂ (hq θ₂ hθ₂)
  have hden : 0 < lam + (1 - Real.exp (-lam * T₂)) * (θ₂ * q θ₂) := by
    have : 0 < (1 - Real.exp (-lam * T₂)) * (θ₂ * q θ₂) := mul_pos (by linarith) h4
    linarith
  apply div_lt_div_of_pos_left hlam hden
  have : (1 - Real.exp (-lam * T₂)) * (θ₂ * q θ₂) < (1 - Real.exp (-lam * T₁)) * (θ₁ * q θ₁) :=
    calc (1 - Real.exp (-lam * T₂)) * (θ₂ * q θ₂) < (1 - Real.exp (-lam * T₂)) * (θ₁ * q θ₁) :=
          mul_lt_mul_of_pos_left h3 (by linarith)
      _ ≤ (1 - Real.exp (-lam * T₁)) * (θ₁ * q θ₁) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

/-- Pissarides, p. 87: "Conditions (3.52) and (3.55) are uniquely solved for the optimal life of
a job and market tightness" (existence; uniqueness is `creative_unique`): for `0 < β < 1`,
`c > 0`, `ζ < 1`, `g > 0` and `q` positive and continuous on `θ > 0` with `q(θ) → ∞` as
`θ → 0⁺`, there are `T > 0` and `θ > 0` solving the corrected (3.52),
`1 − β = (βcθ/(1 − ζ))e^{gT}`, and (3.57), `L(T, g) = c/q(θ)`. -/
theorem creative_exists {q : ℝ → ℝ} {ρ β ζ c g : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hζ1 : ζ < 1) (hg : 0 < g) (hq : ∀ θ > 0, 0 < q θ) (hcont : ContinuousOn q (Set.Ioi 0))
    (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃ T θ : ℝ, 0 < T ∧ 0 < θ ∧ 1 - β = β * c * θ / (1 - ζ) * Real.exp (g * T) ∧
      creative_L ρ β g T = c / q θ := by
  set K : ℝ := (1 - β) * (1 - ζ) / (β * c) with hK
  have hK0 : 0 < K := div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  set th : ℝ → ℝ := fun T => K * Real.exp (-g * T) with hth
  have hth0 : ∀ T, 0 < th T := fun T => mul_pos hK0 (Real.exp_pos _)
  have hKe : β * c * K / (1 - ζ) = 1 - β := by
    have hζ : (1 - ζ) ≠ 0 := by linarith
    rw [hK]; field_simp
  have h352 : ∀ T, 1 - β = β * c * th T / (1 - ζ) * Real.exp (g * T) := fun T => by
    have h1 : Real.exp (-g * T) * Real.exp (g * T) = 1 := by rw [← Real.exp_add]; simp
    calc 1 - β = β * c * K / (1 - ζ) * (Real.exp (-g * T) * Real.exp (g * T)) := by
          rw [h1, mul_one, hKe]
      _ = β * c * th T / (1 - ζ) * Real.exp (g * T) := by simp only [hth]; ring
  -- continuity of `L` in `T`
  have hc1 : Continuous fun s : ℝ => Real.exp (-ρ * s) := by fun_prop
  have hc2 : Continuous fun s : ℝ => Real.exp (g * s) * Real.exp (-ρ * s) := by fun_prop
  have hP : ∀ (h : ℝ → ℝ), Continuous h → Continuous fun T => ∫ s in (0 : ℝ)..T, h s :=
    fun h hh => continuous_iff_continuousAt.2 fun T =>
      (intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
        (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt).continuousAt
  have hLrep : ∀ T, creative_L ρ β g T = (1 - β) * ((∫ s in (0 : ℝ)..T, Real.exp (-ρ * s)) -
      Real.exp (-g * T) * ∫ s in (0 : ℝ)..T, Real.exp (g * s) * Real.exp (-ρ * s)) := by
    intro T
    rw [creative_L]
    congr 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hc1.intervalIntegrable _ _) ((hc2.const_mul _).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [show -g * (T - s) = -g * T + g * s by ring, Real.exp_add]
    ring
  have hLc : Continuous (creative_L ρ β g) := by
    have : creative_L ρ β g = fun T => (1 - β) * ((∫ s in (0 : ℝ)..T, Real.exp (-ρ * s)) -
        Real.exp (-g * T) * ∫ s in (0 : ℝ)..T, Real.exp (g * s) * Real.exp (-ρ * s)) :=
      funext hLrep
    rw [this]
    exact continuous_const.mul ((hP _ hc1).sub ((by fun_prop : Continuous fun T : ℝ =>
      Real.exp (-g * T)).mul (hP _ hc2)))
  -- `c/q(θ(T)) → 0` as `T → ∞`
  have hthT : Tendsto th atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hth0⟩
    have := (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hg).const_mul K
    simpa [hth] using this
  have hR : Tendsto (fun T => c / q (th T)) atTop (𝓝 0) := by
    have := ((hinada.comp hthT).inv_tendsto_atTop).const_mul c
    simpa [div_eq_mul_inv] using this
  have hL1 : 0 < creative_L ρ β g 1 := by
    have h0 : creative_L ρ β g 0 = 0 := by simp [creative_L]
    have := (creative_L_mono (ρ := ρ) hβ1).1 hg le_rfl one_pos
    linarith
  obtain ⟨M, hM, hM1⟩ := ((hR.eventually (gt_mem_nhds hL1)).and
    (eventually_ge_atTop (1 : ℝ))).exists
  have hLM : creative_L ρ β g 1 ≤ creative_L ρ β g M := by
    rcases hM1.lt_or_eq with h | h
    · exact ((creative_L_mono (ρ := ρ) hβ1).1 hg zero_le_one h).le
    · rw [h]
  set F : ℝ → ℝ := fun T => creative_L ρ β g T - c / q (th T) with hF
  have hFc : ContinuousOn F (Set.Icc 0 M) := by
    refine hLc.continuousOn.sub (continuousOn_const.div ?_ fun T _ => (hq _ (hth0 T)).ne')
    exact hcont.comp (by fun_prop : Continuous th).continuousOn fun T _ => hth0 T
  have hF0 : F 0 < 0 := by
    have h0 : creative_L ρ β g 0 = 0 := by simp [creative_L]
    simp only [hF, h0]
    have := div_pos hc (hq _ (hth0 0))
    linarith
  have hFM : 0 < F M := by simp only [hF]; linarith
  obtain ⟨T, hT, hFT⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ M by linarith) hFc
    ⟨hF0.le, hFM.le⟩
  have hT0 : 0 < T := by
    rcases hT.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hFT; linarith
  refine ⟨T, th T, hT0, hth0 T, h352 T, ?_⟩
  simp only [hF] at hFT
  linarith

end Pissarides.BalancedGrowth

set_option linter.style.longLine false
#print axioms Pissarides.BalancedGrowth.largefirm_profit
#print axioms Pissarides.BalancedGrowth.eq_3_1_cost
#print axioms Pissarides.BalancedGrowth.largefirm_cost_mono
#print axioms Pissarides.BalancedGrowth.eq_3_3_6
#print axioms Pissarides.BalancedGrowth.largefirm_costate
#print axioms Pissarides.BalancedGrowth.eq_3_24
#print axioms Pissarides.BalancedGrowth.eq_3_7
#print axioms Pissarides.BalancedGrowth.eq_3_24_printed_iff
#print axioms Pissarides.BalancedGrowth.eq_3_8
#print axioms Pissarides.BalancedGrowth.eq_3_9_11
#print axioms Pissarides.BalancedGrowth.largefirm_F1_ratio
#print axioms Pissarides.BalancedGrowth.largefirm_same_ratio
#print axioms Pissarides.BalancedGrowth.eq_3_12_13
#print axioms Pissarides.BalancedGrowth.eq_3_14
#print axioms Pissarides.BalancedGrowth.largefirm_mangasarian
#print axioms Pissarides.BalancedGrowth.largefirm_cd_support
#print axioms Pissarides.BalancedGrowth.largefirm_optimal_growth
#print axioms Pissarides.BalancedGrowth.largefirm_optimal_cd
#print axioms Pissarides.BalancedGrowth.eq_3_16_17
#print axioms Pissarides.BalancedGrowth.eq_3_18
#print axioms Pissarides.BalancedGrowth.eq_3_18_assets
#print axioms Pissarides.BalancedGrowth.eq_3_18_printed_false
#print axioms Pissarides.BalancedGrowth.eq_3_19_20
#print axioms Pissarides.BalancedGrowth.eq_3_20_printed_false
#print axioms Pissarides.BalancedGrowth.income_jc
#print axioms Pissarides.BalancedGrowth.income_jc_eq_gap
#print axioms Pissarides.BalancedGrowth.income_jc_strictAnti
#print axioms Pissarides.BalancedGrowth.income_jc_unique
#print axioms Pissarides.BalancedGrowth.income_jc_exists
#print axioms Pissarides.BalancedGrowth.eq_3_21
#print axioms Pissarides.BalancedGrowth.eq_3_21_printed_false
#print axioms Pissarides.BalancedGrowth.income_theta_indep_p
#print axioms Pissarides.BalancedGrowth.income_system
#print axioms Pissarides.BalancedGrowth.income_zeta_p
#print axioms Pissarides.BalancedGrowth.income_wage_factor_mono
#print axioms Pissarides.BalancedGrowth.income_statics_zeta
#print axioms Pissarides.BalancedGrowth.income_nonhuman_wealth
#print axioms Pissarides.BalancedGrowth.eq_3_22
#print axioms Pissarides.BalancedGrowth.eq_3_25_26
#print axioms Pissarides.BalancedGrowth.eq_3_27
#print axioms Pissarides.BalancedGrowth.eq_3_27_printed_false
#print axioms Pissarides.BalancedGrowth.capitalization_balanced_path
#print axioms Pissarides.BalancedGrowth.capitalization_z_growth
#print axioms Pissarides.BalancedGrowth.capitalization_existsUnique
#print axioms Pissarides.BalancedGrowth.capitalization_theta_g
#print axioms Pissarides.BalancedGrowth.capitalization_r_minus_g
#print axioms Pissarides.BalancedGrowth.capitalization_r_minus_g_counterexample
#print axioms Pissarides.BalancedGrowth.eq_3_28
#print axioms Pissarides.BalancedGrowth.eq_3_29
#print axioms Pissarides.BalancedGrowth.eq_3_31_32
#print axioms Pissarides.BalancedGrowth.solow_KE_range
#print axioms Pissarides.BalancedGrowth.solow_KE_strictAnti
#print axioms Pissarides.BalancedGrowth.solow_KE_slope
#print axioms Pissarides.BalancedGrowth.solow_KE_two_roots
#print axioms Pissarides.BalancedGrowth.solow_KE_stability
#print axioms Pissarides.BalancedGrowth.eq_3_30
#print axioms Pissarides.BalancedGrowth.solow_mpl_strictMono
#print axioms Pissarides.BalancedGrowth.solow_JC_slope
#print axioms Pissarides.BalancedGrowth.solow_unique
#print axioms Pissarides.BalancedGrowth.eq_3_33
#print axioms Pissarides.BalancedGrowth.eq_3_34
#print axioms Pissarides.BalancedGrowth.solow_classical_instance
#print axioms Pissarides.BalancedGrowth.eq_3_35
#print axioms Pissarides.BalancedGrowth.solow_classical_exceeds_unity
#print axioms Pissarides.BalancedGrowth.solow_classical_theta
#print axioms Pissarides.BalancedGrowth.eq_3_36_linear
#print axioms Pissarides.BalancedGrowth.solow_cramer
#print axioms Pissarides.BalancedGrowth.solow_corrected_form
#print axioms Pissarides.BalancedGrowth.eq_3_36
#print axioms Pissarides.BalancedGrowth.eq_3_36_printed
#print axioms Pissarides.BalancedGrowth.solow_growth_lowers_theta
#print axioms Pissarides.BalancedGrowth.solow_positive_effect
#print axioms Pissarides.BalancedGrowth.eq_3_37
#print axioms Pissarides.BalancedGrowth.solow_plausible_values
#print axioms Pissarides.BalancedGrowth.solow_plausible_range
#print axioms Pissarides.BalancedGrowth.solow_plausible_negative
#print axioms Pissarides.BalancedGrowth.solowcex_A
#print axioms Pissarides.BalancedGrowth.solowcex_B
#print axioms Pissarides.BalancedGrowth.solowcex_C
#print axioms Pissarides.BalancedGrowth.solowcex_Y
#print axioms Pissarides.BalancedGrowth.solowcex_G
#print axioms Pissarides.BalancedGrowth.solowcex_root
#print axioms Pissarides.BalancedGrowth.solowcex_derivs
#print axioms Pissarides.BalancedGrowth.eq_3_36_printed_counterexample
#print axioms Pissarides.BalancedGrowth.eq_3_38_39
#print axioms Pissarides.BalancedGrowth.ramsey_dr_dg
#print axioms Pissarides.BalancedGrowth.eq_3_40
#print axioms Pissarides.BalancedGrowth.ramsey_existsUnique
#print axioms Pissarides.BalancedGrowth.ramsey_gamma_ge_one
#print axioms Pissarides.BalancedGrowth.eq_3_41
#print axioms Pissarides.BalancedGrowth.ramsey_instance
#print axioms Pissarides.BalancedGrowth.eq_3_41_printed_false
#print axioms Pissarides.BalancedGrowth.ramsey_gamma_threshold
#print axioms Pissarides.BalancedGrowth.eq_3_47_gains
#print axioms Pissarides.BalancedGrowth.eq_3_48
#print axioms Pissarides.BalancedGrowth.eq_3_48_printed_false
#print axioms Pissarides.BalancedGrowth.eq_3_49
#print axioms Pissarides.BalancedGrowth.creative_value
#print axioms Pissarides.BalancedGrowth.eq_3_50_solves
#print axioms Pissarides.BalancedGrowth.eq_3_50_integrate
#print axioms Pissarides.BalancedGrowth.eq_3_51
#print axioms Pissarides.BalancedGrowth.eq_3_52
#print axioms Pissarides.BalancedGrowth.creative_life_mono
#print axioms Pissarides.BalancedGrowth.creative_wages
#print axioms Pissarides.BalancedGrowth.eq_3_53
#print axioms Pissarides.BalancedGrowth.creative_J0
#print axioms Pissarides.BalancedGrowth.eq_3_54
#print axioms Pissarides.BalancedGrowth.eq_3_54_printed_false
#print axioms Pissarides.BalancedGrowth.eq_3_55
#print axioms Pissarides.BalancedGrowth.creative_J0_max
#print axioms Pissarides.BalancedGrowth.creative_envelope
#print axioms Pissarides.BalancedGrowth.creative_J0_anti
#print axioms Pissarides.BalancedGrowth.creative_L
#print axioms Pissarides.BalancedGrowth.eq_3_56_57
#print axioms Pissarides.BalancedGrowth.creative_L_lt
#print axioms Pissarides.BalancedGrowth.creative_L_mono
#print axioms Pissarides.BalancedGrowth.creative_unique
#print axioms Pissarides.BalancedGrowth.creative_statics_g
#print axioms Pissarides.BalancedGrowth.creative_survival
#print axioms Pissarides.BalancedGrowth.eq_3_58_59
#print axioms Pissarides.BalancedGrowth.eq_3_60
#print axioms Pissarides.BalancedGrowth.creative_steady_flows
#print axioms Pissarides.BalancedGrowth.creative_unemployment
#print axioms Pissarides.BalancedGrowth.creative_exists
