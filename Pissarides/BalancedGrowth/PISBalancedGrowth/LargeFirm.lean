/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISLaborMarket.Capital
import SearchAndMatching.JDBasics
import AKMMContinuousTime.Mangasarian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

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
