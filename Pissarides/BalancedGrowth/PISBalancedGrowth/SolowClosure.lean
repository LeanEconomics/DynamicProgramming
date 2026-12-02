/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISBalancedGrowth.Capitalization
import AKMMContinuousTime.SolowContinuous
import Solow1956.Growth.SolowGoldenRule
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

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
