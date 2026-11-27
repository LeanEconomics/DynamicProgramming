/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Endogenous labour supply (Marcet–Obiols-Homs–Weil, Zhu)

Ljungqvist and Sargent (LS), §17.8, pp. 774–777. The household values `∑ β^t u(c_t, h_t)`
(`h` leisure), earns `(1 − h_t)e_t w`, holds `A_{t+1} ≥ 0`, and `βR = 1`. The problem is solved in
two steps: the static problem `J(Y, e) = max u(c, h)` s.t. `c + h e w = Y`, `0 ≤ h ≤ 1`,
`c ≥ 0`, and the Bellman equation (17.8.9) in `A` with `Y = RA + ew − A'`.

* `eq_17_8_1`, `lab_eq_17_8_1_divergent`: with `r > 0`, `βR = 1` forces `0 < β < 1`; the printed
  range `0 < β < +∞` is wrong: for `β ≥ 1` the bounded utility functional diverges.
* `eq_17_8_2`: the two forms of the budget.
* `lab_deriv_nonneg_of_left_max`, `lab_deriv_nonpos_of_right_max`, `lab_envelope`: one-sided
  first-order conditions and the envelope argument (a differentiable function lying above a
  differentiable minorant that touches it has the minorant's derivative).
* `eq_17_8_5`, `lab_foc_instance`: the static first-order condition `u₂/u₁ ≥ ew`, with equality
  if `h < 1`, and an instance (`u = log c + log h`).
* `eq_17_8_6`: `J₁(Y, e) = u₁(c(Y, e), h(Y, e))`; `eq_17_8_10`: `V₁(A, e) = R J₁(Y(A, e), e)`;
  `eq_17_8_11`: the corrected (17.8.11), `V₁(A, e) = R J₁(Y, e) = R u₁(c, h)`;
  `lab_eq_17_8_11_printed`, `lab_eq_17_8_11_counterexample`: the printed `V₁(A, h) = R J₁(A, e)`
  is false whenever `Y ≠ A`.
* `eq_17_8_12`, `lab_supermartingale_step`: the Euler inequality for assets
  `V₁(A, e) ≥ βR E[V₁(A', e') | e]`, with equality if `A' > 0`; with `βR = 1`, `V₁` is a
  supermartingale.
* `lab_case_1`, `lab_case_1_instance`, `lab_case_2`: the two cases: if `u₁(c_t, h_t) → 0` then
  `c_t → ∞` and `A_t → ∞`; if `h_t → 1` and `A_t → Ā` then `c_t → rĀ`.
* `lab_mrs_increasing_c`, `lab_mrs_decreasing_h`, `lab_A4'_implies_A4`: Assumption A4 makes
  `u₂/u₁` increasing in `c` and decreasing in `h`, and A4′ (`u₁₂ > 0`) implies A4.
* `lab_ghh_mrs`: footnote 11, for `u(c, h) = U(c − G(1 − h))` the marginal rate of substitution
  `u₂/u₁ = G'(1 − h)` depends only on `h`.

**Departures.** Zhu's regularity results (boundedness, strict concavity and differentiability of
`J` and `V`, monotonicity of the policies) are hypotheses: the envelope formulas assume `J` and
`V` differentiable, as Zhu proves. Zhu's Proposition (p. 777) is quoted without proof and is not
formalised; its "`c(A, Y)` and `h(A, Y)`" should read `c(A, e)` and `h(A, e)` (correction).
-/

open Filter Topology

namespace LS.SelfInsurance

/-- LS, (17.8.1), p. 774, corrected: with `r > 0` and `βR = 1`, `R = 1 + r`, the discount
factor satisfies `0 < β < 1` (the book prints `0 < β < +∞`). -/
theorem eq_17_8_1 {β r : ℝ} (hr : 0 < r) (hβR : β * (1 + r) = 1) : 0 < β ∧ β < 1 := by
  have hR : 0 < 1 + r := by linarith
  have hβ : β = (1 + r)⁻¹ := eq_inv_of_mul_eq_one_left hβR
  rw [hβ]
  exact ⟨inv_pos.2 hR, inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- LS, (17.8.1), p. 774: for `β ≥ 1` the utility functional need not exist: with the
bounded utility `u ≡ M > 0` (allowed by A3) the series `∑ β^t u` diverges. -/
theorem lab_eq_17_8_1_divergent {β M : ℝ} (hβ : 1 ≤ β) (hM : 0 < M) :
    ¬ Summable fun t : ℕ => β ^ t * M := by
  intro hs
  have h := hs.tendsto_atTop_zero
  have hev := h.eventually (gt_mem_nhds hM)
  obtain ⟨n, hn⟩ := hev.exists
  have : M ≤ β ^ n * M := le_mul_of_one_le_left hM.le (one_le_pow₀ hβ)
  linarith

/-- LS, (17.8.2), p. 774: `c_t + A_{t+1} = RA_t + (1 − h_t)e_t w` is
`c_t + h_t e_t w = RA_t + e_t w − A_{t+1}`. -/
theorem eq_17_8_2 (c h e w R A A' : ℝ) :
    c + A' = R * A + (1 - h) * e * w ↔ c + h * e * w = R * A + e * w - A' := by
  constructor <;> intro H <;> linarith

/-- A left local maximum of a differentiable function has nonnegative derivative. -/
theorem lab_deriv_nonneg_of_left_max {φ : ℝ → ℝ} {d x : ℝ} (hφ : HasDerivAt φ d x)
    (hmax : ∀ᶠ z in 𝓝[<] x, φ z ≤ φ x) : 0 ≤ d := by
  have hs := (hasDerivAt_iff_tendsto_slope.1 hφ).mono_left (nhdsLT_le_nhdsNE x)
  refine ge_of_tendsto hs ?_
  filter_upwards [hmax, self_mem_nhdsWithin] with z hz hzx
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith) (by linarith [Set.mem_Iio.1 hzx])

/-- A right local maximum of a differentiable function has nonpositive derivative. -/
theorem lab_deriv_nonpos_of_right_max {φ : ℝ → ℝ} {d x : ℝ} (hφ : HasDerivAt φ d x)
    (hmax : ∀ᶠ z in 𝓝[>] x, φ z ≤ φ x) : d ≤ 0 := by
  have hs := (hasDerivAt_iff_tendsto_slope.1 hφ).mono_left (nhdsGT_le_nhdsNE x)
  refine le_of_tendsto hs ?_
  filter_upwards [hmax, self_mem_nhdsWithin] with z hz hzx
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [Set.mem_Ioi.1 hzx])

/-- **The envelope argument**: if `J` and `g` are differentiable at `x`, `g ≤ J` near `x` and
`g(x) = J(x)`, then `J'(x) = g'(x)`. -/
theorem lab_envelope {J g : ℝ → ℝ} {dJ dg x : ℝ} (hJ : HasDerivAt J dJ x)
    (hg : HasDerivAt g dg x) (hle : ∀ᶠ z in 𝓝 x, g z ≤ J z) (heq : g x = J x) : dJ = dg := by
  have hmin : IsLocalMin (fun z => J z - g z) x := by
    filter_upwards [hle] with z hz
    simp only [heq, sub_self]
    linarith
  have := hmin.hasDerivAt_eq_zero (hJ.sub hg)
  linarith

/-- LS, (17.8.5), p. 775: the static first-order condition. If leisure `h* ∈ (0, 1]` with
consumption `c* = Y − h*ew > 0` maximises `u(Y − hew, h)` over the feasible set, and the
objective has derivative `u₂ − ew u₁` at `h*` (`u₁ > 0`), then `u₂/u₁ ≥ ew`, with equality if
`h* < 1`. -/
theorem eq_17_8_5 (u : ℝ → ℝ → ℝ) {u1 u2 Y e w hs : ℝ} (hew : 0 < e * w) (hh0 : 0 < hs)
    (hh1 : hs ≤ 1) (hc : 0 < Y - hs * (e * w)) (hu1 : 0 < u1)
    (hφ : HasDerivAt (fun h => u (Y - h * (e * w)) h) (u2 - e * w * u1) hs)
    (hmax : ∀ h ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Y - h * (e * w) →
      u (Y - h * (e * w)) h ≤ u (Y - hs * (e * w)) hs) :
    e * w ≤ u2 / u1 ∧ (hs < 1 → u2 / u1 = e * w) := by
  have hleft : 0 ≤ u2 - e * w * u1 := by
    refine lab_deriv_nonneg_of_left_max hφ ?_
    filter_upwards [Ioo_mem_nhdsLT hh0] with h hh
    refine hmax h ⟨hh.1.le, by linarith [hh.2]⟩ ?_
    nlinarith [hh.2]
  have hge : e * w ≤ u2 / u1 := by rw [le_div_iff₀ hu1]; linarith
  refine ⟨hge, fun hlt => ?_⟩
  have hY : hs < Y / (e * w) := by rw [lt_div_iff₀ hew]; linarith
  have hright : u2 - e * w * u1 ≤ 0 := by
    refine lab_deriv_nonpos_of_right_max hφ ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hlt hY)] with h hh
    have h1 : h < 1 := hh.2.trans_le (min_le_left _ _)
    have h2 : h < Y / (e * w) := hh.2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hew] at h2
    exact hmax h ⟨(hh0.trans hh.1).le, h1.le⟩ (by linarith)
  have : u2 = e * w * u1 := by linarith
  rw [this]; field_simp

/-- LS, (17.8.5): an instance. For `u(c, h) = log c + log h` the objective `h ↦ u(Y − hew, h)`
has derivative `u₂ − ew u₁` with `u₁ = 1/c`, `u₂ = 1/h`. -/
theorem lab_foc_instance {Y e w hs : ℝ} (hh0 : 0 < hs) (hc : 0 < Y - hs * (e * w)) :
    HasDerivAt (fun h => Real.log (Y - h * (e * w)) + Real.log h)
      (hs⁻¹ - e * w * (Y - hs * (e * w))⁻¹) hs := by
  have h1 : HasDerivAt (fun h => Y - h * (e * w)) (-(e * w)) hs := by
    simpa using ((hasDerivAt_id hs).mul_const (e * w)).const_sub Y
  have h2 := (h1.log hc.ne').add (Real.hasDerivAt_log hh0.ne')
  convert h2 using 1
  field_simp
  ring

/-- LS, (17.8.6), p. 775: **`J₁(Y, e) = u₁(c(Y, e), h(Y, e))`**. If `J(Y') ≥ u(Y' − hew, h)` for
every feasible `(Y', h)`, with equality at `(Y, h*)` and `c* = Y − h*ew > 0`, and `J` is
differentiable at `Y` (Zhu), then `J'(Y) = u₁(c*, h*)`. -/
theorem eq_17_8_6 (u : ℝ → ℝ → ℝ) (J : ℝ → ℝ) {Y e w hs dJ u1 : ℝ} (hh : hs ∈ Set.Icc (0 : ℝ) 1)
    (hc : 0 < Y - hs * (e * w))
    (hJge : ∀ Y' h, h ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ Y' - h * (e * w) → u (Y' - h * (e * w)) h ≤ J Y')
    (hJeq : J Y = u (Y - hs * (e * w)) hs) (hJd : HasDerivAt J dJ Y)
    (hu1 : HasDerivAt (fun c => u c hs) u1 (Y - hs * (e * w))) : dJ = u1 := by
  have hg : HasDerivAt (fun Y' => u (Y' - hs * (e * w)) hs) u1 Y := by
    have h0 : HasDerivAt (fun Y' : ℝ => Y' - hs * (e * w)) 1 Y := by
      simpa using (hasDerivAt_id Y).sub_const (hs * (e * w))
    have := hu1.comp Y h0
    rw [mul_one] at this
    exact this
  refine lab_envelope hJd hg ?_ hJeq.symm
  have hcont : ContinuousAt (fun Y' => Y' - hs * (e * w)) Y := by fun_prop
  filter_upwards [hcont.eventually (lt_mem_nhds hc)] with Y' hY'
  exact hJge Y' hs hh hY'.le

/-- LS, (17.8.10), p. 776: **`V₁(A, e) = R J₁(Y(A, e), e)`**. If
`V(A'') ≥ J(RA'' + ew − A'*) + βEV(A'*)` for all `A''` with `A'* ≤ RA'' + ew`, with equality at
`A`, `Y* = RA + ew − A'* > 0`, and `J`, `V` are differentiable (Zhu), then `V'(A) = R J'(Y*)`. -/
theorem eq_17_8_10 (J V EV : ℝ → ℝ) {R β e w A Ap dJ dV : ℝ}
    (hY : 0 < R * A + e * w - Ap) (hAp : 0 ≤ Ap)
    (hVge : ∀ A'' A', 0 ≤ A' → A' ≤ R * A'' + e * w → J (R * A'' + e * w - A') + β * EV A' ≤ V A'')
    (hVeq : V A = J (R * A + e * w - Ap) + β * EV Ap) (hJd : HasDerivAt J dJ (R * A + e * w - Ap))
    (hVd : HasDerivAt V dV A) : dV = R * dJ := by
  have hg : HasDerivAt (fun A'' => J (R * A'' + e * w - Ap) + β * EV Ap) (dJ * R) A := by
    have h1 : HasDerivAt (fun A'' => R * A'' + e * w - Ap) R A := by
      simpa using (((hasDerivAt_id A).const_mul R).add_const (e * w)).sub_const Ap
    exact (hJd.comp A h1).add_const _
  have := lab_envelope hVd hg ?_ hVeq.symm
  · rw [this, mul_comm]
  have hcont : ContinuousAt (fun A'' => R * A'' + e * w - Ap) A := by fun_prop
  filter_upwards [hcont.eventually (lt_mem_nhds hY)] with A'' hA''
  exact hVge A'' Ap hAp (by linarith)

/-- LS, (17.8.11), p. 776, corrected: **`V₁(A, e) = R J₁(Y, e) = R u₁(c, h)`** (the book prints
`V₁(A, h) = R J₁(A, e)`), combining (17.8.10) and (17.8.6). -/
theorem eq_17_8_11 {R dV dJ u1 : ℝ} (h10 : dV = R * dJ) (h6 : dJ = u1) :
    dV = R * dJ ∧ dV = R * u1 :=
  ⟨h10, by rw [h10, h6]⟩

/-- LS, (17.8.11), p. 776: the printed `V₁(A, e) = R J₁(A, e)` (with `J₁` evaluated at assets
`A` instead of expenditure `Y`) is false whenever `Y ≠ A`, `R ≠ 0` and `J₁` is strictly
decreasing (`J` strictly concave). -/
theorem lab_eq_17_8_11_printed {dJf : ℝ → ℝ} (hanti : StrictAntiOn dJf (Set.Ioi 0)) {R Y A : ℝ}
    (hR : R ≠ 0) (hY : 0 < Y) (hA : 0 < A) (hne : Y ≠ A) : R * dJf Y ≠ R * dJf A := by
  intro h
  have := mul_left_cancel₀ hR h
  exact hne (hanti.injOn (Set.mem_Ioi.2 hY) (Set.mem_Ioi.2 hA) this)

/-- LS, (17.8.11): a concrete counterexample to the printed formula: with `J₁(Y) = 1/Y`,
`R = 2`, `A = 1`, `ew = 1`, `A' = 0`, expenditure is `Y = 3`, and `R J₁(Y) = 2/3 ≠ 2 = R J₁(A)`. -/
theorem lab_eq_17_8_11_counterexample :
    let R : ℝ := 2
    let A : ℝ := 1
    let Y : ℝ := R * A + 1 - 0
    R * Y⁻¹ ≠ R * A⁻¹ := by
  intro R A Y
  norm_num [R, A, Y]

/-- LS, (17.8.12), p. 776: **the Euler inequality for assets**. Let `A'*` maximise
`ψ(A'') = J(RA + ew − A'') + βE[V(A'', e')|e]` over `[0, RA + ew]` with `A'* < RA + ew`, `ψ`
differentiable at `A'*` with `ψ'(A'*) = −J₁(Y*) + β E V₁(A'*, e')`, and `V₁(A, e) = R J₁(Y*)`
(17.8.10), `R > 0`. Then `V₁(A, e) ≥ βR E V₁(A'*, e')`, with equality if `A'* > 0`. -/
theorem eq_17_8_12 {ψ : ℝ → ℝ} {Ap Amax dJ EV1 dV R β : ℝ} (hAp : Ap ∈ Set.Icc 0 Amax)
    (hlt : Ap < Amax) (hψ : HasDerivAt ψ (-dJ + β * EV1) Ap)
    (hmax : ∀ A'' ∈ Set.Icc 0 Amax, ψ A'' ≤ ψ Ap) (hV : dV = R * dJ) (hR : 0 < R) :
    β * R * EV1 ≤ dV ∧ (0 < Ap → dV = β * R * EV1) := by
  have hright : -dJ + β * EV1 ≤ 0 := by
    refine lab_deriv_nonpos_of_right_max hψ ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with z hz
    exact hmax z ⟨hAp.1.trans hz.1.le, hz.2.le⟩
  refine ⟨by rw [hV]; nlinarith, fun hpos => ?_⟩
  have hleft : 0 ≤ -dJ + β * EV1 := by
    refine lab_deriv_nonneg_of_left_max hψ ?_
    filter_upwards [Ioo_mem_nhdsLT hpos] with z hz
    exact hmax z ⟨hz.1.le, hz.2.le.trans hAp.2⟩
  have : dJ = β * EV1 := by linarith
  rw [hV, this]; ring

/-- LS, p. 776: with `βR = 1`, (17.8.12) states `E V₁(A', e') ≤ V₁(A, e)`: `V₁(A_t, e_t)` (and
`u₁(c_t, h_t)`) is a supermartingale. -/
theorem lab_supermartingale_step {EV1 dV R β : ℝ} (hβR : β * R = 1) (h : β * R * EV1 ≤ dV) :
    EV1 ≤ dV := by
  rwa [hβR, one_mul] at h

/-- LS, p. 776, case 1: if `u₁(c_t, h_t) → 0`, where `u₁` is bounded below by a positive
constant on every set `{c ≤ K}`, then `c_t → ∞`; with `c_t ≤ RA_t + Ē` (expenditure does not
exceed cash), also `A_t → ∞`. -/
theorem lab_case_1 (u1 : ℝ → ℝ → ℝ) (c h A : ℕ → ℝ) {R E : ℝ} (hR : 0 < R)
    (hh : ∀ t, h t ∈ Set.Icc (0 : ℝ) 1) (hc0 : ∀ t, 0 ≤ c t)
    (hpos : ∀ K, ∃ m > 0, ∀ c h, 0 ≤ c → c ≤ K → h ∈ Set.Icc (0 : ℝ) 1 → m ≤ u1 c h)
    (hlim : Tendsto (fun t => u1 (c t) (h t)) atTop (𝓝 0)) (hbud : ∀ t, c t ≤ R * A t + E) :
    Tendsto c atTop atTop ∧ Tendsto A atTop atTop := by
  have hc : Tendsto c atTop atTop := by
    rw [tendsto_atTop]
    intro K
    obtain ⟨m, hm, hmK⟩ := hpos K
    filter_upwards [hlim.eventually (gt_mem_nhds hm)] with t ht
    by_contra hlt
    push Not at hlt
    have := hmK (c t) (h t) (hc0 t) hlt.le (hh t)
    linarith
  refine ⟨hc, ?_⟩
  have hlin : Tendsto (fun t => (c t - E) / R) atTop atTop :=
    Tendsto.atTop_div_const hR (tendsto_atTop_add_const_right _ _ hc)
  refine tendsto_atTop_mono (fun t => ?_) hlin
  rw [div_le_iff₀ hR]
  linarith [hbud t]

/-- LS, p. 776, case 1: an instance of the lower bound hypothesis, `u = log(1 + c) + log h`
with `u₁(c, h) = 1/(1 + c) ≥ 1/(1 + K)` on `c ≤ K`. -/
theorem lab_case_1_instance (K : ℝ) :
    ∃ m > 0, ∀ c h : ℝ, 0 ≤ c → c ≤ K → h ∈ Set.Icc (0 : ℝ) 1 → m ≤ (1 + c)⁻¹ := by
  refine ⟨(1 + max K 0)⁻¹, by positivity, fun c h hc hcK _ => ?_⟩
  exact inv_anti₀ (by linarith) (by linarith [le_max_left K 0])

/-- LS, p. 776, case 2: if `h_t → 1` (the household retires), productivity is bounded and
`A_t → Ā`, then the budget `c_t + A_{t+1} = RA_t + (1 − h_t)e_t w` gives `c_t → (R − 1)Ā = rĀ`. -/
theorem lab_case_2 (c h e A : ℕ → ℝ) {R w ebar Abar : ℝ}
    (hbud : ∀ t, c t + A (t + 1) = R * A t + (1 - h t) * e t * w) (he : ∀ t, |e t| ≤ ebar)
    (hh : Tendsto h atTop (𝓝 1)) (hA : Tendsto A atTop (𝓝 Abar)) :
    Tendsto c atTop (𝓝 ((R - 1) * Abar)) := by
  have hlab : Tendsto (fun t => (1 - h t) * e t * w) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => |1 - h t| * ebar * |w|) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t => (1 : ℝ) - h t) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hh
      have := (h0.abs.mul_const ebar).mul_const |w|
      simpa using this
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) h1
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    gcongr
    exact he t
  have hA1 : Tendsto (fun t => A (t + 1)) atTop (𝓝 Abar) := hA.comp (tendsto_add_atTop_nat 1)
  have := ((hA.const_mul R).add hlab).sub hA1
  rw [add_zero, show R * Abar - Abar = (R - 1) * Abar by ring] at this
  refine this.congr fun t => ?_
  have := hbud t
  linarith

/-- LS, p. 777, Assumption A4: if `u₁₂u₁ − u₁₁u₂ > 0`, the marginal rate of substitution `u₂/u₁`
is strictly increasing in `c` (here `f₁ = u₁(·, h)`, `f₂ = u₂(·, h)` with derivatives `u₁₁`,
`u₂₁ = u₁₂`). -/
theorem lab_mrs_increasing_c {f1 f2 : ℝ → ℝ} {u11 u12 x : ℝ} (h1 : HasDerivAt f1 u11 x)
    (h2 : HasDerivAt f2 u12 x) (hu1 : 0 < f1 x) (hA4 : 0 < u12 * f1 x - u11 * f2 x) :
    HasDerivAt (fun c => f2 c / f1 c) ((u12 * f1 x - f2 x * u11) / f1 x ^ 2) x ∧
      0 < (u12 * f1 x - f2 x * u11) / f1 x ^ 2 := by
  refine ⟨h2.div h1 hu1.ne', div_pos (by linarith) (by positivity)⟩

/-- LS, p. 777, Assumption A4: if `u₁₂u₂ − u₂₂u₁ > 0`, `u₂/u₁` is strictly decreasing in `h`
(here `g₁ = u₁(c, ·)`, `g₂ = u₂(c, ·)` with derivatives `u₁₂`, `u₂₂`). -/
theorem lab_mrs_decreasing_h {g1 g2 : ℝ → ℝ} {u12 u22 x : ℝ} (h1 : HasDerivAt g1 u12 x)
    (h2 : HasDerivAt g2 u22 x) (hu1 : 0 < g1 x) (hA4 : 0 < u12 * g2 x - u22 * g1 x) :
    HasDerivAt (fun h => g2 h / g1 h) ((u22 * g1 x - g2 x * u12) / g1 x ^ 2) x ∧
      (u22 * g1 x - g2 x * u12) / g1 x ^ 2 < 0 := by
  refine ⟨h2.div h1 hu1.ne', div_neg_of_neg_of_pos (by linarith) (by positivity)⟩

/-- LS, p. 777: Assumption A4′ (`u₁₂ > 0`, complements), with `u₁, u₂ > 0` and
`u₁₁, u₂₂ < 0` (A2), implies A4. -/
theorem lab_A4'_implies_A4 {u1 u2 u11 u22 u12 : ℝ} (hu1 : 0 < u1) (hu2 : 0 < u2)
    (hu11 : u11 < 0) (hu22 : u22 < 0) (hu12 : 0 < u12) :
    0 < u12 * u1 - u11 * u2 ∧ 0 < u12 * u2 - u22 * u1 := by
  constructor <;> nlinarith [mul_pos hu12 hu1, mul_pos hu12 hu2]

/-- LS, footnote 11, p. 777: for Greenwood–Hercowitz–Huffman preferences
`u(c, h) = U(c − G(1 − h))`, `u₁ = U'(x)`, `u₂ = U'(x)G'(1 − h)` with `x = c − G(1 − h)`, so the
marginal rate of substitution `u₂/u₁ = G'(1 − h)` depends only on `h`. -/
theorem lab_ghh_mrs {U G dU dG : ℝ → ℝ} (hU : ∀ x, HasDerivAt U (dU x) x)
    (hG : ∀ x, HasDerivAt G (dG x) x) (hdU : ∀ x, 0 < dU x) (c h : ℝ) :
    HasDerivAt (fun c' => U (c' - G (1 - h))) (dU (c - G (1 - h))) c ∧
      HasDerivAt (fun h' => U (c - G (1 - h'))) (dU (c - G (1 - h)) * dG (1 - h)) h ∧
      dU (c - G (1 - h)) * dG (1 - h) / dU (c - G (1 - h)) = dG (1 - h) := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : HasDerivAt (fun c' : ℝ => c' - G (1 - h)) 1 c := by
      simpa using (hasDerivAt_id c).sub_const (G (1 - h))
    have := (hU (c - G (1 - h))).comp c h0
    rw [mul_one] at this
    exact this
  · have hin : HasDerivAt (fun h' => c - G (1 - h')) (dG (1 - h)) h := by
      have := ((hG (1 - h)).comp h ((hasDerivAt_id h).const_sub 1)).const_sub c
      simpa using this
    exact (hU (c - G (1 - h))).comp h hin
  · field_simp [(hdU _).ne']

end LS.SelfInsurance
