/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYMeanFieldGames.Verification

/-!
# The stochastic maximum principle derived from the HJB equation (3.12)–(3.15), `n = 1`

Bensoussan, Frehse and Yam (2013), Section 3.2, pp. 12–14, at level (b), for a scalar state and
a scalar control, with the time-dependent Itô formula of `Monetarism`
(`Cochrane.Monetarism.TidyR9ItoFormulaVariants.itoProcess_comp_time`).

* Regularity for the derivation (`mfg_SMPReg`): `u ∈ C^{1,3}` with `u_xt = u_tx`, `u_xt`, `u_xxx`
  continuous and bounded on `[0, T] × ℝ`, and `f, g, σ, h` differentiable in `x`.
* **The HJB equation differentiated in `x`** (the display on p. 13; `mfg_hjb_dx`):
  `−u_xt − σσ_x u_xx − a u_xxx = f_x(x, m, v̂) + g(x, m, v̂) u_xx + u_x g_x(x, m, v̂)`; the
  envelope property removes the `∂v̂/∂x` term (no differentiability of `v̂` is needed: the HJB
  equation makes `x ↦ H(x, m, u_x)` differentiable, and `H ≤ L(·, v̂(x))` with equality at `x`).
* **The adjoint equation** (`mfg_smp`): with `X` the optimal state, `Y = u_x(t, X)`,
  `Z = u_xx(t, X)σ(X)`, `V = v̂(t, X)`: `Y` is an Itô process with
  `−dY = (∂H/∂x(X, m, V, Y) + σ_x(X) Z) dt − Z dw`, `Y(T) = h_x(X(T), m(T))`, and `V` minimises
  `H(X, m, ·, Y)` (`H` the Hamiltonian (3.13)).
* **The McKean–Vlasov form** with `m(t) = P_{X(t)}`: the state equation (3.12) (`eq_3_12`), the
  backward equation and terminal condition (3.14) (`eq_3_14`) and the minimum condition (3.15)
  (`eq_3_15`).

Corrections: "We first have from (3.1)" (p. 13) cites (3.1), the definition of `a`; the state
equation is (2.7). "Study (3.14), (3.16) directly" (p. 14) means (3.14), (3.15). Departures:
`n = d = 1`; the trace term `tr((∂σ/∂x)* Z)` is `σ_x Z`; drift bounded along the state.
-/

namespace BFY.MeanFieldGames

open MeasureTheory ProbabilityTheory
open Cochrane.Monetarism.TidyR7ItoProcess Cochrane.Monetarism.TidyR7BrownianQV
  Cochrane.Monetarism.TidyR9ItoFormulaVariants
open scoped NNReal

variable {Mf : Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- BFY, (3.13)–(3.14), pp. 13–14 [level (b)]: `∂H/∂x(x, m, v, q) = f_x(x, m, v) + q g_x(x, m, v)`
for the Hamiltonian (3.13), given the partial derivatives `f_x`, `g_x`. -/
def mfg_Hx (fx gx : ℝ → Mf → ℝ → ℝ) (x : ℝ) (μ : Mf) (v q : ℝ) : ℝ :=
  fx x μ v + q * gx x μ v

variable (Mo : BFY.Framework.fw_ScalarModel Mf) (T : ℝ) (ut ux uxx uxxx uxt : ℝ → ℝ → ℝ)
  (fx gx : ℝ → Mf → ℝ → ℝ) (sigx : ℝ → ℝ) (hx : ℝ → Mf → ℝ) in
/-- BFY, pp. 12–13 [level (b)]: the regularity the derivation of the stochastic maximum principle
uses ("a lot of smoothness", p. 14): `u ∈ C^{1,3}` with equal mixed partials `u_xt = u_tx`,
`u_xt` and `u_xxx` continuous and bounded on `[0, T] × ℝ`; `f`, `g`, `σ`, `h` differentiable in
`x` with partial derivatives `f_x`, `g_x`, `σ_x`, `h_x`. -/
structure mfg_SMPReg : Prop where
  /-- `u_xxx` is the space derivative of `u_xx`. -/
  deriv_xxx : ∀ t x, HasDerivAt (uxx t) (uxxx t x) x
  /-- `u_xt` is the time derivative of `u_x`. -/
  deriv_xt : ∀ t x, HasDerivAt (fun r => ux r x) (uxt t x) t
  /-- `u_xt` is also the space derivative of `u_t` (equal mixed partials). -/
  deriv_tx : ∀ t x, HasDerivAt (ut t) (uxt t x) x
  /-- `u_xt` is jointly continuous. -/
  cont_xt : Continuous (Function.uncurry uxt)
  /-- `u_xxx` is jointly continuous. -/
  cont_xxx : Continuous (Function.uncurry uxxx)
  /-- `u_xt` is bounded on `[0, T] × ℝ`. -/
  bdd_xt : ∃ C, ∀ t ∈ Set.Icc 0 T, ∀ x, |uxt t x| ≤ C
  /-- `u_xxx` is bounded on `[0, T] × ℝ`. -/
  bdd_xxx : ∃ C, ∀ t ∈ Set.Icc 0 T, ∀ x, |uxxx t x| ≤ C
  /-- `f_x` is the partial derivative of `f` in `x`. -/
  f_x : ∀ x μ v, HasDerivAt (fun y => Mo.f y μ v) (fx x μ v) x
  /-- `g_x` is the partial derivative of `g` in `x`. -/
  g_x : ∀ x μ v, HasDerivAt (fun y => Mo.g y μ v) (gx x μ v) x
  /-- `σ_x` is the derivative of `σ`. -/
  sig_x : ∀ x, HasDerivAt Mo.sig (sigx x) x
  /-- `h_x` is the partial derivative of `h` in `x`. -/
  h_x : ∀ x μ, HasDerivAt (fun y => Mo.h y μ) (hx x μ) x

variable {Mo : BFY.Framework.fw_ScalarModel Mf} {m : ℝ → Mf} {T : ℝ}
  {u ut ux uxx uxxx uxt vhat : ℝ → ℝ → ℝ} {fx gx : ℝ → Mf → ℝ → ℝ} {sigx : ℝ → ℝ}
  {hx : ℝ → Mf → ℝ} {P : Measure Ω} {𝓕 : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- BFY, p. 13 [level (b)]: **the HJB equation differentiated in `x`** (`n = 1`):
`−u_xt − σσ_x u_xx − a u_xxx = f_x(x, m, v̂) + g(x, m, v̂) u_xx + u_x g_x(x, m, v̂)`, with
`a = σ²/2` (so `∂a/∂x = σσ_x`) and `v̂ = v̂(t, x)` frozen (envelope property). -/
theorem mfg_hjb_dx (hu : mfg_HJBSol Mo m T u ut ux uxx vhat)
    (hr : mfg_SMPReg Mo T ut ux uxx uxxx uxt fx gx sigx hx) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (x : ℝ) :
    -uxt t x - Mo.sig x * sigx x * uxx t x - mfg_a Mo.sig x * uxxx t x
      = fx x (m t) (vhat t x) + Mo.g x (m t) (vhat t x) * uxx t x
        + ux t x * gx x (m t) (vhat t x) := by
  set w := vhat t x with hw
  have hΦ : HasDerivAt (fun y => -ut t y - mfg_a Mo.sig y * uxx t y)
      (-uxt t x - (Mo.sig x * sigx x * uxx t x + mfg_a Mo.sig x * uxxx t x)) x := by
    have h1 : HasDerivAt (fun y => mfg_a Mo.sig y) (Mo.sig x * sigx x) x := by
      have h := ((hr.sig_x x).mul (hr.sig_x x)).div_const 2
      simp only [mfg_a, sq]
      exact h.congr_deriv (by ring)
    exact (hr.deriv_tx t x).neg.sub (h1.mul (hr.deriv_xxx t x))
  have hΨ : HasDerivAt (fun y => mfg_lag Mo y (m t) w (ux t y))
      (fx x (m t) w + (uxx t x * Mo.g x (m t) w + ux t x * gx x (m t) w)) x :=
    (hr.f_x x (m t) w).add ((hu.deriv_xx t x).mul (hr.g_x x (m t) w))
  have hle : ∀ y, -ut t y - mfg_a Mo.sig y * uxx t y ≤ mfg_lag Mo y (m t) w (ux t y) := by
    intro y
    rw [hu.hjb t ht y]
    exact mfg_ham_le Mo (mfg_bddBelow_of_min Mo (hu.min t ht y)) w
  have heq : -ut t x - mfg_a Mo.sig x * uxx t x = mfg_lag Mo x (m t) w (ux t x) := by
    rw [hu.hjb t ht x]
    exact eq_3_7 Mo (hu.min t ht x)
  have hmin : IsLocalMin (fun y => mfg_lag Mo y (m t) w (ux t y)
      - (-ut t y - mfg_a Mo.sig y * uxx t y)) x :=
    Filter.Eventually.of_forall fun y => by
      simp only [heq, sub_self]
      linarith [hle y]
  have h0 := hmin.hasDerivAt_eq_zero (hΨ.sub hΦ)
  linear_combination -h0

/-- BFY, (3.12)–(3.15), pp. 13–14 [level (b)]: **the stochastic maximum principle from the HJB
equation** (`n = 1`, frozen flow `m`). Let `X` be the state under the feedback `v̂` of the HJB
solution `u`, and `Y = u_x(t, X)`, `Z = u_xx(t, X)σ(X)`, `V = v̂(t, X)`. Then `Y` is an Itô
process with `−dY = (∂H/∂x(X, m, V, Y) + σ_x(X)Z) dt − Z dw`, `Y(T) = h_x(X(T), m(T))`, and `V`
minimises `H(X, m, ·, Y)`. -/
theorem mfg_smp (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hT : 0 < T) (hu : mfg_HJBSol Mo m T u ut ux uxx vhat)
    (hr : mfg_SMPReg Mo T ut ux uxx uxxx uxt fx gx sigx hx) {X : ℝ → Ω → ℝ}
    (hX : mfg_IsState P 𝓕 W Mo m T (fun t ω => vhat t (X t ω)) X) :
    (∃ C1 C2, ItoProcess P 𝓕 W (fun t ω => ux t (X t ω))
      (fun t ω => -(mfg_Hx fx gx (X t ω) (m t) (vhat t (X t ω)) (ux t (X t ω))
        + sigx (X t ω) * (uxx t (X t ω) * Mo.sig (X t ω))))
      (fun t ω => uxx t (X t ω) * Mo.sig (X t ω)) 0 T C1 C2) ∧
    (∀ ω, ux T (X T ω) = hx (X T ω) (m T)) ∧
    ∀ t ∈ Set.Icc 0 T, ∀ ω w, mfg_lag Mo (X t ω) (m t) (vhat t (X t ω)) (ux t (X t ω))
      ≤ mfg_lag Mo (X t ω) (m t) w (ux t (X t ω)) := by
  obtain ⟨⟨Ca, CH, hXI⟩, hXc⟩ := hX
  obtain ⟨L2, hL2⟩ := hu.bdd_xx
  obtain ⟨Lxt, hLxt⟩ := hr.bdd_xt
  obtain ⟨L3, hL3⟩ := hr.bdd_xxx
  have hY := itoProcess_comp_time hB hW h𝓕 le_rfl hT.le hXI hXc hr.deriv_xt hu.deriv_xx
    hr.deriv_xxx hu.cont_x hr.cont_xt hu.cont_xx hr.cont_xxx hLxt hL2 hL3
  refine ⟨⟨_, _, itoProcess_congr_Icc hY hT.le (fun _ _ _ => rfl) (fun t ht ω => ?_)
    (fun _ _ _ => rfl)⟩, fun ω => ?_, fun t ht ω w => hu.min t ht (X t ω) w⟩
  · have h := mfg_hjb_dx hu hr ht (X t ω)
    simp only [mfg_Hx, mfg_a] at h ⊢
    linear_combination -h
  · have e : u T = fun y => Mo.h y (m T) := funext hu.terminal
    have h1 := hu.deriv_x T (X T ω)
    rw [e] at h1
    exact h1.unique (hr.h_x (X T ω) (m T))

/-- BFY, (3.12), p. 13 [level (b)]: with `m(t) = P_{X(t)}`, the optimal state solves the
McKean–Vlasov equation `dX = g(X, P_{X(t)}, V) dt + σ(X) dw`. -/
theorem eq_3_12 {Mo : BFY.Framework.fw_ScalarModel (Measure ℝ)} {m : ℝ → Measure ℝ}
    {V X : ℝ → Ω → ℝ}
    (hT : 0 ≤ T) (hX : mfg_IsState P 𝓕 W Mo m T V X)
    (hm : ∀ t ∈ Set.Icc 0 T, m t = P.map (X t)) :
    mfg_IsState P 𝓕 W Mo (fun t => P.map (X t)) T V X := by
  obtain ⟨⟨Ca, CH, hXI⟩, hXc⟩ := hX
  refine ⟨⟨Ca, CH, itoProcess_congr_Icc hXI hT (fun _ _ _ => rfl) (fun t ht ω => ?_)
    (fun _ _ _ => rfl)⟩, hXc⟩
  simp only [hm t ht]

/-- BFY, (3.14), p. 14 [level (b)]: **the backward equation of the McKean–Vlasov FBSDE** derived
from the HJB–FP system (`n = 1`): with `m(t) = P_{X(t)}`, `Y = u_x(t, X)`, `Z = u_xx(t, X)σ(X)`,
`V = v̂(t, X)`: `−dY = (∂H/∂x(X, P_{X(t)}, V, Y) + σ_x(X)Z) dt − Z dw`,
`Y(T) = ∂h/∂x(X(T), P_{X(T)})`. -/
theorem eq_3_14 {Mo : BFY.Framework.fw_ScalarModel (Measure ℝ)} {m : ℝ → Measure ℝ}
    {fx gx : ℝ → Measure ℝ → ℝ → ℝ} {hx : ℝ → Measure ℝ → ℝ}
    (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hT : 0 < T) (hu : mfg_HJBSol Mo m T u ut ux uxx vhat)
    (hr : mfg_SMPReg Mo T ut ux uxx uxxx uxt fx gx sigx hx) {X : ℝ → Ω → ℝ}
    (hX : mfg_IsState P 𝓕 W Mo m T (fun t ω => vhat t (X t ω)) X)
    (hm : ∀ t ∈ Set.Icc 0 T, m t = P.map (X t)) :
    (∃ C1 C2, ItoProcess P 𝓕 W (fun t ω => ux t (X t ω))
      (fun t ω => -(mfg_Hx fx gx (X t ω) (P.map (X t)) (vhat t (X t ω)) (ux t (X t ω))
        + sigx (X t ω) * (uxx t (X t ω) * Mo.sig (X t ω))))
      (fun t ω => uxx t (X t ω) * Mo.sig (X t ω)) 0 T C1 C2) ∧
    ∀ ω, ux T (X T ω) = hx (X T ω) (P.map (X T)) := by
  obtain ⟨⟨C1, C2, hY⟩, hYT, -⟩ := mfg_smp hB hW h𝓕 hT hu hr hX
  refine ⟨⟨C1, C2, itoProcess_congr_Icc hY hT.le (fun _ _ _ => rfl) (fun t ht ω => ?_)
    (fun _ _ _ => rfl)⟩, fun ω => ?_⟩
  · simp only [hm t ht]
  · rw [hYT ω, hm T ⟨hT.le, le_rfl⟩]

/-- BFY, (3.15), p. 14 [level (b)]: with `m(t) = P_{X(t)}`, `V(t) = v̂(t, X(t))` minimises
`H(X(t), P_{X(t)}, v, Y(t))` in `v`. -/
theorem eq_3_15 {Mo : BFY.Framework.fw_ScalarModel (Measure ℝ)} {m : ℝ → Measure ℝ}
    (hu : mfg_HJBSol Mo m T u ut ux uxx vhat) {X : ℝ → Ω → ℝ}
    (hm : ∀ t ∈ Set.Icc 0 T, m t = P.map (X t)) :
    ∀ t ∈ Set.Icc 0 T, ∀ ω w,
      mfg_lag Mo (X t ω) (P.map (X t)) (vhat t (X t ω)) (ux t (X t ω))
        ≤ mfg_lag Mo (X t ω) (P.map (X t)) w (ux t (X t ω)) := by
  intro t ht ω w
  rw [← hm t ht]
  exact hu.min t ht (X t ω) w

end BFY.MeanFieldGames
