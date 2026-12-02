/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYMeanFieldTypeControl.Variations

/-!
# The stochastic maximum principle for mean field type control (4.18)–(4.22), `n = 1`

Bensoussan, Frehse and Yam (2013), Section 4.3, pp. 21–23, at level (b), for a scalar state and
control, reusing the Chapter 3 derivation (`BFY.MeanFieldGames.mfg_smp`, Itô's formula from
`Monetarism`).

The HJB equation of the MFTC system (4.12) is the HJB equation (3.9) of a modified problem: the
running cost gets the nonlocal source `Φ(t, x) = ∫ ∂H/∂m(ξ, m(t), Du(ξ))(x) m(ξ, t) dξ` and the
terminal cost gets `Ψ(x) = ∫ ∂h/∂m(ξ, m(T))(x) m(ξ, T) dξ` (`mftc_model`, with time as the
"mean field" argument). So the book's derivation "as in Sect. 3.2" is literally the Chapter 3
theorem applied to the modified problem.

* **(4.12), the HJB part** (`mftc_lag`, `eq_4_12`): a solution of the HJB equation of the
  modified problem solves `−u_t − au_xx = H(x, m, u_x) + Φ(t, x)`,
  `u(x, T) = h(x, m(T)) + Ψ(x)`, with `v̂` minimising the original Lagrangian (4.13).
* **(4.19)–(4.20)** (`eq_4_19`, `eq_4_20`): `Y = u_x(t, X)`, `Z = u_xx(t, X)σ(X)`,
  `V = v̂(t, X)`: `−dY = (∂H/∂x(X, m, V, Y) + ∂ₓΦ(t, X) + σ_x(X)Z) dt − Z dw`,
  `Y(T) = h_x(X(T), m(T)) + Ψ'(X(T))`, and `V` minimises `H(X, m, ·, Y)`. The trace term enters
  **additively**: the printed "`× tr`" in (4.19) is a misprint for "`+ tr`".
* **The expectation form** (`eq_4_19_expect`): when the source is an expectation over the
  state, `Φ(t, x) = E[k(t, X(t), x)]` (with `k(t, ξ, x) = ∂H/∂m(ξ, P_{X(t)}, Du(ξ))(x)`), its
  `x`-derivative is `E[∂ₓk(t, X(t), x)]` (`var_integral_hasDerivAt`), and the extra drift term is
  `E[∂²H/∂x∂m(X(t), P_{X(t)}, V(t), Y(t))](X(t))`: the expectation in the first argument, then
  `x = X(t)` (the book's notational point, p. 22); here with `m(t) = P_{X(t)}`.
* **Example 4 (4.21)–(4.22)** (`eq_4_21`, `eq_4_22`): for `f(x, ∫φm, v)`, `g(x, ∫χm, v)`,
  `h(x, ∫ψm)` (the Chapter 3 model `mfg_ex2Model`), `Φ(t, x) = A(t)φ(x) + B(t)χ(x)` with
  `A = ∫ ∂f/∂η(ξ, ∫φm, v̂) m(dξ)`, `B = ∫ ∂g/∂η(ξ, ∫χm, v̂) u_x(ξ) m(dξ)`, and
  `−dY = (f_x + g_x Y + φ'(X)A + χ'(X)B + σ_x Z) dt − Z dw`,
  `Y(T) = h_x + ψ'(X(T)) ∫ ∂h/∂η m(T)(dξ)`. "`g(x, m, v) = f(x, ∫χm, v)`" in Example 4 is a
  misprint for `g(x, ∫χm, v)`; and the trace term is again additive.
* **Instance** (`mp_inst_hjbSol`, `mp_inst_smpReg`, `mp_inst_smp_bmPath`): Example 4 with
  `f = v²/2 + (sin x − cos²x)/2 − κ sin x + κ∫sin m`, `g = v + cos x`, `σ = 1`, `h = sin x`, the
  flow `m(t) = δ₀`: `Φ(t, x) = κ sin x`, `u = sin x`, `v̂ = −cos x`; on the Brownian motion
  `bmPath` the maximum principle returns `d cos X = −½ cos X dt − sin X dw` for every `κ`.

Departures: `n = d = 1`; the HJB–FP system is assumed to have a smooth solution (the regularity
`mfg_SMPReg` of Chapter 3), and `Φ`, `Ψ` are given with their `x`-derivatives; the passage from
the system (4.12) to `Φ` (the envelope property (4.10)) is the finite-state theorem
`BFY.FiniteStateMFG.eq_4_10`.
-/

namespace BFY.MeanFieldTypeControl

open MeasureTheory ProbabilityTheory
open Cochrane.Monetarism.TidyR7ItoProcess Cochrane.Monetarism.TidyR7BrownianQV
  Cochrane.Monetarism.TidyR7BrownianTools
  Cochrane.Monetarism.TidyR9ItoFormula Cochrane.Monetarism.TidyR9ItoFormulaVariants
open BFY.MeanFieldGames
open scoped NNReal

variable {Mf : Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- BFY, (4.12), p. 18 [level (b)]: the MFTC HJB equation as an HJB equation (3.9): the problem
with running cost `f(x, m(t), v) + Φ(t, x)`, terminal cost `h(x, m(T)) + Ψ(x)`, drift
`g(x, m(t), v)`, with time `t` as its mean field argument. -/
def mftc_model (Mo : BFY.Framework.fw_ScalarModel Mf) (m : ℝ → Mf) (T : ℝ)
    (Φ : ℝ → ℝ → ℝ) (Ψh : ℝ → ℝ) : BFY.Framework.fw_ScalarModel ℝ where
  g x t v := Mo.g x (m t) v
  sig := Mo.sig
  f x t v := Mo.f x (m t) v + Φ t x
  h x _ := Mo.h x (m T) + Ψh x

/-- The Lagrangian of the modified problem is the original one plus the source `Φ(t, x)`. -/
theorem mftc_lag (Mo : BFY.Framework.fw_ScalarModel Mf) (m : ℝ → Mf) (T : ℝ)
    (Φ : ℝ → ℝ → ℝ) (Ψh : ℝ → ℝ) (x t v q : ℝ) :
    mfg_lag (mftc_model Mo m T Φ Ψh) x t v q = mfg_lag Mo x (m t) v q + Φ t x := by
  simp only [mfg_lag, mftc_model]
  ring

variable {Mo : BFY.Framework.fw_ScalarModel Mf} {m : ℝ → Mf} {T : ℝ} {Φ Φx : ℝ → ℝ → ℝ}
  {Ψh Ψhx : ℝ → ℝ} {u ut ux uxx uxxx uxt vhat : ℝ → ℝ → ℝ} {fx gx : ℝ → Mf → ℝ → ℝ}
  {sigx : ℝ → ℝ} {hx : ℝ → Mf → ℝ} {P : Measure Ω} {𝓕 : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- BFY, (4.12)–(4.13), p. 18 [level (b)]: **the HJB equation of the MFTC system**. If `u`
solves the HJB equation of `mftc_model` then `v̂` minimises the original Lagrangian
`L(x, m(t), ·, u_x)` (4.13), `−u_t − au_xx = H(x, m(t), u_x) + Φ(t, x)` and
`u(x, T) = h(x, m(T)) + Ψ(x)`, with `Φ = ∫ ∂H/∂m m`, `Ψ = ∫ ∂h/∂m m(T)` the nonlocal terms. -/
theorem eq_4_12 (hu : mfg_HJBSol (mftc_model Mo m T Φ Ψh) (fun t => t) T u ut ux uxx vhat) :
    (∀ t ∈ Set.Icc 0 T, ∀ x w,
      mfg_lag Mo x (m t) (vhat t x) (ux t x) ≤ mfg_lag Mo x (m t) w (ux t x)) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x,
      -ut t x - mfg_a Mo.sig x * uxx t x = mfg_ham Mo x (m t) (ux t x) + Φ t x) ∧
    ∀ x, u T x = Mo.h x (m T) + Ψh x := by
  have hmin : ∀ t ∈ Set.Icc 0 T, ∀ x w,
      mfg_lag Mo x (m t) (vhat t x) (ux t x) ≤ mfg_lag Mo x (m t) w (ux t x) := by
    intro t ht x w
    have h := hu.min t ht x w
    rw [mftc_lag, mftc_lag] at h
    linarith
  refine ⟨hmin, fun t ht x => ?_, hu.terminal⟩
  have h := hu.hjb t ht x
  rw [eq_3_7 _ (hu.min t ht x), mftc_lag] at h
  rw [eq_3_7 _ (hmin t ht x)]
  exact h

/-- BFY, (4.19), pp. 21–22 [level (b)]: **the stochastic maximum principle for mean field type
control** (`n = 1`). Let `u` solve the HJB equation of the MFTC system (4.12) (source `Φ`,
terminal term `Ψ`, `eq_4_12`), with the regularity of §3.2 and `Φ`, `Ψ` differentiable in `x`,
and let `X` be the state under `v̂`. Then `Y = u_x(t, X)` is an Itô process with
`−dY = (∂H/∂x(X, m, V, Y) + ∂ₓΦ(t, X) + σ_x(X)Z) dt − Z dw`, `Z = u_xx(t, X)σ(X)`,
`Y(T) = h_x(X(T), m(T)) + Ψ'(X(T))`, and `V = v̂(t, X)` minimises `H(X, m, ·, Y)` (4.20). The
trace term `σ_x Z` is added (the printed "`× tr`" is a misprint for "`+ tr`"). -/
theorem eq_4_19 (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hT : 0 < T)
    (hu : mfg_HJBSol (mftc_model Mo m T Φ Ψh) (fun t => t) T u ut ux uxx vhat)
    (hr : mfg_SMPReg Mo T ut ux uxx uxxx uxt fx gx sigx hx)
    (hΦ : ∀ t x, HasDerivAt (Φ t) (Φx t x) x) (hΨ : ∀ x, HasDerivAt Ψh (Ψhx x) x)
    {X : ℝ → Ω → ℝ} (hX : mfg_IsState P 𝓕 W Mo m T (fun t ω => vhat t (X t ω)) X) :
    (∃ C1 C2, ItoProcess P 𝓕 W (fun t ω => ux t (X t ω))
      (fun t ω => -(mfg_Hx fx gx (X t ω) (m t) (vhat t (X t ω)) (ux t (X t ω))
        + Φx t (X t ω) + sigx (X t ω) * (uxx t (X t ω) * Mo.sig (X t ω))))
      (fun t ω => uxx t (X t ω) * Mo.sig (X t ω)) 0 T C1 C2) ∧
    (∀ ω, ux T (X T ω) = hx (X T ω) (m T) + Ψhx (X T ω)) ∧
    ∀ t ∈ Set.Icc 0 T, ∀ ω w, mfg_lag Mo (X t ω) (m t) (vhat t (X t ω)) (ux t (X t ω))
      ≤ mfg_lag Mo (X t ω) (m t) w (ux t (X t ω)) := by
  have hr' : mfg_SMPReg (mftc_model Mo m T Φ Ψh) T ut ux uxx uxxx uxt
      (fun x t v => fx x (m t) v + Φx t x) (fun x t v => gx x (m t) v) sigx
      (fun x _ => hx x (m T) + Ψhx x) :=
    { deriv_xxx := hr.deriv_xxx
      deriv_xt := hr.deriv_xt
      deriv_tx := hr.deriv_tx
      cont_xt := hr.cont_xt
      cont_xxx := hr.cont_xxx
      bdd_xt := hr.bdd_xt
      bdd_xxx := hr.bdd_xxx
      f_x := fun x t v => (hr.f_x x (m t) v).add (hΦ t x)
      g_x := fun x t v => hr.g_x x (m t) v
      sig_x := hr.sig_x
      h_x := fun x _ => (hr.h_x x (m T)).add (hΨ x) }
  have hX' : mfg_IsState P 𝓕 W (mftc_model Mo m T Φ Ψh) (fun t => t) T
      (fun t ω => vhat t (X t ω)) X := hX
  obtain ⟨⟨C1, C2, hY⟩, hYT, -⟩ := mfg_smp hB hW h𝓕 hT hu hr' hX'
  refine ⟨⟨C1, C2, itoProcess_of_coeff_eq hY (fun t ω => ?_) (fun t ω => rfl)⟩, hYT,
    fun t ht ω w => (eq_4_12 hu).1 t ht (X t ω) w⟩
  simp only [mfg_Hx, mftc_model]
  ring

/-- BFY, (4.20), p. 22 [level (b)]: `V(t) = v̂(t, X(t))` minimises `H(X(t), m(t), v, Y(t))` in
`v`, `H` the Hamiltonian (3.13) of the original problem. -/
theorem eq_4_20 (hu : mfg_HJBSol (mftc_model Mo m T Φ Ψh) (fun t => t) T u ut ux uxx vhat)
    {X : ℝ → Ω → ℝ} :
    ∀ t ∈ Set.Icc 0 T, ∀ ω w, mfg_lag Mo (X t ω) (m t) (vhat t (X t ω)) (ux t (X t ω))
      ≤ mfg_lag Mo (X t ω) (m t) w (ux t (X t ω)) :=
  fun t ht ω w => (eq_4_12 hu).1 t ht (X t ω) w

/-- BFY, (4.19), pp. 21–22 [level (b)]: **the expectation form of the extra term**, with
`m(t) = P_{X(t)}`. If `Φ(t, x) = E[k(t, X(t), x)]` for a kernel `k(t, ξ, x)`
(`= ∂H/∂m(ξ, P_{X(t)}, Du(ξ))(x)`) integrable in `ω`, differentiable in `x` with a bounded
measurable derivative `∂ₓk`, then the drift of `−dY` carries
`E[∂ₓk(t, X(t), x)]` at `x = X(t)`: the book's `E[∂²H/∂x∂m(X(t), P_{X(t)}, V(t), Y(t))](X(t))`. -/
theorem eq_4_19_expect {Mo : BFY.Framework.fw_ScalarModel (Measure ℝ)} {m : ℝ → Measure ℝ}
    {fx gx : ℝ → Measure ℝ → ℝ → ℝ} {hx : ℝ → Measure ℝ → ℝ} [IsProbabilityMeasure P]
    {k kx : ℝ → ℝ → ℝ → ℝ} {C : ℝ} {X : ℝ → Ω → ℝ}
    (hk : ∀ t x, Integrable (fun ω => k t (X t ω) x) P)
    (hkx : ∀ t x, AEStronglyMeasurable (fun ω => kx t (X t ω) x) P)
    (hkb : ∀ t ξ x, |kx t ξ x| ≤ C) (hkd : ∀ t ξ x, HasDerivAt (k t ξ) (kx t ξ x) x)
    (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hT : 0 < T)
    (hu : mfg_HJBSol (mftc_model Mo m T (fun t x => ∫ ω, k t (X t ω) x ∂P) Ψh) (fun t => t) T
      u ut ux uxx vhat)
    (hr : mfg_SMPReg Mo T ut ux uxx uxxx uxt fx gx sigx hx)
    (hΨ : ∀ x, HasDerivAt Ψh (Ψhx x) x)
    (hX : mfg_IsState P 𝓕 W Mo m T (fun t ω => vhat t (X t ω)) X)
    (hm : ∀ t ∈ Set.Icc 0 T, m t = P.map (X t)) :
    (∃ C1 C2, ItoProcess P 𝓕 W (fun t ω => ux t (X t ω))
      (fun t ω => -(mfg_Hx fx gx (X t ω) (P.map (X t)) (vhat t (X t ω)) (ux t (X t ω))
        + (∫ ω', kx t (X t ω') (X t ω) ∂P)
        + sigx (X t ω) * (uxx t (X t ω) * Mo.sig (X t ω))))
      (fun t ω => uxx t (X t ω) * Mo.sig (X t ω)) 0 T C1 C2) ∧
    ∀ ω, ux T (X T ω) = hx (X T ω) (P.map (X T)) + Ψhx (X T ω) := by
  have hΦ : ∀ t x, HasDerivAt (fun y => ∫ ω, k t (X t ω) y ∂P)
      (∫ ω, kx t (X t ω) x ∂P) x := fun t x =>
    var_integral_hasDerivAt (k := fun ω y => k t (X t ω) y) (kx := fun ω y => kx t (X t ω) y)
      (hk t) (hkx t) (fun ω y => hkb t _ y) (fun ω y => hkd t _ y) x
  obtain ⟨⟨C1, C2, hY⟩, hYT, -⟩ := eq_4_19 hB hW h𝓕 hT hu hr hΦ hΨ hX
  refine ⟨⟨C1, C2, itoProcess_congr_Icc hY hT.le (fun _ _ _ => rfl) (fun t ht ω => ?_)
    (fun _ _ _ => rfl)⟩, fun ω => ?_⟩
  · simp only [hm t ht]
  · rw [hYT ω, hm T ⟨hT.le, le_rfl⟩]

/-- BFY, Example 4, (4.21), pp. 22–23 [level (b)]: **the maximum principle for moment models**.
For `f(x, ∫φm, v)`, `g(x, ∫χm, v)`, `h(x, ∫ψm)` (`mfg_ex2Model`; the printed
"`g(x, m, v) = f(x, ∫χm, v)`" should read `g(x, ∫χm, v)`), the nonlocal terms are
`Φ(t, x) = A(t)φ(x) + B(t)χ(x)`, `A(t) = ∫ F_η(ξ, ∫φm(t), v̂) m(t)(dξ)`,
`B(t) = ∫ G_η(ξ, ∫χm(t), v̂) u_x(ξ) m(t)(dξ)`, `Ψ(x) = (∫ H_η(ξ, ∫ψm(T)) m(T)(dξ)) ψ(x)`; then
`−dY = (F_x + G_x Y + φ'(X)A + χ'(X)B + σ_x Z) dt − Z dw` and
`Y(T) = H_x(X(T), ∫ψm(T)) + ψ'(X(T)) ∫ H_η m(T)`. With `m(t) = P_{X(t)}` the integrals are the
expectations `E ∂f/∂η(X(t), Eφ(X(t)), V(t))`, `E[∂g/∂η Y(t)]`, `E ∂h/∂η(X(T), Eψ(X(T)))` of
(4.21), whose trace term is additive. -/
theorem eq_4_21 {F G Fx Gx Fη Gη : ℝ → ℝ → ℝ → ℝ} {Hh Hhx Hhη : ℝ → ℝ → ℝ}
    {sig φ χ ψ φ' χ' ψ' : ℝ → ℝ} {m : ℝ → Measure ℝ}
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hχ : ∀ x, HasDerivAt χ (χ' x) x)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hT : 0 < T)
    (hu : mfg_HJBSol (mftc_model (mfg_ex2Model F G Hh sig φ χ ψ) m T
      (fun t x => (∫ ξ, Fη ξ (∫ ζ, φ ζ ∂m t) (vhat t ξ) ∂m t) * φ x
        + (∫ ξ, Gη ξ (∫ ζ, χ ζ ∂m t) (vhat t ξ) * ux t ξ ∂m t) * χ x)
      (fun x => (∫ ξ, Hhη ξ (∫ ζ, ψ ζ ∂m T) ∂m T) * ψ x)) (fun t => t) T u ut ux uxx vhat)
    (hr : mfg_SMPReg (mfg_ex2Model F G Hh sig φ χ ψ) T ut ux uxx uxxx uxt
      (fun x μ v => Fx x (∫ ξ, φ ξ ∂μ) v) (fun x μ v => Gx x (∫ ξ, χ ξ ∂μ) v) sigx
      (fun x μ => Hhx x (∫ ξ, ψ ξ ∂μ)))
    {X : ℝ → Ω → ℝ}
    (hX : mfg_IsState P 𝓕 W (mfg_ex2Model F G Hh sig φ χ ψ) m T (fun t ω => vhat t (X t ω)) X) :
    (∃ C1 C2, ItoProcess P 𝓕 W (fun t ω => ux t (X t ω))
      (fun t ω => -(Fx (X t ω) (∫ ζ, φ ζ ∂m t) (vhat t (X t ω))
        + Gx (X t ω) (∫ ζ, χ ζ ∂m t) (vhat t (X t ω)) * ux t (X t ω)
        + φ' (X t ω) * ∫ ξ, Fη ξ (∫ ζ, φ ζ ∂m t) (vhat t ξ) ∂m t
        + χ' (X t ω) * ∫ ξ, Gη ξ (∫ ζ, χ ζ ∂m t) (vhat t ξ) * ux t ξ ∂m t
        + sigx (X t ω) * (uxx t (X t ω) * sig (X t ω))))
      (fun t ω => uxx t (X t ω) * sig (X t ω)) 0 T C1 C2) ∧
    ∀ ω, ux T (X T ω) = Hhx (X T ω) (∫ ζ, ψ ζ ∂m T)
      + ψ' (X T ω) * ∫ ξ, Hhη ξ (∫ ζ, ψ ζ ∂m T) ∂m T := by
  obtain ⟨⟨C1, C2, hY⟩, hYT, -⟩ := eq_4_19 hB hW h𝓕 hT hu hr
    (Φx := fun t x => (∫ ξ, Fη ξ (∫ ζ, φ ζ ∂m t) (vhat t ξ) ∂m t) * φ' x
        + (∫ ξ, Gη ξ (∫ ζ, χ ζ ∂m t) (vhat t ξ) * ux t ξ ∂m t) * χ' x)
    (Ψhx := fun x => (∫ ξ, Hhη ξ (∫ ζ, ψ ζ ∂m T) ∂m T) * ψ' x)
    (fun t x => ((hφ x).const_mul _).add ((hχ x).const_mul _))
    (fun x => (hψ x).const_mul _) hX
  refine ⟨⟨C1, C2, itoProcess_of_coeff_eq hY (fun t ω => ?_) (fun t ω => rfl)⟩,
    fun ω => ?_⟩
  · simp only [mfg_Hx, mfg_ex2Model]
    ring
  · rw [hYT ω]
    ring

/-- BFY, Example 4, (4.22), p. 23 [level (b)]: `V(t)` minimises
`f(X(t), ∫φm(t), v) + Y(t) g(X(t), ∫χm(t), v)` in `v`. -/
theorem eq_4_22 {F G : ℝ → ℝ → ℝ → ℝ} {Hh : ℝ → ℝ → ℝ} {sig φ χ ψ : ℝ → ℝ}
    {m : ℝ → Measure ℝ} {Φ : ℝ → ℝ → ℝ} {Ψh : ℝ → ℝ}
    (hu : mfg_HJBSol (mftc_model (mfg_ex2Model F G Hh sig φ χ ψ) m T Φ Ψh) (fun t => t) T
      u ut ux uxx vhat) {X : ℝ → Ω → ℝ} :
    ∀ t ∈ Set.Icc 0 T, ∀ ω w,
      F (X t ω) (∫ ζ, φ ζ ∂m t) (vhat t (X t ω))
        + ux t (X t ω) * G (X t ω) (∫ ζ, χ ζ ∂m t) (vhat t (X t ω))
      ≤ F (X t ω) (∫ ζ, φ ζ ∂m t) w + ux t (X t ω) * G (X t ω) (∫ ζ, χ ζ ∂m t) w :=
  fun t ht ω w => eq_4_20 (X := X) hu t ht ω w

/-! ## A solved instance -/

/-- The data of the instance: `f(x, η, v) = v²/2 + (sin x − cos²x)/2 − κ sin x + κη` with
`η = ∫ sin m`, `g(x, η, v) = v + cos x`, `σ = 1`, `h = sin x` (Example 4 with `φ = sin`,
`χ = ψ = 0`). -/
noncomputable def mp_instModel (κ : ℝ) : BFY.Framework.fw_ScalarModel (Measure ℝ) :=
  mfg_ex2Model (fun x η v => v ^ 2 / 2 + (Real.sin x - Real.cos x * Real.cos x) / 2
      - κ * Real.sin x + κ * η) (fun x _ v => v + Real.cos x) (fun x _ => Real.sin x)
    (fun _ => 1) Real.sin (fun _ => 0) (fun _ => 0)

/-- BFY, (4.12), p. 18 [level (b)] (instance; non-vacuity of `eq_4_12`, `eq_4_19`, `eq_4_21`):
with the flow `m(t) = δ₀` the Example 4 terms are `A = ∫ κ δ₀ = κ`, `B = 0`, so
`Φ(t, x) = κ sin x`, `Ψ = 0`, and `u(x, t) = sin x`, `v̂ = −cos x` solve the MFTC HJB equation
`−u_t − ½u_xx = H(x, δ₀, u_x) + κ sin x = ½ sin x`, `u(x, T) = sin x`. -/
theorem mp_inst_hjbSol (κ T : ℝ) :
    mfg_HJBSol (mftc_model (mp_instModel κ) (fun _ => Measure.dirac 0) T
      (fun _ x => κ * Real.sin x) (fun _ => 0)) (fun t => t) T (fun _ x => Real.sin x)
      (fun _ _ => 0) (fun _ x => Real.cos x) (fun _ x => -Real.sin x) mfg_cosV where
  deriv_t t x := hasDerivAt_const t (Real.sin x)
  deriv_x _ x := Real.hasDerivAt_sin x
  deriv_xx _ x := Real.hasDerivAt_cos x
  cont := Real.continuous_sin.comp continuous_snd
  cont_t := continuous_const
  cont_x := Real.continuous_cos.comp continuous_snd
  cont_xx := (Real.continuous_sin.comp continuous_snd).neg
  bdd_t := ⟨0, fun _ _ _ => by simp⟩
  bdd_x := ⟨1, fun _ _ x => Real.abs_cos_le_one x⟩
  bdd_xx := ⟨1, fun _ _ x => by rw [abs_neg]; exact Real.abs_sin_le_one x⟩
  min _ _ x w := by
    simp only [mfg_lag, mftc_model, mp_instModel, mfg_ex2Model, mfg_cosV]
    nlinarith [sq_nonneg (w + Real.cos x)]
  hjb t _ x := by
    have hmin : ∀ w, mfg_lag (mftc_model (mp_instModel κ) (fun _ => Measure.dirac 0) T
        (fun _ x => κ * Real.sin x) (fun _ => 0)) x t (-Real.cos x) (Real.cos x) ≤
        mfg_lag (mftc_model (mp_instModel κ) (fun _ => Measure.dirac 0) T
        (fun _ x => κ * Real.sin x) (fun _ => 0)) x t w (Real.cos x) := by
      intro w
      simp only [mfg_lag, mftc_model, mp_instModel, mfg_ex2Model]
      nlinarith [sq_nonneg (w + Real.cos x)]
    rw [eq_3_7 _ hmin]
    simp only [mfg_lag, mftc_model, mp_instModel, mfg_ex2Model, mfg_a, integral_dirac,
      Real.sin_zero]
    ring
  terminal x := by simp [mftc_model, mp_instModel, mfg_ex2Model]

/-- BFY, pp. 12–13 [level (b)] (instance): the regularity of §3.2 for the instance:
`u_xxx = −cos x`, `u_xt = 0`, `f_x = (cos x + 2 sin x cos x)/2 − κ cos x`, `g_x = −sin x`,
`σ_x = 0`, `h_x = cos x`. -/
theorem mp_inst_smpReg (κ T : ℝ) :
    mfg_SMPReg (mp_instModel κ) T (fun _ _ => 0) (fun _ x => Real.cos x)
      (fun _ x => -Real.sin x) (fun _ x => -Real.cos x) (fun _ _ => 0)
      (fun x _ _ => (Real.cos x + 2 * Real.sin x * Real.cos x) / 2 - κ * Real.cos x)
      (fun x _ _ => -Real.sin x) (fun _ => 0) (fun x _ => Real.cos x) where
  deriv_xxx _ x := (Real.hasDerivAt_sin x).neg
  deriv_xt t x := hasDerivAt_const t (Real.cos x)
  deriv_tx _ x := hasDerivAt_const x (0 : ℝ)
  cont_xt := continuous_const
  cont_xxx := (Real.continuous_cos.comp continuous_snd).neg
  bdd_xt := ⟨0, fun _ _ _ => by simp⟩
  bdd_xxx := ⟨1, fun _ _ x => by rw [abs_neg]; exact Real.abs_cos_le_one x⟩
  f_x x μ v := by
    have h := ((((Real.hasDerivAt_sin x).sub ((Real.hasDerivAt_cos x).mul
      (Real.hasDerivAt_cos x))).div_const 2).const_add (v ^ 2 / 2)).sub
      ((Real.hasDerivAt_sin x).const_mul κ)
    exact (h.add_const (κ * ∫ ξ, Real.sin ξ ∂μ)).congr_deriv (by ring)
  g_x x _ v := (Real.hasDerivAt_cos x).const_add v
  sig_x x := hasDerivAt_const x (1 : ℝ)
  h_x x _ := Real.hasDerivAt_sin x

/-- BFY, (4.19)–(4.21), pp. 21–23 [level (b)] (instance, on the constructed Brownian motion
`bmPath`): for every `κ`, with `X = x₀ + w` (the drift `v̂ + cos x` vanishes), the maximum
principle `eq_4_21` holds; the source term `κ cos X` from `∂ₓΦ` cancels the `−κ cos X` in `f_x`,
and the adjoint equation is `d cos X = −½ cos X dt − sin X dw`. -/
theorem mp_inst_smp_bmPath (κ x₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C1 C2, ItoProcess Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
      (bmFiltrationReal Cochrane.Monetarism.TidyR7BrownianExist.bmPath
        Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
      Cochrane.Monetarism.TidyR7BrownianExist.bmPath
      (fun t ω => Real.cos (mfg_cosX x₀ Cochrane.Monetarism.TidyR7BrownianExist.bmPath t ω))
      (fun t ω => -(Real.cos (mfg_cosX x₀ Cochrane.Monetarism.TidyR7BrownianExist.bmPath t ω)
        / 2))
      (fun t ω => -Real.sin (mfg_cosX x₀ Cochrane.Monetarism.TidyR7BrownianExist.bmPath t ω))
      0 T C1 C2 := by
  obtain ⟨hB, h𝓕, hc⟩ := mfg_bmPath_props
  have hW := Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath
  have hX := mfg_cos_state hB hW h𝓕 x₀ (fun _ => Measure.dirac (0 : ℝ)) T (ae_of_all _ (hc T))
  obtain ⟨⟨C1, C2, hY⟩, -⟩ := eq_4_21 (F := fun x η v => v ^ 2 / 2
      + (Real.sin x - Real.cos x * Real.cos x) / 2 - κ * Real.sin x + κ * η)
    (G := fun x _ v => v + Real.cos x) (Hh := fun x _ => Real.sin x)
    (Fx := fun x _ _ => (Real.cos x + 2 * Real.sin x * Real.cos x) / 2 - κ * Real.cos x)
    (Gx := fun x _ _ => -Real.sin x) (Hhx := fun x _ => Real.cos x)
    (Fη := fun _ _ _ => κ) (Gη := fun _ _ _ => 0) (Hhη := fun _ _ => 0)
    (sig := fun _ => 1) (sigx := fun _ => 0) (φ := Real.sin) (χ := fun _ => 0)
    (ψ := fun _ => 0) (φ' := Real.cos) (χ' := fun _ => 0) (ψ' := fun _ => 0)
    (m := fun _ => Measure.dirac 0) Real.hasDerivAt_sin (fun x => hasDerivAt_const x 0)
    (fun x => hasDerivAt_const x 0) hB hW h𝓕 hT (by
      convert mp_inst_hjbSol κ T using 2
      all_goals first
        | rfl
        | (funext t x; simp)
        | (funext x; simp))
    (mp_inst_smpReg κ T) hX
  refine ⟨C1, C2, itoProcess_of_coeff_eq hY (fun t ω => ?_) (fun t ω => ?_)⟩
  · simp only [integral_const, probReal_univ, smul_eq_mul, one_mul,
      zero_mul, mul_zero, add_zero]
    ring
  · simp only [mul_one]

end BFY.MeanFieldTypeControl
