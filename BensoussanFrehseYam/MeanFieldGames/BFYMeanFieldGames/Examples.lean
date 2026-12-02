/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYMeanFieldGames.MaximumPrinciple
import Monetarism.TidyR7MonetarismItoCex
import Monetarism.TidyR7BrownianExist

/-!
# Example 2 (3.16)–(3.18) and a solved scalar example

Bensoussan, Frehse and Yam (2013), Section 3.2, p. 14 (Example 2), and non-vacuity instances for
Sections 3.1–3.2.

* **Example 2** (3.16): mean field dependence through moments, `f(x, m, v) = f(x, ∫φm, v)`,
  `g(x, m, v) = g(x, ∫χm, v)`, `h(x, m) = h(x, ∫ψm)` (`mfg_ex2Model`, `n = 1`, moments of a
  law). The **first variation** in `m ∈ L¹` of `m ↦ F(∫φm)` in the direction `m̃` is
  `DF(∫φm)(∫φm̃)` (`eq_3_16`, level (a), on any measure space with vector-valued `φ`).
  The stochastic maximum principle (3.17)–(3.18) with `E φ(X(t))` in place of `∫φ m(t)`
  (`eq_3_17`, `eq_3_18`, level (b), `n = 1`).
* **A solved example** (level (b)): `g(x, v) = v + cos x`, `σ = 1`,
  `f(x, v) = v²/2 + (sin x − cos²x)/2`, `h(x) = sin x` (`mfg_cosModel`). The HJB equation (3.9)
  has the solution `u(t, x) = sin x` with the feedback `v̂(t, x) = −cos x` (`mfg_cos_min`,
  `mfg_cos_hjbSol`, with the regularity of §3.2, `mfg_cos_smpReg`); the Hamiltonian is
  `H(x, q) = −q²/2 + q cos x + (sin x − cos²x)/2` and Danskin's formula gives
  `D_qH = −q + cos x = G` (`mfg_cos_ham`, `mfg_cos_ham_deriv`). Under `v̂` the drift vanishes and
  the optimal state is `X(t) = x₀ + w(t)` (`mfg_cos_state`). On the Brownian motion `bmPath` of
  `Monetarism`: the verification theorem gives `J(v̂) = sin x₀ ≤ J(V)` for every admissible
  control (`mfg_cos_verification_bmPath`); with `m(t)` the law of `X(t)` this is a mean field game
  equilibrium (`mfg_cos_equilibrium_bmPath`, (3.11)); and the maximum principle returns Itô's
  formula `d cos X = −½ cos X dt − sin X dw` (`mfg_cos_smp_bmPath`), also in the form of
  Example 2 (`mfg_cos_ex2_bmPath`).
-/

namespace BFY.MeanFieldGames

open MeasureTheory ProbabilityTheory
open Cochrane.Monetarism.TidyR7ItoProcess Cochrane.Monetarism.TidyR7BrownianQV
  Cochrane.Monetarism.TidyR7BrownianTools Cochrane.Monetarism.TidyR9ItoFormula
  Cochrane.Monetarism.TidyR9ItoFormulaVariants
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ## Example 2 -/

/-- BFY, (3.16), p. 14 [level (b)]: Example 2 for `n = 1`: the data depend on the law `m` only
through the moments `∫φ dm`, `∫χ dm`, `∫ψ dm`: `f(x, m, v) = F(x, ∫φ dm, v)`,
`g(x, m, v) = G(x, ∫χ dm, v)`, `h(x, m) = H(x, ∫ψ dm)`. -/
noncomputable def mfg_ex2Model (F G : ℝ → ℝ → ℝ → ℝ) (Hh : ℝ → ℝ → ℝ) (sig φ χ ψ : ℝ → ℝ) :
    BFY.Framework.fw_ScalarModel (Measure ℝ) where
  g x μ v := G x (∫ ξ, χ ξ ∂μ) v
  sig := sig
  f x μ v := F x (∫ ξ, φ ξ ∂μ) v
  h x μ := Hh x (∫ ξ, ψ ξ ∂μ)

/-- BFY, (3.16), p. 14 [level (a)]: **the first variation of a moment functional**: for densities
`m, m̃` on a measure space with `mφ`, `m̃φ` integrable (`φ` vector valued, as `φ : ℝⁿ → ℝⁿ` in the
book) and `F` differentiable at `∫φm`, the Gâteaux derivative of `m ↦ F(∫φm)` in the direction
`m̃` is `DF(∫φm)(∫φm̃)`. Applied to `F = f(x, ·, v)` it is the `m`-derivative of the data (3.16). -/
theorem eq_3_16 {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {φ : α → E} {m mt : α → ℝ}
    (hm : Integrable (fun ξ => m ξ • φ ξ) μ) (hmt : Integrable (fun ξ => mt ξ • φ ξ) μ)
    {F : E → ℝ} {F' : E →L[ℝ] ℝ} (hF : HasFDerivAt F F' (∫ ξ, m ξ • φ ξ ∂μ)) :
    HasDerivAt (fun θ : ℝ => F (∫ ξ, (m ξ + θ * mt ξ) • φ ξ ∂μ)) (F' (∫ ξ, mt ξ • φ ξ ∂μ)) 0 := by
  set c := ∫ ξ, m ξ • φ ξ ∂μ
  set d := ∫ ξ, mt ξ • φ ξ ∂μ
  have e : (fun θ : ℝ => F (∫ ξ, (m ξ + θ * mt ξ) • φ ξ ∂μ)) = fun θ => F (c + θ • d) := by
    funext θ
    have h1 : (fun ξ => (m ξ + θ * mt ξ) • φ ξ) = fun ξ => m ξ • φ ξ + θ • (mt ξ • φ ξ) := by
      funext ξ
      rw [add_smul, mul_smul]
    have h2 : Integrable (fun ξ => θ • (mt ξ • φ ξ)) μ := hmt.smul θ
    rw [h1, integral_add hm h2, integral_smul]
  have hl : HasDerivAt (fun θ : ℝ => c + θ • d) d 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add c
    simp only [one_smul] at h
    exact h
  have hF0 : HasFDerivAt F F' (c + (0 : ℝ) • d) := by
    rw [zero_smul, add_zero]
    exact hF
  rw [e]
  exact hF0.comp_hasDerivAt (0 : ℝ) hl

/-- The moment of the law of `X(t)` is an expectation: `∫ψ dP_{X(t)} = E ψ(X(t))`. -/
theorem mfg_moment_eq {P : Measure Ω} {X : ℝ → Ω → ℝ} {t : ℝ} (hX : Measurable (X t))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) : ∫ ξ, ψ ξ ∂(P.map (X t)) = ∫ ω, ψ (X t ω) ∂P :=
  integral_map hX.aemeasurable hψ.aestronglyMeasurable

variable {P : Measure Ω} {𝓕 : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- BFY, (3.17), p. 14 [level (b)]: **the stochastic maximum principle for Example 2** (`n = 1`,
`φ, χ, ψ` continuous): with `m(t) = P_{X(t)}`, `Y = u_x(t, X)`, `Z = u_xx(t, X)σ(X)`,
`V = v̂(t, X)`: `dX = G(X, Eχ(X(t)), V) dt + σ(X) dw` and
`−dY = (F_x(X, Eφ(X(t)), V) + G_x(X, Eχ(X(t)), V) Y + σ_x(X) Z) dt − Z dw`,
`Y(T) = H_x(X(T), Eψ(X(T)))`. -/
theorem eq_3_17 {F G Fx Gx : ℝ → ℝ → ℝ → ℝ} {Hh Hhx : ℝ → ℝ → ℝ} {sig sigx φ χ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hχ : Continuous χ) (hψ : Continuous ψ) {m : ℝ → Measure ℝ} {T : ℝ}
    {u ut ux uxx uxxx uxt vhat : ℝ → ℝ → ℝ}
    (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t)) (h𝓕 : BMFiltration P W 𝓕)
    (hT : 0 < T) (hu : mfg_HJBSol (mfg_ex2Model F G Hh sig φ χ ψ) m T u ut ux uxx vhat)
    (hr : mfg_SMPReg (mfg_ex2Model F G Hh sig φ χ ψ) T ut ux uxx uxxx uxt
      (fun x μ v => Fx x (∫ ξ, φ ξ ∂μ) v) (fun x μ v => Gx x (∫ ξ, χ ξ ∂μ) v) sigx
      (fun x μ => Hhx x (∫ ξ, ψ ξ ∂μ)))
    {X : ℝ → Ω → ℝ}
    (hX : mfg_IsState P 𝓕 W (mfg_ex2Model F G Hh sig φ χ ψ) m T (fun t ω => vhat t (X t ω)) X)
    (hm : ∀ t ∈ Set.Icc 0 T, m t = P.map (X t)) :
    (∃ Ca CH, ItoProcess P 𝓕 W X (fun t ω => G (X t ω) (∫ ω', χ (X t ω') ∂P) (vhat t (X t ω)))
      (fun t ω => sig (X t ω)) 0 T Ca CH) ∧
    (∃ C1 C2, ItoProcess P 𝓕 W (fun t ω => ux t (X t ω))
      (fun t ω => -(Fx (X t ω) (∫ ω', φ (X t ω') ∂P) (vhat t (X t ω))
        + Gx (X t ω) (∫ ω', χ (X t ω') ∂P) (vhat t (X t ω)) * ux t (X t ω)
        + sigx (X t ω) * (uxx t (X t ω) * sig (X t ω))))
      (fun t ω => uxx t (X t ω) * sig (X t ω)) 0 T C1 C2) ∧
    ∀ ω, ux T (X T ω) = Hhx (X T ω) (∫ ω', ψ (X T ω') ∂P) := by
  have hXm : ∀ t ∈ Set.Icc 0 T, Measurable (X t) := by
    obtain ⟨⟨Ca, CH, hXI⟩, -⟩ := hX
    exact fun t ht => ((hXI.adapted t ht).mono (𝓕.le t)).measurable
  obtain ⟨⟨Ca, CH, hXI⟩, -⟩ := eq_3_12 hT.le hX hm
  obtain ⟨⟨C1, C2, hY⟩, hYT⟩ := eq_3_14 hB hW h𝓕 hT hu hr hX hm
  refine ⟨⟨Ca, CH, itoProcess_congr_Icc hXI hT.le (fun _ _ _ => rfl) (fun t ht ω => ?_)
    (fun _ _ _ => rfl)⟩, ⟨C1, C2, itoProcess_congr_Icc hY hT.le (fun _ _ _ => rfl)
    (fun t ht ω => ?_) (fun _ _ _ => rfl)⟩, fun ω => ?_⟩
  · simp only [mfg_ex2Model, mfg_moment_eq (hXm t ht) hχ]
  · simp only [mfg_Hx, mfg_ex2Model, mfg_moment_eq (hXm t ht) hφ, mfg_moment_eq (hXm t ht) hχ]
    ring
  · rw [hYT ω, mfg_moment_eq (hXm T ⟨hT.le, le_rfl⟩) hψ]

/-- BFY, (3.18), p. 14 [level (b)]: for Example 2 with `m(t) = P_{X(t)}`, `V(t) = v̂(t, X(t))`
minimises `F(X(t), Eφ(X(t)), v) + Y(t) G(X(t), Eχ(X(t)), v)` in `v` (`φ, χ` continuous). -/
theorem eq_3_18 {F G : ℝ → ℝ → ℝ → ℝ} {Hh : ℝ → ℝ → ℝ} {sig φ χ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hχ : Continuous χ) {m : ℝ → Measure ℝ} {T : ℝ}
    {u ut ux uxx vhat : ℝ → ℝ → ℝ}
    (hu : mfg_HJBSol (mfg_ex2Model F G Hh sig φ χ ψ) m T u ut ux uxx vhat) {X : ℝ → Ω → ℝ}
    (hXm : ∀ t ∈ Set.Icc 0 T, Measurable (X t)) (hm : ∀ t ∈ Set.Icc 0 T, m t = P.map (X t)) :
    ∀ t ∈ Set.Icc 0 T, ∀ ω w,
      F (X t ω) (∫ ω', φ (X t ω') ∂P) (vhat t (X t ω))
          + ux t (X t ω) * G (X t ω) (∫ ω', χ (X t ω') ∂P) (vhat t (X t ω))
        ≤ F (X t ω) (∫ ω', φ (X t ω') ∂P) w
          + ux t (X t ω) * G (X t ω) (∫ ω', χ (X t ω') ∂P) w := by
  intro t ht ω w
  have h := eq_3_15 hu hm t ht ω w
  simp only [mfg_lag, mfg_ex2Model, mfg_moment_eq (hXm t ht) hφ,
    mfg_moment_eq (hXm t ht) hχ] at h
  exact h

/-! ## A solved scalar example -/

/-- The example model: `g(x, m, v) = v + cos x`, `σ = 1`, `f(x, m, v) = v²/2 + (sin x − cos²x)/2`,
`h(x, m) = sin x` (no mean field dependence). -/
noncomputable def mfg_cosModel (Mf : Type*) : BFY.Framework.fw_ScalarModel Mf where
  g x _ v := v + Real.cos x
  sig _ := 1
  f x _ v := v ^ 2 / 2 + (Real.sin x - Real.cos x * Real.cos x) / 2
  h x _ := Real.sin x

/-- The optimal feedback of the example, `v̂(t, x) = −cos x`. -/
noncomputable def mfg_cosV (_t x : ℝ) : ℝ := -Real.cos x

/-- The optimal state of the example, `X(t) = x₀ + w(t)`. -/
def mfg_cosX (x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ := x₀ + bmReal W t ω

/-- BFY, (3.6)–(3.7), pp. 11–12 [level (b)] (example): `v = −q` minimises
`L(x, m, v, q) = v²/2 + (sin x − cos²x)/2 + q(v + cos x)`. -/
theorem mfg_cos_min {Mf : Type*} (x : ℝ) (μ : Mf) (q w : ℝ) :
    mfg_lag (mfg_cosModel Mf) x μ (-q) q ≤ mfg_lag (mfg_cosModel Mf) x μ w q := by
  simp only [mfg_lag, mfg_cosModel]
  nlinarith [sq_nonneg (w + q)]

/-- BFY, (3.6), p. 11 [level (b)] (example): the Hamiltonian
`H(x, m, q) = −q²/2 + q cos x + (sin x − cos²x)/2`. -/
theorem mfg_cos_ham {Mf : Type*} (x : ℝ) (μ : Mf) (q : ℝ) :
    mfg_ham (mfg_cosModel Mf) x μ q
      = -(q ^ 2 / 2) + q * Real.cos x + (Real.sin x - Real.cos x * Real.cos x) / 2 := by
  rw [eq_3_7 _ (mfg_cos_min x μ q)]
  simp only [mfg_lag, mfg_cosModel]
  ring

/-- BFY, (3.8), p. 12 [level (b)] (example): Danskin's formula `eq_3_8` gives
`D_qH(x, m, q) = −q + cos x = g(x, m, v̂(q))`. -/
theorem mfg_cos_ham_deriv {Mf : Type*} (x : ℝ) (μ : Mf) (q : ℝ) :
    HasDerivAt (fun q' => mfg_ham (mfg_cosModel Mf) x μ q') (-q + Real.cos x) q :=
  eq_3_8 (mfg_cosModel Mf) (vhat := fun q' => -q') (fun q' w => mfg_cos_min x μ q' w)
    (hasDerivAt_neg q) (by simpa [mfg_cosModel] using (hasDerivAt_pow 2 (-q)).div_const 2)
    (by simpa [mfg_cosModel] using (hasDerivAt_id (-q)).add_const (Real.cos x))

/-- BFY, (3.9), p. 12 [level (b)] (non-vacuity of `mfg_HJBSol`): `u(t, x) = sin x` solves the
HJB equation of the example against any flow `m`, with `v̂(t, x) = −cos x`:
`−∂u/∂t − ½u_xx = ½ sin x = H(x, m, cos x)`, `u(x, T) = sin x = h(x)`. -/
theorem mfg_cos_hjbSol {Mf : Type*} (m : ℝ → Mf) (T : ℝ) :
    mfg_HJBSol (mfg_cosModel Mf) m T (fun _ x => Real.sin x) (fun _ _ => 0)
      (fun _ x => Real.cos x) (fun _ x => -Real.sin x) mfg_cosV where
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
  min _ _ x w := mfg_cos_min x _ (Real.cos x) w
  hjb t _ x := by
    rw [mfg_cos_ham]
    simp only [mfg_a, mfg_cosModel]
    ring
  terminal _ := rfl

/-- BFY, pp. 12–13 [level (b)] (non-vacuity of `mfg_SMPReg`): the example has the regularity of
§3.2: `u_xxx = −cos x`, `u_xt = 0`, `f_x = (cos x + 2 sin x cos x)/2`, `g_x = −sin x`,
`σ_x = 0`, `h_x = cos x`. -/
theorem mfg_cos_smpReg {Mf : Type*} (T : ℝ) :
    mfg_SMPReg (mfg_cosModel Mf) T (fun _ _ => 0) (fun _ x => Real.cos x)
      (fun _ x => -Real.sin x) (fun _ x => -Real.cos x) (fun _ _ => 0)
      (fun x _ _ => (Real.cos x + 2 * Real.sin x * Real.cos x) / 2)
      (fun x _ _ => -Real.sin x) (fun _ => 0) (fun x _ => Real.cos x) where
  deriv_xxx _ x := (Real.hasDerivAt_sin x).neg
  deriv_xt t x := hasDerivAt_const t (Real.cos x)
  deriv_tx _ x := hasDerivAt_const x (0 : ℝ)
  cont_xt := continuous_const
  cont_xxx := (Real.continuous_cos.comp continuous_snd).neg
  bdd_xt := ⟨0, fun _ _ _ => by simp⟩
  bdd_xxx := ⟨1, fun _ _ x => by rw [abs_neg]; exact Real.abs_cos_le_one x⟩
  f_x x _ v := by
    have h := (((Real.hasDerivAt_sin x).sub ((Real.hasDerivAt_cos x).mul
      (Real.hasDerivAt_cos x))).div_const 2).const_add (v ^ 2 / 2)
    exact h.congr_deriv (by ring)
  g_x x _ v := by
    have h := (Real.hasDerivAt_cos x).const_add v
    exact h
  sig_x x := hasDerivAt_const x (1 : ℝ)
  h_x x _ := Real.hasDerivAt_sin x

/-- BFY, (2.7) and (3.12), pp. 8, 13 [level (b)] (example): under `v̂ = −cos x` the drift
`v̂ + cos x` vanishes, so `X(t) = x₀ + w(t)` is the optimal state (given a.s. continuous Brownian
paths). -/
theorem mfg_cos_state {Mf : Type*} (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (x₀ : ℝ) (m : ℝ → Mf) (T : ℝ)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t => bmReal W t ω) (Set.Icc 0 T)) :
    mfg_IsState P 𝓕 W (mfg_cosModel Mf) m T (fun t ω => mfg_cosV t (mfg_cosX x₀ W t ω))
      (mfg_cosX x₀ W) := by
  refine ⟨⟨0, 1, itoProcess_of_coeff_eq
    (Cochrane.Monetarism.TidyR7MonetarismItoCex.itoProcess_affine (X := mfg_cosX x₀ W) hB hW
      h𝓕 le_rfl x₀ 1 (C := 1) (by simp) ?_ rfl)
    (fun t ω => ?_) (fun _ _ => rfl)⟩, ?_⟩
  · funext t ω
    simp [mfg_cosX]
  · simp [mfg_cosModel, mfg_cosV]
  · filter_upwards [hc] with ω hω
    exact continuousOn_const.add hω

/-- The constructed Brownian motion `bmPath` with its natural filtration. -/
theorem mfg_bmPath_props :
    IsPreBrownianReal Cochrane.Monetarism.TidyR7BrownianExist.bmPath
      Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq ∧
    BMFiltration Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
      Cochrane.Monetarism.TidyR7BrownianExist.bmPath
      (bmFiltrationReal Cochrane.Monetarism.TidyR7BrownianExist.bmPath
        Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath) ∧
    ∀ (T : ℝ) ω, ContinuousOn
      (fun t => bmReal Cochrane.Monetarism.TidyR7BrownianExist.bmPath t ω) (Set.Icc 0 T) :=
  ⟨Cochrane.Monetarism.TidyR7BrownianExist.isPreBrownianReal_bmPath,
    bmFiltrationReal_isBM Cochrane.Monetarism.TidyR7BrownianExist.isPreBrownianReal_bmPath
      Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath,
    fun _ ω => ((Cochrane.Monetarism.TidyR7BrownianExist.continuous_bmPath ω).comp
      continuous_real_toNNReal).continuousOn⟩

/-- BFY, (3.10), p. 12 [level (b)] (non-vacuity of the verification theorem, on the constructed
Brownian motion `bmPath`): in the example started at `x₀`, the feedback `v̂ = −cos x` costs
`J(v̂) = u(x₀, 0) = sin x₀`, and every admissible control process costs at least `sin x₀`. -/
theorem mfg_cos_verification_bmPath {Mf : Type*} (x₀ : ℝ) {T : ℝ} (hT : 0 < T)
    (m : ℝ → Mf) :
    mfg_cost Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq (mfg_cosModel Mf) m T
        (fun t ω => mfg_cosV t (mfg_cosX x₀ Cochrane.Monetarism.TidyR7BrownianExist.bmPath t ω))
        (mfg_cosX x₀ Cochrane.Monetarism.TidyR7BrownianExist.bmPath) = Real.sin x₀ ∧
    ∀ V X, mfg_IsState Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
        (bmFiltrationReal Cochrane.Monetarism.TidyR7BrownianExist.bmPath
          Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
        Cochrane.Monetarism.TidyR7BrownianExist.bmPath (mfg_cosModel Mf) m T V X →
      X 0 = (fun _ => x₀) →
      Integrable (mfg_pathCost (mfg_cosModel Mf) m T V X)
        Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq →
      (∀ᵐ ω ∂Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq,
        IntervalIntegrable (fun t => (mfg_cosModel Mf).f (X t ω) (m t) (V t ω)) volume 0 T) →
      Real.sin x₀ ≤ mfg_cost Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
        (mfg_cosModel Mf) m T V X := by
  obtain ⟨hB, h𝓕, hc⟩ := mfg_bmPath_props
  have : IsProbabilityMeasure Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq :=
    hB.isGaussianProcess.isProbabilityMeasure
  have hW := Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath
  have hu := mfg_cos_hjbSol m T
  refine ⟨?_, fun V X hX hX0 hint hf => ?_⟩
  · rw [mfg_verification_eq hB hW h𝓕 hT hu
      (mfg_cos_state hB hW h𝓕 x₀ m T (ae_of_all _ (hc T)))]
    simp [mfg_cosX, bmReal, Cochrane.Monetarism.TidyR7BrownianExist.bmPath_zero]
  · have h := mfg_verification_le hB hW h𝓕 hT hu hX hint hf
    simp only [hX0] at h
    simpa using h

/-- BFY, (3.11), p. 12 [level (b)] (non-vacuity of `eq_3_11`, on `bmPath`): in the example with
the flow `m(t) = P_{X(t)}` of laws of `X(t) = x₀ + w(t)`, the pair `(v̂, m)` is a mean field game
equilibrium. -/
theorem mfg_cos_equilibrium_bmPath (x₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    mfg_IsEquilibrium Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
      (bmFiltrationReal Cochrane.Monetarism.TidyR7BrownianExist.bmPath
        Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
      Cochrane.Monetarism.TidyR7BrownianExist.bmPath (mfg_cosModel (Measure ℝ)) T (fun _ => x₀)
      mfg_cosV (fun t => Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq.map
        (mfg_cosX x₀ Cochrane.Monetarism.TidyR7BrownianExist.bmPath t))
      (mfg_cosX x₀ Cochrane.Monetarism.TidyR7BrownianExist.bmPath) := by
  obtain ⟨hB, h𝓕, hc⟩ := mfg_bmPath_props
  have hW := Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath
  refine (eq_3_11 hB hW h𝓕 hT (mfg_cos_hjbSol _ T)
    (mfg_cos_state hB hW h𝓕 x₀ _ T (ae_of_all _ (hc T))) (ae_of_all _ fun ω => ?_)
    fun _ _ => rfl).1
  simp [mfg_cosX, bmReal, Cochrane.Monetarism.TidyR7BrownianExist.bmPath_zero]

/-- BFY, (3.12)–(3.15), pp. 13–14 [level (b)] (non-vacuity of `mfg_smp`, on `bmPath`): in the
example, `Y = u_x(X) = cos X`, `Z = u_xx(X)σ = −sin X`, `∂H/∂x(X, v̂, Y) = ½cos X`, so the
adjoint equation is `d cos X = −½ cos X dt − sin X dw`: Itô's formula for `cos(x₀ + w)`. -/
theorem mfg_cos_smp_bmPath (x₀ : ℝ) {T : ℝ} (hT : 0 < T) {Mf : Type*} (m : ℝ → Mf) :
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
  obtain ⟨⟨C1, C2, hY⟩, -, -⟩ := mfg_smp hB hW h𝓕 hT (mfg_cos_hjbSol m T) (mfg_cos_smpReg T)
    (mfg_cos_state hB hW h𝓕 x₀ m T (ae_of_all _ (hc T)))
  refine ⟨C1, C2, itoProcess_of_coeff_eq hY (fun t ω => ?_) (fun t ω => ?_)⟩
  · simp only [mfg_Hx, mfg_cosModel]
    ring
  · simp only [mfg_cosModel, mul_one]

/-- BFY, (3.16)–(3.17), p. 14 [level (b)] (non-vacuity of `eq_3_17`): the example is an
Example 2 model (with moments that do not enter), so on `bmPath`, with `m(t) = P_{X(t)}`,
`eq_3_17` applies. -/
theorem mfg_cos_ex2_bmPath (x₀ : ℝ) {T : ℝ} (hT : 0 < T) :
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
  obtain ⟨-, ⟨C1, C2, hY⟩, -⟩ := eq_3_17 (F := fun x _ v => v ^ 2 / 2
      + (Real.sin x - Real.cos x * Real.cos x) / 2) (G := fun x _ v => v + Real.cos x)
    (Fx := fun x _ _ => (Real.cos x + 2 * Real.sin x * Real.cos x) / 2)
    (Gx := fun x _ _ => -Real.sin x) (Hh := fun x _ => Real.sin x) (Hhx := fun x _ => Real.cos x)
    (sig := fun _ => 1) (sigx := fun _ => 0) (φ := fun _ => 0) (χ := fun _ => 0)
    (ψ := fun _ => 0) continuous_const continuous_const continuous_const
    hB hW h𝓕 hT (mfg_cos_hjbSol _ T) (mfg_cos_smpReg T)
    (mfg_cos_state hB hW h𝓕 x₀ _ T (ae_of_all _ (hc T))) (fun _ _ => rfl)
  refine ⟨C1, C2, itoProcess_of_coeff_eq hY (fun t ω => ?_) (fun t ω => ?_)⟩
  · ring
  · simp only [mul_one]

end BFY.MeanFieldGames
