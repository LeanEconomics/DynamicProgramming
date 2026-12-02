import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import BFYFiniteStateMFG.Model
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import BFYFramework.Diffusion
import BFYFiniteStateMFG.MeanFieldTypeControl
import Monetarism.TidyR9ItoFormulaVariants
import Monetarism.TidyR7MonetarismItoCex
import Monetarism.TidyR7BrownianExist
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The operators `A`, `A*` and their duality (3.1)–(3.4)

Bensoussan, Frehse and Yam (2013), Section 3.1, p. 11, for a scalar state (`n = 1`), at
level (b), and in the finite-state setting at level (a).

* `a(x) = ½σ(x)²` (3.1) (`mfg_a`), `Aφ = −aφ''` (3.2) (`mfg_A`), `A*φ = −(aφ)''` (3.3)
  (`mfg_Astar`), the generator `𝓛φ = −Aφ + bφ'` of the diffusion with drift `b` and its formal
  adjoint `𝓛*m = −A*m − (bm)'` (`mfg_gen`, `mfg_genStar`): the Fokker–Planck equation (3.4)
  reads `∂m/∂t = 𝓛*m`.
* **`A*` is the dual of `A`** (`eq_3_3`): `∫(Aφ)m = ∫φ(A*m)` for `φ ∈ C²` with compact support
  and `am ∈ C²`, by two integrations by parts on `ℝ` (`mfg_ibp`, from Mathlib's
  `integral_mul_deriv_eq_deriv_mul_of_integrable`). The first-order term:
  `∫ bφ' m = −∫ φ (bm)'` (`mfg_drift_duality`, the `div(gm)` term of (3.4)). Together:
  `∫(𝓛φ)m = ∫φ(𝓛*m)` (`eq_3_4`), the duality that makes (3.4) the equation of the law
  (`m` tested against `φ`).
* Non-vacuity: a smooth bump `φ` against the Gaussian `m(x) = e^{−x²/2}`
  (`mfg_duality_bump_gauss`).
* **Finite-state form** (level (a)): for a generator `Q`, `⟨m, Qφ⟩ = ⟨mQ, φ⟩`: the dual of the
  generator is the transpose (`mfg_fsm_duality`, `mfg_fsm_gen_duality`, for the controlled
  generator `BFY.FiniteStateMFG.fsm_gen`).

Departure: the book states the duality implicitly in `ℝⁿ`; the `n`-dimensional version needs the
divergence theorem on `ℝⁿ` for compactly supported fields and is not formalised here.
-/

namespace BFY.MeanFieldGames

open MeasureTheory

/-- BFY, (3.1), p. 11 [level (b)]: for `n = 1`, `a(x) = ½σ(x)σ*(x) = σ(x)²/2`. -/
noncomputable def mfg_a (sig : ℝ → ℝ) (x : ℝ) : ℝ := sig x ^ 2 / 2

/-- BFY, (3.2), p. 11 [level (b)]: for `n = 1`, `Aφ(x) = −tr a(x)D²φ(x) = −a(x)φ''(x)`. -/
noncomputable def mfg_A (a φ : ℝ → ℝ) (x : ℝ) : ℝ := -(a x * deriv (deriv φ) x)

/-- BFY, (3.3), p. 11 [level (b)]: for `n = 1`, `A*φ(x) = −(aφ)''(x)`. -/
noncomputable def mfg_Astar (a φ : ℝ → ℝ) (x : ℝ) : ℝ := -deriv (deriv fun y => a y * φ y) x

/-- The generator of the scalar diffusion with drift `b` and `a = σ²/2`:
`𝓛φ = −Aφ + bφ' = aφ'' + bφ'`. -/
noncomputable def mfg_gen (a b φ : ℝ → ℝ) (x : ℝ) : ℝ := -mfg_A a φ x + b x * deriv φ x

/-- BFY, (3.4), p. 11 [level (b)]: the Fokker–Planck operator, the formal adjoint of `𝓛`:
`𝓛*m = −A*m − (bm)'`, so that (3.4) reads `∂m/∂t = 𝓛*m`, i.e.
`∂m/∂t + A*m + div(bm) = 0`. -/
noncomputable def mfg_genStar (a b m : ℝ → ℝ) (x : ℝ) : ℝ :=
  -mfg_Astar a m x - deriv (fun y => b y * m y) x

/-- `C²` gives a `C¹` derivative. -/
theorem mfg_contDiff_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv (n := 1).1 (by simpa [one_add_one_eq_two] using hf)).2.2

/-- **Integration by parts on `ℝ`** with a compactly supported factor: for `u, v ∈ C¹` with `v`
compactly supported, `∫ u v' = −∫ u' v`. -/
theorem mfg_ibp {u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) : ∫ x, u x * deriv v x = -∫ x, deriv u x * v x := by
  have hud : Differentiable ℝ u := hu.differentiable_one
  have hvd : Differentiable ℝ v := hv.differentiable_one
  have i1 : Integrable (u * deriv v) :=
    (hu.continuous.mul hv.continuous_deriv_one).integrable_of_hasCompactSupport
      hvc.deriv.mul_left
  have i2 : Integrable (deriv u * v) :=
    (hu.continuous_deriv_one.mul hv.continuous).integrable_of_hasCompactSupport hvc.mul_left
  have i3 : Integrable (u * v) :=
    (hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hvc.mul_left
  exact integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => (hud x).hasDerivAt)
    (fun x _ => (hvd x).hasDerivAt) i1 i2 i3

/-- BFY, (3.3), p. 11 [level (b)]: **`A*` is the dual of `A`** (`n = 1`): for `φ ∈ C²` with
compact support and `am ∈ C²`, `∫ (Aφ) m = ∫ φ (A*m)`. Two integrations by parts. -/
theorem eq_3_3 {a m φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (ham : ContDiff ℝ 2 fun y => a y * m y) :
    ∫ x, mfg_A a φ x * m x = ∫ x, φ x * mfg_Astar a m x := by
  set w : ℝ → ℝ := fun y => a y * m y with hw
  have h1 : ∫ x, w x * deriv (deriv φ) x = -∫ x, deriv w x * deriv φ x :=
    mfg_ibp (ham.of_le (by norm_num)) (mfg_contDiff_deriv hφ) hφc.deriv
  have h2 : ∫ x, deriv w x * deriv φ x = -∫ x, deriv (deriv w) x * φ x :=
    mfg_ibp (mfg_contDiff_deriv ham) (hφ.of_le (by norm_num)) hφc
  have e1 : (fun x => mfg_A a φ x * m x) = fun x => -(w x * deriv (deriv φ) x) := by
    funext x
    simp only [mfg_A, hw]
    ring
  have e2 : (fun x => φ x * mfg_Astar a m x) = fun x => -(deriv (deriv w) x * φ x) := by
    funext x
    simp only [mfg_Astar, hw]
    ring
  rw [e1, e2, integral_neg, integral_neg, h1, h2, neg_neg]

/-- BFY, (3.4), p. 11 [level (b)]: the first-order term of the duality (`n = 1`): for `φ ∈ C¹`
with compact support and `bm ∈ C¹`, `∫ b φ' m = −∫ φ (bm)'`, i.e. `∫ Dφ·g m = ∫ φ (−div(gm))`. -/
theorem mfg_drift_duality {b m φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hbm : ContDiff ℝ 1 fun y => b y * m y) :
    ∫ x, b x * deriv φ x * m x = -∫ x, φ x * deriv (fun y => b y * m y) x := by
  have h := mfg_ibp hbm hφ hφc
  have e1 : (fun x => b x * deriv φ x * m x) = fun x => (b x * m x) * deriv φ x := by
    funext x
    ring
  have e2 : (fun x => φ x * deriv (fun y => b y * m y) x)
      = fun x => deriv (fun y => b y * m y) x * φ x := by
    funext x
    ring
  rw [e1, e2, h]

/-- BFY, (3.4), p. 11 [level (b)]: **the generator duality** (`n = 1`): for `φ ∈ C²` with compact
support, `am ∈ C²` and `bm ∈ C¹`, `∫ (𝓛φ) m = ∫ φ (𝓛*m)`: the Fokker–Planck operator
`−A*m − div(bm)` of (3.4) is the adjoint of the generator `−A + b·D`. -/
theorem eq_3_4 {a b m φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (ham : ContDiff ℝ 2 fun y => a y * m y) (hbm : ContDiff ℝ 1 fun y => b y * m y) :
    ∫ x, mfg_gen a b φ x * m x = ∫ x, φ x * mfg_genStar a b m x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφ'1 : ContDiff ℝ 1 (deriv φ) := mfg_contDiff_deriv hφ
  have ham1 : ContDiff ℝ 1 (deriv fun y => a y * m y) := mfg_contDiff_deriv ham
  have c2 : Continuous (deriv (deriv φ)) := hφ'1.continuous_deriv_one
  have i1 : Integrable fun x => mfg_A a φ x * m x := by
    have e : (fun x => mfg_A a φ x * m x) = fun x => -((a x * m x) * deriv (deriv φ) x) := by
      funext x
      simp only [mfg_A]
      ring
    rw [e]
    exact ((ham.continuous.mul c2).integrable_of_hasCompactSupport
      hφc.deriv.deriv.mul_left).neg
  have i2 : Integrable fun x => b x * deriv φ x * m x := by
    have e : (fun x => b x * deriv φ x * m x) = fun x => (b x * m x) * deriv φ x := by
      funext x
      ring
    rw [e]
    exact (hbm.continuous.mul hφ1.continuous_deriv_one).integrable_of_hasCompactSupport
      hφc.deriv.mul_left
  have i3 : Integrable fun x => φ x * mfg_Astar a m x := by
    simp only [mfg_Astar]
    exact (hφ.continuous.mul ham1.continuous_deriv_one.neg).integrable_of_hasCompactSupport
      hφc.mul_right
  have i4 : Integrable fun x => φ x * deriv (fun y => b y * m y) x :=
    (hφ.continuous.mul hbm.continuous_deriv_one).integrable_of_hasCompactSupport hφc.mul_right
  have e1 : (fun x => mfg_gen a b φ x * m x)
      = fun x => -(mfg_A a φ x * m x) + b x * deriv φ x * m x := by
    funext x
    simp only [mfg_gen]
    ring
  have e2 : (fun x => φ x * mfg_genStar a b m x)
      = fun x => -(φ x * mfg_Astar a m x) + -(φ x * deriv (fun y => b y * m y) x) := by
    funext x
    simp only [mfg_genStar]
    ring
  have j1 : ∫ x, (-(mfg_A a φ x * m x) + b x * deriv φ x * m x)
      = -(∫ x, mfg_A a φ x * m x) + ∫ x, b x * deriv φ x * m x := by
    rw [← integral_neg]
    exact integral_add i1.neg i2
  have j2 : ∫ x, (-(φ x * mfg_Astar a m x) + -(φ x * deriv (fun y => b y * m y) x))
      = -(∫ x, φ x * mfg_Astar a m x) + -∫ x, φ x * deriv (fun y => b y * m y) x := by
    rw [← integral_neg, ← integral_neg]
    exact integral_add i3.neg i4.neg
  rw [e1, e2, j1, j2, eq_3_3 hφ hφc ham, mfg_drift_duality hφ1 hφc hbm]

/-- BFY, (3.3)–(3.4), p. 11 [level (b)] (non-vacuity): the duality `∫(𝓛φ)m = ∫φ(𝓛*m)` holds for
every smooth bump `φ`, the Gaussian `m(x) = e^{−x²/2}`, constant `a = σ₀²/2` and the
Ornstein–Uhlenbeck drift `b(x) = −kx`. -/
theorem mfg_duality_bump_gauss (φ : ContDiffBump (0 : ℝ)) (s₀ k : ℝ) :
    ∫ x, mfg_gen (fun _ => s₀ ^ 2 / 2) (fun y => -(k * y)) φ x * Real.exp (-(x ^ 2) / 2)
      = ∫ x, φ x * mfg_genStar (fun _ => s₀ ^ 2 / 2) (fun y => -(k * y))
          (fun y => Real.exp (-(y ^ 2) / 2)) x :=
  eq_3_4 φ.contDiff φ.hasCompactSupport (by fun_prop) (by fun_prop)

open Matrix in
/-- BFY, (3.3)–(3.4), p. 11 [level (a)]: finite-state form of the duality: the dual of a
generator `Q` acting on test functions is its transpose acting on laws,
`⟨m, Qφ⟩ = ⟨mQ, φ⟩`. -/
theorem mfg_fsm_duality {X : Type*} [Fintype X] (Q : Matrix X X ℝ) (m φ : X → ℝ) :
    m ⬝ᵥ (Q *ᵥ φ) = (m ᵥ* Q) ⬝ᵥ φ :=
  Matrix.dotProduct_mulVec m Q φ

open Matrix in
/-- BFY, (3.3)–(3.4), p. 11 [level (a)]: finite-state form for the controlled generator
`BFY.FiniteStateMFG.fsm_gen` of a feedback `v` against the law `m'`:
`∑_x m_x ∑_y Q(x, m', v(x))(y) φ_y = ∑_y (∑_x m_x Q(x, m', v(x))(y)) φ_y`. -/
theorem mfg_fsm_gen_duality {X V : Type*} [Fintype X] (M : BFY.FiniteStateMFG.fsm_Model X V)
    (m' : X → ℝ) (v : X → V) (m φ : X → ℝ) :
    m ⬝ᵥ (BFY.FiniteStateMFG.fsm_gen M m' v *ᵥ φ)
      = (m ᵥ* BFY.FiniteStateMFG.fsm_gen M m' v) ⬝ᵥ φ :=
  mfg_fsm_duality _ m φ

end BFY.MeanFieldGames

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Lagrangian, Hamiltonian and the envelope property (3.5)–(3.8), (3.13)

Bensoussan, Frehse and Yam (2013), Section 3.1, pp. 11–12, and Section 3.2, p. 13, for a scalar
state and a scalar control (`n = d = 1`), on the scalar diffusion model
`BFY.Framework.fw_ScalarModel` (drift `g`, volatility `σ`, costs `f`, `h`; the mean field
argument in any type `Mf`).

* The Lagrangian (3.5) `L(x, m, v, q) = f(x, m, v) + q g(x, m, v)` (`mfg_lag`), which (3.13)
  renames the Hamiltonian of the stochastic maximum principle (`eq_3_13`); the Hamiltonian
  (3.6) `H(x, m, q) = inf_v L` (`mfg_ham`); (3.7): at a minimiser `H = L(·, v̂)` (`eq_3_7`), and
  `H ≤ L` everywhere (`mfg_ham_le`); `G(x, m, q) = g(x, m, v̂(x, m, q))` (3.8) (`mfg_G`).
* **Danskin's formula `D_q H = G`** (`eq_3_8`), for a differentiable selection `q ↦ v̂(q)` of
  minimisers and `f`, `g` differentiable in `v`: `H` is differentiable in `q` and its derivative
  is `g(x, m, v̂(q))`; the first-order condition `∂_v L(v̂) = 0` removes the `∂v̂/∂q` term.
* **Envelope properties** without a smooth selection: if `H` is differentiable, its derivative in
  `q` is `G` (`mfg_envelope_q`) and its derivative in `x` is `∂f/∂x + q ∂g/∂x` at the frozen `v̂`
  (`mfg_envelope_x`, the identity used to differentiate the HJB equation in §3.2). Both from the
  one-dimensional envelope lemma `BFY.FiniteStateMFG.fsm_envelope`.

The finite-state forms of (3.5)–(3.8) are `BFY.FiniteStateMFG.fsm_lag`, `fsm_ham`,
`fsm_ham_eq_lag` and `fsm_envelope_q` (imported, not re-proved).
-/

namespace BFY.MeanFieldGames

variable {Mf : Type*}

/-- BFY, (3.5), p. 11 [level (b)]: `n = d = 1`: the Lagrangian
`L(x, m, v, q) = f(x, m, v) + q g(x, m, v)`. -/
def mfg_lag (Mo : BFY.Framework.fw_ScalarModel Mf) (x : ℝ) (μ : Mf) (v q : ℝ) : ℝ :=
  Mo.f x μ v + q * Mo.g x μ v

/-- BFY, (3.6), p. 11 [level (b)]: `n = d = 1`: the Hamiltonian
`H(x, m, q) = inf_v L(x, m, v, q)`. -/
noncomputable def mfg_ham (Mo : BFY.Framework.fw_ScalarModel Mf) (x : ℝ) (μ : Mf) (q : ℝ) : ℝ :=
  ⨅ v, mfg_lag Mo x μ v q

/-- BFY, (3.13), p. 13 [level (b)]: the Hamiltonian of the stochastic maximum principle,
`H(x, m, v, q) = f(x, m, v) + q g(x, m, v)`, is the Lagrangian (3.5). -/
theorem eq_3_13 (Mo : BFY.Framework.fw_ScalarModel Mf) (x : ℝ) (μ : Mf) (v q : ℝ) :
    mfg_lag Mo x μ v q = Mo.f x μ v + q * Mo.g x μ v :=
  rfl

/-- BFY, (3.7), p. 12 [level (b)]: if `v̂` minimises `L(x, m, ·, q)` then
`H(x, m, q) = L(x, m, v̂, q)`. -/
theorem eq_3_7 (Mo : BFY.Framework.fw_ScalarModel Mf) {x : ℝ} {μ : Mf} {q vhat : ℝ}
    (hmin : ∀ v, mfg_lag Mo x μ vhat q ≤ mfg_lag Mo x μ v q) :
    mfg_ham Mo x μ q = mfg_lag Mo x μ vhat q :=
  IsLeast.csInf_eq ⟨⟨vhat, rfl⟩, fun _ ⟨v, hv⟩ => hv ▸ hmin v⟩

/-- `H ≤ L` when `L(x, m, ·, q)` is bounded below. -/
theorem mfg_ham_le (Mo : BFY.Framework.fw_ScalarModel Mf) {x : ℝ} {μ : Mf} {q : ℝ}
    (hb : BddBelow (Set.range fun v => mfg_lag Mo x μ v q)) (w : ℝ) :
    mfg_ham Mo x μ q ≤ mfg_lag Mo x μ w q :=
  ciInf_le hb w

/-- A minimiser bounds the Lagrangian below. -/
theorem mfg_bddBelow_of_min (Mo : BFY.Framework.fw_ScalarModel Mf) {x : ℝ} {μ : Mf}
    {q vhat : ℝ} (hmin : ∀ v, mfg_lag Mo x μ vhat q ≤ mfg_lag Mo x μ v q) :
    BddBelow (Set.range fun v => mfg_lag Mo x μ v q) :=
  ⟨mfg_lag Mo x μ vhat q, fun _ ⟨v, hv⟩ => hv ▸ hmin v⟩

/-- BFY, (3.8), p. 12 [level (b)]: `G(x, m, q) = g(x, m, v̂(x, m, q))` for a selection `v̂` of
minimisers. -/
def mfg_G (Mo : BFY.Framework.fw_ScalarModel Mf) (vhat : ℝ → Mf → ℝ → ℝ) (x : ℝ) (μ : Mf)
    (q : ℝ) : ℝ :=
  Mo.g x μ (vhat x μ q)

/-- BFY, (3.7)–(3.8), p. 12 [level (b)]: **Danskin's formula `D_q H = G`**. If `q ↦ v̂(q)` is a
selection of minimisers of `L(x, m, ·, q)`, differentiable at `q`, and `f(x, m, ·)`, `g(x, m, ·)`
are differentiable at `v̂(q)`, then `H(x, m, ·)` is differentiable at `q` with derivative
`G = g(x, m, v̂(q))`: the first-order condition `∂_v L = 0` at the minimiser removes the
`∂v̂/∂q` term. -/
theorem eq_3_8 (Mo : BFY.Framework.fw_ScalarModel Mf) {x : ℝ} {μ : Mf} {vhat : ℝ → ℝ}
    {q vh' fv gv : ℝ} (hmin : ∀ q' v, mfg_lag Mo x μ (vhat q') q' ≤ mfg_lag Mo x μ v q')
    (hvhat : HasDerivAt vhat vh' q) (hf : HasDerivAt (fun v => Mo.f x μ v) fv (vhat q))
    (hg : HasDerivAt (fun v => Mo.g x μ v) gv (vhat q)) :
    HasDerivAt (fun q' => mfg_ham Mo x μ q') (mfg_G Mo (fun _ _ => vhat) x μ q) q := by
  have e : (fun q' => mfg_ham Mo x μ q') =
      fun q' => Mo.f x μ (vhat q') + q' * Mo.g x μ (vhat q') :=
    funext fun q' => eq_3_7 Mo (hmin q')
  have hloc : IsLocalMin (fun v => Mo.f x μ v + q * Mo.g x μ v) (vhat q) :=
    Filter.Eventually.of_forall fun v => hmin q v
  have hfoc : fv + q * gv = 0 := hloc.hasDerivAt_eq_zero (hf.add (hg.const_mul q))
  have h1 : HasDerivAt (fun q' => Mo.f x μ (vhat q')) (fv * vh') q := hf.comp q hvhat
  have h2 : HasDerivAt (fun q' => Mo.g x μ (vhat q')) (gv * vh') q := hg.comp q hvhat
  have h3 := h1.add ((hasDerivAt_id q).mul h2)
  have h4 : fv * vh' + (1 * Mo.g x μ (vhat q) + q * (gv * vh')) = mfg_G Mo (fun _ _ => vhat) x μ q
      := by
    simp only [mfg_G]
    linear_combination vh' * hfoc
  rw [e]
  exact h3.congr_deriv h4

/-- BFY, (3.8) and p. 13 [level (b)]: **envelope property in `q`**: if `v̂` minimises
`L(x, m, ·, q)`, `L(x, m, ·, q')` is bounded below for every `q'`, and `H(x, m, ·)` is
differentiable at `q` with derivative `H'`, then `H' = g(x, m, v̂) = G(x, m, q)`. -/
theorem mfg_envelope_q (Mo : BFY.Framework.fw_ScalarModel Mf) {x : ℝ} {μ : Mf} {q vhat H' : ℝ}
    (hmin : ∀ v, mfg_lag Mo x μ vhat q ≤ mfg_lag Mo x μ v q)
    (hb : ∀ q', BddBelow (Set.range fun v => mfg_lag Mo x μ v q'))
    (hH : HasDerivAt (fun q' => mfg_ham Mo x μ q') H' q) : H' = Mo.g x μ vhat := by
  have hH0 : HasDerivAt (fun θ => mfg_ham Mo x μ (q + θ)) H' 0 :=
    HasDerivAt.comp_const_add (f := fun q' => mfg_ham Mo x μ q') q 0 (by rwa [add_zero])
  have hL0 : HasDerivAt (fun θ => mfg_lag Mo x μ vhat (q + θ)) (Mo.g x μ vhat) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_add q).mul_const (Mo.g x μ vhat)
    simp only [id, one_mul] at h
    exact h.const_add (Mo.f x μ vhat)
  refine BFY.FiniteStateMFG.fsm_envelope (fun θ => mfg_ham_le Mo (hb (q + θ)) vhat) ?_ hH0 hL0
  simp only [add_zero]
  exact eq_3_7 Mo hmin

/-- BFY, p. 13 [level (b)]: **envelope property in `x`** (no `∂v̂/∂x` term): if `v̂` minimises
`L(x, m, ·, q)`, `L(y, m, ·, q)` is bounded below for every `y`, `H(·, m, q)` is differentiable at
`x` with derivative `H'`, and `f(·, m, v̂)`, `g(·, m, v̂)` are differentiable at `x` with
derivatives `f_x`, `g_x`, then `H' = f_x + q g_x`. -/
theorem mfg_envelope_x (Mo : BFY.Framework.fw_ScalarModel Mf) {x : ℝ} {μ : Mf}
    {q vhat H' fx gx : ℝ} (hmin : ∀ v, mfg_lag Mo x μ vhat q ≤ mfg_lag Mo x μ v q)
    (hb : ∀ y, BddBelow (Set.range fun v => mfg_lag Mo y μ v q))
    (hH : HasDerivAt (fun y => mfg_ham Mo y μ q) H' x)
    (hf : HasDerivAt (fun y => Mo.f y μ vhat) fx x)
    (hg : HasDerivAt (fun y => Mo.g y μ vhat) gx x) : H' = fx + q * gx := by
  have hH0 : HasDerivAt (fun θ => mfg_ham Mo (x + θ) μ q) H' 0 :=
    HasDerivAt.comp_const_add (f := fun y => mfg_ham Mo y μ q) x 0 (by rwa [add_zero])
  have hL : HasDerivAt (fun y => mfg_lag Mo y μ vhat q) (fx + q * gx) x :=
    hf.add (hg.const_mul q)
  have hL0 : HasDerivAt (fun θ => mfg_lag Mo (x + θ) μ vhat q) (fx + q * gx) 0 :=
    HasDerivAt.comp_const_add (f := fun y => mfg_lag Mo y μ vhat q) x 0 (by rwa [add_zero])
  refine BFY.FiniteStateMFG.fsm_envelope (fun θ => mfg_ham_le Mo (hb (x + θ)) vhat) ?_ hH0 hL0
  simp only [add_zero]
  exact eq_3_7 Mo hmin

end BFY.MeanFieldGames

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The HJB equation, verification (3.9)–(3.10) and the HJB–FP system (3.11) for `n = 1`

Bensoussan, Frehse and Yam (2013), Section 3.1, p. 12, at level (b), for a scalar state and a
scalar control, with the one-dimensional Itô formula of `Monetarism`
(`Cochrane.Monetarism.TidyR9ItoFormulaVariants.ito_formula_time_pathwise`).

* The **controlled state** (`mfg_IsState`): `X` is an Itô process on `[0, T]` with drift
  `g(X, m(t), V)` and diffusion `σ(X)` (the state equation (2.3) driven by the control process
  `V`; a feedback `v(t, x)` is `V(t) = v(t, X(t))`), with a.s. continuous paths. The Itô process
  structure of `Monetarism` asks the drift and diffusion to be bounded along the state.
* The cost (2.5) in pathwise form, `J = E[∫₀ᵀ f(X, m(t), V) dt + h(X(T), m(T))]`
  (`mfg_pathCost`, `mfg_cost`).
* The **HJB equation (3.9)** with `m` as a parameter (`mfg_HJBSol`):
  `−∂u/∂t + Au = H(x, m(t), ∂u/∂x)`, `Au = −a u_xx`, `a = σ²/2`, `u(x, T) = h(x, m(T))`, with a
  minimising feedback `v̂(t, x)` attaining `H` (3.7), for `u ∈ C^{1,2}` with `u_t, u_x, u_xx`
  bounded on `[0, T] × ℝ` (the book's "sufficiently smooth").
* The key identity (`mfg_hjb_drift`): the Itô drift of `u(t, X)` plus the running cost is
  `L(X, m, V, u_x) − L(X, m, v̂, u_x) ≥ 0`.
* **Verification (3.10)**: the cost of the feedback `v̂` is `E u(0, X(0))` (`mfg_verification_eq`)
  and every admissible control costs at least as much (`mfg_verification_le`); with a common
  initial state of law `m₀`: `J(v̂, m) = ∫ u(x, 0) m₀(dx) ≤ J(v, m)` (`eq_3_10`).
* **The HJB–FP system (3.11) gives a mean field game equilibrium** (`eq_3_11`): if moreover
  `m(t)` is the law of the optimal state (the forward equation (3.4), whose derivation from the
  SDE is out of reach, replaced by its meaning: `m(t) = P_{x̂(t)}`), then `(v̂, m)` is an
  equilibrium (`mfg_IsEquilibrium`, the pathwise form of (2.7)–(2.8)).

Departures: `n = d = 1`; drifts bounded along the state (the Itô processes of the library used);
the cost is in pathwise form (a.s. continuous paths make `∫₀ᵀ f dt` a pathwise integral) whereas
`BFY.Framework.fw_cost` uses the Fubini form; competitors are control processes `V(t)` (more
general than the book's feedbacks), each with its own integrability. The finite-state forms are
`BFY.FiniteStateMFG.eq_3_10` and `BFY.FiniteStateMFG.eq_3_11` (level (a)).
-/

namespace BFY.MeanFieldGames

open MeasureTheory ProbabilityTheory
open Cochrane.Monetarism.TidyR7ItoIntegral Cochrane.Monetarism.TidyR7ItoProcess
  Cochrane.Monetarism.TidyR7BrownianQV Cochrane.Monetarism.TidyR7ItoProductRule
  Cochrane.Monetarism.TidyR9ItoFormula Cochrane.Monetarism.TidyR9ItoTaylor
  Cochrane.Monetarism.TidyR9ItoFormulaVariants
open scoped NNReal

variable {Mf : Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- BFY, (2.3) and (3.12), pp. 7, 13 [level (b)]: `X` is the state under the control process `V`
against the frozen flow `m` on `[0, T]`: an Itô process with drift `g(X(t), m(t), V(t))` and
diffusion `σ(X(t))`, with a.s. continuous paths. -/
def mfg_IsState (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) (W : ℝ≥0 → Ω → ℝ)
    (Mo : BFY.Framework.fw_ScalarModel Mf) (m : ℝ → Mf) (T : ℝ) (V X : ℝ → Ω → ℝ) : Prop :=
  (∃ Ca CH, ItoProcess P 𝓕 W X (fun t ω => Mo.g (X t ω) (m t) (V t ω))
      (fun t ω => Mo.sig (X t ω)) 0 T Ca CH) ∧
    ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Set.Icc 0 T)

/-- The pathwise cost `∫₀ᵀ f(X(t), m(t), V(t)) dt + h(X(T), m(T))`. -/
noncomputable def mfg_pathCost (Mo : BFY.Framework.fw_ScalarModel Mf) (m : ℝ → Mf) (T : ℝ)
    (V X : ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  (∫ t in (0)..T, Mo.f (X t ω) (m t) (V t ω)) + Mo.h (X T ω) (m T)

/-- BFY, (2.5), p. 8 [level (b)]: the cost of the control process `V` with state `X` against the
frozen flow `m`: `J = E[∫₀ᵀ f(X, m(t), V) dt + h(X(T), m(T))]`. -/
noncomputable def mfg_cost (P : Measure Ω) (Mo : BFY.Framework.fw_ScalarModel Mf) (m : ℝ → Mf)
    (T : ℝ) (V X : ℝ → Ω → ℝ) : ℝ :=
  ∫ ω, mfg_pathCost Mo m T V X ω ∂P

variable (Mo : BFY.Framework.fw_ScalarModel Mf) (m : ℝ → Mf) (T : ℝ)
  (u ut ux uxx vhat : ℝ → ℝ → ℝ) in
/-- BFY, (3.9), p. 12 [level (b)]: `n = d = 1`: `u` is a `C^{1,2}` solution, with `u_t`, `u_x`,
`u_xx` continuous and bounded on `[0, T] × ℝ`, of the HJB equation with `m` as a parameter,
`−∂u/∂t + Au = H(x, m(t), u_x)` (`Au = −a u_xx`, `a = σ²/2`), `u(x, T) = h(x, m(T))`, and
`v̂(t, x)` attains the infimum in `H(x, m(t), u_x(t, x))` (3.7). -/
structure mfg_HJBSol : Prop where
  /-- `u_t` is the time derivative of `u`. -/
  deriv_t : ∀ t x, HasDerivAt (fun r => u r x) (ut t x) t
  /-- `u_x` is the space derivative of `u`. -/
  deriv_x : ∀ t x, HasDerivAt (u t) (ux t x) x
  /-- `u_xx` is the space derivative of `u_x`. -/
  deriv_xx : ∀ t x, HasDerivAt (ux t) (uxx t x) x
  /-- `u` is jointly continuous. -/
  cont : Continuous (Function.uncurry u)
  /-- `u_t` is jointly continuous. -/
  cont_t : Continuous (Function.uncurry ut)
  /-- `u_x` is jointly continuous. -/
  cont_x : Continuous (Function.uncurry ux)
  /-- `u_xx` is jointly continuous. -/
  cont_xx : Continuous (Function.uncurry uxx)
  /-- `u_t` is bounded on `[0, T] × ℝ`. -/
  bdd_t : ∃ C, ∀ t ∈ Set.Icc 0 T, ∀ x, |ut t x| ≤ C
  /-- `u_x` is bounded on `[0, T] × ℝ`. -/
  bdd_x : ∃ C, ∀ t ∈ Set.Icc 0 T, ∀ x, |ux t x| ≤ C
  /-- `u_xx` is bounded on `[0, T] × ℝ`. -/
  bdd_xx : ∃ C, ∀ t ∈ Set.Icc 0 T, ∀ x, |uxx t x| ≤ C
  /-- `v̂(t, x)` minimises `L(x, m(t), ·, u_x(t, x))` (3.7). -/
  min : ∀ t ∈ Set.Icc 0 T, ∀ x w,
    mfg_lag Mo x (m t) (vhat t x) (ux t x) ≤ mfg_lag Mo x (m t) w (ux t x)
  /-- The HJB equation (3.9). -/
  hjb : ∀ t ∈ Set.Icc 0 T, ∀ x, -ut t x - mfg_a Mo.sig x * uxx t x = mfg_ham Mo x (m t) (ux t x)
  /-- The terminal condition (3.9). -/
  terminal : ∀ x, u T x = Mo.h x (m T)

variable {Mo : BFY.Framework.fw_ScalarModel Mf} {m : ℝ → Mf} {T : ℝ}
  {u ut ux uxx vhat : ℝ → ℝ → ℝ}

/-- BFY, (3.9)–(3.10), p. 12 [level (b)]: the Itô drift of `u(t, X)` under the control `w`, plus
the running cost, is the excess of the Lagrangian over its minimum:
`u_t + u_x g(x, m, w) + ½u_xx σ² = L(x, m, w, u_x) − L(x, m, v̂, u_x) − f(x, m, w)`. -/
theorem mfg_hjb_drift (hu : mfg_HJBSol Mo m T u ut ux uxx vhat) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (x w : ℝ) :
    ut t x + ux t x * Mo.g x (m t) w + uxx t x / 2 * (Mo.sig x * Mo.sig x)
      = mfg_lag Mo x (m t) w (ux t x) - mfg_lag Mo x (m t) (vhat t x) (ux t x)
        - Mo.f x (m t) w := by
  have h := hu.hjb t ht x
  rw [eq_3_7 Mo (hu.min t ht x)] at h
  simp only [mfg_lag, mfg_a] at h ⊢
  linear_combination -h

variable {P : Measure Ω} {𝓕 : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- `u(0, X(0))` is integrable for a state `X` (`u(0, ·)` is Lipschitz and `X(0) ∈ L²`). -/
theorem mfg_integrable_u0 [IsFiniteMeasure P] (hT : 0 < T)
    (hu : mfg_HJBSol Mo m T u ut ux uxx vhat) {X a H : ℝ → Ω → ℝ} {Ca CH : ℝ}
    (hXI : ItoProcess P 𝓕 W X a H 0 T Ca CH) : Integrable (fun ω => u 0 (X 0 ω)) P := by
  obtain ⟨L1, hL1⟩ := hu.bdd_x
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hL : 0 ≤ L1 := (abs_nonneg _).trans (hL1 0 h0 0)
  exact (memLp_comp_lipschitz hXI.init (hu.cont.comp (continuous_const.prodMk continuous_id))
    hL (abs_sub_le_of_deriv_bound (hu.deriv_x 0) (hL1 0 h0))).integrable one_le_two

/-- BFY, (3.10), p. 12 [level (b)]: **the optimal cost**: if `X` is the state under the feedback
`v̂` of the HJB solution `u`, then `J(v̂, m) = E u(0, X(0))`. Itô's formula on `u(t, X)`, the HJB
equation along the path, and `E ∫ u_x σ dW = 0`. -/
theorem mfg_verification_eq (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hT : 0 < T) (hu : mfg_HJBSol Mo m T u ut ux uxx vhat)
    {X : ℝ → Ω → ℝ} (hX : mfg_IsState P 𝓕 W Mo m T (fun t ω => vhat t (X t ω)) X) :
    mfg_cost P Mo m T (fun t ω => vhat t (X t ω)) X = ∫ ω, u 0 (X 0 ω) ∂P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨⟨Ca, CH, hXI⟩, hXc⟩ := hX
  obtain ⟨Lt, hLt⟩ := hu.bdd_t
  obtain ⟨L1, hL1⟩ := hu.bdd_x
  obtain ⟨L2, hL2⟩ := hu.bdd_xx
  have hito := ito_formula_time_pathwise hB hW h𝓕 le_rfl hT hXI hXc hu.deriv_t hu.deriv_x
    hu.deriv_xx hu.cont hu.cont_t hu.cont_x hu.cont_xx hLt hL1 hL2
  have hI : ItoIntegrand P 𝓕 (fun t ω => ux t (X t ω) * Mo.sig (X t ω)) 0 T (L1 * CH) :=
    itoIntegrand_mul (itoIntegrand_comp hXI.adapted hXc hu.cont_x hL1) hXI.diff
  have hIint := (memLp_itoInt hB hW h𝓕 le_rfl hI).integrable one_le_two
  have hpath : mfg_pathCost Mo m T (fun t ω => vhat t (X t ω)) X =ᵐ[P]
      fun ω => u 0 (X 0 ω) + itoInt P 𝓕 W (fun t ω => ux t (X t ω) * Mo.sig (X t ω)) 0 T ω := by
    filter_upwards [hito] with ω hω
    have hint : (∫ t in (0)..T, (ut t (X t ω)
        + ux t (X t ω) * Mo.g (X t ω) (m t) (vhat t (X t ω))
        + uxx t (X t ω) / 2 * (Mo.sig (X t ω) * Mo.sig (X t ω))))
        = -∫ t in (0)..T, Mo.f (X t ω) (m t) (vhat t (X t ω)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hT.le] at ht
      rw [mfg_hjb_drift hu ht, sub_self, zero_sub]
    simp only [mfg_pathCost]
    rw [← hu.terminal]
    linarith
  rw [mfg_cost, integral_congr_ae hpath, integral_add (mfg_integrable_u0 hT hu hXI) hIint,
    integral_itoInt hB hW h𝓕 le_rfl hI, add_zero]

/-- BFY, (3.10), p. 12 [level (b)]: **every admissible control costs at least `E u(0, X(0))`**:
if `X` is the state under the control process `V` against `m`, with an integrable cost and an
a.s. integrable running cost path, then `E u(0, X(0)) ≤ J(V, m)`. -/
theorem mfg_verification_le (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hT : 0 < T) (hu : mfg_HJBSol Mo m T u ut ux uxx vhat)
    {V X : ℝ → Ω → ℝ} (hX : mfg_IsState P 𝓕 W Mo m T V X)
    (hint : Integrable (mfg_pathCost Mo m T V X) P)
    (hf : ∀ᵐ ω ∂P, IntervalIntegrable (fun t => Mo.f (X t ω) (m t) (V t ω)) volume 0 T) :
    ∫ ω, u 0 (X 0 ω) ∂P ≤ mfg_cost P Mo m T V X := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨⟨Ca, CH, hXI⟩, hXc⟩ := hX
  obtain ⟨Lt, hLt⟩ := hu.bdd_t
  obtain ⟨L1, hL1⟩ := hu.bdd_x
  obtain ⟨L2, hL2⟩ := hu.bdd_xx
  have hito := ito_formula_time_pathwise hB hW h𝓕 le_rfl hT hXI hXc hu.deriv_t hu.deriv_x
    hu.deriv_xx hu.cont hu.cont_t hu.cont_x hu.cont_xx hLt hL1 hL2
  have hI : ItoIntegrand P 𝓕 (fun t ω => ux t (X t ω) * Mo.sig (X t ω)) 0 T (L1 * CH) :=
    itoIntegrand_mul (itoIntegrand_comp hXI.adapted hXc hu.cont_x hL1) hXI.diff
  have hIint := (memLp_itoInt hB hW h𝓕 le_rfl hI).integrable one_le_two
  have hpath : (fun ω => u 0 (X 0 ω)
      + itoInt P 𝓕 W (fun t ω => ux t (X t ω) * Mo.sig (X t ω)) 0 T ω)
      ≤ᵐ[P] mfg_pathCost Mo m T V X := by
    filter_upwards [hito, hf, hXc, hXI.drift.cont, hXI.diff.cont] with ω hω hfω hc ha hH
    have c0 : ContinuousOn (fun t => (t, X t ω)) (Set.Icc 0 T) := continuousOn_id.prodMk hc
    have hKc : ContinuousOn (fun t => ut t (X t ω)
        + ux t (X t ω) * Mo.g (X t ω) (m t) (V t ω)
        + uxx t (X t ω) / 2 * (Mo.sig (X t ω) * Mo.sig (X t ω))) (Set.Icc 0 T) :=
      ((hu.cont_t.comp_continuousOn c0).add ((hu.cont_x.comp_continuousOn c0).mul ha)).add
        (((hu.cont_xx.comp_continuousOn c0).div_const 2).mul (hH.mul hH))
    have hKi := hKc.intervalIntegrable_of_Icc (μ := volume) hT.le
    have hsum : 0 ≤ (∫ t in (0)..T, Mo.f (X t ω) (m t) (V t ω)) + ∫ t in (0)..T, (ut t (X t ω)
        + ux t (X t ω) * Mo.g (X t ω) (m t) (V t ω)
        + uxx t (X t ω) / 2 * (Mo.sig (X t ω) * Mo.sig (X t ω))) := by
      rw [← intervalIntegral.integral_add hfω hKi]
      refine intervalIntegral.integral_nonneg hT.le fun t ht => ?_
      rw [mfg_hjb_drift hu ht]
      have := hu.min t ht (X t ω) (V t ω)
      linarith
    simp only [mfg_pathCost]
    rw [← hu.terminal]
    linarith
  calc ∫ ω, u 0 (X 0 ω) ∂P
      = ∫ ω, (u 0 (X 0 ω)
          + itoInt P 𝓕 W (fun t ω => ux t (X t ω) * Mo.sig (X t ω)) 0 T ω) ∂P := by
        rw [integral_add (mfg_integrable_u0 hT hu hXI) hIint, integral_itoInt hB hW h𝓕 le_rfl hI,
          add_zero]
    _ ≤ mfg_cost P Mo m T V X := integral_mono_ae ((mfg_integrable_u0 hT hu hXI).add hIint) hint
        hpath

/-- `E u(0, X(0)) = ∫ u(x, 0) m₀(dx)` when `X(0) = ξ` a.s. and `m₀` is the law of `ξ`. -/
theorem mfg_integral_u0_eq [IsFiniteMeasure P] (hT : 0 < T)
    (hu : mfg_HJBSol Mo m T u ut ux uxx vhat) {X a H : ℝ → Ω → ℝ} {Ca CH : ℝ}
    (hXI : ItoProcess P 𝓕 W X a H 0 T Ca CH) {ξ : Ω → ℝ} (hX0 : X 0 =ᵐ[P] ξ) :
    ∫ ω, u 0 (X 0 ω) ∂P = ∫ x, u 0 x ∂(P.map ξ) := by
  have hm : Measurable (X 0) := ((hXI.adapted 0 ⟨le_rfl, hT.le⟩).mono (𝓕.le 0)).measurable
  have hξ : AEMeasurable ξ P := hm.aemeasurable.congr hX0
  have hc : Continuous (u 0) := hu.cont.comp (continuous_const.prodMk continuous_id)
  rw [integral_map hξ hc.aestronglyMeasurable]
  exact integral_congr_ae (hX0.fun_comp (u 0))

/-- BFY, (3.10), p. 12 [level (b)]: **the verification theorem** for `n = 1`. If `u` solves the
HJB equation (3.9) with the minimising feedback `v̂`, `X̂` is the state under `v̂` and every
competitor starts from the same initial state `ξ` (of law `m₀ = law(ξ)`), then
`J(v̂, m) = ∫ u(x, 0) m₀(dx) ≤ J(V, m)` for every admissible control `V`. -/
theorem eq_3_10 (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hT : 0 < T) (hu : mfg_HJBSol Mo m T u ut ux uxx vhat)
    {Xh : ℝ → Ω → ℝ} (hXh : mfg_IsState P 𝓕 W Mo m T (fun t ω => vhat t (Xh t ω)) Xh)
    {ξ : Ω → ℝ} (hXh0 : Xh 0 =ᵐ[P] ξ) :
    mfg_cost P Mo m T (fun t ω => vhat t (Xh t ω)) Xh = ∫ x, u 0 x ∂(P.map ξ) ∧
      ∀ V X, mfg_IsState P 𝓕 W Mo m T V X → X 0 =ᵐ[P] ξ →
        Integrable (mfg_pathCost Mo m T V X) P →
        (∀ᵐ ω ∂P, IntervalIntegrable (fun t => Mo.f (X t ω) (m t) (V t ω)) volume 0 T) →
        mfg_cost P Mo m T (fun t ω => vhat t (Xh t ω)) Xh ≤ mfg_cost P Mo m T V X := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have heq : mfg_cost P Mo m T (fun t ω => vhat t (Xh t ω)) Xh = ∫ x, u 0 x ∂(P.map ξ) := by
    rw [mfg_verification_eq hB hW h𝓕 hT hu hXh]
    obtain ⟨⟨Ca, CH, hXI⟩, -⟩ := hXh
    exact mfg_integral_u0_eq hT hu hXI hXh0
  refine ⟨heq, fun V X hX hX0 hint hf => ?_⟩
  rw [heq]
  have h := mfg_verification_le hB hW h𝓕 hT hu hX hint hf
  obtain ⟨⟨Ca, CH, hXI⟩, -⟩ := hX
  rwa [mfg_integral_u0_eq hT hu hXI hX0] at h

/-- BFY, (2.7)–(2.8), p. 8, with (3.11), p. 12 [level (b)]: pathwise form of a mean field game
equilibrium for `n = 1`: `X̂` is the state under the feedback `v̂` against the flow of laws `m`,
started at `ξ`; `m(t)` is the law of `X̂(t)` on `[0, T]`; and no admissible control started at
`ξ` costs less against `m`. -/
def mfg_IsEquilibrium (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) (W : ℝ≥0 → Ω → ℝ)
    (Mo : BFY.Framework.fw_ScalarModel (Measure ℝ)) (T : ℝ) (ξ : Ω → ℝ) (vhat : ℝ → ℝ → ℝ)
    (m : ℝ → Measure ℝ) (Xh : ℝ → Ω → ℝ) : Prop :=
  mfg_IsState P 𝓕 W Mo m T (fun t ω => vhat t (Xh t ω)) Xh ∧ Xh 0 =ᵐ[P] ξ ∧
    (∀ t ∈ Set.Icc 0 T, m t = P.map (Xh t)) ∧
    ∀ V X, mfg_IsState P 𝓕 W Mo m T V X → X 0 =ᵐ[P] ξ →
      Integrable (mfg_pathCost Mo m T V X) P →
      (∀ᵐ ω ∂P, IntervalIntegrable (fun t => Mo.f (X t ω) (m t) (V t ω)) volume 0 T) →
      mfg_cost P Mo m T (fun t ω => vhat t (Xh t ω)) Xh ≤ mfg_cost P Mo m T V X

/-- BFY, (3.11), p. 12 [level (b)]: **the HJB–FP system gives the mean field game**: if `u`
solves the HJB equation (3.9) against the flow `m` with minimising feedback `v̂`, `X̂` is the
state under `v̂` started at `ξ`, and `m(t)` is the law of `X̂(t)` (the meaning of the forward
equation (3.4)), then `(v̂, m)` is an equilibrium, with value `∫ u(x, 0) m₀(dx)`. -/
theorem eq_3_11 {Mo : BFY.Framework.fw_ScalarModel (Measure ℝ)} {m : ℝ → Measure ℝ}
    (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (hT : 0 < T) (hu : mfg_HJBSol Mo m T u ut ux uxx vhat)
    {Xh : ℝ → Ω → ℝ} (hXh : mfg_IsState P 𝓕 W Mo m T (fun t ω => vhat t (Xh t ω)) Xh)
    {ξ : Ω → ℝ} (hXh0 : Xh 0 =ᵐ[P] ξ) (hm : ∀ t ∈ Set.Icc 0 T, m t = P.map (Xh t)) :
    mfg_IsEquilibrium P 𝓕 W Mo T ξ vhat m Xh ∧
      mfg_cost P Mo m T (fun t ω => vhat t (Xh t ω)) Xh = ∫ x, u 0 x ∂(P.map ξ) := by
  obtain ⟨heq, hle⟩ := eq_3_10 hB hW h𝓕 hT hu hXh hXh0
  exact ⟨⟨hXh, hXh0, hm, hle⟩, heq⟩

end BFY.MeanFieldGames

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

set_option linter.style.longLine false
#print axioms BFY.MeanFieldGames.mfg_a
#print axioms BFY.MeanFieldGames.mfg_A
#print axioms BFY.MeanFieldGames.mfg_Astar
#print axioms BFY.MeanFieldGames.mfg_gen
#print axioms BFY.MeanFieldGames.mfg_genStar
#print axioms BFY.MeanFieldGames.mfg_contDiff_deriv
#print axioms BFY.MeanFieldGames.mfg_ibp
#print axioms BFY.MeanFieldGames.eq_3_3
#print axioms BFY.MeanFieldGames.mfg_drift_duality
#print axioms BFY.MeanFieldGames.eq_3_4
#print axioms BFY.MeanFieldGames.mfg_duality_bump_gauss
#print axioms BFY.MeanFieldGames.mfg_fsm_duality
#print axioms BFY.MeanFieldGames.mfg_fsm_gen_duality
#print axioms BFY.MeanFieldGames.mfg_lag
#print axioms BFY.MeanFieldGames.mfg_ham
#print axioms BFY.MeanFieldGames.eq_3_13
#print axioms BFY.MeanFieldGames.eq_3_7
#print axioms BFY.MeanFieldGames.mfg_ham_le
#print axioms BFY.MeanFieldGames.mfg_bddBelow_of_min
#print axioms BFY.MeanFieldGames.mfg_G
#print axioms BFY.MeanFieldGames.eq_3_8
#print axioms BFY.MeanFieldGames.mfg_envelope_q
#print axioms BFY.MeanFieldGames.mfg_envelope_x
#print axioms BFY.MeanFieldGames.mfg_IsState
#print axioms BFY.MeanFieldGames.mfg_pathCost
#print axioms BFY.MeanFieldGames.mfg_cost
#print axioms BFY.MeanFieldGames.mfg_HJBSol
#print axioms BFY.MeanFieldGames.mfg_HJBSol.mk
#print axioms BFY.MeanFieldGames.mfg_HJBSol.deriv_t
#print axioms BFY.MeanFieldGames.mfg_HJBSol.deriv_x
#print axioms BFY.MeanFieldGames.mfg_HJBSol.deriv_xx
#print axioms BFY.MeanFieldGames.mfg_HJBSol.cont
#print axioms BFY.MeanFieldGames.mfg_HJBSol.cont_t
#print axioms BFY.MeanFieldGames.mfg_HJBSol.cont_x
#print axioms BFY.MeanFieldGames.mfg_HJBSol.cont_xx
#print axioms BFY.MeanFieldGames.mfg_HJBSol.bdd_t
#print axioms BFY.MeanFieldGames.mfg_HJBSol.bdd_x
#print axioms BFY.MeanFieldGames.mfg_HJBSol.bdd_xx
#print axioms BFY.MeanFieldGames.mfg_HJBSol.min
#print axioms BFY.MeanFieldGames.mfg_HJBSol.hjb
#print axioms BFY.MeanFieldGames.mfg_HJBSol.terminal
#print axioms BFY.MeanFieldGames.mfg_hjb_drift
#print axioms BFY.MeanFieldGames.mfg_integrable_u0
#print axioms BFY.MeanFieldGames.mfg_verification_eq
#print axioms BFY.MeanFieldGames.mfg_verification_le
#print axioms BFY.MeanFieldGames.mfg_integral_u0_eq
#print axioms BFY.MeanFieldGames.eq_3_10
#print axioms BFY.MeanFieldGames.mfg_IsEquilibrium
#print axioms BFY.MeanFieldGames.eq_3_11
#print axioms BFY.MeanFieldGames.mfg_Hx
#print axioms BFY.MeanFieldGames.mfg_SMPReg
#print axioms BFY.MeanFieldGames.mfg_SMPReg.mk
#print axioms BFY.MeanFieldGames.mfg_SMPReg.deriv_xxx
#print axioms BFY.MeanFieldGames.mfg_SMPReg.deriv_xt
#print axioms BFY.MeanFieldGames.mfg_SMPReg.deriv_tx
#print axioms BFY.MeanFieldGames.mfg_SMPReg.cont_xt
#print axioms BFY.MeanFieldGames.mfg_SMPReg.cont_xxx
#print axioms BFY.MeanFieldGames.mfg_SMPReg.bdd_xt
#print axioms BFY.MeanFieldGames.mfg_SMPReg.bdd_xxx
#print axioms BFY.MeanFieldGames.mfg_SMPReg.f_x
#print axioms BFY.MeanFieldGames.mfg_SMPReg.g_x
#print axioms BFY.MeanFieldGames.mfg_SMPReg.sig_x
#print axioms BFY.MeanFieldGames.mfg_SMPReg.h_x
#print axioms BFY.MeanFieldGames.mfg_hjb_dx
#print axioms BFY.MeanFieldGames.mfg_smp
#print axioms BFY.MeanFieldGames.eq_3_12
#print axioms BFY.MeanFieldGames.eq_3_14
#print axioms BFY.MeanFieldGames.eq_3_15
#print axioms BFY.MeanFieldGames.mfg_ex2Model
#print axioms BFY.MeanFieldGames.eq_3_16
#print axioms BFY.MeanFieldGames.mfg_moment_eq
#print axioms BFY.MeanFieldGames.eq_3_17
#print axioms BFY.MeanFieldGames.eq_3_18
#print axioms BFY.MeanFieldGames.mfg_cosModel
#print axioms BFY.MeanFieldGames.mfg_cosV
#print axioms BFY.MeanFieldGames.mfg_cosX
#print axioms BFY.MeanFieldGames.mfg_cos_min
#print axioms BFY.MeanFieldGames.mfg_cos_ham
#print axioms BFY.MeanFieldGames.mfg_cos_ham_deriv
#print axioms BFY.MeanFieldGames.mfg_cos_hjbSol
#print axioms BFY.MeanFieldGames.mfg_cos_smpReg
#print axioms BFY.MeanFieldGames.mfg_cos_state
#print axioms BFY.MeanFieldGames.mfg_bmPath_props
#print axioms BFY.MeanFieldGames.mfg_cos_verification_bmPath
#print axioms BFY.MeanFieldGames.mfg_cos_equilibrium_bmPath
#print axioms BFY.MeanFieldGames.mfg_cos_smp_bmPath
#print axioms BFY.MeanFieldGames.mfg_cos_ex2_bmPath
