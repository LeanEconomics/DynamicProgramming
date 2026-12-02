/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import BFYFiniteStateMFG.Model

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
