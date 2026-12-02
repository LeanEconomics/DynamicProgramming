/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import BFYFramework.Diffusion
import BFYFiniteStateMFG.MeanFieldTypeControl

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
