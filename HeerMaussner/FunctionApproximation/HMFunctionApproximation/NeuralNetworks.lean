/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Neural networks

HM, §13.9.5, pp. 788–789. The text defines the networks and the sigmoid and makes no claim
beyond the remark that networks are efficient functional forms (cited from the literature); no
approximation or convergence result is claimed, so only the definitions and the elementary
properties of the sigmoid are formalised.

* The single-layer network `Φ(a, x) = h(∑ᵢ aᵢ g(xᵢ))` (`nnSingle`) and the single hidden-layer
  feed-forward network `Φ(a, b, x) = h(∑ⱼ bⱼ G(∑ᵢ aᵢⱼ g(xᵢ)))` (`nnHidden`); with one hidden unit,
  `b = 1` and `G = id` the latter is the former (`nn_hidden_one`).
* The sigmoid `G(x) = 1/(1 + e^{−x})` (`nnSigmoid`): values in `(0, 1)` (`nn_sigmoid_mem`),
  `G(−x) = 1 − G(x)` (`nn_sigmoid_neg`), `G′ = G(1 − G)` (`nn_sigmoid_deriv`), strictly
  increasing (`nn_sigmoid_strictMono`), `G(0) = 1/2` (`nn_sigmoid_zero`).
-/

namespace HM.FunctionApproximation

open Real

/-- HM, p. 788: the single-layer network `Φ(a, x) = h(∑ᵢ aᵢ g(xᵢ))`. -/
noncomputable def nnSingle {n : ℕ} (h g : ℝ → ℝ) (a x : Fin n → ℝ) : ℝ :=
  h (∑ i, a i * g (x i))

/-- HM, p. 788: the single hidden-layer feed-forward network
`Φ(a, b, x) = h(∑ⱼ bⱼ G(∑ᵢ aᵢⱼ g(xᵢ)))`. -/
noncomputable def nnHidden {n m : ℕ} (h g G : ℝ → ℝ) (a : Fin n → Fin m → ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  h (∑ j, b j * G (∑ i, a i j * g (x i)))

/-- With one hidden unit, weight `b = 1` and `G = id`, the hidden-layer network is the
single-layer network. -/
theorem nn_hidden_one {n : ℕ} (h g : ℝ → ℝ) (a : Fin n → ℝ) (x : Fin n → ℝ) :
    nnHidden h g id (fun i _ => a i) (fun _ : Fin 1 => 1) x = nnSingle h g a x := by
  simp [nnHidden, nnSingle]

/-- HM, p. 788: the sigmoid activation `G(x) = 1/(1 + e^{−x})`. -/
noncomputable def nnSigmoid (x : ℝ) : ℝ := 1 / (1 + exp (-x))

/-- The sigmoid takes values in `(0, 1)`. -/
theorem nn_sigmoid_mem (x : ℝ) : nnSigmoid x ∈ Set.Ioo (0 : ℝ) 1 := by
  have h : 0 < exp (-x) := exp_pos _
  unfold nnSigmoid
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith

/-- `G(−x) = 1 − G(x)`. -/
theorem nn_sigmoid_neg (x : ℝ) : nnSigmoid (-x) = 1 - nnSigmoid x := by
  have h : 0 < exp (-x) := exp_pos _
  have hx : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  unfold nnSigmoid
  rw [neg_neg]
  field_simp
  nlinarith [exp_pos x]

/-- `G(0) = 1/2`. -/
theorem nn_sigmoid_zero : nnSigmoid 0 = 1 / 2 := by norm_num [nnSigmoid]

/-- `G′(x) = G(x)(1 − G(x))`. -/
theorem nn_sigmoid_deriv (x : ℝ) :
    HasDerivAt nnSigmoid (nnSigmoid x * (1 - nnSigmoid x)) x := by
  have h : 0 < 1 + exp (-x) := by positivity
  have hd : HasDerivAt (fun y => 1 + exp (-y)) (-exp (-x)) x := by
    have := ((hasDerivAt_neg x).exp).const_add 1
    simpa using this
  have := hd.inv h.ne'
  have e : nnSigmoid = fun y => (1 + exp (-y))⁻¹ := by funext y; simp [nnSigmoid]
  rw [e]
  convert this using 1
  field_simp
  ring

/-- The sigmoid is strictly increasing. -/
theorem nn_sigmoid_strictMono : StrictMono nnSigmoid := by
  intro x y hxy
  unfold nnSigmoid
  have hx : 0 < 1 + exp (-x) := by positivity
  have hy : 0 < 1 + exp (-y) := by positivity
  have : exp (-y) < exp (-x) := exp_lt_exp.mpr (by linarith)
  rw [div_lt_div_iff₀ hx hy]
  linarith

end HM.FunctionApproximation
