import BFYMeanFieldGames.Examples
import Mathlib.Analysis.Calculus.ParametricIntegral
import BFYFiniteStateMFG.MeanFieldTypeControl
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import BFYFiniteStateMFG.Examples
import Mathlib.Analysis.ODE.Gronwall
import BFYRiccatiODE.Scalar
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# First variations in `m` of moment functionals (4.1), (4.24)–(4.25), Example 4

Bensoussan, Frehse and Yam (2013), Sections 4.1, 4.3 and 4.4, pp. 15, 22–24, at level (a).

The book assumes (4.1) that `m ↦ f(x, m, v)` is differentiable in `m` with a derivative kernel
`∂f/∂m(x, m, v)(ξ)`: `d/dθ f(x, m + θm̃, v)|₀ = ∫ ∂f/∂m(x, m, v)(ξ) m̃(ξ) dξ`. For the moment
models of the chapter the kernel is explicit. The directional derivative of a moment functional
is `eq_3_16` of the Chapter 3 project (imported); here it is put in the kernel form of (4.1).

* **The kernel of a moment functional** (`var_moment_kernel`): for `m ↦ F(∫φ m)` the kernel is
  `ξ ↦ DF(∫φm)(φ(ξ))`, i.e. `∂f/∂m(x, m, v)(ξ) = ∂f/∂η(x, ∫φm, v) · φ(ξ)` (Example 4, p. 22).
* **The mean field term of (4.24)–(4.25)** (`eq_4_25_kernel`, `eq_4_25_source`, `eq_4_25_ham`):
  for `f(x, m, v) = f(x, v) + F(∫ξ m)` the kernel is `ξ ↦ DF(∫ξm)(ξ) = ∑_k ∂F/∂η_k ξ_k`; integrated
  against a probability density it gives the term `∑_k ∂F/∂η_k(∫ξm) x_k` of (4.25); and the
  Hamiltonian is `H(x, m, q) = H(x, q) + F(∫ξm)` (p. 24).
* **Example 4, the mixed derivatives** (`eq_4_21_dxdm`): `∂²f/∂x∂m(ξ, m, v)(x) =
  ∂φ/∂x(x) ∂f/∂η(ξ, ∫φm, v)` is the `x`-derivative of the kernel; and the book's warning (p. 22)
  that `∂²f/∂m∂x ≠ ∂²f/∂x∂m` (`var_cross_ne`, an explicit Example 4 instance).
* **The expectation over an independent copy** (`var_integral_hasDerivAt`, `var_expect_hasDerivAt`):
  `x ↦ ∫ k(ξ, x) m(dξ)` is differentiable with derivative `∫ ∂ₓk(ξ, x) m(dξ)` when `∂ₓk` is
  bounded; with `m = P_{X(t)}` this is `E[∂ₓk(X(t), x)]`, the notation
  `E[∂²H/∂x∂m(X(t), P_{X(t)}, V(t), Y(t))](x)` of (4.19).

Departures: integrals against a measure `μ` on any measurable space with densities `m, m̃`
(`φ` vector valued); `∂f/∂m` is given by its action on directions, as in (4.1).
-/

namespace BFY.MeanFieldTypeControl

open MeasureTheory

/-- BFY, (4.1) and Example 4, pp. 15, 22 [level (a)]: **the derivative kernel of a moment
functional**. For densities `m, m̃` with `mφ`, `m̃φ` integrable and `F` differentiable at `∫φm`,
`d/dθ F(∫φ(m + θm̃))|₀ = ∫ m̃(ξ) DF(∫φm)(φ(ξ)) dξ`: in the notation of (4.1),
`∂/∂m F(∫φm)(ξ) = DF(∫φm)(φ(ξ))` (for scalar `η`: `∂f/∂η(x, ∫φm, v) φ(ξ)`). -/
theorem var_moment_kernel {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {φ : α → E} {m mt : α → ℝ}
    (hm : Integrable (fun ξ => m ξ • φ ξ) μ) (hmt : Integrable (fun ξ => mt ξ • φ ξ) μ)
    {F : E → ℝ} {F' : E →L[ℝ] ℝ} (hF : HasFDerivAt F F' (∫ ξ, m ξ • φ ξ ∂μ)) :
    HasDerivAt (fun θ : ℝ => F (∫ ξ, (m ξ + θ * mt ξ) • φ ξ ∂μ))
      (∫ ξ, mt ξ * F' (φ ξ) ∂μ) 0 := by
  have h := BFY.MeanFieldGames.eq_3_16 hm hmt hF
  have e : F' (∫ ξ, mt ξ • φ ξ ∂μ) = ∫ ξ, mt ξ * F' (φ ξ) ∂μ := by
    rw [← F'.integral_comp_comm hmt]
    simp only [map_smul, smul_eq_mul]
  rw [e] at h
  exact h

/-- BFY, (4.24)–(4.25), p. 24 [level (a)]: **the kernel of the mean term**. For
`f(x, m, v) = f(x, v) + F(∫ξ m(ξ) dξ)` on `ℝⁿ` (here any complete normed space `E`), the
derivative kernel is `∂f/∂m(x, m, v)(ξ) = DF(∫ξm)(ξ) = ∑_k ∂F/∂η_k(∫ξm) ξ_k`. -/
theorem eq_4_25_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] {μ : Measure E} {m mt : E → ℝ}
    (hm : Integrable (fun ξ => m ξ • ξ) μ) (hmt : Integrable (fun ξ => mt ξ • ξ) μ)
    {F : E → ℝ} {F' : E →L[ℝ] ℝ} (hF : HasFDerivAt F F' (∫ ξ, m ξ • ξ ∂μ)) (f₀ : ℝ) :
    HasDerivAt (fun θ : ℝ => f₀ + F (∫ ξ, (m ξ + θ * mt ξ) • ξ ∂μ))
      (∫ ξ, mt ξ * F' ξ ∂μ) 0 :=
  (var_moment_kernel (φ := id) hm hmt hF).const_add f₀

/-- BFY, (4.25), p. 24 [level (a)]: **the source term of (4.25)**. The nonlocal term
`∫ ∂f/∂m(ξ, m, v̂(ξ))(x) m(ξ) dξ` of (4.6), (4.12), with the kernel `DF(∫ξm)(x)` of
`eq_4_25_kernel` (which does not depend on `ξ`), is `DF(∫ξm)(x) = ∑_k ∂F/∂η_k(∫ξm) x_k` for a
probability density `m`; likewise for `Φ` in the terminal condition. -/
theorem eq_4_25_source {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E} {m : E → ℝ} (hm1 : ∫ ξ, m ξ ∂μ = 1) (F' : E →L[ℝ] ℝ) (x : E) :
    ∫ ξ, m ξ * F' x ∂μ = F' x := by
  rw [integral_mul_const, hm1, one_mul]

/-- BFY, p. 24 [level (a)]: **the Hamiltonian of (4.24)**: if `v̂` attains
`H(x, q) = inf_v (f(x, v) + q g(x, v))`, then with the mean term added,
`H(x, m, q) = inf_v (f(x, v) + F(∫ξm) + q g(x, v)) = H(x, q) + F(∫ξm)`, attained at the same
`v̂`. -/
theorem eq_4_25_ham {W : Type*} {L₀ : W → ℝ} {vh : W} (hmin : ∀ v, L₀ vh ≤ L₀ v) (c : ℝ) :
    ⨅ v, (L₀ v + c) = (⨅ v, L₀ v) + c := by
  have h1 : ⨅ v, (L₀ v + c) = L₀ vh + c :=
    IsLeast.csInf_eq ⟨⟨vh, rfl⟩, fun _ ⟨v, hv⟩ => hv ▸ add_le_add_left (hmin v) c⟩
  have h2 : ⨅ v, L₀ v = L₀ vh := IsLeast.csInf_eq ⟨⟨vh, rfl⟩, fun _ ⟨v, hv⟩ => hv ▸ hmin v⟩
  rw [h1, h2]

/-- BFY, Example 4, p. 23 [level (a)]: **the mixed derivative `∂²f/∂x∂m`**. The kernel of
`m ↦ f(ξ, ∫φm, v)` at `x` is `∂f/∂η(ξ, ∫φm, v) φ(x)` (`var_moment_kernel`); its derivative in
`x` is `∂²f/∂x∂m(ξ, m, v)(x) = ∂φ/∂x(x) ∂f/∂η(ξ, ∫φm, v)`. The same computation gives the
`∂²g/∂x∂m` and `∂²h/∂x∂m` formulas with `χ`, `ψ`. -/
theorem eq_4_21_dxdm {φ φ' : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (φ' x) x) (fη : ℝ) (x : ℝ) :
    HasDerivAt (fun y => fη * φ y) (φ' x * fη) x :=
  ((hφ x).const_mul fη).congr_deriv (mul_comm _ _)

/-- BFY, p. 22 [level (a)]: **`∂²f/∂m∂x ≠ ∂²f/∂x∂m`**, in an Example 4 instance:
`f(x, m, v) = x ∫ζ² m(ζ) dζ` (`f(x, η, v) = xη`, `φ(ζ) = ζ²`). The derivative in `x` of the
kernel `∂f/∂m(ξ, m, v)(x) = ξx²` is `∂²f/∂x∂m(ξ, m, v)(x) = 2ξx`; the kernel of
`m ↦ ∂f/∂x(ξ, m, v) = ∫ζ²m` is `∂²f/∂m∂x(ξ, m, v)(x) = x²`. At `ξ = 0`, `x = 1`: `0 ≠ 1`. -/
theorem var_cross_ne :
    (∀ ξ x : ℝ, HasDerivAt (fun y => ξ * y ^ 2) (2 * ξ * x) x) ∧
    (∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) (ζ m mt : α → ℝ),
      Integrable (fun a => m a * ζ a ^ 2) μ → Integrable (fun a => mt a * ζ a ^ 2) μ →
      HasDerivAt (fun θ : ℝ => ∫ a, (m a + θ * mt a) * ζ a ^ 2 ∂μ)
        (∫ a, mt a * ζ a ^ 2 ∂μ) 0) ∧
    2 * (0 : ℝ) * 1 ≠ (1 : ℝ) ^ 2 := by
  refine ⟨fun ξ x => ?_, fun μ ζ m mt hm hmt => ?_, by norm_num⟩
  · have h := ((hasDerivAt_pow 2 x).const_mul ξ)
    exact h.congr_deriv (by push_cast; ring)
  · have e : (fun θ : ℝ => ∫ a, (m a + θ * mt a) * ζ a ^ 2 ∂μ) =
        fun θ => (∫ a, m a * ζ a ^ 2 ∂μ) + θ * ∫ a, mt a * ζ a ^ 2 ∂μ := by
      funext θ
      have h1 : (fun a => (m a + θ * mt a) * ζ a ^ 2) =
          fun a => m a * ζ a ^ 2 + θ * (mt a * ζ a ^ 2) := by
        funext a
        ring
      rw [h1, integral_add hm (hmt.const_mul θ), integral_const_mul]
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∫ a, mt a * ζ a ^ 2 ∂μ)).const_add
      (∫ a, m a * ζ a ^ 2 ∂μ)

/-- BFY, (4.19), p. 22 [level (a)]: **differentiating the nonlocal term in `x`**. For a finite
measure `μ` (the law `m(t)`) and a kernel `k(ξ, x)` (e.g. `∂H/∂m(ξ, m, Du(ξ))(x)`), integrable in
`ξ`, differentiable in `x` with a bounded measurable derivative `∂ₓk`,
`d/dx ∫ k(ξ, x) μ(dξ) = ∫ ∂ₓk(ξ, x) μ(dξ)`. -/
theorem var_integral_hasDerivAt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {k kx : α → ℝ → ℝ} {C : ℝ} (hk : ∀ x, Integrable (fun ξ => k ξ x) μ)
    (hkx : ∀ x, AEStronglyMeasurable (fun ξ => kx ξ x) μ) (hb : ∀ ξ x, |kx ξ x| ≤ C)
    (hd : ∀ ξ x, HasDerivAt (k ξ) (kx ξ x) x) (x : ℝ) :
    HasDerivAt (fun y => ∫ ξ, k ξ y ∂μ) (∫ ξ, kx ξ x ∂μ) x :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun y ξ => k ξ y)
    (F' := fun y ξ => kx ξ y) (bound := fun _ => C) Filter.univ_mem
    (Filter.Eventually.of_forall fun y => (hk y).aestronglyMeasurable) (hk x) (hkx x)
    (ae_of_all _ fun ξ y _ => by rw [Real.norm_eq_abs]; exact hb ξ y)
    (integrable_const C) (ae_of_all _ fun ξ y _ => hd ξ y)).2

/-- BFY, (4.19), pp. 21–22 [level (a)]: **the expectation over an independent copy**. With
`m(t) = P_{X(t)}` the nonlocal term `∫ k(ξ, x) m(t)(dξ)` is `E[k(X(t), x)]` and its
`x`-derivative is `E[∂ₓk(X(t), x)]`: the book's `E[∂²H/∂x∂m(X(t), P_{X(t)}, V(t), Y(t))](x)`,
the expectation taken in the first argument with `x` a parameter. -/
theorem var_expect_hasDerivAt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {k kx : ℝ → ℝ → ℝ} {C : ℝ}
    (hk : ∀ x, Integrable (fun ξ => k ξ x) (P.map X))
    (hkc : ∀ x, Continuous fun ξ => k ξ x) (hkxc : ∀ x, Continuous fun ξ => kx ξ x)
    (hb : ∀ ξ x, |kx ξ x| ≤ C) (hd : ∀ ξ x, HasDerivAt (k ξ) (kx ξ x) x) (x : ℝ) :
    (∀ y, ∫ ξ, k ξ y ∂(P.map X) = ∫ ω, k (X ω) y ∂P) ∧
    HasDerivAt (fun y => ∫ ω, k (X ω) y ∂P) (∫ ω, kx (X ω) x ∂P) x := by
  have hmap : ∀ y, ∫ ξ, k ξ y ∂(P.map X) = ∫ ω, k (X ω) y ∂P := fun y =>
    integral_map hX.aemeasurable (hkc y).aestronglyMeasurable
  have hmapx : ∫ ξ, kx ξ x ∂(P.map X) = ∫ ω, kx (X ω) x ∂P :=
    integral_map hX.aemeasurable (hkxc x).aestronglyMeasurable
  refine ⟨hmap, ?_⟩
  have h := var_integral_hasDerivAt hk (fun y => (hkxc y).aestronglyMeasurable) hb hd x
  rw [hmapx] at h
  simp only [hmap] at h
  exact h

end BFY.MeanFieldTypeControl

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The derivative of the policy evaluation (4.16) and "(4.5) = (4.17)"

Bensoussan, Frehse and Yam (2013), Section 4.2, pp. 18–19, at level (a) in the finite-state
setting of the tool project `FiniteStateMFG` (scalar action `v ∈ ℝ`, first variations given as
functions `DmQ, DvQ, Dmf, Dvf, Dmh` as there).

The finite-state forms of (4.4), (4.5), (4.6), (4.7), (4.10), (4.14)–(4.15) and the
cost-difference identity of p. 20 are imported from `FiniteStateMFG`
(`BFY.FiniteStateMFG.fsm_IsLinFP`, `fsm_gateaux`, `fsm_adjCost`, `eq_4_5`, `eq_4_7`, `eq_4_10`,
`eq_4_15`, `fsm_cost_difference`). This module adds what the tool project deferred:

* **(4.16)** (`oa_tildeCost`, `oa_tildeTerminal`, `eq_4_16`): the derivative `ũ` of the policy
  evaluation `u_{v̂ + θṽ}` of (4.14) solves the linear backward equation
  `−ũ̇ = A ũ + c̃`, `ũ(T)_x = ∑_ξ ∂h(x, m(T))/∂m(ξ) m̃_ξ(T)`, with `A` the generator of `v̂` and
  `c̃_x = ∑_y (∑_ξ ∂Q(x)(y)/∂m(ξ) m̃_ξ + ∂Q(x)(y)/∂v ṽ_x) u_y + ∑_ξ ∂f(x)/∂m(ξ) m̃_ξ +
  ∂f(x)/∂v ṽ_x` (`u = u_{v̂}`): the finite-state form of the book's
  `−(∫∂g/∂m m̃ + ∂g/∂v v)·Du_{v̂}` and `∫∂f/∂m m̃ + ∂f/∂v v` terms. It exists (`eq_4_16`).
* **(4.17) = (4.5)** (`eq_4_17`), "left to the reader": the Gâteaux expression (4.5) equals
  `∑_x ũ_x(0) m₀(x)`. The proof pairs `m` with `ũ` and `m̃` with `u_{v̂}` (two duality identities
  `fsm_duality`) and regroups.

* **(4.8), (4.13) and "this requires convexity" (p. 19)** (`eq_4_8`, `oa_convexity_needed`):
  the first-order condition `∂L/∂v(v̂) = 0` (4.7) makes `v̂` a minimiser of `L(x, m, ·, Du)`, so
  `v̂ = v̂(x, m, Du)`, when `L` is convex in `v`; without convexity it does not (`L(v) = −v²`).

As in `FiniteStateMFG`, the differentiability of `θ ↦ u_{v̂+θṽ}` (the passage (4.14) → (4.16)) is
not proved: (4.16) is the equation the book writes for `ũ`, and (4.17) is the identity between
the two expressions, which is the content of "(4.5) and (4.17) coincide".
-/

namespace BFY.MeanFieldTypeControl

open Set MeasureTheory Matrix
open BFY.FiniteStateMFG

variable {X : Type*} [Fintype X]

/-- BFY, (4.16), p. 19 [level (a)]: finite-state form: the source term of the equation for `ũ`,
`c̃_x = ∑_y (∑_ξ ∂Q(x, m, v̂)(y)/∂m(ξ) m̃_ξ + ∂Q(x, m, v̂)(y)/∂v ṽ_x) u_y +
∑_ξ ∂f(x, m, v̂)/∂m(ξ) m̃_ξ + ∂f(x, m, v̂)/∂v ṽ_x`, with `u = u_{v̂}` the policy evaluation. -/
def oa_tildeCost (DmQ : X → (X → ℝ) → ℝ → X → X → ℝ) (DvQ : X → (X → ℝ) → ℝ → X → ℝ)
    (Dmf : X → (X → ℝ) → ℝ → X → ℝ) (Dvf : X → (X → ℝ) → ℝ → ℝ) (m vh vt mt u : X → ℝ) :
    X → ℝ :=
  fun x => ∑ y, (∑ ξ, DmQ x m (vh x) y ξ * mt ξ + DvQ x m (vh x) y * vt x) * u y +
    ∑ ξ, Dmf x m (vh x) ξ * mt ξ + Dvf x m (vh x) * vt x

/-- BFY, (4.16), p. 19 [level (a)]: finite-state form: the terminal value
`ũ(x, T) = ∑_ξ ∂h(x, m(T))/∂m(ξ) m̃_ξ(T)`. -/
def oa_tildeTerminal (Dmh : X → (X → ℝ) → X → ℝ) (m mt : X → ℝ) : X → ℝ :=
  fun x => ∑ ξ, Dmh x m ξ * mt ξ

/-- BFY, (4.16), p. 19 [level (a)]: finite-state form: **existence of `ũ`**. For continuous
data the linear backward equation `−ũ̇ = A_{v̂}(m) ũ + c̃`, `ũ(T) = ∑_ξ ∂h/∂m(ξ) m̃_ξ(T)` has a
solution on `[0, T]`. -/
theorem eq_4_16 (M : fsm_Model X ℝ) (DmQ : X → (X → ℝ) → ℝ → X → X → ℝ)
    (DvQ : X → (X → ℝ) → ℝ → X → ℝ) (Dmf : X → (X → ℝ) → ℝ → X → ℝ)
    (Dvf : X → (X → ℝ) → ℝ → ℝ) (Dmh : X → (X → ℝ) → X → ℝ) {T : ℝ} (hT : 0 ≤ T)
    {m vh vt mt u : ℝ → X → ℝ}
    (hA : ∀ x y, ContinuousOn (fun t => fsm_gen M (m t) (vh t) x y) (Icc 0 T))
    (hc : ∀ x, ContinuousOn
      (fun t => oa_tildeCost DmQ DvQ Dmf Dvf (m t) (vh t) (vt t) (mt t) (u t) x) (Icc 0 T)) :
    ∃ ut : ℝ → X → ℝ, ut T = oa_tildeTerminal Dmh (m T) (mt T) ∧
      fsm_IsSol (fsm_bwField (fun t => fsm_gen M (m t) (vh t))
        (fun t => oa_tildeCost DmQ DvQ Dmf Dvf (m t) (vh t) (vt t) (mt t) (u t))) T ut :=
  fsm_bw_exists hT hA hc _

/-- BFY, (4.17), p. 19 [level (a)]: finite-state form: **"(4.5) and (4.17) coincide"**. Let `m`
solve the forward equation of `v̂`, `u = u_{v̂}` the policy evaluation (4.14)
(`−u̇ = A u + f(·, m, v̂)`, `u(T) = h(·, m(T))`), `m̃` the linearised equation (4.4) and `ũ` the
equation (4.16). Then the Gâteaux expression (4.5) equals `∑_x ũ_x(0) m_x(0)`. -/
theorem eq_4_17 (M : fsm_Model X ℝ) (DmQ : X → (X → ℝ) → ℝ → X → X → ℝ)
    (DvQ : X → (X → ℝ) → ℝ → X → ℝ) (Dmf : X → (X → ℝ) → ℝ → X → ℝ)
    (Dvf : X → (X → ℝ) → ℝ → ℝ) (Dmh : X → (X → ℝ) → X → ℝ) {T : ℝ} (hT : 0 ≤ T)
    {m vh vt mt u ut : ℝ → X → ℝ}
    (hm : fsm_IsSol (fsm_fpField (fun t => fsm_gen M (m t) (vh t))) T m)
    (hu : fsm_IsSol (fsm_bwField (fun t => fsm_gen M (m t) (vh t))
      (fun t x => M.f x (m t) (vh t x))) T u)
    (huT : u T = fun x => M.h x (m T))
    (hmt : fsm_IsLinFP M DmQ DvQ T m vh vt mt)
    (hut : fsm_IsSol (fsm_bwField (fun t => fsm_gen M (m t) (vh t))
      (fun t => oa_tildeCost DmQ DvQ Dmf Dvf (m t) (vh t) (vt t) (mt t) (u t))) T ut)
    (hutT : ut T = oa_tildeTerminal Dmh (m T) (mt T))
    (hi1 : IntervalIntegrable
      (fun t => m t ⬝ᵥ oa_tildeCost DmQ DvQ Dmf Dvf (m t) (vh t) (vt t) (mt t) (u t)) volume 0 T)
    (hi2 : IntervalIntegrable (fun t => fsm_gateauxRun M Dmf Dvf (m t) (vh t) (vt t) (mt t))
      volume 0 T) :
    fsm_gateaux M Dmf Dvf Dmh T m vh vt mt = m 0 ⬝ᵥ ut 0 := by
  set A : ℝ → Matrix X X ℝ := fun t => fsm_gen M (m t) (vh t) with hAdef
  set ct : ℝ → X → ℝ := fun t => oa_tildeCost DmQ DvQ Dmf Dvf (m t) (vh t) (vt t) (mt t) (u t)
    with hctdef
  set r : ℝ → X → ℝ := fun t => mt t ᵥ* fsm_mKernel DmQ (m t) (vh t) +
    fsm_vForcing DvQ (m t) (vh t) (vt t) with hrdef
  set f₀ : ℝ → X → ℝ := fun t x => M.f x (m t) (vh t x) with hf₀
  -- the pointwise identity: `gateauxRun = ⟨m, c̃⟩ − (⟨r, u⟩ − ⟨m̃, f⟩)`
  have hpt : ∀ t, fsm_gateauxRun M Dmf Dvf (m t) (vh t) (vt t) (mt t) =
      m t ⬝ᵥ ct t - (r t ⬝ᵥ u t - mt t ⬝ᵥ f₀ t) := by
    intro t
    simp only [hctdef, hrdef, hf₀, fsm_gateauxRun, oa_tildeCost, fsm_mKernel, fsm_vForcing,
      dotProduct, vecMul, Pi.add_apply, Matrix.of_apply, Finset.sum_add_distrib, add_mul,
      Finset.mul_sum, Finset.sum_mul, mul_add]
    have e1 : ∑ x, ∑ y, ∑ ξ, m t x * (DmQ x (m t) (vh t x) y ξ * mt t ξ * u t y) =
        ∑ y, ∑ ξ, ∑ x, mt t ξ * (m t x * DmQ x (m t) (vh t x) y ξ) * u t y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun x _ => by ring
    have e2 : ∑ x, ∑ y, m t x * (DvQ x (m t) (vh t x) y * vt t x * u t y) =
        ∑ y, ∑ x, m t x * DvQ x (m t) (vh t x) y * vt t x * u t y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    have e3 : ∑ x, M.f x (m t) (vh t x) * mt t x = ∑ x, mt t x * M.f x (m t) (vh t x) :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    have e4 : ∑ x, Dvf x (m t) (vh t x) * vt t x * m t x =
        ∑ x, m t x * (Dvf x (m t) (vh t x) * vt t x) :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [e1, e2, e3, e4]
    ring
  -- duality for `m` and `ũ`
  have hm' : ∀ t ∈ Icc 0 T, HasDerivWithinAt m (m t ᵥ* A t + (fun _ => (0 : X → ℝ)) t)
      (Icc 0 T) t := by
    intro t ht
    simpa [fsm_fpField] using hm t ht
  have hd1 := fsm_duality hT hm' hut (by
    simp only [zero_dotProduct, zero_sub]
    exact hi1.neg)
  simp only [zero_dotProduct, zero_sub] at hd1
  -- duality for `m̃` and `u`
  have hmt' : ∀ t ∈ Icc 0 T, HasDerivWithinAt mt (mt t ᵥ* A t + r t) (Icc 0 T) t := by
    intro t ht
    have h := hmt.2 t ht
    simp only [vecMul_add] at h
    convert h using 1
    simp only [hrdef, hAdef]
    abel
  have hi3 : IntervalIntegrable (fun t => r t ⬝ᵥ u t - mt t ⬝ᵥ f₀ t) volume 0 T := by
    have h := hi1.sub hi2
    refine h.congr ?_
    intro t _
    simp only [hpt]
    ring
  have hd2 := fsm_duality hT hmt' hu hi3
  rw [hmt.1, zero_dotProduct, sub_zero, huT] at hd2
  -- assemble
  have hint : (∫ t in (0)..T, fsm_gateauxRun M Dmf Dvf (m t) (vh t) (vt t) (mt t)) =
      (∫ t in (0)..T, m t ⬝ᵥ ct t) - ∫ t in (0)..T, (r t ⬝ᵥ u t - mt t ⬝ᵥ f₀ t) := by
    rw [← intervalIntegral.integral_sub hi1 hi3]
    exact intervalIntegral.integral_congr fun t _ => hpt t
  rw [intervalIntegral.integral_neg] at hd1
  have hterm : ∑ x, (M.h x (m T) * mt T x + m T x * ∑ ξ, Dmh x (m T) ξ * mt T ξ) =
      mt T ⬝ᵥ (fun x => M.h x (m T)) + m T ⬝ᵥ ut T := by
    rw [hutT]
    simp only [oa_tildeTerminal, dotProduct, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [fsm_gateaux, hint, hterm, hd2]
  linarith

/-- BFY, (4.8) and (4.13), pp. 17–18, and p. 19 [level (a)]: **with convexity the first-order
condition gives the minimum**: if `v ↦ L(x, m, v, q)` is convex and `∂L/∂v(x, m, v̂, q) = 0`
((4.7)), then `v̂` minimises `L(x, m, ·, q)`, i.e. `v̂ = v̂(x, m, q)` is a selection of minimisers
(scalar control). -/
theorem eq_4_8 {L : ℝ → ℝ} {vh : ℝ} (hc : ConvexOn ℝ univ L) (hd : HasDerivAt L 0 vh) :
    ∀ v, L vh ≤ L v := by
  intro v
  rcases lt_trichotomy vh v with h | h | h
  · have := hc.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · rw [h]
  · have := hc.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    linarith

/-- BFY, p. 19 [level (a)]: **"This requires convexity"**: without convexity the first-order
condition does not give a minimum: `L(v) = −v²` has `L'(0) = 0` but `L(1) < L(0)`. -/
theorem oa_convexity_needed :
    HasDerivAt (fun v : ℝ => -v ^ 2) 0 0 ∧ (fun v : ℝ => -v ^ 2) 1 < (fun v : ℝ => -v ^ 2) 0 := by
  refine ⟨?_, by norm_num⟩
  exact ((hasDerivAt_pow 2 (0 : ℝ)).neg).congr_deriv (by norm_num)

end BFY.MeanFieldTypeControl

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Dividing by `ε`: little-o remainders, the Jensen-gap estimate (4.32), the equilibrium HJB (4.33)

Bensoussan, Frehse and Yam (2013), Sections 4.2 and 4.4, pp. 20, 26–28.

The spike arguments of the chapter (p. 20 and pp. 26–28) end with "divide by `ε` and let
`ε → 0`". That step needs the remainder to be `o(ε)`. In (4.32) and the two displays after it
(pp. 27–28) the book writes `+O(ε)`; with an `O(ε)` remainder the step proves nothing.

* **The limit step** (level (a)): if `0 ≤ εa + r(ε)` for small `ε > 0` and `r(ε)/ε → 0` then
  `a ≥ 0` (`jg_nonneg_of_littleO`); the average `ε⁻¹∫_t^{t+ε} φ` tends to `φ(t)` at a point of
  right continuity (`jg_avg_littleO`); hence `0 ≤ ∫_t^{t+ε} φ + r(ε)` with `r = o(ε)` gives
  `φ(t) ≥ 0` (`jg_spike_limit`), the step on p. 20.
* **The printed `O(ε)` does not suffice** (`jg_bigO_insufficient`): `a = −1`, `r(ε) = ε` has
  `|r(ε)| ≤ ε` and `0 ≤ εa + r(ε)`, yet `a < 0`.
* **A cubic Taylor bound** (`jg_taylor3`): `F ∈ C²` with `F''` `K`-Lipschitz gives
  `|F(z + δ) − F(z) − F'(z)δ − F''(z)δ²/2| ≤ K|δ|³`.
* **The Jensen-gap estimate (4.32)** (`eq_4_32`, level (a), scalar): if `Y_ε = y + Δ_ε` with
  `EΔ_ε = O(ε)`, `Var Δ_ε = 2εc + o(ε)` and `E|Δ_ε|³ = o(ε)`, then
  `E F(Y_ε) − F(E Y_ε) = εcF''(y) + o(ε)`. With `Δ_ε = Ψ(x(t + ε), t + ε; s) − Ψ(x, t; s)` and
  `c = aΨₓ²` this is (4.32) with the corrected remainder `o(ε)`.
* **Collecting the expansions and the equilibrium HJB (4.33)** (level (b), from the book's
  expansions taken as hypotheses with `o(ε)` remainders): `jg_collect` combines
  `J_{x,t}(v̄) = E V(x(t+ε), t+ε) + ε(f + F) − gap + o(ε)`, the Itô expansion of `E V` and
  `gap = εC + o(ε)`; `eq_4_33_of_spike` then gives `0 ≤ V_t + gV_x + aV_xx + f + F − C` for every
  `v`, equality at `v̂`, so `−V_t − aV_xx = H(x, V_x) + F(x) − C` with
  `C = a(∫_t^T F''(Ψ)Ψₓ² ds + Φ''(Ψ)Ψₓ²)`: the signs of (4.33).

Departures: the state is scalar (`n = 1`), so the double sums `∑ a_{ij} ∑ F_{kl} Ψ^k_i Ψ^l_j`
are `aF''Ψₓ²`; the moment conditions are hypotheses (connecting them to the SDE is the Itô
computation of p. 27).
-/

namespace BFY.MeanFieldTypeControl

open Filter Topology MeasureTheory Set

/-- BFY, p. 20 and p. 28 [level (a)]: **dividing by `ε` with an `o(ε)` remainder**: if
`0 ≤ εa + r(ε)` for all small `ε > 0` and `r(ε)/ε → 0`, then `a ≥ 0`. -/
theorem jg_nonneg_of_littleO {a : ℝ} {r : ℝ → ℝ} (h : ∀ᶠ ε in 𝓝[>] 0, 0 ≤ ε * a + r ε)
    (hr : Tendsto (fun ε => r ε / ε) (𝓝[>] 0) (𝓝 0)) : 0 ≤ a := by
  have h1 : Tendsto (fun ε => a + r ε / ε) (𝓝[>] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add hr
  have h2 : ∀ᶠ ε in 𝓝[>] 0, 0 ≤ a + r ε / ε := by
    filter_upwards [h, self_mem_nhdsWithin] with ε hε hpos
    have hpos' : (0 : ℝ) < ε := hpos
    have e : a + r ε / ε = (ε * a + r ε) / ε := by field_simp
    rw [e]
    exact div_nonneg hε hpos'.le
  exact ge_of_tendsto h1 h2

/-- BFY, (4.32), p. 27 [level (a)]: **the printed `O(ε)` remainder does not suffice**: there
are `a < 0` and `r` with `|r(ε)| ≤ ε` such that `0 ≤ εa + r(ε)` for every `ε > 0`. So
"dividing by `ε` and letting `ε → 0`" (p. 28) needs the remainders of (4.32) and of the two
displays after it to be `o(ε)`, as in `jg_nonneg_of_littleO`. -/
theorem jg_bigO_insufficient :
    ∃ (a : ℝ) (r : ℝ → ℝ), a < 0 ∧ (∀ ε, |r ε| ≤ 1 * |ε|) ∧ ∀ ε > 0, 0 ≤ ε * a + r ε :=
  ⟨-1, id, by norm_num, fun ε => by simp, fun ε _ => by simp⟩

/-- BFY, p. 20 [level (a)]: **the average over a shrinking interval**: if `φ` is right
continuous at `t` and integrable on `[t, t + ε]` for small `ε`, then
`∫_t^{t+ε} φ = εφ(t) + o(ε)`. -/
theorem jg_avg_littleO {φ : ℝ → ℝ} {t : ℝ} (hφ : ContinuousWithinAt φ (Ici t) t)
    (hint : ∀ᶠ ε in 𝓝[>] 0, IntervalIntegrable φ volume t (t + ε)) :
    Tendsto (fun ε => ((∫ s in t..t + ε, φ s) - ε * φ t) / ε) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨η, hη, hc⟩ := Metric.continuousWithinAt_iff.1 hφ (δ / 2) (half_pos hδ)
  filter_upwards [hint, Ioo_mem_nhdsGT hη] with ε hε hεη
  have hε0 : 0 < ε := hεη.1
  have hb : ∀ s ∈ uIoc t (t + ε), ‖φ s - φ t‖ ≤ δ / 2 := by
    intro s hs
    rw [uIoc_of_le (by linarith)] at hs
    have hs1 : s ∈ Ici t := le_of_lt hs.1
    have hd : dist s t < η := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2, hεη.2]
    exact (le_of_lt (hc hs1 hd))
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [intervalIntegral.integral_sub hε intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, add_sub_cancel_left, abs_of_pos hε0] at hn
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hε0, div_lt_iff₀ hε0]
  rw [Real.norm_eq_abs] at hn
  have : δ / 2 * ε < δ * ε := by nlinarith
  linarith

/-- BFY, p. 20 [level (a)]: **the spike limit**: if `0 ≤ ∫_t^{t+ε} φ + r(ε)` for small `ε > 0`
with `r(ε) = o(ε)`, and `φ` is right continuous at `t` (and locally integrable), then
`φ(t) ≥ 0`: "dividing by `ε` and letting `ε` go to `0`". -/
theorem jg_spike_limit {φ r : ℝ → ℝ} {t : ℝ} (hφ : ContinuousWithinAt φ (Ici t) t)
    (hint : ∀ᶠ ε in 𝓝[>] 0, IntervalIntegrable φ volume t (t + ε))
    (h : ∀ᶠ ε in 𝓝[>] 0, 0 ≤ (∫ s in t..t + ε, φ s) + r ε)
    (hr : Tendsto (fun ε => r ε / ε) (𝓝[>] 0) (𝓝 0)) : 0 ≤ φ t := by
  refine jg_nonneg_of_littleO (r := fun ε => (∫ s in t..t + ε, φ s) - ε * φ t + r ε) ?_ ?_
  · filter_upwards [h] with ε hε
    linarith
  · have h2 := (jg_avg_littleO hφ hint).add hr
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : ε ≠ 0 := ne_of_gt hε
    field_simp

/-- **A cubic Taylor bound**: if `F' = DF`, `F'' = DF'` and `F''` is `K`-Lipschitz, then
`|F(z + δ) − F(z) − F'(z)δ − F''(z)δ²/2| ≤ K|δ|³`. -/
theorem jg_taylor3 {F F' F'' : ℝ → ℝ} {K : ℝ} (hF : ∀ z, HasDerivAt F (F' z) z)
    (hF' : ∀ z, HasDerivAt F' (F'' z) z) (hK : ∀ a b, |F'' a - F'' b| ≤ K * |a - b|)
    (z δ : ℝ) : |F (z + δ) - F z - F' z * δ - F'' z * δ ^ 2 / 2| ≤ K * |δ| ^ 3 := by
  have hK0 : 0 ≤ K := by
    have h := hK 1 0
    norm_num at h
    exact (abs_nonneg _).trans h
  set S := uIcc (0 : ℝ) δ with hS
  have hSc : Convex ℝ S := convex_uIcc 0 δ
  have h0S : (0 : ℝ) ∈ S := left_mem_uIcc
  have hδS : δ ∈ S := right_mem_uIcc
  have habs : ∀ s ∈ S, |s| ≤ |δ| := by
    intro s hs
    rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
      exact h2
    · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
      linarith
  -- first derivative remainder `g₁(s) = F'(z + s) − F'(z) − F''(z)s`
  set g₁ : ℝ → ℝ := fun s => F' (z + s) - F' z - F'' z * s with hg₁
  have hg₁d : ∀ s, HasDerivAt g₁ (F'' (z + s) - F'' z) s := by
    intro s
    have h1 := HasDerivAt.comp_const_add z s (hF' (z + s))
    exact ((h1.sub_const (F' z)).sub ((hasDerivAt_id s).const_mul (F'' z))).congr_deriv
      (by ring)
  have hg₁b : ∀ s ∈ S, |g₁ s| ≤ K * |δ| * |δ| := by
    intro s hs
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g₁)
      (fun x _ => (hg₁d x).hasDerivWithinAt) (fun x hx => by
        rw [Real.norm_eq_abs]
        have := hK (z + x) z
        rw [add_sub_cancel_left] at this
        exact this.trans (mul_le_mul_of_nonneg_left (habs x hx) hK0)) hSc h0S hs
    have hg0 : g₁ 0 = 0 := by simp [hg₁]
    rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (habs s hs) (by positivity))
  -- the remainder `g(s) = F(z + s) − F(z) − F'(z)s − F''(z)s²/2`
  set g : ℝ → ℝ := fun s => F (z + s) - F z - F' z * s - F'' z * s ^ 2 / 2 with hg
  have hgd : ∀ s, HasDerivAt g (g₁ s) s := by
    intro s
    have h1 := HasDerivAt.comp_const_add z s (hF (z + s))
    exact (((h1.sub_const (F z)).sub ((hasDerivAt_id s).const_mul (F' z))).sub
      (((hasDerivAt_pow 2 s).const_mul (F'' z)).div_const 2)).congr_deriv (by
        simp only [hg₁]
        push_cast
        ring)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
    (fun x _ => (hgd x).hasDerivWithinAt) (fun x hx => by
      rw [Real.norm_eq_abs]; exact hg₁b x hx) hSc h0S hδS
  have hg0 : g 0 = 0 := by simp [hg]
  rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at h
  calc _ ≤ K * |δ| * |δ| * |δ| := h
    _ = K * |δ| ^ 3 := by ring

/-- BFY, (4.32), p. 27 [level (a)]: **the Jensen-gap estimate**, with the remainder `o(ε)`
(corrected from `O(ε)`). Let `P` be a probability measure, `F ∈ C²` with `F''` Lipschitz, and
`Y_ε = y + Δ_ε` with `E Δ_ε = O(ε)`, `E Δ_ε² − (E Δ_ε)² = 2εc + o(ε)` and `E|Δ_ε|³ = o(ε)`.
Then `E F(Y_ε) − F(E Y_ε) = εcF''(y) + o(ε)`. For `Δ_ε = Ψ(x(t+ε), t+ε; s) − Ψ(x, t; s)` the
variance is `2εaΨₓ² + o(ε)` and this is (4.32): `εaF''(Ψ)Ψₓ² + o(ε)`. -/
theorem eq_4_32 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F F' F'' : ℝ → ℝ} {K : ℝ} (hF : ∀ z, HasDerivAt F (F' z) z)
    (hF' : ∀ z, HasDerivAt F' (F'' z) z) (hK : ∀ a b, |F'' a - F'' b| ≤ K * |a - b|)
    {Y : ℝ → Ω → ℝ} {y c C : ℝ}
    (hY : ∀ᶠ ε in 𝓝[>] 0, Integrable (Y ε) P ∧ Integrable (fun ω => (Y ε ω - y) ^ 2) P ∧
      Integrable (fun ω => |Y ε ω - y| ^ 3) P ∧ Integrable (fun ω => F (Y ε ω)) P)
    (hmean : ∀ᶠ ε in 𝓝[>] 0, |(∫ ω, Y ε ω ∂P) - y| ≤ C * ε)
    (hvar : Tendsto (fun ε => ((∫ ω, (Y ε ω - y) ^ 2 ∂P) - ((∫ ω, Y ε ω ∂P) - y) ^ 2
      - 2 * ε * c) / ε) (𝓝[>] 0) (𝓝 0))
    (h3 : Tendsto (fun ε => (∫ ω, |Y ε ω - y| ^ 3 ∂P) / ε) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => ((∫ ω, F (Y ε ω) ∂P) - F (∫ ω, Y ε ω ∂P) - ε * c * F'' y) / ε)
      (𝓝[>] 0) (𝓝 0) := by
  have hK0 : 0 ≤ K := by
    have h := hK 1 0
    norm_num at h
    exact (abs_nonneg _).trans h
  -- the three remainders
  set R1 : ℝ → ℝ := fun ε => (∫ ω, F (Y ε ω) ∂P) - F y - F' y * ((∫ ω, Y ε ω ∂P) - y)
    - F'' y * (∫ ω, (Y ε ω - y) ^ 2 ∂P) / 2 with hR1
  set R2 : ℝ → ℝ := fun ε => F (∫ ω, Y ε ω ∂P) - F y - F' y * ((∫ ω, Y ε ω ∂P) - y)
    - F'' y * ((∫ ω, Y ε ω ∂P) - y) ^ 2 / 2 with hR2
  have hsplit : ∀ ε, ((∫ ω, F (Y ε ω) ∂P) - F (∫ ω, Y ε ω ∂P) - ε * c * F'' y) / ε =
      F'' y / 2 * (((∫ ω, (Y ε ω - y) ^ 2 ∂P) - ((∫ ω, Y ε ω ∂P) - y) ^ 2 - 2 * ε * c) / ε)
      + R1 ε / ε - R2 ε / ε := by
    intro ε
    simp only [hR1, hR2]
    ring
  -- `R1 = E[F(Y) − F(y) − F'(y)Δ − F''(y)Δ²/2]`, bounded by `K E|Δ|³`
  have hR1b : ∀ᶠ ε in 𝓝[>] 0, ‖R1 ε / ε‖ ≤ K * ((∫ ω, |Y ε ω - y| ^ 3 ∂P) / ε) := by
    filter_upwards [hY, self_mem_nhdsWithin] with ε ⟨hY1, hY2, hY3, hYF⟩ hε
    have hε0 : (0 : ℝ) < ε := hε
    have hΔ : Integrable (fun ω => Y ε ω - y) P := hY1.sub (integrable_const y)
    have heq : R1 ε = ∫ ω, (F (Y ε ω) - F y - F' y * (Y ε ω - y)
        - F'' y * (Y ε ω - y) ^ 2 / 2) ∂P := by
      have i1 : Integrable (fun ω => F (Y ε ω) - F y) P := hYF.sub (integrable_const _)
      have i2 : Integrable (fun ω => F (Y ε ω) - F y - F' y * (Y ε ω - y)) P :=
        i1.sub (hΔ.const_mul _)
      have i3 : Integrable (fun ω => F'' y * (Y ε ω - y) ^ 2 / 2) P :=
        (hY2.const_mul _).div_const _
      rw [integral_sub i2 i3, integral_sub i1 (hΔ.const_mul _),
        integral_sub hYF (integrable_const _), integral_const_mul, integral_div,
        integral_const_mul, integral_sub hY1 (integrable_const _), integral_const,
        integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul, hR1]
    have hb : ‖R1 ε‖ ≤ K * ∫ ω, |Y ε ω - y| ^ 3 ∂P := by
      rw [heq, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hY3.const_mul K) (ae_of_all _ fun ω => ?_)
      have h := jg_taylor3 hF hF' hK y (Y ε ω - y)
      rw [add_sub_cancel] at h
      rw [Real.norm_eq_abs]
      exact h
    rw [norm_div, Real.norm_eq_abs (ε), abs_of_pos hε0, mul_div_assoc']
    exact div_le_div_of_nonneg_right hb hε0.le
  -- `|R2| ≤ K |EΔ|³ ≤ K C³ ε³`
  have hR2b : ∀ᶠ ε in 𝓝[>] 0, ‖R2 ε / ε‖ ≤ K * |C| ^ 3 * ε ^ 2 := by
    filter_upwards [hmean, self_mem_nhdsWithin] with ε hm hε
    have hε0 : (0 : ℝ) < ε := hε
    have h := jg_taylor3 hF hF' hK y ((∫ ω, Y ε ω ∂P) - y)
    rw [add_sub_cancel] at h
    have hm' : |(∫ ω, Y ε ω ∂P) - y| ≤ |C| * ε :=
      hm.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hε0.le)
    have hp : |(∫ ω, Y ε ω ∂P) - y| ^ 3 ≤ (|C| * ε) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hm' 3
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε0, div_le_iff₀ hε0]
    calc |R2 ε| ≤ K * |(∫ ω, Y ε ω ∂P) - y| ^ 3 := h
      _ ≤ K * (|C| * ε) ^ 3 := mul_le_mul_of_nonneg_left hp hK0
      _ = K * |C| ^ 3 * ε ^ 2 * ε := by ring
  have hlim1 : Tendsto (fun ε => R1 ε / ε) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' hR1b ?_
    simpa using h3.const_mul K
  have hlim2 : Tendsto (fun ε => R2 ε / ε) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' hR2b ?_
    have hc : Continuous fun ε : ℝ => K * |C| ^ 3 * ε ^ 2 := by fun_prop
    have := hc.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have h := ((hvar.const_mul (F'' y / 2)).add hlim1).sub hlim2
  simp only [mul_zero, add_zero, sub_zero] at h
  exact h.congr fun ε => (hsplit ε).symm

/-- BFY, pp. 27–28 [level (b)]: **collecting the expansions** (with `o(ε)` remainders). If
`J_{x,t}(v̄_ε) = E V(x(t+ε), t+ε) + ε(f(x, v) + F(x)) − gap(ε) + o(ε)`, the Itô expansion
`E V(x(t+ε), t+ε) = V + ε(V_t + g(x, v)V_x + aV_xx) + o(ε)` holds, and (by `eq_4_32`)
`gap(ε) = εC + o(ε)`, then
`J_{x,t}(v̄_ε) − V = ε(V_t + gV_x + aV_xx + f + F − C) + o(ε)`. -/
theorem jg_collect {J EV gap : ℝ → ℝ} {V Vt Vx Vxx a g f Fx C : ℝ}
    (hJ : Tendsto (fun ε => (J ε - (EV ε + ε * (f + Fx) - gap ε)) / ε) (𝓝[>] 0) (𝓝 0))
    (hEV : Tendsto (fun ε => (EV ε - V - ε * (Vt + g * Vx + a * Vxx)) / ε) (𝓝[>] 0) (𝓝 0))
    (hgap : Tendsto (fun ε => (gap ε - ε * C) / ε) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => (J ε - V - ε * (Vt + g * Vx + a * Vxx + f + Fx - C)) / ε)
      (𝓝[>] 0) (𝓝 0) := by
  have h := (hJ.add hEV).sub hgap
  simp only [add_zero, sub_zero] at h
  refine h.congr fun ε => ?_
  ring

/-- BFY, (4.33), p. 28 [level (b)]: **the equilibrium HJB equation from spike optimality**. Let
`D_v(ε) = J_{x,t}(v̄_ε) − V(x, t)` for the spike `v̄_ε` (equal to `v` on `(t, t + ε)`). If
`D_v(ε) ≥ 0` for small `ε` (spike optimality of `v̂`), `D_v(ε) = εℓ(v) + o(ε)` with
`ℓ(v) = V_t + g(v)V_x + aV_xx + f(v) + F(x) − C` (`jg_collect`), and `D_{v̂} = 0`, then `v̂`
minimises `f + V_x g` and `−V_t − aV_xx = H(x, V_x) + F(x) − C`, `H = inf_v (f + V_x g)`, where
`C = a(∫_t^T F''(Ψ)Ψₓ² ds + Φ''(Ψ)Ψₓ²)`: the signs of (4.33). -/
theorem eq_4_33_of_spike {W : Type*} {f g : W → ℝ} {vh : W} {Vt Vx Vxx a Fx C : ℝ}
    {D : W → ℝ → ℝ} (hD : ∀ v, ∀ᶠ ε in 𝓝[>] 0, 0 ≤ D v ε)
    (hexp : ∀ v, Tendsto (fun ε => (D v ε - ε * (Vt + g v * Vx + a * Vxx + f v + Fx - C)) / ε)
      (𝓝[>] 0) (𝓝 0))
    (hvh : ∀ᶠ ε in 𝓝[>] 0, D vh ε = 0) :
    (∀ v, f vh + Vx * g vh ≤ f v + Vx * g v) ∧
      -Vt - a * Vxx = (⨅ v, f v + Vx * g v) + Fx - C := by
  -- `ℓ(v) ≥ 0` for every `v`
  have hge : ∀ v, 0 ≤ Vt + g v * Vx + a * Vxx + f v + Fx - C := by
    intro v
    refine jg_nonneg_of_littleO (r := fun ε => D v ε - ε * (Vt + g v * Vx + a * Vxx + f v
      + Fx - C)) ?_ (hexp v)
    filter_upwards [hD v] with ε hε
    linarith
  -- `ℓ(v̂) ≤ 0`
  have hle : Vt + g vh * Vx + a * Vxx + f vh + Fx - C ≤ 0 := by
    have h := jg_nonneg_of_littleO (a := -(Vt + g vh * Vx + a * Vxx + f vh + Fx - C))
      (r := fun ε => -(D vh ε - ε * (Vt + g vh * Vx + a * Vxx + f vh + Fx - C))) (by
        filter_upwards [hvh] with ε hε
        rw [hε]
        linarith) (by
          have h := (hexp vh).neg
          rw [neg_zero] at h
          refine h.congr fun ε => ?_
          ring)
    linarith
  have hmin : ∀ v, f vh + Vx * g vh ≤ f v + Vx * g v := by
    intro v
    have := hge v
    linarith
  refine ⟨hmin, ?_⟩
  have hinf : ⨅ v, f v + Vx * g v = f vh + Vx * g vh :=
    IsLeast.csInf_eq ⟨⟨vh, rfl⟩, fun _ ⟨v, hv⟩ => hv ▸ hmin v⟩
  rw [hinf]
  have := hge vh
  linarith

end BFY.MeanFieldTypeControl

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The spike variation of p. 20 and its limit `ε → 0`, finite-state

Bensoussan, Frehse and Yam (2013), Section 4.2, p. 20, at level (a) in the finite-state setting
of `FiniteStateMFG`.

The book changes the optimal feedback `v̂` into `v̄ = v` on `(t, t + ε)` (a spike), writes
`J(v̄, m̄) − J(v̂, m)` exactly (the "tedious calculation"; its finite-state, regrouped form is
`BFY.FiniteStateMFG.fsm_cost_difference`), divides by `ε` and lets `ε → 0` to get
`∫ (L(x, m(t), v, Du) − L(x, m(t), v̂, Du)) m(x, t) dx ≥ 0`, then the pointwise minimality of
`v̂`. The tool project deferred the limit. It needs `m̄ − m = O(ε)` uniformly (Grönwall) and
second-order Taylor bounds in `m`; with these the remainder is `O(ε²)`, so `o(ε)`.

* **Laws of piecewise feedbacks** (`sl_IsRLaw`, `sl_IsLaw.isRLaw`): a spike feedback jumps at
  `t` and `t + ε`, so its law has only right derivatives there; `sl_IsRLaw` asks for right
  derivatives on `[0, T)` and continuity. Laws in the sense of `fsm_IsLaw` are such laws.
* **The spike** (`sl_spike`): `v̄ = w` on `[t, t + ε)`, `v̂` elsewhere.
* **The cost-difference identity for such laws** (`sl_cost_difference`): the regrouped identity
  of `fsm_cost_difference`, proved with right derivatives.
* **Grönwall** (`sl_deriv_bound`, `sl_gronwallBound_le`, `sl_gronwall`): with rates bounded by
  `B` and `LQ`-Lipschitz in `m`, `‖m̄(s) − m(s)‖ ≤ 2NBε e^{2KT}` on `[0, T]`
  (`N = #X`, `K = N(B + LQ) + 1`).
* **Second-order bounds** (`sl_off_bound`, `sl_on_bound`): off the spike the integrand of the
  identity is `O(δ²)` (the `−∑(m̄ − m)Φ` term is the first variation of `∑ m̄ L(m̄)`), on the
  spike it is `∑ m (L(m, w) − L(m, v̂)) + O(δ)`, with `δ = sup ‖m̄ − m‖`; the terminal term is
  `O(δ²)`.
* **The limit** (`sl_spike_min`): if `v̂` is optimal against the spikes, `u` solves the MFTC
  adjoint equation (4.12) and the Taylor bounds hold, then at every `t ∈ [0, T)` where
  `s ↦ ∑ m (L(m, w, u) − L(m, v̂, u))` is right continuous,
  `∑_x m_x(t) (L(x, m(t), w_x, u(t)) − L(x, m(t), v̂_x(t), u(t))) ≥ 0`; and so
  `L(x, m(t), v, u(t)) ≥ L(x, m(t), v̂_x(t), u(t))` wherever `m_x(t) > 0` (`sl_pointwise`).

Corrections (see `docs/corrections.md`): "The left-hand side is positive" is "nonnegative"; the
minimality holds where `m_x(t) > 0` (where `m` vanishes the cost does not see the control), at
points of right continuity rather than "a.e. `x, t`".
-/

namespace BFY.MeanFieldTypeControl

open Set Filter Topology MeasureTheory Matrix
open BFY.FiniteStateMFG SargentStachurski.ContinuousTime

variable {X V : Type*} [Fintype X]

/-- BFY, (4.2), p. 15, and p. 20 [level (a)]: finite-state form: `p` is the McKean–Vlasov law
of a (possibly discontinuous in time) feedback `v` from `m₀`: `p(0) = m₀`, `p` continuous on
`[0, T]`, nonnegative, with right derivative `ṗ(s) = p(s) A_{v(s)}(p(s))` at every `s ∈ [0, T)`. -/
def sl_IsRLaw (M : fsm_Model X V) (T : ℝ) (m₀ : X → ℝ) (v : ℝ → X → V) (p : ℝ → X → ℝ) :
    Prop :=
  p 0 = m₀ ∧ ContinuousOn p (Icc 0 T) ∧
    (∀ s ∈ Ico 0 T, HasDerivWithinAt p (p s ᵥ* fsm_gen M (p s) (v s)) (Ici s) s) ∧
    ∀ s ∈ Icc 0 T, ∀ x, 0 ≤ p s x

/-- A McKean–Vlasov law in the sense of `FiniteStateMFG` (`fsm_IsLaw`) is a law in the sense
of `sl_IsRLaw`. -/
theorem sl_IsLaw.isRLaw (M : fsm_Model X V) {T : ℝ} {m₀ : X → ℝ} {v : ℝ → X → V}
    {p : ℝ → X → ℝ} (hp : fsm_IsLaw M T m₀ p v p) : sl_IsRLaw M T m₀ v p :=
  ⟨hp.1, hp.2.1.continuousOn,
    fun s hs => fsm_hasDerivWithinAt_Ici hs (hp.2.1 s (Ico_subset_Icc_self hs)), hp.2.2⟩

/-- BFY, p. 19 [level (a)]: the spike modification of `v̂`: `v̄(s) = w` for `s ∈ [t, t + ε)`,
`v̄(s) = v̂(s)` otherwise. -/
noncomputable def sl_spike (vh : ℝ → X → V) (w : X → V) (t ε : ℝ) : ℝ → X → V :=
  fun s => if t ≤ s ∧ s < t + ε then w else vh s

omit [Fintype X] in
/-- Off `[t, t + ε)` the spike is `v̂`. -/
theorem sl_spike_off {vh : ℝ → X → V} {w : X → V} {t ε s : ℝ} (hs : ¬(t ≤ s ∧ s < t + ε)) :
    sl_spike vh w t ε s = vh s := by
  simp only [sl_spike, hs, ite_false]

omit [Fintype X] in
/-- On `[t, t + ε)` the spike is `w`. -/
theorem sl_spike_on {vh : ℝ → X → V} {w : X → V} {t ε s : ℝ} (hs : t ≤ s ∧ s < t + ε) :
    sl_spike vh w t ε s = w := by
  simp only [sl_spike, hs, and_self, ite_true]

/-- BFY, p. 20 [level (a)]: **the cost-difference identity for laws with right derivatives**
(the regrouped form of `fsm_cost_difference`, for a competitor whose law is only right
differentiable, e.g. a spike): with `u` solving `−u̇ = L(x, m, v̂, u) + Φ`,
`J(v̄, m̄) − J(v̂, m) = ∫₀ᵀ [∑ m̄ (L(m, v̄, u) − L(m, v̂, u)) + ∑ m̄ (L(m̄, v̄, u) − L(m, v̄, u))
− ∑ (m̄ − m) Φ] dt + ∑ m̄(T) h(m̄(T)) − ∑ m(T) h(m(T)) − ⟨m̄(T) − m(T), u(T)⟩`. -/
theorem sl_cost_difference (M : fsm_Model X V) {T : ℝ} (hT : 0 ≤ T)
    {m₀ : X → ℝ} {vh vb : ℝ → X → V} {m mb u Φ : ℝ → X → ℝ}
    (hm : sl_IsRLaw M T m₀ vh m) (hmb : sl_IsRLaw M T m₀ vb mb)
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u
      (fun x => -(fsm_lag M x (m t) (vh t x) (u t) + Φ t x)) (Icc 0 T) t)
    (hint : IntervalIntegrable (fsm_runCost M m vh m) volume 0 T)
    (hintb : IntervalIntegrable (fsm_runCost M mb vb mb) volume 0 T)
    (hψ : IntervalIntegrable (fun t => ∑ x, mb t x *
        (fsm_lag M x (m t) (vb t x) (u t) - fsm_lag M x (m t) (vh t x) (u t)) +
      ∑ x, mb t x * (fsm_lag M x (mb t) (vb t x) (u t) - fsm_lag M x (m t) (vb t x) (u t)) -
      ∑ x, (mb t x - m t x) * Φ t x) volume 0 T) :
    fsm_cost M T mb vb mb - fsm_cost M T m vh m =
      (∫ t in (0)..T, (∑ x, mb t x *
          (fsm_lag M x (m t) (vb t x) (u t) - fsm_lag M x (m t) (vh t x) (u t)) +
        ∑ x, mb t x * (fsm_lag M x (mb t) (vb t x) (u t) - fsm_lag M x (m t) (vb t x) (u t)) -
        ∑ x, (mb t x - m t x) * Φ t x)) +
      (∑ x, mb T x * M.h x (mb T) - ∑ x, m T x * M.h x (m T) - (mb T - m T) ⬝ᵥ u T) := by
  set ψ : ℝ → ℝ := fun t => ∑ x, mb t x *
        (fsm_lag M x (m t) (vb t x) (u t) - fsm_lag M x (m t) (vh t x) (u t)) +
      ∑ x, mb t x * (fsm_lag M x (mb t) (vb t x) (u t) - fsm_lag M x (m t) (vb t x) (u t)) -
      ∑ x, (mb t x - m t x) * Φ t x with hψdef
  set D : ℝ → ℝ := fun t => ψ t - fsm_runCost M mb vb mb t + fsm_runCost M m vh m t with hD
  have hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => (mb s - m s) ⬝ᵥ u s) (D t)
      (Ici t) t := by
    intro t ht
    have h := fsm_hasDerivWithinAt_dot ((hmb.2.2.1 t ht).sub (hm.2.2.1 t ht))
      (fsm_hasDerivWithinAt_Ici ht (hu t (Ico_subset_Icc_self ht)))
    convert h using 1
    rw [sub_dotProduct, ← dotProduct_mulVec, ← dotProduct_mulVec]
    simp only [hD, hψdef, fsm_runCost, dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [fsm_lag, mulVec, dotProduct, fsm_gen, Matrix.of_apply]
    ring
  have hcont : ContinuousOn (fun s => (mb s - m s) ⬝ᵥ u s) (Icc 0 T) := by
    have huc : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).continuousWithinAt
    simp only [dotProduct]
    refine continuousOn_finsetSum _ fun x _ => ?_
    exact (((continuous_apply x).comp_continuousOn hmb.2.1).sub
      ((continuous_apply x).comp_continuousOn hm.2.1)).mul
      ((continuous_apply x).comp_continuousOn huc)
  have hDi : IntervalIntegrable D volume 0 T := (hψ.sub hintb).add hint
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hcont
    (fun t ht => (hderiv t (Ioo_subset_Ico_self ht)).mono Ioi_subset_Ici_self) hDi
  rw [hD, intervalIntegral.integral_add (hψ.sub hintb) hint,
    intervalIntegral.integral_sub hψ hintb, hm.1, hmb.1, sub_self, zero_dotProduct] at hftc
  simp only [fsm_cost]
  linarith

/-- **The derivative bound for the Grönwall step**: if the rates are bounded by `B` and
`LQ`-Lipschitz in `m`, `‖q‖ ≤ 1`, and `|Q(x, q, v_x)(y) − Q(x, q, v'_x)(y)| ≤ c`, then
`‖p A_v(p) − q A_{v'}(q)‖ ≤ N(B + LQ)‖p − q‖ + Nc`, `N = #X`. -/
theorem sl_deriv_bound (M : fsm_Model X V) {B LQ c : ℝ} (hB : ∀ x m' v y, |M.Q x m' v y| ≤ B)
    (hLQ0 : 0 ≤ LQ)
    (hLQ : ∀ x m' m'' v y, |M.Q x m' v y - M.Q x m'' v y| ≤ LQ * ‖m' - m''‖)
    {p q : X → ℝ} {v v' : X → V} (hq : ‖q‖ ≤ 1)
    (hc : ∀ x y, |M.Q x q (v x) y - M.Q x q (v' x) y| ≤ c) :
    ‖p ᵥ* fsm_gen M p v - q ᵥ* fsm_gen M q v'‖ ≤
      Fintype.card X * (B + LQ) * ‖p - q‖ + Fintype.card X * c := by
  have hNc : 0 ≤ (Fintype.card X : ℝ) * c := by
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
    · simp [Fintype.card_eq_zero]
    · exact mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hc x x))
  have e : p ᵥ* fsm_gen M p v - q ᵥ* fsm_gen M q v' =
      (p - q) ᵥ* fsm_gen M p v + (q ᵥ* (fsm_gen M p v - fsm_gen M q v)) +
        (q ᵥ* (fsm_gen M q v - fsm_gen M q v')) := by
    rw [sub_vecMul, vecMul_sub, vecMul_sub]
    abel
  have h1 : ‖(p - q) ᵥ* fsm_gen M p v‖ ≤ (Fintype.card X * B) * ‖p - q‖ :=
    fsm_norm_vecMul_le (fun x y => hB x p (v x) y) _
  have h2 : ‖q ᵥ* (fsm_gen M p v - fsm_gen M q v)‖ ≤
      (Fintype.card X * (LQ * ‖p - q‖)) * ‖q‖ :=
    fsm_norm_vecMul_le (fun x y => by
      simp only [Matrix.sub_apply, fsm_gen, Matrix.of_apply]
      exact hLQ x p q (v x) y) _
  have h3 : ‖q ᵥ* (fsm_gen M q v - fsm_gen M q v')‖ ≤ (Fintype.card X * c) * ‖q‖ :=
    fsm_norm_vecMul_le (fun x y => by
      simp only [Matrix.sub_apply, fsm_gen, Matrix.of_apply]
      exact hc x y) _
  have hN : (0 : ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
  have hpq : 0 ≤ ‖p - q‖ := norm_nonneg _
  rw [e]
  calc _ ≤ ‖(p - q) ᵥ* fsm_gen M p v‖ + ‖q ᵥ* (fsm_gen M p v - fsm_gen M q v)‖ +
        ‖q ᵥ* (fsm_gen M q v - fsm_gen M q v')‖ := norm_add₃_le
    _ ≤ (Fintype.card X * B) * ‖p - q‖ + (Fintype.card X * (LQ * ‖p - q‖)) * 1 +
        (Fintype.card X * c) * 1 := by
      gcongr
      · exact h2.trans (mul_le_mul_of_nonneg_left hq (by positivity))
      · exact h3.trans (mul_le_mul_of_nonneg_left hq hNc)
    _ = _ := by ring

/-- `gronwallBound 0 K β x ≤ β x e^{Kx}` for `K > 0`, `β ≥ 0`. -/
theorem sl_gronwallBound_le {K β x : ℝ} (hK : 0 < K) (hβ : 0 ≤ β) :
    gronwallBound 0 K β x ≤ β * x * Real.exp (K * x) := by
  rw [gronwallBound_of_K_ne_0 hK.ne']
  simp only [zero_mul, zero_add]
  have he := Real.add_one_le_exp (-(K * x))
  have hpos := Real.exp_pos (K * x)
  have h1 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
    have h2 : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  nlinarith [mul_le_mul_of_nonneg_left h1 hβ]

/-- The sup-norm bound gives coordinate bounds. -/
theorem sl_coord_le {e : X → ℝ} {δ : ℝ} (he : ‖e‖ ≤ δ) (x : X) : |e x| ≤ δ := by
  have h := norm_le_pi_norm e x
  rw [Real.norm_eq_abs] at h
  exact h.trans he

/-- A sum of `N = #X` terms each bounded by `C` is bounded by `NC`. -/
theorem sl_sum_abs_le {f : X → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |∑ x, f x| ≤ Fintype.card X * C := by
  calc |∑ x, f x| ≤ ∑ x, |f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : X, C := Finset.sum_le_sum fun x _ => hf x
    _ = Fintype.card X * C := by simp [Finset.card_univ]

/-- BFY, p. 20 [level (a)]: **the integrand off the spike is second order**. If `Φ` is the first
variation `Φ_ξ = ∑_x m_x ∂L_x/∂m(ξ)` and `L_x` has the second-order Taylor bound and is
Lipschitz in `m` (constant `K`), then for `0 ≤ m ≤ 1` and `‖m̄ − m‖ ≤ δ`,
`|∑ m̄ (L(m̄) − L(m)) − ∑ (m̄ − m)Φ| ≤ 2NKδ²`. -/
theorem sl_off_bound {mb m Φ : X → ℝ} {Lf : X → (X → ℝ) → ℝ} {D : X → X → ℝ} {K δ : ℝ}
    (hK : 0 ≤ K) (hm : ∀ x, 0 ≤ m x ∧ m x ≤ 1) (hδ : ‖mb - m‖ ≤ δ)
    (hΦ : ∀ ξ, Φ ξ = ∑ x, m x * D x ξ)
    (hTay : ∀ x, |Lf x mb - Lf x m - ∑ ξ, D x ξ * (mb ξ - m ξ)| ≤ K * ‖mb - m‖ ^ 2)
    (hLip : ∀ x, |Lf x mb - Lf x m| ≤ K * ‖mb - m‖) :
    |∑ x, mb x * (Lf x mb - Lf x m) - ∑ x, (mb x - m x) * Φ x| ≤
      2 * Fintype.card X * K * δ ^ 2 := by
  have h0 : 0 ≤ ‖mb - m‖ := norm_nonneg _
  have hδ0 : 0 ≤ δ := h0.trans hδ
  have hsw := fsm_sum_swap m (fun ξ => mb ξ - m ξ) D
  have key : ∑ x, mb x * (Lf x mb - Lf x m) - ∑ x, (mb x - m x) * Φ x =
      ∑ x, m x * (Lf x mb - Lf x m - ∑ ξ, D x ξ * (mb ξ - m ξ)) +
        ∑ x, (mb x - m x) * (Lf x mb - Lf x m) := by
    have e1 : ∑ x, (mb x - m x) * Φ x = ∑ x, m x * ∑ ξ, D x ξ * (mb ξ - m ξ) := by
      rw [hsw]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [hΦ ξ]
      congr 1
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [e1]
    simp only [mul_sub, Finset.sum_sub_distrib, sub_mul]
    ring
  rw [key]
  have hb1 : ∀ x, |m x * (Lf x mb - Lf x m - ∑ ξ, D x ξ * (mb ξ - m ξ))| ≤ K * δ ^ 2 := by
    intro x
    rw [abs_mul, abs_of_nonneg (hm x).1]
    calc m x * |Lf x mb - Lf x m - ∑ ξ, D x ξ * (mb ξ - m ξ)| ≤ 1 * (K * ‖mb - m‖ ^ 2) :=
          mul_le_mul (hm x).2 (hTay x) (abs_nonneg _) zero_le_one
      _ ≤ K * δ ^ 2 := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hδ 2) hK
  have hb2 : ∀ x, |(mb x - m x) * (Lf x mb - Lf x m)| ≤ K * δ ^ 2 := by
    intro x
    rw [abs_mul]
    have hx : |mb x - m x| ≤ δ := sl_coord_le hδ x
    calc |mb x - m x| * |Lf x mb - Lf x m| ≤ δ * (K * δ) :=
          mul_le_mul hx ((hLip x).trans (mul_le_mul_of_nonneg_left hδ hK)) (abs_nonneg _) hδ0
      _ = K * δ ^ 2 := by ring
  calc _ ≤ |∑ x, m x * (Lf x mb - Lf x m - ∑ ξ, D x ξ * (mb ξ - m ξ))| +
        |∑ x, (mb x - m x) * (Lf x mb - Lf x m)| := abs_add_le _ _
    _ ≤ Fintype.card X * (K * δ ^ 2) + Fintype.card X * (K * δ ^ 2) :=
        add_le_add (sl_sum_abs_le hb1) (sl_sum_abs_le hb2)
    _ = 2 * Fintype.card X * K * δ ^ 2 := by ring

/-- BFY, p. 20 [level (a)]: **the integrand on the spike**. With `G_x = L(x, m, w_x) −
L(x, m, v̂_x)`, `|G|, |Φ| ≤ K`, `L(·, w)` `K`-Lipschitz in `m`, `0 ≤ m ≤ 1`, `‖m̄ − m‖ ≤ δ`:
`|∑ m̄ G + ∑ m̄ (L(m̄, w) − L(m, w)) − ∑ (m̄ − m)Φ − ∑ m G| ≤ NK(3δ + δ²)`. -/
theorem sl_on_bound {mb m Φ G : X → ℝ} {Lf : X → (X → ℝ) → ℝ} {K δ : ℝ} (hK : 0 ≤ K)
    (hm : ∀ x, 0 ≤ m x ∧ m x ≤ 1) (hδ : ‖mb - m‖ ≤ δ) (hG : ∀ x, |G x| ≤ K)
    (hΦb : ∀ x, |Φ x| ≤ K) (hLip : ∀ x, |Lf x mb - Lf x m| ≤ K * ‖mb - m‖) :
    |(∑ x, mb x * G x + ∑ x, mb x * (Lf x mb - Lf x m) - ∑ x, (mb x - m x) * Φ x)
      - ∑ x, m x * G x| ≤ Fintype.card X * K * (3 * δ + δ ^ 2) := by
  have h0 : 0 ≤ ‖mb - m‖ := norm_nonneg _
  have hδ0 : 0 ≤ δ := h0.trans hδ
  have key : (∑ x, mb x * G x + ∑ x, mb x * (Lf x mb - Lf x m) - ∑ x, (mb x - m x) * Φ x)
      - ∑ x, m x * G x = ∑ x, ((mb x - m x) * G x + mb x * (Lf x mb - Lf x m)
        - (mb x - m x) * Φ x) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_mul]
    ring
  rw [key]
  refine (sl_sum_abs_le (C := K * (3 * δ + δ ^ 2)) fun x => ?_).trans (le_of_eq (by ring))
  have hx : |mb x - m x| ≤ δ := sl_coord_le hδ x
  have hmb : |mb x| ≤ 1 + δ := by
    have : mb x = m x + (mb x - m x) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ?_ hx)
    rw [abs_of_nonneg (hm x).1]
    exact (hm x).2
  have hL : |Lf x mb - Lf x m| ≤ K * δ := (hLip x).trans (mul_le_mul_of_nonneg_left hδ hK)
  calc |(mb x - m x) * G x + mb x * (Lf x mb - Lf x m) - (mb x - m x) * Φ x|
      ≤ |(mb x - m x) * G x| + |mb x * (Lf x mb - Lf x m)| + |(mb x - m x) * Φ x| := by
        refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ δ * K + (1 + δ) * (K * δ) + δ * K := by
        rw [abs_mul, abs_mul, abs_mul]
        exact add_le_add (add_le_add (mul_le_mul hx (hG x) (abs_nonneg _) hδ0)
          (mul_le_mul hmb hL (abs_nonneg _) (by linarith)))
          (mul_le_mul hx (hΦb x) (abs_nonneg _) hδ0)
    _ = K * (3 * δ + δ ^ 2) := by ring


/-- BFY, p. 20 [level (a)]: **`m̄ − m = O(ε)` uniformly** (Grönwall, in three phases: before,
during and after the spike). With rates bounded by `B`, `LQ`-Lipschitz in `m`, and `‖m(s)‖ ≤ 1`,
the laws of `v̂` and of its spike on `[t, t + ε)` satisfy
`‖m̄(s) − m(s)‖ ≤ 2NBε e^{2KT}` on `[0, T]`, `N = #X`, `K = N(B + LQ) + 1`. -/
theorem sl_gronwall (M : fsm_Model X V) {T t ε B LQ : ℝ} (ht : 0 ≤ t) (hε : 0 < ε)
    (htε : t + ε ≤ T) {m₀ : X → ℝ} {vh : ℝ → X → V} {w : X → V} {m mb : ℝ → X → ℝ}
    (hm : sl_IsRLaw M T m₀ vh m) (hmb : sl_IsRLaw M T m₀ (sl_spike vh w t ε) mb)
    (hB : ∀ x m' v y, |M.Q x m' v y| ≤ B) (hLQ0 : 0 ≤ LQ)
    (hLQ : ∀ x m' m'' v y, |M.Q x m' v y - M.Q x m'' v y| ≤ LQ * ‖m' - m''‖)
    (hB0 : 0 ≤ B) (hmn : ∀ s ∈ Icc 0 T, ‖m s‖ ≤ 1) :
    ∀ s ∈ Icc 0 T, ‖mb s - m s‖ ≤
      2 * (Fintype.card X : ℝ) * B * ε *
        Real.exp (2 * ((Fintype.card X : ℝ) * (B + LQ) + 1) * T) := by
  set N : ℝ := (Fintype.card X : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set K : ℝ := N * (B + LQ) + 1 with hKdef
  have hK : 0 < K := by positivity
  set f : ℝ → X → ℝ := fun s => mb s - m s with hf
  set f' : ℝ → X → ℝ := fun s => mb s ᵥ* fsm_gen M (mb s) (sl_spike vh w t ε s) -
    m s ᵥ* fsm_gen M (m s) (vh s) with hf'
  have htT : t ≤ T := by linarith
  have hfc : ContinuousOn f (Icc 0 T) := hmb.2.1.sub hm.2.1
  have hfd : ∀ s ∈ Ico 0 T, HasDerivWithinAt f (f' s) (Ici s) s := fun s hs =>
    (hmb.2.2.1 s hs).sub (hm.2.2.1 s hs)
  have hbound : ∀ s ∈ Ico 0 T, ∀ c : ℝ, (∀ x y, |M.Q x (m s) (sl_spike vh w t ε s x) y -
      M.Q x (m s) (vh s x) y| ≤ c) → ‖f' s‖ ≤ K * ‖f s‖ + N * c := by
    intro s hs c hc
    have h := sl_deriv_bound M hB hLQ0 hLQ (p := mb s) (hmn s (Ico_subset_Icc_self hs)) hc
    have hfs : 0 ≤ ‖f s‖ := norm_nonneg _
    calc ‖f' s‖ ≤ N * (B + LQ) * ‖mb s - m s‖ + N * c := h
      _ ≤ K * ‖f s‖ + N * c := by
        rw [hKdef]
        nlinarith
  have hoff : ∀ s, ¬(t ≤ s ∧ s < t + ε) → ∀ x y, |M.Q x (m s) (sl_spike vh w t ε s x) y -
      M.Q x (m s) (vh s x) y| ≤ 0 := by
    intro s hs x y
    rw [sl_spike_off hs, sub_self, abs_zero]
  have hall : ∀ s x y, |M.Q x (m s) (sl_spike vh w t ε s x) y - M.Q x (m s) (vh s x) y| ≤
      2 * B := fun s x y =>
    (abs_sub _ _).trans (by linarith [hB x (m s) (sl_spike vh w t ε s x) y, hB x (m s) (vh s x) y])
  -- phase 1: `[0, t]`
  have h1 : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ 0 := by
    intro s hs
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := 0) (K := K)
      (ε := 0) (a := 0) (b := t) (hfc.mono (Icc_subset_Icc le_rfl htT))
      (fun x hx => hfd x ⟨hx.1, lt_of_lt_of_le hx.2 htT⟩)
      (by simp [hf, hm.1, hmb.1])
      (fun x hx => by
        have := hbound x ⟨hx.1, lt_of_lt_of_le hx.2 htT⟩ 0
          (hoff x (fun h => absurd h.1 (not_le.2 hx.2)))
        simpa using this) s hs
    rwa [gronwallBound_ε0_δ0] at h
  -- phase 2: `[t, t + ε]`
  set β : ℝ := N * (2 * B) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have h2 : ∀ s ∈ Icc t (t + ε), ‖f s‖ ≤ β * ε * Real.exp (K * T) := by
    intro s hs
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := 0) (K := K)
      (ε := β) (a := t) (b := t + ε) (hfc.mono (Icc_subset_Icc ht htε))
      (fun x hx => hfd x ⟨ht.trans hx.1, lt_of_lt_of_le hx.2 htε⟩)
      (h1 t ⟨ht, le_rfl⟩)
      (fun x hx => hbound x ⟨ht.trans hx.1, lt_of_lt_of_le hx.2 htε⟩ (2 * B) (hall x)) s hs
    refine h.trans ((sl_gronwallBound_le hK hβ0).trans ?_)
    have hst : 0 ≤ s - t := by linarith [hs.1]
    have hst' : s - t ≤ ε := by linarith [hs.2]
    have he : Real.exp (K * (s - t)) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hK.le)
    have hp := Real.exp_pos (K * (s - t))
    calc β * (s - t) * Real.exp (K * (s - t)) ≤ β * ε * Real.exp (K * (s - t)) := by
          gcongr
      _ ≤ β * ε * Real.exp (K * T) := by gcongr
  -- phase 3: `[t + ε, T]`
  have h3 : ∀ s ∈ Icc (t + ε) T, ‖f s‖ ≤ β * ε * Real.exp (K * T) * Real.exp (K * T) := by
    intro s hs
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f')
      (δ := β * ε * Real.exp (K * T)) (K := K) (ε := 0) (a := t + ε) (b := T)
      (hfc.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun x hx => hfd x ⟨by linarith [hx.1], hx.2⟩)
      (h2 (t + ε) ⟨by linarith, le_rfl⟩)
      (fun x hx => by
        have := hbound x ⟨by linarith [hx.1], hx.2⟩ 0
          (hoff x (fun h => absurd h.2 (not_lt.2 hx.1)))
        simpa using this) s hs
    rw [gronwallBound_ε0] at h
    refine h.trans ?_
    gcongr
    nlinarith [hs.1, hs.2]
  intro s hs
  have hfin : β * ε * Real.exp (K * T) * Real.exp (K * T) =
      2 * N * B * ε * Real.exp (2 * K * T) := by
    have e : Real.exp (K * T) * Real.exp (K * T) = Real.exp (2 * K * T) := by
      rw [← Real.exp_add]
      ring_nf
    rw [mul_assoc (β * ε), e, hβ]
    ring
  have hpos : 0 ≤ β * ε * Real.exp (K * T) := by positivity
  have hone : 1 ≤ Real.exp (K * T) := Real.one_le_exp (by nlinarith)
  rw [← hfin]
  rcases le_total s t with hst | hst
  · exact (h1 s ⟨hs.1, hst⟩).trans (by positivity)
  · rcases le_total s (t + ε) with hst' | hst'
    · exact (h2 s ⟨hst, hst'⟩).trans (le_mul_of_one_le_right hpos hone)
    · exact h3 s ⟨hst', hs.2⟩


/-- Points are null for Lebesgue measure: almost every `x` differs from `c`. -/
theorem sl_ae_ne (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
  rw [ae_iff]
  simp [measure_singleton]

/-- BFY, p. 20 [level (a)]: **the spike limit: the minimum property**, finite-state. Let `m` be
the McKean–Vlasov law of `v̂` (from a probability `m₀`), `u` solve the MFTC adjoint equation
(4.12) `−u̇ = L(x, m, v̂, u) + Φ`, `Φ_x = ∑_ξ m_ξ ∂L(ξ, m, v̂_ξ, u)/∂m(x)`,
`u(T) = h(·, m(T)) + ∑_ξ m_ξ(T) ∂h(ξ, m(T))/∂m(·)`, and let `v̂` be optimal against the spikes
`v̄_ε = w` on `[t, t + ε)` (laws `m̄_ε`). Assume rates bounded by `B` and `LQ`-Lipschitz in `m`,
second-order Taylor bounds and Lipschitz bounds (constant `K`) for `L(·, ·, v, u(s))` and `h` in
`m` along `m`, `|Φ| ≤ K`, `|L(m, w, u) − L(m, v̂, u)| ≤ K`, and integrability. If
`φ(s) = ∑_x m_x(s)(L(x, m(s), w_x, u(s)) − L(x, m(s), v̂_x(s), u(s)))` is right continuous at
`t ∈ [0, T)`, then `φ(t) ≥ 0`: "dividing by `ε` and letting `ε` go to `0`" (p. 20). -/
theorem sl_spike_min (M : fsm_Model X V) {T t ε₀ B LQ K : ℝ} (ht : t ∈ Ico 0 T) (hε₀ : 0 < ε₀)
    {m₀ : X → ℝ} (hm₀ : IsDistribution m₀) {vh : ℝ → X → V} {w : X → V}
    {m u Φ : ℝ → X → ℝ} {mb : ℝ → ℝ → X → ℝ} {DmL : ℝ → X → V → X → ℝ} {Dmh : X → X → ℝ}
    (hm : fsm_IsLaw M T m₀ m vh m)
    (hu : ∀ s ∈ Icc 0 T, HasDerivWithinAt u
      (fun x => -(fsm_lag M x (m s) (vh s x) (u s) + Φ s x)) (Icc 0 T) s)
    (hΦ : ∀ s x, Φ s x = ∑ ξ, m s ξ * DmL s ξ (vh s ξ) x)
    (huT : ∀ x, u T x = M.h x (m T) + ∑ ξ, m T ξ * Dmh ξ x)
    (hmb : ∀ ε ∈ Ioo 0 ε₀, sl_IsRLaw M T m₀ (sl_spike vh w t ε) (mb ε))
    (hopt : ∀ ε ∈ Ioo 0 ε₀,
      fsm_cost M T m vh m ≤ fsm_cost M T (mb ε) (sl_spike vh w t ε) (mb ε))
    (hB0 : 0 ≤ B) (hB : ∀ x m' v y, |M.Q x m' v y| ≤ B) (hLQ0 : 0 ≤ LQ)
    (hLQ : ∀ x m' m'' v y, |M.Q x m' v y - M.Q x m'' v y| ≤ LQ * ‖m' - m''‖) (hK : 0 ≤ K)
    (hTay : ∀ s ∈ Icc 0 T, ∀ x v (m' : X → ℝ), |fsm_lag M x m' v (u s) -
      fsm_lag M x (m s) v (u s) - ∑ ξ, DmL s x v ξ * (m' ξ - m s ξ)| ≤ K * ‖m' - m s‖ ^ 2)
    (hLip : ∀ s ∈ Icc 0 T, ∀ x v (m' : X → ℝ),
      |fsm_lag M x m' v (u s) - fsm_lag M x (m s) v (u s)| ≤ K * ‖m' - m s‖)
    (hTayh : ∀ x (m' : X → ℝ),
      |M.h x m' - M.h x (m T) - ∑ ξ, Dmh x ξ * (m' ξ - m T ξ)| ≤ K * ‖m' - m T‖ ^ 2)
    (hLiph : ∀ x (m' : X → ℝ), |M.h x m' - M.h x (m T)| ≤ K * ‖m' - m T‖)
    (hΦb : ∀ s ∈ Icc 0 T, ∀ x, |Φ s x| ≤ K)
    (hgap : ∀ s ∈ Icc 0 T, ∀ x,
      |fsm_lag M x (m s) (w x) (u s) - fsm_lag M x (m s) (vh s x) (u s)| ≤ K)
    (hφc : ContinuousWithinAt (fun s => ∑ x, m s x *
      (fsm_lag M x (m s) (w x) (u s) - fsm_lag M x (m s) (vh s x) (u s))) (Ici t) t)
    (hφi : IntervalIntegrable (fun s => ∑ x, m s x *
      (fsm_lag M x (m s) (w x) (u s) - fsm_lag M x (m s) (vh s x) (u s))) volume 0 T)
    (hint : IntervalIntegrable (fsm_runCost M m vh m) volume 0 T)
    (hintb : ∀ ε ∈ Ioo 0 ε₀,
      IntervalIntegrable (fsm_runCost M (mb ε) (sl_spike vh w t ε) (mb ε)) volume 0 T)
    (hψ : ∀ ε ∈ Ioo 0 ε₀, IntervalIntegrable (fun s => ∑ x, mb ε s x *
        (fsm_lag M x (m s) (sl_spike vh w t ε s x) (u s) - fsm_lag M x (m s) (vh s x) (u s)) +
      ∑ x, mb ε s x * (fsm_lag M x (mb ε s) (sl_spike vh w t ε s x) (u s) -
        fsm_lag M x (m s) (sl_spike vh w t ε s x) (u s)) -
      ∑ x, (mb ε s x - m s x) * Φ s x) volume 0 T) :
    0 ≤ ∑ x, m t x * (fsm_lag M x (m t) (w x) (u t) - fsm_lag M x (m t) (vh t x) (u t)) := by
  set φ : ℝ → ℝ := fun s => ∑ x, m s x *
    (fsm_lag M x (m s) (w x) (u s) - fsm_lag M x (m s) (vh s x) (u s)) with hφdef
  set N : ℝ := (Fintype.card X : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set Cg : ℝ := 2 * N * B * Real.exp (2 * (N * (B + LQ) + 1) * T) with hCgdef
  have hCg : 0 ≤ Cg := by positivity
  have hT : 0 ≤ T := ht.1.trans ht.2.le
  have hmI : ∀ s ∈ Icc 0 T, ∀ x, 0 ≤ m s x ∧ m s x ≤ 1 := fun s hs x =>
    ⟨hm.2.2 s hs x, fsm_le_one_of_mem_simplex (fsm_IsLaw.isDistribution M hm₀ hm s hs) x⟩
  have hmn : ∀ s ∈ Icc 0 T, ‖m s‖ ≤ 1 := fun s hs =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hmI s hs x).1]
      exact (hmI s hs x).2
  have hmR := sl_IsLaw.isRLaw M hm
  set ε₁ : ℝ := min ε₀ (T - t) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε₀ (sub_pos.2 ht.2)
  set R : ℝ → ℝ := fun ε => (fsm_cost M T (mb ε) (sl_spike vh w t ε) (mb ε) -
    fsm_cost M T m vh m) - ∫ s in t..t + ε, φ s with hRdef
  set g : ℝ → ℝ := fun ε => 2 * N * K * Cg ^ 2 * ε * (T + 1) +
    N * K * (3 * Cg * ε + Cg ^ 2 * ε ^ 2) with hgdef
  -- the key estimate `|R(ε)| ≤ ε g(ε)`
  have hRb : ∀ ε ∈ Ioo 0 ε₁, |R ε| ≤ ε * g ε := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hεε₀ : ε ∈ Ioo 0 ε₀ := ⟨hε0, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
    have htε : t + ε < T := by linarith [lt_of_lt_of_le hε.2 (min_le_right _ _)]
    set δ : ℝ := Cg * ε with hδdef
    have hδ0 : 0 ≤ δ := by positivity
    have hgr := sl_gronwall M ht.1 hε0 htε.le hmR (hmb ε hεε₀) hB hLQ0 hLQ hB0 hmn
    have hδ : ∀ s ∈ Icc 0 T, ‖mb ε s - m s‖ ≤ δ := fun s hs =>
      (hgr s hs).trans (le_of_eq (by rw [hδdef, hCgdef, hN]; ring))
    have hid := sl_cost_difference M hT hmR (hmb ε hεε₀) hu hint (hintb ε hεε₀) (hψ ε hεε₀)
    set ψ : ℝ → ℝ := fun s => ∑ x, mb ε s x *
        (fsm_lag M x (m s) (sl_spike vh w t ε s x) (u s) - fsm_lag M x (m s) (vh s x) (u s)) +
      ∑ x, mb ε s x * (fsm_lag M x (mb ε s) (sl_spike vh w t ε s x) (u s) -
        fsm_lag M x (m s) (sl_spike vh w t ε s x) (u s)) -
      ∑ x, (mb ε s x - m s x) * Φ s x with hψdef
    have hψi : IntervalIntegrable ψ volume 0 T := hψ ε hεε₀
    -- pointwise bounds
    have hoffb : ∀ s ∈ Icc 0 T, ¬(t ≤ s ∧ s < t + ε) →
        |ψ s| ≤ 2 * N * K * δ ^ 2 := by
      intro s hs hns
      have e : ψ s = ∑ x, mb ε s x * (fsm_lag M x (mb ε s) (vh s x) (u s) -
          fsm_lag M x (m s) (vh s x) (u s)) - ∑ x, (mb ε s x - m s x) * Φ s x := by
        simp only [hψdef, sl_spike_off hns, sub_self, mul_zero, Finset.sum_const_zero,
          zero_add]
      rw [e]
      exact sl_off_bound (Lf := fun x m' => fsm_lag M x m' (vh s x) (u s))
        (D := fun x ξ => DmL s x (vh s x) ξ) hK (hmI s hs) (hδ s hs) (hΦ s)
        (fun x => hTay s hs x (vh s x) (mb ε s)) (fun x => hLip s hs x (vh s x) (mb ε s))
    have honb : ∀ s ∈ Icc 0 T, (t ≤ s ∧ s < t + ε) →
        |ψ s - φ s| ≤ N * K * (3 * δ + δ ^ 2) := by
      intro s hs hon
      have e : ψ s = ∑ x, mb ε s x * (fsm_lag M x (m s) (w x) (u s) -
          fsm_lag M x (m s) (vh s x) (u s)) + ∑ x, mb ε s x *
          (fsm_lag M x (mb ε s) (w x) (u s) - fsm_lag M x (m s) (w x) (u s)) -
          ∑ x, (mb ε s x - m s x) * Φ s x := by
        simp only [hψdef, sl_spike_on hon]
      rw [e]
      exact sl_on_bound (Lf := fun x m' => fsm_lag M x m' (w x) (u s))
        (G := fun x => fsm_lag M x (m s) (w x) (u s) - fsm_lag M x (m s) (vh s x) (u s))
        hK (hmI s hs) (hδ s hs) (hgap s hs) (hΦb s hs) (fun x => hLip s hs x (w x) (mb ε s))
    -- the terminal term
    have hTb : |∑ x, mb ε T x * M.h x (mb ε T) - ∑ x, m T x * M.h x (m T) -
        (mb ε T - m T) ⬝ᵥ u T| ≤ 2 * N * K * δ ^ 2 := by
      have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
      have e : ∑ x, mb ε T x * M.h x (mb ε T) - ∑ x, m T x * M.h x (m T) -
          (mb ε T - m T) ⬝ᵥ u T = ∑ x, mb ε T x * (M.h x (mb ε T) - M.h x (m T)) -
          ∑ x, (mb ε T x - m T x) * (∑ ξ, m T ξ * Dmh ξ x) := by
        simp only [dotProduct, Pi.sub_apply, huT, mul_add, mul_sub, sub_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      rw [e]
      exact sl_off_bound (Lf := fun x m' => M.h x m') (D := Dmh) hK (hmI T hTT) (hδ T hTT)
        (fun ξ => rfl) (fun x => hTayh x (mb ε T)) (fun x => hLiph x (mb ε T))
    -- the three pieces of the integral
    have hsub : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → uIcc a b ⊆ uIcc 0 T := fun a b ha hab hb => by
      rw [uIcc_of_le hab, uIcc_of_le hT]
      exact Icc_subset_Icc ha hb
    have i1 : IntervalIntegrable ψ volume 0 t := hψi.mono_set (hsub 0 t le_rfl ht.1 ht.2.le)
    have i2 : IntervalIntegrable ψ volume t (t + ε) :=
      hψi.mono_set (hsub t (t + ε) ht.1 (by linarith) htε.le)
    have i3 : IntervalIntegrable ψ volume (t + ε) T :=
      hψi.mono_set (hsub (t + ε) T (by linarith [ht.1]) htε.le le_rfl)
    have iφ : IntervalIntegrable φ volume t (t + ε) :=
      hφi.mono_set (hsub t (t + ε) ht.1 (by linarith) htε.le)
    have hI1 : ‖∫ s in (0)..t, ψ s‖ ≤ 2 * N * K * δ ^ 2 * |t - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      filter_upwards [sl_ae_ne t] with s hst hs
      rw [uIoc_of_le ht.1] at hs
      rw [Real.norm_eq_abs]
      exact hoffb s ⟨hs.1.le, hs.2.trans ht.2.le⟩
        (fun h => hst (le_antisymm hs.2 h.1))
    have hI2 : ‖∫ s in t..t + ε, (ψ s - φ s)‖ ≤ N * K * (3 * δ + δ ^ 2) * |t + ε - t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      filter_upwards [sl_ae_ne (t + ε)] with s hst hs
      rw [uIoc_of_le (by linarith)] at hs
      rw [Real.norm_eq_abs]
      exact honb s ⟨ht.1.trans hs.1.le, hs.2.trans htε.le⟩
        ⟨hs.1.le, lt_of_le_of_ne hs.2 hst⟩
    have hI3 : ‖∫ s in (t + ε)..T, ψ s‖ ≤ 2 * N * K * δ ^ 2 * |T - (t + ε)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      filter_upwards [sl_ae_ne T] with s _ hs
      rw [uIoc_of_le htε.le] at hs
      rw [Real.norm_eq_abs]
      exact hoffb s ⟨by linarith [hs.1, ht.1], hs.2⟩ (fun h => absurd h.2 (not_lt.2 hs.1.le))
    have hsplit : (∫ s in (0)..T, ψ s) = (∫ s in (0)..t, ψ s) + (∫ s in t..t + ε, ψ s) +
        ∫ s in (t + ε)..T, ψ s := by
      rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
        intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3]
    have hR : R ε = (∫ s in (0)..t, ψ s) + (∫ s in t..t + ε, (ψ s - φ s)) +
        (∫ s in (t + ε)..T, ψ s) + (∑ x, mb ε T x * M.h x (mb ε T) -
          ∑ x, m T x * M.h x (m T) - (mb ε T - m T) ⬝ᵥ u T) := by
      rw [hRdef]
      simp only
      rw [hid, hsplit, intervalIntegral.integral_sub i2 iφ]
      ring
    rw [hR]
    rw [Real.norm_eq_abs] at hI1 hI2 hI3
    rw [sub_zero, abs_of_nonneg ht.1] at hI1
    rw [show t + ε - t = ε by ring, abs_of_pos hε0] at hI2
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ T - (t + ε))] at hI3
    have hNK : 0 ≤ N * K := mul_nonneg hN0 hK
    have hfin : 2 * N * K * δ ^ 2 * t + N * K * (3 * δ + δ ^ 2) * ε +
        2 * N * K * δ ^ 2 * (T - (t + ε)) + 2 * N * K * δ ^ 2 + 2 * N * K * δ ^ 2 * ε =
        ε * g ε := by
      simp only [hgdef, hδdef]
      ring
    have hpos : 0 ≤ 2 * N * K * δ ^ 2 * ε := by positivity
    calc _ ≤ |∫ s in (0)..t, ψ s| + |∫ s in t..t + ε, (ψ s - φ s)| +
          |∫ s in (t + ε)..T, ψ s| + |∑ x, mb ε T x * M.h x (mb ε T) -
            ∑ x, m T x * M.h x (m T) - (mb ε T - m T) ⬝ᵥ u T| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          exact abs_add_le _ _
      _ ≤ 2 * N * K * δ ^ 2 * t + N * K * (3 * δ + δ ^ 2) * ε +
          2 * N * K * δ ^ 2 * (T - (t + ε)) + 2 * N * K * δ ^ 2 := by
          gcongr
      _ ≤ ε * g ε := by linarith
  -- the limit
  have hnhds : Ioo 0 ε₁ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε₁0
  refine jg_spike_limit (r := R) hφc ?_ ?_ ?_
  · filter_upwards [hnhds] with ε hε
    exact hφi.mono_set (by
      have htε : t + ε ≤ T := by linarith [lt_of_lt_of_le hε.2 (min_le_right _ _)]
      rw [uIcc_of_le (by linarith [hε.1] : t ≤ t + ε), uIcc_of_le hT]
      exact Icc_subset_Icc ht.1 htε)
  · filter_upwards [hnhds] with ε hε
    have := hopt ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
    simp only [hRdef]
    linarith
  · refine squeeze_zero_norm' ?_ (?_ : Tendsto g (𝓝[>] 0) (𝓝 0))
    · filter_upwards [hnhds] with ε hε
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hε.1, div_le_iff₀ hε.1]
      have := hRb ε hε
      linarith
    · have hc : Continuous g := by rw [hgdef]; fun_prop
      have := hc.tendsto 0
      rw [hgdef] at this ⊢
      simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this

/-- BFY, p. 20 [level (a)]: **from the averaged inequality to pointwise minimality**: if
`∑_y m_y (L(y, m, w_y, q) − L(y, m, v̂_y, q)) ≥ 0` for `w = v̂` changed to `v` at the state `x`,
and `m_x > 0`, then `L(x, m, v, q) ≥ L(x, m, v̂_x, q)`. -/
theorem sl_pointwise [DecidableEq X] (M : fsm_Model X V) {m q : X → ℝ} {vh : X → V} {x : X}
    {v : V} (hpos : 0 < m x)
    (h : 0 ≤ ∑ y, m y * (fsm_lag M y m (Function.update vh x v y) q - fsm_lag M y m (vh y) q)) :
    fsm_lag M x m (vh x) q ≤ fsm_lag M x m v q := by
  rw [Finset.sum_eq_single x (fun y _ hy => by
      rw [Function.update_of_ne hy, sub_self, mul_zero])
    (fun hx => absurd (Finset.mem_univ x) hx), Function.update_self] at h
  have := (mul_nonneg_iff_of_pos_left hpos).1 h
  linarith


/-! ## Instances -/

/-- The one-state model with one action and zero costs: the trivial instance of `sl_spike_min`. -/
def sl_trivModel : fsm_Model Unit Unit where
  Q _ _ _ _ := 0
  f _ _ _ := 0
  h _ _ := 0
  rate_nonneg _ _ _ _ _ := le_rfl
  rate_sum _ _ _ := by simp

/-- In the trivial model the constant law `1` is the law of every feedback. -/
theorem sl_triv_isLaw (T : ℝ) (v : ℝ → Unit → Unit) :
    fsm_IsLaw sl_trivModel T (fun _ => 1) (fun _ _ => 1) v (fun _ _ => 1) := by
  refine ⟨rfl, fun s _ => ?_, fun _ _ _ => zero_le_one⟩
  convert hasDerivWithinAt_const s (Icc 0 T) (fun _ : Unit => (1 : ℝ)) using 1
  funext x
  simp [fsm_fpField, fsm_genPath, fsm_gen, vecMul, dotProduct, sl_trivModel]

/-- BFY, p. 20 [level (a)] (non-vacuity of `sl_spike_min`): all its hypotheses hold in the
one-state, one-action model with zero costs (`m = 1`, `u = 0`, `Φ = 0`, `B = LQ = K = 0`). -/
theorem sl_triv_spike_min {T t : ℝ} (ht : t ∈ Ico 0 T) :
    0 ≤ ∑ x : Unit, (fun _ _ => (1 : ℝ)) t x *
      (fsm_lag sl_trivModel x ((fun _ _ => (1 : ℝ)) t) () ((fun _ _ => (0 : ℝ)) t) -
        fsm_lag sl_trivModel x ((fun _ _ => (1 : ℝ)) t) () ((fun _ _ => (0 : ℝ)) t)) := by
  have hL : ∀ x m v q, fsm_lag sl_trivModel x m v q = 0 := fun x m v q => by
    simp [fsm_lag, sl_trivModel]
  have hsp : ∀ ε, sl_spike (X := Unit) (fun (_ : ℝ) (_ : Unit) => ()) (fun _ => ()) t ε =
      fun _ _ => () :=
    fun _ => Subsingleton.elim _ _
  have hrun : ∀ (mb : ℝ → Unit → ℝ) (v : ℝ → Unit → Unit) (p : ℝ → Unit → ℝ),
      fsm_runCost sl_trivModel mb v p = fun _ => 0 := fun _ _ _ => by
    funext s
    simp [fsm_runCost, sl_trivModel]
  refine sl_spike_min sl_trivModel (B := 0) (LQ := 0) (K := 0) (ε₀ := 1) ht one_pos
    (m₀ := fun _ => 1) ⟨fun _ => zero_le_one, by simp⟩ (vh := fun _ _ => ()) (w := fun _ => ())
    (m := fun _ _ => 1) (u := fun _ _ => 0) (Φ := fun _ _ => 0) (mb := fun _ _ _ => 1)
    (DmL := fun _ _ _ _ => 0) (Dmh := fun _ _ => 0) (sl_triv_isLaw T _)
    (fun s _ => by
      convert hasDerivWithinAt_const s (Icc 0 T) (fun _ : Unit => (0 : ℝ)) using 1
      funext x
      simp [hL])
    (fun _ _ => by simp) (fun _ => by simp [sl_trivModel])
    (fun ε _ => by rw [hsp]; exact sl_IsLaw.isRLaw _ (sl_triv_isLaw T _))
    (fun ε _ => le_of_eq (by rw [hsp])) le_rfl (fun _ _ _ _ => by simp [sl_trivModel]) le_rfl
    (fun _ _ _ _ _ => by simp [sl_trivModel]) le_rfl
    (fun _ _ _ _ _ => by simp [hL]) (fun _ _ _ _ _ => by simp [hL])
    (fun _ _ => by simp [sl_trivModel]) (fun _ _ => by simp [sl_trivModel])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [hL]) ?_ ?_ ?_ ?_ ?_
  · simp only [hL, sub_self, mul_zero, Finset.sum_const_zero]
    exact continuousWithinAt_const
  · simp only [hL, sub_self, mul_zero, Finset.sum_const_zero]
    exact intervalIntegrable_const
  · rw [hrun]
    exact intervalIntegrable_const
  · intro ε _
    rw [hrun]
    exact intervalIntegrable_const
  · intro ε _
    simp only [hL, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
    exact intervalIntegrable_const

/-- The two-state model with no transitions and an effort cost `[v = false]`. -/
def sl_nullModel : fsm_Model (Fin 2) Bool where
  Q _ _ _ _ := 0
  f _ _ v := if v then 0 else 1
  h _ _ := 0
  rate_nonneg _ _ _ _ _ := le_rfl
  rate_sum _ _ _ := by simp

/-- BFY, p. 20 [level (a)] (correction 13): **the minimality holds only where `m > 0`**. In
`sl_nullModel` started at `m₀ = δ₀`, the feedback `v̂(x) = [x = 0]` (no effort at state `0`,
effort at the never visited state `1`) is an optimal mean field type control, but at the state
`1`, where `m₁ ≡ 0`, `v̂` does not minimise the Lagrangian: `L(1, m, true, q) < L(1, m, v̂_1, q)`
for every `q`. -/
theorem sl_null_state {T : ℝ} (hT : 0 ≤ T) :
    fsm_IsMFTC sl_nullModel T (fun x => if x = 0 then 1 else 0)
        (fun _ x => decide (x = 0)) (fun _ x => if x = 0 then 1 else 0) ∧
      ∀ t q, (fun (_ : ℝ) (x : Fin 2) => if x = 0 then (1 : ℝ) else 0) t 1 = 0 ∧
        fsm_lag sl_nullModel 1 ((fun _ x => if x = 0 then (1 : ℝ) else 0) t) true q <
          fsm_lag sl_nullModel 1 ((fun _ x => if x = 0 then (1 : ℝ) else 0) t)
            ((fun _ x => decide (x = 0)) t 1) q := by
  set m₀ : Fin 2 → ℝ := fun x => if x = 0 then 1 else 0 with hm₀
  have hlaw : ∀ v : ℝ → Fin 2 → Bool, fsm_IsLaw sl_nullModel T m₀ (fun _ => m₀) v (fun _ => m₀) :=
    fun v => ⟨rfl, fun s _ => by
      convert hasDerivWithinAt_const s (Icc 0 T) m₀ using 1
      funext x
      simp [fsm_fpField, fsm_genPath, fsm_gen, vecMul, dotProduct, sl_nullModel],
      fun _ _ x => by simp only [hm₀]; split_ifs <;> norm_num⟩
  have hc : ∀ (mb : ℝ → Fin 2 → ℝ) (v : ℝ → Fin 2 → Bool) x y,
      ContinuousOn (fun t => sl_nullModel.Q x (mb t) (v t x) y) (Icc 0 T) :=
    fun _ _ _ _ => continuousOn_const
  have hrun0 : fsm_runCost sl_nullModel (fun _ => m₀) (fun _ x => decide (x = 0)) (fun _ => m₀)
      = fun _ => 0 := by
    funext s
    simp [fsm_runCost, sl_nullModel, hm₀, Fin.sum_univ_two]
  refine ⟨⟨hlaw _, by rw [hrun0]; exact intervalIntegrable_const, fun v p hp hint => ?_⟩,
    fun t q => ⟨by simp [hm₀], by simp [fsm_lag, sl_nullModel]⟩⟩
  have heq : EqOn p (fun _ => m₀) (Icc 0 T) :=
    fsm_law_unique sl_nullModel (hc p v) hp
      ((hlaw v).of_rates_indep sl_nullModel (fun _ _ _ _ _ => rfl))
  have hpT : p T = m₀ := heq ⟨hT, le_rfl⟩
  have hh : ∀ x (m' : Fin 2 → ℝ), sl_nullModel.h x m' = 0 := fun _ _ => rfl
  simp only [fsm_cost, hrun0, hh, intervalIntegral.integral_zero, mul_zero,
    Finset.sum_const_zero, add_zero]
  refine intervalIntegral.integral_nonneg hT fun s hs => ?_
  simp only [fsm_runCost]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp.2.2 s hs x) (by
    simp only [sl_nullModel]
    split_ifs <;> norm_num)

end BFY.MeanFieldTypeControl

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Time inconsistency: precommitment versus equilibrium in a mean–variance problem

Bensoussan, Frehse and Yam (2013), Section 4.4, pp. 23–29, at level (a) in a scalar
linear–quadratic instance of (4.23)–(4.24):
`dx = v dt + σ dw`, `J = E[∫₀ᵀ v²/2 dt + (γ/2)x(T)² − x(T)] − (γ/2)(Ex(T))²`, i.e.
`g(x, v) = v`, `f(x, v) = v²/2`, `h(x) = (γ/2)x² − x`, `F = 0`, `Φ(η) = −(γ/2)η²`: the cost is
`E∫ v²/2 + (γ/2) Var x(T) − E x(T)`, with `γ > 0` and `a = σ²/2`. Then
`H(x, q) = inf_v (v²/2 + qv) = −q²/2` at `v̂(q) = −q` (`mv_ham`).

* **The mean map `Ψ` is affine in the LQ case** (`eq_4_26_affine`): for an affine feedback drift
  `G(x, t) = α(t)x + β(t)`, `Ψ(x, t; s) = φ(t)x + ψ(t)` with `φ' = −αφ`, `ψ' = −βφ` solves the
  backward equation (4.26)/(4.31) `−Ψ_t − aΨ_xx − Ψ_x G = 0` (`Ψ_xx = 0`, whatever `a`).
* **The precommitment system (4.26)–(4.27)** in closed form (`eq_4_26_mv`, `eq_4_27_mv`): with
  `w(t) = 1/γ + T − t` and `k = x₀ + T + 1/γ`,
  `u(x, t) = (x − k)²/(2w(t)) + a log(γw(t)) − (x₀ + T) − 1/(2γ) − γ(x₀ + T)²`,
  `Ψ(x, t; s) = k − (k − x) w(s)/w(t)`, the feedback `v̂(x, t) = −u_x = (k − x)/w(t)`, and the mean
  `Ψ(x₀, 0; s) = x₀ + s`. The curvature `u_xx = 1/w` is the scalar Riccati solution
  `p' = p²`, `p(T) = γ`, unique by `BFY.RiccatiODE.ric_unique` and `ric_scalar_rational`
  (`mv_riccati_unique`).
* **The equilibrium system (4.33)–(4.34)** in closed form (`eq_4_33_mv`, `eq_4_34_mv`):
  `V(x, t) = −x + (aγ − 1/2)(T − t)`, `Ψ(x, t; s) = x + s − t`, feedback `v̂ = −V_x = 1`;
  (4.33) holds with the signs as printed: `−V_t − aV_xx = H(x, V_x) + F(x)
  − a(∫_t^T F''Ψₓ² ds + Φ''(Ψ)Ψₓ²) = −1/2 + aγ`.
* **Remark 5 and p. 25** (`mv_remark5`): the precommitment feedback depends on `x₀` (two initial
  conditions give different feedbacks at every `(x, t)`), the equilibrium feedback does not; the
  two agree along the precommitment mean path `x = x₀ + t`.

Departures: an instance, not the general claim; the systems are verified as PDEs (derivatives
as `HasDerivAt`), and the optimality of the precommitment feedback and the spike optimality of
the equilibrium feedback are not proved here (they are the content of (4.12) and of the
derivation of (4.33), formalised at level (b) in `JensenGap`).
-/

namespace BFY.MeanFieldTypeControl

open Set

/-- BFY, p. 24 [level (a)] (mean–variance instance): `v̂ = −q` minimises
`L(x, v, q) = v²/2 + qv`, and `H(x, q) = inf_v (v²/2 + qv) = −q²/2`. -/
theorem mv_ham (q : ℝ) :
    (∀ v : ℝ, (-q) ^ 2 / 2 + q * (-q) ≤ v ^ 2 / 2 + q * v) ∧
      ⨅ v : ℝ, (v ^ 2 / 2 + q * v) = -q ^ 2 / 2 := by
  have hmin : ∀ v : ℝ, (-q) ^ 2 / 2 + q * (-q) ≤ v ^ 2 / 2 + q * v := fun v => by
    nlinarith [sq_nonneg (v + q)]
  refine ⟨hmin, ?_⟩
  have hinf : ⨅ v : ℝ, (v ^ 2 / 2 + q * v) = (-q) ^ 2 / 2 + q * (-q) :=
    IsLeast.csInf_eq ⟨⟨-q, rfl⟩, fun _ ⟨v, hv⟩ => hv ▸ hmin v⟩
  rw [hinf]
  ring

/-- BFY, (4.26) and (4.31), pp. 24, 26 [level (a)]: **`Ψ` is affine in the LQ case**. If the
feedback drift is affine, `G(x, t) = α(t)x + β(t)`, and `φ' = −αφ`, `ψ' = −βφ`, then
`Ψ(x, t) = φ(t)x + ψ(t)` has `Ψ_x = φ`, `Ψ_xx = 0` and solves `−Ψ_t − aΨ_xx − Ψ_x G = 0` for every
diffusion coefficient `a`. -/
theorem eq_4_26_affine {α β φ ψ φ' ψ' : ℝ → ℝ} (a : ℝ) {t : ℝ} (hφ : HasDerivAt φ (φ' t) t)
    (hψ : HasDerivAt ψ (ψ' t) t) (hφ' : φ' t = -α t * φ t) (hψ' : ψ' t = -β t * φ t) (x : ℝ) :
    HasDerivAt (fun r => φ r * x + ψ r) (φ' t * x + ψ' t) t ∧
      HasDerivAt (fun y => φ t * y + ψ t) (φ t) x ∧
      HasDerivAt (fun _ : ℝ => φ t) 0 x ∧
      -(φ' t * x + ψ' t) - a * 0 - φ t * (α t * x + β t) = 0 := by
  refine ⟨(hφ.mul_const x).add hψ, ?_, hasDerivAt_const x _, ?_⟩
  · simpa using ((hasDerivAt_id x).const_mul (φ t)).add_const (ψ t)
  · rw [hφ', hψ']
    ring

/-- The horizon weight `w(t) = 1/γ + T − t` of the mean–variance instance. -/
noncomputable def mv_w (γ T t : ℝ) : ℝ := γ⁻¹ + T - t

/-- The precommitment target `k = x₀ + T + 1/γ`. -/
noncomputable def mv_k (γ T x₀ : ℝ) : ℝ := x₀ + T + γ⁻¹

/-- BFY, (4.27), p. 25 [level (a)] (instance): the precommitment value function
`u(x, t) = (x − k)²/(2w(t)) + a log(γw(t)) − (x₀ + T) − 1/(2γ) − γ(x₀ + T)²`. -/
noncomputable def mv_u (γ a T x₀ t x : ℝ) : ℝ :=
  (x - mv_k γ T x₀) ^ 2 / (2 * mv_w γ T t) + a * Real.log (γ * mv_w γ T t) - (x₀ + T)
    - 1 / (2 * γ) - γ * (x₀ + T) ^ 2

/-- BFY, p. 25 [level (a)] (instance): the precommitment feedback
`v̂(x, t) = −u_x(x, t) = (k − x)/w(t)`. -/
noncomputable def mv_vpc (γ T x₀ t x : ℝ) : ℝ := (mv_k γ T x₀ - x) / mv_w γ T t

/-- BFY, (4.26), p. 24 [level (a)] (instance): the precommitment mean map
`Ψ(x, t; s) = k − (k − x) w(s)/w(t)`. -/
noncomputable def mv_psi (γ T x₀ s t x : ℝ) : ℝ :=
  mv_k γ T x₀ - (mv_k γ T x₀ - x) * mv_w γ T s / mv_w γ T t

/-- The horizon weight is positive up to the horizon: `w(t) ≥ 1/γ > 0` for `t ≤ T`. -/
theorem mv_w_pos {γ T t : ℝ} (hγ : 0 < γ) (ht : t ≤ T) : 0 < mv_w γ T t := by
  unfold mv_w
  have := inv_pos.2 hγ
  linarith

/-- `dw/dt = −1`. -/
theorem mv_w_deriv (γ T t : ℝ) : HasDerivAt (mv_w γ T) (-1) t := by
  unfold mv_w
  simpa using (hasDerivAt_id t).const_sub (γ⁻¹ + T)

/-- BFY, (4.26), pp. 24–25 [level (a)] (instance): **the precommitment mean map**. For
`t, s ≤ T`, `Ψ(x, t; s) = k − (k − x)w(s)/w(t)` solves `−Ψ_t − aΨ_xx − Ψ_x G = 0` with the
precommitment drift `G(x, t) = v̂(x, t) = (k − x)/w(t)` (here `Ψ_t = −(k − x)w(s)/w(t)²`,
`Ψ_x = w(s)/w(t)`, `Ψ_xx = 0`), `Ψ(x, s; s) = x`, and `∫ξ m(ξ, s) dξ = Ψ(x₀, 0; s) = x₀ + s`. -/
theorem eq_4_26_mv {γ : ℝ} (hγ : 0 < γ) (a : ℝ) {T t s : ℝ} (hT : 0 ≤ T) (ht : t ≤ T)
    (hs : s ≤ T) (x₀ x : ℝ) :
    HasDerivAt (fun r => mv_psi γ T x₀ s r x)
      (-(mv_k γ T x₀ - x) * mv_w γ T s / mv_w γ T t ^ 2) t ∧
    HasDerivAt (mv_psi γ T x₀ s t) (mv_w γ T s / mv_w γ T t) x ∧
    HasDerivAt (fun _ : ℝ => mv_w γ T s / mv_w γ T t) 0 x ∧
    (-(-(mv_k γ T x₀ - x) * mv_w γ T s / mv_w γ T t ^ 2) - a * 0
      - mv_w γ T s / mv_w γ T t * mv_vpc γ T x₀ t x = 0) ∧
    mv_psi γ T x₀ s s x = x ∧ mv_psi γ T x₀ s 0 x₀ = x₀ + s := by
  have hw := mv_w_pos hγ ht
  refine ⟨?_, ?_, hasDerivAt_const x _, ?_, ?_, ?_⟩
  · have h := ((mv_w_deriv γ T t).inv hw.ne').const_mul ((mv_k γ T x₀ - x) * mv_w γ T s)
    have h2 := h.const_sub (mv_k γ T x₀)
    refine (h2.congr_deriv (by field_simp)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun r => by simp only [mv_psi, div_eq_mul_inv, Pi.inv_apply]
  · have h := (((hasDerivAt_id x).const_sub (mv_k γ T x₀)).mul_const
      (mv_w γ T s / mv_w γ T t)).const_sub (mv_k γ T x₀)
    refine (h.congr_deriv (by simp)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun y => by simp only [mv_psi, id]; ring
  · simp only [mv_vpc]
    field_simp
    ring
  · have hws := mv_w_pos hγ hs
    simp only [mv_psi]
    field_simp
    ring
  · have hw0 := mv_w_pos (t := 0) hγ hT
    have hws := mv_w_pos hγ hs
    have e : (mv_k γ T x₀ - x₀) * mv_w γ T s / mv_w γ T 0 = mv_w γ T s := by
      have : mv_k γ T x₀ - x₀ = mv_w γ T 0 := by simp only [mv_k, mv_w]; ring
      rw [this]
      field_simp
    rw [mv_psi, e]
    simp only [mv_k, mv_w]
    ring

/-- BFY, (4.27), p. 25 [level (a)] (instance): **the precommitment HJB equation**. For `t ≤ T`,
`u = mv_u` has `u_t = (x − k)²/(2w²) − a/w`, `u_x = (x − k)/w`, `u_xx = 1/w`, and solves
`−u_t − au_xx = H(x, u_x) + F(Ψ(x₀, 0; t)) + F'(Ψ(x₀, 0; t))x` (`F = 0`) with the terminal
condition `u(x, T) = h(x) + Φ(Ψ(x₀, 0; T)) + Φ'(Ψ(x₀, 0; T))x`, `Φ(η) = −(γ/2)η²`; the
feedback is `v̂ = −u_x = (k − x)/w` (`mv_vpc`). -/
theorem eq_4_27_mv {γ : ℝ} (hγ : 0 < γ) (a : ℝ) {T t : ℝ} (hT : 0 ≤ T) (ht : t ≤ T)
    (x₀ x : ℝ) :
    HasDerivAt (fun r => mv_u γ a T x₀ r x)
      ((x - mv_k γ T x₀) ^ 2 / (2 * mv_w γ T t ^ 2) - a / mv_w γ T t) t ∧
    HasDerivAt (mv_u γ a T x₀ t) ((x - mv_k γ T x₀) / mv_w γ T t) x ∧
    HasDerivAt (fun y => (y - mv_k γ T x₀) / mv_w γ T t) (1 / mv_w γ T t) x ∧
    -((x - mv_k γ T x₀) ^ 2 / (2 * mv_w γ T t ^ 2) - a / mv_w γ T t) - a * (1 / mv_w γ T t) =
      (⨅ v : ℝ, (v ^ 2 / 2 + (x - mv_k γ T x₀) / mv_w γ T t * v)) + 0 + 0 * x ∧
    mv_u γ a T x₀ T x = (γ / 2 * x ^ 2 - x) + (-(γ / 2) * mv_psi γ T x₀ T 0 x₀ ^ 2)
      + (-γ * mv_psi γ T x₀ T 0 x₀) * x ∧
    -((x - mv_k γ T x₀) / mv_w γ T t) = mv_vpc γ T x₀ t x := by
  have hw := mv_w_pos hγ ht
  have hγw : γ * mv_w γ T t ≠ 0 := (mul_pos hγ hw).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := ((mv_w_deriv γ T t).inv hw.ne').const_mul ((x - mv_k γ T x₀) ^ 2 / 2)
    have h2 := (((mv_w_deriv γ T t).const_mul γ).log hγw).const_mul a
    have h := (((h1.add h2).sub_const (x₀ + T)).sub_const (1 / (2 * γ))).sub_const
      (γ * (x₀ + T) ^ 2)
    refine (h.congr_deriv (by field_simp; ring)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun r => by
      simp only [mv_u, Pi.inv_apply, Pi.add_apply]
      ring
  · have h1 := (((hasDerivAt_id x).sub_const (mv_k γ T x₀)).pow 2).div_const (2 * mv_w γ T t)
    have h := (((h1.add_const (a * Real.log (γ * mv_w γ T t))).sub_const (x₀ + T)).sub_const
      (1 / (2 * γ))).sub_const (γ * (x₀ + T) ^ 2)
    refine (h.congr_deriv (by simp only [id]; field_simp; ring)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun y => by simp only [mv_u, id, Pi.pow_apply]
  · exact (((hasDerivAt_id x).sub_const (mv_k γ T x₀)).div_const (mv_w γ T t)).congr_deriv
      (by simp)
  · rw [(mv_ham _).2]
    field_simp
    ring
  · rw [(eq_4_26_mv hγ a hT le_rfl le_rfl x₀ x).2.2.2.2.2]
    have hT0 : mv_w γ T T = γ⁻¹ := by simp [mv_w]
    simp only [mv_u, mv_k, hT0, mul_inv_cancel₀ hγ.ne', Real.log_one, mul_zero, add_zero]
    field_simp
    ring
  · simp only [mv_vpc]
    ring

/-- BFY, (4.27), p. 25 [level (a)] (instance; `BFY.RiccatiODE` tools): **the curvature of the
precommitment value is the unique Riccati solution**. Every solution of `p' = p²` on `[0, T]`
with `p(T) = γ` is `p(t) = 1/w(t) = u_xx`: uniqueness `ric_unique` applied with the closed form
`ric_scalar_rational` (`d = 1/γ`). -/
theorem mv_riccati_unique {γ T : ℝ} (hγ : 0 < γ) {p : ℝ → ℝ}
    (hp : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (p t ^ 2) (Icc 0 T) t) (hpT : p T = γ) :
    ∀ t ∈ Icc 0 T, p t = 1 / mv_w γ T t := by
  have hP := (BFY.RiccatiODE.ric_sc_isSol_iff 0 0 1 0 (s := 0) (T := T) p).2
    (fun t ht => (hp t ht).congr_deriv (by ring))
  have hR := BFY.RiccatiODE.ric_scalar_rational (inv_pos.2 hγ) T
  intro t ht
  have h := BFY.RiccatiODE.ric_unique hP hR (by
    simp only [hpT, add_sub_cancel_right, one_div, inv_inv]) t ht
  have h1 := congrFun (congrFun h ()) ()
  simpa [BFY.RiccatiODE.ric_sc, mv_w] using h1

/-- BFY, (4.33), p. 28 [level (a)] (instance): the equilibrium value
`V(x, t) = −x + (aγ − 1/2)(T − t)`. -/
noncomputable def mv_V (a γ T t x : ℝ) : ℝ := -x + (a * γ - 1 / 2) * (T - t)

/-- BFY, (4.33), p. 28 [level (a)] (instance): **the equilibrium HJB equation, with the signs as
printed**. `V = mv_V` has `V_t = −(aγ − 1/2)`, `V_x = −1`, `V_xx = 0` and, with
`Ψ(x, t; s) = x + s − t` (so `Ψₓ = 1`), `F = 0`, `Φ'' = −γ`,
`−V_t − aV_xx = H(x, V_x) + F(x) − a(∫_t^T F''(Ψ)Ψₓ² ds + Φ''(Ψ(x, t; T))Ψₓ²)`,
`V(x, T) = h(x) + Φ(x)`. -/
theorem eq_4_33_mv (a γ T t x : ℝ) :
    HasDerivAt (fun r => mv_V a γ T r x) (-(a * γ - 1 / 2)) t ∧
    HasDerivAt (mv_V a γ T t) (-1) x ∧ HasDerivAt (fun _ : ℝ => (-1 : ℝ)) 0 x ∧
    -(-(a * γ - 1 / 2)) - a * 0 = (⨅ v : ℝ, (v ^ 2 / 2 + (-1) * v)) + 0
      - a * ((∫ _ in t..T, (0 : ℝ) * 1 ^ 2) + (-γ) * 1 ^ 2) ∧
    mv_V a γ T T x = (γ / 2 * x ^ 2 - x) + (-(γ / 2) * x ^ 2) := by
  refine ⟨?_, ?_, hasDerivAt_const x _, ?_, ?_⟩
  · have h := (((hasDerivAt_id t).const_sub T).const_mul (a * γ - 1 / 2)).const_add (-x)
    refine h.congr_deriv (by ring)
  · exact ((hasDerivAt_id x).neg).add_const ((a * γ - 1 / 2) * (T - t))
  · rw [(mv_ham _).2]
    simp only [zero_mul, intervalIntegral.integral_zero]
    ring
  · simp only [mv_V]
    ring

/-- BFY, (4.34), p. 28 [level (a)] (instance): **the equilibrium mean map**:
`Ψ(x, t; s) = x + s − t` has `Ψ_t = −1`, `Ψ_x = 1`, `Ψ_xx = 0`, solves
`−Ψ_t − aΨ_xx − Ψ_x G(x, V_x) = 0` with `G(x, q) = g(x, v̂(q)) = −q` at `q = V_x = −1`, and
`Ψ(x, s; s) = x`. -/
theorem eq_4_34_mv (a s t x : ℝ) :
    HasDerivAt (fun r => x + s - r) (-1) t ∧ HasDerivAt (fun y => y + s - t) 1 x ∧
      HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x ∧ -(-1 : ℝ) - a * 0 - 1 * (-(-1 : ℝ)) = 0 ∧
      x + s - s = x := by
  refine ⟨?_, ?_, hasDerivAt_const x _, by ring, by ring⟩
  · simpa using (hasDerivAt_id t).const_sub (x + s)
  · simpa using ((hasDerivAt_id x).add_const s).sub_const t

/-- BFY, p. 25 and Remark 5, p. 28 [level (a)] (instance): **the precommitment feedback depends
on the initial condition, the equilibrium feedback does not**. For `x₀ ≠ x₀'` the precommitment
feedbacks `(k − x)/w(t)` differ at every `(x, t)`, `t ≤ T`; the equilibrium feedback
`−V_x = 1` (with `V = mv_V`, which does not involve `x₀`) is the same for all initial
conditions; and the two agree along the precommitment mean path `x = x₀ + t`. -/
theorem mv_remark5 {γ : ℝ} (hγ : 0 < γ) (a : ℝ) {T : ℝ} :
    (∀ x₀ x₀', x₀ ≠ x₀' → ∀ t ≤ T, ∀ x, mv_vpc γ T x₀ t x ≠ mv_vpc γ T x₀' t x) ∧
    (∀ t x, HasDerivAt (mv_V a γ T t) (-1) x) ∧
    ∀ x₀, ∀ t ≤ T, mv_vpc γ T x₀ t (x₀ + t) = 1 := by
  refine ⟨fun x₀ x₀' hne t ht x h => hne ?_, fun t x => (eq_4_33_mv a γ T t x).2.1,
    fun x₀ t ht => ?_⟩
  · have hw := mv_w_pos hγ ht
    simp only [mv_vpc, mv_k] at h
    rw [div_left_inj' hw.ne'] at h
    linarith
  · have hw := mv_w_pos hγ ht
    simp only [mv_vpc]
    rw [div_eq_one_iff_eq hw.ne']
    simp only [mv_k, mv_w]
    ring

end BFY.MeanFieldTypeControl

set_option linter.style.longLine false
#print axioms BFY.MeanFieldTypeControl.var_moment_kernel
#print axioms BFY.MeanFieldTypeControl.eq_4_25_kernel
#print axioms BFY.MeanFieldTypeControl.eq_4_25_source
#print axioms BFY.MeanFieldTypeControl.eq_4_25_ham
#print axioms BFY.MeanFieldTypeControl.eq_4_21_dxdm
#print axioms BFY.MeanFieldTypeControl.var_cross_ne
#print axioms BFY.MeanFieldTypeControl.var_integral_hasDerivAt
#print axioms BFY.MeanFieldTypeControl.var_expect_hasDerivAt
#print axioms BFY.MeanFieldTypeControl.oa_tildeCost
#print axioms BFY.MeanFieldTypeControl.oa_tildeTerminal
#print axioms BFY.MeanFieldTypeControl.eq_4_16
#print axioms BFY.MeanFieldTypeControl.eq_4_17
#print axioms BFY.MeanFieldTypeControl.eq_4_8
#print axioms BFY.MeanFieldTypeControl.oa_convexity_needed
#print axioms BFY.MeanFieldTypeControl.jg_nonneg_of_littleO
#print axioms BFY.MeanFieldTypeControl.jg_bigO_insufficient
#print axioms BFY.MeanFieldTypeControl.jg_avg_littleO
#print axioms BFY.MeanFieldTypeControl.jg_spike_limit
#print axioms BFY.MeanFieldTypeControl.jg_taylor3
#print axioms BFY.MeanFieldTypeControl.eq_4_32
#print axioms BFY.MeanFieldTypeControl.jg_collect
#print axioms BFY.MeanFieldTypeControl.eq_4_33_of_spike
#print axioms BFY.MeanFieldTypeControl.sl_IsRLaw
#print axioms BFY.MeanFieldTypeControl.sl_IsLaw.isRLaw
#print axioms BFY.MeanFieldTypeControl.sl_spike
#print axioms BFY.MeanFieldTypeControl.sl_spike_off
#print axioms BFY.MeanFieldTypeControl.sl_spike_on
#print axioms BFY.MeanFieldTypeControl.sl_cost_difference
#print axioms BFY.MeanFieldTypeControl.sl_deriv_bound
#print axioms BFY.MeanFieldTypeControl.sl_gronwallBound_le
#print axioms BFY.MeanFieldTypeControl.sl_coord_le
#print axioms BFY.MeanFieldTypeControl.sl_sum_abs_le
#print axioms BFY.MeanFieldTypeControl.sl_off_bound
#print axioms BFY.MeanFieldTypeControl.sl_on_bound
#print axioms BFY.MeanFieldTypeControl.sl_gronwall
#print axioms BFY.MeanFieldTypeControl.sl_ae_ne
#print axioms BFY.MeanFieldTypeControl.sl_spike_min
#print axioms BFY.MeanFieldTypeControl.sl_pointwise
#print axioms BFY.MeanFieldTypeControl.sl_trivModel
#print axioms BFY.MeanFieldTypeControl.sl_triv_isLaw
#print axioms BFY.MeanFieldTypeControl.sl_triv_spike_min
#print axioms BFY.MeanFieldTypeControl.sl_nullModel
#print axioms BFY.MeanFieldTypeControl.sl_null_state
#print axioms BFY.MeanFieldTypeControl.mftc_model
#print axioms BFY.MeanFieldTypeControl.mftc_lag
#print axioms BFY.MeanFieldTypeControl.eq_4_12
#print axioms BFY.MeanFieldTypeControl.eq_4_19
#print axioms BFY.MeanFieldTypeControl.eq_4_20
#print axioms BFY.MeanFieldTypeControl.eq_4_19_expect
#print axioms BFY.MeanFieldTypeControl.eq_4_21
#print axioms BFY.MeanFieldTypeControl.eq_4_22
#print axioms BFY.MeanFieldTypeControl.mp_instModel
#print axioms BFY.MeanFieldTypeControl.mp_inst_hjbSol
#print axioms BFY.MeanFieldTypeControl.mp_inst_smpReg
#print axioms BFY.MeanFieldTypeControl.mp_inst_smp_bmPath
#print axioms BFY.MeanFieldTypeControl.mv_ham
#print axioms BFY.MeanFieldTypeControl.eq_4_26_affine
#print axioms BFY.MeanFieldTypeControl.mv_w
#print axioms BFY.MeanFieldTypeControl.mv_k
#print axioms BFY.MeanFieldTypeControl.mv_u
#print axioms BFY.MeanFieldTypeControl.mv_vpc
#print axioms BFY.MeanFieldTypeControl.mv_psi
#print axioms BFY.MeanFieldTypeControl.mv_w_pos
#print axioms BFY.MeanFieldTypeControl.mv_w_deriv
#print axioms BFY.MeanFieldTypeControl.eq_4_26_mv
#print axioms BFY.MeanFieldTypeControl.eq_4_27_mv
#print axioms BFY.MeanFieldTypeControl.mv_riccati_unique
#print axioms BFY.MeanFieldTypeControl.mv_V
#print axioms BFY.MeanFieldTypeControl.eq_4_33_mv
#print axioms BFY.MeanFieldTypeControl.eq_4_34_mv
#print axioms BFY.MeanFieldTypeControl.mv_remark5
