/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYMeanFieldGames.Examples
import Mathlib.Analysis.Calculus.ParametricIntegral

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
