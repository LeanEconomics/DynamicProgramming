/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFunctionalAnalysis.Contraction
import MathematicalPreliminaries.Blackwell
import DeterministicDP.BoundedReturns

/-!
# Blackwell's sufficient conditions

LS, Appendix A.1, pp. 1378–1379: Definition A.1.8 and Theorem A.1.2.

Two spaces of functions with the sup distance are used.

* Arbitrary bounded functions `X → ℝ` with SLP's `supDist` (`theorem_A_1_2`, from SLP
  Theorem 3.3 in `RecursiveMethods/MathematicalPreliminaries`).
* Bounded continuous functions `Y →ᵇ ℝ` on any topological space (`theorem_A_1_2_bcf`, from
  `StokeyLucasPrescott.DeterministicDP.blackwell`). With the discrete topology these are all
  the bounded functions, so this form also covers finite and countable state spaces.

The book's discounting condition is required for positive constants `c > 0` only; the case
`c = 0` follows from monotonicity, so the hypotheses are exactly the book's.

* `def_A_1_8`: the pointwise order.
* `blackwell_contractingWith`: monotone and discounting with `β < 1` gives Mathlib's
  `ContractingWith` and Definition A.1.7.
* `blackwell_fixedPoint`: the resulting fixed point theorem on `Y →ᵇ ℝ`: a unique fixed point,
  `‖Tⁿv₀ − v‖ ≤ βⁿ‖v₀ − v‖`, and uniform convergence of `Tⁿv₀`. Later chapters use this form.
-/

open Filter Topology BoundedContinuousFunction

namespace LS.FunctionalAnalysis

/-- **Definition A.1.8** (LS, p. 1378): for functions, `x ≥ y` iff `x(t) ≥ y(t)` at every `t`;
on bounded continuous functions the order is the same. -/
theorem def_A_1_8 {Y : Type*} [TopologicalSpace Y] (x y : Y →ᵇ ℝ) :
    y ≤ x ↔ ∀ t, y t ≤ x t :=
  Iff.rfl

/-- **Theorem A.1.2 (Blackwell's sufficient conditions)** (LS, pp. 1378–1379), on bounded
functions `X → ℝ` with `d_∞(x, y) = supₜ |x(t) − y(t)|`: if `T` is (a) monotone and
(b) discounts, `T(x + c) ≤ T(x) + βc` for every `c > 0`, then
`d_∞(T(x), T(y)) ≤ β d_∞(x, y)`. -/
theorem theorem_A_1_2 {X : Type*} [Nonempty X] {T : (X → ℝ) → (X → ℝ)} {β : ℝ}
    (hmono : ∀ x y, StokeyLucasPrescott.MathematicalPreliminaries.IsBdd x →
      StokeyLucasPrescott.MathematicalPreliminaries.IsBdd y → x ≤ y → T x ≤ T y)
    (hdisc : ∀ x, StokeyLucasPrescott.MathematicalPreliminaries.IsBdd x → ∀ c : ℝ, 0 < c →
      T (fun t => x t + c) ≤ fun t => T x t + β * c)
    {x y : X → ℝ} (hx : StokeyLucasPrescott.MathematicalPreliminaries.IsBdd x)
    (hy : StokeyLucasPrescott.MathematicalPreliminaries.IsBdd y) :
    StokeyLucasPrescott.MathematicalPreliminaries.supDist (T x) (T y) ≤
      β * StokeyLucasPrescott.MathematicalPreliminaries.supDist x y := by
  refine StokeyLucasPrescott.MathematicalPreliminaries.theorem_3_3 hmono (fun f hf a ha => ?_)
    hx hy
  rcases ha.eq_or_lt with rfl | ha
  · intro t
    simp only [add_zero, mul_zero]
    exact le_rfl
  · exact hdisc f hf a ha

variable {Y : Type*} [TopologicalSpace Y]

/-- **Theorem A.1.2** (LS, pp. 1378–1379) on bounded continuous functions `Y →ᵇ ℝ`: a monotone
operator that discounts positive constants satisfies `d_∞(T(x), T(y)) ≤ β d_∞(x, y)`. -/
theorem theorem_A_1_2_bcf {T : (Y →ᵇ ℝ) → (Y →ᵇ ℝ)} {β : ℝ} (hβ : 0 ≤ β)
    (hmono : ∀ x y, x ≤ y → T x ≤ T y)
    (hdisc : ∀ x (c : ℝ), 0 < c → T (x + const Y c) ≤ T x + const Y (β * c)) (x y : Y →ᵇ ℝ) :
    dist (T x) (T y) ≤ β * dist x y := by
  refine StokeyLucasPrescott.DeterministicDP.blackwell hβ hmono (fun f a ha => ?_) x y
  rcases ha.eq_or_lt with rfl | ha
  · have h0 : ∀ g : Y →ᵇ ℝ, g + const Y 0 = g := fun g => by ext; simp
    rw [h0, mul_zero, h0]
  · exact hdisc f a ha

/-- Theorem A.1.2: with `β < 1`, `T` is a contraction with modulus `β` (Definition A.1.7 and
Mathlib's `ContractingWith`). -/
theorem blackwell_contractingWith {T : (Y →ᵇ ℝ) → (Y →ᵇ ℝ)} {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hmono : ∀ x y, x ≤ y → T x ≤ T y)
    (hdisc : ∀ x (c : ℝ), 0 < c → T (x + const Y c) ≤ T x + const Y (β * c)) :
    IsContractionLS T β ∧ ContractingWith ⟨β, hβ⟩ T := by
  have h : IsContractionLS T β := ⟨hβ, hβ1, theorem_A_1_2_bcf hβ hmono hdisc⟩
  exact ⟨h, (isContractionLS_iff hβ).1 h⟩

/-- Blackwell's conditions with Theorem A.1.1 on `Y →ᵇ ℝ`: `T` has a unique fixed point `v`,
`d_∞(Tⁿv₀, v) ≤ βⁿ d_∞(v₀, v)`, and `Tⁿv₀ → v` uniformly, for every `v₀`. -/
theorem blackwell_fixedPoint {T : (Y →ᵇ ℝ) → (Y →ᵇ ℝ)} {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hmono : ∀ x y, x ≤ y → T x ≤ T y)
    (hdisc : ∀ x (c : ℝ), 0 < c → T (x + const Y c) ≤ T x + const Y (β * c)) :
    ∃ v, T v = v ∧ (∀ w, T w = w → w = v) ∧
      (∀ v₀ (n : ℕ), dist (T^[n] v₀) v ≤ β ^ n * dist v₀ v) ∧
      ∀ v₀, TendstoUniformly (fun n => ⇑(T^[n] v₀)) v atTop := by
  obtain ⟨h, -⟩ := blackwell_contractingWith hβ hβ1 hmono hdisc
  obtain ⟨v, hv, huniq, hlim⟩ := theorem_A_1_1 h
  refine ⟨v, hv, huniq, fun v₀ n => ?_, fun v₀ =>
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hlim v₀)⟩
  have := h.dist_iterate n v₀ v
  rwa [Function.iterate_fixed hv] at this

end LS.FunctionalAnalysis
