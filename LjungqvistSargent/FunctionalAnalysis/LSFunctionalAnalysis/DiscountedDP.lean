/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFunctionalAnalysis.Blackwell
import DeterministicDP.Concavity

/-!
# Discounted dynamic programming

LS, Appendix A.2, pp. 1379–1380: the functional equation (A.2.1) and its operator `T`.

**The operator in control form.** `lsBellman U r g β v x = sup_{u ∈ U(x)} [r(x, u) + βv(g(x, u))]`
acts on arbitrary bounded functions, with a nonempty control set `U(x)` and bounded `r`.
* `lsBellman_isBdd`: `T` maps bounded functions to bounded functions.
* `lsBellman_mono`: `T` is monotone.
* `lsBellman_add_const`: `T(v + c) = Tv + βc`.
* `lsBellman_contraction`: `d_∞(Tv, Tw) ≤ β d_∞(v, w)`, by Blackwell (`theorem_A_1_2`).

**Bounded continuous functions.** The book's existence claim, that `T` maps bounded continuous
functions into bounded continuous functions (cited to SLP), is SLP's Theorem 4.6 in
`RecursiveMethods/DeterministicDP`. That theorem is stated in reduced form: the next state is
chosen from a continuous, compact-valued, nonempty correspondence `Γ`, and the return `F(x, x′)`
is bounded and continuous on its graph (Assumptions 4.3–4.4).
* `section_A_2`: `C_b(X)` is complete, and `T` is monotone, discounts and is a contraction. It
  has a unique fixed point `v`, approached at rate `βⁿ` and uniformly by `vⁿ = Tⁿv⁰` from any
  `v⁰`.
* `section_A_2_concave`: if `F` is concave on the graph and the graph is convex, then `T` maps
  concave functions to concave functions (`lsfa_bellman_maps_concave`), so `v` is concave.

The constraint `x′ ≤ g(x, u)` in (A.2.1) is read as part of the choice: the maximum is over
`u` and `x′` jointly. For nondecreasing `v` the best `x′` is `g(x, u)`
(`lsfa_iSup_le_of_monotone`), which is the equality form the book uses in §A.2.1.
-/

open Filter Topology BoundedContinuousFunction

namespace LS.FunctionalAnalysis

variable {X A : Type*}

/-- LS, (A.2.1), p. 1379, in control form: `(Tv)(x) = sup_{u ∈ U(x)} [r(x, u) + βv(g(x, u))]`. -/
noncomputable def lsBellman (U : X → Set A) (r : X → A → ℝ) (g : X → A → X) (β : ℝ)
    (v : X → ℝ) (x : X) : ℝ :=
  ⨆ u : U x, r x u + β * v (g x u)

variable {U : X → Set A} {r : X → A → ℝ} {g : X → A → X} {β : ℝ}

theorem lsfa_bddAbove_lsBellman {M : ℝ} (hr : ∀ x, ∀ u ∈ U x, |r x u| ≤ M) {v : X → ℝ}
    (hv : StokeyLucasPrescott.MathematicalPreliminaries.IsBdd v) (x : X) :
    BddAbove (Set.range fun u : U x => r x u + β * v (g x u)) := by
  obtain ⟨K, hK⟩ := hv
  refine ⟨M + |β| * K, ?_⟩
  rintro _ ⟨u, rfl⟩
  have h1 := (le_abs_self _).trans (hr x u u.2)
  have h2 : β * v (g x u) ≤ |β| * K := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg β))
  linarith

/-- LS, p. 1379: `T` maps bounded functions to bounded functions. -/
theorem lsBellman_isBdd (hU : ∀ x, (U x).Nonempty) {M : ℝ} (hr : ∀ x, ∀ u ∈ U x, |r x u| ≤ M)
    {v : X → ℝ} (hv : StokeyLucasPrescott.MathematicalPreliminaries.IsBdd v) :
    StokeyLucasPrescott.MathematicalPreliminaries.IsBdd (lsBellman U r g β v) := by
  obtain ⟨K, hK⟩ := hv
  refine ⟨M + |β| * K, fun x => ?_⟩
  have := (hU x).to_subtype
  have hterm : ∀ u : U x, |r x u + β * v (g x u)| ≤ M + |β| * K := fun u => by
    refine (abs_add_le _ _).trans (add_le_add (hr x u u.2) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg β)
  unfold lsBellman
  rw [abs_le]
  constructor
  · obtain ⟨u⟩ := (inferInstance : Nonempty (U x))
    have := le_ciSup (f := fun u : U x => r x u + β * v (g x u))
      (lsfa_bddAbove_lsBellman hr ⟨K, hK⟩ x) u
    linarith [(abs_le.1 (hterm u)).1]
  · exact ciSup_le fun u => (abs_le.1 (hterm u)).2

/-- LS, p. 1380: `T` is **monotone**: `v ≥ w` implies `Tv ≥ Tw`. -/
theorem lsBellman_mono {M : ℝ} (hr : ∀ x, ∀ u ∈ U x, |r x u| ≤ M) (hβ : 0 ≤ β)
    {v w : X → ℝ} (hw : StokeyLucasPrescott.MathematicalPreliminaries.IsBdd w) (hvw : v ≤ w) :
    lsBellman U r g β v ≤ lsBellman U r g β w :=
  fun x => ciSup_mono (lsfa_bddAbove_lsBellman hr hw x) fun _ =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (hvw _) hβ)

/-- LS, p. 1380: `T` **discounts**, with equality: `T(v + c) = Tv + βc`. -/
theorem lsBellman_add_const (hU : ∀ x, (U x).Nonempty) {M : ℝ}
    (hr : ∀ x, ∀ u ∈ U x, |r x u| ≤ M) {v : X → ℝ}
    (hv : StokeyLucasPrescott.MathematicalPreliminaries.IsBdd v) (c : ℝ) :
    lsBellman U r g β (fun x => v x + c) = fun x => lsBellman U r g β v x + β * c := by
  funext x
  have := (hU x).to_subtype
  unfold lsBellman
  rw [← StokeyLucasPrescott.MathematicalPreliminaries.ciSup_add_const
    (lsfa_bddAbove_lsBellman hr hv x)]
  congr 1
  funext u
  ring

/-- LS, p. 1380: `T` satisfies Blackwell's conditions, so `d_∞(Tv, Tw) ≤ β d_∞(v, w)` on
bounded functions. -/
theorem lsBellman_contraction [Nonempty X] (hU : ∀ x, (U x).Nonempty) {M : ℝ}
    (hr : ∀ x, ∀ u ∈ U x, |r x u| ≤ M) (hβ : 0 ≤ β) {v w : X → ℝ}
    (hv : StokeyLucasPrescott.MathematicalPreliminaries.IsBdd v)
    (hw : StokeyLucasPrescott.MathematicalPreliminaries.IsBdd w) :
    StokeyLucasPrescott.MathematicalPreliminaries.supDist (lsBellman U r g β v)
        (lsBellman U r g β w) ≤
      β * StokeyLucasPrescott.MathematicalPreliminaries.supDist v w :=
  theorem_A_1_2 (fun _ _ _ hy hxy => lsBellman_mono hr hβ hy hxy)
    (fun _ hx c _ => (lsBellman_add_const hU hr hx c).le) hv hw

/-- LS, (A.2.1), p. 1379: with the constraint `x′ ≤ y` and `v` nondecreasing, the best `x′` is
`y` itself: `sup_{x′ ≤ y} v(x′) = v(y)`. -/
theorem lsfa_iSup_le_of_monotone {Y : Type*} [Preorder Y] {v : Y → ℝ} (hv : Monotone v)
    (y : Y) : ⨆ x' : {x' // x' ≤ y}, v x' = v y := by
  have : Nonempty {x' // x' ≤ y} := ⟨⟨y, le_rfl⟩⟩
  refine le_antisymm (ciSup_le fun x' => hv x'.2) ?_
  exact le_ciSup (f := fun x' : {x' // x' ≤ y} => v x') ⟨v y, by
    rintro _ ⟨x', rfl⟩; exact hv x'.2⟩ ⟨y, le_rfl⟩

/-- **§A.2** (LS, pp. 1379–1380), via SLP Theorem 4.6. Under SLP's Assumptions 4.3–4.4
(compact-valued continuous feasibility, bounded continuous return, `0 < β < 1`), on the
complete space `C_b(X)` the operator `T` is monotone and discounts, so it is a contraction.
The functional equation `v = Tv` has a unique solution, and the iterates `vⁿ = Tⁿv⁰` converge
to it at rate `βⁿ` and uniformly, from any `v⁰`. -/
theorem section_A_2 {S : Type*} [MetricSpace S] [Nonempty S] {Γ : S → Set S} {F : S × S → ℝ}
    {β : ℝ} (h43 : StokeyLucasPrescott.DeterministicDP.Assumption43 Γ)
    (h44 : StokeyLucasPrescott.DeterministicDP.Assumption44 Γ F β) :
    CompleteSpace (S →ᵇ ℝ) ∧
    (∀ v w : S →ᵇ ℝ, w ≤ v → StokeyLucasPrescott.DeterministicDP.bellman h43 h44 w ≤
      StokeyLucasPrescott.DeterministicDP.bellman h43 h44 v) ∧
    (∀ (v : S →ᵇ ℝ) (c : ℝ), StokeyLucasPrescott.DeterministicDP.bellman h43 h44 (v + const S c) =
      StokeyLucasPrescott.DeterministicDP.bellman h43 h44 v + const S (β * c)) ∧
    IsContractionLS (StokeyLucasPrescott.DeterministicDP.bellman h43 h44) β ∧
    ∃ v : S →ᵇ ℝ, StokeyLucasPrescott.DeterministicDP.bellman h43 h44 v = v ∧
      (∀ w, StokeyLucasPrescott.DeterministicDP.bellman h43 h44 w = w → w = v) ∧
      (∀ v₀ (n : ℕ),
        dist ((StokeyLucasPrescott.DeterministicDP.bellman h43 h44)^[n] v₀) v ≤
          β ^ n * dist v₀ v) ∧
      ∀ v₀, TendstoUniformly
        (fun n => ⇑((StokeyLucasPrescott.DeterministicDP.bellman h43 h44)^[n] v₀)) v atTop := by
  obtain ⟨hβ0, hβ1, hc⟩ := StokeyLucasPrescott.DeterministicDP.bellman_contraction h43 h44
  obtain ⟨v, hv, huniq, hrate, -⟩ := StokeyLucasPrescott.DeterministicDP.theorem_4_6 h43 h44
  refine ⟨inferInstance, fun v w hwv =>
    StokeyLucasPrescott.DeterministicDP.bellman_mono h43 h44 hwv,
    StokeyLucasPrescott.DeterministicDP.bellman_add_const h43 h44, ⟨hβ0.le, hβ1, hc⟩,
    v, hv, huniq, hrate, fun v₀ => ?_⟩
  refine BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 ?_
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => β ^ n * dist v₀ v) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const (dist v₀ v)
  exact squeeze_zero (fun _ => dist_nonneg) (hrate v₀) hlim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

/-- LS, p. 1380: if `F` is concave on the graph of `Γ` and the graph is convex
(SLP Assumption 4.8), then `T` maps concave functions into concave functions. -/
theorem lsfa_bellman_maps_concave {hS : Convex ℝ S} {Γ : S → Set S} {F : S × S → ℝ} {β : ℝ}
    (h43 : StokeyLucasPrescott.DeterministicDP.Assumption43 Γ)
    (h44 : StokeyLucasPrescott.DeterministicDP.Assumption44 Γ F β)
    (hF : ∀ x y x' y', y ∈ Γ x → y' ∈ Γ x' → ∀ (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1),
      θ * F (x, y) + (1 - θ) * F (x', y') ≤
        F (StokeyLucasPrescott.DeterministicDP.cmb hS h0 h1 x x',
          StokeyLucasPrescott.DeterministicDP.cmb hS h0 h1 y y'))
    (h48 : StokeyLucasPrescott.DeterministicDP.Assumption48 hS Γ) {f : S →ᵇ ℝ}
    (hf : StokeyLucasPrescott.DeterministicDP.IsConcaveS hS f) :
    StokeyLucasPrescott.DeterministicDP.IsConcaveS hS
      (StokeyLucasPrescott.DeterministicDP.bellman h43 h44 f) := by
  intro x x' θ h0 h1
  obtain ⟨y, hy, hv, -⟩ := StokeyLucasPrescott.DeterministicDP.exists_bellman_argmax h43 h44 f x
  obtain ⟨y', hy', hv', -⟩ :=
    StokeyLucasPrescott.DeterministicDP.exists_bellman_argmax h43 h44 f x'
  obtain ⟨-, -, -, hmax⟩ := StokeyLucasPrescott.DeterministicDP.exists_bellman_argmax h43 h44 f
    (StokeyLucasPrescott.DeterministicDP.cmb hS h0 h1 x x')
  have hyθ := h48 x y x' y' hy hy' θ h0 h1
  have hFθ := hF x y x' y' hy hy' θ h0 h1
  have hfc := mul_le_mul_of_nonneg_left (hf y y' θ h0 h1) h44.β_pos.le
  rw [hv, hv']
  refine le_trans ?_ (hmax _ hyθ)
  nlinarith

/-- LS, p. 1380: under the same hypotheses the solution of `v = Tv` is concave. -/
theorem section_A_2_concave [Nonempty S] {hS : Convex ℝ S} {Γ : S → Set S} {F : S × S → ℝ}
    {β : ℝ} (h43 : StokeyLucasPrescott.DeterministicDP.Assumption43 Γ)
    (h44 : StokeyLucasPrescott.DeterministicDP.Assumption44 Γ F β)
    (hF : ∀ x y x' y', y ∈ Γ x → y' ∈ Γ x' → ∀ (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1),
      θ * F (x, y) + (1 - θ) * F (x', y') ≤
        F (StokeyLucasPrescott.DeterministicDP.cmb hS h0 h1 x x',
          StokeyLucasPrescott.DeterministicDP.cmb hS h0 h1 y y'))
    (h48 : StokeyLucasPrescott.DeterministicDP.Assumption48 hS Γ) {v : S →ᵇ ℝ}
    (hv : StokeyLucasPrescott.DeterministicDP.bellman h43 h44 v = v) :
    StokeyLucasPrescott.DeterministicDP.IsConcaveS hS v :=
  (StokeyLucasPrescott.DeterministicDP.corollary_1
    (S' := {f : S →ᵇ ℝ | StokeyLucasPrescott.DeterministicDP.IsConcaveS hS f})
    (S'' := {f : S →ᵇ ℝ | StokeyLucasPrescott.DeterministicDP.IsConcaveS hS f})
    (StokeyLucasPrescott.DeterministicDP.bellman_contraction h43 h44) hv
    ⟨0, fun x x' θ _ _ => by simp⟩ (StokeyLucasPrescott.DeterministicDP.isClosed_concave hS)
    (fun _ hf => lsfa_bellman_maps_concave h43 h44 hF h48 hf)
    (fun _ hf => lsfa_bellman_maps_concave h43 h44 hF h48 hf)).1

end LS.FunctionalAnalysis
