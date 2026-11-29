/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Logic.Relation
import LSOptimalTaxation.ExAnte

/-!
# Proposition 2: the ex ante capital tax varies around zero (LS §16.11, pp. 685–688)

Ljungqvist and Sargent (LS), §16.11 and §16.11.1, following Zhu (1992). The stationary Ramsey
equilibrium is a Markov chain on the states `x = (s, k)` with transition weights
`Q x y = π(s'|s)` when `y = (s', k'(s, k))`, and the operator of (16.11.6) is
`ΓH(x) = ∑_y Q x y ω(y)H(y) / ∑_y Q x y ω(y)` (`zpGamma`), a weighted average with
`ΓH* = H*` for constants (`zp_gamma_const`).

Setting. The state space of the stationary equilibrium is a finite type `X`, the support of the
stationary distribution `P^∞` (weights `μ x > 0`, `∑ μ = 1`), and ergodicity is irreducibility
of the chain on it. On a finite support the minimum `H⁻` and maximum `H⁺` of (16.11.7) are
attained, the "regularity conditions" the book invokes. The book states the result for a
stationary ergodic process on `S × [0, k̄]`; the case of a continuum of recurrent states (where
essential extrema need not be attained) is not covered.

* The proof of §16.11.1: if `H ≥ ΓH` everywhere (16.11.8a), the minimum propagates to all
  successors and, by irreducibility, `H` is constant (16.11.8c) (`zp_min_step`,
  `zp_constant_of_le`); likewise for `H ≤ ΓH` (16.11.8b) via the maximum (`zp_constant_of_ge`).
* **Proposition 2** (a) and (b) (`proposition_2`), from the sign correspondence (16.11.6); and
  in terms of the economy's stationary primitives, with the correspondence derived from
  (16.11.2) and (16.11.4) (`proposition_2_econ`). With `H` constant (the CRRA-separable class,
  `ea_crra_H`), the ex ante tax is zero everywhere (`proposition_2_const`).
-/

namespace LS.OptimalTaxation

variable {X : Type*} [Fintype X]

/-- LS, (16.11.6), p. 687: `ΓH(x) = ∑_y Q(x, y)ω(y)H(y) / ∑_y Q(x, y)ω(y)`. -/
noncomputable def zpGamma (Q : X → X → ℝ) (ω H : X → ℝ) (x : X) : ℝ :=
  (∑ y, Q x y * ω y * H y) / ∑ y, Q x y * ω y

/-- LS, p. 688: `ΓH* = H*` for any constant `H*`. -/
theorem zp_gamma_const {Q : X → X → ℝ} {ω : X → ℝ} {x : X} (hpos : 0 < ∑ y, Q x y * ω y)
    (Λ : ℝ) : zpGamma Q ω (fun _ => Λ) x = Λ := by
  unfold zpGamma
  rw [← Finset.sum_mul]
  field_simp

/-- `Γ` is odd: `Γ(−H) = −ΓH`. -/
theorem zp_gamma_neg (Q : X → X → ℝ) (ω H : X → ℝ) (x : X) :
    zpGamma Q ω (fun y => -H y) x = -zpGamma Q ω H x := by
  unfold zpGamma
  rw [← neg_div, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

/-- LS, p. 688: the minimum propagates. If `H ≥ m` everywhere, `H(x) = m` and `ΓH(x) ≤ H(x)`,
then `H(y) = m` at every successor `y` of `x` (`Q(x, y) > 0`). -/
theorem zp_min_step {Q : X → X → ℝ} {ω H : X → ℝ} {x : X} {m : ℝ} (hQ : ∀ y, 0 ≤ Q x y)
    (hω : ∀ y, 0 < ω y) (hpos : 0 < ∑ y, Q x y * ω y) (hmin : ∀ y, m ≤ H y) (hx : H x = m)
    (hle : zpGamma Q ω H x ≤ H x) : ∀ y, 0 < Q x y → H y = m := by
  have hsum : ∑ y, Q x y * ω y * (H y - m) ≤ 0 := by
    have e : ∑ y, Q x y * ω y * (H y - m) =
        (zpGamma Q ω H x - m) * ∑ y, Q x y * ω y := by
      unfold zpGamma
      rw [sub_mul, div_mul_cancel₀ _ hpos.ne', Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
  have hnn : ∀ y ∈ Finset.univ, 0 ≤ Q x y * ω y * (H y - m) := fun y _ =>
    mul_nonneg (mul_nonneg (hQ y) (hω y).le) (by linarith [hmin y])
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hsum
    (Finset.sum_nonneg hnn))
  intro y hy
  have := hz y (Finset.mem_univ y)
  have hqw : Q x y * ω y ≠ 0 := (mul_pos hy (hω y)).ne'
  have := (mul_eq_zero.1 this).resolve_left hqw
  linarith

/-- LS, (16.11.8a) ⇒ (16.11.8c), p. 688: on an irreducible chain, if `H ≥ ΓH` everywhere then
`H` is constant (`H* = H⁻`). -/
theorem zp_constant_of_le [Nonempty X] {Q : X → X → ℝ} {ω H : X → ℝ}
    (hirr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hQ : ∀ x y, 0 ≤ Q x y) (hω : ∀ y, 0 < ω y) (hpos : ∀ x, 0 < ∑ y, Q x y * ω y)
    (hle : ∀ x, zpGamma Q ω H x ≤ H x) : ∃ Λ, ∀ x, H x = Λ := by
  obtain ⟨x0, hx0⟩ := Finite.exists_min H
  refine ⟨H x0, fun y => ?_⟩
  induction hirr x0 y with
  | refl => rfl
  | tail _ hbc ih => exact zp_min_step (hQ _) hω (hpos _) hx0 ih (hle _) _ hbc

/-- LS, (16.11.8b) ⇒ (16.11.8c), p. 688: on an irreducible chain, if `H ≤ ΓH` everywhere then
`H` is constant (`H* = H⁺`), by the argument for the maximum. -/
theorem zp_constant_of_ge [Nonempty X] {Q : X → X → ℝ} {ω H : X → ℝ}
    (hirr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hQ : ∀ x y, 0 ≤ Q x y) (hω : ∀ y, 0 < ω y) (hpos : ∀ x, 0 < ∑ y, Q x y * ω y)
    (hge : ∀ x, H x ≤ zpGamma Q ω H x) : ∃ Λ, ∀ x, H x = Λ := by
  obtain ⟨Λ, hΛ⟩ := zp_constant_of_le (H := fun y => -H y) hirr hQ hω hpos fun x => by
    rw [zp_gamma_neg]
    linarith [hge x]
  exact ⟨-Λ, fun x => by linarith [hΛ x]⟩

/-- With full-support weights summing to one, an event has probability one iff it holds at
every state. -/
theorem zp_prob_one {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (hμ1 : ∑ x, μ x = 1) (p : X → Prop)
    [DecidablePred p] : ∑ x ∈ Finset.univ.filter p, μ x = 1 ↔ ∀ x, p x := by
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ p μ
  rw [hμ1] at hsplit
  constructor
  · intro h x
    by_contra hx
    have hpos : 0 < ∑ y ∈ Finset.univ.filter (fun y => ¬p y), μ y :=
      Finset.sum_pos (fun y _ => hμ y) ⟨x, by simp [hx]⟩
    linarith
  · intro h
    have : Finset.univ.filter (fun y => ¬p y) = ∅ := by
      ext x; simp [h x]
    rw [this, Finset.sum_empty] at hsplit
    linarith

/-- With full-support weights, an event has positive probability iff it holds at some state. -/
theorem zp_prob_pos {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (p : X → Prop) [DecidablePred p] :
    0 < ∑ x ∈ Finset.univ.filter p, μ x ↔ ∃ x, p x := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have : Finset.univ.filter p = ∅ := by ext x; simp [hne x]
    rw [this, Finset.sum_empty] at h
    exact lt_irrefl _ h
  · rintro ⟨x, hx⟩
    exact Finset.sum_pos (fun y _ => hμ y) ⟨x, by simp [hx]⟩

/-- **Proposition 2** (LS, p. 686), on a finite irreducible stationary chain with full-support
stationary weights `μ` (`P^∞`): if the ex ante tax `τ̄` has the sign of `H − ΓH` (16.11.6), then
(a) either `P^∞(τ̄ = 0) = 1`, or `P^∞(τ̄ > 0) > 0` and `P^∞(τ̄ < 0) > 0`; and
(b) `P^∞(τ̄ = 0) = 1` iff `P^∞(H = Λ) = 1` for some constant `Λ`. -/
theorem proposition_2 {Q : X → X → ℝ} {ω H τ μ : X → ℝ}
    (hirr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hQ : ∀ x y, 0 ≤ Q x y) (hω : ∀ y, 0 < ω y) (hpos : ∀ x, 0 < ∑ y, Q x y * ω y)
    (hsign : ∀ x, (0 ≤ τ x ↔ zpGamma Q ω H x ≤ H x) ∧ (τ x ≤ 0 ↔ H x ≤ zpGamma Q ω H x))
    (hμ : ∀ x, 0 < μ x) (hμ1 : ∑ x, μ x = 1) :
    (∑ x ∈ Finset.univ.filter (fun x => τ x = 0), μ x = 1 ∨
        (0 < ∑ x ∈ Finset.univ.filter (fun x => 0 < τ x), μ x ∧
          0 < ∑ x ∈ Finset.univ.filter (fun x => τ x < 0), μ x)) ∧
      (∑ x ∈ Finset.univ.filter (fun x => τ x = 0), μ x = 1 ↔
        ∃ Λ, ∑ x ∈ Finset.univ.filter (fun x => H x = Λ), μ x = 1) := by
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hμ1
  have hconst : ∀ Λ, (∀ x, H x = Λ) → ∀ x, τ x = 0 := by
    intro Λ hΛ x
    have hH : H = fun _ => Λ := funext hΛ
    have hg : zpGamma Q ω H x = H x := by rw [hH, zp_gamma_const (hpos x)]
    exact le_antisymm ((hsign x).2.2 hg.ge) ((hsign x).1.2 hg.le)
  have hb : (∀ x, τ x = 0) ↔ ∃ Λ, ∀ x, H x = Λ := by
    constructor
    · intro h
      exact zp_constant_of_le hirr hQ hω hpos fun x => (hsign x).1.1 (h x).ge
    · rintro ⟨Λ, hΛ⟩
      exact hconst Λ hΛ
  rw [zp_prob_one hμ hμ1, zp_prob_pos hμ, zp_prob_pos hμ]
  refine ⟨?_, ?_⟩
  · by_cases hall : ∀ x, τ x = 0
    · exact Or.inl hall
    · right
      by_contra hn
      apply hall
      rw [not_and_or] at hn
      rcases hn with h | h
      · push Not at h
        obtain ⟨Λ, hΛ⟩ := zp_constant_of_ge hirr hQ hω hpos fun x => (hsign x).2.1 (h x)
        exact hconst Λ hΛ
      · push Not at h
        obtain ⟨Λ, hΛ⟩ := zp_constant_of_le hirr hQ hω hpos fun x => (hsign x).1.1 (h x)
        exact hconst Λ hΛ
  · rw [hb]
    simp_rw [zp_prob_one hμ hμ1]

/-- **Proposition 2** (LS, p. 686) in terms of the stationary Ramsey equilibrium's primitives:
at every state `x`, `u_c(x) > 0`, `H(x) = V_c/u_c > 0`, `ω = u_c[F_k + 1 − δ] > 0`, the
stationary (16.11.4) `u_c(x)H(x) = β∑_y Q(x, y)ω(y)H(y)` holds, and the ex ante tax satisfies
the stationary (16.11.2): `τ̄(x) ≥ 0` iff `u_c(x) ≤ β∑_y Q(x, y)ω(y)`, `τ̄(x) ≤ 0` iff the
reverse. Then (a) and (b) of Proposition 2 hold. -/
theorem proposition_2_econ {β : ℝ} {Q : X → X → ℝ} {ω H τ μ uc : X → ℝ} (hβ : 0 < β)
    (hirr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hQ : ∀ x y, 0 ≤ Q x y) (hω : ∀ y, 0 < ω y) (hpos : ∀ x, 0 < ∑ y, Q x y * ω y)
    (hH : ∀ x, 0 < H x) (h114 : ∀ x, uc x * H x = β * ∑ y, Q x y * ω y * H y)
    (h112 : ∀ x, (0 ≤ τ x ↔ uc x ≤ β * ∑ y, Q x y * ω y) ∧
      (τ x ≤ 0 ↔ β * ∑ y, Q x y * ω y ≤ uc x))
    (hμ : ∀ x, 0 < μ x) (hμ1 : ∑ x, μ x = 1) :
    (∑ x ∈ Finset.univ.filter (fun x => τ x = 0), μ x = 1 ∨
        (0 < ∑ x ∈ Finset.univ.filter (fun x => 0 < τ x), μ x ∧
          0 < ∑ x ∈ Finset.univ.filter (fun x => τ x < 0), μ x)) ∧
      (∑ x ∈ Finset.univ.filter (fun x => τ x = 0), μ x = 1 ↔
        ∃ Λ, ∑ x ∈ Finset.univ.filter (fun x => H x = Λ), μ x = 1) := by
  refine proposition_2 hirr hQ hω hpos (fun x => ?_) hμ hμ1
  have h5 := eq_16_11_5 (pc := Q x) (ω := ω) (Hs := H) hβ (hH x) (hpos x) (h114 x)
  exact ⟨(h112 x).1.trans h5.1, (h112 x).2.trans h5.2⟩

/-- LS, p. 686: when `V_c/u_c` is a constant `Λ` (for `u = c^{1−σ}/(1 − σ) + v(ℓ)`,
`Λ = 1 + Φ(1 − σ)`, `ea_crra_H`), `ΓH = H` and the ex ante capital tax is zero in every state. -/
theorem proposition_2_const {Q : X → X → ℝ} {ω H τ : X → ℝ} {Λ : ℝ}
    (hpos : ∀ x, 0 < ∑ y, Q x y * ω y) (hH : ∀ x, H x = Λ)
    (hsign : ∀ x, (0 ≤ τ x ↔ zpGamma Q ω H x ≤ H x) ∧ (τ x ≤ 0 ↔ H x ≤ zpGamma Q ω H x)) :
    ∀ x, τ x = 0 := by
  intro x
  have hH' : H = fun _ => Λ := funext hH
  have hg : zpGamma Q ω H x = H x := by rw [hH', zp_gamma_const (hpos x)]
  exact le_antisymm ((hsign x).2.2 hg.ge) ((hsign x).1.2 hg.le)

end LS.OptimalTaxation
