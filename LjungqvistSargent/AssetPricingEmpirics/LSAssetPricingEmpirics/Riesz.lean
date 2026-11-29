/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Riesz representation theorem

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Appendix A of Chapter 14,
pp. 599–601.

`X` is a real Hilbert space (for the book, a space of random variables with `⟨x₁, x₂⟩ = E(x₁x₂)`)
and `φ` a continuous linear functional with null space `N = N(φ)`.

* **Theorem 14.A.1**: there is a unique `y ∈ X` with `φ(x) = ⟨x, y⟩` for all `x` (`theorem_14_A_1`,
  via Mathlib's `InnerProductSpace.toDual`); for `X = L²(P)` this is `φ(x) = E(yx)` (14.A.1)
  (`theorem_14_A_1_L2`).
* The book's proof: `N` is closed (`riesz_ker_closed`); if `φ ≠ 0` there is a nonzero
  `x₁ ∈ N⊥` (`riesz_exists_x1`); `N⊥` is spanned by `x₁` (`riesz_orth_one_dim`); the candidate
  `y = φ(x₁)/⟨x₁, x₁⟩ · x₁` (14.A.2) is in `N⊥`, with `φ(y) = ⟨y, y⟩ = φ(x₁)²/⟨x₁, x₁⟩`
  (`eq_14_A_2`); the regression residual `x − ay`, `a = ⟨x, y⟩/⟨y, y⟩` (14.A.3)–(14.A.4), is in
  `N` (`eq_14_A_3`), so `φ(x) = aφ(y) = ⟨x, y⟩` (`riesz_book_proof`).
* Remark (p. 600): on a closed subspace `M`, the representers of `φ` are exactly `y + ε`,
  `ε ∈ M⊥` (`riesz_remark`), and there are many when `M ≠ X` (`riesz_remark_many`).

Departure (printed error, p. 600): the proof states `φ(y) = ⟨x, y⟩/⟨x₁, x₁⟩`; the correct value
is `φ(y) = φ(x₁)²/⟨x₁, x₁⟩` (`eq_14_A_2`), and the printed formula fails for `X = ℝ`, `φ = id`,
`x₁ = 1`, `x = 2` (`riesz_printed_counterexample`). The text also says "projection of `x₁` on
`y`" where the projection of `x` on `y` is meant.
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem 14.A.1** (Riesz representation, LS, p. 599): for a continuous linear functional
`φ` on a real Hilbert space there is a unique `y` with `φ(x) = ⟨x, y⟩` for all `x`. -/
theorem theorem_14_A_1 [CompleteSpace E] (φ : E →L[ℝ] ℝ) :
    ∃! y : E, ∀ x, φ x = inner ℝ x y := by
  refine ⟨(InnerProductSpace.toDual ℝ E).symm φ, fun x => ?_, fun y hy => ?_⟩
  · rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  · refine ext_inner_left ℝ fun v => ?_
    have h1 : inner ℝ v y = φ v := by rw [hy v]
    have h2 : inner ℝ v ((InnerProductSpace.toDual ℝ E).symm φ) = φ v := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rw [h1, h2]

/-- LS, (14.A.1), p. 599: in `L²(P)`, every continuous linear functional is `φ(x) = E(yx)` for a
unique `y`. -/
theorem theorem_14_A_1_L2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (φ : Lp ℝ 2 P →L[ℝ] ℝ) : ∃! y : Lp ℝ 2 P, ∀ x, φ x = ∫ ω, y ω * x ω ∂P := by
  obtain ⟨y, hy, huniq⟩ := theorem_14_A_1 φ
  have e : ∀ x y : Lp ℝ 2 P, inner ℝ x y = ∫ ω, y ω * x ω ∂P := fun x y => by
    rw [L2.inner_def]
    congr 1
  refine ⟨y, fun x => by rw [hy x, e], fun y' hy' => huniq y' fun x => by rw [hy' x, e]⟩

/-- LS, p. 599: the null space `N(φ)` is a closed linear subspace. -/
theorem riesz_ker_closed (φ : E →L[ℝ] ℝ) : IsClosed (LinearMap.ker (φ : E →ₗ[ℝ] ℝ) : Set E) :=
  φ.isClosed_ker

/-- LS, p. 599: if `N(φ) ≠ X` (`φ ≠ 0`) there is a nonzero `x₁ ∈ N⊥`. -/
theorem riesz_exists_x1 [CompleteSpace E] (φ : E →L[ℝ] ℝ) (hφ : φ ≠ 0) :
    ∃ x₁ ∈ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))ᗮ, x₁ ≠ 0 := by
  refine ⟨(InnerProductSpace.toDual ℝ E).symm φ, ?_, ?_⟩
  · rw [Submodule.mem_orthogonal]
    intro u hu
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    exact hu
  · intro h
    apply hφ
    ext x
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := x), h, inner_zero_left]
    rfl

/-- `φ(x₁) ≠ 0` for a nonzero `x₁ ∈ N⊥`. -/
theorem riesz_phi_x1_ne (φ : E →L[ℝ] ℝ) {x₁ : E}
    (hx₁ : x₁ ∈ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))ᗮ) (h0 : x₁ ≠ 0) : φ x₁ ≠ 0 := by
  intro h
  have hmem : x₁ ∈ LinearMap.ker (φ : E →ₗ[ℝ] ℝ) := h
  have := Submodule.inner_right_of_mem_orthogonal hmem hx₁
  exact h0 (inner_self_eq_zero.1 this)

/-- LS, pp. 599–600: `N⊥` consists of the scalar multiples of `x₁`: every `v ∈ N⊥` satisfies
`φ(x₁)v = φ(v)x₁` (two vectors of `N⊥` are linearly dependent). -/
theorem riesz_orth_one_dim (φ : E →L[ℝ] ℝ) {x₁ v : E}
    (hx₁ : x₁ ∈ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))ᗮ) (hv : v ∈ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))ᗮ) :
    φ x₁ • v = φ v • x₁ := by
  set w := φ x₁ • v - φ v • x₁
  have hN : w ∈ LinearMap.ker (φ : E →ₗ[ℝ] ℝ) := by
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, w, map_sub, map_smul,
      smul_eq_mul]
    ring
  have hO : w ∈ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))ᗮ :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ hx₁)
  have := Submodule.inner_right_of_mem_orthogonal hN hO
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

/-- LS, (14.A.2), p. 600: the candidate `y = φ(x₁)/⟨x₁, x₁⟩ · x₁` lies in `N⊥` and (corrected)
`φ(y) = φ(x₁)²/⟨x₁, x₁⟩ = ⟨y, y⟩`. -/
theorem eq_14_A_2 (φ : E →L[ℝ] ℝ) {x₁ : E}
    (hx₁ : x₁ ∈ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))ᗮ) :
    (φ x₁ / inner ℝ x₁ x₁) • x₁ ∈ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))ᗮ ∧
      φ ((φ x₁ / inner ℝ x₁ x₁) • x₁) = φ x₁ ^ 2 / inner ℝ x₁ x₁ ∧
      inner ℝ ((φ x₁ / inner ℝ x₁ x₁) • x₁) ((φ x₁ / inner ℝ x₁ x₁) • x₁) =
        φ x₁ ^ 2 / inner ℝ x₁ x₁ := by
  refine ⟨Submodule.smul_mem _ _ hx₁, ?_, ?_⟩
  · rw [map_smul, smul_eq_mul]
    ring
  · rw [real_inner_smul_left, real_inner_smul_right]
    rcases eq_or_ne x₁ 0 with h | h
    · simp [h]
    · have : inner ℝ x₁ x₁ ≠ 0 := fun h' => h (inner_self_eq_zero.1 h')
      field_simp

/-- LS, (14.A.3)–(14.A.4), p. 600: every vector orthogonal to `y` (in particular the regression
residual `x − ay`, `a = ⟨x, y⟩/⟨y, y⟩`) lies in `N`. -/
theorem eq_14_A_3 (φ : E →L[ℝ] ℝ) {x₁ : E}
    (hx₁ : x₁ ∈ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))ᗮ) (h0 : x₁ ≠ 0) (x : E) :
    let y := (φ x₁ / inner ℝ x₁ x₁) • x₁
    inner ℝ (x - (inner ℝ x y / inner ℝ y y) • y) y = 0 ∧
      x - (inner ℝ x y / inner ℝ y y) • y ∈ LinearMap.ker (φ : E →ₗ[ℝ] ℝ) := by
  intro y
  have hφ := riesz_phi_x1_ne φ hx₁ h0
  have hxx : inner ℝ x₁ x₁ ≠ 0 := fun h => h0 (inner_self_eq_zero.1 h)
  have hyy : inner ℝ y y ≠ 0 := by
    rw [(eq_14_A_2 φ hx₁).2.2]
    exact div_ne_zero (pow_ne_zero 2 hφ) hxx
  have horth : inner ℝ (x - (inner ℝ x y / inner ℝ y y) • y) y = 0 := by
    rw [inner_sub_left, real_inner_smul_left]
    field_simp
    ring
  refine ⟨horth, ?_⟩
  -- a vector `v ⊥ y` has `φ v = 0`: write `v = (φv/φx₁)x₁ + n` with `n ∈ N`
  set v := x - (inner ℝ x y / inner ℝ y y) • y
  set n := v - (φ v / φ x₁) • x₁
  have hn : n ∈ LinearMap.ker (φ : E →ₗ[ℝ] ℝ) := by
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, n, map_sub, map_smul,
      smul_eq_mul]
    field_simp
    ring
  have hny : inner ℝ n y = 0 :=
    Submodule.inner_right_of_mem_orthogonal hn (eq_14_A_2 φ hx₁).1
  have hx1y : inner ℝ x₁ y = φ x₁ := by
    simp only [y]
    rw [real_inner_smul_right]
    field_simp
  have hv : v = (φ v / φ x₁) • x₁ + n := by simp only [n]; abel
  have : inner ℝ v y = φ v := by
    rw [hv, inner_add_left, real_inner_smul_left, hx1y, hny, add_zero]
    have hvn : φ ((φ v / φ x₁) • x₁ + n) = φ v := by rw [← hv]
    field_simp
    rw [hvn]
  rw [horth] at this
  exact this.symm

/-- LS, Theorem 14.A.1, the book's proof (pp. 599–600): with `x₁ ≠ 0` in `N⊥` and
`y = φ(x₁)/⟨x₁, x₁⟩ · x₁`, `φ(x) = aφ(y) = ⟨x, y⟩` for every `x`. -/
theorem riesz_book_proof (φ : E →L[ℝ] ℝ) {x₁ : E}
    (hx₁ : x₁ ∈ (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))ᗮ) (h0 : x₁ ≠ 0) (x : E) :
    φ x = inner ℝ x ((φ x₁ / inner ℝ x₁ x₁) • x₁) := by
  set y := (φ x₁ / inner ℝ x₁ x₁) • x₁
  have hφ := riesz_phi_x1_ne φ hx₁ h0
  have hxx : inner ℝ x₁ x₁ ≠ 0 := fun h => h0 (inner_self_eq_zero.1 h)
  have h2 := eq_14_A_2 φ hx₁
  have hyy : inner ℝ y y ≠ 0 := by
    rw [h2.2.2]
    exact div_ne_zero (pow_ne_zero 2 hφ) hxx
  have hres := (eq_14_A_3 φ hx₁ h0 x).2
  have hker : φ (x - (inner ℝ x y / inner ℝ y y) • y) = 0 := hres
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hker
  rw [hker, h2.2.1, ← h2.2.2]
  field_simp
  rfl

/-- LS, p. 600 (printed error): the printed `φ(y) = ⟨x, y⟩/⟨x₁, x₁⟩` is false: with `X = ℝ`,
`φ = id`, `x₁ = 1` (so `y = 1`) and `x = 2`, `φ(y) = 1` while `⟨x, y⟩/⟨x₁, x₁⟩ = 2`. -/
theorem riesz_printed_counterexample :
    let φ := ContinuousLinearMap.id ℝ ℝ
    let y : ℝ := (φ 1 / inner ℝ (1 : ℝ) 1) • (1 : ℝ)
    φ y ≠ inner ℝ (2 : ℝ) y / inner ℝ (1 : ℝ) 1 := by
  intro φ y
  simp only [φ, y, ContinuousLinearMap.id_apply]
  simp

/-- LS, Remark, pp. 600–601: on a closed subspace `M`, if `y ∈ M` represents `φ` on `M`, then
`yt` represents `φ` on `M` iff `yt = y + ε` with `ε ∈ M⊥`. -/
theorem riesz_remark (M : Submodule ℝ E) (φ : M →L[ℝ] ℝ) {y : E}
    (hy : ∀ x : M, φ x = inner ℝ (x : E) y) (yt : E) :
    (∀ x : M, φ x = inner ℝ (x : E) yt) ↔ yt - y ∈ Mᗮ := by
  constructor
  · intro h
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [inner_sub_right, ← h ⟨u, hu⟩, ← hy ⟨u, hu⟩, sub_self]
  · intro h x
    have := Submodule.inner_right_of_mem_orthogonal x.2 h
    rw [inner_sub_right, sub_eq_zero] at this
    rw [hy x, this]

/-- LS, Remark, p. 600: if `M` is a complete proper subspace, a functional on `M` has more than
one representer in `X`: besides `y ∈ M`, `y + ε` for a nonzero `ε ∈ M⊥`. -/
theorem riesz_remark_many [CompleteSpace E] (M : Submodule ℝ E) [CompleteSpace M] (hM : M ≠ ⊤)
    (φ : M →L[ℝ] ℝ) :
    ∃ y₁ y₂ : E, y₁ ≠ y₂ ∧ (∀ x : M, φ x = inner ℝ (x : E) y₁) ∧
      ∀ x : M, φ x = inner ℝ (x : E) y₂ := by
  obtain ⟨y, hy, -⟩ := theorem_14_A_1 φ
  have hne : Mᗮ ≠ ⊥ := fun h => hM (Submodule.orthogonal_eq_bot_iff.1 h)
  obtain ⟨ε, hε, hε0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hy' : ∀ x : M, φ x = inner ℝ (x : E) (y : E) := fun x => by
    rw [hy x, Submodule.coe_inner]
  refine ⟨y, y + ε, fun h => hε0 (by simpa using h.symm), hy', ?_⟩
  exact (riesz_remark M φ hy' (y + ε)).2 (by simpa using hε)

end LS.AssetPricingEmpirics
