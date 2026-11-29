/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCredibleGovernmentI.Repeated
import DynamicGames.CGValueSet

/-!
# The APS machinery and self-enforcing equilibria

LS, §§24.8–24.10, pp. 1034–1040.

LS's admissibility (Definition 7) uses two continuation values: `w₁` after the expected
pair and a single `w₂` after any deviation. Miao's `cg_Admissible` (dependency `DynamicGames`,
module `CGValueSet`) allows a continuation value `w(ξ, η)` for every first-period outcome.
`aps_B_eq_image` shows that LS's `B(W)` (`ls_B`) is the image of Miao's tuple set `cg_K W`, so
the two operators agree on compact sets (`aps_B_eq_cg`), and LS's is never larger
(`aps_B_subset_cg`).

* (24.8.1): `eq_24_8_1` (given the least SPE value, a competitive pair is a first-period
  outcome of an SPE iff two SPE values `(v₁, v₂)` satisfy the incentive constraint; the
  SPE pastes `σ¹` after `(x, y)` and `σ²` after anything else, with value `(1 − δ) r + δ v₁`).
* Definitions 7–9 (`ls_Admissible`, `ls_B`, `ls_SelfGenerating`), the monotonicity of `B`
  (`aps_B_mono`), and compactness (`aps_B_isCompact`, for compact `X`, `Y`, closed `C`,
  continuous `r`).
* **Theorem 1** (`theorem_24_1`): a bounded self-generating `W` has `B(W) ⊆ V`.
* p. 1038: `V ⊆ B(V)` (`aps_V_subset_B`, with a least SPE value), `V` is compact
  (`aps_V_isCompact`), `V = B(V)` and `V` is the largest bounded fixed point (`aps_V_eq_B`), and
  the algorithm (`aps_algorithm`: `W₀ = [min_C r, max_C r]` with `V ⊆ B(W₀) ⊆ W₀`, the problem for
  `w̄₁`, and the decreasing compact iterates `W_{j+1} = B(W_j)` with `⋂_j W_j = V`).
* §24.10: Definition 10 (`ls_SelfEnforcing`), (24.10.2)–(24.10.3) (`eq_24_10_2`: the worst value
  solves the program with the worst value itself as punishment), the profile (24.10.4)
  (`aps_selfEnf`), and **Proposition 2** corrected (`proposition_24_2`): from any SPE with the
  worst value, (24.10.4) builds a self-enforcing SPE with the same first period, the same
  continuation after adherence and the worst value. As printed ("a subgame perfect equilibrium
  associated with `v̲` is self-enforcing") it is false: `proposition_24_2_counterexample`.
* §24.10.1: Nash repetition is self-enforcing (`aps_nash_selfEnforcing`).
-/

namespace LS.CredibleGovernmentI

open Miao.DynamicGames

variable {X Y : Type*}

/-- The set of SPE values `V = {V_g(σ) | σ is an SPE}` (LS, p. 1034), with LS's Definition 6. -/
def ls_V (δ : ℝ) (r : X → Y → ℝ) (C : Set (X × Y)) : Set ℝ :=
  {v | ∃ σ, ls_IsSPE δ r C σ ∧ cg_U δ r σ = v}

/-- LS's `V` is Miao's `cg_V` (the two definitions of an SPE agree, `definition_24_6`). -/
theorem aps_V_eq {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) : ls_V δ r C = cg_V δ r C := by
  ext v
  simp only [ls_V, cg_V, Set.mem_ofPred_eq, definition_24_6 hδ0 hδ1 hM]

/-- **Definition 7** (LS, p. 1034): `(x, y, w₁, w₂)` is admissible with respect to `W` if
`(x, y) ∈ C`, `(w₁, w₂) ∈ W × W` and (24.8.2)
`(1 − δ) r(x, y) + δ w₁ ≥ (1 − δ) r(x, η) + δ w₂` for all `η`. -/
def ls_Admissible (δ : ℝ) (r : X → Y → ℝ) (C : Set (X × Y)) (W : Set ℝ) (x : X) (y : Y)
    (w₁ w₂ : ℝ) : Prop :=
  (x, y) ∈ C ∧ w₁ ∈ W ∧ w₂ ∈ W ∧ ∀ η, (1 - δ) * r x η + δ * w₂ ≤ (1 - δ) * r x y + δ * w₁

/-- **Definition 8** (LS, p. 1036): `B(W)`, the values `(1 − δ) r(x, y) + δ w₁` of admissible
tuples. -/
def ls_B (δ : ℝ) (r : X → Y → ℝ) (C : Set (X × Y)) (W : Set ℝ) : Set ℝ :=
  {v | ∃ x y w₁ w₂, ls_Admissible δ r C W x y w₁ w₂ ∧ v = (1 - δ) * r x y + δ * w₁}

/-- **Definition 9** (LS, p. 1036): `W` is self-generating if `W ⊆ B(W)`. -/
def ls_SelfGenerating (δ : ℝ) (r : X → Y → ℝ) (C : Set (X × Y)) (W : Set ℝ) : Prop :=
  W ⊆ ls_B δ r C W

/-- LS's `B(W)` is the image of Miao's tuple set `cg_K W` under
`((x, y), w₁, w₂) ↦ (1 − δ) r(x, y) + δ w₁`. -/
theorem aps_B_eq_image (δ : ℝ) (r : X → Y → ℝ) (C : Set (X × Y)) (W : Set ℝ) :
    ls_B δ r C W =
      (fun q : (X × Y) × ℝ × ℝ => (1 - δ) * r q.1.1 q.1.2 + δ * q.2.1) '' cg_K δ r C W := by
  ext v
  constructor
  · rintro ⟨x, y, w₁, w₂, ⟨hC, h1, h2, hIC⟩, rfl⟩
    exact ⟨((x, y), w₁, w₂), ⟨hC, h1, h2, hIC⟩, rfl⟩
  · rintro ⟨⟨⟨x, y⟩, w₁, w₂⟩, ⟨hC, h1, h2, hIC⟩, rfl⟩
    exact ⟨x, y, w₁, w₂, ⟨hC, h1, h2, hIC⟩, rfl⟩

/-- LS's `B(W)` is contained in Miao's (a two-value tuple is a tuple with continuation values
`w₁` at `(x, y)` and `w₂` elsewhere). -/
theorem aps_B_subset_cg (δ : ℝ) (r : X → Y → ℝ) (C : Set (X × Y)) (W : Set ℝ) :
    ls_B δ r C W ⊆ cg_B δ r C W := by
  classical
  rintro _ ⟨x, y, w₁, w₂, ⟨hC, h1, h2, hIC⟩, rfl⟩
  refine ⟨x, y, fun q => if q = (x, y) then w₁ else w₂, ⟨hC, fun q => ?_, fun η => ?_⟩, ?_⟩
  · dsimp only
    split_ifs
    · exact h1
    · exact h2
  · by_cases hη : η = y
    · subst hη; exact le_rfl
    · have hq : ((x, η) : X × Y) ≠ (x, y) := by simp [hη]
      simp only [hq, ↓reduceIte]
      exact hIC η
  · simp

/-- For compact `W`, LS's `B(W)` equals Miao's (`0 ≤ δ`). -/
theorem aps_B_eq_cg {δ : ℝ} (hδ0 : 0 ≤ δ) (r : X → Y → ℝ) (C : Set (X × Y)) {W : Set ℝ}
    (hW : IsCompact W) : ls_B δ r C W = cg_B δ r C W := by
  rw [aps_B_eq_image, cg_B_eq_image hδ0 hW]

/-- **Monotonicity of `B`** (LS, p. 1036): `W ⊆ W'` implies `B(W) ⊆ B(W')`. -/
theorem aps_B_mono (δ : ℝ) (r : X → Y → ℝ) (C : Set (X × Y)) : Monotone (ls_B δ r C) := by
  rintro W W' hW _ ⟨x, y, w₁, w₂, ⟨hC, h1, h2, hIC⟩, rfl⟩
  exact ⟨x, y, w₁, w₂, ⟨hC, hW h1, hW h2, hIC⟩, rfl⟩

/-- LS, p. 1036: `B` maps compact sets into compact sets (compact `X`, `Y`, closed `C`,
continuous `r`). -/
theorem aps_B_isCompact [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] {δ : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hC : IsClosed C)
    (hr : Continuous (fun q : X × Y => r q.1 q.2)) {W : Set ℝ} (hW : IsCompact W) :
    IsCompact (ls_B δ r C W) := by
  rw [aps_B_eq_image]
  exact (cg_K_isCompact hC hr hW).image
    ((continuous_const.mul (hr.comp continuous_fst)).add (continuous_const.mul continuous_snd.fst))

/-- **Theorem 1** (LS, p. 1037). If `W ⊆ ℝ` is bounded and self-generating, then `B(W) ⊆ V`. -/
theorem theorem_24_1 {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) {W : Set ℝ} (hWb : Bornology.IsBounded W)
    (hSG : ls_SelfGenerating δ r C W) : ls_B δ r C W ⊆ ls_V δ r C := by
  rw [aps_V_eq hδ0 hδ1 hM]
  have hSG' : cg_SelfGenerating δ r C W := hSG.trans (aps_B_subset_cg δ r C W)
  exact (aps_B_subset_cg δ r C W).trans (lemma_21_4_3 hδ0 hδ1 hM hWb hSG')

/-- LS, (24.8.1), pp. 1034–1035. Let `v_min` be the least SPE value and `(x, y) ∈ C`. There is an
SPE with first-period outcome `(x, y)` iff there are `v₁, v₂ ∈ V` with
`(1 − δ) r(x, y) + δ v₁ ≥ (1 − δ) r(x, η) + δ v₂` for all `η`; the SPE can be taken with value
`(1 − δ) r(x, y) + δ v₁`. -/
theorem eq_24_8_1 {δ M vmin : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) (hmin : IsLeast (ls_V δ r C) vmin) {x : X} {y : Y}
    (hC : (x, y) ∈ C) :
    ((∃ σ, ls_IsSPE δ r C σ ∧ σ [] = (x, y)) ↔
      ∃ v₁ ∈ ls_V δ r C, ∃ v₂ ∈ ls_V δ r C,
        ∀ η, (1 - δ) * r x η + δ * v₂ ≤ (1 - δ) * r x y + δ * v₁) ∧
      ∀ v₁ ∈ ls_V δ r C, ∀ v₂ ∈ ls_V δ r C,
        (∀ η, (1 - δ) * r x η + δ * v₂ ≤ (1 - δ) * r x y + δ * v₁) →
          ∃ σ, ls_IsSPE δ r C σ ∧ σ [] = (x, y) ∧ cg_U δ r σ = (1 - δ) * r x y + δ * v₁ := by
  classical
  have hcon : ∀ v₁ ∈ ls_V δ r C, ∀ v₂ ∈ ls_V δ r C,
      (∀ η, (1 - δ) * r x η + δ * v₂ ≤ (1 - δ) * r x y + δ * v₁) →
        ∃ σ, ls_IsSPE δ r C σ ∧ σ [] = (x, y) ∧ cg_U δ r σ = (1 - δ) * r x y + δ * v₁ := by
    rintro _ ⟨σ₁, h₁, rfl⟩ _ ⟨σ₂, h₂, rfl⟩ hIC
    set τ : X × Y → CGProfile X Y := fun q => if q = (x, y) then σ₁ else σ₂ with hτ
    have hc : ∀ q, cg_cont (cg_paste (x, y) τ) [q] = τ q := fun q => rfl
    have e : cg_paste (x, y) τ [] = (x, y) := rfl
    refine ⟨cg_paste (x, y) τ, ?_, e, ?_⟩
    · rw [lemma_24_6 hδ0 hδ1 hM]
      refine ⟨fun ν η => ?_, by rw [e]; exact hC, fun η => ?_⟩
      · rw [hc, hτ]
        dsimp only
        split_ifs
        · exact h₁
        · exact h₂
      · rw [e, hc, hc]
        by_cases hη : η = y
        · subst hη; exact le_rfl
        · have hq : ((x, η) : X × Y) ≠ (x, y) := by simp [hη]
          simp only [hτ, hq, ↓reduceIte]
          exact hIC η
    · rw [cg_U_rec hδ0 hδ1 hM, e, hc]
      simp [hτ]
  refine ⟨⟨?_, fun ⟨v₁, h₁, v₂, h₂, hIC⟩ => ?_⟩, hcon⟩
  · rintro ⟨σ, hσ, h0⟩
    obtain ⟨hcont, -, hdev⟩ := (lemma_24_6 hδ0 hδ1 hM σ).1 hσ
    refine ⟨_, ⟨_, hcont x y, rfl⟩, vmin, hmin.1, fun η => ?_⟩
    have h1 := hdev η
    rw [h0] at h1
    have h2 : vmin ≤ cg_U δ r (cg_cont σ [(x, η)]) := hmin.2 ⟨_, hcont x η, rfl⟩
    have h3 : δ * vmin ≤ δ * cg_U δ r (cg_cont σ [(x, η)]) :=
      mul_le_mul_of_nonneg_left h2 hδ0
    simp only at h1
    linarith
  · obtain ⟨σ, hσ, h0, -⟩ := hcon v₁ h₁ v₂ h₂ hIC
    exact ⟨σ, hσ, h0⟩

/-- LS, p. 1038, fact 1 ("by the lemma"): `V ⊆ B(V)`, given a least SPE value to serve as the
single punishment `w₂`. -/
theorem aps_V_subset_B {δ M vmin : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (hmin : IsLeast (ls_V δ r C) vmin) :
    ls_V δ r C ⊆ ls_B δ r C (ls_V δ r C) := by
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨hcont, hC, hdev⟩ := (lemma_24_6 hδ0 hδ1 hM σ).1 hσ
  refine ⟨(σ []).1, (σ []).2, cg_U δ r (cg_cont σ [σ []]), vmin,
    ⟨hC, ⟨_, hcont _ _, rfl⟩, hmin.1, fun η => ?_⟩, cg_U_rec hδ0 hδ1 hM σ⟩
  have h1 := hdev η
  have h2 : vmin ≤ cg_U δ r (cg_cont σ [((σ []).1, η)]) := hmin.2 ⟨_, hcont _ _, rfl⟩
  have h3 := mul_le_mul_of_nonneg_left h2 hδ0
  linarith

/-- LS, p. 1038: `V` is compact (compact Hausdorff `X`, `Y`, closed `C`, continuous `r`); it is
the intersection of the compact iterates `B^j([min_C r, max_C r])`. -/
theorem aps_V_isCompact [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] [T2Space X] [T2Space Y] {δ M a b : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (hC : IsClosed C)
    (hr : Continuous (fun q : X × Y => r q.1 q.2))
    (hab : ∀ q ∈ C, a ≤ r q.1 q.2 ∧ r q.1 q.2 ≤ b) : IsCompact (ls_V δ r C) := by
  obtain ⟨-, -, hcpt, hint⟩ := cg_aps_step3 hδ0 hδ1 hM hC hr hab
  rw [aps_V_eq hδ0 hδ1 hM, ← hint]
  exact (hcpt 0).of_isClosed_subset (isClosed_iInter fun j => (hcpt j).isClosed)
    (Set.iInter_subset _ 0)

/-- LS, p. 1038, facts 1–2. With a least SPE value: `V = B(V)`, `V` is bounded, and every bounded
`W` with `B(W) = W` is contained in `V`: `V` is the largest bounded fixed point of `B`. -/
theorem aps_V_eq_B {δ M vmin : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (hmin : IsLeast (ls_V δ r C) vmin) :
    ls_V δ r C = ls_B δ r C (ls_V δ r C) ∧ Bornology.IsBounded (ls_V δ r C) ∧
      ∀ W, Bornology.IsBounded W → ls_B δ r C W = W → W ⊆ ls_V δ r C := by
  have hb : Bornology.IsBounded (ls_V δ r C) := by
    rw [aps_V_eq hδ0 hδ1 hM]; exact cg_V_isBounded hδ0 hδ1 hM
  have hsub := aps_V_subset_B hδ0 hδ1 hM hmin
  refine ⟨Set.Subset.antisymm hsub (theorem_24_1 hδ0 hδ1 hM hb hsub), hb, fun W hWb hfix => ?_⟩
  have hSG : ls_SelfGenerating δ r C W := hfix.symm.subset
  exact hfix.symm.subset.trans (theorem_24_1 hδ0 hδ1 hM hWb hSG)

/-- **The algorithm** (LS, p. 1038). With `a ≤ r ≤ b` on `C` (e.g. `a = min_C r`,
`b = max_C r`), compact Hausdorff `X`, `Y`, closed `C` and continuous `r`:
step 1, `V ⊆ W₀ = [a, b]` and `B(W₀) ⊆ W₀`; step 2, for `a ≤ b` the greatest element of
`B(W₀)` solves `max_{(x, y) ∈ C} (1 − δ) r(x, y) + δb` subject to
`(1 − δ) r(x, y) + δb ≥ (1 − δ) r(x, η) + δa` for all `η`; step 3, the iterates
`W_{j+1} = B(W_j)` decrease, contain `V`, are compact, and `⋂_j W_j = V`. -/
theorem aps_algorithm [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] [T2Space X] [T2Space Y] {δ M a b : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (hC : IsClosed C)
    (hr : Continuous (fun q : X × Y => r q.1 q.2))
    (hab : ∀ q ∈ C, a ≤ r q.1 q.2 ∧ r q.1 q.2 ≤ b) :
    (ls_V δ r C ⊆ Set.Icc a b ∧ ls_B δ r C (Set.Icc a b) ⊆ Set.Icc a b) ∧
      (a ≤ b → ∀ m, IsGreatest (ls_B δ r C (Set.Icc a b)) m ↔
        IsGreatest {v | ∃ x y, (x, y) ∈ C ∧
          (∀ η, (1 - δ) * r x η + δ * a ≤ (1 - δ) * r x y + δ * b) ∧
          v = (1 - δ) * r x y + δ * b} m) ∧
      (∀ j, (ls_B δ r C)^[j + 1] (Set.Icc a b) ⊆ (ls_B δ r C)^[j] (Set.Icc a b)) ∧
      (∀ j, ls_V δ r C ⊆ (ls_B δ r C)^[j] (Set.Icc a b)) ∧
      (∀ j, IsCompact ((ls_B δ r C)^[j] (Set.Icc a b))) ∧
      ⋂ j, (ls_B δ r C)^[j] (Set.Icc a b) = ls_V δ r C := by
  have hit : ∀ j, (ls_B δ r C)^[j] (Set.Icc a b) = (cg_B δ r C)^[j] (Set.Icc a b) ∧
      IsCompact ((cg_B δ r C)^[j] (Set.Icc a b)) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, isCompact_Icc⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1,
        aps_B_eq_cg hδ0 r C ih.2]
      exact ⟨rfl, (lemma_21_4_2 hδ0 hC hr).2 _ ih.2⟩
  obtain ⟨h1, h2, h3, h4⟩ := cg_aps_step3 hδ0 hδ1 hM hC hr hab
  rw [aps_V_eq hδ0 hδ1 hM]
  refine ⟨?_, fun hle m => ?_, fun j => ?_, fun j => ?_, fun j => ?_, ?_⟩
  · rw [aps_B_eq_cg hδ0 r C isCompact_Icc]
    exact cg_aps_step1 hδ0 hδ1 hM hab
  · rw [aps_B_eq_cg hδ0 r C isCompact_Icc]
    exact cg_aps_step2_max hδ0 hle m
  · rw [(hit (j + 1)).1, (hit j).1]; exact h1 j
  · rw [(hit j).1]; exact h2 j
  · rw [(hit j).1]; exact h3 j
  · simp_rw [fun j => (hit j).1]
    exact h4

/-- **Definition 10** (LS, p. 1039): an SPE `σ` with first-period outcome `(x̃, ỹ)` is
self-enforcing if `σ|_(x, y) = σ` for every `(x, y) ≠ (x̃, ỹ)` (24.10.1). -/
def ls_SelfEnforcing (σ : CGProfile X Y) : Prop :=
  ∀ q, q ≠ σ [] → cg_cont σ [q] = σ

/-- LS, (24.10.2)–(24.10.3), p. 1039. If `v̲` is the least SPE value, it is the least value of
`(1 − δ) r(x, y) + δ v` over `(x, y) ∈ C` and `v ∈ V` subject to the incentive constraint with
`v̲` itself as the punishment: `(1 − δ) r(x, y) + δ v ≥ (1 − δ) r(x, η) + δ v̲` for all `η`. -/
theorem eq_24_10_2 {δ M vmin : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (hmin : IsLeast (ls_V δ r C) vmin) :
    IsLeast {w | ∃ x y v, (x, y) ∈ C ∧ v ∈ ls_V δ r C ∧
      (∀ η, (1 - δ) * r x η + δ * vmin ≤ (1 - δ) * r x y + δ * v) ∧
      w = (1 - δ) * r x y + δ * v} vmin := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ, hv⟩ := hmin.1
    have hB := aps_V_subset_B hδ0 hδ1 hM hmin ⟨σ, hσ, hv⟩
    obtain ⟨x, y, w₁, w₂, ⟨hC, h1, h2, hIC⟩, hval⟩ := hB
    refine ⟨x, y, w₁, hC, h1, fun η => ?_, hval⟩
    have := hIC η
    have h3 := mul_le_mul_of_nonneg_left (hmin.2 h2) hδ0
    linarith
  · rintro _ ⟨x, y, v, hC, hv, hIC, rfl⟩
    have hW : insert vmin (ls_V δ r C) ⊆ ls_V δ r C :=
      Set.insert_subset hmin.1 le_rfl
    have hmem : (1 - δ) * r x y + δ * v ∈ ls_B δ r C (ls_V δ r C) :=
      ⟨x, y, v, vmin, ⟨hC, hv, hmin.1, hIC⟩, rfl⟩
    have hb : Bornology.IsBounded (ls_V δ r C) := by
      rw [aps_V_eq hδ0 hδ1 hM]; exact cg_V_isBounded hδ0 hδ1 hM
    have hsub := aps_V_subset_B hδ0 hδ1 hM hmin
    exact hmin.2 (theorem_24_1 hδ0 hδ1 hM hb hsub hmem)

open Classical in
/-- The profile (24.10.4) (LS, p. 1039): play `q₀`; after `q₀` continue with `τ`; after any other
first-period outcome restart. -/
noncomputable def aps_selfEnf (q₀ : X × Y) (τ : CGProfile X Y) : CGProfile X Y
  | [] => q₀
  | q :: h => if q = q₀ then τ h else aps_selfEnf q₀ τ h

open Classical in
theorem aps_selfEnf_cont_single (q₀ : X × Y) (τ : CGProfile X Y) (q : X × Y) :
    cg_cont (aps_selfEnf q₀ τ) [q] = if q = q₀ then τ else aps_selfEnf q₀ τ := by
  funext h
  by_cases hq : q = q₀
  · simp [cg_cont, aps_selfEnf, hq]
  · simp [cg_cont, aps_selfEnf, hq]

theorem aps_selfEnf_cont (q₀ : X × Y) (τ : CGProfile X Y) (h : List (X × Y)) :
    cg_cont (aps_selfEnf q₀ τ) h = aps_selfEnf q₀ τ ∨
      ∃ h', cg_cont (aps_selfEnf q₀ τ) h = cg_cont τ h' := by
  classical
  induction h with
  | nil => exact Or.inl (cg_cont_nil _)
  | cons q h ih =>
    have e : cg_cont (aps_selfEnf q₀ τ) (q :: h) =
        cg_cont (cg_cont (aps_selfEnf q₀ τ) [q]) h := by rw [cg_cont_cont]; rfl
    rw [e, aps_selfEnf_cont_single]
    by_cases hq : q = q₀
    · simp only [hq, ↓reduceIte]
      exact Or.inr ⟨h, rfl⟩
    · simp only [hq, ↓reduceIte]
      exact ih

/-- **Proposition 2** (LS, p. 1040), corrected. Let `v̲` be the least SPE value and `σ` an SPE
with value `v̲` and first-period outcome `(x̃, ỹ)`. The profile (24.10.4), which plays `(x̃, ỹ)`,
continues with `σ_ṽ = σ|_(x̃, ỹ)` after `(x̃, ỹ)` and restarts after any other outcome, is a
self-enforcing SPE with value `v̲`. In particular a self-enforcing SPE attains `v̲`. -/
theorem proposition_24_2 {δ M vmin : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (hmin : IsLeast (ls_V δ r C) vmin)
    {σ : CGProfile X Y} (hσ : ls_IsSPE δ r C σ) (hv : cg_U δ r σ = vmin) :
    ls_IsSPE δ r C (aps_selfEnf (σ []) (cg_cont σ [σ []])) ∧
      ls_SelfEnforcing (aps_selfEnf (σ []) (cg_cont σ [σ []])) ∧
      cg_U δ r (aps_selfEnf (σ []) (cg_cont σ [σ []])) = vmin ∧
      cg_cont (aps_selfEnf (σ []) (cg_cont σ [σ []])) [σ []] = cg_cont σ [σ []] := by
  classical
  set q₀ := σ [] with hq₀
  set τ := cg_cont σ [q₀] with hτ
  set ρ := aps_selfEnf q₀ τ with hρ
  have e0 : ρ [] = q₀ := rfl
  have hval : cg_U δ r ρ = vmin := by
    rw [cg_U_rec hδ0 hδ1 hM, e0, hρ, aps_selfEnf_cont_single]
    simp only [↓reduceIte]
    rw [← hv, cg_U_rec hδ0 hδ1 hM σ]
  have hτspe : cg_IsSPE δ r C τ :=
    (definition_24_6 hδ0 hδ1 hM _).1 (proposition_24_1 hδ0 hδ1 hM hσ q₀.1 q₀.2)
  have hσ' := (definition_24_6 hδ0 hδ1 hM σ).1 hσ
  have hroot : cg_OneShot δ r C ρ := by
    refine ⟨by rw [e0]; exact (hσ' []).1, fun η => ?_⟩
    rw [e0, hρ, aps_selfEnf_cont_single, ← hρ, hval]
    by_cases hη : ((q₀.1, η) : X × Y) = q₀
    · simp only [hη, ↓reduceIte]
      rw [← hval, cg_U_rec hδ0 hδ1 hM ρ, e0, hρ, aps_selfEnf_cont_single]
      simp only [↓reduceIte]
      have : η = q₀.2 := by rw [← hη]
      rw [this]
    · simp only [hη, ↓reduceIte, hval]
      have h1 := (hσ'.root hδ0 hδ1 hM).2 η
      rw [hv] at h1
      have h2 : vmin ≤ cg_U δ r (cg_cont σ [((σ []).1, η)]) := by
        refine hmin.2 ⟨_, proposition_24_1 hδ0 hδ1 hM hσ _ _, rfl⟩
      have h3 := mul_le_mul_of_nonneg_left h2 hδ0
      linarith
  have hspe : cg_IsSPE δ r C ρ := by
    rw [cg_isSPE_iff_oneShot hδ0 hδ1 hM]
    intro h
    rcases aps_selfEnf_cont q₀ τ h with e | ⟨h', e⟩
    · rw [e]; exact hroot
    · rw [e]; exact (cg_isSPE_iff_oneShot hδ0 hδ1 hM τ).1 hτspe h'
  refine ⟨(definition_24_6 hδ0 hδ1 hM ρ).2 hspe, fun q hq => ?_, hval, ?_⟩
  · rw [hρ, aps_selfEnf_cont_single]
    rw [e0] at hq
    simp only [hq, ↓reduceIte]
  · rw [hρ, aps_selfEnf_cont_single]
    simp only [↓reduceIte]

/-- **Proposition 2** as printed (LS, p. 1040: "a subgame perfect equilibrium `σ` associated with
`v̲` is self-enforcing") is false. With one household action, government actions `Bool`,
`r ≡ 0` and `C` everything, every profile is an SPE with value `0 = v̲`, but the SPE that plays
`false` after the outcome `false` and `true` otherwise is not self-enforcing. -/
theorem proposition_24_2_counterexample :
    let σ : CGProfile Unit Bool := fun h => if h = [((), false)] then ((), false) else ((), true)
    IsLeast (ls_V (1 / 2) (fun (_ : Unit) (_ : Bool) => (0 : ℝ)) Set.univ) 0 ∧
      ls_IsSPE (1 / 2) (fun (_ : Unit) (_ : Bool) => (0 : ℝ)) Set.univ σ ∧
      cg_U (1 / 2) (fun (_ : Unit) (_ : Bool) => (0 : ℝ)) σ = 0 ∧ ¬ ls_SelfEnforcing σ := by
  intro σ
  have hU : ∀ ρ : CGProfile Unit Bool,
      cg_U (1 / 2) (fun (_ : Unit) (_ : Bool) => (0 : ℝ)) ρ = 0 := fun ρ => by
    simp [cg_U, cg_pathValue]
  have hspe : ∀ ρ : CGProfile Unit Bool,
      ls_IsSPE (1 / 2) (fun (_ : Unit) (_ : Bool) => (0 : ℝ)) Set.univ ρ :=
    fun ρ h => ⟨Set.mem_univ _, fun η => by simp only [hU]; norm_num⟩
  refine ⟨⟨⟨σ, hspe σ, hU σ⟩, ?_⟩, hspe σ, hU σ, fun hse => ?_⟩
  · rintro _ ⟨ρ, -, rfl⟩
    rw [hU]
  · have h1 := congrFun (hse ((), false) (by simp [σ])) []
    simp [σ, cg_cont] at h1

/-- LS, §24.10.1, p. 1040: infinite repetition of the one-period Nash outcome is
self-enforcing. -/
theorem aps_nash_selfEnforcing (q : X × Y) : ls_SelfEnforcing (fun _ : List (X × Y) => q) :=
  fun _ _ => rfl

end LS.CredibleGovernmentI
