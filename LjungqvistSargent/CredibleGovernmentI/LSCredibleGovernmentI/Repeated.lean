/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import DynamicGames.CGBestWorst
import LSCredibleGovernmentI.OnePeriod

/-!
# The infinitely repeated economy and subgame perfect equilibrium

LS, §§24.5–24.7, pp. 1026–1033.

The repeated economy is Miao's (`DynamicGames`, modules `CGRepeated`, `CGBestWorst`): a strategy
profile `σ = (σʰ, σᵍ)` is a map `CGProfile X Y = List (X × Y) → X × Y` from the history
`[(x₁, y₁), …, (x_{t−1}, y_{t−1})]` (oldest first) to the period-`t` pair, `cg_cont σ h` is the
continuation profile `σ|_(xᵗ, yᵗ)`, `cg_path σ` the outcome path (indexed from `0`) and
`cg_U δ r σ = cg_pathValue δ r (cg_path σ)` the value `V_g(σ)`. The return `r` is bounded
(`|r| ≤ M`, as for continuous `r` on compact `X × Y`) and `0 ≤ δ < 1`.

* (24.5.1)–(24.5.3): `eq_24_5_1` (LS's normalisation `((1 − δ)/δ) ∑_{t ≥ 1} δᵗ r_t` is
  `cg_pathValue`), `eq_24_5_2`, `eq_24_5_3`, and the induced path and continuation strategies
  (`rep_path_spec`, `rep_cont_apply`).
* **Definition 6** is LS's one-shot form (`ls_IsSPE`): after every history the prescribed pair
  is competitive and no one-period government deviation `η` followed by `σ|_(xᵗ; y^{t−1}, η)`
  pays. `definition_24_6`: it is equivalent to Miao's `cg_IsSPE`, in which the government may
  deviate to any strategy (one-shot deviation principle).
* `proposition_24_1` (continuations of an SPE are SPEs), (24.6.1)–(24.6.2) (`eq_24_6_1`,
  `eq_24_6_2`; the left continuation in (24.6.2) is printed `σ|(η, x_s; ν, y_s)` and should read
  `σ|(ν, xˢ; η, yˢ)`), and the **Lemma** (`lemma_24_6`).
* §24.7.1: Nash repetition is an SPE with all values `v^N` (`rep_nash_repetition`).
* §24.7.2: the trigger strategy (24.7.1) (`rep_trigger`, `eq_24_7_1`) is an SPE with value
  `ṽ = r(x̃, ỹ)` if (24.7.2) holds, and (24.7.2) holds at every `η ≠ ỹ` if it is one
  (`eq_24_7_2`); (24.7.2) iff (24.7.3) (`eq_24_7_3`);
  `rep_trigger_cutoff`: with one-shot gain `G = max_η r(x̃, η) − r(x̃, ỹ)` and `ṽ > v^N`, the
  trigger works iff `δ ≥ G/(G + ṽ − v^N)` (§24.7.3: reversion to Nash supports Ramsey only for
  `δ` large enough).
-/

namespace LS.CredibleGovernmentI

open Miao.DynamicGames

variable {X Y : Type*}

/-- LS, (24.5.1), p. 1026: `V_g(x⃗, y⃗) = ((1 − δ)/δ) ∑_{t ≥ 1} δᵗ r(x_t, y_t)` (with the first
period at index `0`) equals the normalised value `(1 − δ) ∑_{t ≥ 0} δᵗ r_t` of Miao. -/
theorem eq_24_5_1 {δ : ℝ} (hδ : δ ≠ 0) (r : X → Y → ℝ) (p : ℕ → X × Y) :
    cg_pathValue δ r p = (1 - δ) / δ * ∑' t, δ ^ (t + 1) * r (p t).1 (p t).2 := by
  unfold cg_pathValue
  have e : ∀ t : ℕ, δ ^ (t + 1) * r (p t).1 (p t).2 = δ * (δ ^ t * r (p t).1 (p t).2) :=
    fun t => by ring
  simp_rw [e]
  rw [tsum_mul_left]
  field_simp

/-- LS, (24.5.2), p. 1027: `V_g(x⃗, y⃗) = (1 − δ) r(x₁, y₁) + δ V_g({x_t, y_t}_{t ≥ 2})`. -/
theorem eq_24_5_2 {δ M : ℝ} {r : X → Y → ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) (p : ℕ → X × Y) :
    cg_pathValue δ r p =
      (1 - δ) * r (p 0).1 (p 0).2 + δ * cg_pathValue δ r (fun s => p (s + 1)) :=
  cg_pathValue_succ hδ0 hδ1 hM p

/-- LS, §24.5.1, p. 1027: a profile generates its path recursively,
`(x(σ)_t, y(σ)_t) = σ_t(x(σ)^{t−1}, y(σ)^{t−1})`. -/
theorem rep_path_spec (σ : CGProfile X Y) (t : ℕ) :
    cg_path σ t = σ (cg_prefix (cg_path σ) t) := cg_path_spec σ t

/-- LS, §24.5.2, pp. 1027–1028: the continuation strategy `σ|_(xᵗ, yᵗ)` applies `σ` to the
history `(x₁, …, x_t, ν₁, …, ν_s; y₁, …, y_t, η₁, …, η_s)`. -/
theorem rep_cont_apply (σ : CGProfile X Y) (h k : List (X × Y)) :
    cg_cont σ h k = σ (h ++ k) := rfl

/-- LS, (24.5.3), p. 1028: `V_g(σ) = (1 − δ) r(x₁, y₁) + δ V_g(σ|_(x₁, y₁))`. -/
theorem eq_24_5_3 {δ M : ℝ} {r : X → Y → ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) (σ : CGProfile X Y) :
    cg_U δ r σ = (1 - δ) * r (σ []).1 (σ []).2 + δ * cg_U δ r (cg_cont σ [σ []]) :=
  cg_U_rec hδ0 hδ1 hM σ

/-- **Definition 6** (LS, p. 1029). `σ` is a subgame perfect equilibrium if for each history
`h = (x^{t−1}, y^{t−1})`: (a) the prescribed `(x_t, y_t) = σ_t(h)` is a competitive
equilibrium, and (b) for each `η ∈ Y`,
`(1 − δ) r(x_t, y_t) + δ V_g(σ|_(xᵗ, yᵗ)) ≥ (1 − δ) r(x_t, η) + δ V_g(σ|_(xᵗ; y^{t−1}, η))`. -/
def ls_IsSPE (δ : ℝ) (r : X → Y → ℝ) (C : Set (X × Y)) (σ : CGProfile X Y) : Prop :=
  ∀ h, σ h ∈ C ∧ ∀ η, (1 - δ) * r (σ h).1 η + δ * cg_U δ r (cg_cont σ (h ++ [((σ h).1, η)])) ≤
    (1 - δ) * r (σ h).1 (σ h).2 + δ * cg_U δ r (cg_cont σ (h ++ [σ h]))

/-- **Definition 6** (LS, p. 1029): LS's one-shot definition of an SPE is equivalent to Miao's
(`cg_IsSPE`: no government strategy does better after any history), by the one-shot deviation
principle. -/
theorem definition_24_6 {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) (σ : CGProfile X Y) :
    ls_IsSPE δ r C σ ↔ cg_IsSPE δ r C σ := by
  rw [cg_isSPE_iff_oneShot hδ0 hδ1 hM]
  have e : ∀ h, cg_cont σ h [] = σ h := fun h => by simp [cg_cont]
  refine forall_congr' fun h => ?_
  unfold cg_OneShot
  rw [e, ← cg_U_cont_rec hδ0 hδ1 hM σ h]
  refine and_congr Iff.rfl (forall_congr' fun η => ?_)
  rw [cg_cont_cont]

/-- **Proposition 1** (LS, p. 1029). If `σ` is an SPE, then so is `σ|_(ν, η)` for every
`(ν, η) ∈ X × Y`. -/
theorem proposition_24_1 {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {σ : CGProfile X Y} (hσ : ls_IsSPE δ r C σ)
    (ν : X) (η : Y) : ls_IsSPE δ r C (cg_cont σ [(ν, η)]) := by
  rw [definition_24_6 hδ0 hδ1 hM] at hσ ⊢
  exact hσ.cont hδ0 hδ1 hM _

/-- LS, (24.6.1), p. 1030: the continuation `σ|_(ν, η)` prescribes, after its history
`(x^{s−1}, y^{s−1})`, the pair `σ` prescribes after `(ν, x^{s−1}; η, y^{s−1})`; for an SPE it is
competitive. -/
theorem eq_24_6_1 {C : Set (X × Y)} {δ : ℝ} {r : X → Y → ℝ} {σ : CGProfile X Y}
    (hσ : ls_IsSPE δ r C σ) (ν : X) (η : Y) (h : List (X × Y)) :
    cg_cont σ [(ν, η)] h = σ ((ν, η) :: h) ∧ cg_cont σ [(ν, η)] h ∈ C :=
  ⟨rfl, (hσ ((ν, η) :: h)).1⟩

/-- LS, (24.6.2), p. 1030, with corrected indices. The incentive constraint of `σ|_(ν, η)` after
its history `h = (x^{s−1}, y^{s−1})` is the constraint (b) of Definition 6 for `σ` after
`(ν, x^{s−1}; η, y^{s−1})`: its continuations are `σ|_(ν, xˢ; η, yˢ)` (printed
`σ|(η, x_s; ν, y_s)`) and `σ|_(ν, xˢ; η, y^{s−1}, η̃)`. -/
theorem eq_24_6_2 {δ : ℝ} {r : X → Y → ℝ} (σ : CGProfile X Y) (ν : X) (η : Y)
    (h : List (X × Y)) (q : X × Y) :
    cg_cont (cg_cont σ [(ν, η)]) (h ++ [q]) = cg_cont σ ((ν, η) :: (h ++ [q])) ∧
      cg_U δ r (cg_cont (cg_cont σ [(ν, η)]) (h ++ [q])) =
        cg_U δ r (cg_cont σ ((ν, η) :: (h ++ [q]))) := by
  have e : cg_cont (cg_cont σ [(ν, η)]) (h ++ [q]) = cg_cont σ ((ν, η) :: (h ++ [q])) := by
    rw [cg_cont_cont]; rfl
  exact ⟨e, by rw [e]⟩

/-- **Lemma** (LS, p. 1030). With first-period outcome `(x, y) = σ₁`, `σ` is an SPE iff
(1) every `σ|_(ν, η)` is an SPE, (2) `(x, y)` is a competitive equilibrium, and
(3) `(1 − δ) r(x, y) + δ V_g(σ|_(x, y)) ≥ (1 − δ) r(x, η) + δ V_g(σ|_(x, η))` for all `η`. -/
theorem lemma_24_6 {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) (σ : CGProfile X Y) :
    ls_IsSPE δ r C σ ↔ (∀ ν η, ls_IsSPE δ r C (cg_cont σ [(ν, η)])) ∧ σ [] ∈ C ∧
      ∀ η, (1 - δ) * r (σ []).1 η + δ * cg_U δ r (cg_cont σ [((σ []).1, η)]) ≤
        (1 - δ) * r (σ []).1 (σ []).2 + δ * cg_U δ r (cg_cont σ [σ []]) := by
  simp only [definition_24_6 hδ0 hδ1 hM]
  exact lemma_21_4_1 hδ0 hδ1 hM σ

/-- LS, §24.7.1, p. 1031. If `(x^N, y^N)` is a Nash equilibrium, the profile that plays it after
every history is an SPE with value `v^N = r(x^N, y^N)`, and every continuation value is `v^N`. -/
theorem rep_nash_repetition {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hM : ∀ x y, |r x y| ≤ M) {xN : X} {yN : Y}
    (hN : cg_IsNash C r xN yN) :
    ls_IsSPE δ r C (fun _ => (xN, yN)) ∧ cg_U δ r (fun _ => (xN, yN)) = r xN yN ∧
      ∀ h, cg_U δ r (cg_cont (fun _ => (xN, yN)) h) = r xN yN := by
  obtain ⟨hspe, hv⟩ := cg_nash_repetition_spe hδ0 hδ1 hM hN.1 hN.2
  exact ⟨(definition_24_6 hδ0 hδ1 hM _).2 hspe, hv, fun _ => hv⟩

/-- The trigger strategy (24.7.1): play `(x̃, ỹ)` as long as it has always been played, and play
the Nash pair `(x^N, y^N)` forever after any other outcome. -/
noncomputable def rep_trigger (xt : X) (yt : Y) (xN : X) (yN : Y) : CGProfile X Y :=
  cg_follow (fun _ => (xt, yt)) (fun _ => (xN, yN)) 0

theorem rep_follow_const (q : X × Y) (τ : CGProfile X Y) (t : ℕ) :
    cg_follow (fun _ => q) τ t = cg_follow (fun _ => q) τ 0 := by
  funext h
  induction h generalizing t with
  | nil => rfl
  | cons a h ih =>
    simp only [cg_follow]
    split_ifs
    · rw [ih (t + 1), ih (0 + 1)]
    · rfl

open Classical in
/-- LS, (24.7.1), p. 1032: `σ̃₁ = (x̃, ỹ)`, `σ̃|_(x, y) = σ̃` if `(x, y) = (x̃, ỹ)` and `σ^N`
otherwise. -/
theorem eq_24_7_1 (xt : X) (yt : Y) (xN : X) (yN : Y) (q : X × Y) :
    rep_trigger xt yt xN yN [] = (xt, yt) ∧
      cg_cont (rep_trigger xt yt xN yN) [q] =
        if q = (xt, yt) then rep_trigger xt yt xN yN else fun _ => (xN, yN) := by
  classical
  refine ⟨rfl, ?_⟩
  unfold rep_trigger
  rw [cg_follow_cont_single, rep_follow_const]

/-- LS, (24.7.2), p. 1032. With `(x̃, ỹ) ∈ C` and a Nash equilibrium `(x^N, y^N)`, the trigger
strategy (24.7.1) has value `ṽ = r(x̃, ỹ)`; if
`ṽ = (1 − δ) r(x̃, ỹ) + δṽ ≥ (1 − δ) r(x̃, η) + δ v^N` for all `η`, it is an SPE;
conversely, if it is an SPE, this inequality holds for every `η ≠ ỹ`. -/
theorem eq_24_7_2 {δ M : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ x y, |r x y| ≤ M) {xt xN : X} {yt yN : Y} (ht : (xt, yt) ∈ C)
    (hN : cg_IsNash C r xN yN) :
    cg_U δ r (rep_trigger xt yt xN yN) = r xt yt ∧
      ((∀ η, (1 - δ) * r xt η + δ * r xN yN ≤ r xt yt) →
        ls_IsSPE δ r C (rep_trigger xt yt xN yN)) ∧
      (ls_IsSPE δ r C (rep_trigger xt yt xN yN) →
        ∀ η, η ≠ yt → (1 - δ) * r xt η + δ * r xN yN ≤ r xt yt) := by
  classical
  have hval : cg_U δ r (rep_trigger xt yt xN yN) = r xt yt := by
    unfold rep_trigger
    rw [cg_follow_U, cg_Ut_zero, cg_pathValue_const hδ0 hδ1]
  have hNv : cg_U δ r (fun _ => (xN, yN)) = r xN yN := cg_U_const hδ0 hδ1 _
  refine ⟨hval, fun hIC => ?_, fun hspe η hη => ?_⟩
  · rw [definition_24_6 hδ0 hδ1 hM]
    unfold rep_trigger
    refine (cg_follow_spe hδ0 hδ1 hM (cg_nash_repetition_spe hδ0 hδ1 hM hN.1 hN.2).1
      (fun _ => ht) (fun t η _ => ?_)).1
    rw [hNv, cg_Ut, cg_pathValue_const hδ0 hδ1]
    exact hIC η
  · have h3 := ((lemma_24_6 hδ0 hδ1 hM _).1 hspe).2.2 η
    have e0 : rep_trigger xt yt xN yN [] = (xt, yt) := rfl
    rw [e0] at h3
    have hq : ((xt, η) : X × Y) ≠ (xt, yt) := by simp [hη]
    rw [(eq_24_7_1 xt yt xN yN (xt, η)).2, (eq_24_7_1 xt yt xN yN (xt, yt)).2] at h3
    simp only [hq, ↓reduceIte, hNv, hval] at h3
    linarith

/-- LS, (24.7.3), p. 1032: with `ṽ = r(x̃, ỹ)`, inequality (24.7.2) for all `η` is equivalent to
`max_η r(x̃, η) − r(x̃, ỹ) ≤ (δ/(1 − δ))(ṽ − v^N)`. -/
theorem eq_24_7_3 {δ : ℝ} {r : X → Y → ℝ} (hδ1 : δ < 1) (xt : X) (yt : Y)
    (vN : ℝ) :
    (∀ η, (1 - δ) * r xt η + δ * vN ≤ r xt yt) ↔
      ∀ η, r xt η - r xt yt ≤ δ / (1 - δ) * (r xt yt - vN) := by
  have h1 : 0 < 1 - δ := by linarith
  refine forall_congr' fun η => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  constructor <;> intro h <;> nlinarith

/-- LS, §24.7.3, p. 1033 (and §24.14.4): with one-shot gain `G = max_η r(x̃, η) − r(x̃, ỹ)`
(attained) and `ṽ = r(x̃, ỹ) > v^N`, reversion to Nash supports repetition of `(x̃, ỹ)`, i.e.
(24.7.2) holds, iff `δ ≥ G / (G + ṽ − v^N)`. -/
theorem rep_trigger_cutoff {δ G vN : ℝ} {r : X → Y → ℝ} (hδ1 : δ < 1) {xt : X} {yt : Y}
    (hG : ∀ η, r xt η - r xt yt ≤ G) (hGatt : ∃ η, r xt η - r xt yt = G)
    (hv : vN < r xt yt) :
    (∀ η, (1 - δ) * r xt η + δ * vN ≤ r xt yt) ↔ G / (G + (r xt yt - vN)) ≤ δ := by
  obtain ⟨η₀, hη₀⟩ := hGatt
  have hG0 : 0 ≤ G := by
    have : r xt yt - r xt yt ≤ G := hG yt
    linarith
  have hden : 0 < G + (r xt yt - vN) := by linarith
  rw [div_le_iff₀ hden]
  constructor
  · intro h
    have := h η₀
    nlinarith
  · intro h η
    have := hG η
    nlinarith

end LS.CredibleGovernmentI
