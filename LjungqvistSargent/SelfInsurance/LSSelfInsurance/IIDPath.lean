/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSelfInsurance.IIDEuler
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal asset paths and their pathwise divergence

Ljungqvist and Sargent (LS), §17.5, pp. 769–770. Along an optimal path
`a_{t+1} = (1 + r)(a_t − c(a_t)) + y_{t+1}` of Miao's `SIModel` (LS's model when `b = 0`):

* `iidClamp`, `iidSavM`, `iidDVM`: the saving policy and `V'` extended continuously from
  `[a_min, ∞)` to `ℝ` (by evaluating at `max a a_min`), and income clamped into
  `[y_min, y_max]`; these make the path a measurable function of the income history.
* `iidPath`: the optimal asset path from `a₀ = (1 + r)·0 + y₀` (LS: `a₀ = y₀`, `b₀ = 0`) driven
  by an income sequence; `iid_path_ge`, `iid_path_succ`.
* `iid_path_not_converge` (LS, p. 770, "the random nature of `y_s` contradicts a finite limit for
  `a`"): if income is infinitely often within `δ` of `y_min` and infinitely often within `δ` of
  `y_max` (`2δ < y_max − y_min`), the path has no finite limit.
* `iid_path_diverges`: if moreover `V'(a_t)` converges (the supermartingale convergence
  theorem), then `a_t → ∞`; the argument of p. 770 that a positive limit of `V'` would force a
  finite limit of `a` (strict monotonicity and continuity of `V'`, and the intermediate value
  theorem).
-/

open MeasureTheory Filter Topology

namespace LS.SelfInsurance

open Miao.IncompleteMarkets

variable {M : SIModel} (S : M.Solution)

/-- Income clamped into `[y_min, y_max]`. -/
def iidClamp (M : SIModel) (y : ℝ) : ℝ := max M.ymin (min M.ymax y)

/-- The saving policy evaluated at `max a a_min` (continuous on `ℝ`). -/
noncomputable def iidSavM (x : ℝ) : ℝ := S.sav (max x M.xmin)

/-- `V'` evaluated at `max a a_min` (continuous on `ℝ`). -/
noncomputable def iidDVM (x : ℝ) : ℝ := S.dV (max x M.xmin)

/-- The optimal asset (cash-on-hand) path driven by the income sequence `Y`:
`a₀ = M.next 0 y₀`, `a_{t+1} = M.next (â(a_t)) y_{t+1}`. -/
noncomputable def iidPath {Ω : Type*} (Y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun ω => M.next 0 (iidClamp M (Y 0 ω))
  | t + 1 => fun ω => M.next (iidSavM S (iidPath Y t ω)) (iidClamp M (Y (t + 1) ω))

theorem iid_clamp_mem (y : ℝ) : iidClamp M y ∈ Set.Icc M.ymin M.ymax :=
  ⟨le_max_left _ _, max_le M.ymin_le_ymax (min_le_left _ _)⟩

theorem iid_clamp_eq {y : ℝ} (hy : y ∈ Set.Icc M.ymin M.ymax) : iidClamp M y = y := by
  unfold iidClamp; rw [min_eq_right hy.2, max_eq_right hy.1]

theorem iid_continuous_clamp : Continuous (iidClamp M) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem iid_continuous_savM : Continuous (iidSavM S) :=
  S.continuousOn_sav.comp_continuous (continuous_id.max continuous_const)
    fun _ => Set.mem_Ici.2 (le_max_right _ _)

theorem iid_continuous_dVM : Continuous (iidDVM S) :=
  S.dV_cont.comp_continuous (continuous_id.max continuous_const)
    fun _ => Set.mem_Ici.2 (le_max_right _ _)

theorem iid_savM_nonneg (x : ℝ) : 0 ≤ iidSavM S x := (S.sav_mem _ (le_max_right _ _)).1

theorem iid_next_ge' (s y : ℝ) (hs : 0 ≤ s) : M.xmin ≤ M.next s (iidClamp M y) :=
  M.next_ge hs (iid_clamp_mem y).1

/-- The path stays in `[a_min, ∞)`. -/
theorem iid_path_ge {Ω : Type*} (Y : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    M.xmin ≤ iidPath S Y t ω := by
  cases t with
  | zero => exact iid_next_ge' 0 _ le_rfl
  | succ t => exact iid_next_ge' _ _ (iid_savM_nonneg S _)

theorem iid_path_succ {Ω : Type*} (Y : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    iidPath S Y (t + 1) ω = M.next (S.sav (iidPath S Y t ω)) (iidClamp M (Y (t + 1) ω)) := by
  change M.next (S.sav (max (iidPath S Y t ω) M.xmin)) _ = _
  rw [max_eq_left (iid_path_ge S Y t ω)]

theorem iid_dVM_eq {x : ℝ} (hx : M.xmin ≤ x) : iidDVM S x = S.dV x := by
  unfold iidDVM; rw [max_eq_left hx]

theorem iid_savM_eq {x : ℝ} (hx : M.xmin ≤ x) : iidSavM S x = S.sav x := by
  unfold iidSavM; rw [max_eq_left hx]

/-- LS, p. 770: a path `a_{t+1} = (1 + r)â(a_t) + ỹ_{t+1} − rb` with income infinitely often
within `δ` of `y_min` and infinitely often within `δ` of `y_max` (`2δ < y_max − y_min`) has no
finite limit. -/
theorem iid_path_not_converge {x yt : ℕ → ℝ} (hx : ∀ t, M.xmin ≤ x t)
    (hrec : ∀ t, x (t + 1) = M.next (S.sav (x t)) (yt (t + 1))) {δ : ℝ}
    (hδ : 2 * δ < M.ymax - M.ymin) (hlow : ∃ᶠ t in atTop, yt (t + 1) ≤ M.ymin + δ)
    (hhigh : ∃ᶠ t in atTop, M.ymax - δ ≤ yt (t + 1)) (ℓ : ℝ) :
    ¬ Tendsto x atTop (𝓝 ℓ) := by
  intro hL
  have hℓ : M.xmin ≤ ℓ := ge_of_tendsto hL (Eventually.of_forall hx)
  have hs : Tendsto (fun t => S.sav (x t)) atTop (𝓝 (S.sav ℓ)) :=
    (S.continuousOn_sav ℓ (Set.mem_Ici.2 hℓ)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hL, Eventually.of_forall fun t => Set.mem_Ici.2 (hx t)⟩)
  have h1 : Tendsto (fun t => x (t + 1)) atTop (𝓝 ℓ) := hL.comp (tendsto_add_atTop_nat 1)
  have hy : Tendsto (fun t => yt (t + 1)) atTop (𝓝 (ℓ - M.R * S.sav ℓ + M.r * M.b)) := by
    refine ((h1.sub (hs.const_mul M.R)).add_const (M.r * M.b)).congr fun t => ?_
    rw [hrec t]; simp only [SIModel.next]; ring
  have hl := le_of_tendsto_of_frequently hy hlow
  have hh := ge_of_tendsto_of_frequently hy hhigh
  linarith

/-- LS, p. 770: if, along the path of `iid_path_not_converge`, `V'(a_t)` converges, then
`a_t → ∞`. -/
theorem iid_path_diverges {x yt : ℕ → ℝ} (hx : ∀ t, M.xmin ≤ x t)
    (hrec : ∀ t, x (t + 1) = M.next (S.sav (x t)) (yt (t + 1))) {δ : ℝ}
    (hδ : 2 * δ < M.ymax - M.ymin) (hlow : ∃ᶠ t in atTop, yt (t + 1) ≤ M.ymin + δ)
    (hhigh : ∃ᶠ t in atTop, M.ymax - δ ≤ yt (t + 1)) {L : ℝ}
    (hL : Tendsto (fun t => S.dV (x t)) atTop (𝓝 L)) : Tendsto x atTop atTop := by
  have hanti := S.dV_strictAnti
  by_contra hnot
  rw [tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨K, hK⟩ := hnot
  set K2 := max K M.xmin + 1
  have hK2 : M.xmin < K2 := by simp only [K2]; linarith [le_max_right K M.xmin]
  set K3 := K2 + 1
  have hK3 : M.xmin < K3 := by simp only [K3]; linarith
  -- frequently `V'(x_t) ≥ V'(K2)`, so `L ≥ V'(K2) > V'(K3)`
  have hfreq : ∃ᶠ t in atTop, S.dV K2 ≤ S.dV (x t) := hK.mono fun t ht => by
    exact hanti.antitoneOn (Set.mem_Ici.2 (hx t)) (Set.mem_Ici.2 hK2.le)
      (by simp only [K2]; linarith [le_max_left K M.xmin])
  have hLK2 : S.dV K2 ≤ L := ge_of_tendsto_of_frequently hL hfreq
  have hK23 : S.dV K3 < S.dV K2 :=
    hanti (Set.mem_Ici.2 hK2.le) (Set.mem_Ici.2 hK3.le) (by simp only [K3]; linarith)
  have hLmax : L ≤ S.dV M.xmin := le_of_tendsto' hL fun t =>
    hanti.antitoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (hx t)) (hx t)
  -- intermediate value: `L = V'(z)` with `z ∈ [x_min, K3]`
  obtain ⟨z, hz, hzL⟩ := intermediate_value_Icc' hK3.le (S.dV_cont.mono Set.Icc_subset_Ici_self)
    ⟨by linarith, hLmax⟩
  -- then `x_t → z`
  have hconv : Tendsto x atTop (𝓝 z) := by
    refine tendsto_order.2 ⟨fun a' ha' => ?_, fun b' hb' => ?_⟩
    · rcases lt_or_ge a' M.xmin with h | h
      · exact Eventually.of_forall fun t => h.trans_le (hx t)
      · have hd : L < S.dV a' := hzL ▸ hanti (Set.mem_Ici.2 h) (Set.mem_Ici.2 hz.1) ha'
        filter_upwards [hL.eventually (gt_mem_nhds hd)] with t ht
        by_contra hle
        push Not at hle
        have := hanti.antitoneOn (Set.mem_Ici.2 (hx t)) (Set.mem_Ici.2 h) hle
        linarith
    · have hb0 : M.xmin ≤ b' := hz.1.trans hb'.le
      have hd : S.dV b' < L := hzL ▸ hanti (Set.mem_Ici.2 hz.1) (Set.mem_Ici.2 hb0) hb'
      filter_upwards [hL.eventually (lt_mem_nhds hd)] with t ht
      by_contra hle
      push Not at hle
      have := hanti.antitoneOn (Set.mem_Ici.2 hb0) (Set.mem_Ici.2 (hx t)) hle
      linarith
  exact iid_path_not_converge S hx hrec hδ hlow hhigh z hconv

end LS.SelfInsurance
