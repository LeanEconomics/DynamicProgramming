/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.Chebyshev

/-!
# Atkeson's lending model: technology, autarky and full insurance

Ljungqvist and Sargent (LS), §26.2–§26.2.2, pp. 1084–1088.

* `AtkEnv n`: outputs `Y₁ < ⋯ < Yₙ` (nonnegative), densities `g₀, g₁ > 0` with a monotone
  likelihood ratio `g₀/g₁`, the mixing weight `λ(I) ∈ [0, 1]` (continuous, nondecreasing, concave),
  utility `u` (continuous, strictly increasing, concave on `c ≥ 0`), `δ ∈ (0, 1)`, `M > 0`. A
  concrete instance: `am_toyEnv`.
* (26.2.2)–(26.2.3): the mixture `g(Y, I)` and `g_I = λ'(I)(g₀ − g₁)` (`am_g`, `eq_26_2_3`).
* (26.2.4): a monotone likelihood ratio implies `Σ Yᵢ(g₀(Yᵢ) − g₁(Yᵢ)) > 0` (`eq_26_2_4`).
* The score `g_I/g` is nondecreasing in `i`, negative exactly where `g₀ < g₁`, and takes both signs
  (`am_score_mono`, `am_score_neg_iff`, `am_score_signs`) — the property used after (26.2.18).
* Autarky (26.2.5)–(26.2.6): the value function exists (a contraction on the vector of values
  at the output levels, then one more maximisation), satisfies its Bellman equation with an
  attained maximum (`eq_26_2_5`), is strictly increasing (`am_U_strictMono`), and the investment
  first-order condition (26.2.6) holds (`eq_26_2_6`).
* Full insurance (26.2.7)–(26.2.13): Arrow prices and the risk-free rate (`eq_26_2_7`); investment
  separation (26.2.8)–(26.2.9): the first-order condition (`eq_26_2_9`), its sufficiency
  (`am_PV_foc_sufficient`), uniqueness under strict concavity of `λ` (`am_PV_unique`) and its
  failure when `λ'` merely does not increase (`am_PV_not_unique`); the value
  `W(Q) = u((1 − δ)Q + max_I PV(I))` solves the full-insurance Bellman equation, with the
  constant-consumption solution `d(Y') = Y' − Q` (26.2.13) attaining it (`am_W_bellman`,
  `eq_26_2_13`), Benveniste–Scheinkman `W' = (1 − δ)u'` (`am_W_deriv`), and `U ≤ W`
  (`am_U_le_W`).

Departures: the book's "this condition uniquely determines `I`" needs `λ` strictly concave
(corrections); the full-insurance value is computed for the problem with investment chosen too,
which by separation is the book's (26.2.11).
-/

namespace LS.InternationalTrade

open Set Filter Topology

/-- The primitives of Atkeson's model (LS, pp. 1084–1085). -/
structure AtkEnv (n : ℕ) where
  /-- Output levels `Y₁ < ⋯ < Yₙ`. -/
  Y : Fin n → ℝ
  /-- The density favoured by investment. -/
  g0 : Fin n → ℝ
  /-- The other density. -/
  g1 : Fin n → ℝ
  /-- The weight `λ(I)` on `g₀`. -/
  lam : ℝ → ℝ
  /-- Period utility. -/
  u : ℝ → ℝ
  /-- The discount factor. -/
  δ : ℝ
  /-- The lender's endowment. -/
  M : ℝ
  δ_pos : 0 < δ
  δ_lt : δ < 1
  M_pos : 0 < M
  Y_nonneg : ∀ i, 0 ≤ Y i
  Y_strictMono : StrictMono Y
  g0_pos : ∀ i, 0 < g0 i
  g1_pos : ∀ i, 0 < g1 i
  g0_sum : ∑ i, g0 i = 1
  g1_sum : ∑ i, g1 i = 1
  mlrp : Monotone (fun i => g0 i / g1 i)
  lam_mem : ∀ I, lam I ∈ Icc (0 : ℝ) 1
  lam_cont : Continuous lam
  lam_mono : Monotone lam
  lam_concave : ConcaveOn ℝ (Ici 0) lam
  u_cont : ContinuousOn u (Ici 0)
  u_strictMono : StrictMonoOn u (Ici 0)
  u_concave : ConcaveOn ℝ (Ici 0) u

variable {n : ℕ}

/-- LS, (26.2.2), p. 1085: `g(Y, I) = λ(I)g₀(Y) + [1 − λ(I)]g₁(Y)`. -/
noncomputable def am_g (A : AtkEnv n) (I : ℝ) (i : Fin n) : ℝ :=
  A.lam I * A.g0 i + (1 - A.lam I) * A.g1 i

/-- `g(Y, I) > 0`: no output level reveals the investment. -/
theorem am_g_pos (A : AtkEnv n) (I : ℝ) (i : Fin n) : 0 < am_g A I i := by
  unfold am_g
  have h := A.lam_mem I
  have h0 := A.g0_pos i
  have h1 := A.g1_pos i
  rcases eq_or_lt_of_le h.2 with he | hl
  · rw [he]
    linarith
  · have : 0 < 1 - A.lam I := by linarith
    have := mul_pos this h1
    nlinarith [mul_nonneg h.1 h0.le]

/-- `Σᵢ g(Yᵢ, I) = 1`. -/
theorem am_g_sum (A : AtkEnv n) (I : ℝ) : ∑ i, am_g A I i = 1 := by
  unfold am_g
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, A.g0_sum, A.g1_sum]
  ring

/-- `Σᵢ xᵢ g(Yᵢ, I) = Σᵢ xᵢ g₁(Yᵢ) + λ(I) Σᵢ xᵢ(g₀(Yᵢ) − g₁(Yᵢ))`. -/
theorem am_sum_g (A : AtkEnv n) (x : Fin n → ℝ) (I : ℝ) :
    ∑ i, x i * am_g A I i = ∑ i, x i * A.g1 i + A.lam I * ∑ i, x i * (A.g0 i - A.g1 i) := by
  unfold am_g
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

/-- LS, (26.2.3), p. 1085: `g_I(Y, I) = λ'(I)[g₀(Y) − g₁(Y)]`. -/
theorem eq_26_2_3 (A : AtkEnv n) {I l : ℝ} (hl : HasDerivAt A.lam l I) (i : Fin n) :
    HasDerivAt (fun J => am_g A J i) (l * (A.g0 i - A.g1 i)) I := by
  unfold am_g
  have h := (hl.mul_const (A.g0 i)).add ((hl.const_sub 1).mul_const (A.g1 i))
  convert h using 1
  ring

/-- `Σ xᵢ g(Yᵢ, ·)` has derivative `λ'(I) Σ xᵢ(g₀ − g₁)`. -/
theorem am_sum_g_hasDerivAt (A : AtkEnv n) (x : Fin n → ℝ) {I l : ℝ}
    (hl : HasDerivAt A.lam l I) :
    HasDerivAt (fun J => ∑ i, x i * am_g A J i) (l * ∑ i, x i * (A.g0 i - A.g1 i)) I := by
  have h : (fun J => ∑ i, x i * am_g A J i) =
      fun J => ∑ i, x i * A.g1 i + A.lam J * ∑ i, x i * (A.g0 i - A.g1 i) := by
    funext J
    exact am_sum_g A x J
  rw [h]
  exact (hl.mul_const _).const_add _

/-- A sum `Σ hᵢ = 0` whose terms change sign once along an increasing `Y` has
`Σ Yᵢ hᵢ ≥ 0`, strictly if some `hᵢ ≠ 0`. -/
theorem am_single_crossing {Y h : Fin n → ℝ} (hY : StrictMono Y) (hsum : ∑ i, h i = 0)
    (hcross : ∀ i j, i ≤ j → 0 < h i → 0 ≤ h j) (hne : ∃ i, h i ≠ 0) :
    0 < ∑ i, Y i * h i := by
  classical
  -- some term is positive
  have hpos : ∃ k, 0 < h k := by
    by_contra hno
    push Not at hno
    obtain ⟨i, hi⟩ := hne
    have hlt : h i < 0 := lt_of_le_of_ne (hno i) hi
    have : ∑ j, h j < 0 := by
      have := Finset.sum_lt_sum (s := Finset.univ) (f := h) (g := fun _ => 0)
        (fun j _ => hno j) ⟨i, Finset.mem_univ _, hlt⟩
      simpa using this
    linarith
  -- the first index with a positive term
  let S := Finset.univ.filter (fun k => 0 < h k)
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := hpos
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
  set k0 := S.min' hS with hk0
  have hk0S : 0 < h k0 := (Finset.mem_filter.1 (S.min'_mem hS)).2
  have hterm : ∀ i, 0 ≤ (Y i - Y k0) * h i := by
    intro i
    rcases le_or_gt k0 i with hi | hi
    · exact mul_nonneg (sub_nonneg.2 (hY.monotone hi)) (hcross k0 i hi hk0S)
    · have hhi : h i ≤ 0 := by
        by_contra hc
        have hmem : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_not_ge hc⟩
        exact absurd (S.min'_le i hmem) (not_le.2 hi)
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hY hi).le) hhi
  have hneg : ∃ i, h i < 0 := by
    by_contra hno
    push Not at hno
    have : 0 < ∑ j, h j :=
      Finset.sum_pos' (fun j _ => hno j) ⟨k0, Finset.mem_univ _, hk0S⟩
    linarith
  obtain ⟨i1, hi1⟩ := hneg
  have hi1lt : i1 < k0 := by
    by_contra hc
    exact absurd (hcross k0 i1 (not_lt.1 hc) hk0S) (not_le.2 hi1)
  have hstrict : 0 < (Y i1 - Y k0) * h i1 :=
    mul_pos_of_neg_of_neg (sub_neg.2 (hY hi1lt)) hi1
  have hrw : ∑ i, Y i * h i = ∑ i, (Y i - Y k0) * h i := by
    have : ∑ i, (Y i - Y k0) * h i = ∑ i, Y i * h i - Y k0 * ∑ i, h i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [this, hsum]
    ring
  rw [hrw]
  exact Finset.sum_pos' (fun i _ => hterm i) ⟨i1, Finset.mem_univ _, hstrict⟩

/-- LS, (26.2.4), p. 1085: with a monotone likelihood ratio `g₀/g₁` and `g₀ ≠ g₁`, investment
shifts the distribution toward higher returns: `Σᵢ Yᵢ[g₀(Yᵢ) − g₁(Yᵢ)] > 0`. -/
theorem eq_26_2_4 (A : AtkEnv n) (hne : A.g0 ≠ A.g1) :
    0 < ∑ i, A.Y i * (A.g0 i - A.g1 i) := by
  refine am_single_crossing A.Y_strictMono ?_ ?_ ?_
  · rw [Finset.sum_sub_distrib, A.g0_sum, A.g1_sum, sub_self]
  · intro i j hij hi
    have h1 : 1 < A.g0 i / A.g1 i := by
      rw [one_lt_div (A.g1_pos i)]
      linarith
    have h2 := A.mlrp hij
    simp only at h2
    have h3 : 1 ≤ A.g0 j / A.g1 j := by linarith
    rw [one_le_div (A.g1_pos j)] at h3
    linarith
  · by_contra h
    push Not at h
    exact hne (funext fun i => by linarith [h i])

/-- The score `g_I/g = λ'(g₀ − g₁)/g` of (26.2.18) at the level `l = λ'(I)`. -/
noncomputable def am_score (A : AtkEnv n) (l I : ℝ) (i : Fin n) : ℝ :=
  l * (A.g0 i - A.g1 i) / am_g A I i

/-- LS, p. 1092: for `λ' > 0` the score `g_I/g` is negative exactly at the outputs where
`g₀ < g₁`. -/
theorem am_score_neg_iff (A : AtkEnv n) {l : ℝ} (hl : 0 < l) (I : ℝ) (i : Fin n) :
    am_score A l I i < 0 ↔ A.g0 i < A.g1 i := by
  unfold am_score
  rw [div_neg_iff]
  have hg := am_g_pos A I i
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · by_contra hc
      push Not at hc
      have : 0 ≤ l * (A.g0 i - A.g1 i) := mul_nonneg hl.le (by linarith)
      linarith
  · intro h
    right
    exact ⟨mul_neg_of_pos_of_neg hl (by linarith), hg⟩

/-- LS, p. 1092: under the monotone likelihood ratio the score `g_I/g` is nondecreasing in the
output level: `g_I/g = λ'(r − 1)/(λr + 1 − λ)` with `r = g₀/g₁` nondecreasing. -/
theorem am_score_mono (A : AtkEnv n) {l : ℝ} (hl : 0 ≤ l) (I : ℝ) :
    Monotone (am_score A l I) := by
  intro i j hij
  have hr := A.mlrp hij
  simp only at hr
  have hlam := A.lam_mem I
  have gi := A.g1_pos i
  have gj := A.g1_pos j
  have ki := am_g_pos A I i
  have kj := am_g_pos A I j
  unfold am_score
  rw [div_le_div_iff₀ ki kj]
  rw [div_le_div_iff₀ gi gj] at hr
  unfold am_g
  -- `(g0ᵢ − g1ᵢ)(λg0ⱼ + (1−λ)g1ⱼ) ≤ (g0ⱼ − g1ⱼ)(λg0ᵢ + (1−λ)g1ᵢ)` reduces to `g0ᵢg1ⱼ ≤ g0ⱼg1ᵢ`
  have key : (A.g0 i - A.g1 i) * (A.lam I * A.g0 j + (1 - A.lam I) * A.g1 j) ≤
      (A.g0 j - A.g1 j) * (A.lam I * A.g0 i + (1 - A.lam I) * A.g1 i) := by
    have : (A.g0 j - A.g1 j) * (A.lam I * A.g0 i + (1 - A.lam I) * A.g1 i) -
        (A.g0 i - A.g1 i) * (A.lam I * A.g0 j + (1 - A.lam I) * A.g1 j) =
        A.g0 j * A.g1 i - A.g0 i * A.g1 j := by ring
    nlinarith
  calc l * (A.g0 i - A.g1 i) * (A.lam I * A.g0 j + (1 - A.lam I) * A.g1 j)
      = l * ((A.g0 i - A.g1 i) * (A.lam I * A.g0 j + (1 - A.lam I) * A.g1 j)) := by ring
    _ ≤ l * ((A.g0 j - A.g1 j) * (A.lam I * A.g0 i + (1 - A.lam I) * A.g1 i)) :=
        mul_le_mul_of_nonneg_left key hl
    _ = _ := by ring

/-- LS, p. 1092: if `g₀ ≠ g₁` and `λ' > 0`, the score `g_I/g` is negative for some (low) and
positive for some (high) output level, and every negative one comes before every positive one. -/
theorem am_score_signs (A : AtkEnv n) (hne : A.g0 ≠ A.g1) {l : ℝ} (hl : 0 < l) (I : ℝ) :
    (∃ i, am_score A l I i < 0) ∧ (∃ j, 0 < am_score A l I j) ∧
      ∀ i j, am_score A l I i < 0 → 0 < am_score A l I j → i < j := by
  have hsum : ∑ i, (A.g0 i - A.g1 i) = 0 := by
    rw [Finset.sum_sub_distrib, A.g0_sum, A.g1_sum, sub_self]
  have hpos_iff : ∀ j, 0 < am_score A l I j ↔ A.g1 j < A.g0 j := by
    intro j
    unfold am_score
    rw [div_pos_iff_of_pos_right (am_g_pos A I j)]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have : l * (A.g0 j - A.g1 j) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl.le (by linarith)
      linarith
    · intro h
      exact mul_pos hl (by linarith)
  have hex : ∃ i, A.g0 i ≠ A.g1 i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i0, hi0⟩ := hex
  have hneg : ∃ i, A.g0 i < A.g1 i := by
    by_contra h
    push Not at h
    have : 0 < ∑ i, (A.g0 i - A.g1 i) := Finset.sum_pos' (fun i _ => by linarith [h i])
      ⟨i0, Finset.mem_univ _, by
        rcases lt_or_gt_of_ne hi0 with h' | h'
        · linarith [h i0]
        · linarith⟩
    linarith
  have hposx : ∃ j, A.g1 j < A.g0 j := by
    by_contra h
    push Not at h
    have : ∑ i, (A.g0 i - A.g1 i) < 0 := by
      have := Finset.sum_lt_sum (s := Finset.univ) (f := fun i => A.g0 i - A.g1 i)
        (g := fun _ => 0) (fun i _ => by linarith [h i]) ⟨i0, Finset.mem_univ _, by
          rcases lt_or_gt_of_ne hi0 with h' | h'
          · linarith
          · linarith [h i0]⟩
      simpa using this
    linarith
  obtain ⟨i, hi⟩ := hneg
  obtain ⟨j, hj⟩ := hposx
  refine ⟨⟨i, (am_score_neg_iff A hl I i).2 hi⟩, ⟨j, (hpos_iff j).2 hj⟩, fun a b ha hb => ?_⟩
  by_contra hc
  have := am_score_mono A hl.le I (not_lt.1 hc)
  linarith

/-! ### Autarky -/

/-- The right side of the autarky Bellman equation (26.2.5) with continuation values `kᵢ = U(Yᵢ)`:
`(1 − δ)u(Q − I) + δ Σᵢ kᵢ g(Yᵢ, I)`. -/
noncomputable def am_aobj (A : AtkEnv n) (k : Fin n → ℝ) (Q I : ℝ) : ℝ :=
  (1 - A.δ) * A.u (Q - I) + A.δ * ∑ i, k i * am_g A I i

/-- The autarky objective is continuous in `I ∈ [0, Q]`. -/
theorem am_aobj_cont (A : AtkEnv n) (k : Fin n → ℝ) (Q : ℝ) :
    ContinuousOn (am_aobj A k Q) (Icc 0 Q) := by
  have hu : ContinuousOn (fun I => A.u (Q - I)) (Icc 0 Q) :=
    A.u_cont.comp (continuousOn_const.sub continuousOn_id) (fun I hI => by
      simp only [mem_Ici]
      linarith [hI.2])
  have hg : Continuous (fun I => ∑ i, k i * am_g A I i) := by
    unfold am_g
    have := A.lam_cont
    fun_prop
  exact (continuousOn_const.mul hu).add (continuousOn_const.mul hg.continuousOn)

/-- A continuous function on `[0, Q]` attains its supremum there. -/
theorem am_sSup_attained {Q : ℝ} (hQ : 0 ≤ Q) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 Q)) :
    ∃ I ∈ Icc 0 Q, sSup (φ '' Icc 0 Q) = φ I ∧ ∀ J ∈ Icc 0 Q, φ J ≤ φ I := by
  obtain ⟨I, hI, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hQ⟩ hφ
  refine ⟨I, hI, ?_, fun J hJ => hmax hJ⟩
  refine IsGreatest.csSup_eq ⟨mem_image_of_mem _ hI, ?_⟩
  rintro _ ⟨J, hJ, rfl⟩
  exact hmax hJ

/-- The operator on the vector of autarky values at the output levels:
`Φ(k)ⱼ = max_{I ∈ [0, Yⱼ]} {(1 − δ)u(Yⱼ − I) + δ Σᵢ kᵢ g(Yᵢ, I)}`. -/
noncomputable def am_Phi (A : AtkEnv n) (k : Fin n → ℝ) (j : Fin n) : ℝ :=
  sSup (am_aobj A k (A.Y j) '' Icc 0 (A.Y j))

/-- `Φ` is a `δ`-contraction in the sup norm. -/
theorem am_Phi_contracting (A : AtkEnv n) :
    ContractingWith ⟨A.δ, A.δ_pos.le⟩ (am_Phi A) := by
  refine ⟨by
    change A.δ < 1
    exact A.δ_lt, LipschitzWith.of_dist_le_mul fun k k' => ?_⟩
  change dist (am_Phi A k) (am_Phi A k') ≤ A.δ * dist k k'
  have hd0 : 0 ≤ A.δ * dist k k' := mul_nonneg A.δ_pos.le dist_nonneg
  rw [dist_pi_le_iff hd0]
  intro j
  have hbound : ∀ (a b : Fin n → ℝ), dist a b ≤ dist k k' → ∀ I,
      am_aobj A a (A.Y j) I ≤ am_aobj A b (A.Y j) I + A.δ * dist k k' := by
    intro a b hab I
    unfold am_aobj
    have : ∑ i, a i * am_g A I i ≤ ∑ i, b i * am_g A I i + dist k k' := by
      have h1 : ∑ i, a i * am_g A I i - ∑ i, b i * am_g A I i =
          ∑ i, (a i - b i) * am_g A I i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      have h2 : ∑ i, (a i - b i) * am_g A I i ≤ ∑ i, dist k k' * am_g A I i := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        refine mul_le_mul_of_nonneg_right ?_ (am_g_pos A I i).le
        have := (dist_le_pi_dist a b i).trans hab
        rw [Real.dist_eq] at this
        exact (le_abs_self _).trans this
      rw [← Finset.mul_sum, am_g_sum, mul_one] at h2
      linarith
    nlinarith [A.δ_pos]
  have hY := A.Y_nonneg j
  obtain ⟨I1, hI1, hs1, hm1⟩ := am_sSup_attained hY (am_aobj_cont A k (A.Y j))
  obtain ⟨I2, hI2, hs2, hm2⟩ := am_sSup_attained hY (am_aobj_cont A k' (A.Y j))
  unfold am_Phi
  rw [hs1, hs2, Real.dist_eq, abs_le]
  constructor
  · have := hbound k' k (by rw [dist_comm]) I2
    have := hm1 I2 hI2
    linarith
  · have := hbound k k' le_rfl I1
    have := hm2 I1 hI1
    linarith

/-- The vector of autarky values `kᵢ = U(Yᵢ)`: the fixed point of `Φ`. -/
noncomputable def am_kstar (A : AtkEnv n) : Fin n → ℝ :=
  ContractingWith.fixedPoint (am_Phi A) (am_Phi_contracting A)

/-- The autarky value function `U(Q) = max_{I ∈ [0, Q]} (1 − δ)u(Q − I) + δ Σᵢ U(Yᵢ)g(Yᵢ, I)`. -/
noncomputable def am_U (A : AtkEnv n) (Q : ℝ) : ℝ := sSup (am_aobj A (am_kstar A) Q '' Icc 0 Q)

/-- The fixed point: `U(Yⱼ) = kⱼ`. -/
theorem am_U_Y (A : AtkEnv n) (j : Fin n) : am_U A (A.Y j) = am_kstar A j := by
  have h := (ContractingWith.fixedPoint_isFixedPt (f := am_Phi A) (am_Phi_contracting A))
  exact (congrFun h j)

/-- LS, (26.2.5), p. 1086: the autarky value function satisfies its Bellman equation
`U(Q) = max_{Q ≥ I ≥ 0} {(1 − δ)u(Q − I) + δ Σ U(Q')g(Q', I)}`, the maximum being attained. -/
theorem eq_26_2_5 (A : AtkEnv n) {Q : ℝ} (hQ : 0 ≤ Q) :
    ∃ I ∈ Icc 0 Q, am_U A Q = (1 - A.δ) * A.u (Q - I) + A.δ * ∑ i, am_U A (A.Y i) * am_g A I i ∧
      ∀ J ∈ Icc 0 Q,
        (1 - A.δ) * A.u (Q - J) + A.δ * ∑ i, am_U A (A.Y i) * am_g A J i ≤ am_U A Q := by
  obtain ⟨I, hI, hs, hm⟩ := am_sSup_attained hQ (am_aobj_cont A (am_kstar A) Q)
  simp only [am_U_Y]
  refine ⟨I, hI, hs, fun J hJ => ?_⟩
  unfold am_U
  rw [hs]
  exact hm J hJ

/-- The autarky value is strictly increasing in the state `Q ≥ 0` (LS p. 1093: "U is
increasing"). -/
theorem am_U_strictMono (A : AtkEnv n) : StrictMonoOn (am_U A) (Ici 0) := by
  intro Q hQ Q' hQ' hlt
  obtain ⟨I, hI, hval, _⟩ := eq_26_2_5 A hQ
  obtain ⟨_, _, _, hmax'⟩ := eq_26_2_5 A hQ'
  have hI' : I ∈ Icc 0 Q' := ⟨hI.1, hI.2.trans hlt.le⟩
  have h := hmax' I hI'
  have hu : A.u (Q - I) < A.u (Q' - I) :=
    A.u_strictMono (show (0 : ℝ) ≤ Q - I by linarith [hI.2]) (show (0 : ℝ) ≤ Q' - I by
      linarith [hI.2]) (by linarith)
  have h1 : 0 < 1 - A.δ := by linarith [A.δ_lt]
  have := mul_lt_mul_of_pos_left hu h1
  linarith

/-- At a maximiser `x` of `φ` on `[x, x + ε)` the derivative is `≤ 0`. -/
theorem am_deriv_nonpos_of_right {φ : ℝ → ℝ} {x D ε : ℝ} (hε : 0 < ε) (hφ : HasDerivAt φ D x)
    (hmax : ∀ y ∈ Ioo x (x + ε), φ y ≤ φ x) : D ≤ 0 := by
  have ht : Tendsto (slope φ x) (𝓝[>] x) (𝓝 D) :=
    hφ.tendsto_slope.mono_left (nhdsWithin_mono _ (fun y hy => ne_of_gt hy))
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : x < x + ε)] with y hy
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [hmax y hy]) (by linarith [hy.1])

/-- At a maximiser `x` of `φ` on `(x − ε, x]` the derivative is `≥ 0`. -/
theorem am_deriv_nonneg_of_left {φ : ℝ → ℝ} {x D ε : ℝ} (hε : 0 < ε) (hφ : HasDerivAt φ D x)
    (hmax : ∀ y ∈ Ioo (x - ε) x, φ y ≤ φ x) : 0 ≤ D := by
  have ht : Tendsto (slope φ x) (𝓝[<] x) (𝓝 D) :=
    hφ.tendsto_slope.mono_left (nhdsWithin_mono _ (fun y hy => ne_of_lt hy))
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith : x - ε < x)] with y hy
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith [hmax y hy]) (by linarith [hy.2])

/-- KKT conditions at a maximiser on `[0, Q]`: if `x ∈ [0, Q)` maximises `φ` on `[0, Q]` and
`φ'(x) = D`, then `D ≤ 0`, and `D = 0` if `x > 0`. -/
theorem am_kkt_of_max {φ : ℝ → ℝ} {x D Q : ℝ} (hx : x ∈ Ico 0 Q) (hφ : HasDerivAt φ D x)
    (hmax : ∀ y ∈ Icc 0 Q, φ y ≤ φ x) : D ≤ 0 ∧ (0 < x → D = 0) := by
  have hD : D ≤ 0 := am_deriv_nonpos_of_right (by linarith [hx.2] : 0 < Q - x) hφ
    (fun y hy => hmax y ⟨by linarith [hy.1, hx.1], by linarith [hy.2]⟩)
  refine ⟨hD, fun hpos => le_antisymm hD ?_⟩
  exact am_deriv_nonneg_of_left hpos hφ
    (fun y hy => hmax y ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩)

/-- LS, (26.2.6), p. 1086: at the optimal autarky investment `I ∈ [0, Q)` (consumption positive),
`−(1 − δ)u'(Q − I) + δ Σ U(Q')g_I(Q', I) ≤ 0`, with equality if `I > 0`. -/
theorem eq_26_2_6 (A : AtkEnv n) {Q I u' l : ℝ} (hI : I ∈ Ico 0 Q)
    (hmax : ∀ J ∈ Icc 0 Q, (1 - A.δ) * A.u (Q - J) + A.δ * ∑ i, am_U A (A.Y i) * am_g A J i ≤
      (1 - A.δ) * A.u (Q - I) + A.δ * ∑ i, am_U A (A.Y i) * am_g A I i)
    (hu : HasDerivAt A.u u' (Q - I)) (hl : HasDerivAt A.lam l I) :
    -(1 - A.δ) * u' + A.δ * ∑ i, am_U A (A.Y i) * (l * (A.g0 i - A.g1 i)) ≤ 0 ∧
      (0 < I → -(1 - A.δ) * u' + A.δ * ∑ i, am_U A (A.Y i) * (l * (A.g0 i - A.g1 i)) = 0) := by
  have hc : HasDerivAt (fun J => A.u (Q - J)) (u' * (-1)) I := by
    exact hu.comp I ((hasDerivAt_id' I).const_sub Q)
  have hd := ((hc.const_mul (1 - A.δ)).add
    ((am_sum_g_hasDerivAt A (fun i => am_U A (A.Y i)) hl).const_mul A.δ))
  have hsum : ∑ i, am_U A (A.Y i) * (l * (A.g0 i - A.g1 i)) =
      l * ∑ i, am_U A (A.Y i) * (A.g0 i - A.g1 i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [hsum]
  have key := am_kkt_of_max hI hd hmax
  constructor
  · linarith [key.1]
  · intro hpos
    linarith [key.2 hpos]

/-! ### Full insurance -/

/-- LS, (26.2.7), p. 1086: Arrow prices `q(Y', I) = δg(Y', I)`; their sum is `δ`, i.e. the gross
risk-free rate is `δ⁻¹` (p. 1087). -/
theorem eq_26_2_7 (A : AtkEnv n) (I : ℝ) : ∑ i, A.δ * am_g A I i = A.δ := by
  rw [← Finset.mul_sum, am_g_sum, mul_one]

/-- The present value of the project (26.2.8) at Arrow prices: `−I + δ Σ Y' g(Y', I)`. -/
noncomputable def am_PV (A : AtkEnv n) (I : ℝ) : ℝ := -I + A.δ * ∑ i, A.Y i * am_g A I i

/-- LS, (26.2.9), p. 1087: at an optimal investment, `λ'(I) Σ Y'[g₀ − g₁] ≤ δ⁻¹`, with equality
if `I > 0`. -/
theorem eq_26_2_9 (A : AtkEnv n) {I l : ℝ} (hI : 0 ≤ I) (hl : HasDerivAt A.lam l I)
    (hmax : ∀ J, 0 ≤ J → am_PV A J ≤ am_PV A I) :
    l * ∑ i, A.Y i * (A.g0 i - A.g1 i) ≤ A.δ⁻¹ ∧
      (0 < I → l * ∑ i, A.Y i * (A.g0 i - A.g1 i) = A.δ⁻¹) := by
  have hd : HasDerivAt (am_PV A) (-1 + A.δ * (l * ∑ i, A.Y i * (A.g0 i - A.g1 i))) I :=
    ((hasDerivAt_id' I).neg).add ((am_sum_g_hasDerivAt A A.Y hl).const_mul A.δ)
  have key := am_kkt_of_max (Q := I + 1) ⟨hI, by linarith⟩ hd (fun J hJ => hmax J hJ.1)
  have hδ := A.δ_pos
  have hinv : A.δ * A.δ⁻¹ = 1 := mul_inv_cancel₀ hδ.ne'
  constructor
  · have := key.1
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_left hc hδ
    linarith
  · intro hpos
    have := key.2 hpos
    have h2 : A.δ * (l * ∑ i, A.Y i * (A.g0 i - A.g1 i)) = A.δ * A.δ⁻¹ := by linarith
    exact mul_left_cancel₀ hδ.ne' h2

/-- `PV(I) = −I + δ Σ Y g₁ + δλ(I) Σ Y(g₀ − g₁)`. -/
theorem am_PV_eq (A : AtkEnv n) (I : ℝ) :
    am_PV A I = -I + A.δ * ∑ i, A.Y i * A.g1 i +
      A.δ * A.lam I * ∑ i, A.Y i * (A.g0 i - A.g1 i) := by
  unfold am_PV
  rw [am_sum_g]
  ring

/-- The project value is concave in `I ≥ 0` (`λ` concave and (26.2.4)). -/
theorem am_PV_concave (A : AtkEnv n) (hne : A.g0 ≠ A.g1) : ConcaveOn ℝ (Ici 0) (am_PV A) := by
  have hm := eq_26_2_4 A hne
  have h : am_PV A = fun I => (-I + A.δ * ∑ i, A.Y i * A.g1 i) +
      (A.δ * ∑ i, A.Y i * (A.g0 i - A.g1 i)) • A.lam I := by
    funext I
    rw [am_PV_eq, smul_eq_mul]
    ring
  rw [h]
  have hc : ConcaveOn ℝ (Ici 0) (fun I : ℝ => -I + A.δ * ∑ i, A.Y i * A.g1 i) := by
    refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    have hb : b = 1 - a := by linarith
    subst hb
    linarith
  exact hc.add (A.lam_concave.smul (mul_pos A.δ_pos hm).le)

/-- A concave function lies below its tangent: `φ(y) ≤ φ(x) + φ'(x)(y − x)`. -/
theorem am_concave_tangent {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ s φ) {x y D : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) (hd : HasDerivAt φ D x) : φ y ≤ φ x + D * (y - x) := by
  rcases lt_trichotomy x y with h | h | h
  · have := hφ.slope_le_of_hasDerivAt hx hy h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith
  · rw [h]
    simp
  · have := hφ.le_slope_of_hasDerivAt hy hx h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith

/-- LS, p. 1087: with `λ` concave, the first-order condition (26.2.9) is also sufficient: an `I ≥ 0`
satisfying it maximises the project value. -/
theorem am_PV_foc_sufficient (A : AtkEnv n) (hne : A.g0 ≠ A.g1) {I l : ℝ} (hI : 0 ≤ I)
    (hl : HasDerivAt A.lam l I) (hfoc : l * ∑ i, A.Y i * (A.g0 i - A.g1 i) ≤ A.δ⁻¹)
    (hfoc' : 0 < I → l * ∑ i, A.Y i * (A.g0 i - A.g1 i) = A.δ⁻¹) :
    ∀ J, 0 ≤ J → am_PV A J ≤ am_PV A I := by
  intro J hJ
  have hd : HasDerivAt (am_PV A) (-1 + A.δ * (l * ∑ i, A.Y i * (A.g0 i - A.g1 i))) I :=
    ((hasDerivAt_id' I).neg).add ((am_sum_g_hasDerivAt A A.Y hl).const_mul A.δ)
  have ht := am_concave_tangent (am_PV_concave A hne) (mem_Ici.2 hI) (mem_Ici.2 hJ) hd
  have hδ := A.δ_pos
  have hinv : A.δ * A.δ⁻¹ = 1 := mul_inv_cancel₀ hδ.ne'
  rcases eq_or_lt_of_le hI with h0 | hpos
  · have hD : -1 + A.δ * (l * ∑ i, A.Y i * (A.g0 i - A.g1 i)) ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hfoc hδ.le
      linarith
    rw [← h0] at ht ⊢
    nlinarith
  · have hD : -1 + A.δ * (l * ∑ i, A.Y i * (A.g0 i - A.g1 i)) = 0 := by
      rw [hfoc' hpos, hinv]
      ring
    rw [hD] at ht
    linarith

/-- LS, p. 1087 (corrected): if `λ` is strictly concave, the optimal investment is unique. -/
theorem am_PV_unique (A : AtkEnv n) (hne : A.g0 ≠ A.g1) (hsc : StrictConcaveOn ℝ (Ici 0) A.lam)
    {I I' : ℝ} (hI : 0 ≤ I) (hI' : 0 ≤ I') (hmax : ∀ J, 0 ≤ J → am_PV A J ≤ am_PV A I)
    (hmax' : ∀ J, 0 ≤ J → am_PV A J ≤ am_PV A I') : I = I' := by
  by_contra hne'
  have hm := eq_26_2_4 A hne
  have hs := hsc.2 (mem_Ici.2 hI) (mem_Ici.2 hI') hne' (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hs
  have hmid : 0 ≤ 1 / 2 * I + 1 / 2 * I' := by positivity
  have h1 := hmax _ hmid
  have h2 := hmax' I hI
  rw [am_PV_eq, am_PV_eq] at h1
  rw [am_PV_eq, am_PV_eq] at h2
  have hc := mul_pos A.δ_pos hm
  have := mul_lt_mul_of_pos_left hs hc
  nlinarith

/-- The `λ` of the counterexample `am_PV_not_unique`: `I/4` on `[0, 1]`, then `1/2 − 1/(4I)`. -/
noncomputable def am_lamC (I : ℝ) : ℝ := if I ≤ 1 then I / 4 else 1 / 2 - 1 / (4 * I)

/-- LS, p. 1087: "This condition uniquely determines the investment level" fails when `λ'` is only
nonincreasing (`λ'' ≤ 0`). For `λ = am_lamC`, which is continuously differentiable with
`λ' > 0` nonincreasing on `I > 0` and `0 ≤ λ ≤ 1/2`, if `δ Σ Y(g₀ − g₁) = 4` and
`Σ Y g₁ = 0` the project value `−I + δ Σ Y g(Y, I)` equals `0` on all of `[0, 1]` and is `≤ 0`
for every `I ≥ 0`: every `I ∈ [0, 1]` is optimal. -/
theorem am_PV_not_unique {m0 m1 δ : ℝ} (hm : δ * (m0 - m1) = 4) (hm1 : m1 = 0) :
    (∀ I, 0 < I → HasDerivAt am_lamC (if I ≤ 1 then 1 / 4 else 1 / (4 * I ^ 2)) I) ∧
      (∀ I, 0 < I → 0 < (if I ≤ 1 then (1 : ℝ) / 4 else 1 / (4 * I ^ 2))) ∧
      AntitoneOn (fun I : ℝ => if I ≤ 1 then (1 : ℝ) / 4 else 1 / (4 * I ^ 2)) (Ioi 0) ∧
      (∀ I, 0 ≤ I → am_lamC I ∈ Icc (0 : ℝ) (1 / 2)) ∧
      (∀ I ∈ Icc (0 : ℝ) 1, -I + δ * (m1 + am_lamC I * (m0 - m1)) = 0) ∧
      ∀ I, 0 ≤ I → -I + δ * (m1 + am_lamC I * (m0 - m1)) ≤ 0 := by
  subst hm1
  have hpv : ∀ I, -I + δ * (0 + am_lamC I * (m0 - 0)) = -I + 4 * am_lamC I := by
    intro I
    have : δ * (0 + am_lamC I * (m0 - 0)) = am_lamC I * (δ * (m0 - 0)) := by ring
    rw [this, hm]
    ring
  refine ⟨fun I hI => ?_, fun I hI => ?_, ?_, fun I hI => ?_, fun I hI => ?_, fun I hI => ?_⟩
  · -- derivative
    have hlin : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) I := by
      simpa using (hasDerivAt_id' I).div_const 4
    have hhyp : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => 1 / 2 - 1 / (4 * x))
        (1 / (4 * x ^ 2)) x := by
      intro x hx
      have h4 : HasDerivAt (fun x : ℝ => 4 * x) 4 x := by
        convert (hasDerivAt_id' x).const_mul (4 : ℝ) using 1
        ring
      have := (h4.inv (by positivity)).const_sub (1 / 2 : ℝ)
      convert this using 1
      · funext y
        simp [one_div]
      · field_simp
    rcases lt_trichotomy I 1 with h | h | h
    · simp only [h.le, ite_true]
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with x hx
      simp only [am_lamC, (mem_Iio.1 hx).le, ite_true]
    · subst h
      simp only [le_refl, ite_true]
      have hL : HasDerivWithinAt am_lamC (1 / 4) (Iic 1) 1 := by
        refine hlin.hasDerivWithinAt.congr (fun x hx => ?_) ?_
        · simp only [am_lamC, mem_Iic.1 hx, ite_true]
        · simp only [am_lamC, le_refl, ite_true]
      have hR : HasDerivWithinAt am_lamC (1 / 4) (Ici 1) 1 := by
        have h1 := (hhyp 1 one_pos).hasDerivWithinAt (s := Ici 1)
        norm_num at h1
        refine h1.congr (fun x hx => ?_) ?_
        · rcases eq_or_lt_of_le (mem_Ici.1 hx) with h' | h'
          · subst h'
            simp only [am_lamC, le_refl, ite_true]
            norm_num
          · simp only [am_lamC, not_le.2 h', ite_false]
            ring
        · simp only [am_lamC, le_refl, ite_true]
          norm_num
      have := hL.union hR
      rw [Iic_union_Ici] at this
      exact this.hasDerivAt univ_mem
    · simp only [not_le.2 h, ite_false]
      refine (hhyp I hI).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with x hx
      simp only [am_lamC, not_le.2 (mem_Ioi.1 hx), ite_false]
  · split_ifs
    · norm_num
    · positivity
  · intro x hx y hy hxy
    simp only [mem_Ioi] at hx hy
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hxy.trans h1) h2
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul hxy hxy hx.le hy.le]
  · unfold am_lamC
    split_ifs with h
    · constructor <;> linarith
    · have h1 : 1 < I := lt_of_not_ge h
      have : 0 < 1 / (4 * I) := by positivity
      have : 1 / (4 * I) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      constructor <;> linarith
  · rw [hpv]
    simp only [am_lamC, hI.2, ite_true]
    ring
  · rw [hpv]
    unfold am_lamC
    split_ifs with h
    · linarith
    · have h1 : 1 < I := lt_of_not_ge h
      have hI0 : 0 < I := by linarith
      have key : -I + 4 * (1 / 2 - 1 / (4 * I)) = -((I - 1) ^ 2 / I) := by
        field_simp
        ring
      rw [key]
      have : 0 ≤ (I - 1) ^ 2 / I := by positivity
      linarith

/-- The largest project value `π* = sup_{I ≥ 0} PV(I)`. -/
noncomputable def am_piStar (A : AtkEnv n) : ℝ := sSup (am_PV A '' Ici 0)

/-- `PV` is bounded above by `δ Σ |Yᵢ|`. -/
theorem am_PV_bdd (A : AtkEnv n) : BddAbove (am_PV A '' Ici 0) := by
  refine ⟨A.δ * ∑ i, |A.Y i|, ?_⟩
  rintro _ ⟨I, hI, rfl⟩
  unfold am_PV
  have : ∑ i, A.Y i * am_g A I i ≤ ∑ i, |A.Y i| := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hg := am_g_pos A I i
    have hg1 : am_g A I i ≤ 1 := by
      have := am_g_sum A I
      calc am_g A I i ≤ ∑ j, am_g A I j :=
            Finset.single_le_sum (fun j _ => (am_g_pos A I j).le) (Finset.mem_univ i)
        _ = 1 := this
    calc A.Y i * am_g A I i ≤ |A.Y i| * am_g A I i :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hg.le
      _ ≤ |A.Y i| * 1 := mul_le_mul_of_nonneg_left hg1 (abs_nonneg _)
      _ = |A.Y i| := mul_one _
  have := mul_le_mul_of_nonneg_left this A.δ_pos.le
  simp only [mem_Ici] at hI
  linarith

/-- `PV(I) ≤ π*` and `0 ≤ PV(0) ≤ π*`. -/
theorem am_PV_le_piStar (A : AtkEnv n) {I : ℝ} (hI : 0 ≤ I) : am_PV A I ≤ am_piStar A :=
  le_csSup (am_PV_bdd A) ⟨I, hI, rfl⟩

/-- `π* ≥ 0`. -/
theorem am_piStar_nonneg (A : AtkEnv n) : 0 ≤ am_piStar A := by
  refine le_trans ?_ (am_PV_le_piStar A le_rfl)
  unfold am_PV
  have : 0 ≤ ∑ i, A.Y i * am_g A 0 i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (A.Y_nonneg i) (am_g_pos A 0 i).le)
  have := mul_nonneg A.δ_pos.le this
  linarith

/-- The full-insurance value `W(Q) = u((1 − δ)Q + π*)` (LS p. 1117, item 2: "since `c` is
constant, `W(Q) = u[c(Q)]`"). -/
noncomputable def am_W (A : AtkEnv n) (Q : ℝ) : ℝ := A.u ((1 - A.δ) * Q + am_piStar A)

/-- `W` is nondecreasing on `Q ≥ 0`. -/
theorem am_W_mono (A : AtkEnv n) : MonotoneOn (am_W A) (Ici 0) := by
  intro Q hQ Q' hQ' hle
  unfold am_W
  have h1 : 0 < 1 - A.δ := by linarith [A.δ_lt]
  have hp := am_piStar_nonneg A
  simp only [mem_Ici] at hQ hQ'
  exact A.u_strictMono.monotoneOn (by simp only [mem_Ici]; positivity)
    (by simp only [mem_Ici]; positivity) (by nlinarith)

/-- LS, (26.2.10)–(26.2.11), p. 1087: the full-insurance Bellman inequality. For any investment
`I ≥ 0`, consumption `c ≥ 0` and Arrow-security issues `d(Y')` with `Y' − d(Y') ≥ 0` satisfying
the budget `c + I ≤ Q + Σ q(Y', I)d(Y')`, `(1 − δ)u(c) + δ Σ W(Y' − d(Y'))g(Y', I) ≤ W(Q)`. -/
theorem am_W_bellman (A : AtkEnv n) {Q I c : ℝ} {d : Fin n → ℝ} (hI : 0 ≤ I) (hc : 0 ≤ c)
    (hd : ∀ i, d i ≤ A.Y i) (hbud : c + I ≤ Q + ∑ i, A.δ * am_g A I i * d i) :
    (1 - A.δ) * A.u c + A.δ * ∑ i, am_W A (A.Y i - d i) * am_g A I i ≤ am_W A Q := by
  have h1 : 0 < 1 - A.δ := by linarith [A.δ_lt]
  have hp := am_piStar_nonneg A
  set x : Fin n → ℝ := fun i => (1 - A.δ) * (A.Y i - d i) + am_piStar A with hx
  have hxs : ∀ i, x i ∈ Ici (0 : ℝ) := by
    intro i
    simp only [hx, mem_Ici]
    have := hd i
    have : 0 ≤ A.Y i - d i := by linarith
    positivity
  -- Jensen over the output states
  have hJ := A.u_concave.le_map_sum (t := Finset.univ) (w := am_g A I) (p := x)
    (fun i _ => (am_g_pos A I i).le) (am_g_sum A I) (fun i _ => hxs i)
  simp only [smul_eq_mul] at hJ
  set xbar := ∑ i, am_g A I i * x i with hxbar
  have hxbar0 : 0 ≤ xbar :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (am_g_pos A I i).le (hxs i))
  -- Jensen over today and tomorrow
  have hJ2 := A.u_concave.2 (mem_Ici.2 hc) (mem_Ici.2 hxbar0) h1.le A.δ_pos.le
    (by ring : (1 - A.δ) + A.δ = 1)
  simp only [smul_eq_mul] at hJ2
  have hsum : ∑ i, am_W A (A.Y i - d i) * am_g A I i = ∑ i, am_g A I i * A.u (x i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold am_W
    ring
  rw [hsum]
  have step1 : (1 - A.δ) * A.u c + A.δ * ∑ i, am_g A I i * A.u (x i) ≤
      (1 - A.δ) * A.u c + A.δ * A.u xbar := by
    have := mul_le_mul_of_nonneg_left hJ A.δ_pos.le
    linarith
  refine step1.trans (hJ2.trans ?_)
  -- the aggregate is at most `(1 − δ)Q + π*`
  have hagg : (1 - A.δ) * c + A.δ * xbar ≤ (1 - A.δ) * Q + am_piStar A := by
    have hxb : xbar = (1 - A.δ) * (∑ i, am_g A I i * A.Y i - ∑ i, am_g A I i * d i) +
        am_piStar A := by
      rw [hxbar]
      simp only [hx]
      have : ∀ i, am_g A I i * ((1 - A.δ) * (A.Y i - d i) + am_piStar A) =
          (1 - A.δ) * (am_g A I i * A.Y i - am_g A I i * d i) + am_g A I i * am_piStar A := by
        intro i
        ring
      simp only [this]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, am_g_sum, one_mul,
        Finset.sum_sub_distrib]
    have hbud' : c ≤ Q - I + A.δ * ∑ i, am_g A I i * d i := by
      have : ∑ i, A.δ * am_g A I i * d i = A.δ * ∑ i, am_g A I i * d i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      linarith
    have hPV := am_PV_le_piStar A hI
    have hPVe : am_PV A I = -I + A.δ * ∑ i, am_g A I i * A.Y i := by
      unfold am_PV
      congr 2
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [hxb]
    nlinarith [mul_le_mul_of_nonneg_left hbud' h1.le, A.δ_pos]
  have hpos : 0 ≤ (1 - A.δ) * c + A.δ * xbar := by
    have := A.δ_pos
    positivity
  have hQ : 0 ≤ (1 - A.δ) * Q + am_piStar A := le_trans hpos hagg
  exact A.u_strictMono.monotoneOn (mem_Ici.2 hpos) (mem_Ici.2 hQ) hagg

/-- LS, (26.2.13), p. 1088: if `I*` maximises the project value, the constant-consumption plan
`c = (1 − δ)Q + PV(I*)`, `d(Y') = Y' − Q` satisfies the budget (26.2.13a) with equality, keeps the
state `Q' = Q` and consumption `c' = c`, borrows the constant `Σ q d = δ(E[Y'] − Q)`, and attains
`W(Q)`. -/
theorem eq_26_2_13 (A : AtkEnv n) {Q Is : ℝ} (hIs : 0 ≤ Is)
    (hmax : ∀ J, 0 ≤ J → am_PV A J ≤ am_PV A Is) :
    (1 - A.δ) * Q + am_PV A Is + Is = Q + ∑ i, A.δ * am_g A Is i * (A.Y i - Q) ∧
      (∀ i, A.Y i - (A.Y i - Q) = Q) ∧
      ∑ i, A.δ * am_g A Is i * (A.Y i - Q) = A.δ * (∑ i, A.Y i * am_g A Is i - Q) ∧
      (1 - A.δ) * A.u ((1 - A.δ) * Q + am_PV A Is) +
          A.δ * ∑ i, am_W A (A.Y i - (A.Y i - Q)) * am_g A Is i = am_W A Q := by
  have hps : am_piStar A = am_PV A Is :=
    IsGreatest.csSup_eq ⟨⟨Is, hIs, rfl⟩, by rintro _ ⟨J, hJ, rfl⟩; exact hmax J hJ⟩
  have hsum : ∑ i, A.δ * am_g A Is i * (A.Y i - Q) = A.δ * (∑ i, A.Y i * am_g A Is i - Q) := by
    have : ∑ i, A.δ * am_g A Is i * (A.Y i - Q) =
        A.δ * ∑ i, A.Y i * am_g A Is i - A.δ * Q * ∑ i, am_g A Is i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [this, am_g_sum]
    ring
  refine ⟨?_, fun i => by ring, hsum, ?_⟩
  · rw [hsum]
    unfold am_PV
    ring
  · have : ∀ i, am_W A (A.Y i - (A.Y i - Q)) = am_W A Q := fun i => by
      rw [show A.Y i - (A.Y i - Q) = Q by ring]
    simp only [this]
    rw [← Finset.mul_sum, am_g_sum, mul_one]
    unfold am_W
    rw [hps]
    ring

/-- LS, p. 1088 (Benveniste–Scheinkman): `W'(Q) = (1 − δ)u'(c(Q))` with
`c(Q) = (1 − δ)Q + π*`; so the first-order condition `−W'(Y' − d(Y')) + (1 − δ)u'(c) = 0` gives
`u'(c') = u'(c)`. -/
theorem am_W_deriv (A : AtkEnv n) {Q u' : ℝ}
    (hu : HasDerivAt A.u u' ((1 - A.δ) * Q + am_piStar A)) :
    HasDerivAt (am_W A) ((1 - A.δ) * u') Q := by
  have h : HasDerivAt (fun x => (1 - A.δ) * x + am_piStar A) (1 - A.δ) Q := by
    simpa using ((hasDerivAt_id' Q).const_mul (1 - A.δ)).add_const (am_piStar A)
  have e : am_W A = A.u ∘ (fun x => (1 - A.δ) * x + am_piStar A) := rfl
  rw [e]
  exact (hu.comp Q h).congr_deriv (by ring)

/-- The vector of autarky values lies below `W` at the output levels. -/
theorem am_kstar_le_W (A : AtkEnv n) [NeZero n] (j : Fin n) : am_kstar A j ≤ am_W A (A.Y j) := by
  set k := am_kstar A
  set w : Fin n → ℝ := fun i => am_W A (A.Y i)
  obtain ⟨j0, _, hj0⟩ := Finset.exists_max_image Finset.univ (fun i => k i - w i)
    Finset.univ_nonempty
  set m := k j0 - w j0
  have hkm : ∀ i, k i ≤ w i + m := fun i => by linarith [hj0 i (Finset.mem_univ i)]
  -- `k = Φ(k) ≤ w + δm`
  have hfix : ∀ i, k i = am_Phi A k i := fun i =>
    (congrFun (ContractingWith.fixedPoint_isFixedPt (f := am_Phi A) (am_Phi_contracting A)) i).symm
  have hle : ∀ i, am_Phi A k i ≤ w i + A.δ * m := by
    intro i
    obtain ⟨I, hI, hs, _⟩ := am_sSup_attained (A.Y_nonneg i) (am_aobj_cont A k (A.Y i))
    unfold am_Phi
    rw [hs]
    unfold am_aobj
    have hsk : ∑ l, k l * am_g A I l ≤ ∑ l, w l * am_g A I l + m := by
      have : ∑ l, k l * am_g A I l ≤ ∑ l, (w l + m) * am_g A I l :=
        Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_right (hkm l) (am_g_pos A I l).le)
      have h2 : ∑ l, (w l + m) * am_g A I l = ∑ l, w l * am_g A I l + m := by
        rw [show (fun l => (w l + m) * am_g A I l) = fun l => w l * am_g A I l + m * am_g A I l
          from funext fun l => by ring, Finset.sum_add_distrib, ← Finset.mul_sum, am_g_sum,
          mul_one]
      linarith
    have hb := am_W_bellman A (Q := A.Y i) (I := I) (c := A.Y i - I) (d := fun _ => 0) hI.1
      (by linarith [hI.2]) (fun l => A.Y_nonneg l) (by simp)
    simp only [sub_zero] at hb
    have := mul_le_mul_of_nonneg_left hsk A.δ_pos.le
    linarith
  have hm : m ≤ A.δ * m := by
    have := hle j0
    rw [← hfix j0] at this
    linarith
  have hm0 : m ≤ 0 := by nlinarith [A.δ_lt, A.δ_pos]
  linarith [hkm j]

/-- LS, p. 1088: the autarky value lies below the full-insurance value, `U(Q) ≤ W(Q)`. -/
theorem am_U_le_W (A : AtkEnv n) [NeZero n] {Q : ℝ} (hQ : 0 ≤ Q) : am_U A Q ≤ am_W A Q := by
  obtain ⟨I, hI, hval, _⟩ := eq_26_2_5 A hQ
  rw [hval]
  have hb := am_W_bellman A (Q := Q) (I := I) (c := Q - I) (d := fun _ => 0) hI.1
    (by linarith [hI.2]) (fun l => A.Y_nonneg l) (by simp)
  simp only [sub_zero] at hb
  have hs : ∑ i, am_U A (A.Y i) * am_g A I i ≤ ∑ i, am_W A (A.Y i) * am_g A I i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      (by rw [am_U_Y]; exact am_kstar_le_W A i) (am_g_pos A I i).le)
  have := mul_le_mul_of_nonneg_left hs A.δ_pos.le
  linarith

/-- A concrete Atkeson environment: two outputs `Y = (1, 2)`, `g₀ = (1/3, 2/3)`,
`g₁ = (2/3, 1/3)`, `λ(I) = min{max{I, 0}, 1}/2`, `u(c) = 1 + √c`, `δ = 9/10`, `M = 1`. -/
noncomputable def am_toyEnv : AtkEnv 2 where
  Y := ![1, 2]
  g0 := ![1 / 3, 2 / 3]
  g1 := ![2 / 3, 1 / 3]
  lam := fun I => min (max I 0) 1 / 2
  u := fun c => 1 + Real.sqrt c
  δ := 9 / 10
  M := 1
  δ_pos := by norm_num
  δ_lt := by norm_num
  M_pos := by norm_num
  Y_nonneg := fun i => by fin_cases i <;> norm_num
  Y_strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  g0_pos := fun i => by fin_cases i <;> norm_num
  g1_pos := fun i => by fin_cases i <;> norm_num
  g0_sum := by
    rw [Fin.sum_univ_two]
    norm_num
  g1_sum := by
    rw [Fin.sum_univ_two]
    norm_num
  mlrp := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    all_goals norm_num
  lam_mem := fun I => by
    constructor
    · have : 0 ≤ min (max I 0) 1 := le_min (le_max_right _ _) zero_le_one
      positivity
    · have : min (max I 0) 1 ≤ 1 := min_le_right _ _
      linarith
  lam_cont := by fun_prop
  lam_mono := fun a b hab => by
    have : min (max a 0) 1 ≤ min (max b 0) 1 := min_le_min_right _ (max_le_max_right _ hab)
    linarith
  lam_concave := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [mem_Ici] at hx hy
    simp only [smul_eq_mul]
    have hxy : 0 ≤ a * x + b * y := by positivity
    rw [max_eq_left hx, max_eq_left hy, max_eq_left hxy]
    have h1 : a * min x 1 + b * min y 1 ≤ a * x + b * y :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
    have h2 : a * min x 1 + b * min y 1 ≤ 1 := by
      have := add_le_add (mul_le_mul_of_nonneg_left (min_le_right x 1) ha)
        (mul_le_mul_of_nonneg_left (min_le_right y 1) hb)
      linarith
    have := le_min h1 h2
    linarith
  u_cont := (continuous_const.add Real.continuous_sqrt).continuousOn
  u_strictMono := fun a ha b _ hab => add_lt_add_right (Real.sqrt_lt_sqrt ha hab) 1
  u_concave := (concaveOn_const 1 (convex_Ici 0)).add Real.strictConcaveOn_sqrt.concaveOn

end LS.InternationalTrade
