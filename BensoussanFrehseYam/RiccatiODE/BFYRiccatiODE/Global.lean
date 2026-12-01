/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYRiccatiODE.Verification

/-!
# Global existence of the symmetric Riccati solution

Tool project beyond the text of Bensoussan, Frehse and Yam, *Mean Field Games and Mean Field
Type Control Theory* (2013). The book states after (6.9), p. 46, that "this Riccati equation
has a unique positive symmetric solution" and uses the same equation in (6.29), (6.36) and
(8.71). This module proves it on `[0, T]` for `Q ⪰ 0`, `Q_T ⪰ 0`, `R ≻ 0`.

* The a priori bound (`ric_apriori`): any solution on `[s, T]` (`0 ≤ s`) is positive
  semidefinite (`ric_posSemidef`) and `xᵀP(t)x ≤ 2 · cost of the zero control from (t, x)`
  (`ric_value_le_cost`); the zero-control trajectory grows at most like `e^{#ι ‖A‖ t}`
  (Grönwall, `ric_zero_control_norm`), so every entry of `P(t)` is bounded by
  `ric_bound A Q QT T = #ι² (T ‖Q‖ + ‖Q_T‖) e^{2 #ι ‖A‖ T}` (`ric_entry_bound`).
* Global existence (`ric_global_exists`): the clamped field at radius `ric_bound + 1` is
  globally Lipschitz; its backward solution on `[0, T]` cannot leave the ball, since on the
  last interval where it stays within the clamp radius it solves the Riccati equation and the
  a priori bound applies.
* Existence, uniqueness, symmetry, positivity and the bound together (`ric_exists_unique`), and
  the book's instances (6.9)/(6.29) (`ric_eq_6_9`), (6.36) under (6.35) (`ric_eq_6_36`), and
  (8.71) (`ric_eq_8_71`).

Departure: "positive" in the book must be read as positive *semidefinite*: with `Q = 0` and
`Q_T = 0` (allowed in (8.71)) the solution is `P ≡ 0` (`ric_zero_solution`). Without the sign
conditions the solution can blow up (see `BFYRiccatiODE.Scalar`).
-/

namespace BFY.RiccatiODE

open Set Matrix MeasureTheory intervalIntegral

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The quadratic form at `a e_i + b e_j`. -/
theorem ric_quad_single [DecidableEq ι] (P : Matrix ι ι ℝ) (i j : ι) (a b : ℝ) :
    (Pi.single i a + Pi.single j b) ⬝ᵥ (P *ᵥ (Pi.single i a + Pi.single j b)) =
      a * a * P i i + a * b * P i j + b * a * P j i + b * b * P j j := by
  simp only [mulVec_add, dotProduct_add, add_dotProduct, single_dotProduct, mulVec_single]
  simp
  ring

/-- `‖a e_i + b e_j‖ ≤ 1` for `i ≠ j` and `|a|, |b| ≤ 1`. -/
theorem ric_norm_single_add_le [DecidableEq ι] {i j : ι} (hij : i ≠ j) {a b : ℝ} (ha : |a| ≤ 1)
    (hb : |b| ≤ 1) : ‖(Pi.single i a + Pi.single j b : ι → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
  rw [Real.norm_eq_abs, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · exact absurd (h1.symm.trans h2) hij
  · simpa using ha
  · simpa using hb
  · simp

/-- **Entry bound from the quadratic form.** If `P` is symmetric, `xᵀPx ≥ 0`, and
`xᵀPx ≤ C` for `‖x‖ ≤ 1`, then every entry of `P` is at most `C` in absolute value. -/
theorem ric_entry_bound {P : Matrix ι ι ℝ} (hsym : Pᵀ = P) (hpsd : ∀ x, 0 ≤ x ⬝ᵥ (P *ᵥ x))
    {C : ℝ} (hC : 0 ≤ C) (hub : ∀ x : ι → ℝ, ‖x‖ ≤ 1 → x ⬝ᵥ (P *ᵥ x) ≤ C) :
    ‖ric_vec P‖ ≤ C := by
  classical
  have hdiag : ∀ k, 0 ≤ P k k ∧ P k k ≤ C := fun k => by
    have hq : (Pi.single k 1 : ι → ℝ) ⬝ᵥ (P *ᵥ Pi.single k 1) = P k k := by simp
    have hn : ‖(Pi.single k 1 : ι → ℝ)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_
      rw [Real.norm_eq_abs, Pi.single_apply]
      split_ifs <;> simp
    exact ⟨hq ▸ hpsd _, hq ▸ hub _ hn⟩
  refine (pi_norm_le_iff_of_nonneg hC).2 fun p => ?_
  rw [Real.norm_eq_abs]
  change |P p.1 p.2| ≤ C
  obtain ⟨i, j⟩ := p
  by_cases hij : i = j
  · subst hij
    rw [abs_of_nonneg (hdiag i).1]
    exact (hdiag i).2
  have hji : P j i = P i j := by
    have := congrFun (congrFun hsym i) j
    rwa [transpose_apply] at this
  have h1 := hub _ (ric_norm_single_add_le hij (a := 1) (b := 1) (by simp) (by simp))
  have h2 := hub _ (ric_norm_single_add_le hij (a := 1) (b := -1) (by simp) (by simp))
  rw [ric_quad_single, hji] at h1 h2
  have hi := (hdiag i).1
  have hj := (hdiag j).1
  rw [abs_le]
  constructor <;> nlinarith

/-- The constant of the a priori bound: `#ι² (T ‖Q‖ + ‖Q_T‖) e^{2 #ι ‖A‖ T}`. -/
noncomputable def ric_bound (A Q QT : Matrix ι ι ℝ) (T : ℝ) : ℝ :=
  (Fintype.card ι : ℝ) ^ 2 * (T * ‖ric_vec Q‖ + ‖ric_vec QT‖) *
    Real.exp (2 * ((Fintype.card ι : ℝ) * ‖ric_vec A‖) * T)

/-- The a priori bound constant is nonnegative. -/
theorem ric_bound_nonneg (A Q QT : Matrix ι ι ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ ric_bound A Q QT T := by
  unfold ric_bound
  positivity

/-- The quadratic form bound `|xᵀMx| ≤ #ι² ‖M‖ ‖x‖²`. -/
theorem ric_abs_quad_le (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ (Fintype.card ι : ℝ) ^ 2 * ‖ric_vec M‖ * (‖x‖ * ‖x‖) := by
  refine (ric_abs_dot_le _ _).trans ?_
  have := ric_norm_mulVec_le M x
  have hx := norm_nonneg x
  calc (Fintype.card ι : ℝ) * ‖x‖ * ‖M *ᵥ x‖
      ≤ (Fintype.card ι : ℝ) * ‖x‖ * ((Fintype.card ι : ℝ) * ‖ric_vec M‖ * ‖x‖) := by gcongr
    _ = _ := by ring

/-- The terminal matrix satisfies the a priori bound. -/
theorem ric_norm_QT_le (A Q : Matrix ι ι ℝ) {QT : Matrix ι ι ℝ} (hQT : QT.PosSemidef)
    {T : ℝ} (hT : 0 ≤ T) : ‖ric_vec QT‖ ≤ ric_bound A Q QT T := by
  refine ric_entry_bound (ric_transpose_of_isHermitian hQT.isHermitian)
    (fun x => by simpa using hQT.dotProduct_mulVec_nonneg x) (ric_bound_nonneg A Q QT hT)
    fun x hx => ?_
  refine (le_abs_self _).trans ((ric_abs_quad_le QT x).trans ?_)
  have hx1 : ‖x‖ * ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
  have he : 1 ≤ Real.exp (2 * ((Fintype.card ι : ℝ) * ‖ric_vec A‖) * T) :=
    Real.one_le_exp (by positivity)
  unfold ric_bound
  have hQn := norm_nonneg (ric_vec Q)
  have hQTn := norm_nonneg (ric_vec QT)
  calc (Fintype.card ι : ℝ) ^ 2 * ‖ric_vec QT‖ * (‖x‖ * ‖x‖)
      ≤ (Fintype.card ι : ℝ) ^ 2 * (T * ‖ric_vec Q‖ + ‖ric_vec QT‖) * 1 := by
        gcongr
        nlinarith
    _ ≤ _ := by gcongr

/-- **Grönwall for the uncontrolled flow**: `ẏ = A y` gives `‖y(τ)‖ ≤ ‖y(t)‖ e^{#ι‖A‖(τ-t)}`. -/
theorem ric_zero_control_norm {A : Matrix ι ι ℝ} {t T : ℝ} {y : ℝ → ι → ℝ}
    (hy : ∀ τ ∈ Icc t T, HasDerivWithinAt y (A *ᵥ y τ) (Icc t T) τ) :
    ∀ τ ∈ Icc t T,
      ‖y τ‖ ≤ ‖y t‖ * Real.exp ((Fintype.card ι : ℝ) * ‖ric_vec A‖ * (τ - t)) := by
  have hc : ContinuousOn y (Icc t T) := fun τ hτ => (hy τ hτ).continuousWithinAt
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (K := (Fintype.card ι : ℝ) * ‖ric_vec A‖) (ε := 0) (δ := ‖y t‖) hc
    (fun τ hτ => (hy τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨hτ.1, hτ.2⟩)) le_rfl
    (fun τ _ => by rw [add_zero]; exact ric_norm_mulVec_le A (y τ))
  intro τ hτ
  have := h τ hτ
  rwa [gronwallBound_ε0] at this

/-- **A priori bound.** If `Q, Q_T ⪰ 0`, `R ≻ 0` and `P` solves the symmetric Riccati
equation on `[s, T]` with `0 ≤ s` and `P(T) = Q_T`, then for `t ∈ [s, T]`, `P(t) ⪰ 0` and
every entry of `P(t)` is bounded by `ric_bound A Q QT T`. -/
theorem ric_apriori {A Q QT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Q.PosSemidef) (hQT : QT.PosSemidef) (hR : R.PosDef) {s T : ℝ} (hs : 0 ≤ s)
    {P : ℝ → Matrix ι ι ℝ} (hP : ric_IsSol A A (B * R⁻¹ * Bᵀ) Q s T P) (hPT : P T = QT) :
    ∀ t ∈ Icc s T, (P t).PosSemidef ∧ ‖ric_vec (P t)‖ ≤ ric_bound A Q QT T := by
  intro t ht
  have hpsd := ric_posSemidef hQ hQT hR hP hPT t ht
  refine ⟨hpsd, ?_⟩
  have hT : 0 ≤ T := hs.trans (ht.1.trans ht.2)
  have hQs : Qᵀ = Q := ric_transpose_of_isHermitian hQ.isHermitian
  have hQTs : QTᵀ = QT := ric_transpose_of_isHermitian hQT.isHermitian
  refine ric_entry_bound (ric_transpose_of_isHermitian hpsd.isHermitian)
    (fun x => by simpa using hpsd.dotProduct_mulVec_nonneg x) (ric_bound_nonneg A Q QT hT)
    fun x hx => ?_
  -- the zero control from `(t, x)`
  obtain ⟨y, hy0, hy⟩ := ric_linear_exists (M := fun _ => A) (f := fun _ => 0) ht.2
    continuousOn_const continuousOn_const x
  have hy' : ∀ τ ∈ Icc t T, HasDerivWithinAt y
      (A *ᵥ y τ + B *ᵥ (fun _ => (0 : κ → ℝ)) τ + (fun _ => (0 : ι → ℝ)) τ) (Icc t T) τ :=
    fun τ hτ => by simpa using hy τ hτ
  have hyA : ∀ τ ∈ Icc t T, HasDerivWithinAt y (A *ᵥ y τ) (Icc t T) τ :=
    fun τ hτ => by simpa using hy τ hτ
  obtain ⟨hr, hs'⟩ := ric_companion_zero (A := A) (B := B) (R := R) (P := P) (t₀ := t) (T := T)
  have hle := ric_value_le_cost hQs hQTs hR ht.2 (hP.mono ht.1) hPT hr rfl hs' rfl hy'
    continuousOn_const continuousOn_const continuousOn_const
  rw [hy0] at hle
  simp only [dotProduct_zero, add_zero] at hle
  -- bound the cost of the zero control
  set c : ℝ := (Fintype.card ι : ℝ)
  set K : ℝ := c * ‖ric_vec A‖
  have hK : 0 ≤ K := by positivity
  set E : ℝ := Real.exp (K * T)
  have hE2 : E * E = Real.exp (2 * K * T) := by
    rw [← Real.exp_add]
    ring_nf
  have hyb : ∀ τ ∈ Icc t T, ‖y τ‖ ≤ E := fun τ hτ => by
    refine (ric_zero_control_norm hyA τ hτ).trans ?_
    rw [hy0]
    calc ‖x‖ * Real.exp (K * (τ - t)) ≤ 1 * Real.exp (K * T) := by
          gcongr
          linarith [hτ.2, hs.trans ht.1]
      _ = E := one_mul _
  have hquad : ∀ (M : Matrix ι ι ℝ), ∀ τ ∈ Icc t T,
      y τ ⬝ᵥ (M *ᵥ y τ) ≤ c ^ 2 * ‖ric_vec M‖ * (E * E) := fun M τ hτ => by
    refine (le_abs_self _).trans ((ric_abs_quad_le M (y τ)).trans ?_)
    have h := hyb τ hτ
    have hn := norm_nonneg (y τ)
    gcongr
  have hint : ∫ τ in t..T, (1 / 2 : ℝ) * (y τ ⬝ᵥ (Q *ᵥ y τ)) ≤
      (1 / 2 : ℝ) * (c ^ 2 * ‖ric_vec Q‖ * (E * E)) * T := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (a := t) (b := T)
      (C := (1 / 2 : ℝ) * (c ^ 2 * ‖ric_vec Q‖ * (E * E))) fun τ hτ => ?_).trans ?_
    · rw [uIoc_of_le ht.2] at hτ
      have hτ' : τ ∈ Icc t T := Ioc_subset_Icc_self hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      gcongr
      exact (ric_abs_quad_le Q (y τ)).trans (by
        have h := hyb τ hτ'
        have hn := norm_nonneg (y τ)
        gcongr)
    · rw [abs_of_nonneg (sub_nonneg.2 ht.2)]
      have : 0 ≤ (1 / 2 : ℝ) * (c ^ 2 * ‖ric_vec Q‖ * (E * E)) := by positivity
      nlinarith [hs.trans ht.1]
  have hterm := hquad QT T ⟨ht.2, le_rfl⟩
  unfold ric_cost at hle
  simp only [zero_dotProduct, add_zero, mul_zero] at hle
  unfold ric_bound
  rw [← hE2]
  nlinarith

/-- **Global existence on `[0, T]`** (the main theorem). If `Q ⪰ 0`, `Q_T ⪰ 0`, `R ≻ 0` and
`0 ≤ T`, the symmetric Riccati equation `dP/dt + PA + AᵀP - P B R⁻¹ Bᵀ P + Q = 0`,
`P(T) = Q_T`, has a solution on `[0, T]`. -/
theorem ric_global_exists {A Q QT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Q.PosSemidef) (hQT : QT.PosSemidef) (hR : R.PosDef) {T : ℝ} (hT : 0 ≤ T) :
    ∃ P : ℝ → Matrix ι ι ℝ, P T = QT ∧ ric_IsSol A A (B * R⁻¹ * Bᵀ) Q 0 T P := by
  set N := B * R⁻¹ * Bᵀ
  set C := ric_bound A Q QT T
  have hC : 0 ≤ C := ric_bound_nonneg A Q QT hT
  set ρ : ℝ := C + 1
  have hρ : 0 ≤ ρ := by positivity
  set G : ℝ → (ι × ι → ℝ) → (ι × ι → ℝ) :=
    fun _ w => ric_vfield A A N Q (BFY.FiniteStateMFG.fsm_clamp ρ w) with hG
  obtain ⟨α, hαT, hα⟩ := BFY.FiniteStateMFG.fsm_ode_exists_backward hT (F := G)
    (fun _ => continuousOn_const) (fun _ _ => ric_vfield_clamp_lipschitz A A N Q hρ) (ric_vec QT)
  set Pα : ℝ → Matrix ι ι ℝ := fun τ => Matrix.of fun i j => α τ (i, j) with hPα
  have hPαT : Pα T = QT := by
    ext i j
    simp [hPα, hαT, ric_vec]
  have hsolve : ∀ a ∈ Icc 0 T, (∀ τ ∈ Icc a T, ‖α τ‖ ≤ ρ) → ric_IsSol A A N Q a T Pα :=
    fun a ha hb t ht => by
      have h := (hα t ⟨ha.1.trans ht.1, ht.2⟩).mono (Icc_subset_Icc ha.1 le_rfl)
      rw [show G t (α t) = ric_vfield A A N Q (α t) by
        simp only [hG, BFY.FiniteStateMFG.fsm_clamp_eq (hb t ht)]] at h
      exact h
  have hbound : ∀ a ∈ Icc 0 T, (∀ τ ∈ Icc a T, ‖α τ‖ ≤ ρ) → ∀ τ ∈ Icc a T, ‖α τ‖ ≤ C :=
    fun a ha hb τ hτ => (ric_apriori hQ hQT hR ha.1 (hsolve a ha hb) hPαT τ hτ).2
  have hc : ContinuousOn α (Icc 0 T) := hα.continuousOn
  have hαTC : ‖α T‖ ≤ C := by
    rw [hαT]
    exact ric_norm_QT_le A Q hQT hT
  have hall : ∀ τ ∈ Icc 0 T, ‖α τ‖ ≤ C := by
    by_contra hcon
    simp only [not_forall, not_le] at hcon
    obtain ⟨τ1, hτ1, hτ1C⟩ := hcon
    set ε := min (‖α τ1‖ - C) (1 / 2)
    have hε : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε2 : ε ≤ 1 / 2 := min_le_right _ _
    set S := Icc 0 T ∩ {τ | C + ε ≤ ‖α τ‖}
    have hSc : IsClosed S :=
      hc.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hτ1S : τ1 ∈ S := ⟨hτ1, by
      change C + ε ≤ ‖α τ1‖
      linarith [min_le_left (‖α τ1‖ - C) (1 / 2)]⟩
    have hSbdd : BddAbove S := ⟨T, fun x hx => hx.1.2⟩
    set a := sSup S
    have haS : a ∈ S := hSc.csSup_mem ⟨τ1, hτ1S⟩ hSbdd
    have haC : C + ε ≤ ‖α a‖ := haS.2
    have habove : ∀ τ ∈ Ioc a T, ‖α τ‖ < C + ε := fun τ hτ => by
      by_contra h
      rw [not_lt] at h
      have : τ ≤ a := le_csSup hSbdd ⟨⟨haS.1.1.trans hτ.1.le, hτ.2⟩, h⟩
      linarith [hτ.1]
    have haT : a < T := lt_of_le_of_ne haS.1.2 fun h => by
      rw [h] at haC
      linarith
    obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (hc a haS.1) (1 / 2) (by norm_num)
    set τ' := min (a + δ / 2) T
    have hτ'1 : a < τ' := lt_min (by linarith) haT
    have hτ'2 : τ' ≤ T := min_le_right _ _
    have hτ'a : dist τ' a < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left (a + δ / 2) T]
    have h1 := hδb ⟨haS.1.1.trans hτ'1.le, hτ'2⟩ hτ'a
    have h2 := habove τ' ⟨hτ'1, hτ'2⟩
    have hαa : ‖α a‖ ≤ ρ := by
      have h3 := norm_le_norm_sub_add (α a) (α τ')
      rw [← dist_eq_norm, dist_comm] at h3
      linarith
    have hb : ∀ τ ∈ Icc a T, ‖α τ‖ ≤ ρ := fun τ hτ => by
      rcases eq_or_lt_of_le hτ.1 with h | h
      · rw [← h]
        exact hαa
      · linarith [habove τ ⟨h, hτ.2⟩]
    have := hbound a haS.1 hb a ⟨le_rfl, haT.le⟩
    linarith
  exact ⟨Pα, hPαT, hsolve 0 ⟨le_rfl, hT⟩ fun τ hτ => (hall τ hτ).trans (by linarith)⟩

/-- BFY, p. 46 after (6.9) [level (a)]: **existence, uniqueness, symmetry, positivity and the
bound.** For `Q ⪰ 0`, `Q_T ⪰ 0`,
`R ≻ 0`, `0 ≤ T`, the symmetric Riccati equation with `P(T) = Q_T` has a solution on `[0, T]`;
it is symmetric, positive semidefinite and bounded by `ric_bound A Q QT T`, and every solution
on `[0, T]` with the same terminal value coincides with it. -/
theorem ric_exists_unique {A Q QT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Q.PosSemidef) (hQT : QT.PosSemidef) (hR : R.PosDef) {T : ℝ} (hT : 0 ≤ T) :
    ∃ P : ℝ → Matrix ι ι ℝ, P T = QT ∧ ric_IsSol A A (B * R⁻¹ * Bᵀ) Q 0 T P ∧
      (∀ t ∈ Icc 0 T, (P t)ᵀ = P t ∧ (P t).PosSemidef ∧ ‖ric_vec (P t)‖ ≤ ric_bound A Q QT T) ∧
      ∀ P' : ℝ → Matrix ι ι ℝ, P' T = QT → ric_IsSol A A (B * R⁻¹ * Bᵀ) Q 0 T P' →
        ∀ t ∈ Icc 0 T, P' t = P t := by
  obtain ⟨P, hPT, hP⟩ := ric_global_exists (A := A) (B := B) hQ hQT hR hT
  refine ⟨P, hPT, hP, fun t ht => ⟨?_, ric_apriori hQ hQT hR le_rfl hP hPT t ht⟩,
    fun P' hP'T hP' => ric_unique hP' hP (by rw [hP'T, hPT])⟩
  exact ric_symm (ric_N_symm (ric_transpose_of_isHermitian hR.isHermitian))
    (ric_transpose_of_isHermitian hQ.isHermitian) (ric_transpose_of_isHermitian hQT.isHermitian)
    hP hPT t ht

/-- BFY, (6.9), p. 46, and (6.29), p. 49 [level (a)]: the Riccati equation
`dP/dt + PA + AᵀP - P B R⁻¹ Bᵀ P + Q + Q̄ = 0`, `P(T) = Q_T + Q̄_T`, "has a unique positive
symmetric solution" on `[0, T]` — proved for `Q + Q̄ ⪰ 0`, `Q_T + Q̄_T ⪰ 0`, `R ≻ 0`, with
"positive" meaning positive semidefinite (`ric_zero_solution`). -/
theorem ric_eq_6_9 {A Q Qbar QT QbarT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : (Q + Qbar).PosSemidef) (hQT : (QT + QbarT).PosSemidef) (hR : R.PosDef) {T : ℝ}
    (hT : 0 ≤ T) :
    ∃ P : ℝ → Matrix ι ι ℝ, P T = QT + QbarT ∧ ric_IsSol A A (B * R⁻¹ * Bᵀ) (Q + Qbar) 0 T P ∧
      (∀ t ∈ Icc 0 T, (P t)ᵀ = P t ∧ (P t).PosSemidef) ∧
      ∀ P' : ℝ → Matrix ι ι ℝ, P' T = QT + QbarT →
        ric_IsSol A A (B * R⁻¹ * Bᵀ) (Q + Qbar) 0 T P' → ∀ t ∈ Icc 0 T, P' t = P t := by
  obtain ⟨P, hPT, hP, hb, hu⟩ := ric_exists_unique (A := A) (B := B) hQ hQT hR hT
  exact ⟨P, hPT, hP, fun t ht => ⟨(hb t ht).1, (hb t ht).2.1⟩, hu⟩

/-- BFY, (6.36), p. 51 [level (a)]: under (6.35), `Q + (I - S)ᵀQ̄(I - S) ⪰ 0` and
`Q_T + (I - S_T)ᵀQ̄_T(I - S_T) ⪰ 0`, with `R ≻ 0`, the symmetric Riccati equation
`dΣ/dt + Σ(A + Ā) + (A + Ā)ᵀΣ - Σ B R⁻¹ Bᵀ Σ + Q + (I - S)ᵀQ̄(I - S) = 0`,
`Σ(T) = Q_T + (I - S_T)ᵀQ̄_T(I - S_T)`, has a unique solution on `[0, T]`, symmetric and
positive semidefinite. -/
theorem ric_eq_6_36 [DecidableEq ι] {A Abar Q Qbar S QT QbarT ST : Matrix ι ι ℝ}
    {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (h635 : (Q + (1 - S)ᵀ * Qbar * (1 - S)).PosSemidef)
    (h635T : (QT + (1 - ST)ᵀ * QbarT * (1 - ST)).PosSemidef) (hR : R.PosDef) {T : ℝ}
    (hT : 0 ≤ T) :
    ∃ Sig : ℝ → Matrix ι ι ℝ, Sig T = QT + (1 - ST)ᵀ * QbarT * (1 - ST) ∧
      ric_IsSol (A + Abar) (A + Abar) (B * R⁻¹ * Bᵀ) (Q + (1 - S)ᵀ * Qbar * (1 - S)) 0 T Sig ∧
      (∀ t ∈ Icc 0 T, (Sig t)ᵀ = Sig t ∧ (Sig t).PosSemidef) ∧
      ∀ Sig' : ℝ → Matrix ι ι ℝ, Sig' T = QT + (1 - ST)ᵀ * QbarT * (1 - ST) →
        ric_IsSol (A + Abar) (A + Abar) (B * R⁻¹ * Bᵀ) (Q + (1 - S)ᵀ * Qbar * (1 - S)) 0 T Sig' →
          ∀ t ∈ Icc 0 T, Sig' t = Sig t := by
  obtain ⟨P, hPT, hP, hb, hu⟩ := ric_exists_unique (A := A + Abar) (B := B) h635 h635T hR hT
  exact ⟨P, hPT, hP, fun t ht => ⟨(hb t ht).1, (hb t ht).2.1⟩, hu⟩

/-- BFY, (8.71), p. 84 [level (a)]: the Riccati equation `dP/dt + PA + AᵀP - P B R⁻¹ Bᵀ P + Q = 0`
with `P(T) = 0` has a unique solution on `[0, T]` for `Q ⪰ 0`, `R ≻ 0`; it is symmetric and
positive semidefinite. -/
theorem ric_eq_8_71 {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) {T : ℝ} (hT : 0 ≤ T) :
    ∃ P : ℝ → Matrix ι ι ℝ, P T = 0 ∧ ric_IsSol A A (B * R⁻¹ * Bᵀ) Q 0 T P ∧
      (∀ t ∈ Icc 0 T, (P t)ᵀ = P t ∧ (P t).PosSemidef) ∧
      ∀ P' : ℝ → Matrix ι ι ℝ, P' T = 0 → ric_IsSol A A (B * R⁻¹ * Bᵀ) Q 0 T P' →
        ∀ t ∈ Icc 0 T, P' t = P t := by
  obtain ⟨P, hPT, hP, hb, hu⟩ :=
    ric_exists_unique (A := A) (B := B) (QT := 0) hQ PosSemidef.zero hR hT
  exact ⟨P, hPT, hP, fun t ht => ⟨(hb t ht).1, (hb t ht).2.1⟩, hu⟩

omit [Fintype κ] [DecidableEq κ] in
/-- "Positive" means positive semidefinite: with `Q = 0` and `Q_T = 0` the Riccati solution is
`P ≡ 0`, which is not positive definite when `ι` is nonempty. -/
theorem ric_zero_solution (A N : Matrix ι ι ℝ) (T : ℝ) :
    ric_IsSol A A N 0 0 T (fun _ => 0) ∧ ([Nonempty ι] → ¬ (0 : Matrix ι ι ℝ).PosDef) := by
  refine ⟨fun t _ => ?_, fun h => ?_⟩
  · have h0 : ric_field A A N 0 (0 : Matrix ι ι ℝ) = 0 := by simp [ric_field]
    rw [h0]
    exact hasDerivWithinAt_const t _ (ric_vec (0 : Matrix ι ι ℝ))
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have h1 := (posDef_iff_dotProduct_mulVec.1 h).2 (x := fun _ => 1)
      (fun h0 => one_ne_zero (congrFun h0 i))
    simp at h1

end BFY.RiccatiODE
