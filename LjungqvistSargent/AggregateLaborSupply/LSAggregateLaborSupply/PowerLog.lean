/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Maximising `log(ATᵏ + x) − BT` with a convex earnings function

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.4.3 and §31.6.3,
pp. 1331 and 1341-1342: a tool for the Prescott tax-and-transfer economies with an
earnings-experience profile or Ben-Porath human capital.

There the agent's lifetime income is `ATᵏ + x` with `k > 1` (convex in career length `T`) plus
a lump-sum transfer `x > 0`, and the objective `g(T) = log(ATᵏ + x) − BT` is **not concave**.
Write `g′(T) = k/D(T) − B` with `D(T) = T + (x/A)T^{1−k}` (`pl_deriv`); `D` falls on
`(0, T_m]` and rises on `[T_m, ∞)`, `T_mᵏ = (k − 1)x/A` (`pl_D_strictAnti`, `pl_D_mono`). So `g`
falls, rises, falls: a critical point `T*` (`D(T*) = k/B`) is the global maximum on `[0, ∞)` iff
it beats `T = 0`, `g(0) ≤ g(T*)` (`pl_global_max`, `pl_iff`), and then automatically
`T* ≥ T_m` (`pl_branch`). At a critical point `g(T*) = log x + log(k/(k − BT*)) − BT*`
(`pl_value`).
-/

namespace LS.AggregateLaborSupply

open Set Filter Topology

/-- The objective `g(T) = log(ATᵏ + x) − BT`. -/
noncomputable def plG (A x B k T : ℝ) : ℝ := Real.log (A * T ^ k + x) - B * T

/-- `D(T) = T + cT^{1−k}`; with `c = x/A`, `g′(T) = k/D(T) − B`. -/
noncomputable def plD (c k T : ℝ) : ℝ := T + c * T ^ (1 - k)

/-- The turning point `T_m = ((k − 1)x/A)^{1/k}` of `D`. -/
noncomputable def plTm (A x k : ℝ) : ℝ := (x / A * (k - 1)) ^ k⁻¹

/-- `A T^{k−1} D(T) = ATᵏ + x` for `T > 0`. -/
theorem pl_mul_D {A x k T : ℝ} (hA : 0 < A) (hT : 0 < T) :
    A * T ^ (k - 1) * plD (x / A) k T = A * T ^ k + x := by
  unfold plD
  have h1 : T ^ k = T ^ (k - 1) * T := by
    rw [← Real.rpow_add_one hT.ne']; ring_nf
  have h2 : T ^ (1 - k) = (T ^ (k - 1))⁻¹ := by
    rw [← Real.rpow_neg hT.le]; ring_nf
  have hp : 0 < T ^ (k - 1) := Real.rpow_pos_of_pos hT _
  rw [h1, h2]
  field_simp

/-- `D(T) > 0` for `T > 0` and `c ≥ 0`. -/
theorem pl_D_pos {c k T : ℝ} (hc : 0 ≤ c) (hT : 0 < T) : 0 < plD c k T := by
  unfold plD
  have := Real.rpow_pos_of_pos hT (1 - k)
  positivity

/-- **The derivative** `g′(T) = k/D(T) − B` for `T > 0`. -/
theorem pl_deriv {A x B k T : ℝ} (hA : 0 < A) (hx : 0 < x) (hT : 0 < T) :
    HasDerivAt (plG A x B k) (k / plD (x / A) k T - B) T := by
  have hp : 0 < A * T ^ k + x := by
    have := Real.rpow_pos_of_pos hT k; positivity
  have h1 : HasDerivAt (fun T => A * T ^ k + x) (A * (k * T ^ (k - 1))) T :=
    ((Real.hasDerivAt_rpow_const (Or.inl hT.ne')).const_mul A).add_const x
  have h2 := (h1.log hp.ne').sub ((hasDerivAt_id T).const_mul B)
  convert h2 using 1
  · funext y; simp [plG]
  · have hm := pl_mul_D (x := x) (k := k) hA hT
    have hD := pl_D_pos (k := k) (div_pos hx hA).le hT
    have hq : 0 < T ^ (k - 1) := Real.rpow_pos_of_pos hT _
    rw [← hm]
    field_simp

/-- The derivative of `D`. -/
theorem pl_D_deriv {c k T : ℝ} (hT : 0 < T) :
    HasDerivAt (plD c k) (1 + c * ((1 - k) * T ^ (1 - k - 1))) T := by
  have := ((Real.hasDerivAt_rpow_const (p := 1 - k) (Or.inl hT.ne')).const_mul c)
  exact (hasDerivAt_id T).add this

/-- `T_mᵏ = (k − 1)x/A`. -/
theorem pl_Tm_pow {A x k : ℝ} (hA : 0 < A) (hx : 0 < x) (hk : 1 < k) :
    plTm A x k ^ k = x / A * (k - 1) := by
  unfold plTm
  have : 0 ≤ x / A * (k - 1) := by
    have := div_pos hx hA; nlinarith
  rw [Real.rpow_inv_rpow this (by linarith)]

/-- `T_m > 0`. -/
theorem pl_Tm_pos {A x k : ℝ} (hA : 0 < A) (hx : 0 < x) (hk : 1 < k) : 0 < plTm A x k := by
  unfold plTm
  apply Real.rpow_pos_of_pos
  have := div_pos hx hA; nlinarith

/-- The sign of `D′`: `D′(T) = 1 − (k − 1)(x/A)/Tᵏ`. -/
theorem pl_D_deriv_eq {A x k T : ℝ} (hT : 0 < T) :
    1 + x / A * ((1 - k) * T ^ (1 - k - 1)) = 1 - x / A * (k - 1) / T ^ k := by
  have : T ^ (1 - k - 1) = (T ^ k)⁻¹ := by
    rw [← Real.rpow_neg hT.le]; ring_nf
  rw [this]; field_simp; ring

/-- `D` rises on `[T_m, ∞)`. -/
theorem pl_D_mono {A x k : ℝ} (hA : 0 < A) (hx : 0 < x) (hk : 1 < k) :
    MonotoneOn (plD (x / A) k) (Ici (plTm A x k)) := by
  have hTm := pl_Tm_pos hA hx hk
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun T hT => (pl_D_deriv (c := x / A) (k := k)
      (hTm.trans_le hT)).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    exact fun T hT => (pl_D_deriv (c := x / A) (k := k)
      (hTm.trans hT)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro T hT
    have hT0 : 0 < T := hTm.trans hT
    rw [(pl_D_deriv hT0).deriv, pl_D_deriv_eq hT0]
    have hpow : x / A * (k - 1) ≤ T ^ k := by
      rw [← pl_Tm_pow hA hx hk]
      exact Real.rpow_le_rpow hTm.le hT.le (by linarith)
    have hTk : 0 < T ^ k := Real.rpow_pos_of_pos hT0 k
    rw [sub_nonneg, div_le_one hTk]
    exact hpow

/-- `D` falls strictly on `(0, T_m]`. -/
theorem pl_D_strictAnti {A x k : ℝ} (hA : 0 < A) (hx : 0 < x) (hk : 1 < k) :
    StrictAntiOn (plD (x / A) k) (Ioc 0 (plTm A x k)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun T hT => (pl_D_deriv (c := x / A) (k := k) hT.1).continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    intro T hT
    have hT0 : 0 < T := hT.1
    rw [(pl_D_deriv hT0).deriv, pl_D_deriv_eq hT0]
    have hpow : T ^ k < x / A * (k - 1) := by
      rw [← pl_Tm_pow hA hx hk]
      exact Real.rpow_lt_rpow hT0.le hT.2 (by linarith)
    have hTk : 0 < T ^ k := Real.rpow_pos_of_pos hT0 k
    rw [sub_neg, one_lt_div hTk]
    exact hpow

/-- `g` is continuous on `[0, ∞)`. -/
theorem pl_G_continuousOn {A x B k : ℝ} (hA : 0 < A) (hx : 0 < x) (hk : 1 < k) :
    ContinuousOn (plG A x B k) (Ici 0) := by
  have hc : Continuous fun T : ℝ => A * T ^ k + x :=
    ((Real.continuous_rpow_const (by linarith)).const_smul A).add continuous_const
  intro T hT
  have hp : 0 < A * T ^ k + x := by
    have := Real.rpow_nonneg (mem_Ici.1 hT) k; positivity
  exact (((hc.continuousAt).log hp.ne').sub
    (continuousAt_const.mul continuousAt_id)).continuousWithinAt

/-- `g` rises on `[a, b]` (`0 ≤ a`) where `D ≤ k/B`. -/
theorem pl_G_mono_of {A x B k a b : ℝ} (hA : 0 < A) (hx : 0 < x) (hB : 0 < B) (hk : 1 < k)
    (ha : 0 ≤ a) (hab : a ≤ b) (hD : ∀ t ∈ Ioo a b, plD (x / A) k t ≤ k / B) :
    plG A x B k a ≤ plG A x B k b := by
  have hmono : MonotoneOn (plG A x B k) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (pl_G_continuousOn hA hx hk).mono fun t ht => mem_Ici.2 (ha.trans ht.1)
    · rw [interior_Icc]
      exact fun t ht => (pl_deriv (B := B) (k := k) hA hx
        (ha.trans_lt ht.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht0 : 0 < t := ha.trans_lt ht.1
      rw [(pl_deriv hA hx ht0).deriv, sub_nonneg,
        le_div_iff₀ (pl_D_pos (div_pos hx hA).le ht0)]
      have := hD t ht
      rw [le_div_iff₀ hB] at this
      linarith
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- `g` falls on `[a, b]` (`0 ≤ a`) where `D ≥ k/B`. -/
theorem pl_G_anti_of {A x B k a b : ℝ} (hA : 0 < A) (hx : 0 < x) (hB : 0 < B) (hk : 1 < k)
    (ha : 0 ≤ a) (hab : a ≤ b) (hD : ∀ t ∈ Ioo a b, k / B ≤ plD (x / A) k t) :
    plG A x B k b ≤ plG A x B k a := by
  have hanti : AntitoneOn (plG A x B k) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (pl_G_continuousOn hA hx hk).mono fun t ht => mem_Ici.2 (ha.trans ht.1)
    · rw [interior_Icc]
      exact fun t ht => (pl_deriv (B := B) (k := k) hA hx
        (ha.trans_lt ht.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht0 : 0 < t := ha.trans_lt ht.1
      rw [(pl_deriv hA hx ht0).deriv, sub_nonpos,
        div_le_iff₀ (pl_D_pos (div_pos hx hA).le ht0)]
      have := hD t ht
      rw [div_le_iff₀ hB] at this
      linarith
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- `g` falls strictly on `[a, b]` (`0 ≤ a < b`) where `D > k/B`. -/
theorem pl_G_strictAnti_of {A x B k a b : ℝ} (hA : 0 < A) (hx : 0 < x) (hB : 0 < B)
    (hk : 1 < k) (ha : 0 ≤ a) (hab : a < b) (hD : ∀ t ∈ Ioo a b, k / B < plD (x / A) k t) :
    plG A x B k b < plG A x B k a := by
  have hanti : StrictAntiOn (plG A x B k) (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact (pl_G_continuousOn hA hx hk).mono fun t ht => mem_Ici.2 (ha.trans ht.1)
    · rw [interior_Icc]
      intro t ht
      have ht0 : 0 < t := ha.trans_lt ht.1
      rw [(pl_deriv hA hx ht0).deriv, sub_neg,
        div_lt_iff₀ (pl_D_pos (div_pos hx hA).le ht0)]
      have := hD t ht
      rw [div_lt_iff₀ hB] at this
      linarith
  exact hanti ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

/-- The first-order condition in the book's form: `D(T*) = k/B` iff
`kA T*^{k−1} = B(AT*ᵏ + x)`. -/
theorem pl_foc_iff {A x B k Ts : ℝ} (hA : 0 < A) (hB : 0 < B) (hTs : 0 < Ts) :
    plD (x / A) k Ts = k / B ↔ k * A * Ts ^ (k - 1) = B * (A * Ts ^ k + x) := by
  have hm := pl_mul_D (x := x) (k := k) hA hTs
  have hq : 0 < Ts ^ (k - 1) := Real.rpow_pos_of_pos hTs _
  rw [← hm, eq_div_iff hB.ne']
  constructor
  · intro h; linear_combination (-(A * Ts ^ (k - 1))) * h
  · intro h
    have h2 : A * Ts ^ (k - 1) * (plD (x / A) k Ts * B) = A * Ts ^ (k - 1) * k := by
      linarith
    have := mul_left_cancel₀ (mul_pos hA hq).ne' h2
    linarith

/-- **The critical point beats every career length iff it beats `T = 0`.** Let `k > 1` and
`T* ≥ T_m` with `D(T*) = k/B`. If `g(0) ≤ g(T*)`, then `g(T) ≤ g(T*)` for every `T ≥ 0`. -/
theorem pl_global_max {A x B k Ts : ℝ} (hA : 0 < A) (hx : 0 < x) (hB : 0 < B) (hk : 1 < k)
    (hTm : plTm A x k ≤ Ts) (hfoc : plD (x / A) k Ts = k / B)
    (h0 : plG A x B k 0 ≤ plG A x B k Ts) {T : ℝ} (hT : 0 ≤ T) :
    plG A x B k T ≤ plG A x B k Ts := by
  have hTm0 := pl_Tm_pos hA hx hk
  have hmono := pl_D_mono hA hx hk
  have hanti := pl_D_strictAnti hA hx hk
  -- on `[T_m, T*]` the objective rises
  have hmid : ∀ T, plTm A x k ≤ T → T ≤ Ts → plG A x B k T ≤ plG A x B k Ts := by
    intro T h1 h2
    refine pl_G_mono_of hA hx hB hk (hTm0.le.trans h1) h2 fun t ht => ?_
    rw [← hfoc]
    exact hmono (mem_Ici.2 (h1.trans ht.1.le)) (mem_Ici.2 hTm) ht.2.le
  rcases le_total Ts T with h | h
  · -- beyond `T*` it falls
    refine pl_G_anti_of hA hx hB hk (hTm0.le.trans hTm) h fun t ht => ?_
    rw [← hfoc]
    exact hmono (mem_Ici.2 hTm) (mem_Ici.2 (hTm.trans ht.1.le)) ht.1.le
  rcases le_or_gt (plTm A x k) T with h' | h'
  · exact hmid T h' h
  rcases hT.eq_or_lt with h0' | hT0
  · rw [← h0']; exact h0
  rcases le_or_gt (k / B) (plD (x / A) k T) with hD | hD
  · -- `D ≥ k/B` on `(0, T]`: `g(T) ≤ g(0)`
    have := pl_G_anti_of hA hx hB hk le_rfl hT fun t ht =>
      hD.trans (hanti.antitoneOn ⟨ht.1, ht.2.le.trans h'.le⟩ ⟨hT0, h'.le⟩ ht.2.le)
    exact this.trans h0
  · -- `D < k/B` on `[T, T_m]`: `g(T) ≤ g(T_m)`
    have := pl_G_mono_of hA hx hB hk hT h'.le fun t ht =>
      ((hanti.antitoneOn ⟨hT0, h'.le⟩ ⟨hT0.trans ht.1, ht.2.le⟩ ht.1.le).trans hD.le)
    exact this.trans (hmid _ le_rfl hTm)

/-- **A critical point that beats `T = 0` lies on the falling branch**, `T* ≥ T_m`. -/
theorem pl_branch {A x B k Ts : ℝ} (hA : 0 < A) (hx : 0 < x) (hB : 0 < B) (hk : 1 < k)
    (hTs : 0 < Ts) (hfoc : plD (x / A) k Ts = k / B)
    (h0 : plG A x B k 0 ≤ plG A x B k Ts) : plTm A x k ≤ Ts := by
  by_contra hlt
  push Not at hlt
  have hanti := pl_D_strictAnti hA hx hk
  have := pl_G_strictAnti_of hA hx hB hk le_rfl hTs fun t ht => by
    rw [← hfoc]
    exact hanti ⟨ht.1, ht.2.le.trans hlt.le⟩ ⟨hTs, hlt.le⟩ ht.2
  linarith

/-- **Characterisation.** For a critical point `T* > 0` and any `U ≥ T*`, `T*` maximises `g`
on `[0, U]` iff `g(0) ≤ g(T*)`. -/
theorem pl_iff {A x B k Ts U : ℝ} (hA : 0 < A) (hx : 0 < x) (hB : 0 < B) (hk : 1 < k)
    (hTs : 0 < Ts) (hU : Ts ≤ U) (hfoc : plD (x / A) k Ts = k / B) :
    (∀ T ∈ Icc 0 U, plG A x B k T ≤ plG A x B k Ts) ↔ plG A x B k 0 ≤ plG A x B k Ts := by
  refine ⟨fun h => h 0 ⟨le_rfl, hTs.le.trans hU⟩, fun h0 T hT => ?_⟩
  exact pl_global_max hA hx hB hk (pl_branch hA hx hB hk hTs hfoc h0) hfoc h0 hT.1

/-- **The value at a critical point**: `AT*ᵏ + x = kx/(k − BT*)` with `BT* < k`, so
`g(T*) = log x + log(k/(k − BT*)) − BT*`. -/
theorem pl_value {A x B k Ts : ℝ} (hA : 0 < A) (hx : 0 < x) (hB : 0 < B) (hTs : 0 < Ts)
    (hfoc : plD (x / A) k Ts = k / B) :
    B * Ts < k ∧ A * Ts ^ k + x = k * x / (k - B * Ts) ∧
      plG A x B k Ts = Real.log x + Real.log (k / (k - B * Ts)) - B * Ts := by
  have hf := (pl_foc_iff hA hB hTs).1 hfoc
  have hTk : Ts ^ k = Ts ^ (k - 1) * Ts := by
    rw [← Real.rpow_add_one hTs.ne']; ring_nf
  have hq : 0 < Ts ^ (k - 1) := Real.rpow_pos_of_pos hTs _
  -- `k(ATᵏ) = BT(ATᵏ + x)`
  have h1 : k * (A * Ts ^ k) = B * Ts * (A * Ts ^ k + x) := by
    linear_combination Ts * hf + k * A * hTk
  have hP : 0 < A * Ts ^ k := by rw [hTk]; positivity
  have hkpos : 0 < k := by
    have := pl_D_pos (k := k) (div_pos hx hA).le hTs
    rw [hfoc] at this
    exact (div_pos_iff_of_pos_right hB).1 this
  have hlt : B * Ts < k := by
    by_contra hc
    push Not at hc
    nlinarith
  have hk' : 0 < k - B * Ts := by linarith
  have h2 : A * Ts ^ k + x = k * x / (k - B * Ts) := by
    rw [eq_div_iff hk'.ne']; linarith
  refine ⟨hlt, h2, ?_⟩
  unfold plG
  rw [h2, show k * x / (k - B * Ts) = x * (k / (k - B * Ts)) by ring,
    Real.log_mul hx.ne' (div_pos hkpos hk').ne']

end LS.AggregateLaborSupply
