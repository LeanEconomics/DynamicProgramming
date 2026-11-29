/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# The benchmark model (HM, §7.4.2, pp. 401–404)

The benchmark business cycle model with labour-augmenting progress `A_{t+1} = aA_t` is solved
by value function iteration after scaling by `A_t`. We prove:

* the discount factor of the scaled problem is `β̃ = βa^{1−η}`:
  `βˢ(A_{t+s}/A_t)^{1−η} = β̃ˢ` (`bm_discount`), because the period utility
  `(C(1 − L)^θ)^{1−η}/(1 − η)` is homogeneous of degree `1 − η` in `C` (`bm_utility_scaling`);
* the scaled resource constraint `ak_{t+1} = e^{z}kᵅL^{1−α} + (1 − δ)k − c` (`bm_resource`);
* the hours condition (7.17): the derivative of the period utility with respect to `L`
  (`bm_hasDerivAt`) vanishes iff `θ(e^{z}kᵅL^{1−α} + (1 − δ)k − ak′) = (1 − α)(1 − L)e^{z}kᵅL^{−α}`
  (`eq_7_17`);
* "for each `k′ < (e^{z}kᵅ + (1 − δ)k)/a`, (7.17) has a unique solution in `(0, 1)`", at which
  consumption is positive (`eq_7_17_unique`); for larger `k′` consumption is nonpositive for
  every `L ∈ (0, 1]` (`eq_7_17_infeasible`).
-/

namespace HM.ValueFunctionIteration

open Filter Topology

/-- HM, p. 402: the period utility is homogeneous of degree `1 − η` in consumption:
`((cA)^{1−η}(1 − L)^{θ(1−η)})/(1 − η) = A^{1−η}(c^{1−η}(1 − L)^{θ(1−η)})/(1 − η)`. -/
theorem bm_utility_scaling {c A : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (L θ η : ℝ) :
    (c * A) ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (1 - η) =
      A ^ (1 - η) * (c ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (1 - η)) := by
  rw [Real.mul_rpow hc hA]
  ring

/-- HM, p. 402: with `A_{t+s} = aˢA_t`, the discount factor of the scaled problem is
`β̃ = βa^{1−η}`: `βˢ(aˢ)^{1−η} = (βa^{1−η})ˢ`. -/
theorem bm_discount {a : ℝ} (ha : 0 ≤ a) (β η : ℝ) (s : ℕ) :
    β ^ s * (a ^ s) ^ (1 - η) = (β * a ^ (1 - η)) ^ s := by
  rw [mul_pow, ← Real.rpow_natCast a s, ← Real.rpow_mul ha, mul_comm (s : ℝ),
    Real.rpow_mul ha, Real.rpow_natCast]

/-- HM, p. 402: dividing the resource constraint
`K_{t+1} = e^{z}K_tᵅ(A_tL_t)^{1−α} + (1 − δ)K_t − C_t` by `A_t`, with `K_t = k_tA_t`,
`C_t = c_tA_t` and `A_{t+1} = aA_t`, gives `ak_{t+1} = e^{z}k_tᵅL_t^{1−α} + (1 − δ)k_t − c_t`. -/
theorem bm_resource {A k L a k' c z α δ : ℝ} (hA : 0 < A) (hk : 0 ≤ k) (hL : 0 ≤ L) :
    k' * (a * A) = Real.exp z * (k * A) ^ α * (A * L) ^ (1 - α) + (1 - δ) * (k * A) - c * A ↔
      a * k' = Real.exp z * k ^ α * L ^ (1 - α) + (1 - δ) * k - c := by
  have e : (k * A) ^ α * (A * L) ^ (1 - α) = A * (k ^ α * L ^ (1 - α)) := by
    rw [Real.mul_rpow hk hA.le, Real.mul_rpow hA.le hL]
    have : A ^ α * A ^ (1 - α) = A := by
      rw [← Real.rpow_add hA]; simp
    calc k ^ α * A ^ α * (A ^ (1 - α) * L ^ (1 - α))
        = (A ^ α * A ^ (1 - α)) * (k ^ α * L ^ (1 - α)) := by ring
      _ = A * (k ^ α * L ^ (1 - α)) := by rw [this]
  rw [mul_assoc (Real.exp z), e]
  constructor
  · intro h
    have h' : A * (a * k') = A * (Real.exp z * k ^ α * L ^ (1 - α) + (1 - δ) * k - c) := by
      linarith
    exact mul_left_cancel₀ hA.ne' h'
  · intro h
    rw [show k' * (a * A) = A * (a * k') by ring, h]
    ring

/-- Consumption as a function of hours: `c(L) = Y L^{1−α} + b`, with `Y = e^{z}kᵅ` and
`b = (1 − δ)k − ak′`. -/
noncomputable def bmCons (Y b α L : ℝ) : ℝ := Y * L ^ (1 - α) + b

/-- HM, p. 402: the derivative of the period utility
`g(L) = c(L)^{1−η}(1 − L)^{θ(1−η)}/(1 − η)` with respect to hours. -/
theorem bm_hasDerivAt {Y b α θ η L : ℝ} (hL0 : 0 < L) (hL1 : L < 1) (hc : 0 < bmCons Y b α L) :
    HasDerivAt (fun L => bmCons Y b α L ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (1 - η))
      (((1 - η) * bmCons Y b α L ^ (1 - η - 1) * (Y * ((1 - α) * L ^ (1 - α - 1))) *
          (1 - L) ^ (θ * (1 - η)) +
        bmCons Y b α L ^ (1 - η) * (θ * (1 - η) * (1 - L) ^ (θ * (1 - η) - 1) * (-1))) /
          (1 - η)) L := by
  have hcons : HasDerivAt (bmCons Y b α) (Y * ((1 - α) * L ^ (1 - α - 1))) L := by
    unfold bmCons
    exact ((Real.hasDerivAt_rpow_const (Or.inl hL0.ne')).const_mul Y).add_const b
  have h1 : HasDerivAt (fun L => bmCons Y b α L ^ (1 - η))
      ((1 - η) * bmCons Y b α L ^ (1 - η - 1) * (Y * ((1 - α) * L ^ (1 - α - 1)))) L :=
    (Real.hasDerivAt_rpow_const (Or.inl hc.ne')).comp L hcons
  have h2 : HasDerivAt (fun L => (1 - L) ^ (θ * (1 - η)))
      (θ * (1 - η) * (1 - L) ^ (θ * (1 - η) - 1) * (-1)) L := by
    have hlin : HasDerivAt (fun L : ℝ => 1 - L) (-1) L := by
      simpa using (hasDerivAt_id L).const_sub 1
    exact (Real.hasDerivAt_rpow_const (Or.inl (by linarith : (1 - L) ≠ 0))).comp L hlin
  exact (h1.mul h2).div_const (1 - η)

/-- **HM, (7.17)**, p. 402: for `η ≠ 1`, `L ∈ (0, 1)` and positive consumption, the derivative of
the period utility with respect to hours vanishes iff
`θ(e^{z}kᵅL^{1−α} + (1 − δ)k − ak′) = (1 − α)(1 − L)e^{z}kᵅL^{−α}`. -/
theorem eq_7_17 {Y b α θ η L : ℝ} (hη : η ≠ 1) (hL1 : L < 1)
    (hc : 0 < bmCons Y b α L) :
    ((1 - η) * bmCons Y b α L ^ (1 - η - 1) * (Y * ((1 - α) * L ^ (1 - α - 1))) *
          (1 - L) ^ (θ * (1 - η)) +
        bmCons Y b α L ^ (1 - η) * (θ * (1 - η) * (1 - L) ^ (θ * (1 - η) - 1) * (-1))) /
          (1 - η) = 0 ↔
      θ * bmCons Y b α L = (1 - α) * (1 - L) * Y * L ^ (-α) := by
  set c := bmCons Y b α L with hcdef
  have hη' : 1 - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have h1L : 0 < 1 - L := by linarith
  have ec : c ^ (1 - η - 1) = c ^ (1 - η) / c := Real.rpow_sub_one hc.ne' _
  have eL : (1 - L) ^ (θ * (1 - η) - 1) = (1 - L) ^ (θ * (1 - η)) / (1 - L) :=
    Real.rpow_sub_one h1L.ne' _
  have eα : L ^ (1 - α - 1) = L ^ (-α) := by congr 1; ring
  rw [ec, eL, eα]
  have hpc : 0 < c ^ (1 - η) := Real.rpow_pos_of_pos hc _
  have hpL : 0 < (1 - L) ^ (θ * (1 - η)) := Real.rpow_pos_of_pos h1L _
  have key : ((1 - η) * (c ^ (1 - η) / c) * (Y * ((1 - α) * L ^ (-α))) *
          (1 - L) ^ (θ * (1 - η)) +
        c ^ (1 - η) * (θ * (1 - η) * ((1 - L) ^ (θ * (1 - η)) / (1 - L)) * (-1))) / (1 - η) =
      c ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (c * (1 - L)) *
        ((1 - α) * (1 - L) * Y * L ^ (-α) - θ * c) := by
    field_simp
    ring
  rw [key]
  have hpos : 0 < c ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (c * (1 - L)) := by positivity
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h' | h'
    · exact absurd h' hpos.ne'
    · linarith
  · intro h
    rw [h, sub_self, mul_zero]

/-- The left side minus the right side of (7.17), `Φ(L) = θc(L) − (1 − α)(1 − L)Y L^{−α}`. -/
noncomputable def bmPhi (Y b α θ L : ℝ) : ℝ := θ * bmCons Y b α L - (1 - α) * (1 - L) * Y * L ^ (-α)

theorem bm_phi_strictMonoOn {Y b α θ : ℝ} (hY : 0 < Y) (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) : StrictMonoOn (bmPhi Y b α θ) (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioc] at hx hy
  unfold bmPhi bmCons
  have h1 : x ^ (1 - α) < y ^ (1 - α) := Real.rpow_lt_rpow hx.1.le hxy (by linarith)
  have h2 : y ^ (-α) < x ^ (-α) := Real.rpow_lt_rpow_of_neg hx.1 hxy (by linarith)
  have h3 : 0 < y ^ (-α) := Real.rpow_pos_of_pos hy.1 _
  have h4 : 0 ≤ 1 - y := by linarith
  have h5 : (1 - y) * y ^ (-α) < (1 - x) * x ^ (-α) := by nlinarith
  have e1 : θ * (Y * x ^ (1 - α)) < θ * (Y * y ^ (1 - α)) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h1 hY) hθ
  have hαY : 0 < (1 - α) * Y := mul_pos (by linarith) hY
  have e2 : (1 - α) * Y * ((1 - y) * y ^ (-α)) < (1 - α) * Y * ((1 - x) * x ^ (-α)) :=
    mul_lt_mul_of_pos_left h5 hαY
  linarith

/-- **HM, p. 402**: "for each `k′ < (e^{z}kᵅ + (1 − δ)k)/a`, equation (7.17) has a unique solution
in `(0, 1)`". With `Y = e^{z}kᵅ > 0` and `b = (1 − δ)k − ak′`, the condition is `Y + b > 0`; the
solution has positive consumption. -/
theorem eq_7_17_unique {Y b α θ : ℝ} (hY : 0 < Y) (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ)
    (hYb : 0 < Y + b) :
    ∃! L, L ∈ Set.Ioo (0 : ℝ) 1 ∧ θ * bmCons Y b α L = (1 - α) * (1 - L) * Y * L ^ (-α) ∧
      0 < bmCons Y b α L := by
  have hmono := bm_phi_strictMonoOn (b := b) hY hα0 hα1 hθ
  -- `Φ(1) > 0`
  have h1 : 0 < bmPhi Y b α θ 1 := by
    unfold bmPhi bmCons
    simp only [Real.one_rpow, mul_one, sub_self, mul_zero, zero_mul, sub_zero]
    positivity
  -- some `L₀ ∈ (0, 1)` has `Φ(L₀) < 0`
  have hB : ∃ L₀ ∈ Set.Ioo (0 : ℝ) 1, bmPhi Y b α θ L₀ < 0 := by
    have ht : Tendsto (fun L : ℝ => L ^ (-α)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by linarith : -α < 0)
    set Mb := 2 * θ * (Y + |b|) / ((1 - α) * Y) + 1 with hMb
    have hev1 : ∀ᶠ L in 𝓝[>] (0 : ℝ), Mb < L ^ (-α) := ht.eventually_gt_atTop Mb
    have hev2 : ∀ᶠ L in 𝓝[>] (0 : ℝ), L ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨L, hL1, hL2⟩ := (hev1.and hev2).exists
    refine ⟨L, ⟨hL2.1, by linarith [hL2.2]⟩, ?_⟩
    unfold bmPhi bmCons
    have hLa : L ^ (1 - α) ≤ 1 := Real.rpow_le_one hL2.1.le (by linarith [hL2.2]) (by linarith)
    have hLa0 : 0 ≤ L ^ (1 - α) := Real.rpow_nonneg hL2.1.le _
    have hb : b ≤ |b| := le_abs_self b
    have hc0 : Y * L ^ (1 - α) + b ≤ Y + |b| := by
      nlinarith [mul_le_mul_of_nonneg_left hLa hY.le]
    have hc : θ * (Y * L ^ (1 - α) + b) ≤ θ * (Y + |b|) := mul_le_mul_of_nonneg_left hc0 hθ.le
    have hden : 0 < (1 - α) * Y := by nlinarith
    have hM : 2 * θ * (Y + |b|) < (1 - α) * Y * L ^ (-α) := by
      have : 2 * θ * (Y + |b|) / ((1 - α) * Y) < L ^ (-α) := by linarith
      have h' := (div_lt_iff₀ hden).1 this
      linarith
    have h12 : 1 / 2 < 1 - L := by linarith [hL2.2]
    have hpos : 0 < L ^ (-α) := Real.rpow_pos_of_pos hL2.1 _
    have e : (1 - α) * Y * L ^ (-α) * (1 / 2) < (1 - α) * Y * L ^ (-α) * (1 - L) :=
      mul_lt_mul_of_pos_left h12 (mul_pos hden hpos)
    linarith
  obtain ⟨L₀, hL₀, hneg⟩ := hB
  -- continuity of `Φ` on `[L₀, 1]` and the intermediate value theorem
  have hcont : ContinuousOn (bmPhi Y b α θ) (Set.Icc L₀ 1) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hL₀.1 hx.1
    unfold bmPhi bmCons
    refine ContinuousAt.continuousWithinAt ?_
    have c1 : ContinuousAt (fun L : ℝ => L ^ (1 - α)) x :=
      Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne')
    have c2 : ContinuousAt (fun L : ℝ => L ^ (-α)) x :=
      Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne')
    exact ((continuousAt_const.mul (continuousAt_const.mul c1 |>.add continuousAt_const)).sub
      (((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).mul
        continuousAt_const).mul c2))
  obtain ⟨L, hL, hzero⟩ := intermediate_value_Icc hL₀.2.le hcont ⟨hneg.le, h1.le⟩
  have hL0 : 0 < L := lt_of_lt_of_le hL₀.1 hL.1
  have hLne : L ≠ 1 := by
    intro h; rw [h] at hzero; linarith
  have hLlt : L < 1 := lt_of_le_of_ne hL.2 hLne
  have hsol : θ * bmCons Y b α L = (1 - α) * (1 - L) * Y * L ^ (-α) := by
    unfold bmPhi at hzero; linarith
  have hcpos : 0 < bmCons Y b α L := by
    have : 0 < (1 - α) * (1 - L) * Y * L ^ (-α) := by
      have := Real.rpow_pos_of_pos hL0 (-α)
      have h1L : 0 < 1 - L := by linarith
      have h1α : 0 < 1 - α := by linarith
      positivity
    have h2 : 0 < θ * bmCons Y b α L := by rw [hsol]; exact this
    exact pos_of_mul_pos_right h2 hθ.le
  refine ⟨L, ⟨⟨hL0, hLlt⟩, hsol, hcpos⟩, fun L' hL' => ?_⟩
  have h0 : bmPhi Y b α θ L' = bmPhi Y b α θ L := by
    unfold bmPhi
    rw [hL'.2.1, hsol]
    ring
  exact hmono.injOn ⟨hL'.1.1, hL'.1.2.le⟩ ⟨hL0, hLlt.le⟩ h0

/-- HM, p. 402: the bound on `k′` is also necessary: if `k′ ≥ (e^{z}kᵅ + (1 − δ)k)/a`
(`Y + b ≤ 0`) then consumption `c(L)` is nonpositive for every `L ∈ (0, 1]`. -/
theorem eq_7_17_infeasible {Y b α : ℝ} (hY : 0 ≤ Y) (hα1 : α ≤ 1) (hYb : Y + b ≤ 0) {L : ℝ}
    (hL : L ∈ Set.Ioc (0 : ℝ) 1) : bmCons Y b α L ≤ 0 := by
  unfold bmCons
  have : L ^ (1 - α) ≤ 1 := Real.rpow_le_one hL.1.le hL.2 (by linarith)
  nlinarith

end HM.ValueFunctionIteration
