/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMBasicModels.LogExample
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Models with analytical solution

HM, §1.3.5, pp. 21–24.

* **Hercowitz–Sampson** (log utility, `K′ = K^{1−δ}I^δ`, `I = K^α − C`): the partial derivatives
  of the transition (`hs_partials`); the value function `a + b ln K` with
  `b = α/(1 − β(1 − δ) − αβδ)` solves the Bellman equation with the constant investment rate
  `s = αβδ/(1 − β(1 − δ))` (`hs_bellman`); the policies are `K′ = k₀K^{k₁}`,
  `C = (1 − k₀^{1/δ})K^α` with `k₀ = s^δ`, `k₁ = 1 − δ + αδ` (`hs_policy`).
* **Isoelastic maximisation** (`an_ces_max`): `(Y − k)^{1−η}/(1 − η) + P k^{1−η}/(1 − η)` is
  maximised on `(0, Y)` at `k = sY` with `(s/(1 − s))^η = P`, with value
  `(1 − s)^{−η}Y^{1−η}/(1 − η)`.
* **Benhabib–Rustichini** (two vintages, `η = ε`): `V = (PK₁^{1−η} + QK₂^{1−η} + R)/(1 − η)` solves
  the Bellman equation with `K₁′ = sY` iff `s^η = βa₁ + β²a₂δ^{1−η}` (`br_bellman`), the book's
  savings rate (p. 23).
* **Antony–Maußner** (CES adjustment costs): `V = (BK^{1−ε} + D)/(1 − ε)` solves the Bellman
  equation with `I = sY` where `s^ε = (1 − b)βδ/(1 − β(1 − δ)) = ∑_{j≥1}(1 − b)δ(1 − δ)^{j−1}βʲ`
  (`am_bellman`, `am_series`). The book prints `∑(1 − b)(1 − δ)δ^{j−1}βʲ`, with `δ` and `1 − δ`
  swapped; the two differ unless `δ = 1/2` (`am_printed_false`).
* **The linear-quadratic model**: (1.22b) from the Euler equation (`eq_1_22b`); the coefficient
  equations (1.23) have the two roots `c₂ = 0` and `c₂ = A − 1/(βA)` (`eq_1_23`; the book gives
  only the second); the policy `K′ = K/(βA) − c₁`, `K*`, `C* = u₁/u₂` (`lq_steady`); for
  `A > 1/β` capital converges, consumption tends to `u₁/u₂` and the transversality condition
  holds (`lq_converges`).
-/

namespace HM.BasicModels

open Filter Topology

/-! ### Hercowitz–Sampson -/

/-- HM, (1.21), p. 22 (and Problem 1.3, part 1): the partial derivatives of the transition
`K′ = K^{1−δ}(K^α − C)^δ`: with respect to `C` it is `−δK′/I`, with respect to `K` it is
`K′((1 − δ)/K + αδK^{α−1}/I)`, where `I = K^α − C > 0`. -/
theorem hs_partials {α δ K C : ℝ} (hK : 0 < K) (hI : 0 < K ^ α - C) :
    HasDerivAt (fun c => K ^ (1 - δ) * (K ^ α - c) ^ δ)
      (-(δ * (K ^ (1 - δ) * (K ^ α - C) ^ δ) / (K ^ α - C))) C ∧
    HasDerivAt (fun k => k ^ (1 - δ) * (k ^ α - C) ^ δ)
      (K ^ (1 - δ) * (K ^ α - C) ^ δ * ((1 - δ) / K + α * δ * K ^ (α - 1) / (K ^ α - C))) K := by
  have hIr : (K ^ α - C) ^ (δ - 1) = (K ^ α - C) ^ δ / (K ^ α - C) := by
    rw [Real.rpow_sub_one hI.ne']
  have hKr : K ^ (1 - δ - 1) = K ^ (1 - δ) / K := by rw [Real.rpow_sub_one hK.ne']
  constructor
  · have h1 : HasDerivAt (fun c => K ^ α - c) (-1) C := by
      simpa using (hasDerivAt_id C).const_sub (K ^ α)
    have h2 := (h1.rpow_const (p := δ) (Or.inl hI.ne')).const_mul (K ^ (1 - δ))
    convert h2 using 1
    rw [hIr]; ring
  · have h1 : HasDerivAt (fun k => k ^ α - C) (α * K ^ (α - 1)) K :=
      (Real.hasDerivAt_rpow_const (Or.inl hK.ne')).sub_const C
    have h2 := h1.rpow_const (p := δ) (Or.inl hI.ne')
    have h3 : HasDerivAt (fun k => k ^ (1 - δ)) ((1 - δ) * K ^ (1 - δ - 1)) K :=
      Real.hasDerivAt_rpow_const (Or.inl hK.ne')
    convert h3.mul h2 using 1
    rw [hIr, hKr]
    field_simp

/-- HM, p. 22 and Problem 1.3: **the Hercowitz–Sampson value function.** Let `0 < α, β, δ < 1`,
`s = αβδ/(1 − β(1 − δ))`, `b = α/(1 − β(1 − δ) − αβδ)` and `a = (ln(1 − s) + βbδ ln s)/(1 − β)`.
Then `V(K) = a + b ln K` solves the Bellman equation
`V(K) = max_{0<I<K^α} ln(K^α − I) + βV(K^{1−δ}I^δ)`, and the maximum is attained at `I = sK^α`. -/
theorem hs_bellman {α β δ K : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hδ0 : 0 < δ) (hK : 0 < K) :
    let s := α * β * δ / (1 - β * (1 - δ))
    let b := α / (1 - β * (1 - δ) - α * β * δ)
    let a := (Real.log (1 - s) + β * b * δ * Real.log s) / (1 - β)
    (∀ I ∈ Set.Ioo 0 (K ^ α), Real.log (K ^ α - I) +
        β * (a + b * Real.log (K ^ (1 - δ) * I ^ δ)) ≤ a + b * Real.log K) ∧
      Real.log (K ^ α - s * K ^ α) + β * (a + b * Real.log (K ^ (1 - δ) * (s * K ^ α) ^ δ)) =
        a + b * Real.log K := by
  intro s b a
  have hD : 0 < 1 - β * (1 - δ) - α * β * δ := by nlinarith [mul_pos hβ0 hδ0]
  have hE : 0 < 1 - β * (1 - δ) := by nlinarith
  have h1β : (1 : ℝ) - β ≠ 0 := by linarith
  have hb : 0 < b := div_pos hα0 hD
  have hB : 0 < β * b * δ := by positivity
  have hY : 0 < K ^ α := Real.rpow_pos_of_pos hK α
  have hD' := hD.ne'
  have hE' := hE.ne'
  have e1 : β * b * δ = α * β * δ / (1 - β * (1 - δ) - α * β * δ) := by
    simp only [b]; field_simp
  have e2 : 1 + β * b * δ = (1 - β * (1 - δ)) / (1 - β * (1 - δ) - α * β * δ) := by
    rw [e1]; field_simp; ring
  have hs : β * b * δ / (1 + β * b * δ) = s := by
    rw [e2, e1]; simp only [s]; field_simp
  have hbD : b * (1 - β * (1 - δ) - α * β * δ) = α := by simp only [b]; field_simp
  have ea : a * (1 - β) = Real.log (1 - s) + β * b * δ * Real.log s := by
    simp only [a]; field_simp
  clear_value a b s
  have hs0 : 0 < s := by rw [← hs]; positivity
  have hs1 : s < 1 := by rw [← hs, div_lt_one (by positivity)]; linarith
  have hlogT : ∀ I, 0 < I → Real.log (K ^ (1 - δ) * I ^ δ) =
      (1 - δ) * Real.log K + δ * Real.log I := fun I hI => by
    rw [Real.log_mul (Real.rpow_pos_of_pos hK _).ne' (Real.rpow_pos_of_pos hI _).ne',
      Real.log_rpow hK, Real.log_rpow hI]
  have hmax := fun (I : ℝ) (h0 : 0 < I) (h1 : I < K ^ α) =>
    AKMM.DynamicOptimization.vfe_log_max hY hB h0 h1
  have hsY : β * b * δ * K ^ α / (1 + β * b * δ) = s * K ^ α := by rw [← hs]; ring
  have hval : Real.log (K ^ α - s * K ^ α) + β * b * δ * Real.log (s * K ^ α) +
      β * (a + b * (1 - δ) * Real.log K) = a + b * Real.log K := by
    have e3 : K ^ α - s * K ^ α = (1 - s) * K ^ α := by ring
    rw [e3, Real.log_mul (by linarith) hY.ne', Real.log_mul hs0.ne' hY.ne', Real.log_rpow hK]
    have eb : α + β * b * δ * α + β * b * (1 - δ) = b := by linarith [hbD]
    linear_combination (-1 : ℝ) * ea + Real.log K * eb
  refine ⟨fun I hI => ?_, ?_⟩
  · have h1 := hmax I hI.1 hI.2
    rw [hsY] at h1
    rw [hlogT I hI.1]
    linarith [hval]
  · rw [hlogT _ (mul_pos hs0 hY)]
    linarith [hval]

/-- HM, p. 22 and Problem 1.3, parts 2–4: **the Hercowitz–Sampson policies.** With investment
`I = sK^α`, `s = αβδ/(1 − β(1 − δ))`, next period's capital is `K′ = k₀K^{k₁}` with
`k₀ = s^δ = (αβδ/(1 − β(1 − δ)))^δ`, `k₁ = 1 − δ + αδ`, and consumption is
`C = c₀K^{c₁} = (1 − k₀^{1/δ})K^α` with `c₀ = 1 − s`, `c₁ = α`. -/
theorem hs_policy {α β δ K : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ)
    (hK : 0 < K) :
    let s := α * β * δ / (1 - β * (1 - δ))
    K ^ (1 - δ) * (s * K ^ α) ^ δ = s ^ δ * K ^ (1 - δ + α * δ) ∧
      K ^ α - s * K ^ α = (1 - (s ^ δ) ^ (1 / δ)) * K ^ α := by
  intro s
  have hE : 0 < 1 - β * (1 - δ) := by nlinarith
  have hs0 : 0 < s := by positivity
  refine ⟨?_, ?_⟩
  · rw [Real.mul_rpow hs0.le (Real.rpow_nonneg hK.le _), ← Real.rpow_mul hK.le,
      Real.rpow_add hK]
    ring
  · rw [← Real.rpow_mul hs0.le, mul_one_div_cancel hδ0.ne', Real.rpow_one]
    ring

/-! ### Isoelastic utility: the maximisation step -/

/-- HM, §1.3.5, pp. 22–23: **the isoelastic maximisation.** For `η > 0`, `η ≠ 1`, `Y > 0`,
`0 < s < 1` and `P = (s/(1 − s))^η`, the function `(Y − k)^{1−η}/(1 − η) + P k^{1−η}/(1 − η)` is
maximised on `(0, Y)` at `k = sY`, and its maximum is `(1 − s)^{−η}Y^{1−η}/(1 − η)`. -/
theorem an_ces_max {η Y P s : ℝ} (hη0 : 0 < η) (hη1 : η ≠ 1) (hY : 0 < Y) (hs0 : 0 < s)
    (hs1 : s < 1) (hP : P = (s / (1 - s)) ^ η) :
    (∀ k ∈ Set.Ioo 0 Y, (Y - k) ^ (1 - η) / (1 - η) + P * (k ^ (1 - η) / (1 - η)) ≤
      (Y - s * Y) ^ (1 - η) / (1 - η) + P * ((s * Y) ^ (1 - η) / (1 - η))) ∧
    (Y - s * Y) ^ (1 - η) / (1 - η) + P * ((s * Y) ^ (1 - η) / (1 - η)) =
      (1 - s) ^ (-η) * Y ^ (1 - η) / (1 - η) := by
  have hx : (1 : ℝ) - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη1)
  have h1s : 0 < 1 - s := by linarith
  have hP0 : 0 < P := by rw [hP]; exact Real.rpow_pos_of_pos (div_pos hs0 h1s) _
  set φ : ℝ → ℝ := fun k => (Y - k) ^ (1 - η) / (1 - η) + P * (k ^ (1 - η) / (1 - η)) with hφ
  set φ' : ℝ → ℝ := fun k => -(Y - k) ^ (-η) + P * k ^ (-η) with hφ'
  have hd : ∀ k ∈ Set.Ioo 0 Y, HasDerivAt φ (φ' k) k := by
    intro k hk
    have hYk : 0 < Y - k := sub_pos.2 hk.2
    have h1 : HasDerivAt (fun k => Y - k) (-1) k := by
      simpa using (hasDerivAt_id k).const_sub Y
    have h2 := (h1.rpow_const (p := 1 - η) (Or.inl hYk.ne')).div_const (1 - η)
    have h3 := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hk.1.ne')).div_const
      (1 - η)).const_mul P
    convert h2.add h3 using 1
    simp only [hφ', sub_sub_cancel_left]
    field_simp
  have hconc : ConcaveOn ℝ (Set.Ioo 0 Y) φ := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ioo 0 Y)
      (fun k hk => (hd k hk).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]
      exact fun k hk => (hd k hk).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro a ha b hb hab
      rw [(hd a ha).deriv, (hd b hb).deriv]
      simp only [hφ']
      have e1 : (Y - b) ^ (-η) ≥ (Y - a) ^ (-η) :=
        Real.rpow_le_rpow_of_nonpos (sub_pos.2 hb.2) (by linarith) (by linarith)
      have e2 : b ^ (-η) ≤ a ^ (-η) := Real.rpow_le_rpow_of_nonpos ha.1 hab (by linarith)
      nlinarith
  have hsY : s * Y ∈ Set.Ioo 0 Y := ⟨mul_pos hs0 hY, by nlinarith⟩
  have hzero : φ' (s * Y) = 0 := by
    simp only [hφ', hP]
    have e1 : Y - s * Y = (1 - s) * Y := by ring
    rw [e1, Real.div_rpow hs0.le h1s.le, Real.mul_rpow h1s.le hY.le, Real.mul_rpow hs0.le hY.le,
      Real.rpow_neg h1s.le, Real.rpow_neg hs0.le]
    have : s ^ η ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
    field_simp
    ring
  refine ⟨fun k hk => ?_, ?_⟩
  · have := DPExtensions.EulerTransversality.concave_tangent hconc hsY hk (hd _ hsY)
    rw [hzero, zero_mul, add_zero] at this
    exact this
  · have e1 : Y - s * Y = (1 - s) * Y := by ring
    have hx' : (1 : ℝ) - η = 1 + -η := by ring
    have ha : (1 - s) ^ (1 - η) = (1 - s) * (1 - s) ^ (-η) := by
      rw [hx', Real.rpow_add h1s, Real.rpow_one]
    have hb : s ^ (1 - η) = s * s ^ (-η) := by
      rw [hx', Real.rpow_add hs0, Real.rpow_one]
    have hc : s ^ η * s ^ (-η) = 1 := by
      rw [← Real.rpow_add hs0, add_neg_cancel, Real.rpow_zero]
    have hPe : P = s ^ η * (1 - s) ^ (-η) := by
      rw [hP, Real.div_rpow hs0.le h1s.le, div_eq_mul_inv, ← Real.rpow_neg h1s.le]
    have hPs : P * s ^ (1 - η) = s * (1 - s) ^ (-η) := by
      rw [hPe, hb]; linear_combination (s * (1 - s) ^ (-η)) * hc
    have h2 : P * (s ^ (1 - η) * Y ^ (1 - η) / (1 - η)) =
        s * (1 - s) ^ (-η) * Y ^ (1 - η) / (1 - η) := by rw [← hPs]; ring
    rw [e1, Real.mul_rpow h1s.le hY.le, Real.mul_rpow hs0.le hY.le, ha, h2]
    ring

/-- HM, p. 23 (and Problem 1.4): **the Benhabib–Rustichini savings rate.** Let `η = ε > 0`,
`η ≠ 1`, `0 < β < 1`, output `Y = (a₁K₁^{1−η} + a₂K₂^{1−η} + e)^{1/(1−η)}` (`e = a₃L^{1−η}` is
the labour term; `e = 0` in Problem 1.4), `K₂′ = δK₁`, `K₁′ = Y − C`. If
`s^η = βa₁ + β²a₂δ^{1−η}` with `0 < s < 1`, then with `Q = (1 − s)^{−η}a₂`,
`P = (1 − s)^{−η}a₁ + βQδ^{1−η}`, `R = (1 − s)^{−η}e/(1 − β)`, the function
`V(K₁, K₂) = (PK₁^{1−η} + QK₂^{1−η} + R)/(1 − η)` solves the Bellman equation, the maximum being
attained at `K₁′ = sY`. -/
theorem br_bellman {η β δ a₁ a₂ e s K₁ K₂ : ℝ} (hη0 : 0 < η) (hη1 : η ≠ 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hδ : 0 < δ) (hs0 : 0 < s) (hs1 : s < 1)
    (hsη : s ^ η = β * a₁ + β ^ 2 * a₂ * δ ^ (1 - η)) (hK₁ : 0 < K₁)
    (hX : 0 < a₁ * K₁ ^ (1 - η) + a₂ * K₂ ^ (1 - η) + e) :
    let Y := (a₁ * K₁ ^ (1 - η) + a₂ * K₂ ^ (1 - η) + e) ^ (1 / (1 - η))
    let Q := (1 - s) ^ (-η) * a₂
    let P := (1 - s) ^ (-η) * a₁ + β * Q * δ ^ (1 - η)
    let R := (1 - s) ^ (-η) * e / (1 - β)
    let V := fun k₁ k₂ : ℝ => (P * k₁ ^ (1 - η) + Q * k₂ ^ (1 - η) + R) / (1 - η)
    (∀ k ∈ Set.Ioo 0 Y, (Y - k) ^ (1 - η) / (1 - η) + β * V k (δ * K₁) ≤ V K₁ K₂) ∧
      (Y - s * Y) ^ (1 - η) / (1 - η) + β * V (s * Y) (δ * K₁) = V K₁ K₂ := by
  intro Y Q P R V
  have hx : (1 : ℝ) - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη1)
  have h1β : (1 : ℝ) - β ≠ 0 := by linarith
  have h1s : 0 < 1 - s := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hX _
  have hYx : Y ^ (1 - η) = a₁ * K₁ ^ (1 - η) + a₂ * K₂ ^ (1 - η) + e := by
    simp only [Y]
    rw [← Real.rpow_mul hX.le, one_div_mul_cancel hx, Real.rpow_one]
  have hβP : β * P = (s / (1 - s)) ^ η := by
    simp only [P, Q]
    rw [Real.div_rpow hs0.le h1s.le, hsη, Real.rpow_neg h1s.le]
    field_simp
  have hR : R * (1 - β) = (1 - s) ^ (-η) * e := by
    simp only [R]; field_simp
  have hPdef : P = (1 - s) ^ (-η) * a₁ + β * Q * δ ^ (1 - η) := rfl
  have hQdef : Q = (1 - s) ^ (-η) * a₂ := rfl
  clear_value Y P Q R
  obtain ⟨hmax, hval⟩ := an_ces_max hη0 hη1 hY hs0 hs1 hβP
  have hδK : (δ * K₁) ^ (1 - η) = δ ^ (1 - η) * K₁ ^ (1 - η) :=
    Real.mul_rpow hδ.le hK₁.le
  have hVrhs : ∀ k, (Y - k) ^ (1 - η) / (1 - η) + β * V k (δ * K₁) =
      (Y - k) ^ (1 - η) / (1 - η) + β * P * (k ^ (1 - η) / (1 - η)) +
        β * (Q * (δ ^ (1 - η) * K₁ ^ (1 - η)) + R) / (1 - η) := fun k => by
    simp only [V, hδK]; ring
  have hnum : (1 - s) ^ (-η) * (a₁ * K₁ ^ (1 - η) + a₂ * K₂ ^ (1 - η) + e) +
      β * (Q * (δ ^ (1 - η) * K₁ ^ (1 - η)) + R) = P * K₁ ^ (1 - η) + Q * K₂ ^ (1 - η) + R := by
    rw [hPdef, hQdef]; linear_combination (-1 : ℝ) * hR
  have hfinal : (1 - s) ^ (-η) * Y ^ (1 - η) / (1 - η) +
      β * (Q * (δ ^ (1 - η) * K₁ ^ (1 - η)) + R) / (1 - η) = V K₁ K₂ := by
    simp only [V]
    rw [hYx, ← hnum]
    ring
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hVrhs, ← hfinal, ← hval]
    have := hmax k hk
    linarith
  · rw [hVrhs, ← hfinal, ← hval]

/-- HM, p. 23: **the Antony–Maußner savings rate**, corrected. Let `ε > 0`, `ε ≠ 1`,
`0 < β < 1`, `0 < δ < 1`, output `Y = (bL^{1−ε} + (1 − b)K^{1−ε})^{1/(1−ε)}`, the transition
`K′^{1−ε} = (1 − δ)K^{1−ε} + δI^{1−ε}` and utility `C^{1−ε}/(1 − ε)` (`η = ε`). If
`s^ε = (1 − b)βδ/(1 − β(1 − δ))` with `0 < s < 1`, then with `B = (1 − s)^{−ε}(1 − b)/(1 −
β(1 − δ))` and `D = (1 − s)^{−ε}bL^{1−ε}/(1 − β)`, `V(K) = (BK^{1−ε} + D)/(1 − ε)` solves the
Bellman equation, the maximum being attained at `I = sY`. -/
theorem am_bellman {ε β δ b L s K : ℝ} (hε0 : 0 < ε) (hε1 : ε ≠ 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hδ0 : 0 < δ) (hs0 : 0 < s) (hs1 : s < 1)
    (hsε : s ^ ε = (1 - b) * β * δ / (1 - β * (1 - δ)))
    (hX : 0 < b * L ^ (1 - ε) + (1 - b) * K ^ (1 - ε)) :
    let Y := (b * L ^ (1 - ε) + (1 - b) * K ^ (1 - ε)) ^ (1 / (1 - ε))
    let B := (1 - s) ^ (-ε) * (1 - b) / (1 - β * (1 - δ))
    let D := (1 - s) ^ (-ε) * (b * L ^ (1 - ε)) / (1 - β)
    let V := fun x : ℝ => (B * x + D) / (1 - ε)
    (∀ I ∈ Set.Ioo 0 Y, (Y - I) ^ (1 - ε) / (1 - ε) +
        β * V ((1 - δ) * K ^ (1 - ε) + δ * I ^ (1 - ε)) ≤ V (K ^ (1 - ε))) ∧
      (Y - s * Y) ^ (1 - ε) / (1 - ε) +
        β * V ((1 - δ) * K ^ (1 - ε) + δ * (s * Y) ^ (1 - ε)) = V (K ^ (1 - ε)) := by
  intro Y B D V
  have hx : (1 : ℝ) - ε ≠ 0 := sub_ne_zero.2 (Ne.symm hε1)
  have h1β : (1 : ℝ) - β ≠ 0 := by linarith
  have h1s : 0 < 1 - s := by linarith
  have hE : 0 < 1 - β * (1 - δ) := by nlinarith
  have hE' := hE.ne'
  have hY : 0 < Y := Real.rpow_pos_of_pos hX _
  have hYx : Y ^ (1 - ε) = b * L ^ (1 - ε) + (1 - b) * K ^ (1 - ε) := by
    simp only [Y]
    rw [← Real.rpow_mul hX.le, one_div_mul_cancel hx, Real.rpow_one]
  have hβB : β * B * δ = (s / (1 - s)) ^ ε := by
    simp only [B]
    rw [Real.div_rpow hs0.le h1s.le, hsε, Real.rpow_neg h1s.le]
    field_simp
  have hB : B * (1 - β * (1 - δ)) = (1 - s) ^ (-ε) * (1 - b) := by
    simp only [B]; field_simp
  have hD : D * (1 - β) = (1 - s) ^ (-ε) * (b * L ^ (1 - ε)) := by
    simp only [D]; field_simp
  clear_value Y B D
  obtain ⟨hmax, hval⟩ := an_ces_max hε0 hε1 hY hs0 hs1 hβB
  have hVrhs : ∀ I, (Y - I) ^ (1 - ε) / (1 - ε) +
      β * V ((1 - δ) * K ^ (1 - ε) + δ * I ^ (1 - ε)) =
      (Y - I) ^ (1 - ε) / (1 - ε) + β * B * δ * (I ^ (1 - ε) / (1 - ε)) +
        β * (B * ((1 - δ) * K ^ (1 - ε)) + D) / (1 - ε) := fun I => by
    simp only [V]; ring
  have hnum : (1 - s) ^ (-ε) * (b * L ^ (1 - ε) + (1 - b) * K ^ (1 - ε)) +
      β * (B * ((1 - δ) * K ^ (1 - ε)) + D) = B * K ^ (1 - ε) + D := by
    linear_combination (-1 : ℝ) * hD + (-K ^ (1 - ε)) * hB
  have hfinal : (1 - s) ^ (-ε) * Y ^ (1 - ε) / (1 - ε) +
      β * (B * ((1 - δ) * K ^ (1 - ε)) + D) / (1 - ε) = V (K ^ (1 - ε)) := by
    simp only [V]
    rw [hYx, ← hnum]
    ring
  refine ⟨fun I hI => ?_, ?_⟩
  · rw [hVrhs, ← hfinal, ← hval]
    have := hmax I hI
    linarith
  · rw [hVrhs, ← hfinal, ← hval]

/-- HM, p. 23: the series in the Antony–Maußner savings rate, with the exponents placed
correctly: `∑_{j≥1} (1 − b)δ(1 − δ)^{j−1}βʲ = (1 − b)βδ/(1 − β(1 − δ))` for `0 ≤ β < 1`,
`0 ≤ δ ≤ 1`. -/
theorem am_series {β δ b : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    HasSum (fun j : ℕ => (1 - b) * δ * (1 - δ) ^ j * β ^ (j + 1))
      ((1 - b) * β * δ / (1 - β * (1 - δ))) := by
  have hq0 : 0 ≤ β * (1 - δ) := mul_nonneg hβ0 (by linarith)
  have hq1 : β * (1 - δ) < 1 := by nlinarith
  have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left ((1 - b) * δ * β)
  have hne : 1 - β * (1 - δ) ≠ 0 := by linarith
  convert h using 1
  · funext j; rw [mul_pow, pow_succ]; ring
  · field_simp

/-- HM, p. 23: **the printed Antony–Maußner savings rate is wrong.** The book prints
`s^ε = ∑_{j≥1}(1 − b)(1 − δ)δ^{j−1}βʲ`, with `δ` and `1 − δ` swapped. At `β = 1/2`, `δ = 1/4`,
`b = 1/2` the printed series sums to `3/14`, while the savings rate that solves the model has
`s^ε = 1/10` (`am_bellman`, `am_series`). -/
theorem am_printed_false :
    HasSum (fun j : ℕ => (1 - 1 / 2 : ℝ) * (1 - 1 / 4) * (1 / 4) ^ j * (1 / 2) ^ (j + 1))
      (3 / 14) ∧
    HasSum (fun j : ℕ => (1 - 1 / 2 : ℝ) * (1 / 4) * (1 - 1 / 4) ^ j * (1 / 2) ^ (j + 1))
      (1 / 10) ∧ (3 / 14 : ℝ) ≠ 1 / 10 := by
  refine ⟨?_, ?_, by norm_num⟩
  · have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num : (1 / 8 : ℝ) < 1)).mul_left ((1 - 1 / 2 : ℝ) * (1 - 1 / 4) * (1 / 2))
    convert h using 1
    · funext j
      rw [show (1 / 8 : ℝ) = 1 / 4 * (1 / 2) by norm_num, mul_pow, pow_succ]
      ring
    · norm_num
  · have h := am_series (b := 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)
    convert h using 1
    norm_num

/-! ### The linear-quadratic model -/

/-- HM, (1.22b), p. 24: with `u(C) = u₁C − u₂C²/2` (`u′(C) = u₁ − u₂C`) and `f(K) = AK`, the
Euler equation `u′(C_t) = βAu′(C_{t+1})` is equivalent to
`C_{t+1} = (u₁/u₂)(1 − 1/(βA)) + C_t/(βA)`. -/
theorem eq_1_22b {u₁ u₂ β A Ct Ct1 : ℝ} (hu₂ : 0 < u₂) (hβ : 0 < β) (hA : 0 < A) :
    u₁ - u₂ * Ct = β * A * (u₁ - u₂ * Ct1) ↔
      Ct1 = u₁ / u₂ * (1 - 1 / (β * A)) + 1 / (β * A) * Ct := by
  have hβA : 0 < β * A := mul_pos hβ hA
  have hu : u₂ ≠ 0 := hu₂.ne'
  have hT : u₂ * (β * A) * (u₁ / u₂ * (1 - 1 / (β * A)) + 1 / (β * A) * Ct) =
      u₁ * (β * A) - u₁ + u₂ * Ct := by field_simp
  constructor <;> intro h
  · apply mul_left_cancel₀ (mul_ne_zero hu hβA.ne')
    rw [hT]; linear_combination h
  · rw [h]; field_simp; ring

/-- HM, (1.23), p. 24: **undetermined coefficients in the LQ model.** The guess `C = c₁ + c₂K`
satisfies (1.22b) along (1.22a) for every `K` iff `c₂(A − c₂) = c₂/(βA)` (the `K` coefficient)
and (1.23a) `0 = c₁(1 − c₂ − 1/(βA)) − (u₁/u₂)(1 − 1/(βA))`. The first condition has the two
roots `c₂ = 0` and (1.23b) `c₂ = A − 1/(βA)`; the book reports only the second. -/
theorem eq_1_23 {u₁ u₂ β A c₁ c₂ : ℝ} :
    ((∀ K, c₁ + c₂ * (A * K - c₁ - c₂ * K) = u₁ / u₂ * (1 - 1 / (β * A)) +
        1 / (β * A) * (c₁ + c₂ * K)) ↔
      ((c₂ = 0 ∨ c₂ = A - 1 / (β * A)) ∧
        0 = c₁ * (1 - c₂ - 1 / (β * A)) - u₁ / u₂ * (1 - 1 / (β * A)))) := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have hc : c₂ * (A - c₂ - 1 / (β * A)) = 0 := by linear_combination h1 - h0
    refine ⟨?_, by linear_combination -h0⟩
    rcases mul_eq_zero.1 hc with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro ⟨hc2, hc1⟩ K
    have hc : c₂ * (A - c₂ - 1 / (β * A)) = 0 := by
      rcases hc2 with h | h <;> rw [h] <;> ring
    linear_combination -hc1 + K * hc

/-- HM, p. 24: **the LQ policy and steady state.** With `c₂ = A − 1/(βA)` and
`c₁ = (u₁/u₂)(1 − 1/(βA))/(1 − A)` (`A ≠ 1`, from (1.23a)), the capital policy is
`h(K) = AK − c₁ − c₂K = K/(βA) − c₁`; its fixed point is `K* = c₁/(1/(βA) − 1)` (`βA ≠ 1`), and
consumption there is `C* = c₁ + c₂K* = u₁/u₂`. -/
theorem lq_steady {u₁ u₂ β A : ℝ} (hu₂ : 0 < u₂) (hβ : 0 < β) (hA : 0 < A) (hA1 : A ≠ 1)
    (hβA : β * A ≠ 1) :
    let c₂ := A - 1 / (β * A)
    let c₁ := u₁ / u₂ * (1 - 1 / (β * A)) / (1 - A)
    let Ks := c₁ / (1 / (β * A) - 1)
    (0 = c₁ * (1 - c₂ - 1 / (β * A)) - u₁ / u₂ * (1 - 1 / (β * A))) ∧
      (∀ K, A * K - c₁ - c₂ * K = 1 / (β * A) * K - c₁) ∧
      1 / (β * A) * Ks - c₁ = Ks ∧ c₁ + c₂ * Ks = u₁ / u₂ := by
  intro c₂ c₁ Ks
  have h1A : 1 - A ≠ 0 := sub_ne_zero.2 (Ne.symm hA1)
  have hq : 1 / (β * A) - 1 ≠ 0 := by
    rw [sub_ne_zero, Ne, div_eq_one_iff_eq (mul_pos hβ hA).ne']; exact fun h => hβA h.symm
  have hβA0 : β * A ≠ 0 := (mul_pos hβ hA).ne'
  refine ⟨?_, fun K => by simp only [c₂]; ring, ?_, ?_⟩
  · simp only [c₁, c₂]; field_simp; ring
  · simp only [Ks]; field_simp; ring
  · simp only [Ks, c₁, c₂]
    have hu : u₂ ≠ 0 := hu₂.ne'
    have hq' : 1 - β * A ≠ 0 := fun h => hβA (by linarith)
    field_simp
    ring

/-- HM, p. 24: **convergence in the LQ model.** If `A > 1/β` (`0 < β`), then from any `K₀` the
capital stock under `K_{t+1} = K_t/(βA) − c₁` converges to `K* = c₁/(1/(βA) − 1)`; consumption
`C_t = c₁ + c₂K_t` converges to `c₁ + c₂K*`, and if the latter equals the bliss level `u₁/u₂`
the transversality condition `βᵗu′(C_t)K_{t+1} → 0` holds. -/
theorem lq_converges {u₁ u₂ β A c₁ c₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hA : 1 / β < A)
    {K : ℕ → ℝ} (hK : ∀ t, K (t + 1) = 1 / (β * A) * K t - c₁)
    (hCs : c₁ + c₂ * (c₁ / (1 / (β * A) - 1)) = u₁ / u₂) (hu₂ : 0 < u₂) :
    Tendsto K atTop (𝓝 (c₁ / (1 / (β * A) - 1))) ∧
      Tendsto (fun t => c₁ + c₂ * K t) atTop (𝓝 (u₁ / u₂)) ∧
      Tendsto (fun t => β ^ t * (u₁ - u₂ * (c₁ + c₂ * K t)) * K (t + 1)) atTop (𝓝 0) := by
  have hA0 : 0 < A := lt_trans (by positivity) hA
  have hβA : 1 < β * A := by rwa [div_lt_iff₀ hβ0, mul_comm] at hA
  set q := 1 / (β * A) with hqdef
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hqdef, div_lt_one (by positivity)]; exact hβA
  set Ks := c₁ / (q - 1) with hKs
  have hfix : q * Ks - c₁ = Ks := by
    rw [hKs]; field_simp [(by linarith : q - 1 ≠ 0)]; ring
  have herr : ∀ t, K t - Ks = q ^ t * (K 0 - Ks) := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [hK, pow_succ, mul_comm (q ^ t) q, mul_assoc, ← ih]; linarith [hfix]
  have hKlim : Tendsto K atTop (𝓝 Ks) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const (K 0 - Ks)).add_const
      Ks
    rw [zero_mul, zero_add] at h
    exact h.congr fun t => by rw [← herr]; ring
  have hClim : Tendsto (fun t => c₁ + c₂ * K t) atTop (𝓝 (u₁ / u₂)) := by
    rw [← hCs]; exact tendsto_const_nhds.add (hKlim.const_mul c₂)
  refine ⟨hKlim, hClim, ?_⟩
  have hmu : Tendsto (fun t => u₁ - u₂ * (c₁ + c₂ * K t)) atTop (𝓝 (u₁ - u₂ * (u₁ / u₂))) :=
    tendsto_const_nhds.sub (hClim.const_mul u₂)
  rw [mul_div_cancel₀ _ hu₂.ne', sub_self] at hmu
  have hb := tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
  have := (hb.mul hmu).mul (hKlim.comp (tendsto_add_atTop_nat 1))
  simpa using this

end HM.BasicModels
