/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMBasicModels.Decentralized

/-!
# The benchmark business cycle model and Euler equation residuals

HM, §1.6–1.7, pp. 47–67: Example 1.6.1 with `Y = ZK^α(AL)^{1−α}`, `A_{t+1} = aA_t`, utility
`C^{1−η}(1 − L)^{θ(1−η)}/(1 − η)`.

* **Firm** (p. 49): `∂Y/∂K = αY/K` and `∂Y/∂(AL) = (1 − α)Y/(AL)`, so
  `w = (1 − α)(Y/A)/L`, `r = αY/K` (`ex_1_6_1_firm`).
* **The scaled system (1.64)** from (1.63) (`eq_1_64a`, `eq_1_64b`, `eq_1_64cde`, `eq_1_64fg`,
  `eq_1_64h`).
* **The stationary solution (1.65a)–(1.65d)** (`eq_1_65`) and its uniqueness (`eq_1_65_unique`).
  The text says "solve the third equation (1.65b) for `L`"; the equation for `L` is (1.65c).
* **Labour market** (pp. 61–62): `w = θλ^{−1/η}(1 − L)^{θ(1−η)/η − 1}` (`bm_labour_supply`), upward
  sloping iff `η > θ/(1 + θ)` (`bm_labour_supply_slope`); labour demand
  `w = (1 − α)Zk^αL^{−α}` from (1.64c)–(1.64d) (the text cites (1.64h)) is downward sloping
  (`bm_labour_demand`).
* **(1.66)** (p. 52): with `ln Z_{t+1} − ln Z_t = a + ε_t`, the policy `K_{t+1} = αβZ_tK_t^α`
  gives `ln K_{t+1} − ln K_t = a + α(ln K_t − ln K_{t−1}) + ε_{t−1}` (`eq_1_66`); the book prints
  `ε_t`, which is the same process only if `ε_t = ε_{t−1}` (`eq_1_66_printed`).
* **Euler equation residuals (1.67)** (p. 67): with `u′` positive and strictly decreasing,
  `R(K) = 0` iff `R̃(K) = 0` (`eq_1_67`); for CRRA `u′(C) = C^{−η}`,
  `1 + R̃ = (1 − R)^{−1/η}` (`eq_1_67_crra`).
-/

namespace HM.BasicModels

open Filter Topology

/-- HM, Example 1.6.1, p. 49: **the firm's first-order conditions.** For
`Y = ZK^α(AL)^{1−α}` (`K, AL > 0`), `∂Y/∂K = αY/K` and `∂Y/∂(AL) = (1 − α)Y/(AL)`, so the
real wage per efficiency unit is `w = (1 − α)(Y/A)/L` and the rental rate `r = αY/K`. -/
theorem ex_1_6_1_firm {α Z K N : ℝ} (hK : 0 < K) (hN : 0 < N) :
    HasDerivAt (fun k => Z * k ^ α * N ^ (1 - α)) (α * (Z * K ^ α * N ^ (1 - α)) / K) K ∧
      HasDerivAt (fun n => Z * K ^ α * n ^ (1 - α))
        ((1 - α) * (Z * K ^ α * N ^ (1 - α)) / N) N := by
  constructor
  · have := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).const_mul Z).mul_const
      (N ^ (1 - α))
    convert this using 1
    rw [Real.rpow_sub_one hK.ne']; ring
  · have := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hN.ne')).const_mul (Z * K ^ α)
    convert this using 1
    rw [Real.rpow_sub_one hN.ne']; ring

/-- HM, (1.64a), p. 49: in stationary variables `c = C/A`, `λ = A^ηΛ` (`A > 0`), (1.63a)
`C^{−η}(1 − L)^{θ(1−η)} = Λ` is equivalent to `c^{−η}(1 − L)^{θ(1−η)} = λ`. -/
theorem eq_1_64a {η θ A C L Λ : ℝ} (hA : 0 < A) (hC : 0 < C) :
    C ^ (-η) * (1 - L) ^ (θ * (1 - η)) = Λ ↔
      (C / A) ^ (-η) * (1 - L) ^ (θ * (1 - η)) = A ^ η * Λ := by
  rw [Real.div_rpow hC.le hA.le, Real.rpow_neg hA.le]
  have h1 : A ^ η ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  constructor <;> intro h
  · rw [← h]; field_simp
  · field_simp at h; linarith

/-- HM, (1.64b), p. 50: (1.63a) and (1.63b) `θC^{1−η}(1 − L)^{θ(1−η)−1} = Λ_tw_tA_t` give
`θc = w(1 − L)` with `c = C/A` (`C, A > 0`, `L < 1`). -/
theorem eq_1_64b {η θ A C L Λ w : ℝ} (hA : 0 < A) (hC : 0 < C) (hL : L < 1)
    (h63a : C ^ (-η) * (1 - L) ^ (θ * (1 - η)) = Λ)
    (h63b : θ * C ^ (1 - η) * (1 - L) ^ (θ * (1 - η) - 1) = Λ * w * A) :
    θ * (C / A) = w * (1 - L) := by
  have hx : 0 < 1 - L := by linarith
  rw [← h63a, Real.rpow_sub_one hx.ne', show (1 : ℝ) - η = 1 + -η by ring,
    Real.rpow_add hC, Real.rpow_one] at h63b
  have hP : 0 < C ^ (-η) := Real.rpow_pos_of_pos hC _
  have hQ : 0 < (1 - L) ^ (θ * (1 + -η)) := Real.rpow_pos_of_pos hx _
  have h2 : θ * C = w * A * (1 - L) := by
    field_simp at h63b; linarith
  field_simp
  linarith

/-- HM, (1.64c)–(1.64e), p. 50: with `y = Y/A`, `k = K/A`, `Y = ZK^α(AL)^{1−α}` becomes
`y = Zk^αL^{1−α}`, the wage `w = (1 − α)(Y/A)/L = (1 − α)y/L` and `r = αY/K = αy/k`. -/
theorem eq_1_64cde {α Z A K L : ℝ} (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) :
    Z * K ^ α * (A * L) ^ (1 - α) / A = Z * (K / A) ^ α * L ^ (1 - α) ∧
      α * (Z * K ^ α * (A * L) ^ (1 - α)) / K =
        α * (Z * K ^ α * (A * L) ^ (1 - α) / A) / (K / A) := by
  refine ⟨?_, by field_simp⟩
  rw [Real.mul_rpow hA.le hL.le, Real.div_rpow hK.le hA.le]
  have h1 : A ^ α ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  have h2 : A ^ (1 - α) = A / A ^ α := by
    rw [Real.rpow_sub hA, Real.rpow_one]
  rw [h2]
  field_simp

/-- HM, (1.64f)–(1.64g), p. 50: the budget at equality `I + C = wAL + rK + D` with profits
`D = Y − rK − wAL` (1.62) gives `Y = C + I`, and `K_{t+1} − (1 − δ)K_t = I_t` with
`A_{t+1} = aA_t` gives `ak_{t+1} − (1 − δ)k_t = i_t` (`a, A_t > 0`). -/
theorem eq_1_64fg {Y C I w A L r K D a δ At Kt Kt1 It : ℝ} (ha : 0 < a) (hAt : 0 < At)
    (hbud : I + C = w * A * L + r * K + D) (hD : D = Y - r * K - w * A * L)
    (hK : Kt1 - (1 - δ) * Kt = It) :
    Y = C + I ∧ a * (Kt1 / (a * At)) - (1 - δ) * (Kt / At) = It / At := by
  have ha' := ha.ne'
  refine ⟨by rw [hD] at hbud; linarith, ?_⟩
  rw [← hK]
  field_simp

/-- HM, (1.64h), p. 50: in stationary variables `λ_t = A_t^ηΛ_t`, `A_{t+1} = aA_t`, the Euler
equation (1.63c) `Λ_t = βE_tΛ_{t+1}(1 − δ + r_{t+1})` (a finite expectation `∑_j p_j`) becomes
`λ_t = βa^{−η}E_tλ_{t+1}(1 − δ + r_{t+1})`. -/
theorem eq_1_64h {ι : Type*} [Fintype ι] {η β δ a At Λt : ℝ} {p Λ1 r1 : ι → ℝ} (ha : 0 < a)
    (hAt : 0 < At) (h63c : Λt = β * ∑ j, p j * (Λ1 j * (1 - δ + r1 j))) :
    At ^ η * Λt = β * a ^ (-η) * ∑ j, p j * ((a * At) ^ η * Λ1 j * (1 - δ + r1 j)) := by
  rw [h63c, Real.mul_rpow ha.le hAt.le, Real.rpow_neg ha.le]
  have h1 : a ^ η ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have e : ∑ j, p j * (a ^ η * At ^ η * Λ1 j * (1 - δ + r1 j)) =
      a ^ η * At ^ η * ∑ j, p j * (Λ1 j * (1 - δ + r1 j)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  field_simp

/-- HM, (1.65a)–(1.65d), pp. 50–51: **the stationary solution.** In a deterministic steady state
of (1.64) (`Z = 1`, `k, L, c > 0`, `L < 1`, `α ∈ (0, 1)`, `θ > 0`):
(1.65a) `y/k = (a^η − β(1 − δ))/(αβ)`, (1.65b) `c/k = y/k − (a − 1 + δ)`,
(1.65c) `L/(1 − L) = ((1 − α)/θ)(y/k)/(c/k)`, (1.65d) `k/L = (y/k)^{1/(α−1)}`. -/
theorem eq_1_65 {α β δ η θ a y k c i L w r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (ha : 0 < a) (hθ : 0 < θ) (hk : 0 < k) (hL0 : 0 < L) (hL1 : L < 1) (hc : 0 < c)
    (h64b : θ * c = w * (1 - L)) (h64c : y = k ^ α * L ^ (1 - α)) (h64d : w = (1 - α) * y / L)
    (h64e : r = α * y / k) (h64f : y = c + i) (h64g : a * k = (1 - δ) * k + i)
    (h64h : 1 = β * a ^ (-η) * (1 - δ + r)) :
    y / k = (a ^ η - β * (1 - δ)) / (α * β) ∧ c / k = y / k - (a - 1 + δ) ∧
      L / (1 - L) = (1 - α) / θ * ((y / k) / (c / k)) ∧ k / L = (y / k) ^ (1 / (α - 1)) := by
  have hx : 0 < 1 - L := by linarith
  have haη : a ^ (-η) * a ^ η = 1 := by rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
  have hkL : 0 < k / L := div_pos hk hL0
  have hyk : y / k = (k / L) ^ (α - 1) := by
    rw [h64c, Real.div_rpow hk.le hL0.le, Real.rpow_sub_one hk.ne', Real.rpow_sub_one hL0.ne',
      Real.rpow_sub hL0, Real.rpow_one]
    have : L ^ α ≠ 0 := (Real.rpow_pos_of_pos hL0 _).ne'
    have : k ^ α ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h64e] at h64h
    have h1 : a ^ η = β * (1 - δ + α * y / k) := by
      have := congrArg (· * a ^ η) h64h
      rw [one_mul, show β * a ^ (-η) * (1 - δ + α * y / k) * a ^ η =
        β * (1 - δ + α * y / k) * (a ^ (-η) * a ^ η) by ring, haη, mul_one] at this
      exact this
    rw [h1]; field_simp; ring
  · have : i = (a - 1 + δ) * k := by linarith
    rw [h64f, this]; field_simp; ring
  · rw [h64d] at h64b
    field_simp
    field_simp at h64b
    linarith
  · rw [hyk, ← Real.rpow_mul hkL.le, mul_one_div_cancel (by linarith : α - 1 ≠ 0),
      Real.rpow_one]

/-- HM, p. 51: **the stationary hours are unique**: `L ↦ L/(1 − L)` is injective on `(0, 1)`,
so (1.65c) determines `L` (the book says "(1.65b)"); explicitly `L = x/(1 + x)`. -/
theorem eq_1_65_unique {L L' x : ℝ} (hL1 : L < 1) (hL'1 : L' < 1) (h : L / (1 - L) = x)
    (h' : L' / (1 - L') = x) : L = L' ∧ L = x / (1 + x) := by
  have hx : 0 < 1 - L := by linarith
  have hx' : 0 < 1 - L' := by linarith
  have e1 : L = x * (1 - L) := by rw [← h]; field_simp
  have e2 : L' = x * (1 - L') := by rw [← h']; field_simp
  have h1x : 1 + x ≠ 0 := by
    intro h0
    have : x = -1 := by linarith
    rw [this] at e1; linarith
  refine ⟨?_, ?_⟩
  · have : L * (1 + x) = L' * (1 + x) := by linarith
    exact mul_right_cancel₀ h1x this
  · rw [eq_div_iff h1x]; linarith

/-- HM, p. 61: **the labour supply schedule.** From (1.64a) `c^{−η}(1 − L)^{θ(1−η)} = λ` and
(1.64b) `θc = w(1 − L)` (`c, λ > 0`, `L < 1`, `η > 0`):
`w = θλ^{−1/η}(1 − L)^{θ(1−η)/η − 1}`. -/
theorem bm_labour_supply {η θ c L lam w : ℝ} (hη : 0 < η) (hc : 0 < c) (hL : L < 1)
    (h64a : c ^ (-η) * (1 - L) ^ (θ * (1 - η)) = lam) (h64b : θ * c = w * (1 - L)) :
    w = θ * lam ^ (-1 / η) * (1 - L) ^ (θ * (1 - η) / η - 1) := by
  have hx : 0 < 1 - L := by linarith
  have hc' : c = lam ^ (-1 / η) * (1 - L) ^ (θ * (1 - η) / η) := by
    rw [← h64a, Real.mul_rpow (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hc.le, ← Real.rpow_mul hx.le, show -η * (-1 / η) = 1 by field_simp,
      Real.rpow_one, mul_assoc, ← Real.rpow_add hx,
      show θ * (1 - η) * (-1 / η) + θ * (1 - η) / η = 0 by ring, Real.rpow_zero, mul_one]
  rw [Real.rpow_sub_one hx.ne']
  have : w = θ * c / (1 - L) := by field_simp; linarith
  rw [this, hc']
  ring

/-- HM, p. 61 and footnote 38: **the labour supply schedule slopes upward iff
`η > θ/(1 + θ)`.** For `θ, η > 0` the exponent `θ(1 − η)/η − 1` is negative iff
`η > θ/(1 + θ)`, and then, for `λ > 0`, `L ↦ θλ^{−1/η}(1 − L)^{θ(1−η)/η − 1}` is strictly
increasing on `L < 1`. -/
theorem bm_labour_supply_slope {η θ lam : ℝ} (hη : 0 < η) (hθ : 0 < θ) (hlam : 0 < lam) :
    (θ * (1 - η) / η - 1 < 0 ↔ θ / (1 + θ) < η) ∧
      (θ / (1 + θ) < η → StrictMonoOn
        (fun L => θ * lam ^ (-1 / η) * (1 - L) ^ (θ * (1 - η) / η - 1)) (Set.Iio 1)) := by
  have hiff : θ * (1 - η) / η - 1 < 0 ↔ θ / (1 + θ) < η := by
    rw [sub_neg, div_lt_one hη, div_lt_iff₀ (by linarith)]
    constructor <;> intro h <;> nlinarith
  refine ⟨hiff, fun h L₁ hL₁ L₂ hL₂ hL => ?_⟩
  have he := hiff.2 h
  have hx₂ : 0 < 1 - L₂ := by simp only [Set.mem_Iio] at hL₂; linarith
  have hc : 0 < θ * lam ^ (-1 / η) := mul_pos hθ (Real.rpow_pos_of_pos hlam _)
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx₂ (by linarith) he) hc

/-- HM, p. 61: **labour demand.** From (1.64c)–(1.64d) (the text cites (1.64h)),
`w = (1 − α)y/L = (1 − α)Zk^αL^{−α}`, which is strictly decreasing in `L > 0` for
`0 < α < 1`, `Z, k > 0`. -/
theorem bm_labour_demand {α Z k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hZ : 0 < Z) (hk : 0 < k) :
    (∀ L, 0 < L → (1 - α) * (Z * k ^ α * L ^ (1 - α)) / L = (1 - α) * Z * k ^ α * L ^ (-α)) ∧
      StrictAntiOn (fun L => (1 - α) * Z * k ^ α * L ^ (-α)) (Set.Ioi 0) := by
  refine ⟨fun L hL => ?_, fun L₁ hL₁ L₂ _ hL => ?_⟩
  · rw [Real.rpow_neg hL.le, Real.rpow_sub hL, Real.rpow_one]
    have : L ^ α ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
    field_simp
  · have hc : 0 < (1 - α) * Z * k ^ α := by
      have := Real.rpow_pos_of_pos hk α
      have : 0 < 1 - α := by linarith
      positivity
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hL₁ hL (by linarith)) hc

/-- HM, (1.66), p. 52: with `K_{t+1} = αβZ_tK_t^α` and `K_t = αβZ_{t−1}K_{t−1}^α` (all positive)
and `ln Z_t − ln Z_{t−1} = a + ε_{t−1}` (the book's `ln Z_{t+1} − ln Z_t = a + ε_t` one period
earlier), `ln K_{t+1} − ln K_t = a + α(ln K_t − ln K_{t−1}) + ε_{t−1}`. The book prints `ε_t`; the
two agree only if `ε_t = ε_{t−1}`. -/
theorem eq_1_66 {α β a Zt Zt' Kt Kt' εt εt' : ℝ} (hq : 0 < α * β) (hZt : 0 < Zt)
    (hZt' : 0 < Zt') (hKt' : 0 < Kt') (hKt : Kt = α * β * Zt' * Kt' ^ α)
    (hZ : Real.log Zt - Real.log Zt' = a + εt') :
    Real.log (α * β * Zt * Kt ^ α) - Real.log Kt =
        a + α * (Real.log Kt - Real.log Kt') + εt' ∧
      (Real.log (α * β * Zt * Kt ^ α) - Real.log Kt =
        a + α * (Real.log Kt - Real.log Kt') + εt ↔ εt' = εt) := by
  have hKtpos : 0 < Kt := by
    rw [hKt]; exact mul_pos (mul_pos hq hZt') (Real.rpow_pos_of_pos hKt' _)
  have e1 : Real.log (α * β * Zt * Kt ^ α) = Real.log (α * β) + Real.log Zt + α * Real.log Kt := by
    rw [Real.log_mul (mul_pos hq hZt).ne' (Real.rpow_pos_of_pos hKtpos _).ne',
      Real.log_mul hq.ne' hZt.ne', Real.log_rpow hKtpos]
  have e2 : Real.log Kt = Real.log (α * β) + Real.log Zt' + α * Real.log Kt' := by
    rw [hKt, Real.log_mul (mul_pos hq hZt').ne' (Real.rpow_pos_of_pos hKt' _).ne',
      Real.log_mul hq.ne' hZt'.ne', Real.log_rpow hKt']
  have h1 : Real.log (α * β * Zt * Kt ^ α) - Real.log Kt =
      a + α * (Real.log Kt - Real.log Kt') + εt' := by
    linear_combination e1 - e2 + hZ
  exact ⟨h1, by constructor <;> intro h <;> linarith⟩

/-- HM, (1.67), p. 67: **Euler equation residuals.** Let `u′` be positive and strictly
decreasing on `(0, ∞)`, `C = f(K) − ĥ(K) > 0` and let `C̃ > 0` solve (1.67c)
`u′(C̃) = βu′(C′)f′(ĥ(K))` (`= B`). Then the Judd–Guu residual `R = 1 − B/u′(C)` vanishes iff the
Christiano–Fisher residual `R̃ = C̃/C − 1` vanishes; in particular both vanish at the exact
policy, where (1.13) holds. -/
theorem eq_1_67 {u' : ℝ → ℝ} {C Ct B : ℝ} (hu' : StrictAntiOn u' (Set.Ioi 0))
    (hpos : 0 < u' C) (hC : 0 < C) (hCt : 0 < Ct) (h67c : u' Ct = B) :
    1 - B / u' C = 0 ↔ Ct / C - 1 = 0 := by
  rw [sub_eq_zero, sub_eq_zero, eq_comm, div_eq_one_iff_eq hpos.ne', div_eq_one_iff_eq hC.ne',
    ← h67c]
  exact ⟨fun h => hu'.injOn hCt hC h, fun h => by rw [h]⟩

/-- HM, (1.67), p. 67: for CRRA marginal utility `u′(C) = C^{−η}` (`η > 0`), the two residuals
are linked by `1 + R̃ = C̃/C = (1 − R)^{−1/η}`, where `1 − R = B/u′(C)` and `u′(C̃) = B`. -/
theorem eq_1_67_crra {η C Ct B : ℝ} (hη : 0 < η) (hC : 0 < C) (hCt : 0 < Ct)
    (h67c : Ct ^ (-η) = B) : Ct / C = (B / C ^ (-η)) ^ (-1 / η) := by
  rw [← h67c, ← Real.div_rpow hCt.le hC.le, ← Real.rpow_mul (div_pos hCt hC).le,
    show -η * (-1 / η) = 1 by field_simp, Real.rpow_one]

end HM.BasicModels
