/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMBasicModels.InfiniteHorizon

/-!
# The saddle path

HM, §1.3.4, pp. 17–20. The system (1.19): `K_{t+1} = f(K_t) − C_t`,
`1 = βu′(C_{t+1})f′(K_{t+1})/u′(C_t)`.

* The `C_{t+1} = C_t` locus is `C_t = f(K_t) − K*` with `f′(K*) = 1/β`; below it consumption
  falls, above it consumption rises (`sp_consumption_arrows`).
* The `K_{t+1} = K_t` locus is `C_t = f(K_t) − K_t`; below it capital rises, above it capital
  falls (`sp_capital_arrows`); it peaks at `K_m` with `f′(K_m) = 1` (`sp_golden_rule`).
* Figure 1.3: `Δ₁ < Δ₂`, so a path in `A₂` cannot cross into `A₁` (`fig_1_3`).
* At `K̄` (`f(K̄) = K̄ > 0`, `f` strictly concave, `f(0) = 0`), `f′(K̄) < 1`
  (`sp_deriv_lt_one_at_Kbar`); along a solution of (1.19) converging to `K̄`,
  `βᵗu′(C_t)K_{t+1} → ∞` (`sp_tvc_violated`), so the transversality condition (1.14) fails and
  such a path is not optimal (`sp_not_optimal`).

The book's growth factor `c > 1/β` of `u′` is replaced by the equivalent statement that
`βᵗu′(C_t)` grows eventually at least geometrically with factor `1/ρ > 1`, where
`f′(K̄) < ρ < 1`.
-/

namespace HM.BasicModels

open Filter Topology

/-- HM, p. 17: **the vertical arrows.** Let `u′` be positive and strictly decreasing, `f′`
strictly decreasing, `βf′(K*) = 1`, and let `(K_t, C_t)`, `(K_{t+1}, C_{t+1})` satisfy (1.19)
with positive consumption. If `C_t < f(K_t) − K*` then `C_{t+1} < C_t`; if
`C_t > f(K_t) − K*` then `C_{t+1} > C_t`; on the locus `C_t = f(K_t) − K*`, `C_{t+1} = C_t`. -/
theorem sp_consumption_arrows {u' f f' : ℝ → ℝ} {β Kstar Kt Ct Ct1 : ℝ} (hβ : 0 < β)
    (hu' : StrictAntiOn u' (Set.Ioi 0)) (hu'pos : ∀ c, 0 < c → 0 < u' c)
    (hf' : StrictAnti f') (hKstar : β * f' Kstar = 1) (hCt : 0 < Ct) (hCt1 : 0 < Ct1)
    (h119b : u' Ct = β * u' Ct1 * f' (f Kt - Ct)) :
    (Ct < f Kt - Kstar → Ct1 < Ct) ∧ (f Kt - Kstar < Ct → Ct < Ct1) ∧
      (Ct = f Kt - Kstar → Ct1 = Ct) := by
  have hp := hu'pos Ct1 hCt1
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 : β * f' (f Kt - Ct) < 1 := by
      rw [← hKstar]; exact mul_lt_mul_of_pos_left (hf' (by linarith)) hβ
    have h2 : u' Ct < u' Ct1 := by nlinarith
    by_contra h3
    rcases (not_lt.1 h3).lt_or_eq with h4 | h4
    · exact absurd h2 (not_lt.2 (hu' hCt hCt1 h4).le)
    · rw [h4] at h2; exact lt_irrefl _ h2
  · have h1 : 1 < β * f' (f Kt - Ct) := by
      rw [← hKstar]; exact mul_lt_mul_of_pos_left (hf' (by linarith)) hβ
    have h2 : u' Ct1 < u' Ct := by nlinarith
    by_contra h3
    rcases (not_lt.1 h3).lt_or_eq with h4 | h4
    · exact absurd h2 (not_lt.2 (hu' hCt1 hCt h4).le)
    · rw [h4] at h2; exact lt_irrefl _ h2
  · have h1 : β * f' (f Kt - Ct) = 1 := by rw [← hKstar, h]; congr 2; ring
    have h2 : u' Ct = u' Ct1 := by rw [h119b, mul_right_comm, h1, one_mul]
    by_contra h3
    rcases lt_or_gt_of_ne h3 with h4 | h4
    · exact absurd h2 (hu' hCt1 hCt h4).ne
    · exact absurd h2 (hu' hCt hCt1 h4).ne'

/-- HM, p. 18: **the horizontal arrows.** With `K_{t+1} = f(K_t) − C_t` (1.19a), capital rises
iff `(K_t, C_t)` lies below the locus `C_t = f(K_t) − K_t`, falls iff above, and is constant on
it. -/
theorem sp_capital_arrows {f : ℝ → ℝ} {Kt Ct : ℝ} :
    (Kt < f Kt - Ct ↔ Ct < f Kt - Kt) ∧ (f Kt - Ct < Kt ↔ f Kt - Kt < Ct) ∧
      (f Kt - Ct = Kt ↔ Ct = f Kt - Kt) :=
  ⟨by constructor <;> intro h <;> linarith, by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith⟩

/-- HM, p. 18: the locus `C = f(K) − K` attains its maximum at `K_m` with `f′(K_m) = 1`
(`f` concave on `[0, ∞)`). -/
theorem sp_golden_rule {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) {Km : ℝ} (hKm : 0 ≤ Km)
    (hd : HasDerivAt f 1 Km) : ∀ K, 0 ≤ K → f K - K ≤ f Km - Km := by
  intro K hK
  have := DPExtensions.EulerTransversality.concave_tangent hf (Set.mem_Ici.2 hKm)
    (Set.mem_Ici.2 hK) hd
  linarith

/-- HM, Figure 1.3, p. 19–20: let `P₀ = (K₀, C₀)` lie on the locus `C₀ = f(K₀) − K₀` and
`P₁ = (K₁, C₀)` with `K₁ < K₀`. With `f` strictly increasing, the horizontal step from `P₁`,
`Δ₁ = f(K₁) − C₀ − K₁ = f(K₁) − f(K₀) + K₀ − K₁`, is shorter than `Δ₂ = K₀ − K₁`, so the next
capital stock `f(K₁) − C₀` stays to the left of `K₀`: no path leaves `A₂` into `A₁`. -/
theorem fig_1_3 {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ici 0)) {K0 K1 C0 : ℝ} (hK1 : 0 ≤ K1)
    (hK10 : K1 < K0) (hC0 : C0 = f K0 - K0) :
    f K1 - C0 - K1 = f K1 - f K0 + K0 - K1 ∧ f K1 - C0 - K1 < K0 - K1 ∧ f K1 - C0 < K0 := by
  have h := hf (Set.mem_Ici.2 hK1) (Set.mem_Ici.2 (hK1.trans hK10.le)) hK10
  refine ⟨by rw [hC0]; ring, by rw [hC0]; linarith, by rw [hC0]; linarith⟩

/-- HM, p. 20: **`f′(K̄) < 1`.** If `f` is strictly concave on `[0, ∞)`, `f(0) = 0` and
`f(K̄) = K̄ > 0`, then the derivative of `f` at `K̄` is below one (so below `1/β`). -/
theorem sp_deriv_lt_one_at_Kbar {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Set.Ici 0) f)
    (hf0 : f 0 = 0) {Kbar d : ℝ} (hK : 0 < Kbar) (hfK : f Kbar = Kbar)
    (hd : HasDerivAt f d Kbar) : d < 1 := by
  have h1 := hf.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hK.le) hK.ne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, hf0, hfK] at h1
  have h2 := DPExtensions.EulerTransversality.concave_tangent hf.concaveOn
    (Set.mem_Ici.2 hK.le) (Set.mem_Ici.2 (by positivity : (0 : ℝ) ≤ 1 / 2 * Kbar)) hd
  rw [hfK] at h2
  nlinarith

/-- HM, p. 20: **paths converging to `K̄` violate the transversality condition.** Let the Euler
equation (1.19b) `u′(C_t) = βu′(C_{t+1})f′(K_{t+1})` hold with `u′(C_t) > 0`, `f′(K_t) > 0`, and
let `K_t → K̄ > 0` with `f′(K_t) → f′(K̄) < 1`. Then `βᵗu′(C_t)K_{t+1} → ∞`. -/
theorem sp_tvc_violated {β Kbar dKbar : ℝ} (hβ : 0 < β) {mu fp K : ℕ → ℝ}
    (hmu : ∀ t, 0 < mu t) (hfp : ∀ t, 0 < fp t) (heuler : ∀ t, mu t = β * mu (t + 1) * fp (t + 1))
    (hK : Tendsto K atTop (𝓝 Kbar)) (hKbar : 0 < Kbar) (hfpK : Tendsto fp atTop (𝓝 dKbar))
    (hd : dKbar < 1) : Tendsto (fun t => β ^ t * mu t * K (t + 1)) atTop atTop := by
  set ρ := (dKbar + 1) / 2 with hρ
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hdρ : dKbar < ρ := by rw [hρ]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hfpK.eventually (gt_mem_nhds hdρ))
  set a : ℕ → ℝ := fun t => β ^ t * mu t with ha
  have hapos : ∀ t, 0 < a t := fun t => mul_pos (pow_pos hβ t) (hmu t)
  have hρpos : 0 < ρ := lt_trans (hfp N) (hN N le_rfl)
  have hstep : ∀ t, N ≤ t → a t / ρ ≤ a (t + 1) := fun t ht => by
    have hf := hN (t + 1) (by omega)
    have h1 : a t = a (t + 1) * fp (t + 1) := by
      simp only [ha, heuler t, pow_succ]; ring
    rw [div_le_iff₀ hρpos, h1]
    exact mul_le_mul_of_nonneg_left hf.le (hapos _).le
  have hgeo : ∀ n, a N * (1 / ρ) ^ n ≤ a (N + n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hstep (N + n) (by omega)
      rw [pow_succ, ← mul_assoc, ← add_assoc]
      calc a N * (1 / ρ) ^ n * (1 / ρ) ≤ a (N + n) * (1 / ρ) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
        _ = a (N + n) / ρ := by ring
        _ ≤ a (N + n + 1) := this
  have hpow : Tendsto (fun n : ℕ => a N * (1 / ρ) ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by rw [lt_div_iff₀ hρpos]; linarith)).const_mul_atTop
      (hapos N)
  have hshift : Tendsto (fun n => a (N + n)) atTop atTop :=
    tendsto_atTop_mono hgeo hpow
  have ha_top : Tendsto a atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat N]
    exact hshift.congr fun n => by rw [add_comm]
  have hK1 : Tendsto (fun t => K (t + 1)) atTop (𝓝 Kbar) := hK.comp (tendsto_add_atTop_nat 1)
  exact ha_top.atTop_mul_pos hKbar hK1

/-- HM, p. 20: **a path converging to `K̄` is not optimal.** In the Ramsey model (1.9) with
`β < 1`, `f(0) ≥ 0`, a feasible path with finite lifetime utility, positive marginal utilities
and products satisfying the Euler equation, `K_t → K̄ > 0` and `f′(K_t) → f′(K̄) < 1`, is not
optimal: by (1.14) optimality would force `βᵗu′(C_t)K_{t+1} → 0`. -/
theorem sp_not_optimal (M : DPExtensions.EulerTransversality.GrowthModel) (hβ1 : M.β < 1)
    (hf0 : 0 ≤ M.f 0) {ks : ℕ → ℝ} (hks : ∀ t, (ks t, ks (t + 1)) ∈ M.G)
    (hsum : Summable fun t => M.β ^ t * M.u (M.c ks t)) {du df : ℕ → ℝ}
    (hdu : ∀ t, HasDerivAt M.u (du t) (M.c ks t)) (hdu0 : ∀ t, 0 < du t) (hdf0 : ∀ t, 0 < df t)
    (heuler : ∀ t, du t = M.β * du (t + 1) * df (t + 1)) {Kbar dKbar : ℝ}
    (hK : Tendsto ks atTop (𝓝 Kbar)) (hKbar : 0 < Kbar) (hfpK : Tendsto df atTop (𝓝 dKbar))
    (hd : dKbar < 1) : ¬ DPExtensions.EulerTransversality.CatchingUp M.G M.F M.β ks := by
  intro hopt
  have h0 := eq_1_14_necessary M hβ1 hf0 hks hopt hsum hdu fun t => (hdu0 t).le
  have hinf := sp_tvc_violated M.β_pos hdu0 hdf0 heuler hK hKbar hfpK hd
  exact not_tendsto_nhds_of_tendsto_atTop hinf 0 h0

end HM.BasicModels
