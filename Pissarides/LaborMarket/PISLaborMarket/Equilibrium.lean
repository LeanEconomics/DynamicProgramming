/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISLaborMarket.Wages
import Mathlib.Topology.Order.IntermediateValue

/-!
# §1.5: steady-state equilibrium, existence and uniqueness

Pissarides, §1.5, pp. 18–20. Equilibrium is a triple `(u, θ, w)` satisfying the Beveridge curve
(1.21), the job creation condition (1.22) and the wage equation (1.23).

* `equilibrium_gap` is the left-hand side of (1.24), written with output `P` and hiring cost `K`
  (the book has `P = p`, `K = pc`; the capital model of §1.6 has `P = p[f(k) − (r + δ)k]`,
  `K = pc`); `eq_1_24`: substituting (1.23) into (1.22) gives (1.24).
* `equilibrium_gap_strictAnti`, `equilibrium_theta_unique`: the left-hand side of (1.24) is
  strictly decreasing in `θ`, so equilibrium tightness is unique (Figure 1.1).
* `equilibrium_theta_exists`: if `q` is continuous, `q(θ) → ∞` as `θ → 0⁺`, `0 < β < 1` and
  `P > z`, a solution exists (the book only says "we will assume that `p` is sufficiently high to
  ensure the existence of a nontrivial equilibrium", p. 18).
* `eq_1_21_23`: the equilibrium triple `(u, θ, w)` exists and is unique.
* `equilibrium_fig_1_2`: for each `θ > 0` the job creation line `v = θu` meets the Beveridge curve
  `λ(1 − u) = m(u, v)` at exactly one `u ∈ (0, 1)` (Figure 1.2).
* `equilibrium_cd`: the hypotheses hold for every matching function with `q(θ) → ∞` at `0`, in
  particular Cobb–Douglas matching, so the existence result is not vacuous.

Departure: the existence conditions (continuity of `q`, `q(0⁺) = ∞`, `β > 0`) are made explicit;
the book assumes existence.
-/

namespace Pissarides.LaborMarket

open Miao.SearchAndMatching Filter Topology

/-- Pissarides, (1.24), p. 19: the left-hand side `(1 − β)(P − z) − (r + λ + βθq(θ))K/q(θ)` of the
equilibrium condition for tightness, with output `P` and hiring cost `K` (in Chapter 1,
`P = p` and `K = pc`). -/
noncomputable def equilibrium_gap (q : ℝ → ℝ) (r lam β P z K θ : ℝ) : ℝ :=
  (1 - β) * (P - z) - (r + lam + β * θ * q θ) / q θ * K

/-- Pissarides, (1.24), p. 19: the gap equals `(1 − β)(P − z) − (r + λ)K/q(θ) − βKθ`. -/
theorem equilibrium_gap_eq {q : ℝ → ℝ} {r lam β P z K θ : ℝ} (hq : q θ ≠ 0) :
    equilibrium_gap q r lam β P z K θ = (1 - β) * (P - z) - (r + lam) * K / q θ - β * K * θ := by
  rw [equilibrium_gap]
  field_simp
  ring

/-- Pissarides, (1.24), p. 19: "substituting wages from (1.23) into (1.22)": the job creation
condition (1.22) and the wage equation (1.23) hold iff (1.23) and (1.24) hold. -/
theorem eq_1_24 {q : ℝ → ℝ} {r lam β p z c θ w : ℝ} (hq : q θ ≠ 0) :
    (p - w - (r + lam) * (p * c) / q θ = 0 ∧ w = (1 - β) * z + β * p * (1 + c * θ)) ↔
      (w = (1 - β) * z + β * p * (1 + c * θ) ∧
        equilibrium_gap q r lam β p z (p * c) θ = 0) := by
  rw [equilibrium_gap_eq hq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [h2] at h1; linarith
  · rintro ⟨h2, h1⟩
    refine ⟨?_, h2⟩
    rw [h2]; linarith

/-- Pissarides, p. 19 (Figure 1.1): with `K > 0`, `β ≥ 0`, `r + λ > 0` and `q` positive and
strictly decreasing, the left-hand side of (1.24) is strictly decreasing in `θ > 0`. -/
theorem equilibrium_gap_strictAnti {q : ℝ → ℝ} {r lam β P z K : ℝ} (hrl : 0 < r + lam)
    (hβ : 0 ≤ β) (hK : 0 < K) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) :
    StrictAntiOn (equilibrium_gap q r lam β P z K) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hqx := hq x hx
  have hqy := hq y hy
  rw [equilibrium_gap_eq hqx.ne', equilibrium_gap_eq hqy.ne']
  have h1 : (r + lam) * K / q x < (r + lam) * K / q y :=
    div_lt_div_of_pos_left (mul_pos hrl hK) hqy (hanti hx hy hxy)
  have h2 : β * K * x ≤ β * K * y :=
    mul_le_mul_of_nonneg_left hxy.le (mul_nonneg hβ hK.le)
  linarith

/-- Pissarides, p. 19: "Equilibrium `(θ, w)` is at the intersection of the two curves and it is
unique": at most one `θ > 0` solves (1.24). -/
theorem equilibrium_theta_unique {q : ℝ → ℝ} {r lam β P z K θ₁ θ₂ : ℝ} (hrl : 0 < r + lam)
    (hβ : 0 ≤ β) (hK : 0 < K) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : equilibrium_gap q r lam β P z K θ₁ = 0)
    (h₂ : equilibrium_gap q r lam β P z K θ₂ = 0) : θ₁ = θ₂ :=
  (equilibrium_gap_strictAnti hrl hβ hK hq hanti).injOn hθ₁ hθ₂ (h₁.trans h₂.symm)

/-- Pissarides, p. 18 ("we will assume that `p` is sufficiently high to ensure the existence of a
nontrivial equilibrium"): if `q` is positive and continuous on `θ > 0` with `q(θ) → ∞` as
`θ → 0⁺`, `0 < β < 1`, `K > 0`, `r + λ > 0` and `P > z`, then (1.24) has a solution `θ > 0`. -/
theorem equilibrium_theta_exists {q : ℝ → ℝ} {r lam β P z K : ℝ} (hrl : 0 < r + lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hPz : z < P) (hq : ∀ θ > 0, 0 < q θ)
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃ θ > 0, equilibrium_gap q r lam β P z K θ = 0 := by
  set L : ℝ := (1 - β) * (P - z) with hL
  have hL0 : 0 < L := mul_pos (by linarith) (by linarith)
  set R : ℝ → ℝ := fun θ => (r + lam) * K / q θ + β * K * θ with hR
  -- `R(θ) → 0` as `θ → 0⁺`
  have hR0 : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun θ => (r + lam) * K * (q θ)⁻¹) (𝓝[>] 0) (𝓝 ((r + lam) * K * 0)) :=
      hinada.inv_tendsto_atTop.const_mul _
    have h2 : Tendsto (fun θ : ℝ => β * K * θ) (𝓝[>] 0) (𝓝 (β * K * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 := h1.add h2
    simp only [mul_zero, add_zero] at h3
    refine h3.congr' (Eventually.of_forall fun θ => ?_)
    simp only [hR, div_eq_mul_inv]
  obtain ⟨a, haR, ha0⟩ := ((hR0.eventually (gt_mem_nhds hL0)).and self_mem_nhdsWithin).exists
  have ha0 : 0 < a := ha0
  set b : ℝ := max a (L / (β * K)) + 1 with hb
  have hab : a < b := by have := le_max_left a (L / (β * K)); linarith
  have hb0 : 0 < b := by linarith
  have hbK : L < β * K * b := by
    have h1 : L / (β * K) < b := by have := le_max_right a (L / (β * K)); linarith
    rwa [div_lt_iff₀' (mul_pos hβ0 hK)] at h1
  have hRb : L < R b := by
    have : 0 ≤ (r + lam) * K / q b := div_nonneg (mul_pos hrl hK).le (hq b hb0).le
    simp only [hR]; linarith
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le ha0 hx.1
  have hcF : ContinuousOn (fun θ => L - R θ) (Set.Icc a b) := by
    refine continuousOn_const.sub (ContinuousOn.add ?_ ?_)
    · exact continuousOn_const.div (hcont.mono hsub) fun x hx => (hq x (hsub hx)).ne'
    · exact (continuous_const.mul continuous_id).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (L - R b) (L - R a) := ⟨by linarith, by linarith⟩
  obtain ⟨θ, hθab, hθ⟩ := intermediate_value_Icc' hab.le hcF hmem
  have hθ0 : 0 < θ := hsub hθab
  refine ⟨θ, hθ0, ?_⟩
  rw [equilibrium_gap_eq (hq θ hθ0).ne']
  simp only [hR] at hθ
  linarith

/-- Pissarides, (1.21)–(1.23), pp. 18–19: "Equilibrium is a triple `(u, θ, w)` that satisfies the
flow equilibrium condition (1.5), the job creation condition (1.9), and the wage equation
(1.20)"; under the hypotheses of `equilibrium_theta_exists` (with `P = p`,
`K = pc`) there is exactly one such triple with `θ > 0`. -/
theorem eq_1_21_23 {q : ℝ → ℝ} {r lam β p z c : ℝ} (hrl : 0 < r + lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) (hc : 0 < c) (hpz : z < p)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃! x : ℝ × ℝ × ℝ, 0 < x.2.1 ∧ x.1 = lam / (lam + x.2.1 * q x.2.1) ∧
      p - x.2.2 - (r + lam) * (p * c) / q x.2.1 = 0 ∧
      x.2.2 = (1 - β) * z + β * p * (1 + c * x.2.1) := by
  have hK : 0 < p * c := mul_pos hp hc
  obtain ⟨θ, hθ0, hθ⟩ := equilibrium_theta_exists hrl hβ0 hβ1 hK hpz hq hcont hinada
  set w : ℝ := (1 - β) * z + β * p * (1 + c * θ) with hw
  refine ⟨(lam / (lam + θ * q θ), θ, w), ⟨hθ0, rfl, ?_, rfl⟩, ?_⟩
  · exact ((eq_1_24 (hq θ hθ0).ne').2 ⟨rfl, hθ⟩).1
  · rintro ⟨u', θ', w'⟩ ⟨h0, h1, h2, h3⟩
    simp only at h0 h1 h2 h3
    have hg := ((eq_1_24 (q := q) (r := r) (lam := lam) (hq θ' h0).ne').1 ⟨h2, h3⟩).2
    have he : θ' = θ := equilibrium_theta_unique hrl hβ0.le hK hq hanti h0 hθ0 hg hθ
    subst he
    rw [h1, h3]

/-- Pissarides, p. 20 (Figure 1.2): for given `θ > 0` the job creation line `v = θu` meets the
Beveridge curve `λ(1 − u) = m(u, v)` at exactly one `u ∈ (0, 1)`, namely `u = λ/(λ + θq(θ))`. -/
theorem equilibrium_fig_1_2 (MF : DMMatchingFn) {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) :
    ∃! u : ℝ, 0 < u ∧ u < 1 ∧ lam * (1 - u) = MF.M u (θ * u) := by
  have hf : 0 < θ * dm_q MF θ := mul_pos hθ (dm_q_pos MF hθ)
  obtain ⟨h5, h0, h1⟩ := eq_1_5 (u := 0) hlam hf
  refine ⟨lam / (lam + θ * dm_q MF θ), ⟨h0, h1, ?_⟩, ?_⟩
  · rw [← matching_flow_eq_m MF h0 hθ]
    exact (eq_1_5 hlam hf).1.2 rfl
  · rintro u ⟨hu0, -, hu⟩
    rw [← matching_flow_eq_m MF hu0 hθ] at hu
    exact (eq_1_5 hlam hf).1.1 hu

/-- Pissarides, pp. 18–19: the hypotheses of `eq_1_21_23` hold for the job-filling rate of every
matching function with `q(θ) → ∞` as `θ → 0⁺`, in particular for Cobb–Douglas matching
`m = μu^αv^{1−α}` (so the existence and uniqueness result is not vacuous). -/
theorem equilibrium_cd {μ α r lam β p z c : ℝ} (hμ : 0 < μ) (hα0 : 0 < α) (hα1 : α < 1)
    (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) (hc : 0 < c) (hpz : z < p) :
    ∃! x : ℝ × ℝ × ℝ, 0 < x.2.1 ∧
      x.1 = lam / (lam + x.2.1 * dm_q (dm_cdMatching μ α hμ hα0 hα1) x.2.1) ∧
      p - x.2.2 - (r + lam) * (p * c) / dm_q (dm_cdMatching μ α hμ hα0 hα1) x.2.1 = 0 ∧
      x.2.2 = (1 - β) * z + β * p * (1 + c * x.2.1) :=
  eq_1_21_23 hrl hβ0 hβ1 hp hc hpz (fun _ hθ => dm_q_pos _ hθ) (dm_q_strictAntiOn _)
    (dm_q_continuousOn _) (matching_cd hμ hα0 hα1).2

end Pissarides.LaborMarket
