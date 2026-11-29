/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSInternationalTrade.Gradualism

/-!
# Gradualism: first-order conditions, the three regions, and multiplicity

Ljungqvist and Sargent (LS), §26.3.8–§26.3.10, pp. 1105–1114.

The first-order conditions (26.3.28) of the Lagrangian for (26.3.26)–(26.3.27), with multipliers
`θ` (promise keeping) and `μ_L, μ_S` (participation), are taken as given numbers, as in the book;
`d_S, d_L` stand for `u_S'(t_L), u_L'(t_L)`. Their consequences:

* region I (26.3.29)–(26.3.30): `θ = 1`, `t_L = 0`, `y = v_L`, `e_S > 0` (`rgn_regionI_kkt`,
  `eq_26_3_29`, `eq_26_3_30`);
* region II (26.3.32)–(26.3.35): `θ = 1 + μ_S > 1`, `t_L > 0`, `P'(y) = −1` (`eq_26_3_32`,
  `eq_26_3_33`, `rgn_regionII_slope`); the system (26.3.35) leaves `y` free and fixes
  `v_L = u_L(t_L) + β(W − v^N_S)` and `e_S = β(P(y) − v^N_S) > 0`, transfers are nonincreasing
  (`eq_26_3_35`, `rgn_regionII_transfers`); for the Bond–Park utilities (26.3.35a) has the closed
  form `t_L = 2(θ − 1)/(3θ − 2) ∈ (0, 2/3)` (`rgn_bp_35a`);
* region III (26.3.36): the system has rank four (`eq_26_3_36_rank`), `y = v*_L` and transfers
  rise, `e'_S − e_S = y − v_L > 0` (`eq_26_3_36`);
* multiplicity (§26.3.10): the annuity decomposition and `Δ_S = β(v'_S − v_S) = −β(v'_L − v_L)`
  (`rgn_annuity`, `rgn_delta`); (26.3.38) (`eq_26_3_38`); the admissible continuation values
  (26.3.39) in regions I and III (`eq_26_3_39`, each attained by a sustainable policy,
  `rgn_regionI_multiplicity`), the degenerate case `v_L = v^N_L` (`rgn_regionIII_degenerate`)
  and the nondegenerate one (`rgn_regionIII_multiple`); region II (26.3.40) (`eq_26_3_40`), whose
  lower bound lies in region III (`rgn_regionII_lower_in_III`).

The Bond–Park instances of the derivative hypotheses: `rgn_bp_uW_deriv`.
-/

namespace LS.InternationalTrade

open Set

/-- LS, §26.3.9, region I, pp. 1105–1106. With `μ_L = μ_S = 0` and `e_S > 0`, (26.3.28c) gives
`θ = 1`, and (26.3.28a) becomes `u_W'(t) ≤ 0, = 0 if t > 0`; since `u_W'(t) < 0` for `t > 0`
(Proposition 1), `t_L = 0`. Here `d_S, d_L` are `u_S'(t_L), u_L'(t_L)`. -/
theorem rgn_regionI_kkt {t e θ μL μS dS dL : ℝ} (ht : 0 ≤ t) (he : 0 < e) (hμL : μL = 0)
    (hμS : μS = 0) (hW : 0 < t → dS + dL < 0)
    (h28a : 0 < t → dS + (θ + μL) * dL = 0)
    (h28c : 0 < e → -1 + θ - μS = 0) : θ = 1 ∧ t = 0 := by
  have hθ : θ = 1 := by
    have := h28c he
    rw [hμS] at this
    linarith
  refine ⟨hθ, ?_⟩
  rcases eq_or_lt_of_le ht with h | h
  · exact h.symm
  · have h1 := h28a h
    have h2 := hW h
    rw [hθ, hμL] at h1
    linarith

/-- LS, (26.3.28b), region I, p. 1105: with `μ_S = μ_L = 0`, `P'(y) = −θ = P'(v_L)` (the
envelope property `P'(v_L) = −θ`). -/
theorem rgn_regionI_y {θ μL μS dPy dPv : ℝ} (hμL : μL = 0) (hμS : μS = 0)
    (h28b : dPy * (1 + μS) + (θ + μL) = 0) (henv : dPv = -θ) : dPy = dPv := by
  rw [hμL, hμS] at h28b
  rw [henv]
  linarith

/-- LS, (26.3.29), p. 1105: with `y = v_L` and promise keeping `v_L = u_L(t) + e + βy`,
`v_L = (u_L(t) + e)/(1 − β)`; and since `u_L(t) ≤ u_L(t^N)`, `v_L > v^N_L` forces `e_S > 0`. -/
theorem eq_26_3_29 (E : TGEnv) {β t e v : ℝ} (hβ1 : β < 1) (ht : t ∈ Icc 0 E.τ)
    (hpk : v = E.uL t + e + β * v) :
    v = (E.uL t + e) / (1 - β) ∧ (tg_vNL E β < v → 0 < e) := by
  have h1 : 0 < 1 - β := by linarith
  have hv : v = (E.uL t + e) / (1 - β) := by
    rw [eq_div_iff h1.ne']
    linarith
  refine ⟨hv, fun hlt => ?_⟩
  by_contra hcon
  have he : e ≤ 0 := not_lt.1 hcon
  have := E.uL_le t ht
  unfold tg_vNL at hlt
  rw [hv, div_lt_div_iff_of_pos_right h1] at hlt
  linarith

/-- LS, (26.3.30), p. 1106: with `t_L = 0` the transfer is `e_S = (1 − β)v_L − u_L(0)`, and
`P(v_L) = (u_S(0) − e_S)/(1 − β) = W − v_L`. -/
theorem eq_26_3_30 (E : TGEnv) {β e v : ℝ} (hβ1 : β < 1) (hv : v = (E.uL 0 + e) / (1 - β)) :
    e = (1 - β) * v - E.uL 0 ∧ (E.uS 0 - e) / (1 - β) = tg_W E β - v := by
  have h1 : 0 < 1 - β := by linarith
  refine ⟨?_, ?_⟩
  · rw [hv]
    field_simp
    ring
  · rw [eq_26_3_24, hv]

/-- LS, (26.3.32), p. 1106: in region II, `μ_S > 0` and `e_S > 0` give `θ = 1 + μ_S > 1`. -/
theorem eq_26_3_32 {e θ μS : ℝ} (he : 0 < e) (hμS : 0 < μS)
    (h28c : 0 < e → -1 + θ - μS = 0) : θ = 1 + μS ∧ 1 < θ := by
  have := h28c he
  constructor <;> linarith

/-- LS, (26.3.33), p. 1107: (26.3.28a) with `μ_L = 0` reads
`u_W'(t_L) + (θ − 1)u_L'(t_L) ≤ 0, = 0 if t_L > 0`; since `u_W'(0) = 0` and `u_L'(0) > 0`, it
fails at `t_L = 0` when `θ > 1`, so `t_L > 0`. Here `d_S, d_L` are the derivatives at `0`. -/
theorem eq_26_3_33 {θ dS dL : ℝ} (hθ : 1 < θ) (hW0 : dS + dL = 0) (hL0 : 0 < dL) :
    dS + θ * dL = (dS + dL) + (θ - 1) * dL ∧ ¬ (dS + θ * dL ≤ 0) := by
  refine ⟨by ring, fun h => ?_⟩
  nlinarith

/-- LS, p. 1107: in region II, (26.3.28b) with `μ_L = 0` and `θ = 1 + μ_S` gives
`P'(y) = −(1 + μ_S)⁻¹θ = −1`: the continuation value is in the flat part `[v*_L, v**_L]`. -/
theorem rgn_regionII_slope {θ μS dPy : ℝ} (hμS : 0 ≤ μS) (hθ : θ = 1 + μS)
    (h28b : dPy * (1 + μS) + (θ + 0) = 0) : dPy = -(1 + μS)⁻¹ * θ ∧ dPy = -1 := by
  have h1 : (1 + μS) ≠ 0 := by
    intro h
    linarith
  have hd : dPy = -(1 + μS)⁻¹ * θ := by
    field_simp
    linarith
  refine ⟨hd, ?_⟩
  rw [hd, hθ]
  field_simp

/-- LS, (26.3.35), p. 1107: the equations (26.3.35b), (26.3.35c), (26.3.35e) leave `y` free:
they imply `v_L = u_L(t_L) + β(W − v^N_S)` and `e_S = β(P(y) − v^N_S)`, and with (26.3.35d)
`P(v_L) = u_S(t_L) + βv^N_S`. -/
theorem eq_26_3_35 (E : TGEnv) {β t e y Py v Pv : ℝ} (hb : v = E.uL t + e + β * y)
    (hc : -e + β * Py = β * tg_vNS E β) (hd : Pv = E.uS t - e + β * Py)
    (he : y + Py = tg_W E β) :
    v = E.uL t + β * (tg_W E β - tg_vNS E β) ∧ e = β * (Py - tg_vNS E β) ∧
      Pv = E.uS t + β * tg_vNS E β := by
  refine ⟨?_, ?_, ?_⟩
  · have : Py = tg_W E β - y := by linarith
    rw [this] at hc
    nlinarith
  · linarith
  · linarith

/-- LS, pp. 1107–1108: in region II with `y ∈ [v^N_L, v**_L]` on the frontier (`P(y) = W − y`),
the period-0 transfer is `e_S = β(P(y) − v^N_S) ≥ β(P(v**_L) − v^N_S) > 0`, the constant transfer
`e'_S = (1 − β)y − u_L(0)` from date 1 on satisfies `e'_S ≤ β(P(y) − v^N_S) = e_S` (transfers are
nonincreasing), and `y = v_L + (u_L(0) − u_L(t_L)) + (e'_S − e_S)`. -/
theorem rgn_regionII_transfers (E : TGEnv) {β t e y v : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hy : y ≤ tg_vss E β) (he : e = β * (tg_W E β - y - tg_vNS E β))
    (hb : v = E.uL t + e + β * y) :
    0 < e ∧ (1 - β) * y - E.uL 0 ≤ e ∧
      y = v + (E.uL 0 - E.uL t) + (((1 - β) * y - E.uL 0) - e) := by
  have hk := gr_key E hβ1
  have hpos : tg_vNS E β < tg_W E β - tg_vss E β := by
    have h31 : tg_W E β - tg_vss E β = E.uS 0 + β * (E.uS E.tN / (1 - β)) := by
      have h1 : (1 - β) ≠ 0 := by
        intro h
        linarith
      unfold tg_W tg_vss tg_DS
      field_simp
      ring
    rw [h31, gr_vNS_rec E hβ1]
    unfold tg_vNS
    have := (tg_DL_pos E).trans (tg_DL_lt_DS E)
    unfold tg_DS at this
    linarith
  refine ⟨?_, ?_, by linarith⟩
  · rw [he]
    have : 0 < tg_W E β - y - tg_vNS E β := by linarith
    positivity
  · rw [he]
    have : β * (tg_W E β - y - tg_vNS E β) = tg_vss E β - E.uL 0 - β * y := by
      rw [show β * (tg_W E β - y - tg_vNS E β) = β * (tg_W E β - tg_vNS E β) - β * y by ring,
        hk]
    rw [this]
    linarith

/-- LS, (26.3.35a), p. 1107, for the Bond–Park utilities (26.3.10a–b): for `θ > 1`,
`u_S'(t) + θu_L'(t) = 0` has the solution `t = 2(θ − 1)/(3θ − 2) ∈ (0, 2/3)`. -/
theorem rgn_bp_35a {θ t : ℝ} (hθ : 1 < θ) (ht : t = 2 * (θ - 1) / (3 * θ - 2)) :
    -(4 * (1 - t)) / (2 - t) ^ 3 + θ * (2 * (2 - 3 * t) / (2 - t) ^ 3) = 0 ∧
      0 < t ∧ t < 2 / 3 := by
  have h3 : 0 < 3 * θ - 2 := by linarith
  have ht0 : 0 < t := by
    rw [ht]
    have : 0 < 2 * (θ - 1) := by linarith
    positivity
  have ht1 : t < 2 / 3 := by
    rw [ht, div_lt_iff₀ h3]
    linarith
  have h2 : (2 - t) ≠ 0 := by
    intro h
    linarith
  refine ⟨?_, ht0, ht1⟩
  have hmul : t * (3 * θ - 2) = 2 * (θ - 1) := by
    rw [ht, div_mul_cancel₀ _ h3.ne']
  have key : -(4 * (1 - t)) + θ * (2 * (2 - 3 * t)) = 0 := by
    linear_combination (-2) * hmul
  have : -(4 * (1 - t)) / (2 - t) ^ 3 + θ * (2 * (2 - 3 * t) / (2 - t) ^ 3) =
      (-(4 * (1 - t)) + θ * (2 * (2 - 3 * t))) / (2 - t) ^ 3 := by
    field_simp
  rw [this, key, zero_div]

/-- The Bond–Park instances of the derivative hypotheses: `u_W'(0) = 0`, `u_L'(0) = 1/2 > 0`,
and `u_W'(t) < 0` for `0 < t < 1`. -/
theorem rgn_bp_uW_deriv (N ybar : ℝ) :
    HasDerivAt (tm_uW N ybar) (0 : ℝ) 0 ∧ HasDerivAt (tm_uL N ybar) (1 / 2 : ℝ) 0 ∧
      ∀ t : ℝ, 0 < t → t < 1 → -(2 * t) / (2 - t) ^ 3 < 0 := by
  refine ⟨?_, ?_, fun t ht0 ht1 => ?_⟩
  · have := tm_uW_hasDerivAt N ybar (t := 0) (by norm_num)
    norm_num at this
    exact this
  · have := tm_uL_hasDerivAt N ybar (t := 0) (by norm_num)
    norm_num at this
    exact this
  · have h2 : 0 < 2 - t := by linarith
    exact div_neg_of_neg_of_pos (by linarith : -(2 * t) < 0) (by positivity)

/-- LS, (26.3.36), p. 1109 (rank deficiency): (26.3.36a), (26.3.36b) and (26.3.36d) imply
(26.3.36e), so the five equations are only four independent ones. -/
theorem eq_26_3_36_rank (E : TGEnv) {β e y Py v Pv : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : Pv + v = tg_W E β) (hb : v = E.uL 0 + e + β * y) (hd : Pv = E.uS 0 - e + β * Py) :
    Py + y = tg_W E β := by
  have hW := gr_W_rec E hβ1
  have : β * (Py + y) = β * tg_W E β := by linarith
  exact mul_left_cancel₀ hβ0.ne' this

/-- LS, (26.3.36), pp. 1108–1109: in region III, (26.3.36c) gives `y = v*_L`; then with the
constant transfer `e'_S` from date 1 on (`y = u_L(0) + e'_S + βy`), `y − v_L = e'_S − e_S`, which is
positive for `v_L < v*_L`: transfers rise between periods 0 and 1. -/
theorem eq_26_3_36 (E : TGEnv) {β e e' y v : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hb : v = E.uL 0 + e + β * y)
    (hc : E.uL 0 + e + β * y = E.uL E.tN + e + β * tg_vNL E β)
    (he' : y = E.uL 0 + e' + β * y) (hv : v < tg_vstar E β) :
    y = tg_vstar E β ∧ y - v = e' - e ∧ 0 < e' - e := by
  have hy : y = tg_vstar E β := by
    have h1 := (eq_26_3_25 E hβ0 hβ1).1
    rw [h1, eq_div_iff hβ0.ne']
    linarith
  refine ⟨hy, by linarith, by linarith⟩

/-- LS, p. 1111: the annuity decomposition `r_i = (1 − β)v_i`, `v'_i = v_i` delivers `v_i`. -/
theorem rgn_annuity (β v : ℝ) : (1 - β) * v + β * v = v := by ring

/-- LS, p. 1111: shifting `Δ_S` of current payoff from `S` to `L` with compensating continuation
values requires `Δ_S = β(v'_S − v_S) = −β(v'_L − v_L)`. -/
theorem rgn_delta {β vS vL vS' vL' Δ : ℝ} (hS : (1 - β) * vS - Δ + β * vS' = vS)
    (hL : (1 - β) * vL + Δ + β * vL' = vL) :
    Δ = β * (vS' - vS) ∧ Δ = -β * (vL' - vL) := by
  constructor <;> linarith

/-- LS, (26.3.38), p. 1112: in region I, `S`'s participation constraint (26.3.37c) with
`P(y) = W − y` is `e_S + βy ≤ β(W − v^N_S)`. -/
theorem eq_26_3_38 (E : TGEnv) (β e y : ℝ) :
    E.uS 0 + β * tg_vNS E β ≤ E.uS 0 - e + β * (tg_W E β - y) ↔
      e + β * y ≤ β * (tg_W E β - tg_vNS E β) := by
  constructor <;> intro h <;> linarith

/-- LS, (26.3.37)–(26.3.39), pp. 1112–1113: for `v_L ∈ [v^N_L, v**_L]` and a continuation value
`y ∈ [v^N_L, v**_L]` on the frontier, there is a transfer `e_S ≥ 0` satisfying (26.3.37a–c) iff
`y ∈ [v*_L, min{β⁻¹(v_L − u_L(0)), v**_L}]`. In particular `y ≥ v*_L`: no transition from
region I into region III. -/
theorem eq_26_3_39 (E : TGEnv) {β v y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hv : v ∈ Icc (tg_vNL E β) (tg_vss E β)) (hy : y ∈ Icc (tg_vNL E β) (tg_vss E β)) :
    (∃ e, 0 ≤ e ∧ E.uL 0 + e + β * y = v ∧
        E.uL E.tN + e + β * tg_vNL E β ≤ E.uL 0 + e + β * y ∧
        E.uS 0 + β * tg_vNS E β ≤ E.uS 0 - e + β * (tg_W E β - y)) ↔
      y ∈ Icc (tg_vstar E β) (min ((v - E.uL 0) / β) (tg_vss E β)) := by
  have hm := gr_vstar_mul E hβ0
  have hNL := gr_vNL_rec E hβ1
  have hk := gr_key E hβ1
  constructor
  · rintro ⟨e, he, ha, hb, _⟩
    refine ⟨?_, le_min ?_ hy.2⟩
    · have : β * tg_vstar E β ≤ β * y := by linarith
      exact le_of_mul_le_mul_left this hβ0
    · rw [le_div_iff₀ hβ0]
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨v - E.uL 0 - β * y, ?_, by ring, ?_, ?_⟩
    · have := (le_div_iff₀ hβ0).1 (h2.trans (min_le_left _ _))
      linarith
    · have : β * tg_vstar E β ≤ β * y := mul_le_mul_of_nonneg_left h1 hβ0.le
      linarith
    · rw [eq_26_3_38]
      linarith [hv.2]

/-- LS, (26.3.39), p. 1113: every admissible continuation value of `eq_26_3_39` is part of a
sustainable policy attaining `(v_L, W − v_L)`. -/
theorem rgn_regionI_multiplicity (E : TGEnv) {β v y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hv : v ∈ Icc (tg_vNL E β) (tg_vss E β))
    (hy : y ∈ Icc (tg_vstar E β) (min ((v - E.uL 0) / β) (tg_vss E β))) :
    ∃ t e, gr_Sust E β t e ∧ gr_vL E β t e 0 = v ∧ gr_vS E β t e 0 = tg_W E β - v ∧
      gr_vL E β t e 1 = y := by
  have he0 : 0 ≤ v - E.uL 0 - β * y := by
    have := (le_div_iff₀ hβ0).1 (hy.2.trans (min_le_left _ _))
    linarith
  obtain ⟨hs, hL, hS⟩ := gr_frontier_policy E hβ0 hβ1 hv ⟨hy.1, hy.2.trans (min_le_right _ _)⟩
    he0
  refine ⟨_, _, hs, hL, hS, ?_⟩
  rw [gr_vL_cons]
  rw [(gr_stat_sust E hβ0 hβ1 (c := (1 - β) * y - E.uL 0) ?_ ?_).2.1 0]
  · have h1 : (1 - β) ≠ 0 := by
      intro h
      linarith
    field_simp
    ring
  · rw [← div_le_div_iff_of_pos_right (by linarith : (0 : ℝ) < 1 - β), ← add_le_add_iff_left
      (E.uL 0 / (1 - β)), ← add_div, ← add_div, eq_26_3_21 E hβ0 hβ1]
    have : (E.uL 0 + ((1 - β) * y - E.uL 0)) / (1 - β) = y := by
      have h1 : (1 - β) ≠ 0 := by
        intro h
        linarith
      field_simp
      ring
    rw [this]
    exact hy.1
  · rw [← div_le_div_iff_of_pos_right (by linarith : (0 : ℝ) < 1 - β), ← add_le_add_iff_left
      (E.uL 0 / (1 - β)), ← add_div, ← add_div, eq_26_3_22]
    have : (E.uL 0 + ((1 - β) * y - E.uL 0)) / (1 - β) = y := by
      have h1 : (1 - β) ≠ 0 := by
        intro h
        linarith
      field_simp
      ring
    rw [this]
    exact hy.2.trans (min_le_right _ _)

/-- LS, p. 1114, region III revisited: at the lowest value `v_L = v^N_L` the admissible set
(26.3.39) is the single point `y = v*_L`, with transfer `e_S = 0`. -/
theorem rgn_regionIII_degenerate (E : TGEnv) {β : ℝ} (hβ0 : 0 < β)
    (hβc : tg_vstar E β ≤ tg_vss E β) :
    Icc (tg_vstar E β) (min ((tg_vNL E β - E.uL 0) / β) (tg_vss E β)) = {tg_vstar E β} ∧
      tg_vNL E β - E.uL 0 - β * tg_vstar E β = 0 := by
  have hm := gr_vstar_mul E hβ0
  have hq : (tg_vNL E β - E.uL 0) / β = tg_vstar E β := by
    rw [div_eq_iff hβ0.ne']
    linarith
  rw [hq, min_eq_left hβc, Icc_self]
  exact ⟨rfl, by linarith⟩

/-- LS, p. 1114, region III revisited: for `v_L ∈ (v^N_L, v*_L]` (and `β > β_c`) the admissible
set (26.3.39) is a nondegenerate interval, so it contains values `y > v*_L` at which `L`'s
participation constraint does not bind. -/
theorem rgn_regionIII_multiple (E : TGEnv) {β v : ℝ} (hβ0 : 0 < β)
    (hβc : tg_vstar E β < tg_vss E β) (hv : tg_vNL E β < v) :
    tg_vstar E β < min ((v - E.uL 0) / β) (tg_vss E β) := by
  have hm := gr_vstar_mul E hβ0
  refine lt_min ?_ hβc
  rw [lt_div_iff₀ hβ0]
  linarith

/-- LS, (26.3.40), p. 1113: in region II with `0 < t_L < t^N` and `y ∈ [v^N_L, v**_L]` on the
frontier, a transfer `e_S ≥ 0` satisfying (26.3.40a–c) exists iff
`v_L = u_L(t_L) + β(W − v^N_S)` and `y ≥ β⁻¹(v^N_L − u_L(t_L))`. -/
theorem eq_26_3_40 (E : TGEnv) {β t v y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hy : y ∈ Icc (tg_vNL E β) (tg_vss E β)) :
    (∃ e, 0 ≤ e ∧ E.uL t + e + β * y = v ∧
        E.uL E.tN + e + β * tg_vNL E β ≤ E.uL t + e + β * y ∧
        E.uS t - e + β * (tg_W E β - y) = E.uS t + β * tg_vNS E β) ↔
      v = E.uL t + β * (tg_W E β - tg_vNS E β) ∧ (tg_vNL E β - E.uL t) / β ≤ y := by
  have hNL := gr_vNL_rec E hβ1
  have hk := gr_key E hβ1
  constructor
  · rintro ⟨e, _, ha, hb, hc⟩
    refine ⟨by nlinarith, ?_⟩
    rw [div_le_iff₀ hβ0]
    linarith
  · rintro ⟨hv, hy'⟩
    rw [div_le_iff₀ hβ0] at hy'
    refine ⟨β * (tg_W E β - tg_vNS E β) - β * y, ?_, by rw [hv]; ring, by linarith,
      by ring⟩
    have : β * y ≤ β * tg_vss E β := mul_le_mul_of_nonneg_left hy.2 hβ0.le
    have hv1 : tg_vss E β ≤ tg_W E β - tg_vNS E β := by
      have h1 : 0 < 1 - β := by linarith
      have : tg_W E β - tg_vNS E β - tg_vss E β = (1 - β) * tg_DS E / (1 - β) := by
        unfold tg_W tg_vNS tg_vss tg_DS
        field_simp
        ring
      have h2 : 0 ≤ (1 - β) * tg_DS E / (1 - β) := by
        have := ((tg_DL_pos E).trans (tg_DL_lt_DS E)).le
        positivity
      linarith
    nlinarith

/-- LS, pp. 1113–1114: for `0 < t_L < t^N` the lower bound `β⁻¹(v^N_L − u_L(t_L))` of (26.3.40)
lies in region III: `v^N_L < β⁻¹(v^N_L − u_L(t_L)) < v*_L`. -/
theorem rgn_regionII_lower_in_III (E : TGEnv) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : t ∈ Ioo 0 E.tN) :
    tg_vNL E β < (tg_vNL E β - E.uL t) / β ∧ (tg_vNL E β - E.uL t) / β < tg_vstar E β := by
  have hm := gr_vstar_mul E hβ0
  have hNL := gr_vNL_rec E hβ1
  have h1 : E.uL t < E.uL E.tN :=
    E.uL_strictMonoOn ⟨ht.1.le, ht.2.le⟩ ⟨E.tN_pos.le, le_rfl⟩ ht.2
  have h2 : E.uL 0 < E.uL t := E.uL_strictMonoOn ⟨le_rfl, E.tN_pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  constructor
  · rw [lt_div_iff₀ hβ0]
    linarith
  · rw [div_lt_iff₀ hβ0]
    linarith

end LS.InternationalTrade
