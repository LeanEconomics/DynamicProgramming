/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import SearchAndMatching

/-!
# The benchmark search and matching model

HM, §5.6, pp. 264–272: the Petrosky-Nadeau–Zhang / Heiberger version of the DMP model.

Proved:
* the matching function `M = UV/(U^τ + V^τ)^{1/τ}` of p. 268 satisfies `0 < M ≤ min(U, V)`, so
  `κ_w = M/U` and `κ_f = M/V` lie in `(0, 1]` (`sm_match_le_min`);
* the CES mean `(U^τ + V^τ)^{1/τ}` is strictly decreasing in `τ > 0` (`sm_ces_strictAnti`);
  hence for `0 < M < min(U, V)` there is exactly one `τ > 0` with `M = UV/(U^τ + V^τ)^{1/τ}`
  (`sm_tau_existsUnique`) — the calibration `U = 0.1`, `κ_w = 0.45`, `κ_f = 0.71` meets this
  condition and gives `ω = 0.05` (`sm_calibration`); the value `1.2897` is numeric;
* (5.31d) as printed, `UV/(U^τ + V^τ)^{1−τ}`, gives `κ_w > 1` at `τ = 2`, `U = V = 0.9`
  (`eq_5_31d_printed_counterexample`);
* the aggregate resource constraint `C = Y − cV` from the budget (5.26), zero retained earnings
  and `T = Ub` (`sm_resource_constraint`);
* the envelope recursion for the net value of a job: with `M' = βu'(C')/u'(C)` it is
  `ψ = w − b + (1 − ω − κ_w)E[M'ψ']`; (5.30) as printed carries an extra `β` (the stochastic
  discount factor already contains `β`), as does the definition `ζ̃ = βE[M'ζ']` on p. 267,
  while (5.31i) is the single-`β` form (`eq_5_30`, `eq_5_30_printed_counterexample`,
  `eq_5_31i`);
* Nash bargaining: `w` maximises `ζ^{1−ϕ}ψ^ϕ` iff `ϕζ = (1 − ϕ)ψ` (Miao's `dm_nash_solution`);
  with the same sharing next period this yields (5.31g), `w = (1 − ϕ)b + ϕ(Z + cV/U)`
  (`sm_nash_sharing`, `sm_sharing_expectation`, `eq_5_31g`);
* the stationary system: `ω = M/N` (5.32e) and
  `ζ̃ = β(1 − ϕ)(1 − b)/(1 − β(1 − ω) + βϕκ_w)` (5.32f); the vacancy condition is `c = κ_fζ̃`,
  and the printed (5.32g) `c = κ_fζ` differs since `ζ̃ = βζ` (`eq_5_32`,
  `eq_5_32g_printed`).
-/

namespace HM.WeightedResiduals

open Real

/-- The CES mean `(U^τ + V^τ)^{1/τ}`. -/
noncomputable def smCES (τ U V : ℝ) : ℝ := (U ^ τ + V ^ τ) ^ (1 / τ)

/-- The matching function of p. 268, `M = UV/(U^τ + V^τ)^{1/τ}`. -/
noncomputable def smMatch (τ U V : ℝ) : ℝ := U * V / smCES τ U V

/-- `(x^τ)^{1/τ} = x` for `x ≥ 0`, `τ ≠ 0`. -/
theorem sm_rpow_inv {x τ : ℝ} (hx : 0 ≤ x) (hτ : τ ≠ 0) : (x ^ τ) ^ (1 / τ) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hτ, Real.rpow_one]

/-- HM, p. 268: for `U, V, τ > 0` the CES mean is at least `max(U, V)`; hence
`0 < M ≤ min(U, V)` and the rates `κ_w = M/U`, `κ_f = M/V` lie in `(0, 1]`. -/
theorem sm_match_le_min {τ U V : ℝ} (hτ : 0 < τ) (hU : 0 < U) (hV : 0 < V) :
    max U V ≤ smCES τ U V ∧ 0 < smMatch τ U V ∧ smMatch τ U V ≤ min U V ∧
      smMatch τ U V / U ≤ 1 ∧ smMatch τ U V / V ≤ 1 := by
  have hUτ : 0 < U ^ τ := Real.rpow_pos_of_pos hU τ
  have hVτ : 0 < V ^ τ := Real.rpow_pos_of_pos hV τ
  have hge : ∀ x, 0 < x → x ^ τ ≤ U ^ τ + V ^ τ → x ≤ smCES τ U V := by
    intro x hx h
    rw [smCES, ← sm_rpow_inv hx.le hτ.ne']
    exact Real.rpow_le_rpow (by positivity) h (by positivity)
  have h1 : U ≤ smCES τ U V := hge U hU (by linarith)
  have h2 : V ≤ smCES τ U V := hge V hV (by linarith)
  have hpos : 0 < smCES τ U V := lt_of_lt_of_le hU h1
  have hmU : smMatch τ U V ≤ U := by
    rw [smMatch, div_le_iff₀ hpos]
    nlinarith
  have hmV : smMatch τ U V ≤ V := by
    rw [smMatch, div_le_iff₀ hpos]
    nlinarith
  refine ⟨max_le h1 h2, by unfold smMatch; positivity, le_min hmU hmV, ?_, ?_⟩
  · rw [div_le_one hU]; exact hmU
  · rw [div_le_one hV]; exact hmV

/-- HM, p. 270: for `U, V > 0` the CES mean `(U^τ + V^τ)^{1/τ}` is strictly decreasing in
`τ > 0`. -/
theorem sm_ces_strictAnti {U V : ℝ} (hU : 0 < U) (hV : 0 < V) :
    StrictAntiOn (fun τ => smCES τ U V) (Set.Ioi 0) := by
  set m := max U V with hmdef
  have hm : 0 < m := lt_max_of_lt_left hU
  set s₁ := U / m
  set s₂ := V / m
  have hs₁ : 0 < s₁ := div_pos hU hm
  have hs₂ : 0 < s₂ := div_pos hV hm
  have hs₁1 : s₁ ≤ 1 := (div_le_one hm).mpr (le_max_left U V)
  have hs₂1 : s₂ ≤ 1 := (div_le_one hm).mpr (le_max_right U V)
  have hfac : ∀ τ, 0 < τ → smCES τ U V = m * (s₁ ^ τ + s₂ ^ τ) ^ (1 / τ) := by
    intro τ hτ
    have hU' : U = m * s₁ := by simp only [s₁]; field_simp
    have hV' : V = m * s₂ := by simp only [s₂]; field_simp
    rw [smCES, hU', hV', Real.mul_rpow hm.le hs₁.le, Real.mul_rpow hm.le hs₂.le, ← mul_add,
      Real.mul_rpow (by positivity) (by positivity), sm_rpow_inv hm.le hτ.ne']
  have hB : ∀ τ : ℝ, 1 < s₁ ^ τ + s₂ ^ τ := by
    intro τ
    rcases max_choice U V with h | h
    · have : s₁ = 1 := by
        change U / m = 1
        rw [hmdef, h]
        exact div_self hU.ne'
      rw [this, Real.one_rpow]
      linarith [Real.rpow_pos_of_pos hs₂ τ]
    · have : s₂ = 1 := by
        change V / m = 1
        rw [hmdef, h]
        exact div_self hV.ne'
      rw [this, Real.one_rpow]
      linarith [Real.rpow_pos_of_pos hs₁ τ]
  intro τ₁ h₁ τ₂ h₂ h12
  have h₁' : 0 < τ₁ := h₁
  have h₂' : 0 < τ₂ := h₂
  simp only
  rw [hfac τ₁ h₁', hfac τ₂ h₂']
  refine mul_lt_mul_of_pos_left ?_ hm
  have hle : s₁ ^ τ₂ + s₂ ^ τ₂ ≤ s₁ ^ τ₁ + s₂ ^ τ₁ :=
    add_le_add (Real.rpow_le_rpow_of_exponent_ge hs₁ hs₁1 h12.le)
      (Real.rpow_le_rpow_of_exponent_ge hs₂ hs₂1 h12.le)
  calc (s₁ ^ τ₂ + s₂ ^ τ₂) ^ (1 / τ₂) ≤ (s₁ ^ τ₁ + s₂ ^ τ₁) ^ (1 / τ₂) :=
        Real.rpow_le_rpow (by linarith [hB τ₂]) hle (by positivity)
    _ < (s₁ ^ τ₁ + s₂ ^ τ₁) ^ (1 / τ₁) :=
        Real.rpow_lt_rpow_of_exponent_lt (hB τ₁) (one_div_lt_one_div_of_lt h₁' h12)

/-- HM, pp. 268–270: if `0 < M < min(U, V)` there is exactly one `τ > 0` with
`M = UV/(U^τ + V^τ)^{1/τ}`; the book's `τ = 1.2897` is this root, computed numerically. -/
theorem sm_tau_existsUnique {U V M : ℝ} (hU : 0 < U) (hV : 0 < V) (hM : 0 < M) (hMU : M < U)
    (hMV : M < V) : ∃! τ, 0 < τ ∧ smMatch τ U V = M := by
  set T := U * V / M with hT
  have hiff : ∀ τ, 0 < τ → (smMatch τ U V = M ↔ smCES τ U V = T) := by
    intro τ hτ
    have hpos : 0 < smCES τ U V :=
      lt_of_lt_of_le hU ((sm_match_le_min hτ hU hV).1.trans' (le_max_left U V))
    rw [smMatch, hT, div_eq_iff hpos.ne', eq_div_iff hM.ne']
    constructor <;> intro h <;> linarith
  set m := max U V
  set n := min U V
  have hn : 0 < n := lt_min hU hV
  have hm : 0 < m := lt_max_of_lt_left hU
  have hTm : m < T := by
    rw [hT, lt_div_iff₀ hM]
    change max U V * M < U * V
    rcases max_choice U V with h | h <;> rw [h] <;> nlinarith
  have hnm : n ≤ m := min_le_max
  -- the bounds `2^{1/τ} n ≤ smCES τ ≤ 2^{1/τ} m`
  have hupper : ∀ τ, 0 < τ → smCES τ U V ≤ 2 ^ (1 / τ) * m := by
    intro τ hτ
    have h1 : U ^ τ ≤ m ^ τ := Real.rpow_le_rpow hU.le (le_max_left U V) hτ.le
    have h2 : V ^ τ ≤ m ^ τ := Real.rpow_le_rpow hV.le (le_max_right U V) hτ.le
    calc smCES τ U V ≤ (2 * m ^ τ) ^ (1 / τ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ = 2 ^ (1 / τ) * m := by
          rw [Real.mul_rpow (by norm_num) (by positivity), sm_rpow_inv hm.le hτ.ne']
  have hlower : ∀ τ, 0 < τ → 2 ^ (1 / τ) * n ≤ smCES τ U V := by
    intro τ hτ
    have h1 : n ^ τ ≤ U ^ τ := Real.rpow_le_rpow hn.le (min_le_left U V) hτ.le
    have h2 : n ^ τ ≤ V ^ τ := Real.rpow_le_rpow hn.le (min_le_right U V) hτ.le
    calc 2 ^ (1 / τ) * n = (2 * n ^ τ) ^ (1 / τ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), sm_rpow_inv hn.le hτ.ne']
      _ ≤ smCES τ U V := Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- a large `τ₂` with `smCES τ₂ < T`
  set q := T / m
  have hq : 1 < q := (one_lt_div hm).mpr hTm
  have hlogq : 0 < Real.log q := Real.log_pos hq
  set τ₂ := 2 * Real.log 2 / Real.log q
  have hτ₂ : 0 < τ₂ := by positivity
  have hf₂ : smCES τ₂ U V < T := by
    have h2 : (2 : ℝ) ^ (1 / τ₂) = Real.exp (Real.log q / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1
      simp only [τ₂]
      field_simp
    have h3 : Real.exp (Real.log q / 2) < q := by
      calc Real.exp (Real.log q / 2) < Real.exp (Real.log q) := Real.exp_lt_exp.mpr (by linarith)
        _ = q := Real.exp_log (by linarith)
    calc smCES τ₂ U V ≤ 2 ^ (1 / τ₂) * m := hupper τ₂ hτ₂
      _ < q * m := by rw [h2]; exact mul_lt_mul_of_pos_right h3 hm
      _ = T := by simp only [q]; field_simp
  -- a small `τ₁` with `T < smCES τ₁`
  set r := 2 * T / n
  have hTn : n < T := lt_of_le_of_lt hnm hTm
  have hr : 1 < r := by
    simp only [r]
    rw [one_lt_div hn]
    linarith
  have hlogr : 0 < Real.log r := Real.log_pos hr
  set τ₁ := Real.log 2 / Real.log r
  have hτ₁ : 0 < τ₁ := by positivity
  have hf₁ : T < smCES τ₁ U V := by
    have h2 : (2 : ℝ) ^ (1 / τ₁) = r := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have : Real.log 2 * (1 / τ₁) = Real.log r := by
        simp only [τ₁]
        field_simp
      rw [this, Real.exp_log (by linarith)]
    calc T < 2 * T := by linarith
      _ = 2 ^ (1 / τ₁) * n := by rw [h2]; simp only [r]; field_simp
      _ ≤ smCES τ₁ U V := hlower τ₁ hτ₁
  have hanti := sm_ces_strictAnti hU hV
  have h12 : τ₁ < τ₂ := by
    by_contra hcon
    have hle : τ₂ ≤ τ₁ := le_of_not_gt hcon
    have := hanti.antitoneOn hτ₂ hτ₁ hle
    linarith
  have hcont : ContinuousOn (fun τ => smCES τ U V) (Set.Icc τ₁ τ₂) := by
    have hpos : ∀ τ ∈ Set.Icc τ₁ τ₂, 0 < τ := fun τ hτ => lt_of_lt_of_le hτ₁ hτ.1
    refine ContinuousOn.rpow ?_ ?_ ?_
    · refine ContinuousOn.add ?_ ?_
      · exact (continuous_const.rpow continuous_id fun _ => Or.inl hU.ne').continuousOn
      · exact (continuous_const.rpow continuous_id fun _ => Or.inl hV.ne').continuousOn
    · exact continuousOn_const.div continuousOn_id fun τ hτ => (hpos τ hτ).ne'
    · intro τ _
      left
      exact (add_pos (Real.rpow_pos_of_pos hU τ) (Real.rpow_pos_of_pos hV τ)).ne'
  obtain ⟨τ, hτmem, hτval⟩ :=
    intermediate_value_Icc' h12.le hcont ⟨hf₂.le, hf₁.le⟩
  have hτpos : 0 < τ := lt_of_lt_of_le hτ₁ hτmem.1
  refine ⟨τ, ⟨hτpos, (hiff τ hτpos).mpr hτval⟩, ?_⟩
  rintro τ' ⟨hτ'pos, hτ'val⟩
  have h' : smCES τ' U V = T := (hiff τ' hτ'pos).mp hτ'val
  exact hanti.injOn hτ'pos hτpos (h'.trans hτval.symm)

/-- HM, p. 270 and Table 5.4: with `U = 0.1`, `κ_w = 0.45`, `κ_f = 0.71`, the stationary flows
are `M = κ_wU = 0.045` and `V = M/κ_f`, so `0 < M < min(U, V)` and a unique `τ > 0` exists;
the separation rate is `ω = M/N = κ_wU/(1 − U) = 0.05`. -/
theorem sm_calibration :
    let M : ℝ := 0.45 * 0.1
    let V : ℝ := M / 0.71
    M / (1 - 0.1) = 0.05 ∧ (∃! τ, 0 < τ ∧ smMatch τ 0.1 V = M) := by
  intro M V
  refine ⟨by norm_num [M], ?_⟩
  exact sm_tau_existsUnique (by norm_num) (by norm_num [V, M]) (by norm_num [M])
    (by norm_num [M]) (by norm_num [V, M])

/-- Correction to HM, (5.31d), p. 269: the matching function is printed
`M = UV/(U^τ + V^τ)^{1−τ}`; with `τ = 2` and `U = V = 0.9` this gives `M = 1.3122 > U`, i.e.
`κ_w > 1`. The text (p. 268) and the calibration use the exponent `1/τ`. -/
theorem eq_5_31d_printed_counterexample :
    (0.9 : ℝ) * 0.9 / ((0.9 : ℝ) ^ (2 : ℝ) + (0.9 : ℝ) ^ (2 : ℝ)) ^ (1 - (2 : ℝ)) = 1.3122 ∧
      (1.3122 : ℝ) / 0.9 > 1 := by
  refine ⟨?_, by norm_num⟩
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two]
  norm_num

/-- HM, p. 268: from the budget constraint (5.26) with equality, zero retained earnings
`v(S' − S) + RE = 0`, `RE = Y − wN − cV − dS`, and `T = Ub`, `U = 1 − N`, the aggregate resource
constraint is `C = Y − cV`. -/
theorem sm_resource_constraint {d S w N b T C v S' Y c V U : ℝ}
    (hbud : d * S + w * N + (1 - N) * b - T - C = v * (S' - S))
    (hRE : v * (S' - S) + (Y - w * N - c * V - d * S) = 0) (hT : T = U * b) (hU : U = 1 - N) :
    C = Y - c * V := by
  subst hT hU
  linarith

/-- **HM, (5.30)**, p. 266, from the envelope theorem: if the household's marginal value of an
employed member satisfies `J_N = u'(C)(w − b) + β(1 − ω − κ_w) ∑ₛ pₛ J'_N(s)` (one more employed
member raises next-period employment by `1 − ω − κ_w`), then `ψ := J_N/u'(C)` satisfies
`ψ = w − b + (1 − ω − κ_w) ∑ₛ pₛ Mₛψₛ'` with the stochastic discount factor
`Mₛ = βu'(C'ₛ)/u'(C)` (which already contains `β`) and `ψ'ₛ = J'_N(s)/u'(C'ₛ)`. -/
theorem eq_5_30 {n : ℕ} {β up w b ω κ JN : ℝ} (p up' JN' : Fin n → ℝ) (hup : 0 < up)
    (hup' : ∀ s, 0 < up' s)
    (henv : JN = up * (w - b) + β * (1 - ω - κ) * ∑ s, p s * JN' s) :
    JN / up = w - b + (1 - ω - κ) * ∑ s, p s * (β * up' s / up) * (JN' s / up' s) := by
  rw [henv]
  have e : ∀ s, p s * (β * up' s / up) * (JN' s / up' s) = β / up * (p s * JN' s) := by
    intro s
    have := hup' s
    field_simp
  simp only [e, ← Finset.mul_sum]
  field_simp

/-- Correction to HM, (5.30), p. 266: the printed recursion
`ψ = w − b + β(1 − ω − κ_w)E[Mψ']` discounts twice, since `M = β(C'/C)^{−η}` already contains
`β`. Example: one state, `β = 1/2`, `M = 1/2`, `ψ' = 1`, `1 − ω − κ_w = 1/2`: the envelope
recursion gives `ψ − (w − b) = 1/4`, the printed one `1/8`. -/
theorem eq_5_30_printed_counterexample :
    (1 / 2 : ℝ) * ((1 / 2) * 1) = 1 / 4 ∧ (1 / 2 : ℝ) * (1 / 2) * ((1 / 2) * 1) = 1 / 8 := by
  norm_num

/-- **HM, (5.31i)**, p. 269: with `M'ₛ = β(C'ₛ/C)^{−η}`, the expected discounted value
`ζ̃ = E[M'ζ']`, `ζ' = Z' − w' + (1 − ω)ζ̃'`, equals the printed single-`β` form
`β E[(C/C')^η (Z' − w' + (1 − ω)ζ̃')]`. -/
theorem eq_5_31i {n : ℕ} {β C η ω : ℝ} (p C' Z' w' ζ' : Fin n → ℝ) (hC : 0 < C)
    (hC' : ∀ s, 0 < C' s) :
    ∑ s, p s * (β * (C' s / C) ^ (-η)) * (Z' s - w' s + (1 - ω) * ζ' s) =
      β * ∑ s, p s * ((C / C' s) ^ η * (Z' s - w' s + (1 - ω) * ζ' s)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : (C' s / C) ^ (-η) = (C / C' s) ^ η := by
    rw [Real.rpow_neg (div_pos (hC' s) hC).le, ← Real.inv_rpow (div_pos (hC' s) hC).le, inv_div]
  rw [h]
  ring

/-- HM, p. 268 (Nash bargaining): for `0 < ϕ < 1`, with the firm's value `ζ = A − w` and the
worker's net value `ψ = w − B`, the wage `w` maximises `ψ^ϕ ζ^{1−ϕ}` over `ψ, ζ ≥ 0` iff
`ϕζ = (1 − ϕ)ψ` (Miao's `dm_nash_solution`). -/
theorem sm_nash_sharing {ϕ A B w : ℝ} (hϕ0 : 0 < ϕ) (hϕ1 : ϕ < 1) (hs : 0 < A - B) :
    (0 ≤ w - B ∧ 0 ≤ A - w ∧
      IsMaxOn (fun w' => (-B + w') ^ ϕ * (A - w') ^ (1 - ϕ)) {w' | 0 ≤ -B + w' ∧ 0 ≤ A - w'} w) ↔
      ϕ * (A - w) = (1 - ϕ) * (w - B) := by
  have h := Miao.SearchAndMatching.dm_nash_solution (x₀ := -B) (y₀ := A) (w := w) hϕ0 hϕ1
    (by linarith)
  rw [show w - B = -B + w by ring]
  exact h

/-- HM, p. 268: if the surplus is shared as `ψ'ₛ = (ϕ/(1 − ϕ))ζ'ₛ` in every state next period,
then `E[M'ψ'] = (ϕ/(1 − ϕ))E[M'ζ'] = (ϕ/(1 − ϕ))ζ̃`. -/
theorem sm_sharing_expectation {n : ℕ} {ϕ : ℝ} (p M ψ' ζ' : Fin n → ℝ)
    (h : ∀ s, ψ' s = ϕ / (1 - ϕ) * ζ' s) :
    ∑ s, p s * M s * ψ' s = ϕ / (1 - ϕ) * ∑ s, p s * M s * ζ' s := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h s]
  ring

/-- **HM, (5.31g)**, p. 268: with `ζ = Z − w + (1 − ω)ζ̃`,
`ψ = w − b + (1 − ω − κ_w)E[M'ψ']`, the sharing rule `ϕζ = (1 − ϕ)ψ` now and next period
(`E[M'ψ'] = (ϕ/(1 − ϕ))ζ̃`), the vacancy condition `c = κ_fζ̃` and consistent matching
`κ_wU = κ_fV`, the wage is `w = (1 − ϕ)b + ϕ(Z + cV/U)`. -/
theorem eq_5_31g {ϕ Z w ω ζt b κw κf c U V X : ℝ} (hϕ1 : ϕ < 1) (hU : U ≠ 0)
    (hshare : ϕ * (Z - w + (1 - ω) * ζt) = (1 - ϕ) * (w - b + (1 - ω - κw) * X))
    (hX : X = ϕ / (1 - ϕ) * ζt) (hc : c = κf * ζt) (hmatch : κw * U = κf * V) :
    w = (1 - ϕ) * b + ϕ * (Z + c * V / U) := by
  have h1 : 1 - ϕ ≠ 0 := by linarith
  have hX' : (1 - ϕ) * X = ϕ * ζt := by rw [hX]; field_simp
  have hcV : c * V / U = κw * ζt := by
    rw [hc]
    field_simp
    linear_combination ζt * hmatch.symm
  rw [hcV]
  linear_combination -hshare - (1 - ω - κw) * hX'

/-- **HM, (5.32e)–(5.32f)**, p. 269: in the stationary equilibrium (`Z = 1`, constant `C`, so
`ζ̃ = βζ`), with `ζ = 1 − w + (1 − ω)ζ̃`, the wage (5.32h) `w = (1 − ϕ)b + ϕ(1 + cV/U)`,
`c = κ_fζ̃` and `M = κ_wU = κ_fV`, `N = 1 − U`, `N = (1 − ω)N + M`:
`ω = M/N` and `ζ̃ = β(1 − ϕ)(1 − b)/(1 − β(1 − ω) + βϕκ_w)`. -/
theorem eq_5_32 {β ϕ b ω ζ ζt w c κw κf U V N M : ℝ} (hU : U ≠ 0) (hN : N ≠ 0)
    (hden : 1 - β * (1 - ω) + β * ϕ * κw ≠ 0)
    (hζt : ζt = β * ζ) (hζ : ζ = 1 - w + (1 - ω) * ζt)
    (hw : w = (1 - ϕ) * b + ϕ * (1 + c * V / U)) (hc : c = κf * ζt)
    (hMU : M = κw * U) (hMV : M = κf * V) (hNs : N = (1 - ω) * N + M) :
    ω = M / N ∧ ζt = β * (1 - ϕ) * (1 - b) / (1 - β * (1 - ω) + β * ϕ * κw) := by
  refine ⟨by field_simp; linarith, ?_⟩
  have hcV : c * V / U = κw * ζt := by
    rw [hc]
    field_simp
    linear_combination ζt * (hMV.symm.trans hMU)
  rw [eq_div_iff hden]
  rw [hcV] at hw
  linear_combination hζt + β * hζ - β * hw

/-- Correction to HM, (5.32g), p. 269: the vacancy condition is `c = κ_fζ̃`, not `c = κ_fζ`.
In the stationary equilibrium `ζ̃ = βζ`, so the two differ whenever `β ≠ 1`, `κ_f ≠ 0` and
`ζ ≠ 0`. -/
theorem eq_5_32g_printed {β κf ζ : ℝ} (hβ : β ≠ 1) (hκ : κf ≠ 0) (hζ : ζ ≠ 0) :
    κf * (β * ζ) ≠ κf * ζ := by
  intro h
  have : β * ζ = ζ := mul_left_cancel₀ hκ h
  have : (β - 1) * ζ = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hβ (by linarith)
  · exact hζ h1

end HM.WeightedResiduals
