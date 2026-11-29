/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMOLGUncertainty.Preferences
import HMOLGPerfectForesight.Laffer

/-!
# The household's budget, terminal period and labour supply

Heer and Maußner (HM), §11.2.1, (11.6), (11.14), (11.19), pp. 632–637; §11.2.2, (11.32)–(11.35),
pp. 647–649; §11.3.2, Example 11.3.1, (11.40)–(11.41), (11.52)–(11.53), pp. 675–679; §11.3.4,
(11.61), p. 700.

* `eq_11_19`: equal first-order conditions for capital and bonds give
  `r^b = (1 − τ^k)(r − δ)` (via Chapter 10's `eq_10_23_no_arbitrage`).
* `eq_11_14`: with `a = k + b` and `R^b = 1 + (1 − τ^k)(r − δ)`, dividing the budget (11.6) by
  `A_t` (`A_{t+1} = (1 + g_A)A_t`) gives the stationary budget (11.14).
* `eq_11_32`, `eq_11_33`: in the last period `ã^{T+1} = 0`, so
  `c̃^T = (p̃en + [1 + (1 − τ^k)(r − δ)]ã^T + t̃r)/(1 + τ^c)` and `ṽ^T = (c̃^T)^{γ(1−η)}/(1 − η)`.
* `eq_11_34_ratio`, `eq_11_35`, `eq_11_35_converse`: the labour condition (11.34) and the
  budget give the closed form (11.35), `l = γ − (1 − γ)M/W` with
  `M = [1 + (1 − τ^k)(r − δ)]ã + t̃r − (1 + g_A)ã′` and `W = (1 − τ^l − τ^p)εw`; the consumption
  tax cancels.
* `labour_index_le`, `eq_11_35_constrained`, `eq_11_61a`: with the bounds `0 ≤ l ≤ l_max < 1`
  (p. 649), the clipped value `min l_max (max 0 (γ − (1 − γ)M/W))` maximises utility over the
  admissible hours, and with only `l ≥ 0` (11.61a) the value `max 0 (γ − (1 − γ)M/W)` does
  (`eq_11_61a`): the clipping in the text is the Kuhn–Tucker solution.
* `eq_11_52_worker`, `eq_11_52_retiree`, `eq_11_53a`, `eq_11_53b`: the stationary budget and
  first-order conditions of Example 11.3.1. **Correction**: in (11.53b) as printed the factor
  `(1 + g_A)` multiplies current consumption, `((1 + g_A)c̃^s_t)^{γ(1−η)−1}`; dividing the Euler
  equation in levels by `A_t^{γ(1−η)−1}` puts it on next period's consumption
  (`eq_11_53b`), and the printed form is not equivalent for `g_A ≠ 0`, `γ(1 − η) ≠ 1`
  (`eq_11_53b_printed_counterexample`).
-/

namespace HM.OLGUncertainty

open Real HM.OLGPerfectForesight

/-- HM, (11.19), p. 637: if the first-order conditions for capital and bonds hold with the same
multiplier, `r^b = R^b − 1 = (1 − τ^k)(r − δ)` (Chapter 10's no-arbitrage condition). -/
theorem eq_11_19 {lam lam' β φ τk r δ Rb : ℝ} (h : β * φ * lam' ≠ 0)
    (hc : 0 = lam - β * φ * lam' * (1 + (1 - τk) * (r - δ)))
    (hd : 0 = lam - β * φ * lam' * Rb) : Rb - 1 = (1 - τk) * (r - δ) := by
  rw [eq_10_23_no_arbitrage h hc hd]
  ring

/-- **HM, (11.14), p. 635.** The budget (11.6) in levels,
`(1 + τ^c)c + k′ + b′ = y + (1 − τ^k)(r − δ)k + k + R^b b + tr`, with `R^b = 1 + (1 − τ^k)(r − δ)`,
`a = k + b`, `x = Ax̃` for `x ∈ {c, y, a, tr}` and next-period assets `a′ = (1 + g_A)Aã′`, is
the stationary budget `0 = ỹ + [1 + (1 − τ^k)(r − δ)]ã + t̃r − (1 + τ^c)c̃ − (1 + g_A)ã′`. -/
theorem eq_11_14 {A g τc τk r δ Rb ct yt av tr av' k b k' b' : ℝ} (hA : A ≠ 0)
    (hRb : Rb = 1 + (1 - τk) * (r - δ)) (ha : A * av = k + b)
    (ha' : (1 + g) * A * av' = k' + b')
    (hbud : (1 + τc) * (A * ct) + k' + b' = A * yt + (1 - τk) * (r - δ) * k + k + Rb * b + A * tr) :
    0 = yt + (1 + (1 - τk) * (r - δ)) * av + tr - (1 + τc) * ct - (1 + g) * av' := by
  have h : A * (yt + (1 + (1 - τk) * (r - δ)) * av + tr - (1 + τc) * ct - (1 + g) * av') = 0 := by
    rw [hRb] at hbud
    linear_combination (1 + (1 - τk) * (r - δ)) * ha - ha' - hbud
  rcases mul_eq_zero.1 h with h1 | h1
  · exact absurd h1 hA
  · exact h1.symm

/-- HM, (11.33), p. 647: in the last period `ã^{T+1} = 0`, so the stationary budget gives
`c̃^T = (p̃en + [1 + (1 − τ^k)(r − δ)]ã^T + t̃r)/(1 + τ^c)`. -/
theorem eq_11_33 {g τc τk r δ pen av tr ct : ℝ} (hτ : 1 + τc ≠ 0)
    (hbud : 0 = pen + (1 + (1 - τk) * (r - δ)) * av + tr - (1 + τc) * ct - (1 + g) * 0) :
    ct = (pen + (1 + (1 - τk) * (r - δ)) * av + tr) / (1 + τc) := by
  field_simp
  linarith

/-- HM, (11.32), p. 647: the value in the last period, with no work (`l = 0`), is
`u(c̃^T, 1) = (c̃^T)^{γ(1−η)}/(1 − η)`. -/
theorem eq_11_32 {γ η c : ℝ} (hc : 0 ≤ c) : cdUtil γ η c 0 = c ^ (γ * (1 - η)) / (1 - η) := by
  rw [cdUtil_eq hc (by norm_num)]
  simp

/-- HM, (11.34), p. 648: for the utility (11.3) the marginal rate of substitution between leisure
and consumption is `u_{1−l}/u_c = ((1 − γ)/γ)c̃/(1 − l)` (Chapter 10's `eq_10_53a_ratio`); (11.34)
equates it to the net wage `(1 − τ^l − τ^p)εw/(1 + τ^c)`. -/
theorem eq_11_34_ratio {γ η c l : ℝ} (hγ : γ ≠ 0) (hc : 0 < c) (hl : l < 1) :
    (1 - γ) * (c ^ (γ * (1 - η)) * (1 - l) ^ ((1 - γ) * (1 - η) - 1)) /
      (γ * (c ^ (γ * (1 - η) - 1) * (1 - l) ^ ((1 - γ) * (1 - η))))
      = (1 - γ) / γ * (c / (1 - l)) :=
  eq_10_53a_ratio hγ hc hl

/-- **HM, (11.35), p. 649.** If the labour condition (11.34),
`W/(1 + τ^c) = ((1 − γ)/γ)c̃/(1 − l)` with `W = (1 − τ^l − τ^p)εw > 0`, and the budget
`(1 + τ^c)c̃ = Wl + M` hold, then `l = γ − (1 − γ)M/W` (the consumption tax cancels). -/
theorem eq_11_35 {γ τc W M c l : ℝ} (hγ : γ ≠ 0) (hτ : 1 + τc ≠ 0) (hW : W ≠ 0) (hl : l ≠ 1)
    (hfoc : W / (1 + τc) = (1 - γ) / γ * (c / (1 - l))) (hbud : (1 + τc) * c = W * l + M) :
    l = γ - (1 - γ) * M / W := by
  have h1 : 1 - l ≠ 0 := sub_ne_zero.2 (Ne.symm hl)
  have hc : c = (W * l + M) / (1 + τc) := by field_simp; linarith
  rw [hc] at hfoc
  field_simp at hfoc
  field_simp
  linear_combination -hfoc

/-- HM, (11.35), p. 649, conversely: the closed form and the budget satisfy (11.34). -/
theorem eq_11_35_converse {γ τc W M c l : ℝ} (hγ : γ ≠ 0) (hτ : 1 + τc ≠ 0) (hW : W ≠ 0)
    (hl : l ≠ 1) (h35 : l = γ - (1 - γ) * M / W) (hbud : (1 + τc) * c = W * l + M) :
    W / (1 + τc) = (1 - γ) / γ * (c / (1 - l)) := by
  have h1 : 1 - l ≠ 0 := sub_ne_zero.2 (Ne.symm hl)
  have hc : c = (W * l + M) / (1 + τc) := by field_simp; linarith
  have key : (1 - γ) * (W * l + M) = γ * W * (1 - l) := by rw [h35]; field_simp; ring
  rw [hc]
  field_simp
  linear_combination (-(1 : ℝ)) * key

/-- The static labour index `γ ln(Wl + M) + (1 − γ)ln(1 − l)`: the logarithm of the
Cobb–Douglas index `(Wl + M)^γ(1 − l)^{1−γ}`. -/
noncomputable def labourIndex (γ W M l : ℝ) : ℝ :=
  γ * Real.log (W * l + M) + (1 - γ) * Real.log (1 - l)

/-- The Kuhn–Tucker step behind (11.35) and (11.61a): if `l⋆ < 1`, `Wl⋆ + M > 0` and `l⋆` is the
projection of the unconstrained solution `l_u = γ − (1 − γ)M/W` on the feasible set in the sense
`(l − l⋆)(l_u − l⋆) ≤ 0`, then `l⋆` maximises the labour index at every feasible `l < 1`. -/
theorem labour_index_le {γ W M l ls : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hW : 0 < W) (hls : ls < 1)
    (hcs : 0 < W * ls + M) (hl : l < 1) (hc : 0 < W * l + M)
    (hproj : (l - ls) * (γ - (1 - γ) * M / W - ls) ≤ 0) :
    labourIndex γ W M l ≤ labourIndex γ W M ls := by
  unfold labourIndex
  have h1 : 0 < 1 - ls := sub_pos.2 hls
  have h2 : 0 < 1 - l := sub_pos.2 hl
  have hlog1 : Real.log (W * l + M) - Real.log (W * ls + M) ≤ (W * l + M) / (W * ls + M) - 1 := by
    rw [← Real.log_div hc.ne' hcs.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hc hcs)
  have hlog2 : Real.log (1 - l) - Real.log (1 - ls) ≤ (1 - l) / (1 - ls) - 1 := by
    rw [← Real.log_div h2.ne' h1.ne']
    exact Real.log_le_sub_one_of_pos (div_pos h2 h1)
  have hkey : γ * ((W * l + M) / (W * ls + M) - 1) + (1 - γ) * ((1 - l) / (1 - ls) - 1)
      = (l - ls) * (γ - (1 - γ) * M / W - ls) * (W / ((W * ls + M) * (1 - ls))) := by
    field_simp
    ring
  have hneg : (l - ls) * (γ - (1 - γ) * M / W - ls) * (W / ((W * ls + M) * (1 - ls))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hproj (div_nonneg hW.le (mul_pos hcs h1).le)
  nlinarith [mul_le_mul_of_nonneg_left hlog1 hγ0.le,
    mul_le_mul_of_nonneg_left hlog2 (sub_pos.2 hγ1).le]

/-- **HM, (11.35) with the bounds of p. 649.** With hours restricted to `[0, l_max]`,
`l_max < 1`, and `Wl_max + M > 0`, the clipped value `l⋆ = min l_max (max 0 l_u)`,
`l_u = γ − (1 − γ)M/W`, maximises the labour index over all admissible hours. -/
theorem eq_11_35_constrained {γ W M lmax l : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hW : 0 < W)
    (hlmax0 : 0 ≤ lmax) (hlmax : lmax < 1) (hfeas : 0 < W * lmax + M) (hl0 : 0 ≤ l)
    (hl1 : l ≤ lmax) (hc : 0 < W * l + M) :
    labourIndex γ W M l ≤ labourIndex γ W M (min lmax (max 0 (γ - (1 - γ) * M / W))) := by
  set lu := γ - (1 - γ) * M / W with hlu
  have hWlu : W * lu + M = γ * (W + M) := by rw [hlu]; field_simp; ring
  refine labour_index_le hγ0 hγ1 hW (lt_of_le_of_lt (min_le_left _ _) hlmax) ?_
    (lt_of_le_of_lt hl1 hlmax) hc ?_
  · rcases le_total lmax (max 0 lu) with h | h
    · rw [min_eq_left h]; exact hfeas
    · rw [min_eq_right h]
      rcases le_total lu 0 with h' | h'
      · rw [max_eq_left h']
        have : 0 ≤ M := by
          have : γ * W ≤ (1 - γ) * M := by
            have := h'; rw [hlu, sub_nonpos, le_div_iff₀ hW] at this; linarith
          nlinarith
        rcases this.lt_or_eq with hM | hM
        · simpa using hM
        · -- `M = 0` forces `γW ≤ 0`, impossible
          exfalso
          have : γ * W ≤ (1 - γ) * M := by
            have := h'; rw [hlu, sub_nonpos, le_div_iff₀ hW] at this; linarith
          rw [← hM] at this; nlinarith
      · rw [max_eq_right h', hWlu]
        have : 0 < W + M := by nlinarith
        positivity
  · rcases le_total lmax (max 0 lu) with h | h
    · rw [min_eq_left h]
      have : lmax ≤ lu ∨ lmax = 0 := by
        rcases le_total lu 0 with h' | h'
        · rw [max_eq_left h'] at h; right; linarith
        · rw [max_eq_right h'] at h; left; exact h
      rcases this with h' | h'
      · nlinarith
      · have : l = 0 := by linarith
        subst this; rw [h']; simp
    · rw [min_eq_right h]
      rcases le_total lu 0 with h' | h'
      · rw [max_eq_left h']; nlinarith
      · rw [max_eq_right h', ← hlu]; simp

/-- **HM, (11.61a), p. 700.** With only the constraint `l ≥ 0` (and `W + M > 0`), the clipped
value `max{0, γ − (1 − γ)M/W}` maximises the labour index over all `l ∈ [0, 1)` with positive
consumption: setting a negative solution to zero is the Kuhn–Tucker solution. -/
theorem eq_11_61a {γ W M l : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hW : 0 < W) (hWM : 0 < W + M)
    (hl0 : 0 ≤ l) (hl1 : l < 1) (hc : 0 < W * l + M) :
    labourIndex γ W M l ≤ labourIndex γ W M (max 0 (γ - (1 - γ) * M / W)) := by
  set lu := γ - (1 - γ) * M / W with hlu
  have hWlu : W * lu + M = γ * (W + M) := by rw [hlu]; field_simp; ring
  have hlu1 : lu < 1 := by
    rw [hlu, sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hW] at *
    nlinarith
  rcases le_total lu 0 with h | h
  · rw [max_eq_left h]
    have hM : 0 < M := by
      have : γ * W ≤ (1 - γ) * M := by
        have := h; rw [hlu, sub_nonpos, le_div_iff₀ hW] at this; linarith
      by_contra hM; push Not at hM; nlinarith
    exact labour_index_le hγ0 hγ1 hW (by norm_num) (by simpa using hM) hl1 hc (by nlinarith)
  · rw [max_eq_right h]
    exact labour_index_le hγ0 hγ1 hW hlu1 (by rw [hWlu]; positivity) hl1 hc (by rw [← hlu]; simp)

/-! ### Example 11.3.1: stationary budget and first-order conditions -/

/-- **HM, (11.52), p. 679, workers**, from (11.40): dividing
`k^{s+1}_{t+1} = [1 + (1 − τ^k)r]k^s + (1 − τ^l − τ^p)wAȳ^sl^s + tr − (1 + τ^c)c^s` by `A_t`
(`k^{s+1}_{t+1} = (1 + g_A)A_tk̃^{s+1}_{t+1}`) gives
`(1 + τ^c)c̃ + (1 + g_A)k̃′ − [1 + (1 − τ^k)r]k̃ = (1 − τ^l − τ^p)wȳ^sl + t̃r`. -/
theorem eq_11_52_worker {A g τc τk τl τp r w y l kt kt' ct tr : ℝ} (hA : A ≠ 0)
    (h40 : (1 + g) * A * kt' = (1 + (1 - τk) * r) * (A * kt) + (1 - τl - τp) * w * A * y * l
      + A * tr - (1 + τc) * (A * ct)) :
    (1 + τc) * ct + (1 + g) * kt' - (1 + (1 - τk) * r) * kt = (1 - τl - τp) * w * y * l + tr := by
  have : A * ((1 + τc) * ct + (1 + g) * kt' - (1 + (1 - τk) * r) * kt
      - ((1 - τl - τp) * w * y * l + tr)) = 0 := by linear_combination h40
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hA
  · linarith

/-- HM, (11.52), p. 679, retirees, from (11.41). -/
theorem eq_11_52_retiree {A g τc τk r kt kt' ct pen tr : ℝ} (hA : A ≠ 0)
    (h41 : (1 + g) * A * kt' = (1 + (1 - τk) * r) * (A * kt) + A * pen + A * tr
      - (1 + τc) * (A * ct)) :
    (1 + τc) * ct + (1 + g) * kt' - (1 + (1 - τk) * r) * kt = pen + tr := by
  have : A * ((1 + τc) * ct + (1 + g) * kt' - (1 + (1 - τk) * r) * kt - (pen + tr)) = 0 := by
    linear_combination h41
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hA
  · linarith

/-- **HM, (11.53a), p. 679.** The labour condition in levels,
`((1 − γ)/γ)c/(1 − l) = (1 − τ^l − τ^p)wAȳ^s/(1 + τ^c)` with `c = Ac̃`, is
`(1 − τ^l − τ^p)wȳ^s(1 − l) = ((1 − γ)/γ)(1 + τ^c)c̃`. -/
theorem eq_11_53a {A γ τc τl τp w y l ct : ℝ} (hA : A ≠ 0) (hγ : γ ≠ 0) (hτ : 1 + τc ≠ 0)
    (hl : 1 - l ≠ 0)
    (hfoc : (1 - γ) / γ * (A * ct / (1 - l)) = (1 - τl - τp) * w * A * y / (1 + τc)) :
    (1 - τl - τp) * w * y * (1 - l) = (1 - γ) / γ * (1 + τc) * ct := by
  field_simp at hfoc ⊢
  linear_combination -hfoc

/-- **HM, (11.53b), p. 679, corrected.** The Euler equation in levels (deterministic paths),
`c^e(1 − l)^f = βφ^s[1 + (1 − τ^k)r′]c′^e(1 − l′)^f` with `e = γ(1 − η) − 1`,
`f = (1 − γ)(1 − η)`, `c = A_tc̃` and `c′ = (1 + g_A)A_tc̃′`, is
`c̃^e(1 − l)^f = βφ^s[1 + (1 − τ^k)r′]((1 + g_A)c̃′)^e(1 − l′)^f`: the growth factor belongs to
next period's consumption. -/
theorem eq_11_53b {A g e f β φ R ct ct' l l' : ℝ} (hA : 0 < A) (hg : 0 < 1 + g) (hc : 0 ≤ ct)
    (hc' : 0 ≤ ct')
    (heul : (A * ct) ^ e * (1 - l) ^ f = β * φ * R * (((1 + g) * A * ct') ^ e * (1 - l') ^ f)) :
    ct ^ e * (1 - l) ^ f = β * φ * R * (((1 + g) * ct') ^ e * (1 - l') ^ f) := by
  rw [Real.mul_rpow hA.le hc, show (1 + g) * A * ct' = A * ((1 + g) * ct') by ring,
    Real.mul_rpow hA.le (mul_nonneg hg.le hc')] at heul
  have hAe : 0 < A ^ e := Real.rpow_pos_of_pos hA e
  have : A ^ e * (ct ^ e * (1 - l) ^ f - β * φ * R * (((1 + g) * ct') ^ e * (1 - l') ^ f)) = 0 := by
    linear_combination heul
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hAe.ne'
  · linarith

/-- HM, (11.53b), p. 679 (correction): the printed form
`((1 + g_A)c̃)^e(1 − l)^f = βφ[1 + (1 − τ^k)r′]c̃′^e(1 − l′)^f` is not equivalent to the corrected
one: for every `g_A > 0` and `e ≠ 0` there are `c̃ = c̃′ = 1`, `l = l′ = 0` and a gross return
`βφR = (1 + g_A)^{−e}` for which the corrected equation holds and the printed one fails. -/
theorem eq_11_53b_printed_counterexample {g e : ℝ} (hg : 0 < g) (he : e ≠ 0) :
    ∃ bR : ℝ, (1 : ℝ) ^ e * (1 - 0) ^ (0 : ℝ) = bR * (((1 + g) * 1) ^ e * (1 - 0) ^ (0 : ℝ)) ∧
      ((1 + g) * 1) ^ e * (1 - 0) ^ (0 : ℝ) ≠ bR * ((1 : ℝ) ^ e * (1 - 0) ^ (0 : ℝ)) := by
  have hpos : 0 < (1 + g) ^ e := Real.rpow_pos_of_pos (by linarith) e
  have hne : (1 + g) ^ e ≠ 1 := by
    intro h
    have := congrArg Real.log h
    rw [Real.log_rpow (by linarith), Real.log_one] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact he h1
    · have : (1 : ℝ) < 1 + g := by linarith
      exact (Real.log_pos this).ne' h1
  refine ⟨1 / (1 + g) ^ e, ?_, ?_⟩
  · simp only [Real.one_rpow, mul_one, sub_zero, Real.rpow_zero]
    field_simp
  · simp only [Real.one_rpow, mul_one, sub_zero, Real.rpow_zero]
    intro h
    field_simp at h
    have : ((1 + g) ^ e - 1) * ((1 + g) ^ e + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hne (by linarith)
    · linarith

end HM.OLGUncertainty
