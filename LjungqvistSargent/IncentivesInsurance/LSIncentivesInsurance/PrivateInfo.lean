/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import RecursiveContracts.HIOptimal
import RecursiveContracts.HIConcavity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Insurance with asymmetric information (LS §21.5)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., §21.5, pp. 897–908.

The Thomas–Worrall (1990) model of §21.5 is Miao's §22.3 model `Miao.RecursiveContracts.HIModel`
(LS's transfer `bₛ` is Miao's `cᵢ`; the incomes are `θ`). The restatements here are in LS's
numbering; the substantial proofs are Miao's:
* (21.5.1)–(21.5.5): the Bellman equation has a unique bounded solution, decreasing
  (`eq_21_5_1`, from `proposition_22_3_1`), which satisfies the bounds (21.5.6) (`eq_21_5_6`);
* §21.5.1 monotonicity `b_{s−1} ≥ bₛ`, `w_{s−1} ≤ wₛ`; §21.5.2 local constraints suffice;
* §21.5.3 the Proposition: `P` is concave under Condition A (`ai_proposition_concave`);
* §21.5.4 the local downward constraints can be taken binding (`hi_proposition_22_3_2_concave`),
  §21.5.5 coinsurance (`ai_coinsurance`), §21.5.8 `w₁ < v < w_S` (`lemma_22_3_3`), §21.5.9
  immiseration (`proposition_22_3_4`, instance `hi_poverty_example`).

New here:
* (21.5.14) from (21.5.12)–(21.5.13) by telescoping the multipliers (`eq_21_5_14`);
* §21.5.7: with all `μₛ = 0`, (21.5.11)–(21.5.12) give (21.3.12) (`ai_no_ic_binding`);
* the limits of `P'` at the ends of the domain (p. 899): `P'(v) → 0` as `v → −∞` when `P` is
  bounded there (Ljungqvist and Sargent's domain `u : (a, ∞) → ℝ`), and `P'(v) → −∞` as
  `v ↑ v_max` when `P → −∞` there, for concave differentiable `P` (`ai_deriv_tendsto_atBot`,
  `ai_deriv_tendsto_vmax`; instance `ai_deriv_tendsto_atBot_instance`);
* footnote 8: the Taylor expansion gives `P(w̄) + ½ε²P''(w̄)`, not the printed
  `P(w̄) + ε²P''(w̄)` (`ai_footnote_8`, `ai_footnote_8_printed_false`); the main text's spreading
  cost `−0.5ε²P''(w̄)` is right.
-/

namespace LS.IncentivesInsurance

open Finset Filter Topology Miao.RecursiveContracts

/-- LS, (21.5.1)–(21.5.5), p. 898: the Bellman equation has a solution `P` within the bounds
(21.5.6), unique there, and `P` is decreasing (Miao, Proposition 22.3.1). -/
theorem eq_21_5_1 (M : HIModel) :
    ∃ P : ℝ → ℝ, hi_InF M P ∧ (∀ v < hi_vmax M, hi_T M P v = P v) ∧
      (∀ Q : ℝ → ℝ, hi_InF M Q → (∀ v < hi_vmax M, hi_T M Q v = Q v) →
        ∀ v < hi_vmax M, Q v = P v) ∧ AntitoneOn P (Set.Iio (hi_vmax M)) :=
  proposition_22_3_1 M

/-- LS, (21.5.6), p. 899: `−b̄(v)/(1 − β) ≤ P(v) ≤ Σₛ Πₛ [yₛ − c̄(v)]/(1 − β)` for the value
function `P = hi_P M`. -/
theorem eq_21_5_6 (M : HIModel) : hi_InF M (hi_P M) := hi_P_InF M

/-- LS, §21.5.1, p. 900: incentive compatibility implies `b_{s−1} ≥ bₛ` and `w_{s−1} ≤ wₛ`. -/
theorem ai_monotone (M : HIModel) (b w : Fin (M.N + 1) → ℝ) (h : hi_IC M b w) :
    Antitone b ∧ Monotone w := lemma_22_3_1 M b w h

/-- LS, §21.5.2, p. 901: the local downward and upward constraints imply all constraints. -/
theorem ai_local_enough (M : HIModel) (b w : Fin (M.N + 1) → ℝ) (h : hi_LocalIC M b w) :
    hi_IC M b w := lemma_22_3_2 M b w h

/-- LS, §21.5.3, Proposition, p. 901: under Condition A (and Thomas and Worrall's assumptions on
`u`), the value function is concave. -/
theorem ai_proposition_concave (M : HIModel) {u' u'' : ℝ → ℝ}
    (hu : assumption_22_3_1 M.u u' u'') : ConcaveOn ℝ (Set.Iio (hi_vmax M)) (hi_P M) :=
  proposition_22_3_1_concave M hu

/-- LS, §21.5.5, (21.5.9)–(21.5.10), p. 903: coinsurance — the household's utility rises strictly
and the planner's profit weakly with the income realisation, at an optimal contract, under the
Assumption that `P` is strictly concave. -/
theorem ai_coinsurance (M : HIModel) {f : ℝ → ℝ} (hf : assumption_22_3_2 M f) {v : ℝ}
    {b w : Fin (M.N + 1) → ℝ} (hopt : hi_Optimal M f v b w) (i : Fin M.N) :
    M.u (M.θ i.castSucc + b i.castSucc) + M.β * w i.castSucc <
        M.u (M.θ i.succ + b i.succ) + M.β * w i.succ ∧
      -b i.castSucc + M.β * f (w i.castSucc) ≤ -b i.succ + M.β * f (w i.succ) :=
  proposition_22_3_3 M hf hopt i

/-- Telescoping: `Σ_{s=1}^{S} (μ_{s+1} − μₛ) = μ_{S+1} − μ₁`. -/
theorem ai_telescope (μ : ℕ → ℝ) (S : ℕ) :
    ∑ s ∈ Ioc 0 S, (μ (s + 1) - μ s) = μ (S + 1) - μ 1 := by
  induction S with
  | zero => simp
  | succ S ih => rw [sum_Ioc_succ_top (Nat.zero_le S), ih]; ring

/-- LS, (21.5.14), p. 904: summing (21.5.12) `Πₛ [P'(wₛ) + λ] = μ_{s+1} − μₛ` over `s` with
`μ₁ = μ_{S+1} = 0`, and using the envelope condition (21.5.13) `P'(v) = −λ`, gives
`Σₛ Πₛ P'(wₛ) = P'(v)`: `P'` is a martingale. -/
theorem eq_21_5_14 {p dPw μ : ℕ → ℝ} {S : ℕ} {lam dPv : ℝ} (hsum : ∑ s ∈ Ioc 0 S, p s = 1)
    (h12 : ∀ s ∈ Ioc 0 S, p s * (dPw s + lam) = μ (s + 1) - μ s) (h1 : μ 1 = 0)
    (hS : μ (S + 1) = 0) (h13 : dPv = -lam) : ∑ s ∈ Ioc 0 S, p s * dPw s = dPv := by
  have h := sum_congr rfl h12
  rw [ai_telescope, h1, hS, sub_zero] at h
  simp only [mul_add, sum_add_distrib, ← sum_mul, hsum, one_mul] at h
  linarith

/-- LS, §21.5.7, p. 905: if the incentive constraints do not bind (`μₛ = μ_{s+1} = 0`), the
first-order conditions (21.5.11)–(21.5.12) give (21.3.12): `u'(yₛ + bₛ) = −P'(wₛ)⁻¹`. -/
theorem ai_no_ic_binding {ps lam du dPw : ℝ} (hps : 0 < ps)
    (h11 : ps * (1 - lam * du) = 0 * du - 0 * du) (h12 : ps * (dPw + lam) = 0 - 0) :
    du = -dPw⁻¹ := by
  have hl : lam * du = 1 := by
    have : ps * (1 - lam * du) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hw : dPw = -lam := by
    have : ps * (dPw + lam) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hlam : lam ≠ 0 := by rintro rfl; simp at hl
  rw [hw, inv_neg, neg_neg]
  field_simp
  linarith

/-- The mean value theorem in the form used below. -/
theorem ai_mvt {P dP : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt P (dP x) x) :
    ∃ ξ ∈ Set.Ioo a b, P b - P a = dP ξ * (b - a) := by
  have hc : ContinuousOn P (Set.Icc a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope P dP hab hc fun x hx =>
    hd x (Set.Ioo_subset_Icc_self hx)
  refine ⟨ξ, hξ, ?_⟩
  rw [h]
  field_simp [(sub_pos.mpr hab).ne']

/-- LS, p. 899: "`lim_{v→−∞} P'(v) = 0`". If `P` is differentiable with `P'` decreasing (`P`
concave) and `P` is bounded on `(−∞, v₀]` — as in Ljungqvist and Sargent's setting, where
`u : (a, ∞) → ℝ` and the bounds (21.5.6) stay finite as `v → −∞` — then `P'(v) → 0`. -/
theorem ai_deriv_tendsto_atBot {P dP : ℝ → ℝ} {v₀ B : ℝ}
    (hd : ∀ x ≤ v₀, HasDerivAt P (dP x) x) (hanti : AntitoneOn dP (Set.Iic v₀))
    (hB : ∀ x ≤ v₀, |P x| ≤ B) : Tendsto dP atBot (𝓝 0) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB v₀ le_rfl)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set L := 2 * B / ε + 1 with hL
  have hLpos : 0 < L := by positivity
  have hεL : 2 * B < ε * L := by rw [hL]; field_simp; linarith
  -- upper bound everywhere on `(−∞, v₀]`
  have hup : ∀ v ≤ v₀, dP v < ε := by
    intro v hv
    by_contra hge
    push Not at hge
    obtain ⟨ξ, hξ, h⟩ := ai_mvt (show v - L < v by linarith) fun x hx => hd x (hx.2.trans hv)
    have hξd : ε ≤ dP ξ := hge.trans (hanti (show ξ ∈ Set.Iic v₀ from hξ.2.le.trans hv)
      (show v ∈ Set.Iic v₀ from hv) hξ.2.le)
    have h1 := hB v hv
    have h2 := hB (v - L) (by linarith)
    rw [abs_le] at h1 h2
    have : ε * L ≤ dP ξ * (v - (v - L)) := by
      rw [show v - (v - L) = L by ring]; exact mul_le_mul_of_nonneg_right hξd hLpos.le
    linarith
  -- lower bound below `v₀ − L`
  have hlow : -ε < dP (v₀ - L) := by
    by_contra hle
    push Not at hle
    obtain ⟨ξ, hξ, h⟩ := ai_mvt (show v₀ - L < v₀ by linarith) fun x hx => hd x hx.2
    have hξd : dP ξ ≤ -ε := (hanti (show v₀ - L ∈ Set.Iic v₀ by simp [hLpos.le])
      (show ξ ∈ Set.Iic v₀ from hξ.2.le) hξ.1.le).trans hle
    have h1 := hB v₀ le_rfl
    have h2 := hB (v₀ - L) (by linarith)
    rw [abs_le] at h1 h2
    have : dP ξ * (v₀ - (v₀ - L)) ≤ -ε * L := by
      rw [show v₀ - (v₀ - L) = L by ring]; exact mul_le_mul_of_nonneg_right hξd hLpos.le
    linarith
  rw [eventually_atBot]
  refine ⟨v₀ - L, fun v hv => ?_⟩
  have hv0 : v ≤ v₀ := by linarith
  have h1 := hup v hv0
  have h2 : dP (v₀ - L) ≤ dP v := hanti (show v ∈ Set.Iic v₀ from hv0)
    (show v₀ - L ∈ Set.Iic v₀ by simp [hLpos.le]) hv
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith, h1⟩

/-- LS, p. 899: "`lim_{v→v_max} P'(v) = −∞`". If `P` is differentiable on `[v₀, v_max)` with `P'`
decreasing (`P` concave) and `P(v) → −∞` as `v ↑ v_max` (which follows from the upper bound in
(21.5.6)), then `P'(v) → −∞`. -/
theorem ai_deriv_tendsto_vmax {P dP : ℝ → ℝ} {v₀ vmax : ℝ} (hv₀ : v₀ < vmax)
    (hd : ∀ x ∈ Set.Ico v₀ vmax, HasDerivAt P (dP x) x)
    (hanti : AntitoneOn dP (Set.Ico v₀ vmax)) (hP : Tendsto P (𝓝[<] vmax) atBot) :
    Tendsto dP (𝓝[<] vmax) atBot := by
  rw [tendsto_atBot]
  intro m
  set K := max (-m) 0 + 1 with hK
  have hK0 : 0 < K := by positivity
  have hKm : -K ≤ m := by have := le_max_left (-m) 0; linarith
  have hI : ∀ᶠ x in 𝓝[<] vmax, x ∈ Set.Ioo v₀ vmax := Ioo_mem_nhdsLT hv₀
  have hev : ∀ᶠ x in 𝓝[<] vmax, x ∈ Set.Ioo v₀ vmax ∧ P x < P v₀ - K * (vmax - v₀) :=
    hI.and (((tendsto_atBot.mp hP) (P v₀ - K * (vmax - v₀) - 1)).mono
      fun x hx => by linarith)
  obtain ⟨v₁, ⟨hv₁0, hv₁1⟩, hPv₁⟩ := hev.exists
  obtain ⟨ξ, hξ, h⟩ := ai_mvt hv₁0 fun x hx => hd x ⟨hx.1, hx.2.trans_lt hv₁1⟩
  have hdpos : 0 < v₁ - v₀ := by linarith
  have hξK : dP ξ < -K := by
    have h1 : dP ξ * (v₁ - v₀) < -K * (vmax - v₀) := by linarith
    have h2 : -K * (vmax - v₀) ≤ -K * (v₁ - v₀) := by nlinarith
    nlinarith
  have hξv : ξ < vmax := hξ.2.trans hv₁1
  filter_upwards [Ioo_mem_nhdsLT hξv] with x hx
  have : dP x ≤ dP ξ := hanti ⟨hξ.1.le, hξv⟩ ⟨(hξ.1.trans hx.1).le, hx.2⟩ hx.1.le
  linarith

/-- An instance of `ai_deriv_tendsto_atBot`: `P(v) = −eᵛ` (concave, decreasing, bounded on
`(−∞, 0]`) has `P'(v) = −eᵛ → 0`. -/
theorem ai_deriv_tendsto_atBot_instance :
    Tendsto (fun x => -Real.exp x) atBot (𝓝 0) :=
  ai_deriv_tendsto_atBot (P := fun x => -Real.exp x) (v₀ := 0) (B := 1)
    (fun x _ => (Real.hasDerivAt_exp x).neg)
    (fun a _ b _ hab => neg_le_neg (Real.exp_le_exp.mpr hab))
    (fun x hx => by
      rw [abs_neg, abs_of_pos (Real.exp_pos x)]
      exact Real.exp_le_one_iff.mpr hx)

/-- LS, footnote 8, p. 907: the second-order Taylor expansion of `Σₛ ½ P(wₛ)` with
`w₁ = w̄ − ε`, `w₂ = w̄ + ε` is `P(w̄) + ½ε²P''(w̄)`; the cost of spreading is `−0.5ε²P''(w̄)` as
in the main text. -/
theorem ai_footnote_8 (P0 P1 P2 wbar ε : ℝ) :
    1 / 2 * (P0 + ((wbar - ε) - wbar) * P1 + ((wbar - ε) - wbar) ^ 2 / 2 * P2) +
        1 / 2 * (P0 + ((wbar + ε) - wbar) * P1 + ((wbar + ε) - wbar) ^ 2 / 2 * P2) =
      P0 + 1 / 2 * ε ^ 2 * P2 ∧
    P0 - (P0 + 1 / 2 * ε ^ 2 * P2) = -0.5 * ε ^ 2 * P2 := by
  constructor <;> ring

/-- LS, footnote 8, p. 907: the printed value `P(w̄) + ε²P''(w̄)` of the expansion is wrong
(it misses the factor `½`): with `P = P' = 0`, `P'' = 1`, `ε = 1` the expansion is `½`, not `1`. -/
theorem ai_footnote_8_printed_false :
    ∃ P0 P1 P2 wbar ε : ℝ,
      1 / 2 * (P0 + ((wbar - ε) - wbar) * P1 + ((wbar - ε) - wbar) ^ 2 / 2 * P2) +
        1 / 2 * (P0 + ((wbar + ε) - wbar) * P1 + ((wbar + ε) - wbar) ^ 2 / 2 * P2) ≠
      P0 + ε ^ 2 * P2 :=
  ⟨0, 0, 1, 0, 1, by norm_num⟩

end LS.IncentivesInsurance
