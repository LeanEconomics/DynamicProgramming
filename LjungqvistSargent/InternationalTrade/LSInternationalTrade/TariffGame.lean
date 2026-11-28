/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import DynamicGames.RGSimple
import LSInternationalTrade.TradeModel

/-!
# The repeated tariff game and time-invariant transfers

Ljungqvist and Sargent (LS), §26.3.5–§26.3.7, pp. 1100–1104.

* `TGEnv`: the primitives the book uses from §26.3.4 on — indirect utilities `u_L, u_S`, the largest
  admissible tariff `τ = 1 − γ_S`, the Nash tariff `t^N ∈ (0, τ]` maximising `u_L`, `u_L` strictly
  increasing on `[0, t^N]`, `u_W = u_S + u_L` decreasing with `u_W(t) < u_W(0)` for `t > 0`,
  continuity and concavity. The Bond–Park economy of §26.3.1–§26.3.4 is an instance
  (`tg_bpEnv`), and so is the economy of Exercise 26.1 (`ex_env` in `Exercises`).
* The payoffs (26.3.13) and the one-period Nash equilibrium `(t^N, 0)` (`tg_stageNash`,
  `tg_stageNash_char`).
* The repeated game (§26.3.6) is Miao's repeated game (`Miao.DynamicGames.rg_IsSPE`, dependency
  `DynamicGames`), with actions `t ∈ [0, τ]` and `e ∈ [0, Ē]`; repeating the static Nash
  equilibrium is an SPE (`tg_nash_isSPE`).
* Time-invariant transfers (§26.3.7): (26.3.15)–(26.3.23) (`eq_26_3_17`, `eq_26_3_19`,
  `eq_26_3_21`, `eq_26_3_22`, `eq_26_3_23`, `tg_betac_mem`), the frontier (26.3.24)
  (`eq_26_3_24`), and **Proposition 2**: the grim-trigger profile supporting `(0, e_S)` is an SPE
  iff `e_min ≤ e_S ≤ e_max` (`proposition_26_2_trigger`), so every `v_L ∈ [v*_L, v**_L]` is
  attained on the unconstrained frontier with `e_S > 0` when `β > β_c` (`proposition_26_2`).
* (26.3.25): `v*_L = v^N_L + β⁻¹(u_L(t^N) − u_L(0)) > v^N_L` (`eq_26_3_25`).

Departures: Miao's payoffs are discounted averages `(1 − β) Σ βᵗ rᵢ`, so the book's values (26.3.14)
are these divided by `1 − β`; transfers are bounded by an arbitrary `Ē ≥ e_max` (bounded stage
payoffs are needed for the one-shot deviation principle). (26.3.23) prints `u_S(t_t^N)` for
`u_S(t_L^N)`.
-/

namespace LS.InternationalTrade

open Set Miao.DynamicGames

/-- The primitives of the Bond–Park tariff problem (LS, §26.3.4–§26.3.5). Player `L` sets a tariff
`t ∈ [0, τ]`; `t^N` maximises `u_L` there. -/
structure TGEnv where
  /-- `L`'s indirect utility `u_L(t)`. -/
  uL : ℝ → ℝ
  /-- `S`'s indirect utility `u_S(t)`. -/
  uS : ℝ → ℝ
  /-- The largest admissible tariff (`1 − γ_S` in the book). -/
  τ : ℝ
  /-- The Nash tariff. -/
  tN : ℝ
  tN_pos : 0 < tN
  tN_le : tN ≤ τ
  uL_le : ∀ t ∈ Icc 0 τ, uL t ≤ uL tN
  uL_strictMonoOn : StrictMonoOn uL (Icc 0 tN)
  uW_antitoneOn : AntitoneOn (fun t => uS t + uL t) (Icc 0 τ)
  uW_lt : ∀ t ∈ Ioc 0 τ, uS t + uL t < uS 0 + uL 0
  uL_cont : ContinuousOn uL (Icc 0 τ)
  uS_cont : ContinuousOn uS (Icc 0 τ)
  uL_concave : ConcaveOn ℝ (Icc 0 τ) uL
  uW_concave : ConcaveOn ℝ (Icc 0 τ) (fun t => uS t + uL t)

/-- The Bond–Park economy of §26.3.1–§26.3.4 with `0 < γ_S < 1` as a `TGEnv`: `τ = 1 − γ_S`,
`t^N = min{2/3, 1 − γ_S}`. -/
noncomputable def tg_bpEnv (N ybar : ℝ) {γS : ℝ} (h0 : 0 < γS) (h1 : γS < 1) : TGEnv where
  uL := tm_uL N ybar
  uS := tm_uS ybar
  τ := 1 - γS
  tN := tm_tN γS
  tN_pos := tm_tN_pos h1
  tN_le := min_le_right _ _
  uL_le := fun t ht => (proposition_26_1 N ybar h0 h1).2.2.2.2.2.1 t ht
  uL_strictMonoOn := (tm_uL_strictMonoOn N ybar).mono (Icc_subset_Icc le_rfl (min_le_left _ _))
  uW_antitoneOn := (tm_uW_strictAntiOn N ybar).antitoneOn.mono
    (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
  uW_lt := fun t ht => tm_uW_strictAntiOn N ybar ⟨le_rfl, by norm_num⟩
    ⟨ht.1.le, by linarith [ht.2]⟩ ht.1
  uL_cont := (tm_uL_continuousOn N ybar).mono (fun t ht => by
    simp only [mem_Iio]
    linarith [ht.2])
  uS_cont := (tm_uS_continuousOn ybar).mono (fun t ht => by
    simp only [mem_Iio]
    linarith [ht.2])
  uL_concave := (tm_uL_strictConcaveOn N ybar).concaveOn.subset
    (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) (convex_Icc 0 _)
  uW_concave := (tm_uW_strictConcaveOn N ybar).concaveOn.subset
    (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) (convex_Icc 0 _)

/-- LS, (26.3.13a), p. 1100: `r_L(t, e) = u_L(t) + e`. -/
def tg_rL (E : TGEnv) (t e : ℝ) : ℝ := E.uL t + e

/-- LS, (26.3.13b), p. 1100: `r_S(t, e) = u_S(t) − e`. -/
def tg_rS (E : TGEnv) (t e : ℝ) : ℝ := E.uS t - e

/-- LS, §26.3.5, p. 1101: `(t^N, 0)` is a one-period Nash equilibrium of the game with payoffs
(26.3.13): `t^N` is a best reply of `L` to every transfer and `e = 0` is a best reply of `S` to
every tariff. -/
theorem tg_stageNash (E : TGEnv) :
    (∀ t ∈ Icc 0 E.τ, ∀ e, tg_rL E t e ≤ tg_rL E E.tN e) ∧
      (∀ t e, 0 ≤ e → tg_rS E t e ≤ tg_rS E t 0) := by
  refine ⟨fun t ht e => ?_, fun t e he => ?_⟩
  · unfold tg_rL
    linarith [E.uL_le t ht]
  · unfold tg_rS
    linarith

/-- LS, §26.3.5, p. 1101: in every one-period Nash equilibrium `(t, e)` the transfer is `e = 0`
and `t` maximises `u_L` (so `u_L(t) = u_L(t^N)`); hence `u_L(t) > u_L(0)` and `u_S(0) > u_S(t)`. -/
theorem tg_stageNash_char (E : TGEnv) {t e : ℝ} (ht : t ∈ Icc 0 E.τ) (he : 0 ≤ e)
    (hL : ∀ t' ∈ Icc 0 E.τ, tg_rL E t' e ≤ tg_rL E t e)
    (hS : ∀ e', 0 ≤ e' → tg_rS E t e' ≤ tg_rS E t e) :
    e = 0 ∧ E.uL t = E.uL E.tN ∧ E.uL 0 < E.uL t ∧ E.uS t < E.uS 0 := by
  have he0 : e = 0 := by
    have := hS 0 le_rfl
    unfold tg_rS at this
    linarith
  have hmax : E.uL t = E.uL E.tN := by
    have h1 := hL E.tN ⟨E.tN_pos.le, E.tN_le⟩
    have h2 := E.uL_le t ht
    unfold tg_rL at h1
    linarith
  have hL0 : E.uL 0 < E.uL E.tN :=
    E.uL_strictMonoOn ⟨le_rfl, E.tN_pos.le⟩ ⟨E.tN_pos.le, le_rfl⟩ E.tN_pos
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h] at hmax
      linarith
    · exact h
  refine ⟨he0, hmax, by linarith, ?_⟩
  have := E.uW_lt t ⟨ht0, ht.2⟩
  linarith

/-- `Δ_L = u_L(t^N) − u_L(0)`, what `L` loses by moving from the Nash tariff to free trade. -/
def tg_DL (E : TGEnv) : ℝ := E.uL E.tN - E.uL 0

/-- `Δ_S = u_S(0) − u_S(t^N)`, what `S` gains by moving from the Nash tariff to free trade. -/
def tg_DS (E : TGEnv) : ℝ := E.uS 0 - E.uS E.tN

/-- `0 < Δ_L` (Proposition 1: `u_L(t^N) > u_L(0)`). -/
theorem tg_DL_pos (E : TGEnv) : 0 < tg_DL E := by
  unfold tg_DL
  linarith [E.uL_strictMonoOn ⟨le_rfl, E.tN_pos.le⟩ ⟨E.tN_pos.le, le_rfl⟩ E.tN_pos]

/-- LS, p. 1103: `Δ_L < Δ_S`: `S` gains more from free trade than `L` loses, because `u_W` is
maximised at `0`. -/
theorem tg_DL_lt_DS (E : TGEnv) : tg_DL E < tg_DS E := by
  unfold tg_DL tg_DS
  linarith [E.uW_lt E.tN ⟨E.tN_pos, E.tN_le⟩]

/-- Nash values `v^N_i = u_i(t^N)/(1 − β)` (LS p. 1102). -/
noncomputable def tg_vNL (E : TGEnv) (β : ℝ) : ℝ := E.uL E.tN / (1 - β)

/-- `S`'s Nash value `v^N_S = u_S(t^N)/(1 − β)`. -/
noncomputable def tg_vNS (E : TGEnv) (β : ℝ) : ℝ := E.uS E.tN / (1 - β)

/-- (26.3.18): `e_min = (u_L(t^N) − u_L(0))/β`. -/
noncomputable def tg_emin (E : TGEnv) (β : ℝ) : ℝ := tg_DL E / β

/-- (26.3.20): `e_max = β(u_S(0) − u_S(t^N))`. -/
noncomputable def tg_emax (E : TGEnv) (β : ℝ) : ℝ := β * tg_DS E

/-- (26.3.21): `v*_L = β⁻¹(v^N_L − u_L(0))`. -/
noncomputable def tg_vstar (E : TGEnv) (β : ℝ) : ℝ := (tg_vNL E β - E.uL 0) / β

/-- (26.3.22): `v**_L = (u_L(0) + β(u_S(0) − u_S(t^N)))/(1 − β)`. -/
noncomputable def tg_vss (E : TGEnv) (β : ℝ) : ℝ := (E.uL 0 + β * tg_DS E) / (1 - β)

/-- (26.3.23) (corrected): `β_c = √((u_L(t^N) − u_L(0))/(u_S(0) − u_S(t^N)))`. -/
noncomputable def tg_betac (E : TGEnv) : ℝ := Real.sqrt (tg_DL E / tg_DS E)

/-- The unconstrained frontier's total `W = u_W(0)/(1 − β)` (LS p. 1111). -/
noncomputable def tg_W (E : TGEnv) (β : ℝ) : ℝ := (E.uS 0 + E.uL 0) / (1 - β)

/-- LS, (26.3.15) ⟺ (26.3.17), p. 1102: `L` prefers free trade with the constant transfer `e`,
`(u_L(0) + e)/(1 − β) ≥ u_L(t^N) + e + βv^N_L`, iff `e ≥ (u_L(t^N) − u_L(0))/β = e_min`. -/
theorem eq_26_3_17 (E : TGEnv) {β e : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    E.uL E.tN + e + β * tg_vNL E β ≤ (E.uL 0 + e) / (1 - β) ↔ tg_emin E β ≤ e := by
  unfold tg_vNL tg_emin tg_DL
  have h1 : 0 < 1 - β := by linarith
  rw [div_le_iff₀ hβ0, le_div_iff₀ h1]
  have : (E.uL E.tN + e + β * (E.uL E.tN / (1 - β))) * (1 - β) =
      E.uL E.tN + e * (1 - β) := by
    field_simp
    ring
  rw [this]
  constructor <;> intro h <;> nlinarith

/-- LS, (26.3.16) ⟺ (26.3.19), p. 1103: `S` prefers free trade with the constant transfer `e`,
`(u_S(0) − e)/(1 − β) ≥ u_S(0) + βv^N_S`, iff `e ≤ β(u_S(0) − u_S(t^N)) = e_max`. -/
theorem eq_26_3_19 (E : TGEnv) {β e : ℝ} (hβ1 : β < 1) :
    E.uS 0 + β * tg_vNS E β ≤ (E.uS 0 - e) / (1 - β) ↔ e ≤ tg_emax E β := by
  unfold tg_vNS tg_emax tg_DS
  have h1 : 0 < 1 - β := by linarith
  rw [le_div_iff₀ h1]
  have : (E.uS 0 + β * (E.uS E.tN / (1 - β))) * (1 - β) =
      E.uS 0 * (1 - β) + β * E.uS E.tN := by
    field_simp
  rw [this]
  constructor <;> intro h <;> nlinarith

/-- LS, (26.3.21), p. 1103: the value `v_L` delivered by the transfer `e_min` is `v*_L`. -/
theorem eq_26_3_21 (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (E.uL 0 + tg_emin E β) / (1 - β) = tg_vstar E β := by
  unfold tg_emin tg_vstar tg_vNL tg_DL
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  field_simp
  ring

/-- LS, (26.3.22), p. 1103: the value `v_L` delivered by the transfer `e_max` is `v**_L`. -/
theorem eq_26_3_22 (E : TGEnv) (β : ℝ) :
    (E.uL 0 + tg_emax E β) / (1 - β) = tg_vss E β := rfl

/-- LS, (26.3.25), p. 1104: `v*_L = β⁻¹(u_L(t^N) + βv^N_L − u_L(0)) = v^N_L + β⁻¹Δ_L > v^N_L`. -/
theorem eq_26_3_25 (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    tg_vstar E β = (E.uL E.tN + β * tg_vNL E β - E.uL 0) / β ∧
      tg_vstar E β = tg_vNL E β + tg_DL E / β ∧ tg_vNL E β < tg_vstar E β := by
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  have hb : β ≠ 0 := hβ0.ne'
  have e2 : tg_vstar E β = tg_vNL E β + tg_DL E / β := by
    unfold tg_vstar tg_vNL tg_DL
    field_simp
    ring
  refine ⟨?_, e2, ?_⟩
  · unfold tg_vstar tg_vNL
    field_simp
    ring
  · rw [e2]
    have := div_pos (tg_DL_pos E) hβ0
    linarith

/-- LS, (26.3.23), p. 1103: `v*_L < v**_L` (the interval `[v*_L, v**_L]` is nonempty) iff
`β > β_c`, and `v*_L = v**_L` exactly at `β = β_c`. -/
theorem eq_26_3_23 (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (tg_vstar E β < tg_vss E β ↔ tg_betac E < β) ∧
      (tg_vstar E β = tg_vss E β ↔ β = tg_betac E) := by
  have h1 : 0 < 1 - β := by linarith
  have hDS : 0 < tg_DS E := (tg_DL_pos E).trans (tg_DL_lt_DS E)
  have hv : tg_vstar E β = (E.uL 0 + tg_emin E β) / (1 - β) := (eq_26_3_21 E hβ0 hβ1).symm
  have hmono : ∀ x y : ℝ, (E.uL 0 + x) / (1 - β) < (E.uL 0 + y) / (1 - β) ↔ x < y := by
    intro x y
    rw [div_lt_div_iff_of_pos_right h1]
    constructor <;> intro h <;> linarith
  have hmin : tg_emin E β = tg_DL E / β := rfl
  have hmax : tg_emax E β = β * tg_DS E := rfl
  have hq0 : 0 ≤ tg_DL E / tg_DS E := div_nonneg (tg_DL_pos E).le hDS.le
  have hlt : tg_emin E β < tg_emax E β ↔ tg_DL E / tg_DS E < β ^ 2 := by
    rw [hmin, hmax, div_lt_iff₀ hβ0, div_lt_iff₀ hDS]
    constructor <;> intro h <;> nlinarith
  have heq : tg_emin E β = tg_emax E β ↔ tg_DL E / tg_DS E = β ^ 2 := by
    rw [hmin, hmax, div_eq_iff hβ0.ne', div_eq_iff hDS.ne']
    constructor <;> intro h <;> nlinarith
  have hsqrt : tg_betac E < β ↔ tg_DL E / tg_DS E < β ^ 2 := by
    unfold tg_betac
    exact Real.sqrt_lt' hβ0
  have hsqrt_eq : β = tg_betac E ↔ tg_DL E / tg_DS E = β ^ 2 := by
    unfold tg_betac
    constructor
    · intro h
      rw [h, Real.sq_sqrt hq0]
    · intro h
      rw [h, Real.sqrt_sq hβ0.le]
  constructor
  · rw [hv, ← eq_26_3_22, hmono, hlt, hsqrt]
  · rw [hv, ← eq_26_3_22, div_left_inj' h1.ne', add_right_inj, heq, hsqrt_eq]

/-- LS, p. 1103: `β_c ∈ (0, 1)`. -/
theorem tg_betac_mem (E : TGEnv) : 0 < tg_betac E ∧ tg_betac E < 1 := by
  have hDS : 0 < tg_DS E := (tg_DL_pos E).trans (tg_DL_lt_DS E)
  have hq : 0 < tg_DL E / tg_DS E := div_pos (tg_DL_pos E) hDS
  have hq1 : tg_DL E / tg_DS E < 1 := (div_lt_one hDS).2 (tg_DL_lt_DS E)
  refine ⟨Real.sqrt_pos.2 hq, ?_⟩
  unfold tg_betac
  rw [Real.sqrt_lt' one_pos]
  linarith

/-- LS, (26.3.24), p. 1103: a constant free-trade policy `(0, e)` gives the pair
`v_L = (u_L(0) + e)/(1 − β)`, `v_S = (u_S(0) − e)/(1 − β)` on the unconstrained frontier
`v_S = u_W(0)/(1 − β) − v_L`. -/
theorem eq_26_3_24 (E : TGEnv) (β e : ℝ) :
    (E.uS 0 - e) / (1 - β) = tg_W E β - (E.uL 0 + e) / (1 - β) := by
  unfold tg_W
  ring

/-! ### The repeated game -/

/-- Action bounds: tariffs in `[0, τ]` (player `0 = L`), transfers in `[0, Ē]` (player `1 = S`). -/
def tg_bd (E : TGEnv) (Ebar : ℝ) : Fin 2 → ℝ := ![E.τ, Ebar]

/-- The action sets of the repeated tariff game. -/
abbrev tg_A (E : TGEnv) (Ebar : ℝ) : Fin 2 → Type := fun i => ↥(Icc (0 : ℝ) (tg_bd E Ebar i))

/-- The stage payoffs (26.3.13) as a function of the action profile. -/
noncomputable def tg_pay (E : TGEnv) (Ebar : ℝ) (a : rg_Prof (tg_A E Ebar)) : Fin 2 → ℝ :=
  ![tg_rL E (a 0) (a 1), tg_rS E (a 0) (a 1)]

/-- The profile `(t, e)`. -/
def tg_prof (E : TGEnv) (Ebar t e : ℝ) (ht : t ∈ Icc 0 E.τ) (he : e ∈ Icc 0 Ebar) :
    rg_Prof (tg_A E Ebar) :=
  fun i => ⟨![t, e] i, by
    fin_cases i
    · exact ht
    · exact he⟩

/-- Stage payoffs are bounded. -/
theorem tg_pay_bound (E : TGEnv) {Ebar : ℝ} :
    ∃ M, ∀ (a : rg_Prof (tg_A E Ebar)) (j : Fin 2), |tg_pay E Ebar a j| ≤ M := by
  obtain ⟨K1, hK1⟩ := isCompact_Icc.exists_bound_of_continuousOn E.uL_cont
  obtain ⟨K2, hK2⟩ := isCompact_Icc.exists_bound_of_continuousOn E.uS_cont
  refine ⟨K1 + K2 + |Ebar|, fun a j => ?_⟩
  have ht : ((a 0 : ℝ)) ∈ Icc 0 E.τ := (a 0).2
  have he : ((a 1 : ℝ)) ∈ Icc 0 Ebar := (a 1).2
  have h1 := hK1 _ ht
  have h2 := hK2 _ ht
  rw [Real.norm_eq_abs] at h1 h2
  have he' : |((a 1 : ℝ))| ≤ |Ebar| := by
    rw [abs_of_nonneg he.1]
    exact he.2.trans (le_abs_self _)
  have hK1n : 0 ≤ K1 := (abs_nonneg _).trans h1
  have hK2n : 0 ≤ K2 := (abs_nonneg _).trans h2
  fin_cases j
  · change |E.uL (a 0) + (a 1 : ℝ)| ≤ _
    calc |E.uL (a 0) + (a 1 : ℝ)| ≤ |E.uL (a 0)| + |((a 1 : ℝ))| := abs_add_le _ _
      _ ≤ _ := by linarith
  · change |E.uS (a 0) - (a 1 : ℝ)| ≤ _
    calc |E.uS (a 0) - (a 1 : ℝ)| ≤ |E.uS (a 0)| + |((a 1 : ℝ))| := abs_sub _ _
      _ ≤ _ := by linarith

open Classical in
/-- The grim-trigger transition: stay cooperative (`true`) while the cooperative profile `c` is
played, revert forever to the Nash state (`false`) after any deviation. -/
noncomputable def tg_trans {A : Fin 2 → Type} (c : rg_Prof A) (s : Bool) (a : rg_Prof A) : Bool :=
  if s = true ∧ a = c then true else false

/-- The output of the grim-trigger automaton: `c` in state `true`, `n` in state `false`. -/
def tg_out {A : Fin 2 → Type} (c n : rg_Prof A) (s : Bool) : rg_Prof A := bif s then c else n

/-- The Nash profile `(t^N, 0)`. -/
def tg_nashProf (E : TGEnv) {Ebar : ℝ} (hE : 0 ≤ Ebar) : rg_Prof (tg_A E Ebar) :=
  tg_prof E Ebar E.tN 0 ⟨E.tN_pos.le, E.tN_le⟩ ⟨le_rfl, hE⟩

/-- The cooperative profile `(0, e)`. -/
def tg_coopProf (E : TGEnv) {Ebar e : ℝ} (he : e ∈ Icc 0 Ebar) : rg_Prof (tg_A E Ebar) :=
  tg_prof E Ebar 0 e ⟨le_rfl, E.tN_pos.le.trans E.tN_le⟩ he

/-- The grim-trigger strategy profile of Proposition 2: play `(0, e)` until someone deviates,
then `(t^N, 0)` forever. -/
noncomputable def tg_grim (E : TGEnv) {Ebar e : ℝ} (he : e ∈ Icc 0 Ebar) :
    rg_Strat (tg_A E Ebar) :=
  rg_autStrat true (tg_out (tg_coopProf E he) (tg_nashProf E (he.1.trans he.2)))
    (tg_trans (tg_coopProf E he))

/-- The value of a state of an automaton whose transitions on the prescribed profile stay put. -/
theorem tg_aut_const {β M : ℝ} {A : Fin 2 → Type} {u : rg_Prof A → Fin 2 → ℝ}
    (hM : ∀ a j, |u a j| ≤ M) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (f : Bool → rg_Prof A)
    (τ : Bool → rg_Prof A → Bool) (s : Bool) (hs : τ s (f s) = s) (j : Fin 2) :
    rg_U β u (rg_autStrat s f τ) j = u (f s) j := by
  have h := rg_autVal_rec hM hβ0 hβ1 f τ s j
  rw [hs] at h
  have h1 : 0 < 1 - β := by linarith
  have : (1 - β) * (rg_U β u (rg_autStrat s f τ) j - u (f s) j) = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith

/-- Updating player `0` (`L`) of a profile `(t, e)` to `x` gives `(x, e)`. -/
theorem tg_upd0 (E : TGEnv) {Ebar : ℝ} (a : rg_Prof (tg_A E Ebar)) (x : tg_A E Ebar 0) :
    ((rg_upd a 0 x 0 : ℝ)) = x ∧ ((rg_upd a 0 x 1 : ℝ)) = a 1 := by
  refine ⟨by rw [rg_upd_self], ?_⟩
  rw [rg_upd_ne a x (by decide)]

/-- Updating player `1` (`S`) of a profile `(t, e)` to `y` gives `(t, y)`. -/
theorem tg_upd1 (E : TGEnv) {Ebar : ℝ} (a : rg_Prof (tg_A E Ebar)) (y : tg_A E Ebar 1) :
    ((rg_upd a 1 y 0 : ℝ)) = a 0 ∧ ((rg_upd a 1 y 1 : ℝ)) = y := by
  refine ⟨?_, by rw [rg_upd_self]⟩
  rw [rg_upd_ne a y (by decide)]

/-- The two states of the grim-trigger automaton have values `u(0, e)` and `u(t^N, 0)`. -/
theorem tg_grim_values (E : TGEnv) {β Ebar e : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (he : e ∈ Icc 0 Ebar) (j : Fin 2) :
    rg_U β (tg_pay E Ebar) (tg_grim E he) j = tg_pay E Ebar (tg_coopProf E he) j ∧
      rg_U β (tg_pay E Ebar) (rg_autStrat false (tg_out (tg_coopProf E he)
        (tg_nashProf E (he.1.trans he.2))) (tg_trans (tg_coopProf E he))) j =
        tg_pay E Ebar (tg_nashProf E (he.1.trans he.2)) j := by
  obtain ⟨M, hM⟩ := tg_pay_bound E (Ebar := Ebar)
  constructor
  · exact tg_aut_const hM hβ0 hβ1 _ _ true (by simp [tg_trans, tg_out]) j
  · exact tg_aut_const hM hβ0 hβ1 _ _ false (by simp [tg_trans]) j

/-- LS, p. 1101: forever repeating the static Nash equilibrium `(t^N, 0)` is a subgame perfect
equilibrium. -/
theorem tg_nash_isSPE (E : TGEnv) {β Ebar : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hE : 0 ≤ Ebar) :
    rg_IsSPE β (tg_pay E Ebar) (rg_autStrat false (tg_out (tg_nashProf E hE) (tg_nashProf E hE))
      (tg_trans (tg_nashProf E hE))) := by
  obtain ⟨M, hM⟩ := tg_pay_bound E (Ebar := Ebar)
  have hfalse : ∀ a, tg_trans (tg_nashProf E hE) false a = false := by
    intro a
    simp [tg_trans]
  refine rg_aut_isSPE hM hβ0 hβ1 false _ _ {false} rfl (fun s hs a => by
    rw [mem_singleton_iff.1 hs, hfalse]
    rfl) ?_
  intro s hs i x _
  rw [mem_singleton_iff.1 hs, hfalse,
    tg_aut_const hM hβ0 hβ1 _ _ false (hfalse _) i]
  have hb : (1 - β) * tg_pay E Ebar (rg_upd (tg_nashProf E hE) i x) i ≤
      (1 - β) * tg_pay E Ebar (tg_nashProf E hE) i := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    fin_cases i
    · have hx := tg_upd0 E (tg_nashProf E hE) x
      change tg_rL E (rg_upd (tg_nashProf E hE) 0 x 0) (rg_upd (tg_nashProf E hE) 0 x 1) ≤
        tg_rL E (tg_nashProf E hE 0) (tg_nashProf E hE 1)
      rw [hx.1, hx.2]
      unfold tg_rL
      have := E.uL_le x x.2
      exact add_le_add_left this _
    · have hy := tg_upd1 E (tg_nashProf E hE) x
      change tg_rS E (rg_upd (tg_nashProf E hE) 1 x 0) (rg_upd (tg_nashProf E hE) 1 x 1) ≤
        tg_rS E (tg_nashProf E hE 0) (tg_nashProf E hE 1)
      rw [hy.1, hy.2]
      unfold tg_rS
      have : (0 : ℝ) ≤ x := x.2.1
      change E.uS E.tN - (x : ℝ) ≤ E.uS E.tN - 0
      linarith
  change (1 - β) * tg_pay E Ebar (rg_upd (tg_nashProf E hE) i x) i +
      β * tg_pay E Ebar (tg_out (tg_nashProf E hE) (tg_nashProf E hE) false) i ≤
    tg_pay E Ebar (tg_out (tg_nashProf E hE) (tg_nashProf E hE) false) i
  change _ + β * tg_pay E Ebar (tg_nashProf E hE) i ≤ tg_pay E Ebar (tg_nashProf E hE) i
  linarith

/-- **Proposition 2** (LS, p. 1104), the trigger part. For `0 < β < 1` and a transfer
`e ∈ [0, Ē]`, the grim-trigger profile (play `(0, e)`, revert forever to `(t^N, 0)` after any
deviation) is a subgame perfect equilibrium iff both participation constraints (26.3.15) and
(26.3.16) hold, i.e. iff `e_min ≤ e ≤ e_max`. -/
theorem proposition_26_2_trigger (E : TGEnv) {β Ebar e : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (he : e ∈ Icc 0 Ebar) :
    rg_IsSPE β (tg_pay E Ebar) (tg_grim E he) ↔ tg_emin E β ≤ e ∧ e ≤ tg_emax E β := by
  obtain ⟨M, hM⟩ := tg_pay_bound E (Ebar := Ebar)
  have hE : 0 ≤ Ebar := he.1.trans he.2
  set c := tg_coopProf E he with hc
  set n := tg_nashProf E hE with hn
  have h1 : 0 < 1 - β := by linarith
  have hfalse : ∀ a, tg_trans c false a = false := by
    intro a
    simp [tg_trans]
  have hVn : ∀ j, rg_U β (tg_pay E Ebar) (rg_autStrat false (tg_out c n) (tg_trans c)) j =
      tg_pay E Ebar n j := fun j =>
    tg_aut_const hM hβ0.le hβ1 _ _ false (hfalse _) j
  have hVc : ∀ j, rg_U β (tg_pay E Ebar) (rg_autStrat true (tg_out c n) (tg_trans c)) j =
      tg_pay E Ebar c j := fun j =>
    tg_aut_const hM hβ0.le hβ1 _ _ true (by simp [tg_trans, tg_out]) j
  have hc0 : ((c 0 : ℝ)) = 0 := rfl
  have hc1 : ((c 1 : ℝ)) = e := rfl
  have hn0 : ((n 0 : ℝ)) = E.tN := rfl
  have hn1 : ((n 1 : ℝ)) = 0 := rfl
  have hpc0 : tg_pay E Ebar c 0 = E.uL 0 + e := rfl
  have hpc1 : tg_pay E Ebar c 1 = E.uS 0 - e := rfl
  have hpn0 : tg_pay E Ebar n 0 = E.uL E.tN + 0 := rfl
  have hpn1 : tg_pay E Ebar n 1 = E.uS E.tN - 0 := rfl
  have hDL := tg_DL_pos E
  rw [show tg_emin E β ≤ e ↔ tg_DL E ≤ β * e by
    unfold tg_emin
    rw [div_le_iff₀ hβ0, mul_comm]]
  unfold tg_emax tg_DS
  unfold tg_DL at hDL ⊢
  constructor
  · intro hspe
    constructor
    · -- `L` deviates to `t^N` in the first period
      have h := rg_aut_ic_of_isSPE hM hβ0.le hβ1 true (tg_out c n) (tg_trans c) hspe [] 0
        ⟨E.tN, E.tN_pos.le, E.tN_le⟩
      have hne : rg_upd (tg_out c n (rg_autState true (tg_trans c) [])) 0
          (⟨E.tN, E.tN_pos.le, E.tN_le⟩ : tg_A E Ebar 0) ≠ c := by
        intro hh
        have := congrArg (fun a : rg_Prof (tg_A E Ebar) => ((a 0 : ℝ))) hh
        simp only [rg_autState, tg_out, Bool.cond_true, rg_upd_self] at this
        rw [hc0] at this
        exact E.tN_pos.ne' this
      have htr : tg_trans c (rg_autState true (tg_trans c) [])
          (rg_upd (tg_out c n (rg_autState true (tg_trans c) [])) 0
            (⟨E.tN, E.tN_pos.le, E.tN_le⟩ : tg_A E Ebar 0)) = false := by
        simp only [tg_trans, hne, and_false, ite_false]
      rw [htr, hVn] at h
      simp only [rg_autState, tg_out, Bool.cond_true] at h
      rw [hVc, hpc0, hpn0] at h
      have hx := tg_upd0 E c (⟨E.tN, E.tN_pos.le, E.tN_le⟩ : tg_A E Ebar 0)
      change (1 - β) * tg_rL E (rg_upd c 0 _ 0) (rg_upd c 0 _ 1) + _ ≤ _ at h
      rw [hx.1, hx.2, hc1] at h
      unfold tg_rL at h
      change (1 - β) * (E.uL E.tN + e) + β * (E.uL E.tN + 0) ≤ E.uL 0 + e at h
      nlinarith
    · -- `S` deviates to `0` in the first period
      by_cases he0 : e = 0
      · rw [he0]
        have := (tg_DL_lt_DS E)
        unfold tg_DL tg_DS at this
        nlinarith
      have h := rg_aut_ic_of_isSPE hM hβ0.le hβ1 true (tg_out c n) (tg_trans c) hspe [] 1
        ⟨0, le_rfl, hE⟩
      have hne : rg_upd (tg_out c n (rg_autState true (tg_trans c) [])) 1
          (⟨0, le_rfl, hE⟩ : tg_A E Ebar 1) ≠ c := by
        intro hh
        have := congrArg (fun a : rg_Prof (tg_A E Ebar) => ((a 1 : ℝ))) hh
        simp only [rg_autState, tg_out, Bool.cond_true, rg_upd_self] at this
        rw [hc1] at this
        exact he0 this.symm
      have htr : tg_trans c (rg_autState true (tg_trans c) [])
          (rg_upd (tg_out c n (rg_autState true (tg_trans c) [])) 1
            (⟨0, le_rfl, hE⟩ : tg_A E Ebar 1)) = false := by
        simp only [tg_trans, hne, and_false, ite_false]
      rw [htr, hVn] at h
      simp only [rg_autState, tg_out, Bool.cond_true] at h
      rw [hVc, hpc1, hpn1] at h
      have hy := tg_upd1 E c (⟨0, le_rfl, hE⟩ : tg_A E Ebar 1)
      change (1 - β) * tg_rS E (rg_upd c 1 _ 0) (rg_upd c 1 _ 1) + _ ≤ _ at h
      rw [hy.1, hy.2, hc0] at h
      unfold tg_rS at h
      change (1 - β) * (E.uS 0 - 0) + β * (E.uS E.tN - 0) ≤ E.uS 0 - e at h
      nlinarith
  · rintro ⟨hL, hS⟩
    refine rg_aut_isSPE hM hβ0.le hβ1 true _ _ univ (mem_univ _) (fun _ _ _ => mem_univ _) ?_
    intro s _ i x hx
    cases s with
    | false =>
      rw [hfalse, hVn i]
      change (1 - β) * tg_pay E Ebar (rg_upd n i x) i + β * tg_pay E Ebar n i ≤
        tg_pay E Ebar n i
      have hb : tg_pay E Ebar (rg_upd n i x) i ≤ tg_pay E Ebar n i := by
        fin_cases i
        · have hx' := tg_upd0 E n x
          change tg_rL E (rg_upd n 0 x 0) (rg_upd n 0 x 1) ≤ tg_rL E (n 0) (n 1)
          rw [hx'.1, hx'.2]
          unfold tg_rL
          exact add_le_add_left (E.uL_le x x.2) _
        · have hy' := tg_upd1 E n x
          change tg_rS E (rg_upd n 1 x 0) (rg_upd n 1 x 1) ≤ tg_rS E (n 0) (n 1)
          rw [hy'.1, hy'.2]
          unfold tg_rS
          have : (0 : ℝ) ≤ x := x.2.1
          rw [hn1]
          linarith
      nlinarith
    | true =>
      have hne : rg_upd (tg_out c n true) i x ≠ c := by
        intro hh
        apply hx
        have := congrArg (fun a : rg_Prof (tg_A E Ebar) => a i) hh
        simp only [tg_out, Bool.cond_true, rg_upd_self] at this
        rw [this]
        rfl
      have htr : tg_trans c true (rg_upd (tg_out c n true) i x) = false := by
        simp only [tg_trans, hne, and_false, ite_false]
      rw [htr, hVn i, hVc i]
      change (1 - β) * tg_pay E Ebar (rg_upd c i x) i + β * tg_pay E Ebar n i ≤
        tg_pay E Ebar c i
      fin_cases i
      · have hx' := tg_upd0 E c x
        change (1 - β) * tg_rL E (rg_upd c 0 x 0) (rg_upd c 0 x 1) + β * (E.uL E.tN + 0) ≤
          E.uL 0 + e
        rw [hx'.1, hx'.2, hc1]
        unfold tg_rL
        have := E.uL_le x x.2
        nlinarith
      · have hy' := tg_upd1 E c x
        change (1 - β) * tg_rS E (rg_upd c 1 x 0) (rg_upd c 1 x 1) + β * (E.uS E.tN - 0) ≤
          E.uS 0 - e
        rw [hy'.1, hy'.2, hc0]
        unfold tg_rS
        have : (0 : ℝ) ≤ x := x.2.1
        nlinarith

/-- **Proposition 2** (LS, p. 1104). If `β_c < β < 1`, the interval `[v*_L, v**_L]` is nonempty,
and every `v_L` in it is attained on the unconstrained frontier (26.3.24) by the time-invariant
policy `(0, e_S)` with `e_S = (1 − β)v_L − u_L(0) > 0`, supported (for any transfer bound
`Ē ≥ e_max`) by the grim-trigger subgame perfect equilibrium. -/
theorem proposition_26_2 (E : TGEnv) {β Ebar vL : ℝ} (hβc : tg_betac E < β) (hβ1 : β < 1)
    (hEbar : tg_emax E β ≤ Ebar) (hv : vL ∈ Icc (tg_vstar E β) (tg_vss E β)) :
    tg_vstar E β < tg_vss E β ∧ 0 < (1 - β) * vL - E.uL 0 ∧
      ∃ he : (1 - β) * vL - E.uL 0 ∈ Icc 0 Ebar,
        rg_IsSPE β (tg_pay E Ebar) (tg_grim E he) ∧
        (E.uL 0 + ((1 - β) * vL - E.uL 0)) / (1 - β) = vL ∧
        (E.uS 0 - ((1 - β) * vL - E.uL 0)) / (1 - β) = tg_W E β - vL := by
  have hβ0 : 0 < β := (tg_betac_mem E).1.trans hβc
  have h1 : 0 < 1 - β := by linarith
  set e := (1 - β) * vL - E.uL 0 with he_def
  have hvL : (E.uL 0 + e) / (1 - β) = vL := by
    rw [he_def]
    field_simp
    ring
  have hmono : ∀ x y : ℝ, (E.uL 0 + x) / (1 - β) ≤ (E.uL 0 + y) / (1 - β) ↔ x ≤ y := by
    intro x y
    rw [div_le_div_iff_of_pos_right h1]
    constructor <;> intro h <;> linarith
  have hlo : tg_emin E β ≤ e := by
    rw [← hmono, eq_26_3_21 E hβ0 hβ1, hvL]
    exact hv.1
  have hhi : e ≤ tg_emax E β := by
    rw [← hmono, eq_26_3_22, hvL]
    exact hv.2
  have hepos : 0 < e := lt_of_lt_of_le (div_pos (tg_DL_pos E) hβ0) hlo
  have hmem : e ∈ Icc 0 Ebar := ⟨hepos.le, hhi.trans hEbar⟩
  refine ⟨(eq_26_3_23 E hβ0 hβ1).1.2 hβc, hepos, hmem,
    (proposition_26_2_trigger E hβ0 hβ1 hmem).2 ⟨hlo, hhi⟩, hvL, ?_⟩
  rw [eq_26_3_24, hvL]

end LS.InternationalTrade
