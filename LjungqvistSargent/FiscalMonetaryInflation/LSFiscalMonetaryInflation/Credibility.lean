/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCredibleGovernmentI.Repeated
import LSFiscalMonetaryInflation.Ireland

/-!
# Credibility of the Friedman rule (LS §27.6.4, pp. 1160–1163)

Ljungqvist and Sargent (LS), §27.6.4. The strategic setting is that of LS Chapter 24, imported
from `LSCredibleGovernmentI` (built on Miao's `DynamicGames`): a profile
`σ : CGProfile W X` maps the history of (scaled wage, money growth) pairs to the current pair
`(w̃_t, x_t)`, with `X = [β, x̄]` and `W = [β/c̄, x̄/c]` (the wages compatible with some
perfect-foresight equilibrium). Period-`t` consumption is `c_t = x_t/w̃_t` (27.6.15) and the
government's return is `r(w̃, x) = u(x/w̃)`, `u(c) = c^γ/γ − c` (27.6.13).

* The SPE of §27.6.4 (`crIsSPE`): (1) after every history the wage is a perfect-foresight
  (monopolistically competitive) equilibrium given the money growth the profile prescribes from
  then on, i.e. `x_t/w̃_t = irCons(x_{t+1}, x_{t+2}, …)` (27.6.11); (2) no one-period deviation
  `η ∈ X` improves the government's value, `LS.CredibleGovernmentI.ls_IsSPE` (LS Definition 6).
* `σ̂` (maximal money growth `x̄` and wage `x̄/c` after every history) is an SPE with value
  `u(c)` (`cr_hat_isSPE`, `cr_hat_value`), and it is the worst SPE: every SPE has value at least
  `u(c)` (`cr_hat_worst`).
* The Friedman rule with reversion to `σ̂` (`crFR`, the trigger strategy of LS (24.7.1)) is an
  SPE iff the one-shot deviation condition holds (`cr_credible_iff`). When a surprise can raise
  output to its efficient level (`x̄c̄ ≥ β`) this is exactly (27.6.16) (`eq_27_6_16`,
  `cr_16_form`). Without that hypothesis (27.6.16) is still sufficient (`cr_16_sufficient`) but
  not necessary (`cr_eq_27_6_16_not_necessary`, with `α = 1/3`, `γ = 1/2`, `β = 1/2`,
  `x̄ = 3/4`).
* Comparative statics: `c` is strictly decreasing in `x̄` (`cr_clo_strictAnti`), so credibility at
  `x̄` implies credibility at every larger `x̄` (`cr_more_credible_xbar`); as `x̄ → ∞`, `c → 0`
  and the condition tends to `u(c̄) ≥ (1 − β)u(1)` (`cr_clo_tendsto`, `cr_rhs_tendsto`), which
  is the book's display (`cr_limit_display`); it holds for `β` close to `1`
  (`cr_limit_large_beta`) and for `α` close to `0` (`cr_limit_small_alpha`).
-/

namespace LS.FiscalMonetaryInflation

open Filter Topology Miao.DynamicGames LS.CredibleGovernmentI

/-- The set of scaled wages `W = [β/c̄, x̄/c]`. -/
abbrev crWset (α β γ xbar : ℝ) : Set ℝ := Set.Icc (β / irCbar α γ) (xbar / irClo α β γ xbar)

/-- The government's return `r(w̃, η) = u(η/w̃)`, with consumption `c = η/w̃` from (27.6.15). -/
noncomputable def crR (γ : ℝ) {s t : Set ℝ} (w : ↥s) (η : ↥t) : ℝ := irU γ ((η : ℝ) / (w : ℝ))

/-- The subgame perfect equilibrium of LS §27.6.4, p. 1161: (1) after every history, the wage
is a perfect-foresight equilibrium given the prescribed money growth path, and (2) the
government cannot gain from a one-period deviation (LS Definition 6, `ls_IsSPE`). -/
def crIsSPE (α β γ xbar : ℝ) (σ : CGProfile ↥(crWset α β γ xbar) ↥(Set.Icc β xbar)) : Prop :=
  (∀ h, ((σ h).2 : ℝ) / ((σ h).1 : ℝ) =
      irCons α β γ (fun j => ((cg_path (cg_cont σ (h ++ [σ h])) j).2 : ℝ))) ∧
    ls_IsSPE β (crR γ) Set.univ σ

/-- `β/c̄ ≤ x̄/c`, so the wage set `W` is nonempty. -/
theorem cr_W_le {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hβx : β ≤ xbar) : β / irCbar α γ ≤ xbar / irClo α β γ xbar := by
  have h := eq_27_6_12 (z := fun _ => xbar) hα0 hα1 hβ hγ0 hγ1 (fun _ => ⟨hβx, le_rfl⟩)
  obtain ⟨h1, h2, h3, _⟩ := h
  exact div_le_div₀ (by linarith) hβx h3 (h1.trans h2)

/-- The return is bounded: `|u(η/w̃)| ≤ (1 + C)/γ + C` with `C = x̄c̄/β`. -/
theorem cr_bound {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (w : ↥(crWset α β γ xbar)) (η : ↥(Set.Icc β xbar)) :
    |crR γ w η| ≤ (1 + xbar * irCbar α γ / β) / γ + xbar * irCbar α γ / β := by
  have hcb : 0 < irCbar α γ := Real.rpow_pos_of_pos (ir_A_pos hα0 hα1) _
  have hw : β / irCbar α γ ≤ (w : ℝ) := w.2.1
  have hw0 : 0 < (w : ℝ) := lt_of_lt_of_le (div_pos hβ hcb) hw
  have hη0 : 0 < (η : ℝ) := lt_of_lt_of_le hβ η.2.1
  set c := (η : ℝ) / (w : ℝ)
  have hc0 : 0 ≤ c := (div_pos hη0 hw0).le
  have hcC : c ≤ xbar * irCbar α γ / β := by
    have h1 : (η : ℝ) / (w : ℝ) ≤ xbar / (β / irCbar α γ) :=
      div_le_div₀ (by linarith [η.2.1, η.2.2]) η.2.2 (div_pos hβ hcb) hw
    rw [div_div_eq_mul_div] at h1
    exact h1
  have hp : c ^ γ ≤ 1 + c := by
    rcases le_total c 1 with h | h
    · have := Real.rpow_le_one hc0 h hγ0.le; linarith
    · have := Real.rpow_le_rpow_of_exponent_le h hγ1.le; rw [Real.rpow_one] at this; linarith
  have hp0 : 0 ≤ c ^ γ := Real.rpow_nonneg hc0 _
  unfold crR irU
  rw [abs_le]
  have h1 : c ^ γ / γ ≤ (1 + c) / γ := div_le_div_of_nonneg_right hp hγ0.le
  have h2 : (1 + c) / γ ≤ (1 + xbar * irCbar α γ / β) / γ :=
    div_le_div_of_nonneg_right (by linarith) hγ0.le
  have h3 : 0 ≤ c ^ γ / γ := div_nonneg hp0 hγ0.le
  have h4 : 0 ≤ (1 + c) / γ := div_nonneg (by linarith) hγ0.le
  constructor <;> linarith

/-- The path of a constant profile is constant. -/
theorem cr_path_const {X Y : Type*} (q : X × Y) (j : ℕ) : cg_path (fun _ => q) j = q := by
  induction j with
  | zero => rfl
  | succ n ih => exact ih

/-- The continuation of the trigger strategy (24.7.1) after any history is the trigger strategy
itself or the reversion profile. -/
theorem cr_trigger_cont {X Y : Type*} (xt : X) (yt : Y) (xN : X) (yN : Y) (h : List (X × Y)) :
    cg_cont (rep_trigger xt yt xN yN) h = rep_trigger xt yt xN yN ∨
      cg_cont (rep_trigger xt yt xN yN) h = fun _ => (xN, yN) := by
  classical
  induction h with
  | nil => left; rfl
  | cons a h ih =>
    have e : cg_cont (rep_trigger xt yt xN yN) (a :: h) =
        cg_cont (cg_cont (rep_trigger xt yt xN yN) [a]) h := by
      rw [cg_cont_cont]; rfl
    rw [e, (eq_24_7_1 xt yt xN yN a).2]
    split_ifs
    · exact ih
    · right; rfl

/-- The trigger strategy's own path is `(x̃, ỹ)` in every period. -/
theorem cr_trigger_path {X Y : Type*} (xt : X) (yt : Y) (xN : X) (yN : Y) (j : ℕ) :
    cg_path (rep_trigger xt yt xN yN) j = (xt, yt) := by
  classical
  induction j with
  | zero => rfl
  | succ n ih =>
    have e : cg_path (rep_trigger xt yt xN yN) (n + 1) =
        cg_path (cg_cont (rep_trigger xt yt xN yN) [rep_trigger xt yt xN yN []]) n := rfl
    rw [e, (eq_24_7_1 xt yt xN yN _).2]
    have : rep_trigger xt yt xN yN [] = (xt, yt) := (eq_24_7_1 xt yt xN yN (xt, yt)).1
    simp only [this, ↓reduceIte]
    exact ih

/-- The maximal wage `x̄/c ∈ W`. -/
noncomputable def crWhat {α β γ xbar : ℝ} (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar) :
    ↥(crWset α β γ xbar) := ⟨xbar / irClo α β γ xbar, hW, le_rfl⟩

/-- The Friedman-rule wage `β/c̄ ∈ W`. -/
noncomputable def crWFR {α β γ xbar : ℝ} (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar) :
    ↥(crWset α β γ xbar) := ⟨β / irCbar α γ, le_rfl, hW⟩

/-- The strategy profile `σ̂` of p. 1161: `σ̂ʰ = x̄/c`, `σ̂ᵍ = x̄` after every history. -/
noncomputable def crHat {α β γ xbar : ℝ} (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar)
    (hβx : β ≤ xbar) : CGProfile ↥(crWset α β γ xbar) ↥(Set.Icc β xbar) :=
  fun _ => (crWhat hW, ⟨xbar, hβx, le_rfl⟩)

/-- The Friedman rule supported by reversion to `σ̂`: play `(β/c̄, β)` while it has always been
played, and `σ̂` after any deviation. -/
noncomputable def crFR {α β γ xbar : ℝ} (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar)
    (hβx : β ≤ xbar) : CGProfile ↥(crWset α β γ xbar) ↥(Set.Icc β xbar) :=
  rep_trigger (crWFR hW) ⟨β, le_rfl, hβx⟩ (crWhat hW) ⟨xbar, hβx, le_rfl⟩

/-- Under `σ̂`, consumption is `x̄/(x̄/c) = c`; under the Friedman rule it is `β/(β/c̄) = c̄`. -/
theorem cr_cons_values {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβx : β ≤ xbar) :
    xbar / (xbar / irClo α β γ xbar) = irClo α β γ xbar ∧ β / (β / irCbar α γ) = irCbar α γ := by
  have h := eq_27_6_12 (z := fun _ => xbar) hα0 hα1 hβ hγ0 hγ1 (fun _ => ⟨hβx, le_rfl⟩)
  have hcb : 0 < irCbar α γ := lt_of_lt_of_le h.2.2.1 (h.1.trans h.2.1)
  have hxb : 0 < xbar := by linarith
  exact ⟨by field_simp [h.2.2.1.ne'], by field_simp⟩

/-- `(x̄/c, x̄)` is a static best response: `u(ηc/x̄) ≤ u(c)` for `η ∈ [β, x̄]`. -/
theorem cr_hat_nash {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hβx : β ≤ xbar) (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar) :
    cg_IsNash Set.univ (crR γ) (crWhat hW) (⟨xbar, hβx, le_rfl⟩ : ↥(Set.Icc β xbar)) := by
  refine ⟨Set.mem_univ _, fun η => ?_⟩
  have h := eq_27_6_12 (z := fun _ => xbar) hα0 hα1 hβ hγ0.le hγ1 (fun _ => ⟨hβx, le_rfl⟩)
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hxb : 0 < xbar := by linarith
  unfold crR crWhat
  simp only
  have e : (η : ℝ) / (xbar / irClo α β γ xbar) = (η : ℝ) / xbar * irClo α β γ xbar := by
    field_simp
  rw [e, (cr_cons_values hα0 hα1 hβ hγ0.le hγ1 hβx).1]
  have hη : (η : ℝ) / xbar ≤ 1 := (div_le_one hxb).2 η.2.2
  have hη0 : 0 ≤ (η : ℝ) / xbar := div_nonneg (by linarith [η.2.1]) hxb.le
  refine (ir_u_strictMonoOn hγ0 hγ1).monotoneOn ⟨by positivity, ?_⟩ ⟨h3.le, by linarith⟩ ?_
  · nlinarith
  · nlinarith

/-- LS, p. 1162: `σ̂` is a subgame perfect equilibrium. Requirement (1) holds because
consumption `x̄/(x̄/c) = c` is the perfect-foresight consumption under permanent money growth
`x̄`; requirement (2) because the continuation is `σ̂` whatever happens and
`u(cη/x̄) ≤ u(c)`. -/
theorem cr_hat_isSPE {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβx : β ≤ xbar)
    (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar) : crIsSPE α β γ xbar (crHat hW hβx) := by
  refine ⟨fun h => ?_, ?_⟩
  · have hz : (fun j => ((cg_path (cg_cont (crHat hW hβx) (h ++ [crHat hW hβx h])) j).2 : ℝ)) =
        fun _ => xbar := by
      funext j
      have : cg_cont (crHat hW hβx) (h ++ [crHat hW hβx h]) = crHat hW hβx := rfl
      rw [this]
      unfold crHat
      rw [cr_path_const]
    rw [hz, ir_cons_xbar hα0 hα1 hβ hγ0.le hγ1 (by linarith)]
    exact (cr_cons_values hα0 hα1 hβ hγ0.le hγ1 hβx).1
  · exact (rep_nash_repetition hβ.le hβ1 (fun w η => cr_bound hα0 hα1 hβ hγ0 hγ1 w η)
      (cr_hat_nash hα0 hα1 hβ hγ0 hγ1 hβx hW)).1

/-- LS, p. 1162: the value of `σ̂` is `u(c)`. -/
theorem cr_hat_value {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβx : β ≤ xbar)
    (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar) :
    cg_U β (crR γ) (crHat hW hβx) = irU γ (irClo α β γ xbar) := by
  unfold crHat
  rw [cg_U_const hβ.le hβ1]
  unfold crR crWhat
  simp only
  rw [(cr_cons_values hα0 hα1 hβ hγ0.le hγ1 hβx).1]

/-- LS, p. 1162: `σ̂` is the worst SPE. In every SPE, each period's consumption is a
perfect-foresight consumption, hence at least `c` (27.6.12), so every SPE has value at least
`u(c)`, the value of `σ̂`. -/
theorem cr_hat_worst {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {σ : CGProfile ↥(crWset α β γ xbar) ↥(Set.Icc β xbar)}
    (hσ : crIsSPE α β γ xbar σ) : irU γ (irClo α β γ xbar) ≤ cg_U β (crR γ) σ := by
  have hr : ∀ h, irU γ (irClo α β γ xbar) ≤ crR γ (σ h).1 (σ h).2 := by
    intro h
    have hb := eq_27_6_12 (xbar := xbar) (z := fun j => ((cg_path (cg_cont σ (h ++ [σ h])) j).2
      : ℝ)) hα0 hα1 hβ hγ0.le hγ1 (fun j => ⟨(cg_path (cg_cont σ (h ++ [σ h])) j).2.2.1,
        (cg_path (cg_cont σ (h ++ [σ h])) j).2.2.2⟩)
    obtain ⟨h1, h2, h3, h4⟩ := hb
    unfold crR
    rw [hσ.1 h]
    exact (ir_u_strictMonoOn hγ0 hγ1).monotoneOn ⟨h3.le, by linarith⟩
      ⟨by linarith, by linarith⟩ h1
  unfold cg_U
  refine cg_le_pathValue hβ.le hβ1 (fun w η => cr_bound hα0 hα1 hβ hγ0 hγ1 w η) (fun t => ?_)
  rw [cg_path_spec σ t]
  exact hr _

/-- LS, §27.6.4, pp. 1162–1163: the Friedman rule with reversion to `σ̂` is an SPE iff no
one-period surprise pays: `(1 − β)u(ηc̄/β) + βu(c) ≤ u(c̄)` for every `η ∈ [β, x̄]`. -/
theorem cr_credible_iff {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβx : β ≤ xbar)
    (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar) :
    crIsSPE α β γ xbar (crFR hW hβx) ↔ ∀ η : ℝ, β ≤ η → η ≤ xbar →
      (1 - β) * irU γ (η * irCbar α γ / β) + β * irU γ (irClo α β γ xbar) ≤
        irU γ (irCbar α γ) := by
  have hM := fun (w : ↥(crWset α β γ xbar)) (η : ↥(Set.Icc β xbar)) =>
    cr_bound hα0 hα1 hβ hγ0 hγ1 w η
  have hN := cr_hat_nash hα0 hα1 hβ hγ0 hγ1 hβx hW
  have hcv := cr_cons_values hα0 hα1 hβ hγ0.le hγ1 hβx
  have hcb : 0 < irCbar α γ := Real.rpow_pos_of_pos (ir_A_pos hα0 hα1) _
  have hrFR : ∀ η : ↥(Set.Icc β xbar), crR γ (crWFR hW) η = irU γ ((η : ℝ) * irCbar α γ / β) := by
    intro η; unfold crR crWFR; simp only; congr 1; field_simp
  have hrβ : crR γ (crWFR hW) (⟨β, le_rfl, hβx⟩ : ↥(Set.Icc β xbar)) = irU γ (irCbar α γ) := by
    unfold crR crWFR; simp only; rw [hcv.2]
  have hrN : crR γ (crWhat hW) (⟨xbar, hβx, le_rfl⟩ : ↥(Set.Icc β xbar)) =
      irU γ (irClo α β γ xbar) := by
    unfold crR crWhat; simp only; rw [hcv.1]
  obtain ⟨_, hsuff, hnec⟩ := eq_24_7_2 hβ.le hβ1 hM (C := Set.univ) (Set.mem_univ
    ((crWFR hW, (⟨β, le_rfl, hβx⟩ : ↥(Set.Icc β xbar))))) hN
  constructor
  · intro hspe η hη1 hη2
    by_cases he : η = β
    · rw [he, show β * irCbar α γ / β = irCbar α γ by field_simp]
      have h := eq_27_6_12 (z := fun _ => xbar) hα0 hα1 hβ hγ0.le hγ1 (fun _ => ⟨hβx, le_rfl⟩)
      have : irU γ (irClo α β γ xbar) ≤ irU γ (irCbar α γ) :=
        (ir_u_strictMonoOn hγ0 hγ1).monotoneOn ⟨h.2.2.1.le, by linarith [h.1, h.2.1]⟩
          ⟨hcb.le, h.2.2.2.le⟩ (h.1.trans h.2.1)
      nlinarith
    · have := hnec hspe.2 ⟨η, hη1, hη2⟩ (fun h => he (congrArg Subtype.val h))
      rw [hrFR, hrβ, hrN] at this
      exact this
  · intro hIC
    refine ⟨fun h => ?_, hsuff (fun η => ?_)⟩
    · rcases cr_trigger_cont (crWFR hW) (⟨β, le_rfl, hβx⟩ : ↥(Set.Icc β xbar)) (crWhat hW)
        ⟨xbar, hβx, le_rfl⟩ h with hc | hc
      · have hh : crFR hW hβx h = (crWFR hW, ⟨β, le_rfl, hβx⟩) := by
          have := congrFun hc []
          simp only [cg_cont, List.append_nil] at this
          rw [crFR, this]; rfl
        have hf : cg_cont (crFR hW hβx) (h ++ [crFR hW hβx h]) = crFR hW hβx := by
          rw [hh, ← cg_cont_cont]
          unfold crFR
          rw [hc, (eq_24_7_1 _ _ _ _ _).2]
          simp only [↓reduceIte]
        rw [hf, hh]
        have hz : (fun j => ((cg_path (crFR hW hβx) j).2 : ℝ)) = fun _ => β := by
          funext j; unfold crFR; rw [cr_trigger_path]
        rw [hz, ir_cons_beta hα0 hα1 hβ hγ0.le hγ1]
        exact hcv.2
      · have hh : crFR hW hβx h = (crWhat hW, ⟨xbar, hβx, le_rfl⟩) := by
          have := congrFun hc []
          simp only [cg_cont, List.append_nil] at this
          rw [crFR, this]
        have hf : cg_cont (crFR hW hβx) (h ++ [crFR hW hβx h]) =
            fun _ => (crWhat hW, ⟨xbar, hβx, le_rfl⟩) := by
          rw [hh, ← cg_cont_cont]
          unfold crFR
          rw [hc]
          rfl
        rw [hf, hh]
        have hz : (fun j => ((cg_path (fun _ => ((crWhat hW, ⟨xbar, hβx, le_rfl⟩) :
            ↥(crWset α β γ xbar) × ↥(Set.Icc β xbar))) j).2 : ℝ)) = fun _ => xbar := by
          funext j; rw [cr_path_const]
        rw [hz, ir_cons_xbar hα0 hα1 hβ hγ0.le hγ1 (by linarith)]
        exact hcv.1
    · rw [hrFR, hrβ, hrN]
      exact hIC η η.2.1 η.2.2

/-- LS, (27.6.16), p. 1162: the book's form `u(c̄)/(1 − β) ≥ u(1) + βu(c)/(1 − β)` is
`(1 − β)u(1) + βu(c) ≤ u(c̄)`. -/
theorem cr_16_form {β u1 uc ucb : ℝ} (hβ1 : β < 1) :
    (1 - β) * u1 + β * uc ≤ ucb ↔ u1 + β * uc / (1 - β) ≤ ucb / (1 - β) := by
  have h : 0 < 1 - β := by linarith
  have e : u1 + β * uc / (1 - β) = ((1 - β) * u1 + β * uc) / (1 - β) := by field_simp
  rw [e, div_le_div_iff_of_pos_right h]

/-- LS, (27.6.16), p. 1162: the Friedman rule is credible iff
`(c̄^γ/γ − c̄)/(1 − β) ≥ (1/γ − 1) + β(c^γ/γ − c)/(1 − β)`, when a surprise can raise output to
its efficient level, `x̄c̄ ≥ β` (then the best deviation is `η = β/c̄`, giving `c = 1`). -/
theorem eq_27_6_16 {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβx : β ≤ xbar)
    (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar) (hdev : β ≤ xbar * irCbar α γ) :
    crIsSPE α β γ xbar (crFR hW hβx) ↔
      irU γ 1 + β * irU γ (irClo α β γ xbar) / (1 - β) ≤ irU γ (irCbar α γ) / (1 - β) := by
  rw [← cr_16_form hβ1, cr_credible_iff hα0 hα1 hβ hβ1 hγ0 hγ1 hβx hW]
  have hcb : 0 < irCbar α γ := Real.rpow_pos_of_pos (ir_A_pos hα0 hα1) _
  have hcb1 : irCbar α γ < 1 :=
    (eq_27_6_12 (z := fun _ => xbar) hα0 hα1 hβ hγ0.le hγ1 (fun _ => ⟨hβx, le_rfl⟩)).2.2.2
  constructor
  · intro h
    have := h (β / irCbar α γ) ((le_div_iff₀ hcb).2 (by nlinarith))
      ((div_le_iff₀ hcb).2 (by linarith))
    have e : β / irCbar α γ * irCbar α γ / β = 1 := by field_simp
    rw [e] at this
    exact this
  · intro h η hη1 _
    have hu := ir_u_le_one hγ0 hγ1.le (c := η * irCbar α γ / β)
      (div_nonneg (mul_nonneg (by linarith) hcb.le) hβ.le)
    nlinarith

/-- LS, (27.6.16): for any `x̄`, (27.6.16) is sufficient for the Friedman rule to be credible. -/
theorem cr_16_sufficient {α β γ xbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβx : β ≤ xbar)
    (hW : β / irCbar α γ ≤ xbar / irClo α β γ xbar)
    (h16 : (1 - β) * irU γ 1 + β * irU γ (irClo α β γ xbar) ≤ irU γ (irCbar α γ)) :
    crIsSPE α β γ xbar (crFR hW hβx) := by
  rw [cr_credible_iff hα0 hα1 hβ hβ1 hγ0 hγ1 hβx hW]
  intro η hη1 _
  have hcb : 0 < irCbar α γ := Real.rpow_pos_of_pos (ir_A_pos hα0 hα1) _
  have hu := ir_u_le_one hγ0 hγ1.le (c := η * irCbar α γ / β)
    (div_nonneg (mul_nonneg (by linarith) hcb.le) hβ.le)
  nlinarith

/-- LS, p. 1162: "the Friedman rule is credible if and only if (27.6.16) holds" fails without
`x̄c̄ ≥ β`. With `α = 1/3`, `γ = 1/2`, `β = 1/2`, `x̄ = 3/4`: `c̄ = 1/4`, `c = 1/9`, the largest
surprise only raises consumption to `3/8`, the Friedman rule is credible, yet (27.6.16) fails
(`(1 − β)u(1) + βu(c) = 7/9 > 3/4 = u(c̄)`). -/
theorem cr_eq_27_6_16_not_necessary :
    ∃ (hW : (1 / 2 : ℝ) / irCbar (1 / 3) (1 / 2) ≤
        (3 / 4) / irClo (1 / 3) (1 / 2) (1 / 2) (3 / 4)) (hβx : (1 / 2 : ℝ) ≤ 3 / 4),
      crIsSPE (1 / 3) (1 / 2) (1 / 2) (3 / 4) (crFR hW hβx) ∧
      ¬ ((1 - 1 / 2) * irU (1 / 2) 1 + 1 / 2 * irU (1 / 2) (irClo (1 / 3) (1 / 2) (1 / 2) (3 / 4))
        ≤ irU (1 / 2) (irCbar (1 / 3) (1 / 2))) := by
  have hcb : irCbar (1 / 3) (1 / 2) = 1 / 4 := by
    unfold irCbar
    rw [show (1 : ℝ) / (1 - 1 / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hcl : irClo (1 / 3) (1 / 2) (1 / 2) (3 / 4) = 1 / 9 := by
    unfold irClo
    rw [show (1 : ℝ) / (1 - 1 / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hu : ∀ c : ℝ, 0 ≤ c → irU (1 / 2) c = 2 * Real.sqrt c - c := by
    intro c _
    unfold irU
    rw [Real.sqrt_eq_rpow]
    ring
  have hW : (1 / 2 : ℝ) / irCbar (1 / 3) (1 / 2) ≤
      (3 / 4) / irClo (1 / 3) (1 / 2) (1 / 2) (3 / 4) :=
    cr_W_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hW, by norm_num, ?_, ?_⟩
  · rw [cr_credible_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hW]
    intro η hη1 hη2
    rw [hcb, hcl]
    have hle : irU (1 / 2) (η * (1 / 4) / (1 / 2)) ≤ irU (1 / 2) (3 / 8) :=
      (ir_u_strictMonoOn (by norm_num) (by norm_num)).monotoneOn ⟨by nlinarith, by nlinarith⟩
        ⟨by norm_num, by norm_num⟩ (by nlinarith)
    rw [hu (3 / 8) (by norm_num)] at hle
    rw [hu (1 / 9) (by norm_num), hu (1 / 4) (by norm_num)]
    have h4 : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h9 : Real.sqrt (1 / 9) = 1 / 3 := by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h38 : Real.sqrt (3 / 8) ≤ 95 / 144 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [h4, h9]
    nlinarith
  · rw [hcb, hcl, hu 1 (by norm_num), hu (1 / 9) (by norm_num), hu (1 / 4) (by norm_num),
      Real.sqrt_one]
    have h4 : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h9 : Real.sqrt (1 / 9) = 1 / 3 := by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, h9]
    norm_num

/-- LS, p. 1162: `c` depends negatively on `x̄`: it is strictly decreasing on `(0, ∞)`. -/
theorem cr_clo_strictAnti {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hγ1 : γ < 1) : StrictAntiOn (irClo α β γ) (Set.Ioi 0) := by
  intro x hx y hy hxy
  unfold irClo
  have hA := ir_A_pos hα0 hα1
  refine Real.rpow_lt_rpow (mul_nonneg (div_nonneg hβ.le (le_of_lt hy)) hA.le) ?_ (by
    have : 0 < 1 - γ := by linarith
    positivity)
  have : β / y < β / x := div_lt_div_of_pos_left hβ hx hxy
  nlinarith

/-- LS, p. 1162: a higher `x̄` is a larger penalty for deviating. If (27.6.16) holds at `x̄` it
holds at every `x̄' ≥ x̄`; with `x̄c̄ ≥ β`, the Friedman rule is then credible at `x̄'`. -/
theorem cr_more_credible_xbar {α β γ xbar xbar' : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβx : β ≤ xbar) (hxx : xbar ≤ xbar')
    (h16 : (1 - β) * irU γ 1 + β * irU γ (irClo α β γ xbar) ≤ irU γ (irCbar α γ)) :
    (1 - β) * irU γ 1 + β * irU γ (irClo α β γ xbar') ≤ irU γ (irCbar α γ) := by
  have hb := eq_27_6_12 (z := fun _ => xbar) hα0 hα1 hβ hγ0.le hγ1 (fun _ => ⟨hβx, le_rfl⟩)
  have hb' := eq_27_6_12 (z := fun _ => xbar') hα0 hα1 hβ hγ0.le hγ1
    (fun _ => ⟨hβx.trans hxx, le_rfl⟩)
  have hle : irClo α β γ xbar' ≤ irClo α β γ xbar :=
    (cr_clo_strictAnti hα0 hα1 hβ hγ1).antitoneOn (Set.mem_Ioi.2 (by linarith))
      (Set.mem_Ioi.2 (by linarith)) hxx
  have hu : irU γ (irClo α β γ xbar') ≤ irU γ (irClo α β γ xbar) :=
    (ir_u_strictMonoOn hγ0 hγ1).monotoneOn ⟨hb'.2.2.1.le, by linarith [hb'.1, hb'.2.1]⟩
      ⟨hb.2.2.1.le, by linarith [hb.1, hb.2.1]⟩ hle
  nlinarith

/-- LS, p. 1162: as `x̄ → ∞`, `c → 0`. -/
theorem cr_clo_tendsto {α β γ : ℝ} (hγ1 : γ < 1) :
    Tendsto (fun xbar => irClo α β γ xbar) atTop (𝓝 0) := by
  have hq : 0 < 1 / (1 - γ) := by
    have : 0 < 1 - γ := by linarith
    positivity
  have hb : Tendsto (fun xbar : ℝ => β / xbar * ((1 - α) / (1 + α))) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := β)).div_atTop tendsto_id
    simpa using this.mul_const ((1 - α) / (1 + α))
  have hc : ContinuousAt (fun b : ℝ => b ^ (1 / (1 - γ))) 0 :=
    Real.continuousAt_rpow_const 0 _ (Or.inr hq.le)
  have := hc.tendsto.comp hb
  rw [Real.zero_rpow hq.ne'] at this
  exact this

/-- LS, p. 1162: as `x̄ → ∞` the right side of (27.6.16) tends to `(1 − β)u(1)`. -/
theorem cr_rhs_tendsto {α β γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun xbar => (1 - β) * irU γ 1 + β * irU γ (irClo α β γ xbar)) atTop
      (𝓝 ((1 - β) * irU γ 1)) := by
  have hu : ContinuousAt (irU γ) 0 :=
    (((Real.continuous_rpow_const hγ0.le).div_const γ).sub continuous_id).continuousAt
  have h := hu.tendsto.comp (cr_clo_tendsto (α := α) (β := β) hγ1)
  have h0 : irU γ 0 = 0 := by unfold irU; rw [Real.zero_rpow hγ0.ne']; ring
  rw [h0] at h
  have := (h.const_mul β).const_add ((1 - β) * irU γ 1)
  simpa using this

/-- LS, p. 1162: the limiting condition is the book's display,
`u(c̄) = ((1 − α)/(1 + α))^{γ/(1−γ)}(1/γ − (1 − α)/(1 + α))`, and `u(1) = 1/γ − 1`. -/
theorem cr_limit_display {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ1 : γ < 1) :
    irU γ (irCbar α γ) = ((1 - α) / (1 + α)) ^ (γ / (1 - γ)) * (1 / γ - (1 - α) / (1 + α)) ∧
      irU γ 1 = 1 / γ - 1 := by
  have hA := ir_A_pos hα0 hα1
  have h1 : 1 - γ ≠ 0 := by linarith
  refine ⟨?_, by unfold irU; rw [Real.one_rpow]⟩
  unfold irU irCbar
  rw [← Real.rpow_mul hA.le]
  have e : ((1 - α) / (1 + α)) ^ (1 / (1 - γ)) =
      ((1 - α) / (1 + α)) ^ (γ / (1 - γ)) * ((1 - α) / (1 + α)) := by
    rw [← Real.rpow_add_one hA.ne']
    congr 1
    field_simp
    ring
  rw [e, show 1 / (1 - γ) * γ = γ / (1 - γ) by ring]
  ring

/-- `u(c) > 0` for `0 < c ≤ 1` (since `c^γ ≥ c` and `1/γ > 1`). -/
theorem cr_u_pos {γ c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    0 < irU γ c := by
  unfold irU
  have h1 : c ≤ c ^ γ := by
    have := Real.rpow_le_rpow_of_exponent_ge hc0 hc1 hγ1.le
    rwa [Real.rpow_one] at this
  have h2 : c ^ γ < c ^ γ / γ := by
    rw [lt_div_iff₀ hγ0]
    have : 0 < c ^ γ := Real.rpow_pos_of_pos hc0 _
    nlinarith
  linarith

/-- LS, pp. 1162–1163: the limiting condition `u(c̄) ≥ (1 − β)u(1)` holds for every `β` at least
`1 − u(c̄)/u(1) < 1` (`c̄` does not depend on `β`): the Friedman rule is sustained for patient
enough households. -/
theorem cr_limit_large_beta {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    1 - irU γ (irCbar α γ) / irU γ 1 < 1 ∧
      ∀ β, 1 - irU γ (irCbar α γ) / irU γ 1 ≤ β → (1 - β) * irU γ 1 ≤ irU γ (irCbar α γ) := by
  have hb := eq_27_6_12 (z := fun _ => 1) hα0 hα1 one_pos hγ0.le hγ1
    (fun _ => ⟨le_rfl, le_rfl⟩)
  have hcb : 0 < irCbar α γ := lt_of_lt_of_le hb.2.2.1 (hb.1.trans hb.2.1)
  have hu := cr_u_pos hγ0 hγ1 hcb hb.2.2.2.le
  have hu1 := cr_u_pos hγ0 hγ1 one_pos le_rfl
  refine ⟨by have := div_pos hu hu1; linarith, fun β hβ => ?_⟩
  have : irU γ (irCbar α γ) / irU γ 1 * irU γ 1 = irU γ (irCbar α γ) := by field_simp
  nlinarith

/-- LS, p. 1163: for every `β ∈ (0, 1)`, the limiting condition holds strictly for all `α` close
enough to `0`: households with little market power make the Friedman rule credible. -/
theorem cr_limit_small_alpha {β γ : ℝ} (hβ : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ α in 𝓝 0, (1 - β) * irU γ 1 < irU γ (irCbar α γ) := by
  have hu : ContinuousAt (irU γ) 1 :=
    (((Real.continuous_rpow_const hγ0.le).div_const γ).sub continuous_id).continuousAt
  have h := hu.tendsto.comp (ir_cbar_tendsto γ)
  have hu1 := cr_u_pos hγ0 hγ1 one_pos le_rfl
  have hlt : (1 - β) * irU γ 1 < irU γ 1 := by nlinarith
  exact h.eventually (lt_mem_nhds hlt)

end LS.FiscalMonetaryInflation
