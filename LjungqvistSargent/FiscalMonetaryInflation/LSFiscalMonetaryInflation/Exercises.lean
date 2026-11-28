/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFiscalMonetaryInflation.Doctrines
import LSFiscalMonetaryInflation.Ireland

/-!
# Exercises of Chapter 27 (LS, pp. 1164–1170)

Ljungqvist and Sargent (LS), Exercises 27.1–27.8, analytic parts.

* 27.1: the budget constraint (1), the interest-component identity and `α_t` in (a), (b)
  (`exercise_27_1_budget`, `exercise_27_1_identity`, `exercise_27_1_a`, `exercise_27_1_b`).
* 27.2 (Brock): the equilibrium (`exBrockEq`, `exercise_27_2_a`); the stationary equilibrium
  exists iff `γ(y − g) > g − τ` and is unique (`exercise_27_2_b_exists`, `exercise_27_2_b_unique`);
  the difference equation `h_{t+1} = (h_t − γ(y − g))/β + (g − τ)` and its sufficiency
  (`exercise_27_2_c`, `exercise_27_2_c_converse`); its positive fixed point agrees with (b), and a
  continuum of nonstationary equilibria (`exercise_27_2_d`, `exercise_27_2_d_continuum`).
* 27.3 (α = 0 with a labour tax): the Euler equation with the combined wedge `(1 − τ_t)/x_{t+1}`
  (`exercise_27_3_euler`), the first best under the Friedman rule without taxes
  (`exercise_27_3_first_best`), and policy invariance when purchases are paid with new money
  (`exercise_27_3_invariance`).
* 27.4 (Manuelli): the reduced form `A^{1−α}c^κ h^{1−α}` (`exercise_27_4_a_utility`), the money
  demand and its slope in `i` (`exercise_27_4_a_mrs`, `exercise_27_4_a`); `R = 1/β`
  (`exercise_27_4_b`); seigniorage, its supremum and the inflation effect of deficits
  (`exercise_27_4_c_seigniorage`, `exercise_27_4_c_sup`, `exercise_27_4_c_root`,
  `exercise_27_4_c_inflation`); open market operations (`exercise_27_4_d`, `exercise_27_4_e`).
* 27.5: a bond sale raises `p_0` iff the elasticity of money demand with respect to `R_m`
  exceeds `R_m/(R − R_m) = 1/i` (`exercise_27_5`).
* 27.6 (dollarization): the compensation and the tax increase (`exercise_27_6_a`,
  `exercise_27_6_b`).
* 27.7 (currency boards): the budget, income, foreign inflation and devaluation
  (`exercise_27_7_budget`, `exercise_27_7_a`, `exercise_27_7_b_inflation`, `exercise_27_7_b_tax`,
  `exercise_27_7_b_inelastic`, `exercise_27_7_c`).
* 27.8 (growth): money demand grows with the economy, the real rate depends on growth, and a
  constant price level yields seigniorage (`exercise_27_8_a`, `exercise_27_8_b_lambda`,
  `exercise_27_8_b`, `exercise_27_8_c`).
-/

namespace LS.FiscalMonetaryInflation

open Filter Topology

/-! ### Exercise 27.1 -/

/-- LS, Exercise 27.1, equation (1), p. 1164: the government budget constraint
`g_t + b_t = τ_t + b_{t+1}/R_t + (M_{t+1} − M_t)/p_t` reads
`g_t − τ_t + (b_t/R_{t−1})(R_{t−1} − 1) = b_{t+1}/R_t − b_t/R_{t−1} + M_{t+1}/p_t − M_t/p_t`. -/
theorem exercise_27_1_budget {g τ b b1 R R0 M0 M1 p : ℝ} (hR0 : R0 ≠ 0) :
    g + b = τ + b1 / R + (M1 - M0) / p ↔
      g - τ + b / R0 * (R0 - 1) = b1 / R - b / R0 + M1 / p - M0 / p := by
  have e : b / R0 * (R0 - 1) = b - b / R0 := by field_simp
  rw [e, sub_div]
  constructor <;> intro h <;> linarith

/-- LS, Exercise 27.1, p. 1164: `b_t(1 − 1/R_{t−1}) = α_t b_t(1 − p_{t−1}/(R_{t−1}p_t))` with
`α_t = (R_{t−1} − 1)/(R_{t−1} − p_{t−1}/p_t)`. -/
theorem exercise_27_1_identity {b R q : ℝ} (hR : R ≠ 0) (hRq : R - q ≠ 0) :
    b * (1 - 1 / R) = (R - 1) / (R - q) * (b * (1 - q / R)) := by
  field_simp

/-- LS, Exercise 27.1(a), p. 1165: with `R = 1.02` and zero net inflation (`p_{t−1}/p_t = 1`),
`α_t = 1`. -/
theorem exercise_27_1_a : ((1.02 : ℝ) - 1) / (1.02 - 1) = 1 := by norm_num

/-- LS, Exercise 27.1(b), p. 1165: with `b/y = 0.5`, `R = 1.02` and 100 percent net inflation
(`p_{t−1}/p_t = 1/2`), `α = 0.02/0.52 = 1/26`; the nominal interest component
`0.5(1 − 1/2.04) = 13/51` overstates the real one `0.5(1 − 1/1.02) = 1/102` by the factor `26`. -/
theorem exercise_27_1_b :
    ((1.02 : ℝ) - 1) / (1.02 - 1 / 2) = 1 / 26 ∧ (0.5 : ℝ) * (1 - (1 / 2) / 1.02) = 13 / 51 ∧
      (0.5 : ℝ) * (1 - 1 / 1.02) = 1 / 102 ∧ (1 / 26 : ℝ) * (13 / 51) = 1 / 102 := by
  norm_num

/-! ### Exercise 27.2 -/

/-- LS, Exercise 27.2(a), p. 1165: a competitive equilibrium of Brock's economy. Prices and
money are positive; the household's budget (2) and the government's budget (3) hold with
`m_t = M_t`; and the household's first-order condition for money,
`1/(c_t p_t) = γ/M_{t+1} + β/(c_{t+1}p_{t+1})` (from `λ_t = 1/c_t`), holds. -/
def exBrockEq (β γ y : ℝ) (g τ M p c : ℕ → ℝ) : Prop :=
  (∀ t, 0 < p t ∧ 0 < M (t + 1) ∧ 0 < c t) ∧
    (∀ t, c t + M (t + 1) / p t = y - τ t + M t / p t) ∧
    (∀ t, g t = τ t + (M (t + 1) - M t) / p t) ∧
    ∀ t, 1 / (c t * p t) = γ / M (t + 1) + β / (c (t + 1) * p (t + 1))

/-- LS, Exercise 27.2(a): in equilibrium `c_t = y − g_t`. -/
theorem exercise_27_2_a {β γ y : ℝ} {g τ M p c : ℕ → ℝ} (h : exBrockEq β γ y g τ M p c)
    (t : ℕ) : c t = y - g t := by
  have h1 := h.2.1 t
  have h2 := h.2.2.1 t
  have hp := (h.1 t).1.ne'
  rw [sub_div] at h2
  linarith

/-- The real balances of the stationary equilibrium, `h = (γ(y − g) − β(g − τ))/(1 − β)`. -/
noncomputable def exBrockH (β γ y g τ : ℝ) : ℝ := (γ * (y - g) - β * (g - τ)) / (1 - β)

/-- The return on money of the stationary equilibrium,
`R_m = (γ(y − g) − (g − τ))/(γ(y − g) − β(g − τ))`. -/
noncomputable def exBrockRm (β γ y g τ : ℝ) : ℝ :=
  (γ * (y - g) - (g - τ)) / (γ * (y - g) - β * (g - τ))

/-- LS, Exercise 27.2(b), uniqueness: in any stationary equilibrium (constant `g`, `τ` and
return on money `R_m = p_t/p_{t+1}`), `R_m = exBrockRm`, real balances are
`M_{t+1}/p_t = exBrockH`, and necessarily `γ(y − g) > g − τ` (from `M_0/p_0 > 0`, given
`M_0 > 0`). -/
theorem exercise_27_2_b_unique {β γ y g τ Rm : ℝ} {M p c : ℕ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ : 0 < γ) (hgy : g < y) (hM0 : 0 < M 0)
    (he : exBrockEq β γ y (fun _ => g) (fun _ => τ) M p c) (hRm : ∀ t, p t / p (t + 1) = Rm) :
    Rm = exBrockRm β γ y g τ ∧ (∀ t, M (t + 1) / p t = exBrockH β γ y g τ) ∧
      g - τ < γ * (y - g) := by
  have hc : ∀ t, c t = y - g := fun t => exercise_27_2_a he t
  obtain ⟨hpos, _, hgov, heul⟩ := he
  set k := γ * (y - g)
  set d := g - τ
  have hk : 0 < k := mul_pos hγ (by linarith)
  have hyg : 0 < y - g := by linarith
  -- real balances from the Euler equation
  have hhk : ∀ t, M (t + 1) / p t * (1 - β * Rm) = k := by
    intro t
    have e := heul t
    rw [hc, hc] at e
    have hp0 := (hpos t).1.ne'
    have hp1 := (hpos (t + 1)).1.ne'
    have hM := (hpos t).2.1.ne'
    have hr : p (t + 1) = p t / Rm := by
      have hRm0 : Rm ≠ 0 := by
        rw [← hRm t]; exact div_ne_zero hp0 hp1
      have := hRm t; field_simp at this ⊢; linarith
    have hRm0 : Rm ≠ 0 := by rw [← hRm t]; exact div_ne_zero hp0 hp1
    rw [hr] at e
    field_simp at e ⊢
    linarith
  have h1βR : 1 - β * Rm ≠ 0 := by
    intro h0; have := hhk 0; rw [h0, mul_zero] at this; linarith
  have hh : ∀ t, M (t + 1) / p t = k / (1 - β * Rm) := fun t => by
    rw [← hhk t]; field_simp
  -- the government budget at t = 1
  have hg1 := hgov 1
  have hM1 : M 1 / p 1 = M 1 / p 0 * Rm := by
    rw [← hRm 0]; field_simp [(hpos 0).1.ne', (hpos 1).1.ne']
  simp only at hg1
  rw [sub_div, hh 1, hM1, hh 0] at hg1
  have hst : k * (1 - Rm) = d * (1 - β * Rm) := by
    field_simp at hg1; linarith
  have hden : k - β * d ≠ 0 := by
    intro h0
    have hk' : k = β * d := by linarith
    have : d * (1 - β) = 0 := by rw [hk'] at hst; linear_combination (-1 : ℝ) * hst
    rcases mul_eq_zero.1 this with h | h
    · rw [h, mul_zero, sub_zero] at h0; linarith
    · linarith
  have hRmv : Rm = (k - d) / (k - β * d) := by
    rw [eq_div_iff hden]; linear_combination (-1 : ℝ) * hst
  refine ⟨hRmv, fun t => ?_, ?_⟩
  · rw [hh t, hRmv]
    change k / (1 - β * ((k - d) / (k - β * d))) = (k - β * d) / (1 - β)
    have : 1 - β * ((k - d) / (k - β * d)) = k * (1 - β) / (k - β * d) := by
      field_simp; ring
    rw [this]
    have : (1 : ℝ) - β ≠ 0 := by linarith
    field_simp
  · -- M_0/p_0 = h - d > 0
    have hg0 := hgov 0
    simp only at hg0
    rw [sub_div, hh 0] at hg0
    have hMp0 : 0 < M 0 / p 0 := div_pos hM0 (hpos 0).1
    have hpos' : 0 < k / (1 - β * Rm) - d := by linarith
    have h1 : 0 < 1 - β * Rm := by
      have := hhk 0
      have := div_pos (hpos 0).2.1 (hpos 0).1
      nlinarith
    rw [hRmv] at hpos' h1
    have : k / (1 - β * ((k - d) / (k - β * d))) - d = (k - d) / (1 - β) := by
      have : 1 - β * ((k - d) / (k - β * d)) = k * (1 - β) / (k - β * d) := by
        field_simp; ring
      rw [this]
      have : (1 : ℝ) - β ≠ 0 := by linarith
      field_simp
      ring
    rw [this] at hpos'
    have := (div_pos_iff.1 hpos')
    rcases this with ⟨h2, _⟩ | ⟨_, h3⟩
    · linarith
    · linarith

/-- LS, Exercise 27.2(c): in any equilibrium with constant `g` and `τ`, real balances
`h_t = M_{t+1}/p_t` satisfy `h_{t+1} = (h_t − γ(y − g))/β + (g − τ)`. -/
theorem exercise_27_2_c {β γ y g τ : ℝ} {M p c : ℕ → ℝ} (hβ0 : 0 < β)
    (he : exBrockEq β γ y (fun _ => g) (fun _ => τ) M p c) (t : ℕ) :
    M (t + 2) / p (t + 1) = (M (t + 1) / p t - γ * (y - g)) / β + (g - τ) := by
  have hc : ∀ t, c t = y - g := fun t => exercise_27_2_a he t
  obtain ⟨hpos, _, hgov, heul⟩ := he
  have e := heul t
  rw [hc, hc] at e
  have hg := hgov (t + 1)
  simp only at hg
  have hp0 := (hpos t).1.ne'
  have hp1 := (hpos (t + 1)).1.ne'
  have hM := (hpos t).2.1.ne'
  have hc0 : y - g ≠ 0 := by have := (hpos t).2.2; rw [hc] at this; exact this.ne'
  -- from the Euler equation: h_t = γ(y − g) + β M_{t+1}/p_{t+1}
  have h1 : M (t + 1) / p t = γ * (y - g) + β * (M (t + 1) / p (t + 1)) := by
    field_simp at e ⊢
    linarith
  have h2 : M (t + 1) / p (t + 1) = M (t + 2) / p (t + 1) - (g - τ) := by
    rw [sub_div] at hg; linarith
  rw [h2] at h1
  rw [h1]
  field_simp
  ring

/-- The price path generated by real balances `h` and `M_0`:
`p_0 = M_0/(h_0 − d)`, `p_{t+1} = p_t h_t/(h_{t+1} − d)`. -/
noncomputable def exBrockP (M0 d : ℝ) (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => M0 / (h 0 - d)
  | t + 1 => exBrockP M0 d h t * h t / (h (t + 1) - d)

/-- The money path generated by `h`: `M_0` given, `M_{t+1} = h_t p_t`. -/
noncomputable def exBrockM (M0 d : ℝ) (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => M0
  | t + 1 => h t * exBrockP M0 d h t

/-- LS, Exercise 27.2(c), sufficiency: any positive solution `h` of the difference equation with
`h_t > g − τ` for all `t` is the real-balance path of an equilibrium (with `M_0 > 0`, `g < y`). -/
theorem exercise_27_2_c_converse {β γ y g τ M0 : ℝ} {h : ℕ → ℝ} (hβ0 : 0 < β) (hgy : g < y)
    (hM0 : 0 < M0) (hpos : ∀ t, 0 < h t) (hd : ∀ t, g - τ < h t)
    (hdiff : ∀ t, h (t + 1) = (h t - γ * (y - g)) / β + (g - τ)) :
    exBrockEq β γ y (fun _ => g) (fun _ => τ) (exBrockM M0 (g - τ) h) (exBrockP M0 (g - τ) h)
      (fun _ => y - g) := by
  set d := g - τ
  have hp : ∀ t, 0 < exBrockP M0 d h t := by
    intro t
    induction t with
    | zero => exact div_pos hM0 (by linarith [hd 0])
    | succ n ih =>
      exact div_pos (mul_pos ih (hpos n)) (by linarith [hd (n + 1)])
  have hMp : ∀ t, exBrockM M0 d h (t + 1) / exBrockP M0 d h t = h t := fun t => by
    simp only [exBrockM]; field_simp [(hp t).ne']
  have hMt : ∀ t, exBrockM M0 d h t / exBrockP M0 d h t = h t - d := by
    intro t
    cases t with
    | zero =>
      simp only [exBrockM, exBrockP]
      have : h 0 - d ≠ 0 := by linarith [hd 0]
      field_simp
    | succ n =>
      simp only [exBrockM, exBrockP]
      have : h (n + 1) - d ≠ 0 := by linarith [hd (n + 1)]
      have := (hp n).ne'
      have := (hpos n).ne'
      field_simp
  refine ⟨fun t => ⟨hp t, ?_, by simp only; linarith⟩, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · simp only [exBrockM]; exact mul_pos (hpos t) (hp t)
  · simp only; rw [hMp, hMt]; linarith
  · simp only; rw [sub_div, hMp, hMt]; ring
  · simp only
    have hyg : 0 < y - g := by linarith
    have e1 : exBrockM M0 d h (t + 1) = h t * exBrockP M0 d h t := rfl
    have e2 : exBrockP M0 d h (t + 1) = exBrockP M0 d h t * h t / (h (t + 1) - d) := rfl
    rw [e1, e2]
    have h1 : h (t + 1) - d ≠ 0 := by linarith [hd (t + 1)]
    have := (hp t).ne'
    have := (hpos t).ne'
    have hdt := hdiff t
    field_simp
    field_simp at hdt
    nlinarith

/-- LS, Exercise 27.2(d): the difference equation has the fixed point
`h* = (γ(y − g) − β(g − τ))/(1 − β)`, equal to the stationary real balances of (b); it is
positive, and exceeds `g − τ`, when `γ(y − g) > g − τ`. -/
theorem exercise_27_2_d {β γ y g τ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ) (hgy : g < y)
    (hcond : g - τ < γ * (y - g)) :
    exBrockH β γ y g τ = (exBrockH β γ y g τ - γ * (y - g)) / β + (g - τ) ∧
      0 < exBrockH β γ y g τ ∧ g - τ < exBrockH β γ y g τ := by
  have h1 : 0 < 1 - β := by linarith
  have hk : 0 < γ * (y - g) := mul_pos hγ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · unfold exBrockH; field_simp; ring
  · unfold exBrockH
    refine div_pos ?_ h1
    rcases le_total 0 (g - τ) with hd | hd <;> nlinarith
  · unfold exBrockH
    rw [lt_div_iff₀ h1]
    nlinarith

/-- LS, Exercise 27.2(d) and the "strange" feature of Brock's example: the stationary
equilibrium is unique, but for every `h_0 ≥ h*` the path `h_t = h* + (h_0 − h*)β^{−t}` solves
the difference equation and stays above `g − τ`, so it is the real-balance path of an
equilibrium (`exercise_27_2_c_converse`): there is a continuum of nonstationary equilibria,
with initial price levels `M_0/(h_0 − (g − τ))`. -/
theorem exercise_27_2_d_continuum {β γ y g τ h0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ)
    (hgy : g < y) (hcond : g - τ < γ * (y - g)) (hh0 : exBrockH β γ y g τ ≤ h0) :
    let h : ℕ → ℝ := fun t => exBrockH β γ y g τ + (h0 - exBrockH β γ y g τ) * (β⁻¹) ^ t
    (∀ t, h (t + 1) = (h t - γ * (y - g)) / β + (g - τ)) ∧ (∀ t, 0 < h t) ∧
      ∀ t, g - τ < h t := by
  intro h
  obtain ⟨hfix, hpos, hgt⟩ := exercise_27_2_d hβ0 hβ1 hγ hgy hcond
  have hnn : ∀ t, 0 ≤ (h0 - exBrockH β γ y g τ) * (β⁻¹) ^ t :=
    fun t => mul_nonneg (by linarith) (pow_nonneg (inv_nonneg.2 hβ0.le) t)
  refine ⟨fun t => ?_, fun t => by simp only [h]; linarith [hnn t],
    fun t => by simp only [h]; linarith [hnn t]⟩
  simp only [h, pow_succ]
  have hβ : β ≠ 0 := hβ0.ne'
  have e : (exBrockH β γ y g τ + (h0 - exBrockH β γ y g τ) * (β⁻¹) ^ t - γ * (y - g)) / β +
      (g - τ) = ((exBrockH β γ y g τ - γ * (y - g)) / β + (g - τ)) +
        (h0 - exBrockH β γ y g τ) * (β⁻¹) ^ t * β⁻¹ := by
    field_simp; ring
  rw [e, ← hfix]
  ring

/-- LS, Exercise 27.2(b), existence: if `g < y` and `γ(y − g) > g − τ` (and `M_0 > 0`), constant
real balances `h = exBrockH` (the fixed point of (d)) generate a stationary equilibrium: the
return on money is constant, `p_t/p_{t+1} = R_m = exBrockRm > 0`, and `M_{t+1}/p_t = h`. -/
theorem exercise_27_2_b_exists {β γ y g τ M0 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ)
    (hgy : g < y) (hcond : g - τ < γ * (y - g)) (hM0 : 0 < M0) :
    exBrockEq β γ y (fun _ => g) (fun _ => τ) (exBrockM M0 (g - τ) fun _ => exBrockH β γ y g τ)
        (exBrockP M0 (g - τ) fun _ => exBrockH β γ y g τ) (fun _ => y - g) ∧
      (∀ t, exBrockP M0 (g - τ) (fun _ => exBrockH β γ y g τ) t /
        exBrockP M0 (g - τ) (fun _ => exBrockH β γ y g τ) (t + 1) = exBrockRm β γ y g τ) ∧
      0 < exBrockRm β γ y g τ ∧
      ∀ t, exBrockM M0 (g - τ) (fun _ => exBrockH β γ y g τ) (t + 1) /
        exBrockP M0 (g - τ) (fun _ => exBrockH β γ y g τ) t = exBrockH β γ y g τ := by
  obtain ⟨hfix, hpos, hgt⟩ := exercise_27_2_d hβ0 hβ1 hγ hgy hcond
  have he := exercise_27_2_c_converse (h := fun _ => exBrockH β γ y g τ) hβ0 hgy hM0
    (fun _ => hpos) (fun _ => hgt) (fun _ => hfix)
  have hp := fun t => (he.1 t).1
  have h1 : 0 < 1 - β := by linarith
  have hk : 0 < γ * (y - g) := mul_pos hγ (by linarith)
  have hden : 0 < γ * (y - g) - β * (g - τ) := by
    rcases le_total 0 (g - τ) with hd | hd <;> nlinarith
  have hratio : ∀ t, exBrockP M0 (g - τ) (fun _ => exBrockH β γ y g τ) t /
      exBrockP M0 (g - τ) (fun _ => exBrockH β γ y g τ) (t + 1) = exBrockRm β γ y g τ := by
    intro t
    have e : exBrockP M0 (g - τ) (fun _ => exBrockH β γ y g τ) (t + 1) =
        exBrockP M0 (g - τ) (fun _ => exBrockH β γ y g τ) t * exBrockH β γ y g τ /
          (exBrockH β γ y g τ - (g - τ)) := rfl
    rw [e]
    have := (hp t).ne'
    have h2 : exBrockH β γ y g τ - (g - τ) ≠ 0 := by linarith
    rw [div_div_eq_mul_div, mul_div_mul_left _ _ this]
    unfold exBrockRm
    unfold exBrockH at h2 ⊢
    field_simp
    ring
  refine ⟨he, hratio, div_pos (by linarith) hden, fun t => ?_⟩
  have e : exBrockM M0 (g - τ) (fun _ => exBrockH β γ y g τ) (t + 1) =
      exBrockH β γ y g τ * exBrockP M0 (g - τ) (fun _ => exBrockH β γ y g τ) t := rfl
  rw [e]
  field_simp [(hp t).ne']

/-! ### Exercise 27.3 -/

/-- LS, Exercise 27.3, p. 1166: Ireland's model with `α = 0` (competitive labour, real wage
`1`) and a flat labour tax `τ_t`. The first-order conditions `c_t^{γ−1} = λ_t + μ_t`,
`λ_t(1 − τ_t) = 1` and `λ_t/p_t = β(λ_{t+1} + μ_{t+1})/p_{t+1}`, with `p_t = M_{t+1}/c_t` and
`M_{t+2} = x_{t+1}M_{t+1}`, give `c_t = β(1 − τ_t)c_{t+1}^γ / x_{t+1}`: the labour tax enters
exactly like the markup factor `(1 − α)/(1 + α)` of (27.6.10), and the two taxes act on the
allocation only through the wedge `(1 − τ_t)/x_{t+1}`. -/
theorem exercise_27_3_euler {β γ τ c0 c1 x1 M1 M2 p0 p1 lam lam1 μ1 : ℝ}
    (hτ : τ < 1) (hc1 : 0 < c1) (hx1 : 0 < x1) (hM1 : 0 < M1)
    (h7a : c1 ^ (γ - 1) = lam1 + μ1) (h7b : lam * (1 - τ) = 1)
    (h7c : lam / p0 = β * (lam1 + μ1) / p1) (hp0 : p0 = M1 / c0) (hp1 : p1 = M2 / c1)
    (hM2 : M2 = x1 * M1) :
    c0 = β * (1 - τ) * c1 ^ γ / x1 := by
  have hlam : lam = 1 / (1 - τ) := by
    have : 1 - τ ≠ 0 := by linarith
    field_simp; linarith
  rw [← h7a, hlam, hp0, hp1, hM2, Real.rpow_sub_one hc1.ne'] at h7c
  have : 0 < c1 ^ γ := by positivity
  have h1 : 1 - τ ≠ 0 := by linarith
  field_simp at h7c ⊢
  linarith

/-- LS, Exercise 27.3: with `α = 0` the markup disappears, `c̄ = 1`: the Friedman rule
`x_{t+1} = β` with no labour tax attains the first best `c = 1`, and by (27.6.14) the
cash-in-advance multiplier is then `μ = c^{γ−1} − 1 = 0`. -/
theorem exercise_27_3_first_best (γ : ℝ) :
    irCbar 0 γ = 1 ∧ (1 : ℝ) ^ (γ - 1) - 1 = 0 := by
  unfold irCbar
  norm_num

/-- LS, Exercise 27.3: if the government pays for its purchases `g` with newly printed money and
the labour tax (`x_tM_t = (1 − τ_t)p_t n_t`, `c_t p_t = M_t`, `n_t = c_t + g`), then the
equilibrium conditions of `exercise_27_3_euler` (with `c_{t+1}p_{t+1} = x_tM_t`) reduce to
`βc_{t+1}^γ = c_t + g` whatever the mix of labour tax and inflation: under this timing the
allocation does not depend on how the revenue is raised. -/
theorem exercise_27_3_invariance {β γ τ g c0 c1 M0 p0 p1 x0 : ℝ} (hβ : 0 < β) (hτ : τ < 1)
    (hc1 : 0 < c1) (hp0 : 0 < p0) (hfoc : c1 ^ (γ - 1) = p1 / (β * p0 * (1 - τ)))
    (hcia1 : c1 * p1 = x0 * M0) (hmoney : x0 * M0 = (1 - τ) * p0 * (c0 + g)) :
    β * c1 ^ γ = c0 + g := by
  rw [Real.rpow_sub_one hc1.ne'] at hfoc
  have hp1' : p1 = (1 - τ) * p0 * (c0 + g) / c1 := by
    field_simp; linarith
  rw [hp1'] at hfoc
  have h1 : 1 - τ ≠ 0 := by linarith
  have : 0 < c1 ^ γ := by positivity
  field_simp at hfoc
  nlinarith

/-! ### Exercise 27.4 -/

/-- LS, Exercise 27.4, p. 1166: with `ℓ = A(m/p)/c^η`, utility `c^α ℓ^{1−α}` is
`A^{1−α} c^{α−η(1−α)} (m/p)^{1−α}`. -/
theorem exercise_27_4_a_utility {α η A c h : ℝ} (hA : 0 < A) (hc : 0 < c) (hh : 0 < h) :
    c ^ α * (A * h / c ^ η) ^ (1 - α) = A ^ (1 - α) * c ^ (α - η * (1 - α)) * h ^ (1 - α) := by
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hA.le hh.le,
    ← Real.rpow_mul hc.le, Real.rpow_sub hc]
  have : 0 < c ^ (η * (1 - α)) := by positivity
  field_simp

/-- LS, Exercise 27.4(a): for `U = K c^κ h^{1−α}` (`κ = α − η(1 − α)`), the partial derivatives
and the marginal rate of substitution `U_h/U_c = (1 − α)c/(κh)`. -/
theorem exercise_27_4_a_mrs {α κ K c h : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hc : 0 < c)
    (hh : 0 < h) :
    HasDerivAt (fun h => K * c ^ κ * h ^ (1 - α)) (K * c ^ κ * ((1 - α) * h ^ (1 - α - 1))) h ∧
      HasDerivAt (fun c => K * c ^ κ * h ^ (1 - α)) (K * (κ * c ^ (κ - 1)) * h ^ (1 - α)) c ∧
      K * c ^ κ * ((1 - α) * h ^ (1 - α - 1)) / (K * (κ * c ^ (κ - 1)) * h ^ (1 - α)) =
        (1 - α) * c / (κ * h) := by
  refine ⟨(Real.hasDerivAt_rpow_const (Or.inl hh.ne')).const_mul _,
    ((Real.hasDerivAt_rpow_const (Or.inl hc.ne')).const_mul K).mul_const _, ?_⟩
  rw [Real.rpow_sub_one hh.ne', Real.rpow_sub_one hc.ne']
  have : 0 < c ^ κ := by positivity
  have : 0 < h ^ (1 - α) := by positivity
  field_simp

/-- LS, Exercise 27.4(a): the first-order condition `U_h/U_c = i/(1 + i)` gives the money demand
`m/p = (1 − α)c(1 + i)/(κ i)`, which is strictly decreasing in the nominal rate `i > 0`. -/
theorem exercise_27_4_a {α κ c h i : ℝ} (hα : α < 1) (hκ : 0 < κ) (hc : 0 < c) (hh : 0 < h)
    (hi : 0 < i) (hfoc : (1 - α) * c / (κ * h) = i / (1 + i)) :
    h = (1 - α) * c * (1 + i) / (κ * i) ∧
      StrictAntiOn (fun i => (1 - α) * c * (1 + i) / (κ * i)) (Set.Ioi 0) := by
  refine ⟨?_, fun i1 h1 i2 h2 h12 => ?_⟩
  · have : 1 + i ≠ 0 := by linarith
    field_simp at hfoc ⊢
    linarith
  · simp only [Set.mem_Ioi] at h1 h2
    have hA : 0 < (1 - α) * c := mul_pos (by linarith) hc
    rw [div_lt_div_iff₀ (mul_pos hκ h2) (mul_pos hκ h1)]
    nlinarith [mul_pos hA hκ]

/-- LS, Exercise 27.4(b): if consumption and real balances are constant, the Euler equation
`U_c(t) = βR U_c(t + 1)` gives `R = 1/β`. -/
theorem exercise_27_4_b {β R Uc : ℝ} (hβ : β ≠ 0) (hUc : Uc ≠ 0) (h : Uc = β * R * Uc) :
    R = 1 / β := by
  have : β * R = 1 := by
    have := mul_right_cancel₀ hUc (h.symm.trans (one_mul Uc).symm)
    exact this
  field_simp; linarith

/-- LS, Exercise 27.4(c): with `R = 1/β`, `1 + i = R/R_m = 1/(βR_m)`, so real balances are
`K'/(1 − βR_m)` with `K' = (1 − α)c/κ`, and stationary seigniorage is
`s(R_m) = K'(1 − R_m)/(1 − βR_m)`. -/
theorem exercise_27_4_c_seigniorage {β Rm K' : ℝ} (hβ : 0 < β) (hRm : 0 < Rm)
    (h1 : β * Rm < 1) :
    K' * (1 + (1 / (β * Rm) - 1)) / (1 / (β * Rm) - 1) = K' / (1 - β * Rm) := by
  have : 1 - β * Rm ≠ 0 := by linarith
  have : β * Rm ≠ 0 := by positivity
  field_simp
  ring

/-- LS, Exercise 27.4(c): seigniorage `s(R_m) = K'(1 − R_m)/(1 − βR_m)` is strictly decreasing
on `[0, 1]` (no "bad side" of the Laffer curve), is below `K'` for `R_m ∈ (0, 1]` and tends to
`K'` as `R_m → 0`: the highest deficit that can be financed is (the supremum)
`K' = (1 − α)(y − g)/(α − η(1 − α))`, not attained by any positive return on money. -/
theorem exercise_27_4_c_sup {β K' : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hK : 0 < K') :
    StrictAntiOn (fun Rm => K' * (1 - Rm) / (1 - β * Rm)) (Set.Icc 0 1) ∧
      (∀ Rm, 0 < Rm → Rm ≤ 1 → K' * (1 - Rm) / (1 - β * Rm) < K') ∧
      Tendsto (fun Rm => K' * (1 - Rm) / (1 - β * Rm)) (𝓝 0) (𝓝 K') := by
  refine ⟨fun a ha b hb hab => ?_, fun Rm h0 h1 => ?_, ?_⟩
  · simp only [Set.mem_Icc] at ha hb
    have h1a : 0 < 1 - β * a := by nlinarith
    have h1b : 0 < 1 - β * b := by nlinarith
    rw [div_lt_div_iff₀ h1b h1a]
    nlinarith [mul_pos hK (sub_pos.2 hab), mul_pos hK (sub_pos.2 hβ1)]
  · have h1a : 0 < 1 - β * Rm := by nlinarith
    rw [div_lt_iff₀ h1a]
    nlinarith [mul_pos hK h0, mul_pos hK (sub_pos.2 hβ1)]
  · have hc : ContinuousAt (fun Rm : ℝ => K' * (1 - Rm) / (1 - β * Rm)) 0 := by
      refine ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by simp))
    simpa using hc.tendsto

/-- LS, Exercise 27.4(c): every deficit `d ∈ [0, K')` is financed by exactly one return on money
in `[0, 1]`, `R_m = (K' − d)/(K' − βd) ∈ (0, 1]`. -/
theorem exercise_27_4_c_root {β K' d : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hK : 0 < K')
    (hd0 : 0 ≤ d) (hdK : d < K') :
    let Rm := (K' - d) / (K' - β * d)
    0 < Rm ∧ Rm ≤ 1 ∧ K' * (1 - Rm) / (1 - β * Rm) = d ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, K' * (1 - x) / (1 - β * x) = d → x = Rm := by
  intro Rm
  have hden : 0 < K' - β * d := by nlinarith
  have hRm : 0 < Rm := div_pos (by linarith) hden
  have hRm1 : Rm ≤ 1 := by rw [div_le_one hden]; nlinarith
  have hroot : K' * (1 - Rm) / (1 - β * Rm) = d := by
    have hden' := hden.ne'
    have hden'' : K' - d * β ≠ 0 := by rw [mul_comm]; exact hden'
    have h1 : 1 - β * Rm = K' * (1 - β) / (K' - β * d) := by
      simp only [Rm]; field_simp; ring
    have h2 : 1 - Rm = d * (1 - β) / (K' - β * d) := by
      simp only [Rm]; field_simp; ring
    rw [h1, h2]
    have : 1 - β ≠ 0 := by linarith
    field_simp
  refine ⟨hRm, hRm1, hroot, fun x hx hxd => ?_⟩
  have hanti := (exercise_27_4_c_sup hβ0 hβ1 hK).1
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hanti hx ⟨hRm.le, hRm1⟩ h
    simp only at this; linarith
  · have := hanti ⟨hRm.le, hRm1⟩ hx h
    simp only at this; linarith

/-- LS, Exercise 27.4(c), the economist's claim: a larger deficit (with `g` unchanged) lowers the
return on money, i.e. raises inflation, because seigniorage is strictly decreasing in `R_m`. -/
theorem exercise_27_4_c_inflation {β K' d1 d2 x1 x2 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hK : 0 < K') (hd : d1 < d2) (hx1 : x1 ∈ Set.Icc (0 : ℝ) 1) (hx2 : x2 ∈ Set.Icc (0 : ℝ) 1)
    (h1 : K' * (1 - x1) / (1 - β * x1) = d1) (h2 : K' * (1 - x2) / (1 - β * x2) = d2) :
    x2 < x1 := by
  by_contra h
  push Not at h
  have := (exercise_27_4_c_sup hβ0 hβ1 hK).1.antitoneOn hx1 hx2 h
  linarith

/-- LS, Exercise 27.4(d): with `d = 0`, `R_m = 1` and real balances `K'/(1 − β)`, so
`p = M(1 − β)/K'`; doubling-type increases `M' = (1 + μ)M` (with the deficit kept at zero by the
announced tax cut) raise the price level by the factor `1 + μ`. -/
theorem exercise_27_4_d (β K' M μ : ℝ) :
    K' * (1 - 1) / (1 - β * 1) = 0 ∧
      (1 + μ) * M / (K' / (1 - β)) = (1 + μ) * (M / (K' / (1 - β))) := by
  refine ⟨by ring, by ring⟩

/-- LS, Exercise 27.4(e): the price equation `(M_{t+1}/p_t)(1 − βp_t/p_{t+1}) = K'` is linear in
`q_t = 1/p_t`: `q_t = K'/M_{t+1} + βq_{t+1}`. If the money supply (held at the end of `t`) is
`M` up to `T` and `M' = (1 + μ)M`, `μ > 0`, from `T + 1` on (announced at `0`, `T ≥ 1`), the
bounded solution has `p_t = (1 + μ)p` for `t ≥ T` (`p = M(1 − β)/K'`), inflation between `T − 1`
and `T` equal to `1 + μ(1 − β) < 1 + μ`, and `p_0 > p`: prices rise at the announcement. -/
theorem exercise_27_4_e {β K' M μ B : ℝ} {T : ℕ} {Ms q : ℕ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hK : 0 < K') (hM : 0 < M) (hμ : 0 < μ) (hT : 1 ≤ T)
    (hMs : ∀ s, Ms s = if s ≤ T then M else (1 + μ) * M) (hqB : ∀ t, |q t| ≤ B)
    (hq : ∀ t, q t = K' / Ms (t + 1) + β * q (t + 1)) :
    (∀ t, T ≤ t → q t = K' / ((1 + μ) * M * (1 - β))) ∧
      q (T - 1) / q T = 1 + μ * (1 - β) ∧ 1 + μ * (1 - β) < 1 + μ ∧
      q 0 < K' / (M * (1 - β)) := by
  have hMpos : ∀ s, 0 < Ms s := fun s => by rw [hMs]; split_ifs <;> positivity
  have hMge : ∀ s, M ≤ Ms s := fun s => by
    rw [hMs]; split_ifs <;> nlinarith
  have ha : ∀ t, |K' / Ms (t + 1)| ≤ K' / M := fun t => by
    rw [abs_of_pos (div_pos hK (hMpos _))]
    exact div_le_div_of_nonneg_left hK.le hM (hMge _)
  have hfw := ir_forward_unique hβ0.le hβ1 hqB ha hq
  have h1b : (0 : ℝ) < 1 - β := by linarith
  have hlate : ∀ t, T ≤ t → q t = K' / ((1 + μ) * M * (1 - β)) := by
    intro t ht
    rw [hfw t]
    have e : ∀ j, K' / Ms (t + j + 1) = K' / ((1 + μ) * M) := fun j => by
      rw [hMs]
      split_ifs with hc
      · omega
      · rfl
    simp_rw [e]
    rw [ir_tsum_const hβ0.le hβ1]
    field_simp
  refine ⟨hlate, ?_, by nlinarith, ?_⟩
  · have e1 := hq (T - 1)
    rw [show T - 1 + 1 = T by omega, hMs] at e1
    simp only [le_refl, ↓reduceIte] at e1
    rw [e1, hlate T le_rfl]
    have : 0 < 1 + μ := by linarith
    field_simp
    ring
  · rw [hfw 0]
    have hs1 : Summable fun j : ℕ => β ^ j * (K' / Ms (0 + j + 1)) := by
      refine ((summable_geometric_of_lt_one hβ0.le hβ1).mul_right (K' / M)).of_nonneg_of_le
        (fun j => mul_nonneg (pow_nonneg hβ0.le j) (div_pos hK (hMpos _)).le) (fun j => ?_)
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hK.le hM (hMge _))
        (pow_nonneg hβ0.le j)
    have hlt : ∑' j : ℕ, β ^ j * (K' / Ms (0 + j + 1)) < ∑' j : ℕ, β ^ j * (K' / M) := by
      refine Summable.tsum_lt_tsum (i := T) (fun j => mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hK.le hM (hMge _)) (pow_nonneg hβ0.le j)) ?_ hs1
        ((summable_geometric_of_lt_one hβ0.le hβ1).mul_right _)
      refine mul_lt_mul_of_pos_left ?_ (pow_pos hβ0 T)
      rw [hMs]
      split_ifs with hc
      · omega
      exact div_lt_div_of_pos_left hK hM (by nlinarith)
    rw [ir_tsum_const hβ0.le hβ1] at hlt
    rw [div_div] at hlt
    simpa [mul_comm] using hlt

/-! ### Exercise 27.5 -/

/-- LS, Exercise 27.5, p. 1167. An open market sale at `t = 0` raises `B`; with seigniorage
`s(R_m) = f(R_m)(1 − R_m)` the stationary return `R_m(B)` solves
`s(R_m(B)) = D_0 + B(R − 1)/R` and `M_0/p_0 = V(B) = f(R_m(B)) + B/R − K`. At a root on the good
side (`s'(R_m) < 0`), with `f > 0` and `R_m < R`, `V'(B) = f'R_m' + 1/R` with
`R_m' = ((R − 1)/R)/s'`, and the sale raises the price level (`V' < 0`) iff
`f'(R − R_m) > f`, i.e. iff the elasticity of money demand with respect to `R_m` exceeds
`R_m/(R − R_m) = 1/i`. (The exercise asks about the "income elasticity"; with consumption fixed
the relevant elasticity is the interest elasticity of its title.) -/
theorem exercise_27_5 {R D0 K B f' Rm' : ℝ} {f Rmf : ℝ → ℝ} (hR : 1 < R)
    (hRm : HasDerivAt Rmf Rm' B) (hf : HasDerivAt f f' (Rmf B))
    (hid : ∀ B', f (Rmf B') * (1 - Rmf B') = D0 + B' * (R - 1) / R)
    (hgood : f' * (1 - Rmf B) - f (Rmf B) < 0) (hfpos : 0 < f (Rmf B)) (hRm0 : 0 < Rmf B)
    (hRmR : Rmf B < R) :
    Rm' = (R - 1) / R / (f' * (1 - Rmf B) - f (Rmf B)) ∧
      HasDerivAt (fun B' => f (Rmf B') + B' / R - K) (f' * Rm' + 1 / R) B ∧
      (f' * Rm' + 1 / R < 0 ↔ f (Rmf B) < f' * (R - Rmf B)) ∧
      (f (Rmf B) < f' * (R - Rmf B) ↔ Rmf B / (R - Rmf B) < f' * Rmf B / f (Rmf B)) := by
  have hR0 : (0 : ℝ) < R := by linarith
  have hne := hgood.ne
  have hR0' := hR0.ne'
  have hs : HasDerivAt (fun B' => f (Rmf B') * (1 - Rmf B'))
      ((f' * Rm') * (1 - Rmf B) + f (Rmf B) * (-Rm')) B := by
    have := HasDerivAt.mul (c := fun B' => f (Rmf B')) (d := fun B' => 1 - Rmf B')
      (hf.comp B hRm) (hRm.const_sub 1)
    convert this using 1
  have hD : HasDerivAt (fun B' => D0 + B' * (R - 1) / R) ((R - 1) / R) B := by
    have := (((hasDerivAt_id B).mul_const (R - 1)).div_const R).const_add D0
    convert this using 1 <;> simp
  have hfun : (fun B' => f (Rmf B') * (1 - Rmf B')) = fun B' => D0 + B' * (R - 1) / R :=
    funext hid
  rw [hfun] at hs
  have huniq := hs.unique hD
  have hs' : (f' * (1 - Rmf B) - f (Rmf B)) * Rm' = (R - 1) / R := by
    rw [← huniq]; ring
  have hRm'v : Rm' = (R - 1) / R / (f' * (1 - Rmf B) - f (Rmf B)) := by
    rw [← hs']; field_simp
  refine ⟨hRm'v, ?_, ?_, ?_⟩
  · have := ((hf.comp B hRm).add ((hasDerivAt_id B).div_const R)).sub_const K
    simpa using this
  · rw [hRm'v]
    have hneg := hgood
    constructor
    · intro h
      have e : f' * ((R - 1) / R / (f' * (1 - Rmf B) - f (Rmf B))) + 1 / R =
          (f' * (R - 1) + (f' * (1 - Rmf B) - f (Rmf B))) / (R * (f' * (1 - Rmf B) -
            f (Rmf B))) := by
        field_simp
      rw [e, div_neg_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · nlinarith
      · exfalso
        have := mul_neg_of_pos_of_neg hR0 hneg
        linarith
    · intro h
      have e : f' * ((R - 1) / R / (f' * (1 - Rmf B) - f (Rmf B))) + 1 / R =
          (f' * (R - 1) + (f' * (1 - Rmf B) - f (Rmf B))) / (R * (f' * (1 - Rmf B) -
            f (Rmf B))) := by
        field_simp
      rw [e]
      exact div_neg_of_pos_of_neg (by nlinarith) (mul_neg_of_pos_of_neg hR0 hneg)
  · have h1 : 0 < R - Rmf B := by linarith
    rw [div_lt_div_iff₀ h1 hfpos]
    constructor
    · intro h
      nlinarith [mul_lt_mul_of_pos_left h hRm0]
    · intro h
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_left hc hRm0.le]

/-! ### Exercise 27.6 -/

/-- LS, Exercise 27.6(a), p. 1168. Before dollarization the gross deficit is financed by
seigniorage `s = F(y − g, βR_m)(1 − R_m)`. If the U.S. pays a lump sum `C` at `t = 0`, used to
retire debt, the balanced budget after the switch needs the tax increase `τ' − τ = s − C(R − 1)/R`;
taxes are unchanged iff `C = sR/(R − 1) = ∑_{t ≥ 0} R⁻ᵗ s`, the present value of the lost
seigniorage. -/
theorem exercise_27_6_a {g τ τ' B C R s : ℝ} (hR : 1 < R)
    (hbefore : g - τ + B * (R - 1) / R = s) (hafter : g - τ' + (B - C) * (R - 1) / R = 0) :
    τ' - τ = s - C * (R - 1) / R ∧ (τ' = τ ↔ C = s * R / (R - 1)) ∧
      s * R / (R - 1) = ∑' t : ℕ, (1 / R) ^ t * s := by
  have hR0 : R ≠ 0 := by linarith
  have hR1 : R - 1 ≠ 0 := by linarith
  have e : τ' - τ = s - C * (R - 1) / R := by
    rw [← hbefore]; field_simp at hafter ⊢; linarith
  refine ⟨e, ?_, ?_⟩
  · constructor
    · intro h
      rw [h, sub_self] at e
      field_simp at e ⊢
      linarith
    · intro h
      rw [h] at e
      field_simp at e
      linarith
  · rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity)
      ((div_lt_one (by linarith)).2 hR)]
    field_simp

/-- LS, Exercise 27.6(b), p. 1168. Economist 1 (no compensation): the tax rises by the lost
seigniorage `s`. Economist 2: if the U.S. pays the present value `s*R/(R − 1)` of the seigniorage
`s* = F(y − g, βR_m*)(1 − R_m*)` it collects from country A, taxes rise by only `s − s*`, less
than `s` iff `R_m* < 1` (positive U.S. inflation); and on the good side of the Laffer curve
(seigniorage decreasing in `R_m`), `R_m < R_m*` makes `s − s* > 0`. -/
theorem exercise_27_6_b {R s F Rmstar : ℝ} (hR : 1 < R) (hF : 0 < F) {sf : ℝ → ℝ}
    {I : Set ℝ} {Rm : ℝ} (hgood : StrictAntiOn sf I) (hRm : Rm ∈ I) (hRms : Rmstar ∈ I)
    (hlt : Rm < Rmstar) (hs : s = sf Rm) (hss : sf Rmstar = F * (1 - Rmstar)) :
    s - F * (1 - Rmstar) * R / (R - 1) * (R - 1) / R = s - F * (1 - Rmstar) ∧
      (s - F * (1 - Rmstar) < s ↔ Rmstar < 1) ∧ 0 < s - F * (1 - Rmstar) := by
  have hR0 : R ≠ 0 := by linarith
  have hR1 : R - 1 ≠ 0 := by linarith
  refine ⟨by field_simp, ?_, ?_⟩
  · constructor
    · intro h
      have : 0 < F * (1 - Rmstar) := by linarith
      by_contra hc; push Not at hc
      nlinarith
    · intro h
      have : 0 < F * (1 - Rmstar) := mul_pos hF (by linarith)
      linarith
  · rw [hs, ← hss]
    have := hgood hRm hRms hlt
    linarith

/-! ### Exercise 27.7 -/

/-- LS, Exercise 27.7, p. 1169: under the currency board `M_t = eB*_t`, the budget
`g + B + B*_{t+1}e/(Rp_t) = τ + B/R + B*_t e/p_t + (M_{t+1} − M_t)/p_t` gives
`τ = g + B(R − 1)/R − (M_{t+1}/p_t)(1 − 1/R)`: revenue is the interest on reserves backing
the money stock. -/
theorem exercise_27_7_budget {g τ B R Bs0 Bs1 e p M0 M1 : ℝ} (hR : R ≠ 0) (hp : p ≠ 0)
    (hbc : g + B + Bs1 * e / (R * p) = τ + B / R + Bs0 * e / p + (M1 - M0) / p)
    (hb0 : M0 = e * Bs0) (hb1 : M1 = e * Bs1) :
    τ = g + B * (R - 1) / R - M1 / p * (1 - 1 / R) := by
  subst hb0 hb1
  field_simp at hbc ⊢
  linarith

/-- LS, Exercise 27.7(a): with zero foreign inflation, `R_m = 1` and real balances
`F(y − g, β)`; if money demand is strictly increasing in consumption, a permanent rise in `y`
(with `g` fixed and `R > 1`) permanently lowers the tax. -/
theorem exercise_27_7_a {g B R y1 y2 : ℝ} {Fc : ℝ → ℝ} (hR : 1 < R) (hF : StrictMono Fc)
    (hy : y1 < y2) :
    g + B * (R - 1) / R - Fc (y2 - g) * (1 - 1 / R) <
      g + B * (R - 1) / R - Fc (y1 - g) * (1 - 1 / R) := by
  have h1 : 0 < 1 - 1 / R := by
    have : 1 / R < 1 := (div_lt_one (by linarith)).2 hR
    linarith
  have := hF (show y1 - g < y2 - g by linarith)
  nlinarith

/-- LS, Exercise 27.7(b): with a fixed exchange rate and the law of one price `p_t = ep*_t`,
domestic inflation equals foreign inflation `π*`. -/
theorem exercise_27_7_b_inflation {e πs : ℝ} {p ps : ℕ → ℝ} (hlop : ∀ t, p t = e * ps t)
    (hps : ∀ t, ps (t + 1) = πs * ps t) (t : ℕ) : p (t + 1) = πs * p t := by
  rw [hlop, hlop, hps]; ring

/-- LS, Exercise 27.7(b): with foreign inflation `π*` the dollar bond costs `1/(Rπ*)` and the
budget gives `τ = g + B(R − 1)/R − (M_{t+1}/p_t)(1 − 1/(Rπ*))`, with real balances
`F(y − g, β/π*)`. -/
theorem exercise_27_7_b_tax {g τ B R πs Bs0 Bs1 e p M0 M1 : ℝ} (hR : R ≠ 0) (hπ : πs ≠ 0)
    (hp : p ≠ 0)
    (hbc : g + B + Bs1 * e / (R * πs * p) = τ + B / R + Bs0 * e / p + (M1 - M0) / p)
    (hb0 : M0 = e * Bs0) (hb1 : M1 = e * Bs1) :
    τ = g + B * (R - 1) / R - M1 / p * (1 - 1 / (R * πs)) := by
  subst hb0 hb1
  field_simp at hbc ⊢
  linarith

/-- LS, Exercise 27.7(b): the effect of foreign inflation on taxes combines a lower base
`F(y − g, β/π*)` and a higher rate `1 − 1/(Rπ*)`. If money demand is interest-inelastic
(`F` constant `m > 0`), higher foreign inflation lowers taxes. -/
theorem exercise_27_7_b_inelastic {g B R m π1 π2 : ℝ} (hR : 0 < R) (hm : 0 < m) (hπ1 : 0 < π1)
    (hπ : π1 < π2) :
    g + B * (R - 1) / R - m * (1 - 1 / (R * π2)) <
      g + B * (R - 1) / R - m * (1 - 1 / (R * π1)) := by
  have : 1 / (R * π2) < 1 / (R * π1) :=
    one_div_lt_one_div_of_lt (mul_pos hR hπ1) (mul_lt_mul_of_pos_left hπ hR)
  nlinarith

/-- LS, Exercise 27.7(c): a surprise permanent devaluation from `e` to `e'` at date `t`
revalues the reserves `B*_t`: with `M_t = eB*_t`, `M_{t+1} = e'B*_{t+1}` and the budget valued at
`e'`, the tax at `t` is `g + B(R − 1)/R − (M_{t+1}/p_t)(1 − 1/R) − (e'/e − 1)M_t/p_t`: a one-time
cut by the capital gain on reserves, with no change thereafter. -/
theorem exercise_27_7_c {g τ B R Bs0 Bs1 e e' p M0 M1 : ℝ} (hR : R ≠ 0) (hp : p ≠ 0)
    (he : e ≠ 0)
    (hbc : g + B + Bs1 * e' / (R * p) = τ + B / R + Bs0 * e' / p + (M1 - M0) / p)
    (hb0 : M0 = e * Bs0) (hb1 : M1 = e' * Bs1) :
    τ = g + B * (R - 1) / R - M1 / p * (1 - 1 / R) - (e' / e - 1) * (M0 / p) := by
  subst hb0 hb1
  field_simp at hbc ⊢
  linarith

/-! ### Exercise 27.8 -/

/-- LS, Exercise 27.8, p. 1170: for `u = [c^φℓ^{1−φ}]^{1−σ}/(1 − σ)` the marginal rate of
substitution is `u_c/u_ℓ = φℓ/((1 − φ)c)`. -/
theorem exercise_27_8_mrs {φ σ c l : ℝ} (hc : 0 < c) (hl : 0 < l) (hφ : φ < 1) :
    φ * (c ^ φ * l ^ (1 - φ)) ^ (-σ) * c ^ (φ - 1) * l ^ (1 - φ) /
        ((1 - φ) * (c ^ φ * l ^ (1 - φ)) ^ (-σ) * c ^ φ * l ^ (1 - φ - 1)) =
      φ * l / ((1 - φ) * c) := by
  rw [Real.rpow_sub_one hc.ne', Real.rpow_sub_one hl.ne']
  have : 0 < (c ^ φ * l ^ (1 - φ)) ^ (-σ) := by positivity
  have : 0 < c ^ φ := by positivity
  have : 0 < l ^ (1 - φ) := by positivity
  have : 1 - φ ≠ 0 := by linarith
  field_simp

/-- The left side of (27.2.16) for Exercise 27.8, with `ℓ = 1 − ψc/h`, `H_c = ψ/h`,
`H_m = −ψc/h²`. -/
noncomputable def exG (φ ψ c h ρ : ℝ) : ℝ :=
  (1 - ρ) * (φ * (1 - ψ * c / h) / ((1 - φ) * c) - ψ / h) - ψ * c / h ^ 2

/-- LS, Exercise 27.8(a): the money-demand condition is homogeneous of degree `−1` in `(c, h)`:
`G(γc, γh, ρ) = G(c, h, ρ)/γ`. So if `x` is the demand at consumption `c`, `γx` is the demand at
`γc` (same `ρ = R_m/R`): money demand grows with the economy. -/
theorem exercise_27_8_a {φ ψ c x ρ γ : ℝ} (hc : c ≠ 0) (hx : x ≠ 0) (hγ : γ ≠ 0)
    (hφ : 1 - φ ≠ 0) :
    exG φ ψ (γ * c) (γ * x) ρ = exG φ ψ c x ρ / γ ∧
      (exG φ ψ c x ρ = 0 → exG φ ψ (γ * c) (γ * x) ρ = 0) := by
  have e : exG φ ψ (γ * c) (γ * x) ρ = exG φ ψ c x ρ / γ := by
    unfold exG; field_simp
  exact ⟨e, fun h => by rw [e, h, zero_div]⟩

/-- The multiplier `λ = u_c − u_ℓH_c` of (27.2.13) for Exercise 27.8. -/
noncomputable def exLam (φ σ ψ c l h : ℝ) : ℝ :=
  φ * c ^ (φ * (1 - σ) - 1) * l ^ ((1 - φ) * (1 - σ)) -
    (1 - φ) * c ^ (φ * (1 - σ)) * l ^ ((1 - φ) * (1 - σ) - 1) * (ψ / h)

/-- LS, Exercise 27.8(b): with `ℓ` constant and `c`, `h` growing at the rate `γ`,
`λ(γc, ℓ, γh) = γ^{φ(1−σ)−1} λ(c, ℓ, h)`. -/
theorem exercise_27_8_b_lambda {φ σ ψ c l h γ : ℝ} (hc : 0 < c) (hh : 0 < h) (hγ : 0 < γ) :
    exLam φ σ ψ (γ * c) l (γ * h) = γ ^ (φ * (1 - σ) - 1) * exLam φ σ ψ c l h := by
  unfold exLam
  rw [Real.mul_rpow hγ.le hc.le, Real.mul_rpow hγ.le hc.le]
  have e : γ ^ (φ * (1 - σ)) = γ ^ (φ * (1 - σ) - 1) * γ := by
    rw [← Real.rpow_add_one hγ.ne']; ring_nf
  rw [e]
  field_simp

/-- LS, Exercise 27.8(b): by (27.2.14), `R = λ_t/(βλ_{t+1}) = γ^{1−φ(1−σ)}/β`, which depends
on the growth rate; it is strictly increasing in `γ` when `φ(1 − σ) < 1`. -/
theorem exercise_27_8_b {φ σ ψ c l h γ β : ℝ} (hc : 0 < c) (hh : 0 < h) (hγ : 0 < γ)
    (hβ : β ≠ 0) (hlam : exLam φ σ ψ c l h ≠ 0) :
    exLam φ σ ψ c l h / (β * exLam φ σ ψ (γ * c) l (γ * h)) = γ ^ (1 - φ * (1 - σ)) / β ∧
      (φ * (1 - σ) < 1 → ∀ γ1 γ2 : ℝ, 0 < γ1 → γ1 < γ2 →
        γ1 ^ (1 - φ * (1 - σ)) / β < γ2 ^ (1 - φ * (1 - σ)) / β ∨ β < 0) := by
  refine ⟨?_, fun he γ1 γ2 h1 h12 => ?_⟩
  · rw [exercise_27_8_b_lambda hc hh hγ]
    have e : γ ^ (1 - φ * (1 - σ)) = (γ ^ (φ * (1 - σ) - 1))⁻¹ := by
      rw [← Real.rpow_neg hγ.le]; ring_nf
    rw [e]
    have : 0 < γ ^ (φ * (1 - σ) - 1) := by positivity
    field_simp
  · rcases lt_or_gt_of_ne hβ with hb | hb
    · right; exact hb
    · left
      exact div_lt_div_of_pos_right (Real.rpow_lt_rpow h1.le h12 (by linarith)) hb

/-- LS, Exercise 27.8(c): with a constant price level `p`, real balances `h_t = M_{t+1}/p` grow
at `γ > 1`, so seigniorage `(M_{t+1} − M_t)/p = h_t − h_{t−1} = (γ − 1)h_{t−1} > 0`. -/
theorem exercise_27_8_c {γ p h0 h1 M1 M2 : ℝ} (hγ : 1 < γ) (hh0 : 0 < h0)
    (h1d : M1 / p = h0) (h2d : M2 / p = h1) (hgrow : h1 = γ * h0) :
    (M2 - M1) / p = (γ - 1) * h0 ∧ 0 < (M2 - M1) / p := by
  have e : (M2 - M1) / p = (γ - 1) * h0 := by
    rw [sub_div, h1d, h2d, hgrow]; ring
  exact ⟨e, by rw [e]; exact mul_pos (by linarith) hh0⟩

end LS.FiscalMonetaryInflation
