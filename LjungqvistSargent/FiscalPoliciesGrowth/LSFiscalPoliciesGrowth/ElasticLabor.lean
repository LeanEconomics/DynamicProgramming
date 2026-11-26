/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFiscalPoliciesGrowth.Equilibrium
import LSFiscalPoliciesGrowth.Firm

/-!
# Elastic labour supply (LS §11.12, pp. 430–436)

* The two Euler equations: (11.12.1) from the no-arbitrage condition and
  `µq_t = βᵗU_{1t}/(1 + τ_{ct})`
  (`eq_11_12_1`), (11.12.2) from (11.5.5) with `n_t < 1` and `w_t = F_{nt}` (`eq_11_12_2`).
* The linearisation (11.12.3)–(11.12.4) reduces to a second-order equation in `k` of the form
  (11.10.2) (`elastic_reduce`).
* Steady state (§11.12.1): (11.12.5) (`eq_11_12_5`), (11.12.8) (`eq_11_12_8`), (11.12.9) with
  `F_k(k, n) = f'(k/n)` (`eq_11_12_9`); the capital–labour ratio is unique for strictly
  decreasing `f'` and does not involve `τ_c`, `τ_n` (`elastic_ratio_unique`); the wedges
  `1 − τ̌_c = (1 − τ_n)/(1 + τ_c)` and `1 + τ̌_k = 1/(1 − τ_k)` (`elastic_wedges`).
* Hansen–Rogerson preferences `U = ln c + B(1 − n)` (§11.12.2): (11.12.11) (`eq_11_12_11`); the
  recursive solution of (11.12.12)–(11.12.14) (`hr_solution`, `hr_solution_unique`);
  comparative statics: a rise in `g` leaves `k̃` and `c` unchanged and raises `n` and `k`
  ("grows the economy", `hr_g_grows`); a rise in `τ_n` leaves `k̃` unchanged and lowers `c`,
  `n` and `k` ("shrinks the economy", `hr_tau_n_shrinks`).
* The dynamic system (11.12.15) (`eq_11_12_15a`, `eq_11_12_15c`).
-/

namespace LS.FiscalPoliciesGrowth

/-- **(11.12.1)** (LS, p. 430): with `µq_t = βᵗU_{1t}/(1 + τ_{ct})` and the no-arbitrage condition
(11.5.2) with `η = F_k`,
`U_{1t}/(1 + τ_{ct}) = βU_{1,t+1}/(1 + τ_{c,t+1})[(1 − τ_{k,t+1})(F_{k,t+1} − δ) + 1]`. -/
theorem eq_11_12_1 {β μ δ qt qt1 U1t U1t1 τct τct1 τkt1 Fk1 : ℝ} (t : ℕ) (hβ : 0 < β)
    (hq : μ * qt = β ^ t * U1t / (1 + τct))
    (hq1 : μ * qt1 = β ^ (t + 1) * U1t1 / (1 + τct1))
    (hna : qt = ((1 - τkt1) * (Fk1 - δ) + 1) * qt1) :
    U1t / (1 + τct) = β * (U1t1 / (1 + τct1)) * ((1 - τkt1) * (Fk1 - δ) + 1) := by
  have hb : β ^ t ≠ 0 := pow_ne_zero t hβ.ne'
  have h : μ * qt = μ * (((1 - τkt1) * (Fk1 - δ) + 1) * qt1) := by rw [hna]
  rw [hq, show μ * (((1 - τkt1) * (Fk1 - δ) + 1) * qt1) =
    ((1 - τkt1) * (Fk1 - δ) + 1) * (μ * qt1) by ring, hq1, pow_succ] at h
  have : β ^ t * (U1t / (1 + τct) - β * (U1t1 / (1 + τct1)) * ((1 - τkt1) * (Fk1 - δ) + 1))
      = 0 := by
    rw [mul_sub, mul_div_assoc', h]
    ring
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hb
  · linarith

/-- **(11.12.2)** (LS, p. 430): (11.5.5a) and (11.5.5b) with equality (`n_t < 1`) and
`w_t = F_{nt}` give `U_{2t} = (1 − τ_{nt})/(1 + τ_{ct})·F_{nt}U_{1t}`, i.e.
`U_{2t}/U_{1t} = (1 − τ_{nt})/(1 + τ_{ct})·F_{nt}` (here `βt` stands for `βᵗ ≠ 0`). -/
theorem eq_11_12_2 {βt μ q τc τn U1 U2 Fn : ℝ} (hτ : 1 + τc ≠ 0) (hβt : βt ≠ 0)
    (h5a : βt * U1 = μ * q * (1 + τc)) (h5b : βt * U2 = μ * q * Fn * (1 - τn)) :
    U2 = (1 - τn) / (1 + τc) * Fn * U1 := by
  have h : βt * (U2 * (1 + τc) - U1 * Fn * (1 - τn)) = 0 := by
    linear_combination (1 + τc) * h5b - Fn * (1 - τn) * h5a
  rcases mul_eq_zero.mp h with h0 | h0
  · exact absurd h0 hβt
  · field_simp
    linarith

/-- **(11.12.3)–(11.12.4)** (LS, p. 430): solving the linearised labour condition (11.12.4) for
`n_t − n` (with `G_n ≠ 0`) at `t` and `t + 1` and substituting into (11.12.3) gives a
second-order equation in capital of the form (11.10.2), with the coefficients displayed. -/
theorem elastic_reduce {Hk Hk1 Hk2 Hn Hn1 Hz Hz1 Gk Gk1 Gn Gz dk0 dk1 dk2 dn0 dn1 dz0 dz1 : ℝ}
    (hGn : Gn ≠ 0)
    (h3 : Hk * dk0 + Hk1 * dk1 + Hn1 * dn1 + Hk2 * dk2 + Hn * dn0 + Hz * dz0 + Hz1 * dz1 = 0)
    (h4 : Gk * dk0 + Gn * dn0 + Gk1 * dk1 + Gz * dz0 = 0)
    (h4' : Gk * dk1 + Gn * dn1 + Gk1 * dk2 + Gz * dz1 = 0) :
    (Hk2 - Hn1 * Gk1 / Gn) * dk2 + (Hk1 - Hn1 * Gk / Gn - Hn * Gk1 / Gn) * dk1
      + (Hk - Hn * Gk / Gn) * dk0 = -(Hz - Hn * Gz / Gn) * dz0 - (Hz1 - Hn1 * Gz / Gn) * dz1 := by
  have e0 : dn0 = -(Gk * dk0 + Gk1 * dk1 + Gz * dz0) / Gn := by
    field_simp
    linarith
  have e1 : dn1 = -(Gk * dk1 + Gk1 * dk2 + Gz * dz1) / Gn := by
    field_simp
    linarith
  rw [e0, e1] at h3
  field_simp at h3 ⊢
  linarith

/-- **(11.12.5)** (LS, p. 431): at a steady state with `U₁ ≠ 0`, (11.12.1) is
`1 = β[1 + (1 − τ_k)(F_k(k, n) − δ)]`. -/
theorem eq_11_12_5 {β δ τc τk U1 Fk : ℝ} (hU : U1 / (1 + τc) ≠ 0)
    (h : U1 / (1 + τc) = β * (U1 / (1 + τc)) * ((1 - τk) * (Fk - δ) + 1)) :
    1 = β * (1 + (1 - τk) * (Fk - δ)) := by
  have : U1 / (1 + τc) * (1 - β * (1 + (1 - τk) * (Fk - δ))) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hU
  · linarith

/-- **(11.12.8)** (LS, p. 431): with `F(k, n) = nf(k̃)`, `k̃ = k/n`, `n > 0`, the steady-state
feasibility condition (11.12.7) `c + g + δk = F(k, n)` is `(c + g)/n = f(k̃) − δk̃`. -/
theorem eq_11_12_8 {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {c g δ k n : ℝ} (hn : 0 < n) :
    c + g + δ * k = F (k, n) ↔ (c + g) / n = F (k / n, 1) - δ * (k / n) := by
  rw [firm_intensive_form hF hn]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    field_simp at h
    linarith

/-- **(11.12.9)** (LS, p. 431): since `F_k(k, n) = f'(k̃)`, (11.12.5) with `β = 1/(1 + ρ)` is
`δ + ρ/(1 − τ_k) = f'(k̃)`. -/
theorem eq_11_12_9 {ρ δ τk fk : ℝ} (hρ : -1 < ρ) (hτ : τk ≠ 1) :
    1 = 1 / (1 + ρ) * (1 + (1 - τk) * (fk - δ)) ↔ δ + ρ / (1 - τk) = fk := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  have h2 : 1 - τk ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ)
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [← h]
    field_simp
    ring

/-- LS, p. 431: (11.12.9) determines the capital–labour ratio uniquely when `f'` is strictly
decreasing; the condition involves neither `τ_c` nor `τ_n`. -/
theorem elastic_ratio_unique {ρ δ τk x y : ℝ} {f' : ℝ → ℝ} (hf : StrictAnti f')
    (hx : δ + ρ / (1 - τk) = f' x) (hy : δ + ρ / (1 - τk) = f' y) : x = y :=
  hf.injective (hx.symm.trans hy)

/-- LS, p. 431: the wedges `τ̌_c = (τ_n + τ_c)/(1 + τ_c)` and `τ̌_k = τ_k/(1 − τ_k)` satisfy
`(1 − τ_n)/(1 + τ_c) = 1 − τ̌_c` and `1/(1 − τ_k) = 1 + τ̌_k`. -/
theorem elastic_wedges {τc τn τk : ℝ} (hc : 1 + τc ≠ 0) (hk : 1 - τk ≠ 0) :
    (1 - τn) / (1 + τc) = 1 - (τn + τc) / (1 + τc) ∧ 1 / (1 - τk) = 1 + τk / (1 - τk) := by
  constructor <;> field_simp <;> ring

/-- **(11.12.11)** (LS, p. 432): with `U(c, 1 − n) = ln c + B(1 − n)`, `U₁ = 1/c`, `U₂ = B`,
so (11.12.6) with `F_n = f(k̃) − k̃f'(k̃)` reads `Bc = (1 − τ_n)/(1 + τ_c)[f(k̃) − k̃f'(k̃)]`. -/
theorem eq_11_12_11 {B c τc τn w : ℝ} :
    B / (1 / c) = (1 - τn) / (1 + τc) * w ↔ B * c = (1 - τn) / (1 + τc) * w := by
  rw [div_div_eq_mul_div, div_one]

/-- The recursive steady state of (11.12.12)–(11.12.14) given `k̃` (LS, p. 432):
`c = (1 − τ_n)w̃/((1 + τ_c)B)` with `w̃ = f(k̃) − k̃f'(k̃)`, `n = (c + g)/(f(k̃) − δk̃)`,
`k = nk̃`. -/
noncomputable def hrCons (B τc τn w : ℝ) : ℝ := (1 - τn) / (1 + τc) * w / B

/-- Hours in the Hansen–Rogerson steady state. -/
noncomputable def hrHours (B τc τn w g y : ℝ) : ℝ := (hrCons B τc τn w + g) / y

/-- **(11.12.12)–(11.12.14)** (LS, p. 432): with `B ≠ 0` and `y = f(k̃) − δk̃ ≠ 0`, the recursive
values satisfy (11.12.13) and (11.12.14). -/
theorem hr_solution {B τc τn w g y kt : ℝ} (hB : B ≠ 0) (hy : y ≠ 0) :
    B * hrCons B τc τn w = (1 - τn) / (1 + τc) * w ∧
      hrCons B τc τn w = hrHours B τc τn w g y * y - g ∧
      hrHours B τc τn w g y * kt = (hrCons B τc τn w + g) / y * kt := by
  refine ⟨?_, ?_, rfl⟩
  · unfold hrCons
    field_simp
  · unfold hrHours
    field_simp
    ring

/-- LS, p. 432: (11.12.13)–(11.12.14) determine `c` and `n` uniquely (given `k̃`). -/
theorem hr_solution_unique {B τc τn w g y c n : ℝ} (hB : B ≠ 0) (hy : y ≠ 0)
    (h13 : B * c = (1 - τn) / (1 + τc) * w) (h14 : c = n * y - g) :
    c = hrCons B τc τn w ∧ n = hrHours B τc τn w g y := by
  have hc : c = hrCons B τc τn w := by
    unfold hrCons
    rw [eq_div_iff hB, mul_comm]
    exact h13
  refine ⟨hc, ?_⟩
  unfold hrHours
  rw [← hc]
  field_simp
  linarith

/-- LS, pp. 432–433, **"g grows the economy"**: a rise in `g` (financed by lump-sum taxes)
leaves `c` unchanged and, for `y = f(k̃) − δk̃ > 0` and `k̃ > 0`, strictly raises
hours `n` and capital `k = nk̃`. -/
theorem hr_g_grows {B τc τn w y kt g g' : ℝ} (hy : 0 < y) (hkt : 0 < kt) (hg : g < g') :
    hrCons B τc τn w = hrCons B τc τn w ∧
      hrHours B τc τn w g y < hrHours B τc τn w g' y ∧
      hrHours B τc τn w g y * kt < hrHours B τc τn w g' y * kt := by
  have h : hrHours B τc τn w g y < hrHours B τc τn w g' y := by
    unfold hrHours
    exact div_lt_div_of_pos_right (by linarith) hy
  exact ⟨rfl, h, mul_lt_mul_of_pos_right h hkt⟩

/-- LS, pp. 433, **"τ_n shrinks the economy"**: with `B > 0`, `1 + τ_c > 0`, `w̃ > 0`, `y > 0`,
`k̃ > 0`, a rise in `τ_n` strictly lowers consumption, hours and capital (`k̃` is unchanged, being
determined by (11.12.12) alone). -/
theorem hr_tau_n_shrinks {B τc τn τn' w g y kt : ℝ} (hB : 0 < B) (hτc : 0 < 1 + τc)
    (hw : 0 < w) (hy : 0 < y) (hkt : 0 < kt) (hτ : τn < τn') :
    hrCons B τc τn' w < hrCons B τc τn w ∧
      hrHours B τc τn' w g y < hrHours B τc τn w g y ∧
      hrHours B τc τn' w g y * kt < hrHours B τc τn w g y * kt := by
  have hc : hrCons B τc τn' w < hrCons B τc τn w := by
    unfold hrCons
    apply div_lt_div_of_pos_right _ hB
    apply mul_lt_mul_of_pos_right _ hw
    exact div_lt_div_of_pos_right (by linarith) hτc
  have hn : hrHours B τc τn' w g y < hrHours B τc τn w g y := by
    unfold hrHours
    exact div_lt_div_of_pos_right (by linarith) hy
  exact ⟨hc, hn, mul_lt_mul_of_pos_right hn hkt⟩

/-- **(11.12.15a)** (LS, p. 435): with `U₁ = 1/c`, (11.12.1) is `c_{t+1} = βR̄_{t+1}c_t`, where
`R̄_{t+1} = (1 + τ_{ct})/(1 + τ_{c,t+1})[1 + (1 − τ_{k,t+1})(F_{k,t+1} − δ)]` (11.12.15b). -/
theorem eq_11_12_15a {β δ ct ct1 τct τct1 τkt1 Fk1 : ℝ} (hc : 0 < ct) (hc1 : 0 < ct1)
    (hτ0 : 1 + τct ≠ 0) (hτ1 : 1 + τct1 ≠ 0)
    (h : (1 / ct) / (1 + τct) = β * ((1 / ct1) / (1 + τct1)) * ((1 - τkt1) * (Fk1 - δ) + 1)) :
    ct1 = β * ((1 + τct) / (1 + τct1) * (1 + (1 - τkt1) * (Fk1 - δ))) * ct := by
  field_simp at h ⊢
  linarith

/-- **(11.12.15c)** (LS, p. 435): with `U = ln c + B(1 − n)`, (11.12.2) is
`Bc_t = (1 − τ_{nt})/(1 + τ_{ct})F_n(k_t, n_t)`. -/
theorem eq_11_12_15c {B ct τct τnt Fn : ℝ}
    (h : B / (1 / ct) = (1 - τnt) / (1 + τct) * Fn) : B * ct = (1 - τnt) / (1 + τct) * Fn :=
  eq_11_12_11.mp h

end LS.FiscalPoliciesGrowth
