/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMPerturbationApplications.NKFull
import HMPerturbationApplications.NKFlex

/-!
# Problems of Chapter 4

HM, Problems 4.1–4.4, pp. 225–230: the analytic parts (first-order conditions, scaling and
stationary solutions). Simulations, impulse responses, second moments and multipliers are
computational and not formalised.

* Problem 4.1: `problem_4_1_investment_foc` (the investment condition (4.77d) with the
  investment-specific shock `x_t`), `problem_4_1_capital` (scaled accumulation with `x_t`),
  `problem_4_1_risk_premium` (the scaled bond Euler equation with the risk-premium shock `s_t`),
  `problem_4_1_ss_q` (`q = 1` at the stationary solution with `x = 1`).
* Problem 4.2: `problem_4_2_ces_homogeneous` (the CES index of private and public consumption is
  homogeneous of degree one, so it scales with `A_t`), `problem_4_2_ces_deriv`
  (`∂C/∂C_p = (C/C_p)^{1/ω}`), `problem_4_2_yk` (the stationary output–capital ratio).
* Problem 4.3: `problem_4_3_mpk`, `problem_4_3_mpl`, `problem_4_3_zero_profit` (the firms'
  first-order conditions: marginal products `αY/K`, `(1 − α)Y/(AL)·A` and zero profits),
  `problem_4_3_growth` (the growth factor of `A_t`, `a = 1 − δ_A + i₂`).
* Problem 4.4: `problem_4_4_zero_profit` (`F = (1 − mc)k^αL^{1−α}k_I^ξ` gives
  `y = mc·k^αL^{1−α}k_I^ξ`),
  `problem_4_4_kI` (stationary infrastructure capital `k_I = g_I/(a − 1 + δ_I)`).
* **Corrections**: Problems 4.2 and 4.3 print the budget constraints as `0 ≥ income − spending`
  (it must be `≤`); Problem 4.4 writes `k_{It}`, `ki_t` and `k_{Gt}` for the same stock.
-/

namespace HM.PerturbationApplications

/-- **Problem 4.1** (HM, p. 225): with the investment-specific shock, the investment terms of the
Lagrangian have the derivative of `eq_4_77d` with `x_t`, `x_{t+1}`; the first-order condition is
`Λ_t = q_tΛ_tx_t[1 − (κ/2)(g − a)² − κ(g − a)g] + κβq_{t+1}Λ_{t+1}x_{t+1}(g' − a)g'²`. -/
theorem problem_4_1_investment_foc {q Λ x q' Λ' x' β κ a Im I Ip : ℝ} (hI : 0 < I)
    (hIm : 0 < Im)
    (hfoc : q * Λ * x * (1 - κ / 2 * (I / Im - a) ^ 2 - κ * (I / Im - a) * (I / Im)) - Λ +
      κ * β * q' * Λ' * x' * (Ip / I - a) * (Ip / I) ^ 2 = 0) :
    HasDerivAt (fun J => q * Λ * (1 - κ / 2 * (J / Im - a) ^ 2) * x * J - Λ * J +
        β * q' * Λ' * (1 - κ / 2 * (Ip / J - a) ^ 2) * x' * Ip) 0 I ∧
      Λ = q * Λ * x * (1 - κ / 2 * (I / Im - a) ^ 2 - κ * (I / Im - a) * (I / Im)) +
        κ * β * q' * Λ' * x' * (Ip / I - a) * (Ip / I) ^ 2 := by
  refine ⟨hfoc ▸ eq_4_77d hI hIm, by linarith⟩

/-- **Problem 4.1** (HM, p. 225): `K_{t+1} = (1 − δ)K_t + (1 − (κ/2)(I_t/I_{t−1} − a)²)x_tI_t` in
scaled variables is `ak_{t+1} = (1 − δ)k_t + (1 − (κ/2)(ai_t/i_{t−1} − a)²)x_ti_t`. -/
theorem problem_4_1_capital {a Am i im k k' δ κ x : ℝ} (ha : 0 < a) (hAm : 0 < Am) (him : 0 < im)
    (h : a * (a * Am) * k' = (1 - δ) * (a * Am * k) +
      (1 - κ / 2 * (a * Am * i / (Am * im) - a) ^ 2) * x * (a * Am * i)) :
    a * k' = (1 - δ) * k + (1 - κ / 2 * (a * i / im - a) ^ 2) * x * i := by
  have e : a * Am * i / (Am * im) = a * i / im := by field_simp
  rw [e] at h
  have hA : 0 < a * Am := mul_pos ha hAm
  have : (a * Am) * (a * k' - ((1 - δ) * k + (1 - κ / 2 * (a * i / im - a) ^ 2) * x * i)) = 0 :=
    by
    linear_combination h
  have := (mul_eq_zero.mp this).resolve_left hA.ne'
  linarith

/-- **Problem 4.1** (HM, p. 225): the modified bond condition `Λ_t = βs_tΛ_{t+1}R_{t+1}/π_{t+1}`
becomes `λ_t = βs_ta^{−η}λ_{t+1}R_{t+1}/π_{t+1}` with `λ = A^ηΛ`, `A_{t+1} = aA_t` (realised
paths). -/
theorem problem_4_1_risk_premium {β s a A η Λ0 Λ1 R π : ℝ} (ha : 0 < a) (hA : 0 < A)
    (h : Λ0 = β * s * Λ1 * R / π) :
    A ^ η * Λ0 = β * s * a ^ (-η) * ((a * A) ^ η * Λ1) * R / π := by
  rw [h, Real.mul_rpow ha.le hA.le, Real.rpow_neg ha.le]
  have : 0 < a ^ η := Real.rpow_pos_of_pos ha η
  field_simp

/-- **Problem 4.1** (HM, p. 225): with `x = 1` at the stationary solution the shadow price of
capital is still `q = 1` (`nk_full_ss_q`). -/
theorem problem_4_1_ss_q {q κ β a η : ℝ}
    (h : 1 = q * 1 * (1 - κ / 2 * (a * 1 - a) ^ 2 - κ * (a * 1 - a) * (a * 1)) +
      κ * β * a ^ (-η) * q * 1 * (a * 1 - a) * (a * 1) ^ 2) : q = 1 := by
  simp only [mul_one, sub_self] at h
  linarith

/-- The CES index `C = [C_p^{(ω−1)/ω} + κG^{(ω−1)/ω}]^{ω/(ω−1)}` of Problem 4.2. -/
noncomputable def cesC (ω κ Cp G : ℝ) : ℝ :=
  (Cp ^ ((ω - 1) / ω) + κ * G ^ ((ω - 1) / ω)) ^ (ω / (ω - 1))

/-- **Problem 4.2**, part 3 (HM, p. 226): the CES index is homogeneous of degree one, so with
`C_p = Ac_p` and `G = Ag` it equals `A·C(c_p, g)` and the stationary system is in scaled
variables. -/
theorem problem_4_2_ces_homogeneous {ω κ A cp g : ℝ} (hω : 0 < ω) (hω1 : ω ≠ 1) (hA : 0 < A)
    (hcp : 0 < cp) (hg : 0 < g) (hκ : 0 ≤ κ) :
    cesC ω κ (A * cp) (A * g) = A * cesC ω κ cp g := by
  unfold cesC
  have h1 : ω - 1 ≠ 0 := sub_ne_zero.mpr hω1
  have hs : 0 < cp ^ ((ω - 1) / ω) + κ * g ^ ((ω - 1) / ω) := by positivity
  rw [Real.mul_rpow hA.le hcp.le, Real.mul_rpow hA.le hg.le,
    show A ^ ((ω - 1) / ω) * cp ^ ((ω - 1) / ω) + κ * (A ^ ((ω - 1) / ω) * g ^ ((ω - 1) / ω)) =
      A ^ ((ω - 1) / ω) * (cp ^ ((ω - 1) / ω) + κ * g ^ ((ω - 1) / ω)) by ring,
    Real.mul_rpow (Real.rpow_pos_of_pos hA _).le hs.le, ← Real.rpow_mul hA.le,
    show (ω - 1) / ω * (ω / (ω - 1)) = 1 by field_simp, Real.rpow_one]

/-- **Problem 4.2**, part 1 (HM, p. 226): the marginal contribution of private consumption,
`∂C/∂C_p = C^{1/ω}C_p^{−1/ω} = (C/C_p)^{1/ω}`. -/
theorem problem_4_2_ces_deriv {ω κ Cp G : ℝ} (hω : 1 < ω) (hcp : 0 < Cp) (hg : 0 < G)
    (hκ : 0 ≤ κ) :
    HasDerivAt (fun c => cesC ω κ c G)
      ((cesC ω κ Cp G / Cp) ^ (1 / ω)) Cp := by
  have hω0 : 0 < ω := by linarith
  have h1 : ω - 1 ≠ 0 := by linarith
  set S := Cp ^ ((ω - 1) / ω) + κ * G ^ ((ω - 1) / ω) with hS
  have hs : 0 < S := by positivity
  have hd : HasDerivAt (fun c => c ^ ((ω - 1) / ω) + κ * G ^ ((ω - 1) / ω))
      ((ω - 1) / ω * Cp ^ ((ω - 1) / ω - 1)) Cp :=
    (Real.hasDerivAt_rpow_const (Or.inl hcp.ne')).add_const _
  have := hd.rpow_const (p := ω / (ω - 1)) (Or.inl hs.ne')
  convert this using 1
  · rfl
  · unfold cesC
    rw [← hS, Real.div_rpow (Real.rpow_pos_of_pos hs _).le hcp.le, ← Real.rpow_mul hs.le,
      show ω / (ω - 1) * (1 / ω) = ω / (ω - 1) - 1 by field_simp; ring,
      show (ω - 1) / ω - 1 = -(1 / ω) by field_simp; ring, Real.rpow_neg hcp.le]
    field_simp

/-- **Problem 4.2**, part 4 (HM, p. 226): the stationary Euler equation
`1 = βa^{−η}(1 − δ + αy/k)` gives `y/k = (a^η − β(1 − δ))/(αβ)` (`eq_4_62d`). -/
theorem problem_4_2_yk {β a η δ α yk : ℝ} (hβ : 0 < β) (ha : 0 < a) (hα : 0 < α)
    (h : 1 = β * a ^ (-η) * (1 - δ + α * yk)) : yk = (a ^ η - β * (1 - δ)) / (α * β) :=
  eq_4_62d hβ ha hα h

/-- **Problem 4.3**, part 1 (HM, p. 227): the marginal product of capital of
`Y = ZK^α(AL)^{1−α}` is `αY/K` (`r = αY/K` for the sector-1 firm, `r = pαY/K` for sector 2). -/
theorem problem_4_3_mpk {Z α AL K : ℝ} (hK : 0 < K) :
    HasDerivAt (fun k => Z * k ^ α * AL ^ (1 - α)) (α * (Z * K ^ α * AL ^ (1 - α)) / K) K := by
  have := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).const_mul Z).mul_const
    (AL ^ (1 - α))
  convert this using 1
  rw [Real.rpow_sub_one hK.ne']
  field_simp

/-- **Problem 4.3**, part 1 (HM, p. 227): the marginal product of labour of `Y = ZK^α(AL)^{1−α}`
is `(1 − α)Y/L` (`wA = (1 − α)Y/L`). -/
theorem problem_4_3_mpl {Z α A K L : ℝ} (hA : 0 < A) (hL : 0 < L) :
    HasDerivAt (fun l => Z * K ^ α * (A * l) ^ (1 - α))
      ((1 - α) * (Z * K ^ α * (A * L) ^ (1 - α)) / L) L := by
  have hd : HasDerivAt (fun l : ℝ => A * l) A L := by
    simpa using (hasDerivAt_id L).const_mul A
  have := (hd.rpow_const (p := 1 - α) (Or.inl (mul_pos hA hL).ne')).const_mul (Z * K ^ α)
  convert this using 1
  rw [Real.rpow_sub_one (mul_pos hA hL).ne']
  field_simp

/-- **Problem 4.3**, part 1 (HM, p. 227): with factor prices equal to marginal products the
firms make zero profits: `Y − (1 − α)Y − αY = 0` (constant returns). -/
theorem problem_4_3_zero_profit {α Y K L : ℝ} (hK : K ≠ 0) (hL : L ≠ 0) :
    Y - (1 - α) * Y / L * L - α * Y / K * K = 0 := by
  field_simp; ring

/-- **Problem 4.3**, parts 3–5 (HM, p. 228): `A_{t+1} = (1 − δ_A)A_t + I_{2t}` gives the growth
factor `A_{t+1}/A_t = 1 − δ_A + i_{2t}`, `i₂ = I₂/A`; at the stationary solution
`i₂ = a − 1 + δ_A`. -/
theorem problem_4_3_growth {δA A A' I2 a : ℝ} (hA : 0 < A) (h : A' = (1 - δA) * A + I2)
    (ha : A' = a * A) : A' / A = 1 - δA + I2 / A ∧ I2 / A = a - 1 + δA := by
  constructor
  · rw [h]; field_simp
  · rw [h] at ha
    field_simp
    linarith

/-- **Problem 4.4**, part 1 (HM, p. 229): with infrastructure capital in production, zero profits
require `F = (1 − mc)k^αL^{1−α}k_I^ξ`, and then `ỹ = k^αL^{1−α}k_I^ξ − F = mc·k^αL^{1−α}k_I^ξ`. -/
theorem problem_4_4_zero_profit {mc kLkI F y : ℝ} (hF : F = (1 - mc) * kLkI)
    (hy : y = kLkI - F) : y = mc * kLkI :=
  eq_4_62ab hF hy

/-- **Problem 4.4**, part 1 (HM, p. 229): the stationary (P.4.4.1), `ak_I = (1 − δ_I)k_I + g_I`,
gives `k_I = g_I/(a − 1 + δ_I)`. -/
theorem problem_4_4_kI {a δI kI gI : ℝ} (hd : 0 < a - 1 + δI) (h : a * kI = (1 - δI) * kI + gI) :
    kI = gI / (a - 1 + δI) := by
  rw [eq_div_iff hd.ne']
  linarith

end HM.PerturbationApplications
