/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMSimulationMethods.GSS

/-!
# The limited participation model of money

HM, §6.3.4, pp. 349–360: a cash-in-advance economy with capital in which firms borrow their wage
bill from a bank that receives the monetary injection after households have chosen their
deposits (Christiano, Eichenbaum and Evans, 1997).

* Bank and producer: bank profit (6.32) (`eq_6_32`); the producer's marginal products, first-order
  conditions (6.36a)–(6.36b) in scaled form and zero profit under constant returns (`eq_6_36`,
  `lp_output_partials`).
* Household: (6.42a) (`eq_6_42a`), the labour supply (6.42b) (`eq_6_42b`), the scaling of the
  three Euler equations (6.42c)–(6.42e) (`eq_6_42cde`) and of the complementarity condition
  (6.42f) (`eq_6_42f`).
* The wage bill (6.43) (`eq_6_43`), the cash-in-advance constraint (6.44a)–(6.44c) (`eq_6_44`),
  and the reduction of the budget constraint to the resource constraint (6.45) (`eq_6_45`).
* The stationary equilibrium (6.46a)–(6.46e) (`eq_6_46a`, …, `eq_6_46e`); the constraint binds iff
  `μ > βa^{1−η}` (`lp_cia_binds_iff`); `y/L` depends on `y/k` only (`lp_yL_of_yk`); steady-state
  hours are strictly decreasing in money growth: money is not superneutral
  (`lp_not_superneutral`).
* The solution procedure on pp. 356–357: hours from the wage bill (`lp_hours_from_wagebill`) and
  the case split for consumption, which yields the unique pair `(c, ξ)` satisfying (6.42a),
  (6.44a)–(6.44b) and complementarity (`lp_cia_solution`); the variable count `13 = 3 + 10`
  (`lp_count`).
-/

namespace HM.SimulationMethods

/-! ### Bank and producer -/

/-- **HM, (6.32)**, p. 351: bank profit
`q(B + M' − M)/P − qB/P = q(M' − M)/P`. -/
theorem eq_6_32 (q B M M' P : ℝ) : q * (B + M' - M) / P - q * B / P = q * ((M' - M) / P) := by
  ring

/-- HM, (6.33), p. 351: the partial derivatives of `Y = ZK^α(AL)^{1−α}` are
`∂Y/∂L = (1 − α)Y/L` and `∂Y/∂K = αY/K` (`K, L, A > 0`). -/
theorem lp_output_partials {α Z A K L : ℝ} (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) :
    HasDerivAt (fun l => Z * K ^ α * (A * l) ^ (1 - α))
      ((1 - α) * (Z * K ^ α * (A * L) ^ (1 - α)) / L) L ∧
    HasDerivAt (fun k => Z * k ^ α * (A * L) ^ (1 - α))
      (α * (Z * K ^ α * (A * L) ^ (1 - α)) / K) K := by
  have hAL : 0 < A * L := mul_pos hA hL
  constructor
  · have h1 : HasDerivAt (fun l => A * l) A L := by simpa using (hasDerivAt_id L).const_mul A
    have h := (h1.rpow_const (p := 1 - α) (Or.inl hAL.ne')).const_mul (Z * K ^ α)
    convert h using 1
    rw [show 1 - α - 1 = -α by ring, Real.rpow_neg hAL.le,
      show (1 - α) = -α + 1 by ring, Real.rpow_add_one hAL.ne']
    field_simp
    rw [show (-α + 1) * Z * (A * L) ^ (-α) * (A * L) ^ α =
      (-α + 1) * Z * ((A * L) ^ (-α) * (A * L) ^ α) by ring, ← Real.rpow_add hAL,
      neg_add_cancel, Real.rpow_zero, mul_one]
  · have h := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).const_mul Z
      |>.mul_const ((A * L) ^ (1 - α))
    convert h using 1
    rw [Real.rpow_sub_one hK.ne']
    field_simp

/-- **HM, (6.36a)–(6.36b)**, p. 351: with `w = W/(AP)`, `k = K/A`, the producer's conditions
`(1 − α)Y/L = qW/P` and `αY/K = r` (marginal products equal to the costs, `lp_output_partials`)
are `qw = (1 − α)Zk^αL^{−α}` and `r = αZk^{α−1}L^{1−α}`; at these prices profits (6.35)
`Y − qWL/P − rK` are zero. -/
theorem eq_6_36 {α Z A K L q W P r : ℝ} (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hP : 0 < P) :
    ((1 - α) * (Z * K ^ α * (A * L) ^ (1 - α)) / L = q * (W / P) ↔
        q * (W / (A * P)) = (1 - α) * Z * (K / A) ^ α * L ^ (-α)) ∧
      (α * (Z * K ^ α * (A * L) ^ (1 - α)) / K = r ↔
        r = α * Z * (K / A) ^ (α - 1) * L ^ (1 - α)) ∧
      ((1 - α) * (Z * K ^ α * (A * L) ^ (1 - α)) / L = q * (W / P) →
        α * (Z * K ^ α * (A * L) ^ (1 - α)) / K = r →
        Z * K ^ α * (A * L) ^ (1 - α) - q * (W / P) * L - r * K = 0) := by
  have hK' : 0 < K / A := div_pos hK hA
  have hY1 : (1 - α) * (Z * K ^ α * (A * L) ^ (1 - α)) / L =
      A * ((1 - α) * Z * (K / A) ^ α * L ^ (-α)) := by
    rw [Real.div_rpow hK.le hA.le, Real.mul_rpow hA.le hL.le, Real.rpow_neg hL.le,
      show (1 - α) = -α + 1 by ring, Real.rpow_add_one hA.ne', Real.rpow_add_one hL.ne',
      Real.rpow_neg hA.le]
    have := Real.rpow_pos_of_pos hA α
    have := Real.rpow_pos_of_pos hL α
    field_simp
    rw [show (-α + 1) * Z * L ^ (-α) * L ^ α = (-α + 1) * Z * (L ^ (-α) * L ^ α) by ring,
      ← Real.rpow_add hL, neg_add_cancel, Real.rpow_zero, mul_one]
  have hY2 : α * (Z * K ^ α * (A * L) ^ (1 - α)) / K = α * Z * (K / A) ^ (α - 1) * L ^ (1 - α) := by
    rw [Real.div_rpow hK.le hA.le, Real.mul_rpow hA.le hL.le, Real.rpow_sub_one hK.ne',
      Real.rpow_sub_one hA.ne', show (1 - α) = -α + 1 by ring, Real.rpow_add_one hA.ne',
      Real.rpow_neg hA.le]
    have := Real.rpow_pos_of_pos hA α
    field_simp
  refine ⟨?_, ?_, fun h1 h2 => ?_⟩
  · rw [hY1]
    constructor <;> intro h
    · field_simp; field_simp at h; linarith
    · rw [show q * (W / P) = A * (q * (W / (A * P))) by field_simp, h]
  · rw [hY2]; exact eq_comm
  · have e1 : q * (W / P) * L = (1 - α) * (Z * K ^ α * (A * L) ^ (1 - α)) := by
      rw [← h1]; field_simp
    have e2 : r * K = α * (Z * K ^ α * (A * L) ^ (1 - α)) := by rw [← h2]; field_simp
    rw [e1, e2]; ring

/-! ### Household first-order conditions (6.42) -/

/-- **HM, (6.42a)**, p. 353: `u_C = Λ + Ξ` with `u_C = (C − θ/(1+ν)AL^{1+ν})^{−η}`, `C = Ac`,
`λ = A^ηΛ`, `ξ = A^ηΞ` is `λ + ξ = (c − θ/(1+ν)L^{1+ν})^{−η}`. -/
theorem eq_6_42a {η θ ν A c L Λ Ξ : ℝ} (hA : 0 < A) (hx : 0 < c - θ / (1 + ν) * L ^ (1 + ν))
    (h : Λ + Ξ = (A * c - θ / (1 + ν) * A * L ^ (1 + ν)) ^ (-η)) :
    A ^ η * Λ + A ^ η * Ξ = (c - θ / (1 + ν) * L ^ (1 + ν)) ^ (-η) := by
  rw [← mul_add]; exact eq_6_19a hA hx h

/-- **HM, (6.42b)**, p. 353, labour supply: with `Λ + Ξ = u_C > 0`, the condition
`−u_Cθ AL^ν + (Λ + Ξ)W/P = 0` holds iff `L = (w/θ)^{1/ν}`, `w = W/(AP)` (`L, w, θ, ν > 0`). -/
theorem eq_6_42b {θ ν A L W P uC : ℝ} (hA : 0 < A) (hP : 0 < P) (hL : 0 < L) (hθ : 0 < θ)
    (hν : 0 < ν) (hu : 0 < uC) (hw : 0 < W / (A * P)) :
    -(uC * θ * A * L ^ ν) + uC * (W / P) = 0 ↔ L = (W / (A * P) / θ) ^ (1 / ν) := by
  have step : -(uC * θ * A * L ^ ν) + uC * (W / P) = 0 ↔ L ^ ν = W / (A * P) / θ := by
    constructor <;> intro h
    · have : uC * A * (θ * L ^ ν - W / (A * P)) = 0 := by
        have e : uC * (W / P) = uC * A * (W / (A * P)) := by field_simp
        linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 (mul_pos hu hA).ne'
      · rw [eq_div_iff hθ.ne']; linarith
    · have e : uC * (W / P) = uC * A * (θ * (W / (A * P) / θ)) := by field_simp
      rw [e, ← h]; ring
  rw [step]
  have hc : 0 < W / (A * P) / θ := div_pos hw hθ
  constructor <;> intro h
  · rw [← h, ← Real.rpow_mul hL.le, mul_one_div_cancel hν.ne', Real.rpow_one]
  · rw [h, ← Real.rpow_mul hc.le, one_div_mul_cancel hν.ne', Real.rpow_one]

/-- **HM, (6.42c)–(6.42e)**, p. 353: scaling of the Euler equations. With `Λ = A^{−η}λ`,
`Ξ = A^{−η}ξ`, `A' = aA` and `π' = P'/P`, the unscaled conditions (state by state, before taking
expectations) `Λ = βΛ'(1 − δ + r')`, `Λ/P = βΛ'q'/P'`, `Λ/P = β(Λ' + Ξ')/P'` are
`λ = βa^{−η}λ'(1 − δ + r')`, `λ = βa^{−η}λ'q'/π'`, `λ = βa^{−η}(λ' + ξ')/π'`. -/
theorem eq_6_42cde {β η a A P P' lam lam' xi' R q' : ℝ} (ha : 0 < a) (hA : 0 < A) (hP : 0 < P)
    (hP' : 0 < P') :
    (A ^ (-η) * lam = β * ((a * A) ^ (-η) * lam') * R ↔ lam = β * a ^ (-η) * (lam' * R)) ∧
    (A ^ (-η) * lam / P = β * ((a * A) ^ (-η) * lam') * q' / P' ↔
      lam = β * a ^ (-η) * (lam' * q' / (P' / P))) ∧
    (A ^ (-η) * lam / P = β * ((a * A) ^ (-η) * lam' + (a * A) ^ (-η) * xi') / P' ↔
      lam = β * a ^ (-η) * ((lam' + xi') / (P' / P))) := by
  have hAη : 0 < A ^ (-η) := Real.rpow_pos_of_pos hA _
  rw [Real.mul_rpow ha.le hA.le]
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro h
    · have : A ^ (-η) * (lam - β * a ^ (-η) * (lam' * R)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 hAη.ne'
      · linarith
    · rw [h]; ring
  · constructor <;> intro h
    · field_simp at h ⊢
      linarith
    · rw [h]; field_simp
  · constructor <;> intro h
    · field_simp at h ⊢
      linarith
    · rw [h]; field_simp

/-- **HM, (6.42f)**, p. 353: with `Ξ = A^{−η}ξ`, `X = xA₋P₋`, `A = aA₋`, `P = πP₋`,
`W = wAP`, `C = Ac`, the complementarity condition `Ξ(X/P + WL/P − C) = 0` is
`ξ(x/(aπ) + wL − c) = 0`. -/
theorem eq_6_42f {η a pin Am Pm x w L c xi : ℝ} (ha : 0 < a) (hpin : 0 < pin) (hAm : 0 < Am)
    (hPm : 0 < Pm) :
    (a * Am) ^ (-η) * xi * (x * Am * Pm / (pin * Pm) + w * (a * Am) * (pin * Pm) * L / (pin * Pm) -
        (a * Am) * c) = 0 ↔ xi * (x / (a * pin) + w * L - c) = 0 := by
  have hAη : 0 < (a * Am) ^ (-η) := Real.rpow_pos_of_pos (mul_pos ha hAm) _
  have e : x * Am * Pm / (pin * Pm) + w * (a * Am) * (pin * Pm) * L / (pin * Pm) - (a * Am) * c =
      (a * Am) * (x / (a * pin) + w * L - c) := by
    field_simp
  rw [e, show (a * Am) ^ (-η) * xi * ((a * Am) * (x / (a * pin) + w * L - c)) =
    ((a * Am) ^ (-η) * (a * Am)) * (xi * (x / (a * pin) + w * L - c)) by ring,
    mul_eq_zero, or_iff_right (mul_pos hAη (mul_pos ha hAm)).ne']

/-! ### Wage bill, cash in advance and the resource constraint -/

/-- **HM, (6.43)**, p. 353: the producer borrows its wage bill, `WL = B + M' − M`, and
`M = B + X`; with `A = aA₋`, `P = πP₋`, `m' = M'/(AP)`, `x = X/(A₋P₋)`, the scaled wage bill is
`wL = (B + M' − M)/(AP) = m' − x/(aπ)`. -/
theorem eq_6_43 {a pin Am Pm B X M M' W L : ℝ} (ha : 0 < a) (hpin : 0 < pin) (hAm : 0 < Am)
    (hPm : 0 < Pm) (hloan : W * L = B + M' - M) (hM : M = B + X) :
    W / (a * Am * (pin * Pm)) * L = (B + M' - M) / (a * Am * (pin * Pm)) ∧
      (B + M' - M) / (a * Am * (pin * Pm)) =
        M' / (a * Am * (pin * Pm)) - X / (Am * Pm) / (a * pin) := by
  refine ⟨by rw [← hloan]; field_simp, ?_⟩
  rw [hM]; field_simp; ring

/-- **HM, (6.44a)–(6.44c)**, p. 354: (i) the cash-in-advance constraint (6.38) `C ≤ (X + WL)/P`
in scaled form is `c ≤ x/(aπ) + wL`, which by (6.43) is `c ≤ m'` (6.44b); (ii) if `ξ > 0`,
complementarity (6.42f) forces `c = m'` (6.44a); (iii) `M' = μM` gives `m' = μm/(aπ)` (6.44c). -/
theorem eq_6_44 {a pin μ m m' x wL c xi Am Pm M M' : ℝ} (ha : 0 < a) (hpin : 0 < pin) (hAm : 0 < Am)
    (hPm : 0 < Pm) (h43 : wL = m' - x / (a * pin)) :
    (c ≤ x / (a * pin) + wL ↔ c ≤ m') ∧
      (0 < xi → xi * (x / (a * pin) + wL - c) = 0 → c = m') ∧
      (M' = μ * M → m = M / (Am * Pm) → m' = M' / (a * Am * (pin * Pm)) →
        m' = μ * m / (a * pin)) := by
  refine ⟨by rw [h43]; constructor <;> intro h <;> linarith, fun hxi hcs => ?_,
    fun hM hm hm' => ?_⟩
  · rcases mul_eq_zero.mp hcs with h | h
    · exact absurd h hxi.ne'
    · rw [h43] at h; linarith
  · rw [hm', hM, hm]; field_simp

/-- **HM, (6.45)**, p. 354: in equilibrium the household budget (6.39) (with equality) reduces to
the resource constraint `K' = Y + (1 − δ)K − C`: use the bank's profit (6.32)
`D^B = q(M' − M)/P`, zero producer profit `Y = qWL/P + rK`, the loan market `WL = B + M' − M`, and
`M = X + B`, `M' = X' + B'`. -/
theorem eq_6_45 {K K' X X' B B' M M' P W L r δ q C Y DB : ℝ} (hP : 0 < P)
    (hbud : K' - K + ((X' - X) + (B' - B)) / P =
      W / P * L + (r - δ) * K + (q - 1) * B / P + DB - C)
    (hDB : DB = q * (M' - M) / P) (hY : Y = q * (W / P) * L + r * K)
    (hloan : W * L = B + M' - M) (hM : M = X + B) (hM' : M' = X' + B') :
    K' = Y + (1 - δ) * K - C := by
  have e1 : W / P * L = (B + M' - M) / P := by rw [← hloan]; field_simp
  have e2 : q * (W / P) * L = q * ((B + M' - M) / P) := by rw [mul_assoc, e1]
  rw [hY, e2]
  rw [e1, hDB] at hbud
  rw [hM, hM'] at hbud ⊢
  field_simp at hbud ⊢
  linarith

/-- HM, (6.45a)–(6.45c), p. 354: dividing `K' = Y + (1 − δ)K − C` by `A` (`A' = aA`) gives
`ak' = (1 − δ)k + i` with `i = y − c`. -/
theorem eq_6_45_scaled {a A k k' y c δ : ℝ} (hA : 0 < A)
    (h : a * A * k' = A * y + (1 - δ) * (A * k) - A * c) :
    a * k' = (1 - δ) * k + (y - c) := by
  have : A * (a * k' - ((1 - δ) * k + (y - c))) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hA.ne'
  · linarith

/-! ### The stationary equilibrium (6.46) -/

/-- **HM, (6.46a)**, p. 354: in the stationary equilibrium (6.44c) `m = μm/(aπ)` (`m > 0`)
gives `π = μ/a`. -/
theorem eq_6_46a {a pin μ m : ℝ} (ha : 0 < a) (hpin : 0 < pin) (hm : 0 < m)
    (h : m = μ * m / (a * pin)) : pin = μ / a := by
  field_simp at h ⊢
  nlinarith

/-- **HM, (6.46b)**, p. 354: (6.42c) at the stationary point with `r = α(y/k)` (6.36b),
`1 = βa^{−η}(1 − δ + α(y/k))`, holds iff `y/k = (a^η − β(1 − δ))/(αβ)`. -/
theorem eq_6_46b {α β δ η a yk : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) :
    1 = β * a ^ (-η) * (1 - δ + α * yk) ↔ yk = (a ^ η - β * (1 - δ)) / (α * β) := by
  rw [show 1 - δ + α * yk = α * yk + 1 * (1 - δ + 0) by ring]
  exact eq_6_20b hα hβ ha

/-- **HM, (6.46c)**, p. 354, the Fisher equation: if `1 = βa^{−η}(1 − δ + r)` (6.42c) and
`λ = βa^{−η}λq/π` (6.42d) with `λ > 0`, then `q = π(1 − δ + r)`; also `q = μa^{η−1}/β` when
`π = μ/a`. -/
theorem eq_6_46c {β δ η a pin r q lam μ : ℝ} (hβ : 0 < β) (ha : 0 < a) (hpin : 0 < pin)
    (hlam : 0 < lam)
    (h42c : 1 = β * a ^ (-η) * (1 - δ + r)) (h42d : lam = β * a ^ (-η) * (lam * q / pin))
    (hpinμ : pin = μ / a) : q = pin * (1 - δ + r) ∧ q = μ * a ^ (η - 1) / β := by
  have haη : 0 < a ^ η := Real.rpow_pos_of_pos ha η
  rw [Real.rpow_neg ha.le] at h42c h42d
  have hq : q = pin * a ^ η / β := by
    field_simp at h42d ⊢; nlinarith
  have hr : 1 - δ + r = a ^ η / β := by field_simp at h42c ⊢; linarith
  refine ⟨by rw [hq, hr]; ring, ?_⟩
  rw [hq, hpinμ, Real.rpow_sub_one ha.ne']
  field_simp

/-- **HM, (6.46d)**, p. 354: if `λ = βa^{−η}(λ + ξ)/π` (6.42e) and `q = πa^η/β` (from (6.42d)),
then `ξ = λ(q − 1)`. -/
theorem eq_6_46d {β η a pin q lam xi : ℝ} (hβ : 0 < β) (ha : 0 < a) (hpin : 0 < pin)
    (h42e : lam = β * a ^ (-η) * ((lam + xi) / pin)) (hq : q = pin * a ^ η / β) :
    xi = lam * (q - 1) := by
  have haη : 0 < a ^ η := Real.rpow_pos_of_pos ha η
  rw [Real.rpow_neg ha.le] at h42e
  rw [hq]
  field_simp at h42e ⊢
  linarith

/-- **HM, p. 354–355**: in the stationary equilibrium (`λ > 0`, `ξ = λ(q − 1)`,
`q = μa^{η−1}/β`), the cash-in-advance constraint binds (`ξ > 0`) iff the nominal interest rate
is positive (`q > 1`) iff `μ > βa^{1−η}`. -/
theorem lp_cia_binds_iff {β η a μ q lam xi : ℝ} (hβ : 0 < β) (ha : 0 < a) (hlam : 0 < lam)
    (hxi : xi = lam * (q - 1)) (hq : q = μ * a ^ (η - 1) / β) :
    (0 < xi ↔ 1 < q) ∧ (1 < q ↔ β * a ^ (1 - η) < μ) := by
  have h1 : 0 < a ^ (η - 1) := Real.rpow_pos_of_pos ha _
  have h2 : a ^ (1 - η) * a ^ (η - 1) = 1 := by
    rw [← Real.rpow_add ha, show 1 - η + (η - 1) = 0 by ring, Real.rpow_zero]
  refine ⟨?_, ?_⟩
  · rw [hxi, mul_pos_iff_of_pos_left hlam, sub_pos]
  · rw [hq, one_lt_div hβ]
    constructor <;> intro h
    · have := mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos ha (1 - η))
      rw [← mul_assoc, mul_comm (a ^ (1 - η)) μ, mul_assoc, h2, mul_one] at this
      linarith
    · have := mul_lt_mul_of_pos_right h h1
      rw [mul_assoc, h2, mul_one] at this
      exact this

/-- **HM, (6.46e)**, p. 355: labour supply `L^ν = w/θ` (6.42b) and labour demand
`qw = (1 − α)y/L` (6.36a) give `L^ν = (1/q)((1 − α)/θ)(y/L)`. -/
theorem eq_6_46e {α θ ν q w L y : ℝ} (hθ : 0 < θ) (hq : 0 < q) (hs : L ^ ν = w / θ)
    (hd : q * w = (1 - α) * (y / L)) : L ^ ν = 1 / q * ((1 - α) / θ) * (y / L) := by
  rw [hs, show w = (1 - α) * (y / L) / q by rw [eq_div_iff hq.ne', mul_comm]; exact hd]
  field_simp

/-- HM, p. 355: "`y/L` is a function of `y/k`": with `y = k^αL^{1−α}` (`k, L > 0`, `α < 1`),
`y/L = (y/k)^{α/(α−1)}`. -/
theorem lp_yL_of_yk {α k L : ℝ} (hα1 : α < 1) (hk : 0 < k) (hL : 0 < L) :
    k ^ α * L ^ (1 - α) / L = (k ^ α * L ^ (1 - α) / k) ^ (α / (α - 1)) := by
  have hkL : 0 < k / L := div_pos hk hL
  have e1 : k ^ α * L ^ (1 - α) / L = (k / L) ^ α := by
    rw [Real.div_rpow hk.le hL.le, show (1 - α) = -α + 1 by ring, Real.rpow_add_one hL.ne',
      Real.rpow_neg hL.le]
    have := Real.rpow_pos_of_pos hL α
    field_simp
  have e2 : k ^ α * L ^ (1 - α) / k = (k / L) ^ (α - 1) := by
    rw [Real.div_rpow hk.le hL.le, Real.rpow_sub_one hk.ne', show (1 - α) = -(α - 1) by ring,
      Real.rpow_neg hL.le, Real.rpow_sub_one hL.ne']
    have := Real.rpow_pos_of_pos hL α
    have := Real.rpow_pos_of_pos hk α
    field_simp
  rw [e1, e2, ← Real.rpow_mul hkL.le, mul_div_cancel₀ _ (by linarith : α - 1 ≠ 0)]

/-- **Money is not superneutral** (HM, p. 355): with `y/L = Y₀ > 0` independent of `μ`
(`lp_yL_of_yk`, (6.46b)) and `q = μa^{η−1}/β` (6.46c), steady-state hours
`L(μ) = (Y₀(1 − α)/(θq(μ)))^{1/ν}` from (6.46e) are strictly decreasing in `μ > 0`. -/
theorem lp_not_superneutral {α β θ ν η a Y0 : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hθ : 0 < θ)
    (hν : 0 < ν) (ha : 0 < a) (hY : 0 < Y0) :
    StrictAntiOn (fun μ => (1 / (μ * a ^ (η - 1) / β) * ((1 - α) / θ) * Y0) ^ (1 / ν))
      (Set.Ioi 0) := by
  intro μ₁ h₁ μ₂ h₂ hlt
  have h1 : 0 < a ^ (η - 1) := Real.rpow_pos_of_pos ha _
  have hc : 0 < (1 - α) / θ * Y0 := mul_pos (div_pos (by linarith) hθ) hY
  have hpos : ∀ μ : ℝ, 0 < μ → 0 < 1 / (μ * a ^ (η - 1) / β) * ((1 - α) / θ) * Y0 :=
    fun μ hμ => by
      rw [mul_assoc]; exact mul_pos (one_div_pos.mpr (div_pos (mul_pos hμ h1) hβ)) hc
  refine Real.rpow_lt_rpow (hpos μ₂ h₂).le ?_ (one_div_pos.mpr hν)
  rw [mul_assoc, mul_assoc]
  refine mul_lt_mul_of_pos_right ?_ hc
  have hm1 : 0 < μ₁ * a ^ (η - 1) / β := div_pos (mul_pos (Set.mem_Ioi.mp h₁) h1) hβ
  apply one_div_lt_one_div_of_lt hm1
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt h1) hβ

/-! ### The solution procedure (pp. 356–357) -/

/-- HM, p. 356: "The labor supply condition (6.42b) allows us to determine working hours and the
real wage from the wage bill": for a wage bill `wL = b > 0`, `θL^ν = w` with `w = b/L` has the
unique positive solution `L = (b/θ)^{1/(1+ν)}` (`θ, ν > 0`). -/
theorem lp_hours_from_wagebill {θ ν b L : ℝ} (hθ : 0 < θ) (hν : 0 < ν) (hb : 0 < b)
    (hL : 0 < L) : θ * L ^ ν = b / L ↔ L = (b / θ) ^ (1 / (1 + ν)) := by
  have hc : 0 < b / θ := div_pos hb hθ
  have hne : (1 + ν) ≠ 0 := by linarith
  have step : θ * L ^ ν = b / L ↔ L ^ (1 + ν) = b / θ := by
    rw [add_comm, Real.rpow_add_one hL.ne']
    constructor <;> intro h
    · field_simp at h ⊢; linarith
    · field_simp at h ⊢; linarith
  rw [step]
  constructor <;> intro h
  · rw [← h, ← Real.rpow_mul hL.le, mul_one_div_cancel hne, Real.rpow_one]
  · rw [h, ← Real.rpow_mul hc.le, one_div_mul_cancel hne, Real.rpow_one]

/-- **The consumption step of the solution procedure** (HM, pp. 356–357). Let `h = θ/(1+ν)L^{1+ν}`,
`λ > 0` (from the policy `ĥ_λ`), `m' > h` (from (6.44c)) and `η > 0`. A pair `(c, ξ)` with `c > h`
satisfies (6.42a) `λ + ξ = (c − h)^{−η}`, `ξ ≥ 0`, the constraint (6.44b) `c ≤ m'` and
complementarity `ξ(m' − c) = 0` ((6.42f) with (6.43)) iff it is the pair the book's procedure
selects: if `(m' − h)^{−η} > λ` (try `c = m'`: "the rhs exceeds λ"), then `c = m'` and
`ξ = (m' − h)^{−η} − λ`; otherwise `ξ = 0` and `c = h + λ^{−1/η}` solves (6.42a). In particular
the procedure is well defined and its outcome is the unique solution of the KKT conditions. -/
theorem lp_cia_solution {η lam m' h : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hm : h < m') (c xi : ℝ)
    (hc : h < c) :
    (lam + xi = (c - h) ^ (-η) ∧ 0 ≤ xi ∧ c ≤ m' ∧ xi * (m' - c) = 0) ↔
      if lam < (m' - h) ^ (-η) then c = m' ∧ xi = (m' - h) ^ (-η) - lam
      else xi = 0 ∧ c = h + lam ^ (-(1 / η)) := by
  have hneg : -η < 0 := by linarith
  have hcm : 0 < c - h := by linarith
  have hmm : 0 < m' - h := by linarith
  have hinv : (lam ^ (-(1 / η))) ^ (-η) = lam := by
    rw [← Real.rpow_mul hlam.le, show -(1 / η) * -η = 1 by field_simp, Real.rpow_one]
  have hinv' : ∀ y : ℝ, 0 < y → (y ^ (-η)) ^ (-(1 / η)) = y := fun y hy => by
    rw [← Real.rpow_mul hy.le, show -η * -(1 / η) = 1 by field_simp, Real.rpow_one]
  split_ifs with hlt
  · constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases mul_eq_zero.mp h4 with h5 | h5
      · -- `ξ = 0`: then `(c − h)^{−η} = λ < (m' − h)^{−η}`, so `c > m'`, a contradiction
        exfalso
        rw [h5, add_zero] at h1
        rcases h3.lt_or_eq with h6 | h6
        · have := Real.rpow_lt_rpow_of_neg hcm (by linarith : c - h < m' - h) hneg
          linarith
        · rw [h6] at h1; linarith
      · have hc' : c = m' := by linarith
        refine ⟨hc', ?_⟩
        rw [← hc']; linarith
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [h1, h2]; ring, by rw [h2]; linarith, by rw [h1], by rw [h1, sub_self,
        mul_zero]⟩
  · rw [not_lt] at hlt
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases mul_eq_zero.mp h4 with h5 | h5
      · refine ⟨h5, ?_⟩
        rw [h5, add_zero] at h1
        rw [h1, hinv' _ hcm]; ring
      · have hc' : c = m' := by linarith
        rw [hc'] at h1
        have hxi : xi = 0 := by linarith
        refine ⟨hxi, ?_⟩
        rw [hxi, add_zero] at h1
        rw [hc', h1, hinv' _ hmm]; ring
    · rintro ⟨h1, h2⟩
      have hce : c - h = lam ^ (-(1 / η)) := by rw [h2]; ring
      refine ⟨by rw [h1, add_zero, hce, hinv], le_of_eq h1.symm, ?_, by rw [h1, zero_mul]⟩
      -- `(c − h)^{−η} = λ ≥ (m' − h)^{−η}` forces `c ≤ m'`
      by_contra hgt
      rw [not_le] at hgt
      have := Real.rpow_lt_rpow_of_neg hmm (by linarith : m' - h < c - h) hneg
      rw [hce, hinv] at this
      linarith

/-- HM, pp. 355–356: the model has `13` endogenous variables, the three states `k', m', x'` and the
`10` jump variables `y, c, i, L, w, r, q, π, λ, ξ`; the three Euler equations (6.42c)–(6.42e)
determine the parameters of three policy functions. -/
theorem lp_count : 3 + 10 = 13 ∧ Fintype.card (Fin 3 ⊕ Fin 10) = 13 := by simp

end HM.SimulationMethods
