/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMSimulationMethods.LimitedParticipation

/-!
# Problems of Chapter 6

HM, pp. 362–368. The analytic parts of Problems 6.2, 6.4, 6.5 and 6.6. Problems 6.1 and 6.3 and
the computational parts of the others are listed in the source map.

* **Problem 6.2** (decentralised small open economy): with the firm's financing identities the
  consumer's budget aggregates to the binding flow budget (6.13) (`problem_6_2_budget`), so
  (6.19g) follows from `eq_6_19g`; as printed (with `−B_t` on the left AND `(1 + r_t)B_t` on the
  right) it double-counts the bond (`problem_6_2_budget_printed`). The net payout to shareholders
  is the cash flow whatever the mix of retained earnings and new shares
  (`problem_6_2_payout`); the firm's and the consumer's labour conditions give (6.19b)
  (`problem_6_2_hours`); the firm's capital condition with the SDF `M = βΛ'/Λ` is (6.15d)
  (`problem_6_2_firm_capital`).
* **Problem 6.4**, part 1 (preference shock `θ_t`): the partial derivatives of
  `C^{1−η}(1 − L)^{θ(1−η)}/(1 − η)` (`problem_6_4_partials`), the scaled static condition
  (`problem_6_4_labour`), the extended-path Euler equation with `θ_t ≠ θ_{t+1}`
  (`problem_6_4_euler`), and the labour-supply shift (`problem_6_4_supply_shift`).
* **Problem 6.5**, parts 1–2 (Lucas 1990): the marginal utilities (`problem_6_5_partials`),
  human capital and physical capital grow at the factor `1 + Dv^γ` on the balanced growth path
  (`problem_6_5_growth`), the balanced-growth Euler equation `1 = βg^{−η}(1 + (1 − τ_r)r)`
  (`problem_6_5_bgp_euler`), the CES technology is homogeneous of degree one
  (`problem_6_5_ces_homogeneous`) and factor payments exhaust output (`problem_6_5_euler_thm`).
* **Problem 6.6**, parts 1–4 (home production): the composite's marginal rate of substitution
  (`problem_6_6_mrs`), the calibration of `a` from `C_H/C_M` (`problem_6_6_calibrate_a`), the home
  factor ratio (`problem_6_6_home_factor_ratio`), the steady-state interest rate and market
  capital intensity (`problem_6_6_steady_state`), and the calibration of `θ`
  (`problem_6_6_calibrate_theta`).
-/

namespace HM.SimulationMethods

/-! ### Problem 6.2 -/

/-- **Problem 6.2** (HM, pp. 362–363), corrected consumer budget
`B' − B + v(S' − S) = wAL + rB + dS − C`: with the firm's identities `I = RE + v(S' − S)` and
`dS = Y − wAL − RE`, it aggregates to the binding flow budget (6.13),
`B' − B = TB + rB`, `TB = Y − C − I`. -/
theorem problem_6_2_budget {B B' v S S' w A L r d C I RE Y : ℝ}
    (hcons : B' - B + v * (S' - S) = w * A * L + r * B + d * S - C)
    (hI : I = RE + v * (S' - S)) (hd : d * S = Y - w * A * L - RE) :
    B' - B = (Y - C - I) + r * B := by
  rw [hI]; linarith

/-- **Problem 6.2, the printed budget double-counts the bond** (HM, p. 362):
`B' − B + v(S' − S) = wAL + (1 + r)B + dS − C` together with the firm's identities gives
`B' − B = TB + rB + B`, which agrees with (6.13) only when `B = 0`. -/
theorem problem_6_2_budget_printed {B B' v S S' w A L r d C I RE Y : ℝ}
    (hcons : B' - B + v * (S' - S) = w * A * L + (1 + r) * B + d * S - C)
    (hI : I = RE + v * (S' - S)) (hd : d * S = Y - w * A * L - RE) :
    B' - B = (Y - C - I) + r * B + B ∧
      (B' - B = (Y - C - I) + r * B ↔ B = 0) := by
  have h : B' - B = (Y - C - I) + r * B + B := by rw [hI]; linarith
  exact ⟨h, by constructor <;> intro h' <;> linarith⟩

/-- **Problem 6.2** (Modigliani–Miller): the net payout to shareholders, dividends minus new
share issues `dS − v(S' − S)`, equals the cash flow `CF = Y − wAL − I` for every split of
investment funding between retained earnings `RE` and new shares. -/
theorem problem_6_2_payout {v S S' w A L I RE Y d : ℝ} (hI : I = RE + v * (S' - S))
    (hd : d * S = Y - w * A * L - RE) : d * S - v * (S' - S) = Y - w * A * L - I := by
  rw [hd, hI]; ring

/-- **Problem 6.2**: the firm hires labour until `w = (1 − α)Zk^αL^{−α}` (the marginal product per
efficiency unit) and the consumer's GHH condition is `θL^ν = w`; together they are (6.19b),
which involves no multiplier. -/
theorem problem_6_2_hours {α θ ν Z k L w : ℝ} (hfirm : w = (1 - α) * Z * k ^ α * L ^ (-α))
    (hcons : θ * L ^ ν = w) : θ * L ^ ν = (1 - α) * Z * k ^ α * L ^ (-α) := by
  rw [hcons, hfirm]

/-- **Problem 6.2**: the firm's first-order condition for `K'` with the stochastic discount factor
`M' = βΛ'/Λ` and the shadow price `q` of capital, `q = E[M'(Z'F_K + q'(1 − δ + Φ − Φ'x'))]`, has,
state by state, the integrand of the household-producer's (6.15d); scaling then gives (6.19d)
(`eq_6_19de_integrand`). -/
theorem problem_6_2_firm_capital {β Λ Λ' R : ℝ} :
    (β * Λ' / Λ) * R = β * (Λ' / Λ * R) := by ring

/-! ### Problem 6.4 -/

/-- **Problem 6.4**, part 1 (HM, p. 364): for `u(C, L) = C^{1−η}(1 − L)^{θ(1−η)}/(1 − η)`
(`η ≠ 1`, `C > 0`, `L < 1`), `u_C = C^{−η}(1 − L)^{θ(1−η)}` and
`u_L = −θC^{1−η}(1 − L)^{θ(1−η)−1}`. -/
theorem problem_6_4_partials {η θ C L : ℝ} (hη : η ≠ 1) (hC : 0 < C) (hL : L < 1) :
    HasDerivAt (fun c => c ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (1 - η))
      (C ^ (-η) * (1 - L) ^ (θ * (1 - η))) C ∧
    HasDerivAt (fun l => C ^ (1 - η) * (1 - l) ^ (θ * (1 - η)) / (1 - η))
      (-(θ * C ^ (1 - η) * (1 - L) ^ (θ * (1 - η) - 1))) L := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have hL1 : 0 < 1 - L := by linarith
  constructor
  · have h := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hC.ne')).mul_const
      ((1 - L) ^ (θ * (1 - η)))).div_const (1 - η)
    convert h using 1
    rw [show 1 - η - 1 = -η by ring]; field_simp
  · have hin : HasDerivAt (fun l : ℝ => 1 - l) (-1) L := by
      simpa using (hasDerivAt_id L).const_sub 1
    have h := ((hin.rpow_const (p := θ * (1 - η)) (Or.inl hL1.ne')).const_mul
      (C ^ (1 - η))).div_const (1 - η)
    convert h using 1
    field_simp

/-- **Problem 6.4**, part 1: the planner's labour condition `−u_L = u_C(1 − α)ZK^αA^{1−α}L^{−α}`
with `C = Ac`, `K = Ak` (`A, c > 0`, `L < 1`) is the scaled static condition
`θ_t c/(1 − L) = (1 − α)Zk^αL^{−α}` ((6.10b) with `θ = θ_t`). -/
theorem problem_6_4_labour {η θ A c L Z k α : ℝ} (hA : 0 < A) (hc : 0 < c) (hL : L < 1)
    (hk : 0 < k) :
    θ * (A * c) ^ (1 - η) * (1 - L) ^ (θ * (1 - η) - 1) =
        (A * c) ^ (-η) * (1 - L) ^ (θ * (1 - η)) *
          ((1 - α) * Z * (A * k) ^ α * A ^ (1 - α) * L ^ (-α)) ↔
      θ * c / (1 - L) = (1 - α) * Z * k ^ α * L ^ (-α) := by
  have hL1 : 0 < 1 - L := by linarith
  have hAc : 0 < A * c := mul_pos hA hc
  have e1 : (A * c) ^ (1 - η) = (A * c) ^ (-η) * (A * c) := by
    rw [show 1 - η = -η + 1 by ring, Real.rpow_add_one hAc.ne']
  have e2 : (1 - L) ^ (θ * (1 - η)) = (1 - L) ^ (θ * (1 - η) - 1) * (1 - L) := by
    rw [Real.rpow_sub_one hL1.ne']; field_simp
  have e3 : (A * k) ^ α * A ^ (1 - α) = A * k ^ α := by
    rw [Real.mul_rpow hA.le hk.le]
    have : A ^ α * A ^ (1 - α) = A := by
      rw [← Real.rpow_add hA, add_sub_cancel, Real.rpow_one]
    calc A ^ α * k ^ α * A ^ (1 - α) = (A ^ α * A ^ (1 - α)) * k ^ α := by ring
      _ = A * k ^ α := by rw [this]
  have hpos : 0 < (A * c) ^ (-η) * (1 - L) ^ (θ * (1 - η) - 1) * A :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hAc _) (Real.rpow_pos_of_pos hL1 _)) hA
  rw [e1, e2, show (1 - α) * Z * (A * k) ^ α * A ^ (1 - α) * L ^ (-α) =
    (1 - α) * Z * ((A * k) ^ α * A ^ (1 - α)) * L ^ (-α) by ring, e3, div_eq_iff hL1.ne']
  constructor <;> intro h
  · have : (A * c) ^ (-η) * (1 - L) ^ (θ * (1 - η) - 1) * A *
        (θ * c - (1 - α) * Z * k ^ α * L ^ (-α) * (1 - L)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hpos.ne'
    · linarith
  · have e : θ * ((A * c) ^ (-η) * (A * c)) * (1 - L) ^ (θ * (1 - η) - 1) =
        (A * c) ^ (-η) * (1 - L) ^ (θ * (1 - η) - 1) * A * (θ * c) := by ring
    rw [e, h]; ring

/-- **Problem 6.4**, part 1, the extended-path Euler equation with a preference shock: with
`λ_t = c_t^{−η}(1 − L_t)^{θ_t(1−η)}`, (6.10d) `λ = βa^{−η}λ'R` holds iff
`0 = 1 − βa^{−η}(c'/c)^{−η}(1 − L')^{θ'(1−η)}/(1 − L)^{θ(1−η)}R`; for `θ' = θ` this is (6.11b). -/
theorem problem_6_4_euler {β η θ θ' a c c' L L' R : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hL : L < 1) :
    c ^ (-η) * (1 - L) ^ (θ * (1 - η)) =
        β * a ^ (-η) * (c' ^ (-η) * (1 - L') ^ (θ' * (1 - η))) * R ↔
      0 = 1 - β * a ^ (-η) * (c' / c) ^ (-η) *
        ((1 - L') ^ (θ' * (1 - η)) / (1 - L) ^ (θ * (1 - η))) * R := by
  have h1 : 0 < 1 - L := by linarith
  have hlam : 0 < c ^ (-η) * (1 - L) ^ (θ * (1 - η)) :=
    mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos h1 _)
  rw [Real.div_rpow hc'.le hc.le]
  have e : β * a ^ (-η) * (c' ^ (-η) / c ^ (-η)) * ((1 - L') ^ (θ' * (1 - η)) /
      (1 - L) ^ (θ * (1 - η))) * R = β * a ^ (-η) * (c' ^ (-η) * (1 - L') ^ (θ' * (1 - η))) * R /
      (c ^ (-η) * (1 - L) ^ (θ * (1 - η))) := by
    field_simp
  rw [e]
  constructor <;> intro h
  · rw [← h, div_self hlam.ne']; ring
  · have : β * a ^ (-η) * (c' ^ (-η) * (1 - L') ^ (θ' * (1 - η))) * R /
        (c ^ (-η) * (1 - L) ^ (θ * (1 - η))) = 1 := by linarith
    rw [div_eq_one_iff_eq hlam.ne'] at this
    exact this.symm

/-- **Problem 6.4** (HM, p. 364): "the innovations `ε_θ` induce shifts of the labor supply
schedule along a given labor demand schedule": for given `c, w > 0`, the hours solving
`θc/(1 − L) = w`, `L = 1 − θc/w`, are strictly decreasing in `θ`. -/
theorem problem_6_4_supply_shift {c w : ℝ} (hc : 0 < c) (hw : 0 < w) :
    (∀ θ L, L < 1 → (θ * c / (1 - L) = w ↔ L = 1 - θ * c / w)) ∧
      StrictAnti fun θ : ℝ => 1 - θ * c / w := by
  refine ⟨fun θ L hL => ?_, fun x y hxy => ?_⟩
  · have h1 : 1 - L ≠ 0 := by linarith
    rw [div_eq_iff h1]
    constructor <;> intro h
    · field_simp; linarith
    · rw [h]; field_simp; ring
  · have : x * c / w < y * c / w :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hxy hc) hw
    simp only
    linarith

/-! ### Problem 6.5 -/

/-- **Problem 6.5**, part 1 (HM, p. 365): for `u(c, s) = (cs^θ)^{1−η}/(1 − η)` (`c, s > 0`,
`η ≠ 1`), `u_c = c^{−η}s^{θ(1−η)}` and `u_s = θc^{1−η}s^{θ(1−η)−1}`. -/
theorem problem_6_5_partials {η θ c s : ℝ} (hη : η ≠ 1) (hc : 0 < c) (hs : 0 < s) :
    HasDerivAt (fun x => (x * s ^ θ) ^ (1 - η) / (1 - η)) (c ^ (-η) * s ^ (θ * (1 - η))) c ∧
    HasDerivAt (fun y => (c * y ^ θ) ^ (1 - η) / (1 - η))
      (θ * c ^ (1 - η) * s ^ (θ * (1 - η) - 1)) s := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have hsθ : 0 < s ^ θ := Real.rpow_pos_of_pos hs θ
  have hform : ∀ x y : ℝ, 0 < x → 0 < y → (x * y ^ θ) ^ (1 - η) =
      x ^ (1 - η) * y ^ (θ * (1 - η)) := fun x y hx hy => by
    rw [Real.mul_rpow hx.le (Real.rpow_pos_of_pos hy θ).le, ← Real.rpow_mul hy.le]
  constructor
  · have h := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hc.ne')).mul_const
      (s ^ (θ * (1 - η)))).div_const (1 - η)
    have hev : (fun x => (x * s ^ θ) ^ (1 - η) / (1 - η)) =ᶠ[nhds c]
        (fun x => x ^ (1 - η) * s ^ (θ * (1 - η)) / (1 - η)) := by
      filter_upwards [Ioi_mem_nhds hc] with x hx
      rw [hform x s hx hs]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    convert h using 1
    rw [show 1 - η - 1 = -η by ring]; field_simp
  · have h := ((Real.hasDerivAt_rpow_const (p := θ * (1 - η)) (Or.inl hs.ne')).const_mul
      (c ^ (1 - η))).div_const (1 - η)
    have hev : (fun y => (c * y ^ θ) ^ (1 - η) / (1 - η)) =ᶠ[nhds s]
        (fun y => c ^ (1 - η) * y ^ (θ * (1 - η)) / (1 - η)) := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      rw [hform c y hc hy]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    convert h using 1
    field_simp

/-- **Problem 6.5**, part 2 (HM, p. 366): with constant learning time `v`, human capital grows at
the factor `g = 1 + Dv^γ`, `h_t = gᵗh_0`; if moreover `k_t = z l h_t` with constant `z = k/(lh)`
and `l`, physical capital grows at the same factor, `k_{t+1} = gk_t`. -/
theorem problem_6_5_growth {D γ v z l : ℝ} {h k : ℕ → ℝ}
    (hh : ∀ t, h (t + 1) = h t * (1 + D * v ^ γ)) (hk : ∀ t, k t = z * l * h t) :
    (∀ t, h t = (1 + D * v ^ γ) ^ t * h 0) ∧ ∀ t, k (t + 1) = (1 + D * v ^ γ) * k t := by
  refine ⟨fun t => ?_, fun t => by rw [hk, hk, hh]; ring⟩
  induction t with
  | zero => simp
  | succ n ih => rw [hh, ih, pow_succ]; ring

/-- **Problem 6.5**, part 2: on the balanced growth path consumption grows at `g` and leisure is
constant, so `λ_t = c_t^{−η}s^{θ(1−η)}` satisfies `λ_{t+1} = g^{−η}λ_t`, and the capital Euler
equation `λ_t = βλ_{t+1}(1 + (1 − τ_r)r)` becomes `1 = βg^{−η}(1 + (1 − τ_r)r)`. -/
theorem problem_6_5_bgp_euler {β η θ g s c τr r : ℝ} (hg : 0 < g) (hc : 0 < c) (hs : 0 < s) :
    (g * c) ^ (-η) * s ^ (θ * (1 - η)) = g ^ (-η) * (c ^ (-η) * s ^ (θ * (1 - η))) ∧
      (c ^ (-η) * s ^ (θ * (1 - η)) =
          β * ((g * c) ^ (-η) * s ^ (θ * (1 - η))) * (1 + (1 - τr) * r) ↔
        1 = β * g ^ (-η) * (1 + (1 - τr) * r)) := by
  have h1 : (g * c) ^ (-η) * s ^ (θ * (1 - η)) = g ^ (-η) * (c ^ (-η) * s ^ (θ * (1 - η))) := by
    rw [Real.mul_rpow hg.le hc.le]; ring
  refine ⟨h1, ?_⟩
  rw [h1]
  have hlam : 0 < c ^ (-η) * s ^ (θ * (1 - η)) :=
    mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hs _)
  constructor <;> intro h
  · have : c ^ (-η) * s ^ (θ * (1 - η)) * (1 - β * g ^ (-η) * (1 + (1 - τr) * r)) = 0 := by
      linarith
    rcases mul_eq_zero.mp this with h2 | h2
    · exact absurd h2 hlam.ne'
    · linarith
  · rw [show β * (g ^ (-η) * (c ^ (-η) * s ^ (θ * (1 - η)))) * (1 + (1 - τr) * r) =
      (β * g ^ (-η) * (1 + (1 - τr) * r)) * (c ^ (-η) * s ^ (θ * (1 - η))) by ring, ← h,
      one_mul]

/-- **Problem 6.5** (HM, p. 365): the CES technology `F(k, n) = a₀(a₁k^ρ + a₂n^ρ)^{1/ρ}`
(`n = lh`, `a₁, a₂ > 0`, `ρ ≠ 0`) is homogeneous of degree one on `k, n > 0`, so
`F(k, n) = n f(k/n)` with `f(z) = F(z, 1)`. -/
theorem problem_6_5_ces_homogeneous {a₀ a₁ a₂ ρ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ : ρ ≠ 0)
    {k n μ : ℝ} (hk : 0 < k) (hn : 0 < n) (hμ : 0 < μ) :
    a₀ * (a₁ * (μ * k) ^ ρ + a₂ * (μ * n) ^ ρ) ^ (1 / ρ) =
      μ * (a₀ * (a₁ * k ^ ρ + a₂ * n ^ ρ) ^ (1 / ρ)) := by
  have hX : 0 < a₁ * k ^ ρ + a₂ * n ^ ρ :=
    add_pos (mul_pos ha₁ (Real.rpow_pos_of_pos hk ρ)) (mul_pos ha₂ (Real.rpow_pos_of_pos hn ρ))
  rw [Real.mul_rpow hμ.le hk.le, Real.mul_rpow hμ.le hn.le,
    show a₁ * (μ ^ ρ * k ^ ρ) + a₂ * (μ ^ ρ * n ^ ρ) = μ ^ ρ * (a₁ * k ^ ρ + a₂ * n ^ ρ) by ring,
    Real.mul_rpow (Real.rpow_pos_of_pos hμ ρ).le hX.le, ← Real.rpow_mul hμ.le,
    mul_one_div_cancel hρ, Real.rpow_one]
  ring

/-- **Problem 6.5** (HM, p. 365): factor rewards `w = f(z) − zf'(z)`, `r = f'(z)` at `z = k/n`
exhaust output for any technology `F(k, n) = n f(k/n)`: `F(k, n) = rk + wn` (`n > 0`). -/
theorem problem_6_5_euler_thm {f : ℝ → ℝ} {f'z k n : ℝ} (hn : 0 < n) :
    n * f (k / n) = f'z * k + (f (k / n) - k / n * f'z) * n := by
  field_simp; ring

/-! ### Problem 6.6 -/

/-- **Problem 6.6**, part 1 (HM, p. 366): for the composite
`C = (aC_M^φ + (1 − a)C_H^φ)^{1/φ}` (`C_M, C_H > 0`, `a ∈ (0,1)`, `φ ≠ 0`), the marginal rate of
substitution is `(∂C/∂C_H)/(∂C/∂C_M) = ((1 − a)/a)(C_H/C_M)^{φ−1}`. -/
theorem problem_6_6_mrs {a φ CM CH : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hφ : φ ≠ 0) (hM : 0 < CM)
    (hH : 0 < CH) :
    HasDerivAt (fun x => (a * x ^ φ + (1 - a) * CH ^ φ) ^ (1 / φ))
      (a * CM ^ (φ - 1) * (a * CM ^ φ + (1 - a) * CH ^ φ) ^ (1 / φ - 1)) CM ∧
    HasDerivAt (fun y => (a * CM ^ φ + (1 - a) * y ^ φ) ^ (1 / φ))
      ((1 - a) * CH ^ (φ - 1) * (a * CM ^ φ + (1 - a) * CH ^ φ) ^ (1 / φ - 1)) CH ∧
    (1 - a) * CH ^ (φ - 1) * (a * CM ^ φ + (1 - a) * CH ^ φ) ^ (1 / φ - 1) /
        (a * CM ^ (φ - 1) * (a * CM ^ φ + (1 - a) * CH ^ φ) ^ (1 / φ - 1)) =
      (1 - a) / a * (CH / CM) ^ (φ - 1) := by
  have hX : 0 < a * CM ^ φ + (1 - a) * CH ^ φ :=
    add_pos (mul_pos ha0 (Real.rpow_pos_of_pos hM φ))
      (mul_pos (by linarith) (Real.rpow_pos_of_pos hH φ))
  refine ⟨?_, ?_, ?_⟩
  · have hin := ((Real.hasDerivAt_rpow_const (p := φ) (Or.inl hM.ne')).const_mul a).add_const
      ((1 - a) * CH ^ φ)
    have h := hin.rpow_const (p := 1 / φ) (Or.inl hX.ne')
    convert h using 1
    field_simp
  · have hin := ((Real.hasDerivAt_rpow_const (p := φ) (Or.inl hH.ne')).const_mul
      (1 - a)).const_add (a * CM ^ φ)
    have h := hin.rpow_const (p := 1 / φ) (Or.inl hX.ne')
    convert h using 1
    field_simp
  · have hXp : 0 < (a * CM ^ φ + (1 - a) * CH ^ φ) ^ (1 / φ - 1) := Real.rpow_pos_of_pos hX _
    have hMp : 0 < CM ^ (φ - 1) := Real.rpow_pos_of_pos hM _
    rw [Real.div_rpow hH.le hM.le]
    field_simp

/-- **Problem 6.6**, part 3 (HM, p. 367): calibrating `a` so that `C_H/C_M = x` (here `1/4`) at a
relative price `p = Λ_H/Λ_M` of the home good: the marginal-rate condition
`p = ((1 − a)/a)x^{φ−1}` holds iff `a = 1/(1 + px^{1−φ})` (`a > 0`, `x > 0`). -/
theorem problem_6_6_calibrate_a {a p x φ : ℝ} (ha : 0 < a) (hx : 0 < x) :
    p = (1 - a) / a * x ^ (φ - 1) ↔ a = 1 / (1 + p * x ^ (1 - φ)) := by
  have h1 : x ^ (φ - 1) * x ^ (1 - φ) = 1 := by
    rw [← Real.rpow_add hx, show φ - 1 + (1 - φ) = 0 by ring, Real.rpow_zero]
  have hxp : 0 < x ^ (1 - φ) := Real.rpow_pos_of_pos hx _
  have hxq : 0 < x ^ (φ - 1) := Real.rpow_pos_of_pos hx _
  constructor <;> intro h
  · have hp : p * x ^ (1 - φ) = (1 - a) / a := by
      rw [h, mul_assoc, h1, mul_one]
    rw [hp]; field_simp; ring
  · have hden : 0 < 1 + p * x ^ (1 - φ) := by
      have := one_div_pos.mp (h ▸ ha); exact this
    have hpx : p * x ^ (1 - φ) = (1 - a) / a := by
      rw [h]; field_simp; ring
    calc p = p * x ^ (1 - φ) * x ^ (φ - 1) := by rw [mul_assoc, mul_comm (x ^ (1 - φ)), h1,
          mul_one]
      _ = (1 - a) / a * x ^ (φ - 1) := by rw [hpx]

/-- **Problem 6.6**, parts 1–2: with home technology `Y_H = K_H^γL_H^{1−γ}` (`Z_H = 1`), the
household's allocation conditions `Λ_Hγ Y_H/K_H = Λ_M r` (capital) and
`Λ_H(1 − γ)Y_H/L_H = Λ_M w` (labour; the two kinds of work are perfect substitutes) imply the home
factor ratio `K_H/L_H = (γ/(1 − γ))(w/r)`. -/
theorem problem_6_6_home_factor_ratio {γ ΛH ΛM YH KH LH r w : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hΛ : 0 < ΛH) (hY : 0 < YH) (hK : 0 < KH) (hL : 0 < LH) (hr : 0 < r)
    (hcap : ΛH * γ * YH / KH = ΛM * r) (hlab : ΛH * (1 - γ) * YH / LH = ΛM * w) :
    KH / LH = γ / (1 - γ) * (w / r) := by
  have h1 : (1 - γ) ≠ 0 := by linarith
  have hM : ΛM * r ≠ 0 := by
    rw [← hcap]; exact (div_pos (mul_pos (mul_pos hΛ hγ0) hY) hK).ne'
  have hM0 : ΛM ≠ 0 := left_ne_zero_of_mul hM
  field_simp at hcap hlab ⊢
  have : ΛM * (KH * (1 - γ) * r - γ * LH * w) = 0 := by
    linear_combination (-(1 - γ)) * hcap + γ * hlab
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hM0
  · linarith

/-- **Problem 6.6**, part 3: in the steady state the capital Euler equation `1 = β(1 − δ + r)`
gives `r = 1/β − 1 + δ`, and the market firm's `r = α(K_M/L_M)^{α−1}` (`Z_M = 1`) gives
`K_M/L_M = (α/r)^{1/(1−α)}`. -/
theorem problem_6_6_steady_state {α β δ r κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hr : 0 < r) (hκ : 0 < κ) :
    (1 = β * (1 - δ + r) ↔ r = 1 / β - 1 + δ) ∧
      (r = α * κ ^ (α - 1) ↔ κ = (α / r) ^ (1 / (1 - α))) := by
  refine ⟨?_, ?_⟩
  · constructor <;> intro h
    · field_simp; linarith
    · rw [h]; field_simp; ring
  · have hne : (1 - α) ≠ 0 := by linarith
    have hκ' : κ ^ (α - 1) = (κ ^ (1 - α))⁻¹ := by
      rw [← Real.rpow_neg hκ.le, neg_sub]
    have hpos : 0 < κ ^ (1 - α) := Real.rpow_pos_of_pos hκ _
    have hc : 0 < α / r := div_pos hα0 hr
    constructor <;> intro h
    · have : κ ^ (1 - α) = α / r := by
        rw [h, hκ']; field_simp
      rw [← this, ← Real.rpow_mul hκ.le, mul_one_div_cancel hne, Real.rpow_one]
    · have : κ ^ (1 - α) = α / r := by
        rw [h, ← Real.rpow_mul hc.le, one_div_mul_cancel hne, Real.rpow_one]
      rw [hκ', this]; field_simp

/-- **Problem 6.6**, part 3: calibrating `θ` from steady-state leisure. With
`u = C^{1−η}(1 − L)^{θ(1−η)}/(1 − η)` and `Λ_M = u_C ∂C/∂C_M`, the market-labour condition
`−u_L = Λ_M w`, i.e. `θC^{1−η}(1 − L)^{θ(1−η)−1} = C^{−η}(1 − L)^{θ(1−η)}C_{CM}w`, holds iff
`θ = w(1 − L)C_{CM}/C` (`C > 0`, `L < 1`, `C_{CM} = ∂C/∂C_M`). -/
theorem problem_6_6_calibrate_theta {η θ C L CCM w : ℝ} (hC : 0 < C) (hL : L < 1) :
    θ * C ^ (1 - η) * (1 - L) ^ (θ * (1 - η) - 1) =
        C ^ (-η) * (1 - L) ^ (θ * (1 - η)) * CCM * w ↔
      θ = w * (1 - L) * CCM / C := by
  have hL1 : 0 < 1 - L := by linarith
  have e1 : C ^ (1 - η) = C ^ (-η) * C := by
    rw [show 1 - η = -η + 1 by ring, Real.rpow_add_one hC.ne']
  have e2 : (1 - L) ^ (θ * (1 - η)) = (1 - L) ^ (θ * (1 - η) - 1) * (1 - L) := by
    rw [Real.rpow_sub_one hL1.ne']; field_simp
  have hpos : 0 < C ^ (-η) * (1 - L) ^ (θ * (1 - η) - 1) :=
    mul_pos (Real.rpow_pos_of_pos hC _) (Real.rpow_pos_of_pos hL1 _)
  rw [e1, e2, eq_div_iff hC.ne']
  constructor <;> intro h
  · have : C ^ (-η) * (1 - L) ^ (θ * (1 - η) - 1) * (θ * C - w * (1 - L) * CCM) = 0 := by
      linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hpos.ne'
    · linarith
  · have e : θ * (C ^ (-η) * C) * (1 - L) ^ (θ * (1 - η) - 1) =
        C ^ (-η) * (1 - L) ^ (θ * (1 - η) - 1) * (θ * C) := by ring
    rw [e, h]; ring

end HM.SimulationMethods
