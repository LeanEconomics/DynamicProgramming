/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecificLimits.Normed
import HMDifferenceEquations.MarkovChains
import HMStationaryDistributions.EasyAggregation
import HMStationaryDistributions.PrecautionaryRate

/-!
# A heterogeneous-agent model with aggregate certainty (Example 8.4.1)

Heer and Maußner (HM), §8.3 and the opening of §8.4, pp. 429–449. Households face uninsurable
unemployment risk with the employment chain (8.29)/(8.39), the budget (8.30), a borrowing limit,
and an income tax financing unemployment compensation. Proved here:

* Step 1 of Algorithm 8.4.1: employment follows (8.41) and converges geometrically to
  `L = p_ue/(1 + p_ue − p_ee)` (`eq_8_41_stationary`, `eq_8_41_converges`); with (8.39)
  `L = 1000/1087 ∈ (0.91996, 0.91997)` (`eq_8_39_employment`, reusing
  `HM.DifferenceEquations.employment_stationary`), and the expected duration of unemployment is
  `1/(1 − p_uu) = 2` (`fn22_duration`);
* the equilibrium conditions: Walras' law (8.37) follows from the budgets (8.30), the
  stationarity (8.38), the aggregates (8.36) and the government budget `T = B`
  (`eq_8_37_walras`); Step 7's tax rate `τ = (1 − L)b/(wL + rK)` balances the budget
  (`alg_8_4_1_step7`); damped updating (footnote 31) has the same fixed points (`damped_fixed_iff`);
* the initialisations of Step 2 and Step 4: the representative-agent capital
  `K = (α/(1/β − 1 + δ))^{1/(1−α)}L` (`alg_8_4_1_initial_K`, `alg_8_4_1_initial_K_value`:
  `247.56 < K < 247.66`), the calibration `b = w/4 ∈ (1.199, 1.2)` (`calibration_b_value`), and
  the perpetuity value `u(c)/(1 − β)` of constant consumption (`alg_8_4_1_initial_value`);
* the stationary rate: `β(1 + (1 − τ)r) < 1` in every stationary equilibrium with finite support
  (`example_8_4_1_beta_R_lt_one`, from `stationary_beta_R_lt_one`), so the reported equilibrium
  with `β(1 + (1 − τ)r) = 1.000016` (`example_8_4_1_printed_rate`) cannot be one; the replacement
  rate `ζ = b/((1 − τ)w) ∈ (25.57%, 25.58%)` (`replacement_rate_value`).

**Corrections.** p. 445: "the stationary interest rate is always larger" should read "smaller"
(the book's own p. 463 statement); `β(1 + (1 − τ)r) = 1.000016` is not round-off around an
equality but excluded by `example_8_4_1_beta_R_lt_one`. p. 447 writes `b = 1.299` for
`b = 1.199`. p. 439 says the representative household consists of "`L` employed workers and
`1 − L` employed workers": the latter are unemployed.
-/

namespace HM.StationaryDistributions

open Finset Filter Topology

/-! ### Step 1: stationary employment -/

/-- HM, (8.41), p. 439: `Lₜ = p_ue(1 − Lₜ₋₁) + p_ee Lₜ₋₁` has the fixed point
`L = p_ue/(1 + p_ue − p_ee)`. -/
theorem eq_8_41_stationary {pue pee : ℝ} (h : 1 + pue - pee ≠ 0) :
    pue * (1 - pue / (1 + pue - pee)) + pee * (pue / (1 + pue - pee)) =
      pue / (1 + pue - pee) := by
  field_simp
  ring

/-- HM, (8.41), p. 439: the deviation from `L` shrinks by `p_ee − p_ue` each period,
`Lₜ − L = (p_ee − p_ue)ᵗ(L₀ − L)`, so `Lₜ → L` when `|p_ee − p_ue| < 1`. -/
theorem eq_8_41_converges {pue pee : ℝ} (h : 1 + pue - pee ≠ 0) (hc : |pee - pue| < 1)
    (L : ℕ → ℝ) (hL : ∀ t, L (t + 1) = pue * (1 - L t) + pee * L t) :
    (∀ t, L t - pue / (1 + pue - pee) = (pee - pue) ^ t * (L 0 - pue / (1 + pue - pee))) ∧
      Tendsto L atTop (𝓝 (pue / (1 + pue - pee))) := by
  set Ls := pue / (1 + pue - pee) with hLs
  have hfix : pue * (1 - Ls) + pee * Ls = Ls := eq_8_41_stationary h
  have hgeo : ∀ t, L t - Ls = (pee - pue) ^ t * (L 0 - Ls) := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hL, pow_succ]
      linear_combination (pee - pue) * ih + hfix
  refine ⟨hgeo, ?_⟩
  have h0 : Tendsto (fun t => (pee - pue) ^ t * (L 0 - Ls)) atTop (𝓝 (0 * (L 0 - Ls))) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hc).mul_const _
  rw [zero_mul] at h0
  have := h0.const_add Ls
  rw [add_zero] at this
  refine this.congr fun t => ?_
  rw [← hgeo t]
  ring

/-- HM, (8.39), p. 436 and p. 439: with `p_ue = 0.5`, `p_ee = 0.9565`,
`L = 0.5/(1 + 0.5 − 0.9565) = 1000/1087 ∈ (0.91996, 0.91997)`, the second component of the
stationary distribution `(87/1087, 1000/1087)` of the chain (8.39) (states `u`, `e`). -/
theorem eq_8_39_employment :
    (0.5 : ℝ) / (1 + 0.5 - 0.9565) = 1000 / 1087 ∧ (0.91996 : ℝ) < 1000 / 1087 ∧
      (1000 / 1087 : ℝ) < 0.91997 ∧
      Matrix.vecMul ![87 / 1087, 1000 / 1087]
        (HM.DifferenceEquations.twoState (1 / 2) (435 / 10000)) =
        ![87 / 1087, 1000 / 1087] := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  exact HM.DifferenceEquations.employment_stationary.1

/-- HM, footnote 22, p. 436: an unemployment spell lasts `k + 1` periods with probability
`p_uuᵏ(1 − p_uu)`, so its expected length is `Σ(k + 1)p_uuᵏ(1 − p_uu) = 1/(1 − p_uu)`; with
`p_uu = 0.5` it is `2`. -/
theorem fn22_duration {puu : ℝ} (h0 : 0 ≤ puu) (h1 : puu < 1) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * puu ^ k * (1 - puu)) (1 / (1 - puu)) ∧
      (1 : ℝ) / (1 - 0.5) = 2 := by
  refine ⟨?_, by norm_num⟩
  have hn : ‖puu‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one hn).add (hasSum_geometric_of_lt_one h0 h1)
  have h3 := h2.mul_right (1 - puu)
  have hne : (1 - puu) ≠ 0 := by linarith
  convert h3 using 1
  · funext k; ring
  · field_simp
    ring

/-! ### Equilibrium conditions -/

/-- HM, (8.37), p. 435 (Walras' law): with a finitely supported stationary distribution `f` on
`D` (employment `ε ∈ {u, e}` = `Bool`, `true` = employed), the budgets (8.30)
`a′ = (1 + (1 − τ)r)a + (1 − τ)w·1_e + b·1_u − c`, the aggregates (8.36)
`K = Σfa`, `L = Σf1_e`, `C = Σfc`, a balanced government budget `τ(wL + rK) = (1 − L)b`
(8.34), and factor payments exhausting output `wL + (r + δ)K = Y`, the goods market clears:
`Y + (1 − δ)K = C + K`. -/
theorem eq_8_37_walras {p : Bool → Bool → ℝ} {a' c : Bool × ℝ → ℝ} {D : Finset (Bool × ℝ)}
    {f : Bool × ℝ → ℝ} {τ r w b δ Y : ℝ} (hp1 : ∀ e, ∑ e', p e e' = 1)
    (hst : IsStationaryFin p a' D f) (hf1 : ∑ x ∈ D, f x = 1)
    (hbud : ∀ x ∈ D, a' x = (1 + (1 - τ) * r) * x.2 + (if x.1 then (1 - τ) * w else b) - c x)
    (hgov : τ * (w * (∑ x ∈ D, f x * (if x.1 then 1 else 0)) + r * ∑ x ∈ D, f x * x.2) =
      (1 - ∑ x ∈ D, f x * (if x.1 then 1 else 0)) * b)
    (hY : w * (∑ x ∈ D, f x * (if x.1 then 1 else 0)) + (r + δ) * ∑ x ∈ D, f x * x.2 = Y) :
    Y + (1 - δ) * ∑ x ∈ D, f x * x.2 = ∑ x ∈ D, f x * c x + ∑ x ∈ D, f x * x.2 := by
  have hKs : ∑ x ∈ D, f x * x.2 = ∑ x ∈ D, f x * a' x := by
    rw [hst Prod.snd]
    refine sum_congr rfl fun x _ => ?_
    simp only [← sum_mul, hp1, one_mul]
  have hinc : ∀ x ∈ D, f x * a' x = (1 + (1 - τ) * r) * (f x * x.2) +
      ((1 - τ) * w - b) * (f x * (if x.1 then 1 else 0)) + b * f x - f x * c x := fun x hx => by
    rw [hbud x hx]
    cases x.1 <;> simp <;> ring
  have hsum : ∑ x ∈ D, f x * a' x = (1 + (1 - τ) * r) * ∑ x ∈ D, f x * x.2 +
      ((1 - τ) * w - b) * ∑ x ∈ D, f x * (if x.1 then (1 : ℝ) else 0) + b -
      ∑ x ∈ D, f x * c x := by
    rw [sum_congr rfl hinc]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hf1, mul_one]
  rw [← hY]
  linear_combination (-1 : ℝ) * hKs + (-1 : ℝ) * hsum + hgov

/-- HM, Algorithm 8.4.1, Step 7, p. 438: given `(K, L, w, r)`, the tax rate
`τ = (1 − L)b/(wL + rK)` balances the government budget `T = τ(wL + rK) = (1 − L)b = B`. -/
theorem alg_8_4_1_step7 {L K w r b : ℝ} (h : w * L + r * K ≠ 0) :
    (1 - L) * b / (w * L + r * K) * (w * L + r * K) = (1 - L) * b :=
  div_mul_cancel₀ _ h

/-- HM, footnote 31, p. 448 (and the damping of §8.5.2, p. 462): the damped update
`x ↦ φT(x) + (1 − φ)x` has the same fixed points as `T` when `φ ≠ 0`. -/
theorem damped_fixed_iff {X : Type*} (T : X → ℝ) (x : X) (y : ℝ) {φ : ℝ} (hφ : φ ≠ 0) :
    φ * T x + (1 - φ) * y = y ↔ T x = y := by
  constructor
  · intro h
    have : φ * (T x - y) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hφ
    · linarith
  · intro h; rw [h]; ring

/-- HM, p. 439: the initial capital stock of Algorithm 8.4.1 is the steady state of the
representative-agent economy: `1 = β(1 + r)` and `r = α(L/K)^{1−α} − δ` give
`K = (α/(1/β − 1 + δ))^{1/(1−α)}L`. -/
theorem alg_8_4_1_initial_K {α β δ K L : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hK : 0 < K) (hL : 0 < L) (hr : 1 / β - 1 = α * (L / K) ^ (1 - α) - δ) :
    K = (α / (1 / β - 1 + δ)) ^ (1 / (1 - α)) * L := by
  rw [gp_steady_capital hα1 hK hL hr hα0]
  ring

/-- HM, p. 439, printed numbers: with `α = 0.36`, `β = 0.995`, `δ = 0.005` and
`L = 1000/1087`, `(α/(1/β − 1 + δ))^{1/(1−α)}L ∈ (247.56, 247.66)` (printed `247.62`). -/
theorem alg_8_4_1_initial_K_value :
    (247.56 : ℝ) < (0.36 / (1 / 0.995 - 1 + 0.005)) ^ (1 / (1 - 0.36) : ℝ) * (1000 / 1087) ∧
    (0.36 / (1 / 0.995 - 1 + 0.005) : ℝ) ^ (1 / (1 - 0.36) : ℝ) * (1000 / 1087) < 247.66 := by
  set y : ℝ := (0.36 / (1 / 0.995 - 1 + 0.005)) ^ (1 / (1 - 0.36) : ℝ) with hy
  have hb : (0 : ℝ) < 0.36 / (1 / 0.995 - 1 + 0.005) := by norm_num
  have hy0 : 0 < y := Real.rpow_pos_of_pos hb _
  have hy16 : y ^ (16 : ℕ) = (0.36 / (1 / 0.995 - 1 + 0.005) : ℝ) ^ (25 : ℕ) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    norm_num
  have hlo : 269.1 < y := by
    by_contra h
    have := pow_le_pow_left₀ hy0.le (not_lt.1 h) 16
    rw [hy16] at this
    norm_num at this
  have hhi : y < 269.2 := by
    by_contra h
    have := pow_le_pow_left₀ (by norm_num) (not_lt.1 h) 16
    rw [hy16] at this
    norm_num at this
  constructor <;> nlinarith

/-- HM, p. 436, calibration: `b` is one fourth of the representative-agent wage
`w = (1 − α)(K/L)^α` with `K/L = (α/(1/β − 1 + δ))^{1/(1−α)}`; at the calibration
`b ∈ (1.199, 1.2)`, so the `b = 1.299` of p. 447 is a misprint for `1.199`. -/
theorem calibration_b_value :
    (1.199 : ℝ) < (1 - 0.36) * ((0.36 / (1 / 0.995 - 1 + 0.005)) ^ (1 / (1 - 0.36) : ℝ)) ^
      (0.36 : ℝ) / 4 ∧
    (1 - 0.36) * ((0.36 / (1 / 0.995 - 1 + 0.005) : ℝ) ^ (1 / (1 - 0.36) : ℝ)) ^
      (0.36 : ℝ) / 4 < 1.2 := by
  have hb : (0 : ℝ) < 0.36 / (1 / 0.995 - 1 + 0.005) := by norm_num
  set z : ℝ := ((0.36 / (1 / 0.995 - 1 + 0.005) : ℝ) ^ (1 / (1 - 0.36) : ℝ)) ^ (0.36 : ℝ)
    with hz
  have hz0 : 0 < z := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hb _) _
  have hz16 : z ^ (16 : ℕ) = (0.36 / (1 / 0.995 - 1 + 0.005) : ℝ) ^ (9 : ℕ) := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg hb.le _),
      ← Real.rpow_mul hb.le]
    norm_num
  have hlo : 1199 / 160 < z := by
    by_contra h
    have := pow_le_pow_left₀ hz0.le (not_lt.1 h) 16
    rw [hz16] at this
    norm_num at this
  have hhi : z < 7.5 := by
    by_contra h
    have := pow_le_pow_left₀ (by norm_num) (not_lt.1 h) 16
    rw [hz16] at this
    norm_num at this
  constructor <;> nlinarith

/-- HM, p. 440: the initial value function of Step 4 is the value of consuming `c` forever,
`Σβᵗu(c) = u(c)/(1 − β)`. -/
theorem alg_8_4_1_initial_value {β u : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) :
    HasSum (fun t : ℕ => β ^ t * u) (1 / (1 - β) * u) := by
  have := (hasSum_geometric_of_lt_one h0 h1).mul_right u
  rwa [one_div]

/-! ### The stationary interest rate -/

/-- HM, p. 445 corrected (p. 463): in Example 8.4.1 every stationary equilibrium with finitely
supported distribution has `β(1 + (1 − τ)r) < 1`: employment `true`, unemployment `false`,
net incomes `(1 − τ)w ≠ b`, budget (8.30), positive transition probabilities as in (8.39),
and the Euler inequality (8.31) for `u′`. -/
theorem example_8_4_1_beta_R_lt_one {p : Bool → Bool → ℝ} {a' c : Bool × ℝ → ℝ}
    {D : Finset (Bool × ℝ)} {f : Bool × ℝ → ℝ} {μ : ℝ → ℝ} {β τ r w b : ℝ}
    (hp : ∀ e e', 0 < p e e') (hp1 : ∀ e, ∑ e', p e e' = 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hf : ∀ x ∈ D, 0 < f x) (hD : D.Nonempty) (hst : IsStationaryFin p a' D f)
    (hbud : ∀ x ∈ D, a' x = (1 + (1 - τ) * r) * x.2 + (if x.1 then (1 - τ) * w else b) - c x)
    (hc : ∀ x ∈ D, 0 < c x) (hμ : ∀ x, 0 < x → 0 < μ x) (hinj : Set.InjOn μ (Set.Ioi 0))
    (heul : ∀ x ∈ D, β * (1 + (1 - τ) * r) * ∑ e', p x.1 e' * μ (c (e', a' x)) ≤ μ (c x))
    (hwb : (1 - τ) * w ≠ b) :
    β * (1 + (1 - τ) * r) < 1 :=
  stationary_beta_R_lt_one (y := fun e => if e then (1 - τ) * w else b) (κ := 1) hp hp1 hβ0 hβ1
    hf hD hst (fun x hx => by rw [hbud x hx]; ring) hc hμ hinj heul
    ⟨true, false, by simpa using hwb⟩

/-- HM, p. 445, printed numbers: `β = 0.995`, `τ = 1.724%` (`1 − τ = 0.98276`), `r = 0.513%`
give `β(1 + (1 − τ)r) > 1`, which `example_8_4_1_beta_R_lt_one` excludes; and
`1/(1 + (1 − τ)r) ∈ (0.99498, 0.99499)`. -/
theorem example_8_4_1_printed_rate :
    1 < (0.995 : ℝ) * (1 + 0.98276 * 0.00513) ∧
      (0.99498 : ℝ) < 1 / (1 + 0.98276 * 0.00513) ∧
      (1 : ℝ) / (1 + 0.98276 * 0.00513) < 0.99499 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- HM, p. 445, printed numbers: the replacement rate `ζ = b/((1 − τ)w)` with `b = 1.199`,
`1 − τ = 0.98276`, `w = 4.770` lies in `(25.57%, 25.58%)` (printed `25.58%`). -/
theorem replacement_rate_value :
    (0.2557 : ℝ) < 1.199 / (0.98276 * 4.770) ∧ (1.199 : ℝ) / (0.98276 * 4.770) < 0.2558 := by
  constructor <;> norm_num

end HM.StationaryDistributions
