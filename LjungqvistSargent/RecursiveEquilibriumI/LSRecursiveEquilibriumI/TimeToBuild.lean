/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Matrix.Mul

/-!
# Equilibrium human capital accumulation: time to build

Ljungqvist and Sargent (LS), §7.4, pp. 232–234, equations (7.4.1)–(7.4.6).

A stock `K` depreciates at rate `1 − δ` and receives an inflow `q_s` (`stock`):
`K_{s+1} = δK_s + q_s`. With a time-to-build lag `L`, the inflow at `s ≥ L` is the decision
`n_{s−L}` and the first `L` inflows are given (`inflow`, `ttbStock`). For the schooling model
(7.4.1), `N_{t+1} = δN_t + n_{t−3}`, so `L = 3`; §7.5 uses `L = 0` and `L = 2`.

* (7.4.1) and the planner's state `X_t = [θ_t, N_{t+3}]`: `N_{t+4} = δN_{t+3} + n_t`
  (`eq_7_4_1`), and the AR(1) forecast `θ_{t+j} = ρʲθ_t + σ∑ρ^{j−1−i}ε_{t+1+i}`
  (`eq_7_4_1_theta`).
* **(7.4.5), corrected**: for `j ≥ 3`,
  `N_{t+j} = δ^{j−3}N_{t+3} + ∑_{i=0}^{j−4} δ^{j−4−i}n_{t+i}` (`eq_7_4_5`). The book prints
  `N_{t+1}` for `N_{t+3}` and `δ^{j−3}` for the coefficient `δ^{j−5}` of `n_{t+1}`; both are false
  (`eq_7_4_5_printed_false`, `eq_7_4_5_coeff`).
* The marginal value of an entrant: raising `n_t` by `ε` raises `∑βˢw_sN_s` by
  `εβᵗ·β⁴∑_j(βδ)ʲw_{t+j+4}` (`ttb_pv_perturb`, `eq_7_4_5_deriv`); this is the book's formula
  for the date-`t` value, discounted to date 0.
* The firm's first-order condition (7.4.3) `w_t = f₁ − f₂N_t + θ_t` characterises its optimum
  (`eq_7_4_3`); the household's (7.4.6) `n_t = d⁻¹β⁴∑(βδ)ʲw_{t+j+4}` is necessary for its optimum
  (`eq_7_4_6`), with a proved instance (`hh_optimal_zero_wage`).
* The shadow wage `w̃_t = f₁ − f₂N_t + θ_t` is affine, not linear, in
  `X̃_t = [θ_t, N_t, n_{t−1}, n_{t−2}, n_{t−3}]`: `w̃_t = S_wX̃_t` needs a constant in the state
  when `f₁ ≠ 0` (`eq_7_4_2_shadow_affine`).

**Departure.** The text's problems are stochastic, with `E_t`. We work with a given (perfect
foresight) wage sequence; by certainty equivalence (LS §5.3) the linear first-order conditions
hold with `w_{t+j}` replaced by `E_tw_{t+j}`.
-/

namespace LS.RecursiveEquilibriumI

open Filter Topology

/-- A stock with inflows: `K_0 = K₀`, `K_{s+1} = δK_s + q_s`. -/
noncomputable def stock (δ K0 : ℝ) (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => K0
  | s + 1 => δ * stock δ K0 q s + q s

/-- The inflow with time-to-build lag `L`: the given `pre_s` for `s < L`, the decision `n_{s−L}`
for `s ≥ L`. -/
def inflow (L : ℕ) (pre n : ℕ → ℝ) (s : ℕ) : ℝ := if s < L then pre s else n (s - L)

/-- The stock with lag `L`: `K_{s+1} = δK_s + n_{s−L}`. -/
noncomputable def ttbStock (δ K0 : ℝ) (L : ℕ) (pre n : ℕ → ℝ) : ℕ → ℝ :=
  stock δ K0 (inflow L pre n)

/-- `K_{a+k} = δᵏK_a + ∑_{i<k} δ^{k−1−i}q_{a+i}`. -/
theorem stock_shift (δ K0 : ℝ) (q : ℕ → ℝ) (a k : ℕ) :
    stock δ K0 q (a + k) = δ ^ k * stock δ K0 q a +
      ∑ i ∈ Finset.range k, δ ^ (k - 1 - i) * q (a + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc]
    change δ * stock δ K0 q (a + k) + q (a + k) = _
    rw [ih, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have : ∀ i ∈ Finset.range k, δ * (δ ^ (k - 1 - i) * q (a + i)) =
        δ ^ (k + 1 - 1 - i) * q (a + i) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [← mul_assoc, ← pow_succ']
      congr 2
      omega
    rw [Finset.sum_congr rfl this]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, pow_succ]
    ring

/-- LS, (7.4.1), p. 232: the law `N_{t+4} = δN_{t+3} + n_t` (`L = 3`): the second component of
the planner's state `X_t = [θ_t, N_{t+3}]` moves linearly with the control `n_t`. -/
theorem eq_7_4_1 (δ N0 : ℝ) (pre n : ℕ → ℝ) (t : ℕ) :
    ttbStock δ N0 3 pre n (t + 4) = δ * ttbStock δ N0 3 pre n (t + 3) + n t := by
  change δ * ttbStock δ N0 3 pre n (t + 3) + inflow 3 pre n (t + 3) = _
  simp [inflow]

/-- LS, (7.4.1), p. 232: the shock `θ_{t+1} = ρθ_t + σε_{t+1}` satisfies
`θ_{t+j} = ρʲθ_t + σ∑_{i<j} ρ^{j−1−i}ε_{t+1+i}`, so its forecast from `t` is `ρʲθ_t` when the
shocks have mean zero. -/
theorem eq_7_4_1_theta (ρ σ : ℝ) (θ ε : ℕ → ℝ) (hθ : ∀ t, θ (t + 1) = ρ * θ t + σ * ε (t + 1))
    (t j : ℕ) :
    θ (t + j) = ρ ^ j * θ t + σ * ∑ i ∈ Finset.range j, ρ ^ (j - 1 - i) * ε (t + 1 + i) := by
  have hst : ∀ s, θ s = stock ρ (θ 0) (fun s => σ * ε (s + 1)) s := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => rw [hθ, ih]; rfl
  rw [hst, hst t, stock_shift, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show t + i + 1 = t + 1 + i by ring]
  ring

/-- LS, (7.4.5), p. 233, **corrected**: for `j = k + 3 ≥ 3`,
`N_{t+j} = δ^{j−3}N_{t+3} + ∑_{i=0}^{j−4} δ^{j−4−i}n_{t+i}`. -/
theorem eq_7_4_5 (δ N0 : ℝ) (pre n : ℕ → ℝ) (t k : ℕ) :
    ttbStock δ N0 3 pre n (t + 3 + k) = δ ^ k * ttbStock δ N0 3 pre n (t + 3) +
      ∑ i ∈ Finset.range k, δ ^ (k - 1 - i) * n (t + i) := by
  rw [ttbStock, stock_shift]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inflow, show ¬ (t + 3 + i < 3) by omega, ↓reduceIte,
    show t + 3 + i - 3 = t + i by omega]

/-- LS, (7.4.5), p. 233, **as printed, false**: the printed leading term `δ^{j−3}N_{t+1}` is
wrong. With `δ = 1/2`, `N₀ = 1` and no entrants, `N₄ = 1/16` while the printed formula gives
`δN₁ = 1/4` (`t = 0`, `j = 4`). -/
theorem eq_7_4_5_printed_false :
    ttbStock (1 / 2) 1 3 0 0 (0 + 4) ≠ (1 / 2) ^ (4 - 3) * ttbStock (1 / 2) 1 3 0 0 (0 + 1) +
      ∑ i ∈ Finset.range (4 - 3), (1 / 2 : ℝ) ^ (4 - 4 - i) * (0 : ℕ → ℝ) (0 + i) := by
  norm_num [ttbStock, stock, inflow]

/-- Perturbing the inflow at `i₀` by `ε` raises `K_s` by `εδ^{s−1−i₀}` for `s > i₀`. -/
theorem stock_perturb (δ K0 : ℝ) (q : ℕ → ℝ) (i0 : ℕ) (ε : ℝ) (s : ℕ) :
    stock δ K0 (Function.update q i0 (q i0 + ε)) s =
      stock δ K0 q s + ε * (if i0 < s then δ ^ (s - 1 - i0) else 0) := by
  induction s with
  | zero => simp [stock]
  | succ s ih =>
    change δ * stock δ K0 (Function.update q i0 (q i0 + ε)) s +
      Function.update q i0 (q i0 + ε) s = δ * stock δ K0 q s + q s + _
    rw [ih]
    rcases lt_trichotomy s i0 with h | h | h
    · rw [Function.update_of_ne h.ne]
      simp only [show ¬ i0 < s by omega, show ¬ i0 < s + 1 by omega, ↓reduceIte]
      ring
    · subst h
      simp only [Function.update_self, lt_irrefl, ↓reduceIte, lt_add_iff_pos_right,
        Nat.lt_one_iff, pos_of_gt, show s + 1 - 1 - s = 0 by omega, pow_zero]
      ring
    · rw [Function.update_of_ne h.ne']
      simp only [h, show i0 < s + 1 by omega, ↓reduceIte]
      rw [show s + 1 - 1 - i0 = s - 1 - i0 + 1 by omega, pow_succ]
      ring

/-- Perturbing the decision `n_t` by `ε` perturbs the lagged inflow at `t + L`. -/
theorem inflow_update (L : ℕ) (pre n : ℕ → ℝ) (t : ℕ) (ε : ℝ) :
    inflow L pre (Function.update n t (n t + ε)) =
      Function.update (inflow L pre n) (t + L) (inflow L pre n (t + L) + ε) := by
  funext s
  by_cases hs : s = t + L
  · subst hs
    simp [inflow]
  · rw [Function.update_of_ne hs]
    simp only [inflow]
    split_ifs with h
    · rfl
    · rw [Function.update_of_ne (by omega)]

/-- With lag `L`, raising `n_t` by `ε` raises `K_s` by `εδ^{s−1−t−L}` for `s > t + L`. -/
theorem ttb_perturb (δ K0 : ℝ) (L : ℕ) (pre n : ℕ → ℝ) (t : ℕ) (ε : ℝ) (s : ℕ) :
    ttbStock δ K0 L pre (Function.update n t (n t + ε)) s = ttbStock δ K0 L pre n s +
      ε * (if t + L < s then δ ^ (s - 1 - (t + L)) else 0) := by
  rw [ttbStock, inflow_update, stock_perturb]
  rfl

/-- LS, (7.4.5), p. 233: the coefficient of `n_{t+1}` in `N_{t+j}` is `δ^{j−5}`, not the printed
`δ^{j−3}`: raising `n_1` by one raises `N_5` by `δ⁰ = 1` (`t = 0`, `j = 5`), while the printed
coefficient is `δ²`, which differs from `1` for `δ ∈ (0, 1)`. -/
theorem eq_7_4_5_coeff (δ N0 : ℝ) (pre n : ℕ → ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ttbStock δ N0 3 pre (Function.update n 1 (n 1 + 1)) 5 - ttbStock δ N0 3 pre n 5 = δ ^ (5 - 5)
      ∧ δ ^ (5 - 3) ≠ δ ^ (5 - 5) := by
  refine ⟨?_, ?_⟩
  · rw [ttb_perturb]; norm_num
  · rw [show 5 - 3 = 2 from rfl, show 5 - 5 = 0 from rfl, pow_zero]
    exact ne_of_lt (by nlinarith)

/-- The marginal value of a decision (LS p. 233): raising `n_t` by `ε` raises `∑ βˢw_sK_s` by
`εβ^{t+L+1}∑_k (βδ)ᵏw_{t+L+1+k}`, given the summability of both series. -/
theorem ttb_pv_perturb {β δ K0 : ℝ} {L : ℕ} {pre n w : ℕ → ℝ} (t : ℕ) (ε : ℝ)
    (hS : Summable fun s => β ^ s * w s * ttbStock δ K0 L pre n s)
    (hD : Summable fun k => (β * δ) ^ k * w (t + L + 1 + k)) :
    Summable (fun s => β ^ s * w s * ttbStock δ K0 L pre (Function.update n t (n t + ε)) s) ∧
    ∑' s, β ^ s * w s * ttbStock δ K0 L pre (Function.update n t (n t + ε)) s =
      ∑' s, β ^ s * w s * ttbStock δ K0 L pre n s +
        ε * (β ^ (t + L + 1) * ∑' k, (β * δ) ^ k * w (t + L + 1 + k)) := by
  set c : ℕ → ℝ := fun s => β ^ s * w s * (if t + L < s then δ ^ (s - 1 - (t + L)) else 0)
  have hshift : (fun k => c (k + (t + L + 1))) =
      fun k => β ^ (t + L + 1) * ((β * δ) ^ k * w (t + L + 1 + k)) := by
    funext k
    simp only [c, show t + L < k + (t + L + 1) by omega, ↓reduceIte]
    rw [show k + (t + L + 1) - 1 - (t + L) = k by omega,
      show k + (t + L + 1) = t + L + 1 + k by ring, pow_add, mul_pow]
    ring
  have hc : Summable c := by
    refine (summable_nat_add_iff (t + L + 1)).1 ?_
    rw [hshift]; exact hD.mul_left _
  have hc0 : ∑ i ∈ Finset.range (t + L + 1), c i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [c, show ¬ (t + L < i) by have := Finset.mem_range.1 hi; omega, ↓reduceIte,
        mul_zero]
  have htc : ∑' s, c s = β ^ (t + L + 1) * ∑' k, (β * δ) ^ k * w (t + L + 1 + k) := by
    rw [← hc.sum_add_tsum_nat_add (t + L + 1), hc0, zero_add, hshift, tsum_mul_left]
  have hterm : (fun s => β ^ s * w s * ttbStock δ K0 L pre (Function.update n t (n t + ε)) s) =
      fun s => β ^ s * w s * ttbStock δ K0 L pre n s + ε * c s := by
    funext s; rw [ttb_perturb]; simp only [c]; ring
  rw [hterm]
  refine ⟨hS.add (hc.mul_left ε), ?_⟩
  rw [hS.tsum_add (hc.mul_left ε), tsum_mul_left, htc]

/-- LS, p. 233: `∂(∑ βʲw_{t+j}N_{t+j})/∂n_t = β⁴∑_j (βδ)ʲw_{t+j+4}`, stated for the date-0 value
`∑ βˢw_sN_s`, whose derivative in `n_t` is `βᵗ` times the book's expression. -/
theorem eq_7_4_5_deriv {β δ N0 : ℝ} {pre n w : ℕ → ℝ} (t : ℕ)
    (hS : Summable fun s => β ^ s * w s * ttbStock δ N0 3 pre n s)
    (hD : Summable fun k => (β * δ) ^ k * w (t + 3 + 1 + k)) :
    HasDerivAt (fun ε => ∑' s, β ^ s * w s * ttbStock δ N0 3 pre (Function.update n t (n t + ε)) s)
      (β ^ t * (β ^ 4 * ∑' k, (β * δ) ^ k * w (t + k + 4))) 0 := by
  have hf : (fun ε => ∑' s, β ^ s * w s * ttbStock δ N0 3 pre (Function.update n t (n t + ε)) s) =
      fun ε => ∑' s, β ^ s * w s * ttbStock δ N0 3 pre n s +
        ε * (β ^ (t + 3 + 1) * ∑' k, (β * δ) ^ k * w (t + 3 + 1 + k)) :=
    funext fun ε => (ttb_pv_perturb t ε hS hD).2
  rw [hf]
  have e : β ^ (t + 3 + 1) * ∑' k, (β * δ) ^ k * w (t + 3 + 1 + k) =
      β ^ t * (β ^ 4 * ∑' k, (β * δ) ^ k * w (t + k + 4)) := by
    rw [show t + 3 + 1 = t + 4 by ring, pow_add]
    simp only [show ∀ k, t + 4 + k = t + k + 4 from fun k => by ring]
    ring
  rw [← e]
  set C := β ^ (t + 3 + 1) * ∑' k, (β * δ) ^ k * w (t + 3 + 1 + k)
  have h := ((hasDerivAt_id' (0 : ℝ)).mul_const C).const_add
    (∑' s, β ^ s * w s * ttbStock δ N0 3 pre n s)
  rw [one_mul] at h
  exact h

/-- LS, (7.4.3), p. 233: the firm's period problem `max_N (f₁ + θ)N − (f₂/2)N² − wN` (`f₂ > 0`) is
solved by `N` iff `w = f₁ − f₂N + θ`, the inverse demand for labor. -/
theorem eq_7_4_3 {f1 f2 θ w N : ℝ} (hf2 : 0 < f2) :
    (∀ N', (f1 + θ) * N' - f2 / 2 * N' ^ 2 - w * N' ≤ (f1 + θ) * N - f2 / 2 * N ^ 2 - w * N) ↔
      w = f1 - f2 * N + θ := by
  constructor
  · intro h
    have h1 := h (N + (f1 - f2 * N + θ - w) / f2)
    have h2 : (f1 + θ) * (N + (f1 - f2 * N + θ - w) / f2) -
        f2 / 2 * (N + (f1 - f2 * N + θ - w) / f2) ^ 2 - w * (N + (f1 - f2 * N + θ - w) / f2) =
        (f1 + θ) * N - f2 / 2 * N ^ 2 - w * N + (f1 - f2 * N + θ - w) ^ 2 / (2 * f2) := by
      field_simp; ring
    rw [h2] at h1
    have h3 : (f1 - f2 * N + θ - w) ^ 2 / (2 * f2) ≤ 0 := by linarith
    have h5 : 0 ≤ (f1 - f2 * N + θ - w) ^ 2 / (2 * f2) := by positivity
    have h4 := le_antisymm h3 h5
    rw [div_eq_zero_iff] at h4
    rcases h4 with h4 | h4
    · have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h4
      linarith
    · linarith
  · intro hw N'
    subst hw
    nlinarith [mul_nonneg hf2.le (sq_nonneg (N' - N))]

/-- The household's objective (7.4.4) (perfect foresight): `∑ βˢ(w_sN_s − (d/2)n_s²)`, with
`N` the stock (7.4.1) built from the entrants `n` (lag 3, pre-sample inflows `pre`). -/
noncomputable def hhObj (β δ d N0 : ℝ) (pre w n : ℕ → ℝ) : ℝ :=
  ∑' s, β ^ s * (w s * ttbStock δ N0 3 pre n s - d / 2 * n s ^ 2)

/-- The entrants `n*` are optimal for the household: no entrant plan with summable objective
does better. -/
def HHOptimal (β δ d N0 : ℝ) (pre w ns : ℕ → ℝ) : Prop :=
  ∀ n : ℕ → ℝ, Summable (fun s => β ^ s * (w s * ttbStock δ N0 3 pre n s - d / 2 * n s ^ 2)) →
    hhObj β δ d N0 pre w n ≤ hhObj β δ d N0 pre w ns

/-- LS, (7.4.6), p. 234: the household's first-order condition
`n_t = d⁻¹β⁴∑_j (βδ)ʲw_{t+j+4}` is necessary for an optimum with summable objective. -/
theorem eq_7_4_6 {β δ d N0 : ℝ} {pre w ns : ℕ → ℝ} (hβ : 0 < β) (hd : 0 < d)
    (hopt : HHOptimal β δ d N0 pre w ns)
    (hS : Summable fun s => β ^ s * w s * ttbStock δ N0 3 pre ns s)
    (hn : Summable fun s => β ^ s * ns s ^ 2)
    (hD : ∀ t, Summable fun k => (β * δ) ^ k * w (t + 3 + 1 + k)) (t : ℕ) :
    ns t = d⁻¹ * (β ^ 4 * ∑' k, (β * δ) ^ k * w (t + 3 + 1 + k)) := by
  set D := β ^ 4 * ∑' k, (β * δ) ^ k * w (t + 3 + 1 + k)
  set ε := (D - d * ns t) / d
  set n := Function.update ns t (ns t + ε)
  obtain ⟨hS', hpv⟩ := ttb_pv_perturb (pre := pre) t ε hS (hD t)
  have hsq : ∀ s, β ^ s * n s ^ 2 = β ^ s * ns s ^ 2 +
      (if s = t then β ^ t * ((ns t + ε) ^ 2 - ns t ^ 2) else 0) := by
    intro s
    by_cases h : s = t
    · subst h; simp [n]; ring
    · simp [n, h]
  have hfin : Summable fun s => (if s = t then β ^ t * ((ns t + ε) ^ 2 - ns t ^ 2) else 0) :=
    summable_of_ne_finset_zero (s := {t}) fun s hs => by simp at hs; simp [hs]
  have hn' : Summable fun s => β ^ s * n s ^ 2 := by
    simp only [hsq]; exact hn.add hfin
  have hobj : ∀ m : ℕ → ℝ, Summable (fun s => β ^ s * w s * ttbStock δ N0 3 pre m s) →
      Summable (fun s => β ^ s * m s ^ 2) →
      Summable (fun s => β ^ s * (w s * ttbStock δ N0 3 pre m s - d / 2 * m s ^ 2)) ∧
      hhObj β δ d N0 pre w m = ∑' s, β ^ s * w s * ttbStock δ N0 3 pre m s -
        d / 2 * ∑' s, β ^ s * m s ^ 2 := by
    intro m h1 h2
    have e : (fun s => β ^ s * (w s * ttbStock δ N0 3 pre m s - d / 2 * m s ^ 2)) =
        fun s => β ^ s * w s * ttbStock δ N0 3 pre m s - d / 2 * (β ^ s * m s ^ 2) := by
      funext s; ring
    refine ⟨by rw [e]; exact h1.sub (h2.mul_left _), ?_⟩
    rw [hhObj, e, h1.tsum_sub (h2.mul_left _), tsum_mul_left]
  obtain ⟨hs1, ho1⟩ := hobj n hS' hn'
  obtain ⟨-, ho2⟩ := hobj ns hS hn
  have hle := hopt n hs1
  rw [ho1, ho2, hpv] at hle
  have htsq : ∑' s, β ^ s * n s ^ 2 = ∑' s, β ^ s * ns s ^ 2 +
      β ^ t * ((ns t + ε) ^ 2 - ns t ^ 2) := by
    rw [tsum_congr hsq, hn.tsum_add hfin, tsum_ite_eq]
  rw [htsq] at hle
  -- the gain is `βᵗ(D − dn_t)²/(2d) ≤ 0`
  have hbt : 0 < β ^ t := pow_pos hβ t
  have hgain : ε * (β ^ (t + 3 + 1) * ∑' k, (β * δ) ^ k * w (t + 3 + 1 + k)) -
      d / 2 * (β ^ t * ((ns t + ε) ^ 2 - ns t ^ 2)) = β ^ t * (D - d * ns t) ^ 2 / (2 * d) := by
    simp only [ε, D, pow_add]
    field_simp
    ring
  have h0 : β ^ t * (D - d * ns t) ^ 2 / (2 * d) ≤ 0 := by linarith
  have h0' : 0 ≤ β ^ t * (D - d * ns t) ^ 2 / (2 * d) := by positivity
  have h1 := le_antisymm h0 h0'
  rw [div_eq_zero_iff, mul_eq_zero] at h1
  have h2 : D = d * ns t := by
    rcases h1 with (h | h) | h
    · exact absurd h hbt.ne'
    · have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h
      linarith
    · linarith
  field_simp
  linarith

/-- A proved instance of household optimality: with zero wages, no entrants is optimal (and
(7.4.6) gives `n_t = 0`). -/
theorem hh_optimal_zero_wage {β δ d N0 : ℝ} (hβ : 0 ≤ β) (hd : 0 ≤ d) (pre : ℕ → ℝ) :
    HHOptimal β δ d N0 pre 0 0 := by
  intro n hn
  simp only [hhObj, Pi.zero_apply, zero_mul, zero_sub, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, sub_zero, tsum_zero]
  refine tsum_nonpos fun s => ?_
  have := mul_nonneg (pow_nonneg hβ s) (mul_nonneg hd (sq_nonneg (n s)))
  nlinarith

/-- LS, p. 233: the shadow wage `w̃ = f₁ − f₂N_t + θ_t` is affine in
`X̃_t = [θ_t, N_t, n_{t−1}, n_{t−2}, n_{t−3}]`; when `f₁ ≠ 0` no selector `S_w` gives
`w̃_t = S_wX̃_t` without a constant in the state. -/
theorem eq_7_4_2_shadow_affine {f1 f2 : ℝ} (hf1 : f1 ≠ 0) :
    ¬ ∃ Sw : Fin 5 → ℝ, ∀ X : Fin 5 → ℝ, Sw ⬝ᵥ X = f1 - f2 * X 1 + X 0 := by
  rintro ⟨Sw, h⟩
  have := h 0
  simp at this
  exact hf1 this.symm

end LS.RecursiveEquilibriumI
