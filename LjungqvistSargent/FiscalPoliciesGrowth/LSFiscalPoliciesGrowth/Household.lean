/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import EulerTransversality

/-!
# The household: no-arbitrage, user cost and first-order conditions (LS §11.5, pp. 399–402)

* (11.5.1): the finite-horizon rearrangement of the budget (11.2.4) that collects capital terms
  (`eq_11_5_1_capital`, `eq_11_5_1`).
* (11.5.2): if the household's wealth is bounded above over all (finitely supported) capital
  plans, every arbitrage coefficient vanishes, `q_t/q_{t+1} = (1 − τ_{k,t+1})(η_{t+1} − δ) + 1`
  (`eq_11_5_2`); conversely, under (11.5.2) wealth does not depend on the capital plan
  (`hh_capital_indifferent`).
* (11.5.4): the user cost of capital (`eq_11_5_4`, `eq_11_5_4_rate`); (11.5.3): the terminal
  condition in terms of marginal utility (`eq_11_5_3`).
* (11.5.5a)/(11.5.6): in the consumption problem with wealth `W` and prices
  `p_t = q_t(1 + τ_{ct})`, an interior optimum has `βᵗu'(c_t) = μp_t` for one `μ`
  (`eq_11_5_5a`, `eq_11_5_6b`); conversely with concave `u` these conditions and a binding
  budget are sufficient (`hh_foc_sufficient`), with a log-utility instance (`hh_log_instance`).
* (11.5.5b): the labour condition, with equality in the interior and the inequality at the
  corner `n_t = 1` (`eq_11_5_5b_interior`, `eq_11_5_5b_corner`).
-/

namespace LS.FiscalPoliciesGrowth

open Finset Filter Topology

/-- **(11.2.3)** (LS, p. 393): eliminating gross investment `x_t` from (11.2.2a)–(11.2.2b),
`g_t + c_t + x_t ≤ F(k_t, n_t)` with `k_{t+1} = (1 − δ)k_t + x_t` is
`g_t + c_t + k_{t+1} ≤ F(k_t, n_t) + (1 − δ)k_t`. -/
theorem eq_11_2_3 {δ g c x k k1 Fkn : ℝ} (hx : k1 = (1 - δ) * k + x) :
    g + c + x ≤ Fkn ↔ g + c + k1 ≤ Fkn + (1 - δ) * k := by
  rw [hx]
  constructor <;> intro h <;> linarith

/-- The time-`t` gross value of a unit of capital, `[(1 − τ_{kt})(η_t − δ) + 1]q_t`
(LS, (11.5.1), p. 399). -/
def hhGross (δ : ℝ) (q τk η : ℕ → ℝ) (t : ℕ) : ℝ := ((1 - τk t) * (η t - δ) + 1) * q t

/-- **(11.5.1)**, capital terms (LS, p. 399): over dates `0, …, T`, the after-tax rentals plus
undepreciated capital minus purchases of capital equal
`[(1 − τ_{k0})(η₀ − δ) + 1]q₀k₀ + ∑_{t=1}^{T} ([(1 − τ_{kt})(η_t − δ) + 1]q_t − q_{t−1})k_t`
`− q_T k_{T+1}`. -/
theorem eq_11_5_1_capital (δ : ℝ) (q τk η k : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range (T + 1), q t * (η t * k t - τk t * (η t - δ) * k t - (k (t + 1) - (1 - δ) * k t))
      = hhGross δ q τk η 0 * k 0 + ∑ t ∈ range T, (hhGross δ q τk η (t + 1) - q t) * k (t + 1)
        - q T * k (T + 1) := by
  induction T with
  | zero => simp [hhGross]; ring
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    unfold hhGross
    ring

/-- **(11.5.1)** (LS, p. 399): the household budget (11.2.4) over dates `0, …, T`, rearranged:
income minus spending equals labour income minus lump-sum taxes minus consumption spending plus
the capital terms of `eq_11_5_1_capital`. -/
theorem eq_11_5_1 (δ : ℝ) (q τc τk τn τh η w c n k : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range (T + 1), q t * (η t * k t - τk t * (η t - δ) * k t + (1 - τn t) * w t * n t
        - τh t)
      - ∑ t ∈ range (T + 1), q t * ((1 + τc t) * c t + (k (t + 1) - (1 - δ) * k t))
      = ∑ t ∈ range (T + 1), q t * (1 - τn t) * w t * n t - ∑ t ∈ range (T + 1), q t * τh t
        - ∑ t ∈ range (T + 1), q t * (1 + τc t) * c t
        + (hhGross δ q τk η 0 * k 0
          + ∑ t ∈ range T, (hhGross δ q τk η (t + 1) - q t) * k (t + 1) - q T * k (T + 1)) := by
  rw [← eq_11_5_1_capital]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  ring

/-- The capital part of the household's wealth from a capital plan `k` over `0, …, T`
(LS, (11.5.1), p. 399). -/
def hhCapitalWealth (δ : ℝ) (q τk η k : ℕ → ℝ) (T : ℕ) : ℝ :=
  hhGross δ q τk η 0 * k 0 + ∑ t ∈ range T, (hhGross δ q τk η (t + 1) - q t) * k (t + 1)
    - q T * k (T + 1)

/-- **(11.5.2)** (LS, p. 400): if the right side of (11.5.1) is bounded above over all capital
plans (with `k₀` given), then `q_t = [(1 − τ_{k,t+1})(η_{t+1} − δ) + 1]q_{t+1}` for all `t`:
otherwise buying (or short-selling) capital at one date is an arbitrage. -/
theorem eq_11_5_2 {δ : ℝ} {q τk η : ℕ → ℝ} {k₀ M : ℝ}
    (hbdd : ∀ (k : ℕ → ℝ) (T : ℕ), k 0 = k₀ → hhCapitalWealth δ q τk η k T ≤ M) (t : ℕ) :
    q t = ((1 - τk (t + 1)) * (η (t + 1) - δ) + 1) * q (t + 1) := by
  set a := hhGross δ q τk η (t + 1) - q t with ha
  by_contra hne
  have ha0 : a ≠ 0 := by
    intro h
    apply hne
    rw [ha, hhGross] at h
    linarith
  set x := (M + 1 - hhGross δ q τk η 0 * k₀) / a
  let k : ℕ → ℝ := fun s => if s = 0 then k₀ else if s = t + 1 then x else 0
  have h := hbdd k (t + 1) (by simp [k])
  unfold hhCapitalWealth at h
  have hsum : ∑ s ∈ range (t + 1), (hhGross δ q τk η (s + 1) - q s) * k (s + 1) = a * x := by
    rw [sum_eq_single t]
    · simp [k, ha]
    · intro s _ hs
      have : s + 1 ≠ t + 1 := by omega
      simp only [k, Nat.add_one_ne_zero, this, ↓reduceIte, mul_zero]
    · intro h
      exact absurd (mem_range.mpr (Nat.lt_succ_self t)) h
  have hk0 : k 0 = k₀ := by simp [k]
  have hkT : k (t + 1 + 1) = 0 := by simp [k]
  rw [hsum, hk0, hkT, mul_zero, sub_zero] at h
  have : a * x = M + 1 - hhGross δ q τk η 0 * k₀ := by
    simp only [x]
    field_simp
  linarith

/-- LS, p. 402: under the no-arbitrage conditions (11.5.2), wealth does not depend on the
capital plan: only the initial value `[(1 − τ_{k0})(η₀ − δ) + 1]q₀k₀` and the terminal term
remain, so "households are indifferent about how much capital they hold". -/
theorem hh_capital_indifferent {δ : ℝ} {q τk η : ℕ → ℝ}
    (hna : ∀ t, q t = ((1 - τk (t + 1)) * (η (t + 1) - δ) + 1) * q (t + 1)) (k : ℕ → ℝ)
    (T : ℕ) : hhCapitalWealth δ q τk η k T = hhGross δ q τk η 0 * k 0 - q T * k (T + 1) := by
  unfold hhCapitalWealth
  have : ∑ t ∈ range T, (hhGross δ q τk η (t + 1) - q t) * k (t + 1) = 0 := by
    refine sum_eq_zero fun t _ => ?_
    rw [hhGross, ← hna t, sub_self, zero_mul]
  rw [this, add_zero]

/-- **(11.5.4)** (LS, p. 401): with `τ_{k,t+1} ≠ 1`, the no-arbitrage condition (11.5.2) is
equivalent to the user-cost formula `η_{t+1} = δ + (1 − τ_{k,t+1})⁻¹(q_t/q_{t+1} − 1)`. -/
theorem eq_11_5_4 {δ qt qt1 τk1 η1 : ℝ} (hq : 0 < qt1) (hτ : τk1 ≠ 1) :
    qt / qt1 = (1 - τk1) * (η1 - δ) + 1 ↔ η1 = δ + 1 / (1 - τk1) * (qt / qt1 - 1) := by
  have h1 : 1 - τk1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ)
  constructor
  · intro h
    rw [h]
    field_simp
    ring
  · intro h
    rw [h]
    field_simp
    ring

/-- LS, p. 401: in terms of the net rate `r_{t,t+1} = q_t/q_{t+1} − 1`, the user cost is
`η_{t+1} = δ + r_{t,t+1}/(1 − τ_{k,t+1})`. -/
theorem eq_11_5_4_rate {δ qt qt1 τk1 η1 : ℝ} (hq : 0 < qt1) (hτ : τk1 ≠ 1)
    (h : qt / qt1 = (1 - τk1) * (η1 - δ) + 1) : η1 = δ + (qt / qt1 - 1) / (1 - τk1) := by
  rw [(eq_11_5_4 hq hτ).mp h]
  ring

/-- **(11.5.3)** (LS, p. 401): with `μq_T = β^T U_{1T}/(1 + τ_{cT})` and `μ > 0` (11.5.5a), the
terminal condition `lim q_T k_{T+1} = 0` is `lim β^T U_{1T}/(1 + τ_{cT}) k_{T+1} = 0`. -/
theorem eq_11_5_3 {β μ : ℝ} {q U1 τc k : ℕ → ℝ} (hμ : 0 < μ)
    (hq : ∀ T, μ * q T = β ^ T * U1 T / (1 + τc T)) :
    Tendsto (fun T => q T * k (T + 1)) atTop (𝓝 0) ↔
      Tendsto (fun T => β ^ T * U1 T / (1 + τc T) * k (T + 1)) atTop (𝓝 0) := by
  have he : (fun T => β ^ T * U1 T / (1 + τc T) * k (T + 1)) =
      fun T => μ * (q T * k (T + 1)) := by
    funext T
    rw [← hq T, mul_assoc]
  rw [he]
  constructor
  · intro h
    simpa using h.const_mul μ
  · intro h
    have := h.const_mul μ⁻¹
    simp only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul] at this
    exact this

/-- The consumption problem left to the household once (11.5.2) holds (LS, §11.5.3, p. 402):
`c` is feasible (values in `S`, budget `∑ p_t c_t ≤ W` with `p_t = q_t(1 + τ_{ct})`), has a
summable utility, and no feasible `c'` does better. -/
def HHOptimal (β : ℝ) (u : ℝ → ℝ) (p : ℕ → ℝ) (W : ℝ) (S : Set ℝ) (c : ℕ → ℝ) : Prop :=
  (∀ t, c t ∈ S) ∧ Summable (fun t => p t * c t) ∧ ∑' t, p t * c t ≤ W ∧
    Summable (fun t => β ^ t * u (c t)) ∧
    ∀ c' : ℕ → ℝ, (∀ t, c' t ∈ S) → Summable (fun t => p t * c' t) → ∑' t, p t * c' t ≤ W →
      Summable (fun t => β ^ t * u (c' t)) → ∑' t, β ^ t * u (c' t) ≤ ∑' t, β ^ t * u (c t)

/-- **(11.5.5a)** (LS, p. 402): at an optimum interior to `S`, `βᵗu'(c_t)/p_t` is the same at
every date: `βᵗu'(c_t) = μp_t` with `μ = u'(c₀)/p₀`. Proof: shift consumption between dates 0
and `t` along the budget line. -/
theorem eq_11_5_5a {β : ℝ} {u du : ℝ → ℝ} {p : ℕ → ℝ} {W : ℝ} {S : Set ℝ} {c : ℕ → ℝ}
    (hopt : HHOptimal β u p W S c) (hp : ∀ t, 0 < p t) (hS : ∀ t, S ∈ 𝓝 (c t))
    (hd : ∀ t, HasDerivAt u (du (c t)) (c t)) (t : ℕ) :
    β ^ t * du (c t) = du (c 0) / p 0 * p t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · field_simp [(hp 0).ne']
  have ht0 : t ≠ 0 := ht.ne'
  obtain ⟨hcS, hsp, hW, hsu, hbest⟩ := hopt
  -- the perturbed plan
  let c' : ℝ → ℕ → ℝ := fun ε s =>
    c s + (if s = 0 then ε / p 0 else 0) - (if s = t then ε / p t else 0)
  let g : ℝ → ℝ := fun ε => (u (c 0 + ε / p 0) - u (c 0)) + β ^ t * (u (c t - ε / p t) - u (c t))
  have hc'0 : ∀ ε, c' ε 0 = c 0 + ε / p 0 := by intro ε; simp [c', Ne.symm ht0]
  have hc't : ∀ ε, c' ε t = c t - ε / p t := by intro ε; simp [c', ht0]
  have hc'o : ∀ ε s, s ≠ 0 → s ≠ t → c' ε s = c s := by intro ε s h0 h1; simp [c', h0, h1]
  -- utility of the perturbed plan
  have hutil : ∀ ε, HasSum (fun s => β ^ s * u (c' ε s)) (∑' s, β ^ s * u (c s) + g ε) := by
    intro ε
    have h1 := hsu.hasSum.add ((hasSum_ite_eq 0 (u (c 0 + ε / p 0) - u (c 0))).add
      (hasSum_ite_eq t (β ^ t * (u (c t - ε / p t) - u (c t)))))
    convert h1 using 1
    · funext s
      by_cases h0 : s = 0
      · subst h0
        simp [hc'0, Ne.symm ht0]
      · by_cases h1 : s = t
        · subst h1
          simp [hc't, h0]
          ring
        · simp [hc'o ε s h0 h1, h0, h1]
  have hbudget : ∀ ε, HasSum (fun s => p s * c' ε s) (∑' s, p s * c s) := by
    intro ε
    have h1 := hsp.hasSum.add ((hasSum_ite_eq 0 ε).sub (hasSum_ite_eq t ε))
    rw [sub_self, add_zero] at h1
    · convert h1 using 1
      funext s
      simp only [c']
      by_cases h0 : s = 0
      · subst h0
        simp [Ne.symm ht0]
        field_simp [(hp 0).ne']
      · by_cases h1 : s = t
        · subst h1
          simp [h0]
          field_simp [(hp s).ne']
          ring
        · simp [h0, h1]
  -- g has a local maximum at 0
  have hmem : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ s, c' ε s ∈ S := by
    have e0 : ∀ᶠ ε in 𝓝 (0 : ℝ), c 0 + ε / p 0 ∈ S := by
      have hc : Continuous fun ε : ℝ => c 0 + ε / p 0 := by fun_prop
      have := hc.tendsto 0
      simp only [zero_div, add_zero] at this
      exact this (hS 0)
    have et : ∀ᶠ ε in 𝓝 (0 : ℝ), c t - ε / p t ∈ S := by
      have hc : Continuous fun ε : ℝ => c t - ε / p t := by fun_prop
      have := hc.tendsto 0
      simp only [zero_div, sub_zero] at this
      exact this (hS t)
    filter_upwards [e0, et] with ε h0 h1 s
    by_cases hs0 : s = 0
    · subst hs0
      rw [hc'0]
      exact h0
    · by_cases hst : s = t
      · subst hst
        rw [hc't]
        exact h1
      · rw [hc'o ε s hs0 hst]
        exact hcS s
  have hmax : IsLocalMax g 0 := by
    filter_upwards [hmem] with ε hε
    have hle := hbest (c' ε) hε (hbudget ε).summable (by rw [(hbudget ε).tsum_eq]; exact hW)
      (hutil ε).summable
    rw [(hutil ε).tsum_eq] at hle
    have : g 0 = 0 := by simp [g]
    linarith
  have hg : HasDerivAt g (du (c 0) * (1 / p 0) + β ^ t * (du (c t) * (-(1 / p t)))) 0 := by
    have h0 : HasDerivAt (fun ε : ℝ => c 0 + ε / p 0) (1 / p 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const (p 0)).const_add (c 0)
    have h1 : HasDerivAt (fun ε : ℝ => c t - ε / p t) (-(1 / p t)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const (p t)).const_sub (c t)
    have hu0 : HasDerivAt u (du (c 0)) (c 0 + 0 / p 0) := by simpa using hd 0
    have hut : HasDerivAt u (du (c t)) (c t - 0 / p t) := by simpa using hd t
    exact (((hu0.comp 0 h0).sub_const (u (c 0))).add
      (((hut.comp 0 h1).sub_const (u (c t))).const_mul (β ^ t)))
  have := hmax.hasDerivAt_eq_zero hg
  have hpt := (hp t).ne'
  have hp0 := (hp 0).ne'
  field_simp at this ⊢
  linarith

/-- **(11.5.6b)** (LS, p. 402): with `p_t = q_t(1 + τ_{ct})` and the numeraire chosen so that
`μ = 1`, (11.5.5a) gives `q_t = βᵗu'(c_t)/(1 + τ_{ct})`. -/
theorem eq_11_5_6b {β μ qt τct dut : ℝ} (ht : 0 < 1 + τct) (h : β * dut = μ * (qt * (1 + τct)))
    (hμ : μ = 1) : qt = β * dut / (1 + τct) := by
  rw [h, hμ, one_mul]
  field_simp

/-- LS, p. 402: the first-order conditions (11.5.5a) with `μ ≥ 0` and a binding budget are
sufficient for optimality when `u` is concave on `S`. -/
theorem hh_foc_sufficient {β μ : ℝ} {u du : ℝ → ℝ} {p : ℕ → ℝ} {W : ℝ} {S : Set ℝ}
    {c : ℕ → ℝ} (hu : ConcaveOn ℝ S u) (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hcS : ∀ t, c t ∈ S)
    (hd : ∀ t, HasDerivAt u (du (c t)) (c t)) (hfoc : ∀ t, β ^ t * du (c t) = μ * p t)
    (hsp : Summable fun t => p t * c t) (hbind : ∑' t, p t * c t = W)
    (hsu : Summable fun t => β ^ t * u (c t)) : HHOptimal β u p W S c := by
  refine ⟨hcS, hsp, hbind.le, hsu, fun c' hc'S hsp' hW' hsu' => ?_⟩
  have hpt : ∀ t, β ^ t * u (c' t) ≤ β ^ t * u (c t) + μ * (p t * c' t - p t * c t) := by
    intro t
    have h := DPExtensions.EulerTransversality.concave_tangent hu (hcS t) (hc'S t) (hd t)
    have hb : 0 ≤ β ^ t := pow_nonneg hβ t
    calc β ^ t * u (c' t) ≤ β ^ t * (u (c t) + du (c t) * (c' t - c t)) :=
          mul_le_mul_of_nonneg_left h hb
      _ = β ^ t * u (c t) + β ^ t * du (c t) * (c' t - c t) := by ring
      _ = β ^ t * u (c t) + μ * (p t * c' t - p t * c t) := by rw [hfoc t]; ring
  have hsr : Summable fun t => β ^ t * u (c t) + μ * (p t * c' t - p t * c t) :=
    hsu.add ((hsp'.sub hsp).mul_left μ)
  calc ∑' t, β ^ t * u (c' t) ≤ ∑' t, (β ^ t * u (c t) + μ * (p t * c' t - p t * c t)) :=
        hsu'.tsum_le_tsum hpt hsr
    _ = ∑' t, β ^ t * u (c t) + μ * (∑' t, p t * c' t - ∑' t, p t * c t) := by
        rw [hsu.tsum_add ((hsp'.sub hsp).mul_left μ), tsum_mul_left, hsp'.tsum_sub hsp]
    _ ≤ ∑' t, β ^ t * u (c t) := by
        have : ∑' t, p t * c' t - ∑' t, p t * c t ≤ 0 := by rw [hbind]; linarith
        nlinarith

/-- A non-vacuous instance (LS, §11.5.3): with `u = log`, `p_t = βᵗ` and `W = ∑βᵗ`, constant
consumption `c_t = 1` is optimal. -/
theorem hh_log_instance {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    HHOptimal β Real.log (fun t => β ^ t) (∑' t, β ^ t) (Set.Ioi 0) (fun _ => 1) := by
  have hs : Summable fun t : ℕ => β ^ t := summable_geometric_of_lt_one hβ0.le hβ1
  refine hh_foc_sufficient (μ := 1) (du := fun x => x⁻¹) (StrictConcaveOn.concaveOn
    strictConcaveOn_log_Ioi) hβ0.le zero_le_one (fun _ => Set.mem_Ioi.mpr one_pos)
    (fun _ => by simpa using Real.hasDerivAt_log one_ne_zero) (fun t => by simp)
    (by simpa using hs) (by simp) (by simp)

/-- **(11.5.5b)**, interior case (LS, p. 402): if `n ↦ U(c_t + a(n − n_t), 1 − n)`, with
`a = w_t(1 − τ_{nt})/(1 + τ_{ct})` the after-tax consumption value of an hour, is maximised on
`[0, 1]` at `n_t ∈ (0, 1)` and has derivative `aU₁ − U₂` there, then `U₂ = aU₁`; with (11.5.5a)
this is `βᵗU_{2t} = μq_t w_t(1 − τ_{nt})`. -/
theorem eq_11_5_5b_interior {ψ : ℝ → ℝ} {n a U1 U2 : ℝ} (hn0 : 0 < n) (hn1 : n < 1)
    (hmax : IsMaxOn ψ (Set.Icc 0 1) n) (hd : HasDerivAt ψ (a * U1 - U2) n) : U2 = a * U1 := by
  have hloc : IsLocalMax ψ n :=
    hmax.isLocalMax (Icc_mem_nhds hn0 hn1)
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- **(11.5.5b)**, corner case (LS, p. 402): at `n_t = 1` the condition is the inequality
`U₂ ≤ aU₁`. -/
theorem eq_11_5_5b_corner {ψ : ℝ → ℝ} {a U1 U2 : ℝ} (hmax : IsMaxOn ψ (Set.Icc 0 1) 1)
    (hd : HasDerivAt ψ (a * U1 - U2) 1) : U2 ≤ a * U1 := by
  have hloc : IsLocalMaxOn ψ (Set.Icc 0 1) 1 := hmax.isLocalMaxOn
  have hseg : segment ℝ (1 : ℝ) (1 + -1) ⊆ Set.Icc 0 1 := by
    rw [add_neg_cancel, segment_symm, segment_eq_Icc zero_le_one]
  have hy := mem_posTangentConeAt_of_segment_subset hseg
  have h := hloc.hasFDerivWithinAt_nonpos (hd.hasDerivWithinAt.hasFDerivWithinAt) hy
  simp at h
  linarith

/-- **(11.5.5b)** combined with (11.5.5a) (LS, p. 402): `βᵗU_{2t} ≤ μq_t w_t(1 − τ_{nt})`. -/
theorem eq_11_5_5b {β μ q w τc τn U1 U2 : ℝ} (hτc : 0 < 1 + τc) (hβ : 0 ≤ β)
    (h5a : β * U1 = μ * q * (1 + τc)) (hle : U2 ≤ w * (1 - τn) / (1 + τc) * U1) :
    β * U2 ≤ μ * q * w * (1 - τn) := by
  have h := mul_le_mul_of_nonneg_left hle hβ
  have : β * (w * (1 - τn) / (1 + τc) * U1) = μ * q * w * (1 - τn) := by
    rw [show β * (w * (1 - τn) / (1 + τc) * U1) = w * (1 - τn) / (1 + τc) * (β * U1) by ring,
      h5a]
    field_simp
  linarith

end LS.FiscalPoliciesGrowth
