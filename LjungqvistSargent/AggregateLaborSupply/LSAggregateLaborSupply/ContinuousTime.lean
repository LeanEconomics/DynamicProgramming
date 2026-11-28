/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import AKMMLaborSupply.IndivisibleLabor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equivalent allocations in continuous time

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.2, pp. 1317-1321.

An agent lives on `[0, 1]`, maximises `∫₀¹ e^{−ρt}[u(c_t) − Bn_t] dt` with `n_t ∈ {0, 1}`, and
saves at `r = ρ`. **We follow the book's own logic without Pontryagin's principle**: the costate
argument (31.2.3)-(31.2.5) only serves to show that consumption is constant, and we replace it
by a supergradient (Jensen) inequality.

* (31.2.9): integrating `ȧ = ra + wn − c` with `a₀ = 0` gives
  `e^{−r}a₁ = ∫₀¹ e^{−rt}(wn_t − c_t) dt`, so `a₁ ≥ 0` is the present-value budget
  (`eq_31_2_9`).
* Jensen: if `μ` is a supergradient of `u` at `c̄`, every consumption path is dominated,
  `∫e^{−ρt}u(c_t) ≤ Du(c̄) + μ(∫e^{−ρt}c_t − c̄D)`, `D = ∫₀¹e^{−ρt}dt` (`ct_agent_bound`),
  strictly if `c_t ≠ c̄` on a set of positive measure and the inequality is strict off `c̄`
  (`ct_constant_consumption`): optimal consumption is constant, as (31.2.4a)-(31.2.5) assert.
  A concave differentiable `u` has the supergradient `u′(c̄)` (`ct_supergrad`).
* **(31.2.6), the three cases.** With `c̄ = wψ̄` and the Kuhn-Tucker condition
  `(μw − B)(ψ − ψ̄) ≤ 0` for `ψ ∈ [0, 1]`, every feasible plan is worth at most
  `D[u(c̄) − Bψ̄]` (`eq_31_2_6`), and `c ≡ c̄` with any labour path of present value `ψ̄D` attains
  it (`ct_attain`): the agent is indifferent about timing. Such paths exist, e.g. a career
  `[0, s]` (`ct_exists_career`). The cases: never work (`ct_case_1`), the interior case with
  `u′(c̄) = B/w`, (31.2.7) (`eq_31_2_7`), always work (`ct_case_3`).
* (31.2.8): with `u = log`, `c̄ = w/B` (`eq_31_2_8`); with `ρ = 0`, (31.2.10)-(31.2.11): the
  career length is `T = c̄/w = 1/B` (`eq_31_2_10`, `eq_31_2_11`).
* §31.2.2, lotteries: a planner over a continuum of agents (any probability space) with the
  aggregate budget (31.2.13) attains at most the same value (`eq_31_2_12`); with lotteries the
  flow utility is `u(c̄) − Bψ_t` (`eq_31_2_14`, AKMM's `il_lottery`), and both lottery designs of
  footnote 3 give the expected disutility `Bψ̄D` (`ct_fn3_designs`). Hence the allocations and
  expected utilities of the two economies coincide (`ct_equivalence`).
-/

namespace LS.AggregateLaborSupply

open MeasureTheory Set Filter Topology intervalIntegral

/-- The discounted length of life `D = ∫₀¹ e^{−ρt} dt`. -/
noncomputable def ctD (ρ : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t)

theorem ct_exp_intervalIntegrable (ρ a b : ℝ) :
    IntervalIntegrable (fun t => Real.exp (-ρ * t)) volume a b :=
  (by fun_prop : Continuous fun t : ℝ => Real.exp (-ρ * t)).intervalIntegrable a b

/-- `D > 0`. -/
theorem ct_D_pos (ρ : ℝ) : 0 < ctD ρ :=
  intervalIntegral_pos_of_pos_on (ct_exp_intervalIntegrable ρ 0 1)
    (fun _ _ => Real.exp_pos _) zero_lt_one

/-- With no discounting `D = 1`. -/
theorem ct_D_zero : ctD 0 = 1 := by simp [ctD]

/-- A concave function with derivative `μ` at `c` has the supergradient `μ` there:
`u(x) ≤ u(c) + μ(x − c)`. -/
theorem ct_supergrad {u : ℝ → ℝ} {S : Set ℝ} {c μ : ℝ} (hu : ConcaveOn ℝ S u) (hc : c ∈ S)
    (hd : HasDerivAt u μ c) {x : ℝ} (hx : x ∈ S) : u x ≤ u c + μ * (x - c) := by
  rcases lt_trichotomy x c with h | h | h
  · have := hu.le_slope_of_hasDerivAt hx hc h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · subst h; simp
  · have := hu.slope_le_of_hasDerivAt hc hx h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

/-- **(31.2.9)**, LS p. 1319: integrating the budget constraint (31.2.2) `ȧ = ra + wn − c` from
`a₀ = 0` gives `e^{−r}a₁ = ∫₀¹ e^{−rt}(wn_t − c_t) dt`. -/
theorem eq_31_2_9 {a c n : ℝ → ℝ} {r w : ℝ} (ha0 : a 0 = 0)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt a (r * a t + w * n t - c t) t)
    (hi : IntervalIntegrable (fun t => Real.exp (-r * t) * (w * n t - c t)) volume 0 1) :
    Real.exp (-r) * a 1 = ∫ t in (0 : ℝ)..1, Real.exp (-r * t) * (w * n t - c t) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => Real.exp (-r * t) * a t)
      (Real.exp (-r * t) * (w * n t - c t)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have he : HasDerivAt (fun t => Real.exp (-r * t)) (Real.exp (-r * t) * (-r)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-r)).exp
    convert he.mul (ha t ht) using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hd hi]
  simp [ha0]

/-- (31.2.9) as a no-Ponzi condition: `a₁ ≥ 0` iff `∫₀¹ e^{−rt}c_t dt ≤ w∫₀¹ e^{−rt}n_t dt`. -/
theorem ct_terminal_iff {a c n : ℝ → ℝ} {r w : ℝ} (ha0 : a 0 = 0)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt a (r * a t + w * n t - c t) t)
    (hin : IntervalIntegrable (fun t => Real.exp (-r * t) * n t) volume 0 1)
    (hic : IntervalIntegrable (fun t => Real.exp (-r * t) * c t) volume 0 1) :
    0 ≤ a 1 ↔ ∫ t in (0 : ℝ)..1, Real.exp (-r * t) * c t ≤
      w * ∫ t in (0 : ℝ)..1, Real.exp (-r * t) * n t := by
  have hi : IntervalIntegrable (fun t => Real.exp (-r * t) * (w * n t - c t)) volume 0 1 := by
    have := (hin.const_mul w).sub hic
    refine this.congr ?_
    exact fun _ _ => by ring
  have h := eq_31_2_9 ha0 ha hi
  have hsplit : ∫ t in (0 : ℝ)..1, Real.exp (-r * t) * (w * n t - c t) =
      w * (∫ t in (0 : ℝ)..1, Real.exp (-r * t) * n t) -
        ∫ t in (0 : ℝ)..1, Real.exp (-r * t) * c t := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hin.const_mul w) hic]
    congr 1; funext t; ring
  rw [hsplit] at h
  have he := Real.exp_pos (-r)
  constructor
  · intro h1; nlinarith
  · intro h1
    by_contra h2
    push Not at h2
    nlinarith

/-- **Jensen's inequality by a supergradient**, LS p. 1318: if `μ` is a supergradient of `u` at
`c̄` on a set `S` containing the consumption path, then
`∫₀¹ e^{−ρt}u(c_t) dt ≤ Du(c̄) + μ(∫₀¹ e^{−ρt}c_t dt − c̄D)`. -/
theorem ct_agent_bound {u c : ℝ → ℝ} {S : Set ℝ} {ρ cb μ : ℝ}
    (hsup : ∀ x ∈ S, u x ≤ u cb + μ * (x - cb)) (hS : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ S)
    (hiu : IntervalIntegrable (fun t => Real.exp (-ρ * t) * u (c t)) volume 0 1)
    (hic : IntervalIntegrable (fun t => Real.exp (-ρ * t) * c t) volume 0 1) :
    ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * u (c t) ≤
      ctD ρ * u cb + μ * ((∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c t) - cb * ctD ρ) := by
  have hD := ct_exp_intervalIntegrable ρ 0 1
  have key := integral_mono_on zero_le_one hiu ((hD.const_mul (u cb - μ * cb)).add
      (hic.const_mul μ)) fun t ht => by
    have h1 := mul_le_mul_of_nonneg_left (hsup (c t) (hS t ht)) (Real.exp_pos (-ρ * t)).le
    linarith
  rw [intervalIntegral.integral_add (hD.const_mul _) (hic.const_mul μ),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at key
  unfold ctD
  linarith

/-- **Constant consumption is strictly better** (LS pp. 1318 and 1320, from (31.2.4a) and
(31.2.5) with `r = ρ`): if the supergradient inequality is strict off `c̄` and `c_t ≠ c̄` on a
subset of `(0, 1]` of positive measure, the inequality of `ct_agent_bound` is strict. -/
theorem ct_constant_consumption {u c : ℝ → ℝ} {S : Set ℝ} {ρ cb μ : ℝ}
    (hsup : ∀ x ∈ S, x ≠ cb → u x < u cb + μ * (x - cb)) (hcb : cb ∈ S)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ S)
    (hiu : IntervalIntegrable (fun t => Real.exp (-ρ * t) * u (c t)) volume 0 1)
    (hic : IntervalIntegrable (fun t => Real.exp (-ρ * t) * c t) volume 0 1)
    (hpos : 0 < volume {t ∈ Ioc (0 : ℝ) 1 | c t ≠ cb}) :
    ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * u (c t) <
      ctD ρ * u cb + μ * ((∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c t) - cb * ctD ρ) := by
  have hD := ct_exp_intervalIntegrable ρ 0 1
  have hsup' : ∀ x ∈ S, u x ≤ u cb + μ * (x - cb) := fun x hx => by
    rcases eq_or_ne x cb with h | h
    · subst h; simp
    · exact (hsup x hx h).le
  set f : ℝ → ℝ := fun t => Real.exp (-ρ * t) * (u cb + μ * (c t - cb)) -
    Real.exp (-ρ * t) * u (c t) with hf
  have hgi : IntervalIntegrable (fun t => Real.exp (-ρ * t) * (u cb + μ * (c t - cb)))
      volume 0 1 := by
    refine ((hD.const_mul (u cb - μ * cb)).add (hic.const_mul μ)).congr ?_
    exact fun _ _ => by ring
  have hfi : IntervalIntegrable f volume 0 1 := hgi.sub hiu
  have hnn : 0 ≤ᵐ[volume.restrict (Set.uIoc (0 : ℝ) 1)] f := by
    rw [uIoc_of_le zero_le_one]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
    have := mul_le_mul_of_nonneg_left (hsup' (c t) (hS t (Ioc_subset_Icc_self ht)))
      (Real.exp_pos (-ρ * t)).le
    simp only [hf, Pi.zero_apply]
    linarith
  have hsub : {t ∈ Ioc (0 : ℝ) 1 | c t ≠ cb} ⊆ Function.support f ∩ Ioc 0 1 := by
    intro t ⟨ht, hne⟩
    refine ⟨?_, ht⟩
    have := mul_lt_mul_of_pos_left (hsup (c t) (hS t (Ioc_subset_Icc_self ht)) hne)
      (Real.exp_pos (-ρ * t))
    simp only [Function.mem_support, hf]
    linarith
  have hint : 0 < ∫ t in (0 : ℝ)..1, f t :=
    (integral_pos_iff_support_of_nonneg_ae' hnn hfi).2
      ⟨zero_lt_one, hpos.trans_le (measure_mono hsub)⟩
  have hsplit : ∫ t in (0 : ℝ)..1, f t =
      (ctD ρ * u cb + μ * ((∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c t) - cb * ctD ρ)) -
        ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * u (c t) := by
    rw [intervalIntegral.integral_sub hgi hiu]
    have : ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u cb + μ * (c t - cb)) =
        ∫ t in (0 : ℝ)..1, ((u cb - μ * cb) * Real.exp (-ρ * t) +
          μ * (Real.exp (-ρ * t) * c t)) := by
      congr 1; funext t; ring
    rw [this, intervalIntegral.integral_add (hD.const_mul _) (hic.const_mul μ),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    unfold ctD; ring
  linarith

/-- The Kuhn-Tucker algebra shared by the agent's and the planner's problems: from
`U ≤ Du(c̄) + μ(C − c̄D) − BN`, `C ≤ wN`, `0 ≤ N ≤ D`, `c̄ = wψ̄`, `μ ≥ 0` and
`(μw − B)(ψ − ψ̄) ≤ 0` on `[0, 1]`, `U ≤ D[u(c̄) − Bψ̄]`. -/
theorem ct_kkt_algebra {U C N D ucb cb ψb μ w B : ℝ} (hD : 0 < D) (hμ : 0 ≤ μ)
    (hcb : cb = w * ψb) (hkkt : ∀ ψ ∈ Icc (0 : ℝ) 1, (μ * w - B) * (ψ - ψb) ≤ 0)
    (hU : U ≤ D * ucb + μ * (C - cb * D) - B * N) (hC : C ≤ w * N) (hN0 : 0 ≤ N)
    (hN1 : N ≤ D) : U ≤ D * (ucb - B * ψb) := by
  have h := hkkt (N / D) ⟨div_nonneg hN0 hD.le, (div_le_one hD).2 hN1⟩
  have h2 : (μ * w - B) * (N - ψb * D) ≤ 0 := by
    have : (μ * w - B) * (N - ψb * D) = D * ((μ * w - B) * (N / D - ψb)) := by
      field_simp
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos hD.le h
  have h3 : μ * C ≤ μ * (w * N) := mul_le_mul_of_nonneg_left hC hμ
  subst hcb
  nlinarith

/-- The discounted labour `N = ∫₀¹ e^{−ρt}n_t dt` lies in `[0, D]` when `n_t ∈ [0, 1]`. -/
theorem ct_N_bounds {n : ℝ → ℝ} {ρ : ℝ} (hn : ∀ t ∈ Icc (0 : ℝ) 1, n t ∈ Icc (0 : ℝ) 1)
    (hin : IntervalIntegrable (fun t => Real.exp (-ρ * t) * n t) volume 0 1) :
    0 ≤ ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t ∧
      ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t ≤ ctD ρ := by
  constructor
  · exact integral_nonneg zero_le_one fun t ht =>
      mul_nonneg (Real.exp_pos _).le (hn t ht).1
  · exact integral_mono_on zero_le_one hin (ct_exp_intervalIntegrable ρ 0 1) fun t ht => by
      have := mul_le_mul_of_nonneg_left (hn t ht).2 (Real.exp_pos (-ρ * t)).le
      linarith

/-- The objective splits as `∫e^{−ρt}u(c_t) − B∫e^{−ρt}n_t`. -/
theorem ct_objective_split {u c n : ℝ → ℝ} {ρ B : ℝ}
    (hiu : IntervalIntegrable (fun t => Real.exp (-ρ * t) * u (c t)) volume 0 1)
    (hin : IntervalIntegrable (fun t => Real.exp (-ρ * t) * n t) volume 0 1) :
    ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u (c t) - B * n t) =
      (∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * u (c t)) -
        B * ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hiu (hin.const_mul B)]
  congr 1; funext t; ring

/-- **(31.2.6)**, LS pp. 1318-1319: **the agent's problem and its three cases.** Let `r = ρ`,
`c̄ = wψ̄` with `ψ̄ ∈ [0, 1]`, let `μ ≥ 0` be a supergradient of `u` at `c̄` on `S`, and let
`(μw − B)(ψ − ψ̄) ≤ 0` for every `ψ ∈ [0, 1]` (case 1: `ψ̄ = 0`, `μw ≤ B`; case 2:
`μw = B`; case 3: `ψ̄ = 1`, `μw ≥ B`). Then every plan with `c_t ∈ S`, `n_t ∈ [0, 1]`
(in particular `n_t ∈ {0, 1}`) and the present-value budget (31.2.9) is worth at most
`D[u(c̄) − Bψ̄]`. -/
theorem eq_31_2_6 {u c n : ℝ → ℝ} {S : Set ℝ} {ρ w B cb ψb μ : ℝ} (hμ : 0 ≤ μ)
    (hcb : cb = w * ψb) (hsup : ∀ x ∈ S, u x ≤ u cb + μ * (x - cb))
    (hkkt : ∀ ψ ∈ Icc (0 : ℝ) 1, (μ * w - B) * (ψ - ψb) ≤ 0)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ S) (hn : ∀ t ∈ Icc (0 : ℝ) 1, n t ∈ Icc (0 : ℝ) 1)
    (hiu : IntervalIntegrable (fun t => Real.exp (-ρ * t) * u (c t)) volume 0 1)
    (hic : IntervalIntegrable (fun t => Real.exp (-ρ * t) * c t) volume 0 1)
    (hin : IntervalIntegrable (fun t => Real.exp (-ρ * t) * n t) volume 0 1)
    (hbud : ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c t ≤
      w * ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t) :
    ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u (c t) - B * n t) ≤
      ctD ρ * (u cb - B * ψb) := by
  rw [ct_objective_split hiu hin]
  have h1 := ct_agent_bound hsup hS hiu hic
  have hN := ct_N_bounds hn hin
  exact ct_kkt_algebra (ct_D_pos ρ) hμ hcb hkkt (by linarith) hbud hN.1 hN.2

/-- **Attainment and indifference about timing** (LS p. 1319): constant consumption `c̄` with
any labour path of discounted value `ψ̄D` meets the budget (31.2.9) with equality and is worth
exactly `D[u(c̄) − Bψ̄]`, whatever the timing. -/
theorem ct_attain {u n : ℝ → ℝ} {ρ w B cb ψb : ℝ} (hcb : cb = w * ψb)
    (hin : IntervalIntegrable (fun t => Real.exp (-ρ * t) * n t) volume 0 1)
    (hN : ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t = ψb * ctD ρ) :
    ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * cb =
        w * ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t ∧
      ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u cb - B * n t) = ctD ρ * (u cb - B * ψb) := by
  have hiu : IntervalIntegrable (fun t => Real.exp (-ρ * t) * u cb) volume 0 1 :=
    (ct_exp_intervalIntegrable ρ 0 1).mul_const _
  have hc : ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * cb = cb * ctD ρ := by
    rw [intervalIntegral.integral_mul_const]; unfold ctD; ring
  refine ⟨by rw [hc, hN, hcb]; ring, ?_⟩
  rw [ct_objective_split (c := fun _ => cb) hiu hin, hN, intervalIntegral.integral_mul_const]
  unfold ctD; ring

/-- **Many careers finance `c̄`** (LS p. 1319): for every `ψ̄ ∈ [0, 1]` there is a career
`[0, s]`, i.e. `n = 1_{(0, s]} ∈ {0, 1}`, with discounted labour `ψ̄D`. -/
theorem ct_exists_career (ρ : ℝ) {ψb : ℝ} (h0 : 0 ≤ ψb) (h1 : ψb ≤ 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..1,
      Real.exp (-ρ * t) * (Ioc 0 s).indicator (fun _ => (1 : ℝ)) t = ψb * ctD ρ := by
  set F : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, Real.exp (-ρ * t) with hF
  have hcont : Continuous F :=
    continuous_primitive (fun a b => ct_exp_intervalIntegrable ρ a b) 0
  have hD := ct_D_pos ρ
  have hmem : ψb * ctD ρ ∈ Icc (F 0) (F 1) := by
    have e0 : F 0 = 0 := integral_same
    have e1 : F 1 = ctD ρ := rfl
    rw [e0, e1]
    exact ⟨by positivity, by nlinarith⟩
  obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn hmem
  refine ⟨s, hs, ?_⟩
  have hind : (fun t => Real.exp (-ρ * t) * (Ioc 0 s).indicator (fun _ => (1 : ℝ)) t) =
      (Ioc 0 s).indicator (fun t => Real.exp (-ρ * t)) := by
    funext t
    by_cases ht : t ∈ Ioc 0 s <;> simp [ht]
  rw [hind, integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.2 (Ioc_subset_Ioc_right hs.2), ← integral_of_le hs.1]
  exact hFs

/-- **Case 1 of (31.2.6)** (LS p. 1318): if `u` has a supergradient `μ` at `0` with
`μw ≤ B`, never working and never consuming is optimal. -/
theorem ct_case_1 {u c n : ℝ → ℝ} {S : Set ℝ} {ρ w B μ : ℝ} (hμ : 0 ≤ μ)
    (hsup : ∀ x ∈ S, u x ≤ u 0 + μ * (x - 0)) (hcase : μ * w ≤ B)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ S) (hn : ∀ t ∈ Icc (0 : ℝ) 1, n t ∈ Icc (0 : ℝ) 1)
    (hiu : IntervalIntegrable (fun t => Real.exp (-ρ * t) * u (c t)) volume 0 1)
    (hic : IntervalIntegrable (fun t => Real.exp (-ρ * t) * c t) volume 0 1)
    (hin : IntervalIntegrable (fun t => Real.exp (-ρ * t) * n t) volume 0 1)
    (hbud : ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c t ≤
      w * ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t) :
    ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u (c t) - B * n t) ≤ ctD ρ * u 0 := by
  have := eq_31_2_6 (B := B) (ψb := 0) hμ (by ring) hsup
    (fun ψ hψ => mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hψ.1]))
    hS hn hiu hic hin hbud
  simpa using this

/-- **Case 3 of (31.2.6)** (LS p. 1318): if `u` has a supergradient `μ` at `w` with
`μw ≥ B`, always working and consuming `w` is optimal. -/
theorem ct_case_3 {u c n : ℝ → ℝ} {S : Set ℝ} {ρ w B μ : ℝ} (hμ : 0 ≤ μ)
    (hsup : ∀ x ∈ S, u x ≤ u w + μ * (x - w)) (hcase : B ≤ μ * w)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ S) (hn : ∀ t ∈ Icc (0 : ℝ) 1, n t ∈ Icc (0 : ℝ) 1)
    (hiu : IntervalIntegrable (fun t => Real.exp (-ρ * t) * u (c t)) volume 0 1)
    (hic : IntervalIntegrable (fun t => Real.exp (-ρ * t) * c t) volume 0 1)
    (hin : IntervalIntegrable (fun t => Real.exp (-ρ * t) * n t) volume 0 1)
    (hbud : ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c t ≤
      w * ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t) :
    ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u (c t) - B * n t) ≤ ctD ρ * (u w - B) := by
  have := eq_31_2_6 (B := B) (ψb := 1) (cb := w) hμ (by ring) hsup
    (fun ψ hψ => mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hψ.2]))
    hS hn hiu hic hin hbud
  simpa using this

/-- **(31.2.7)**, LS p. 1319, case 2: with `u` concave on `S`, differentiable at `c̄ ∈ S`,
`u′(c̄) = B/w > 0` and `c̄/w ∈ [0, 1]`, every feasible plan is worth at most
`D[u(c̄) − Bc̄/w]`, the value of consuming `c̄` throughout. -/
theorem eq_31_2_7 {u c n : ℝ → ℝ} {S : Set ℝ} {ρ w B cb : ℝ} (hw : 0 < w) (hB : 0 < B)
    (hu : ConcaveOn ℝ S u) (hcbS : cb ∈ S) (hd : HasDerivAt u (B / w) cb)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ S) (hn : ∀ t ∈ Icc (0 : ℝ) 1, n t ∈ Icc (0 : ℝ) 1)
    (hiu : IntervalIntegrable (fun t => Real.exp (-ρ * t) * u (c t)) volume 0 1)
    (hic : IntervalIntegrable (fun t => Real.exp (-ρ * t) * c t) volume 0 1)
    (hin : IntervalIntegrable (fun t => Real.exp (-ρ * t) * n t) volume 0 1)
    (hbud : ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c t ≤
      w * ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t) :
    ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u (c t) - B * n t) ≤
      ctD ρ * (u cb - B * (cb / w)) := by
  refine eq_31_2_6 (div_pos hB hw).le (by field_simp) (fun x hx => ct_supergrad hu hcbS hd hx)
    (fun ψ _ => ?_) hS hn hiu hic hin hbud
  have : B / w * w - B = 0 := by field_simp; ring
  rw [this, zero_mul]

/-- **(31.2.8)**, LS p. 1319: with `u = log`, the interior consumption is `c̄ = w/B`:
`log′(w/B) = B/w`, and when `B ≥ 1` every feasible plan with positive consumption is worth at
most `D[log(w/B) − 1]`. -/
theorem eq_31_2_8 {c n : ℝ → ℝ} {ρ w B : ℝ} (hw : 0 < w) (hB : 0 < B)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, 0 < c t) (hn : ∀ t ∈ Icc (0 : ℝ) 1, n t ∈ Icc (0 : ℝ) 1)
    (hiu : IntervalIntegrable (fun t => Real.exp (-ρ * t) * Real.log (c t)) volume 0 1)
    (hic : IntervalIntegrable (fun t => Real.exp (-ρ * t) * c t) volume 0 1)
    (hin : IntervalIntegrable (fun t => Real.exp (-ρ * t) * n t) volume 0 1)
    (hbud : ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c t ≤
      w * ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n t) :
    HasDerivAt Real.log (B / w) (w / B) ∧
      ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (Real.log (c t) - B * n t) ≤
        ctD ρ * (Real.log (w / B) - 1) := by
  have hd : HasDerivAt Real.log (B / w) (w / B) := by
    have := Real.hasDerivAt_log (div_pos hw hB).ne'
    rwa [inv_div] at this
  refine ⟨hd, ?_⟩
  have := eq_31_2_7 hw hB strictConcaveOn_log_Ioi.concaveOn (mem_Ioi.2 (div_pos hw hB)) hd
    (fun t ht => mem_Ioi.2 (hc t ht)) hn hiu hic hin hbud
  have h1 : B * (w / B / w) = 1 := by field_simp
  rwa [h1] at this

/-- **(31.2.10)**, LS p. 1320: with no discounting, the career length financing `c̄`
satisfies `T = ∫₀¹ n_t dt = c̄/w`. -/
theorem eq_31_2_10 {n : ℝ → ℝ} {w cb : ℝ} (hw : 0 < w)
    (hbud : w * ∫ t in (0 : ℝ)..1, n t = ∫ _ in (0 : ℝ)..1, cb) :
    ∫ t in (0 : ℝ)..1, n t = cb / w := by
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hbud
  rw [eq_div_iff hw.ne']; linarith

/-- **(31.2.11)**, LS p. 1320: with log utility and no discounting the interior career length
is `T = 1/B`, which lies in `[0, 1]` iff `B ≥ 1`. -/
theorem eq_31_2_11 {n : ℝ → ℝ} {w B : ℝ} (hw : 0 < w) (hB : 0 < B)
    (hbud : w * ∫ t in (0 : ℝ)..1, n t = ∫ _ in (0 : ℝ)..1, w / B) :
    ∫ t in (0 : ℝ)..1, n t = 1 / B ∧ (1 / B ≤ 1 ↔ 1 ≤ B) := by
  refine ⟨?_, by rw [div_le_one hB]⟩
  rw [eq_31_2_10 hw hbud]; field_simp

/-- **(31.2.14)**, LS p. 1321: with constant consumption `c̄` and a lottery that sends an agent
to work with probability `ψ_t`, the expected flow utility is `u(c̄) − Bψ_t` (AKMM's
`il_lottery` with `v(0) = 0`, `v(1) = 1`). -/
theorem eq_31_2_14 (u : ℝ → ℝ) (B cb ψt : ℝ) :
    ψt * (u cb - B * 1) + (1 - ψt) * (u cb - B * 0) = u cb - B * ψt := by
  have := AKMM.LaborSupply.il_lottery u id B cb ψt 1
  simp only [id] at this
  rw [this]; ring

/-- **(31.2.12)-(31.2.13)**, LS p. 1320: **the lottery planner can do no better.** Agents are
indexed by a probability space `(Ω, P)` (LS's `j ∈ [0, 1]`), each with consumption `c_{jt} ∈ S`
and work `n_{jt} ∈ [0, 1]`, subject only to the aggregate present-value budget (31.2.13).
Under the hypotheses of (31.2.6) the planner's objective (31.2.12) is at most `D[u(c̄) − Bψ̄]`. -/
theorem eq_31_2_12 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℝ → ℝ} {c n : Ω → ℝ → ℝ} {S : Set ℝ} {ρ w B cb ψb μ : ℝ} (hμ : 0 ≤ μ)
    (hcb : cb = w * ψb) (hsup : ∀ x ∈ S, u x ≤ u cb + μ * (x - cb))
    (hkkt : ∀ ψ ∈ Icc (0 : ℝ) 1, (μ * w - B) * (ψ - ψb) ≤ 0)
    (hS : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, c j t ∈ S)
    (hn : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, n j t ∈ Icc (0 : ℝ) 1)
    (hiu : ∀ j, IntervalIntegrable (fun t => Real.exp (-ρ * t) * u (c j t)) volume 0 1)
    (hic : ∀ j, IntervalIntegrable (fun t => Real.exp (-ρ * t) * c j t) volume 0 1)
    (hin : ∀ j, IntervalIntegrable (fun t => Real.exp (-ρ * t) * n j t) volume 0 1)
    (hUi : Integrable (fun j => ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * u (c j t)) P)
    (hCi : Integrable (fun j => ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c j t) P)
    (hNi : Integrable (fun j => ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n j t) P)
    (hbud : ∫ j, (∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c j t) ∂P ≤
      w * ∫ j, (∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n j t) ∂P) :
    ∫ j, (∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u (c j t) - B * n j t)) ∂P ≤
      ctD ρ * (u cb - B * ψb) := by
  set Uj := fun j => ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * u (c j t)
  set Cj := fun j => ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * c j t
  set Nj := fun j => ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * n j t
  have hobj : (fun j => ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u (c j t) - B * n j t)) =
      fun j => Uj j - B * Nj j := funext fun j => ct_objective_split (hiu j) (hin j)
  rw [hobj, MeasureTheory.integral_sub hUi (hNi.const_mul B),
    MeasureTheory.integral_const_mul]
  -- integrate the agent-by-agent bound
  have hU : ∫ j, Uj j ∂P ≤ ctD ρ * u cb + μ * (∫ j, Cj j ∂P - cb * ctD ρ) := by
    have := integral_mono hUi ((integrable_const (ctD ρ * u cb - μ * (cb * ctD ρ))).add
      (hCi.const_mul μ)) fun j => by
        have := ct_agent_bound hsup (hS j) (hiu j) (hic j)
        simp only [Pi.add_apply]
        linarith
    simp only [Pi.add_apply] at this
    rw [MeasureTheory.integral_add (integrable_const _) (hCi.const_mul μ),
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const, probReal_univ, one_smul] at this
    linarith
  have hN0 : 0 ≤ ∫ j, Nj j ∂P := integral_nonneg fun j => (ct_N_bounds (hn j) (hin j)).1
  have hN1 : ∫ j, Nj j ∂P ≤ ctD ρ := by
    have := integral_mono hNi (integrable_const (ctD ρ)) fun j =>
      (ct_N_bounds (hn j) (hin j)).2
    rwa [MeasureTheory.integral_const, probReal_univ, one_smul] at this
  exact ct_kkt_algebra (ct_D_pos ρ) hμ hcb hkkt (by linarith) hbud hN0 hN1

/-- **Footnote 3**, LS p. 1321: the two lottery designs. Assigning a fraction `ψ̄` of agents
`j ∈ [0, 1]` to work throughout, or sending a fraction `ψ̄` to work at every instant, both give
the expected discounted disutility of work `Bψ̄D`. -/
theorem ct_fn3_designs (ρ B : ℝ) {ψb : ℝ} (h0 : 0 ≤ ψb) (h1 : ψb ≤ 1) :
    ∫ j in (0 : ℝ)..1, (Ioc 0 ψb).indicator
        (fun _ => B * ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * 1) j = B * ψb * ctD ρ ∧
      ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (B * ψb) = B * ψb * ctD ρ := by
  constructor
  · rw [integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 (Ioc_subset_Ioc_right h1), setIntegral_const]
    simp only [mul_one, Real.volume_real_Ioc, sub_zero, max_eq_left h0, smul_eq_mul]
    unfold ctD; ring
  · rw [intervalIntegral.integral_mul_const]; unfold ctD; ring

/-- **Equivalence of the two economies** (LS p. 1321): under the hypotheses of (31.2.6), the
time-averaging agent and the lottery planner have the same optimal value `D[u(c̄) − Bψ̄]`,
attained in both by constant consumption `c̄` and any labour path (or lottery) of discounted
value `ψ̄D`, and the planner's constraint is met when every agent follows such a career. -/
theorem ct_equivalence {u : ℝ → ℝ} (ρ w B : ℝ) {cb ψb : ℝ} (hcb : cb = w * ψb)
    (h0 : 0 ≤ ψb) (h1 : ψb ≤ 1) :
    ∃ s ∈ Icc (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * cb = w * ∫ t in (0 : ℝ)..1,
          Real.exp (-ρ * t) * (Ioc 0 s).indicator (fun _ => (1 : ℝ)) t ∧
        ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) *
            (u cb - B * (Ioc 0 s).indicator (fun _ => (1 : ℝ)) t) = ctD ρ * (u cb - B * ψb) ∧
        ∫ t in (0 : ℝ)..1, Real.exp (-ρ * t) * (u cb - B * ψb) = ctD ρ * (u cb - B * ψb) := by
  obtain ⟨s, hs, hN⟩ := ct_exists_career ρ h0 h1
  have hin : IntervalIntegrable (fun t => Real.exp (-ρ * t) *
      (Ioc 0 s).indicator (fun _ => (1 : ℝ)) t) volume 0 1 := by
    have : (fun t => Real.exp (-ρ * t) * (Ioc 0 s).indicator (fun _ => (1 : ℝ)) t) =
        (Ioc 0 s).indicator (fun t => Real.exp (-ρ * t)) := by
      funext t; by_cases ht : t ∈ Ioc 0 s <;> simp [ht]
    rw [this]
    have h := ct_exp_intervalIntegrable ρ 0 1
    exact ⟨h.1.indicator measurableSet_Ioc, h.2.indicator measurableSet_Ioc⟩
  obtain ⟨hb, hv⟩ := ct_attain (u := u) (B := B) hcb hin hN
  refine ⟨s, hs, hb, hv, ?_⟩
  rw [intervalIntegral.integral_mul_const]; unfold ctD; ring

end LS.AggregateLaborSupply
