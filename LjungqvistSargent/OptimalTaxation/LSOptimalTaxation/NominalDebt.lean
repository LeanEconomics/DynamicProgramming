/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Order.Interval.Set.Infinite
import LSOptimalTaxation.AMSS

/-!
# Nominal debt as state-contingent real debt and the fiscal theory (LS §16.16–§16.17,
pp. 717–732)

Ljungqvist and Sargent (LS), §16.16 (Lucas and Stokey, 1983; Chari, Christiano and Kehoe, 1996)
and §16.17. Successor states of a node are indexed by `S` with conditional probabilities `pc`;
`lam` is the multiplier `λ_t` and `lamN = ∑ λ_{t+1}` (`λ` is a reserved token).

* Household: (16.16.6) (`eq_16_16_6`), the marginal rates of substitution and `u₁/u₂ = R`
  (`ck_mrs`), the zero lower bound `R ≥ 1` (`ck_R_ge_one`), the nominal rate (16.16.7)
  (`eq_16_16_7`).
* The debt recursion (16.16.10) is misprinted: the corrected closed form (`eq_16_16_10`) and a
  counterexample to the printed one (`ck_eq_16_16_10_printed_false`).
* Assumption 1: homotheticity gives footnote 22 (`ck_homothetic`), `u_{3i}/u_i = V₁₂/V₁`
  (`ck_assumption1`); the nonmonetary Ramsey problem (16.16.13)–(16.16.17) (`eq_16_16_13`,
  `eq_16_16_14`, `eq_16_16_16`, `eq_16_16_17`) and the zero tax on the cash good (`ck_tau_c1_zero`).
* The price-level rule: (16.16.20) (`eq_16_16_20`), the verification `R_t = 1` of p. 725
  (`ck_R_one`), and why Assumption 2 is needed: the rule cannot deliver real debt of both signs
  across successor states (`ck_sign_problem`).
* §16.17: (16.17.1) (`eq_16_17_1`); scaling all nominal quantities leaves (16.16.7), (16.16.4)
  and (16.16.8) intact (`fp_scale_R`, `fp_scale_budget`); sunspot indeterminacy under a peg
  (`fp_sunspot`); with `R > 1` the cash-in-advance constraint binds (`fp_cia_binds`); the fiscal
  rule (16.17.4) is the budget (16.17.2) and pins down `P_t` when `M_t > 0`
  (`eq_16_17_4`, `fp_fiscal_determinate`), but at `t = 0`, with `M₀ = 0`, every `P₀ > 0` is
  consistent with (16.17.3)–(16.17.5) (`eq_16_17_5`).
-/

namespace LS.OptimalTaxation

open Filter Topology

variable {S : Type*} [Fintype S]

/-- **(16.16.6)** (LS, p. 719): substituting (16.16.5d) into (16.16.5a) and (16.16.5e) into
(16.16.5b,c), with `w = βᵗπ_t`: `wu₁ = Pλ`, `wu₂ = Pλ/R`, `wu₃ = P(1 − τⁿ)λ/R`. -/
theorem eq_16_16_6 {w P lam μ lamN R u1 u2 u3 τ : ℝ} (h5a : w * u1 = P * (μ + lamN))
    (h5b : w * u2 = P * lamN) (h5c : w * u3 = P * (1 - τ) * lamN) (h5d : lam = μ + lamN)
    (h5e : lam / R = lamN) :
    w * u1 = P * lam ∧ w * u2 = P * lam / R ∧ w * u3 = P * (1 - τ) * lam / R := by
  refine ⟨by rw [h5a, h5d], ?_, ?_⟩
  · rw [h5b, ← h5e]; ring
  · rw [h5c, ← h5e]; ring

/-- LS, p. 719: from (16.16.6), `u₁/u₂ = R` and `u₁/(Ru₃) = u₂/u₃ = 1/(1 − τⁿ)`. -/
theorem ck_mrs {w P lam R u1 u2 u3 τ : ℝ} (hw : w ≠ 0) (hP : P ≠ 0) (hl : lam ≠ 0) (hR : R ≠ 0)
    (hτ : 1 - τ ≠ 0) (h6a : w * u1 = P * lam) (h6b : w * u2 = P * lam / R)
    (h6c : w * u3 = P * (1 - τ) * lam / R) :
    u1 / u2 = R ∧ u1 / (R * u3) = u2 / u3 ∧ u2 / u3 = 1 / (1 - τ) := by
  have e1 : u1 = P * lam / w := by rw [← h6a]; field_simp
  have e2 : u2 = P * lam / R / w := by rw [← h6b]; field_simp
  have e3 : u3 = P * (1 - τ) * lam / R / w := by rw [← h6c]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2]; field_simp
  · rw [e1, e2, e3]; field_simp
  · rw [e2, e3]; field_simp

/-- LS, p. 720: the zero lower bound. With `μ ≥ 0` (the multiplier on the cash-in-advance
constraint) and `∑ λ_{t+1} > 0`, (16.16.5d,e) give `R ≥ 1`. -/
theorem ck_R_ge_one {lam μ lamN R : ℝ} (hμ : 0 ≤ μ) (hN : 0 < lamN) (hR : 0 < R)
    (h5d : lam = μ + lamN) (h5e : lam / R = lamN) : 1 ≤ R := by
  have : lam = R * lamN := by field_simp at h5e; linarith
  nlinarith

/-- **(16.16.7)** (LS, p. 720): with `λ = wu₁/P` (16.16.6a) at `t` and at the successors
(`w' = βwπ(s|sᵗ)`), (16.16.5e) gives `R = (u₁/P)/(β∑ π u₁'/P')`. -/
theorem eq_16_16_7 {β w P u1 lam R : ℝ} {pc u1s Ps lams : S → ℝ} (hw : w ≠ 0) (hP : P ≠ 0)
    (hR : R ≠ 0) (hD : β * ∑ s, pc s * u1s s / Ps s ≠ 0) (h6a : lam = w * u1 / P)
    (h6a' : ∀ s, lams s = β * w * pc s * u1s s / Ps s) (h5e : lam / R = ∑ s, lams s) :
    R = (u1 / P) / (β * ∑ s, pc s * u1s s / Ps s) := by
  have e : ∑ s, lams s = w * (β * ∑ s, pc s * u1s s / Ps s) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [h6a']; ring
  rw [e, h6a] at h5e
  field_simp at h5e
  rw [eq_div_iff hD, h5e]
  field_simp

/-- **(16.16.10)**, corrected (LS, p. 721): from (16.16.9) `M₁ + B₁/R₀ = 0` and (16.16.8)
`M_{t+1} − M_t + B_{t+1}/R_t = B_t + D_{t−1}` (`D_j = P_j(g_j − τ_jⁿn_j)`),
`B_{t+1} = ∑_{j<t} (∏_{k=j+1}^{t} R_k)D_j + ∑_{j=1}^{t} (∏_{k=j}^{t} R_k)(1 − R_{j−1})M_j
− R_tM_{t+1}`. The book prints `∏_{k=j}^{t}` in the first sum and stops the second at `t − 1`. -/
theorem eq_16_16_10 {R M B D : ℕ → ℝ} (hR : ∀ t, R t ≠ 0) (h9 : M 1 + B 1 / R 0 = 0)
    (h8 : ∀ t, M (t + 2) - M (t + 1) + B (t + 2) / R (t + 1) = B (t + 1) + D t) (t : ℕ) :
    B (t + 1) = ∑ j ∈ Finset.range t, (∏ k ∈ Finset.Ioc j t, R k) * D j +
      ∑ j ∈ Finset.Icc 1 t, (∏ k ∈ Finset.Icc j t, R k) * (1 - R (j - 1)) * M j -
      R t * M (t + 1) := by
  induction t with
  | zero =>
    have := hR 0
    have e : B 1 = -(R 0 * M 1) := by field_simp at h9; linarith
    simp [e]
  | succ t ih =>
    have hB : B (t + 2) = R (t + 1) * (B (t + 1) + D t + M (t + 1) - M (t + 2)) := by
      have := hR (t + 1)
      have e : B (t + 2) / R (t + 1) = B (t + 1) + D t + M (t + 1) - M (t + 2) := by
        linarith [h8 t]
      rw [← e]
      field_simp
    have s1 : ∑ j ∈ Finset.range t, (∏ k ∈ Finset.Ioc j (t + 1), R k) * D j =
        R (t + 1) * ∑ j ∈ Finset.range t, (∏ k ∈ Finset.Ioc j t, R k) * D j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_Ioc_succ_top (by have := Finset.mem_range.1 hj; omega)]
      ring
    have s2 : ∏ k ∈ Finset.Ioc t (t + 1), R k = R (t + 1) := by
      rw [Finset.prod_Ioc_succ_top le_rfl, Finset.Ioc_self, Finset.prod_empty, one_mul]
    have s3 : ∑ j ∈ Finset.Icc 1 t, (∏ k ∈ Finset.Icc j (t + 1), R k) * (1 - R (j - 1)) * M j =
        R (t + 1) * ∑ j ∈ Finset.Icc 1 t, (∏ k ∈ Finset.Icc j t, R k) * (1 - R (j - 1)) * M j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_Icc_succ_top (by have := (Finset.mem_Icc.1 hj).2; omega)]
      ring
    have s4 : ∏ k ∈ Finset.Icc (t + 1) (t + 1), R k = R (t + 1) := by
      rw [Finset.Icc_self, Finset.prod_singleton]
    rw [hB, ih, Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1), s1, s2,
      s3, s4, Nat.add_sub_cancel]
    ring

/-- LS, (16.16.10), p. 721, as printed, is false: with `R₀ = 2`, `R_t = 1` (`t ≥ 1`), `M ≡ 0`,
`D₀ = 1`, `D_t = 0` (`t ≥ 1`), (16.16.8)–(16.16.9) give `B₂ = 1`, while the printed formula at
`t = 1`, `∑_{j=0}^{0} (∏_{k=j}^{1} R_k)D_j + ∑_{j=1}^{0}(…) − R₁M₂`, gives `2`. -/
theorem ck_eq_16_16_10_printed_false : ∃ R M B D : ℕ → ℝ, (∀ t, R t ≠ 0) ∧
    M 1 + B 1 / R 0 = 0 ∧
    (∀ t, M (t + 2) - M (t + 1) + B (t + 2) / R (t + 1) = B (t + 1) + D t) ∧
    B 2 ≠ ∑ j ∈ Finset.range 1, (∏ k ∈ Finset.Icc j 1, R k) * D j +
      ∑ j ∈ Finset.Icc 1 0, (∏ k ∈ Finset.Icc j 1, R k) * (1 - R (j - 1)) * M j - R 1 * M 2 := by
  refine ⟨fun t => if t = 0 then 2 else 1, fun _ => 0, fun t => if 2 ≤ t then 1 else 0,
    fun t => if t = 0 then 1 else 0, fun t => by dsimp only; split_ifs <;> norm_num,
    by norm_num, ?_, ?_⟩
  · intro t
    rcases t with _ | t
    · norm_num
    · simp only [show ¬ t + 1 + 1 = 0 by omega, show 2 ≤ t + 1 + 2 by omega,
        show ¬ t + 1 = 0 by omega, show 2 ≤ t + 1 + 1 by omega, ↓reduceIte]
      norm_num
  · simp

/-- LS, footnote 22, p. 723: if `u₁/u₂` is constant along rays, `g_i(κ) = u_i(κc₁, κc₂, n)`
with `g_i'(1) = ∑_j u_{ji}c_j` (Assumption 1, homothetic `f`), then
`∑_j u_{j1}c_j/u₁ = ∑_j u_{j2}c_j/u₂`. -/
theorem ck_homothetic {g1 g2 : ℝ → ℝ} {d1 d2 : ℝ} (hd1 : HasDerivAt g1 d1 1)
    (hd2 : HasDerivAt g2 d2 1) (hhom : ∀ κ > 0, g1 κ * g2 1 = g1 1 * g2 κ) (hg1 : g1 1 ≠ 0)
    (hg2 : g2 1 ≠ 0) : d1 / g1 1 = d2 / g2 1 := by
  have hF : HasDerivAt (fun κ => g1 κ * g2 1 - g1 1 * g2 κ) (d1 * g2 1 - g1 1 * d2) 1 :=
    (hd1.mul_const (g2 1)).sub (hd2.const_mul (g1 1))
  have hev : (fun κ => g1 κ * g2 1 - g1 1 * g2 κ) =ᶠ[𝓝 1] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds one_pos] with κ hκ
    rw [hhom κ hκ, sub_self]
  have h0 : HasDerivAt (fun κ => g1 κ * g2 1 - g1 1 * g2 κ) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  have e := hF.unique h0
  field_simp
  linarith

/-- LS, p. 723: under Assumption 1, `u(c₁, c₂, ℓ) = V(f(c₁, c₂), ℓ)` gives `u_i = V₁f_i` and
`u_{3i} = V₁₂f_i`, so `u_{3i}/u_i = V₁₂/V₁` for `i = 1, 2`. -/
theorem ck_assumption1 {V1 V12 fi ui u3i : ℝ} (hV : V1 ≠ 0) (hf : fi ≠ 0) (hu : ui = V1 * fi)
    (hu3 : u3i = V12 * fi) : u3i / ui = V12 / V1 := by
  rw [hu, hu3]
  field_simp

/-- **(16.16.13)** (LS, pp. 722–723): the household's conditions for (16.16.12) with multiplier
`λ`, `wu₁ = λq(1 + τ^{c1})`, `wu₂ = λq`, `wu₃ = λq(1 − τⁿ)` (`w = βᵗπ_t`), and at the root
(`w = q = 1`, `τ^{c1}₀ = 0`) `λ = u₂(s⁰)`, give `q = wu₂/u₂(s⁰)`, `1 + τ^{c1} = u₁/u₂`,
`1 − τⁿ = u₃/u₂`. -/
theorem eq_16_16_13 {w q u1 u2 u3 u20 τc τn : ℝ} (hw : w ≠ 0) (hu2 : u2 ≠ 0) (hu20 : u20 ≠ 0)
    (h1 : w * u1 = u20 * q * (1 + τc)) (h2 : w * u2 = u20 * q) (h3 : w * u3 = u20 * q * (1 - τn)) :
    q = w * u2 / u20 ∧ 1 + τc = u1 / u2 ∧ 1 - τn = u3 / u2 := by
  refine ⟨by field_simp; linarith, ?_, ?_⟩
  · rw [eq_div_iff hu2]
    refine mul_left_cancel₀ hw ?_
    rw [h1]
    linear_combination (1 + τc) * h2
  · rw [eq_div_iff hu2]
    refine mul_left_cancel₀ hw ?_
    rw [h3]
    linear_combination (1 - τn) * h2

/-- **(16.16.14)** (LS, p. 723): with (16.16.13), the summand of the present-value budget
(16.16.12) is `q[(1 + τ^{c1})c₁ + c₂ − (1 − τⁿ)n] = w[u₁c₁ + u₂c₂ − u₃n]/u₂(s⁰)`; summing gives
the implementability condition (16.16.14). -/
theorem eq_16_16_14 {w q u1 u2 u3 u20 τc τn c1 c2 n : ℝ} (hu2 : u2 ≠ 0)
    (hq : q = w * u2 / u20) (hc : 1 + τc = u1 / u2) (hn : 1 - τn = u3 / u2) :
    q * ((1 + τc) * c1 + c2 - (1 - τn) * n) = w * (u1 * c1 + u2 * c2 - u3 * n) / u20 := by
  rw [hq, hc, hn]
  field_simp

/-- **(16.16.16)** (LS, p. 723): dividing the Ramsey first-order condition (16.16.15)
`(1 + Φ)u_i + Φ(∑_j u_{ji}c_j − u_{3i}n) = θ` by `u_i`. -/
theorem eq_16_16_16 {Φ θ ui Si u3i n : ℝ} (hu : ui ≠ 0)
    (h15 : (1 + Φ) * ui + Φ * (Si - u3i * n) = θ) :
    (1 + Φ) + Φ * (Si / ui - u3i / ui * n) = θ / ui := by
  rw [← h15]
  field_simp

/-- LS, p. 724: by footnote 22 and Assumption 1 the left sides of (16.16.16) for `i = 1, 2`
coincide; with `θ ≠ 0` this gives `u₁ = u₂`, and by (16.16.13b) `τ^{c1} = 0`. -/
theorem ck_tau_c1_zero {Φ θ u1 u2 S1 S2 u31 u32 n τc : ℝ} (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0)
    (hθ : θ ≠ 0) (h1 : (1 + Φ) + Φ * (S1 / u1 - u31 / u1 * n) = θ / u1)
    (h2 : (1 + Φ) + Φ * (S2 / u2 - u32 / u2 * n) = θ / u2) (hS : S1 / u1 = S2 / u2)
    (hV : u31 / u1 = u32 / u2) (h13b : 1 + τc = u1 / u2) : u1 = u2 ∧ τc = 0 := by
  have e : θ / u1 = θ / u2 := by rw [← h1, ← h2, hS, hV]
  have hu : u1 = u2 := by
    field_simp at e
    linarith
  refine ⟨hu, ?_⟩
  rw [hu, div_self hu2] at h13b
  linarith

/-- **(16.16.17)** (LS, p. 724): with `τ^{c1} = 0`, `n = c₁ + c₂ + g` and (16.16.13c), the
period surplus is `τⁿn − g = (1 − u₃/u₂)(c₁ + c₂ + g) − g`; the present value is then that of
(16.14.1) (`eq_16_14_1`). -/
theorem eq_16_16_17 {u2 u3 c1 c2 g n τ : ℝ} (hfeas : c1 + c2 + g = n)
    (hn : 1 - τ = u3 / u2) : τ * n - g = (1 - u3 / u2) * (c1 + c2 + g) - g := by
  rw [← hn, hfeas]
  ring

/-- **(16.16.20)** (LS, p. 725): the price-level rule (16.16.18) at `t`,
`P_t b_t = P_{t−1}(g_{t−1} − τ_{t−1}ⁿn_{t−1}) + M_t + B_t`, and the budget (16.16.8) with
`R_t = 1` give `(M_{t+1} + B_{t+1})/P_t = b_t`. -/
theorem eq_16_16_20 {P b Pm1 Dm1 M B M' B' : ℝ} (hP : P ≠ 0)
    (hrule : P * b = Pm1 * Dm1 + M + B) (h8 : M' - M + B' / 1 = B + Pm1 * Dm1) :
    (M' + B') / P = b := by
  rw [div_eq_iff hP]
  linarith

/-- LS, p. 725: the verification that the Friedman rule `R_t = 1` is an equilibrium. With
`K = g_t − τ_tⁿn_t + b_t`, the rule (16.16.18) at `t + 1` and (16.16.20) give
`P_{t+1}(s)b_{t+1}(s) = P_tK`; with the prices (16.16.13a) `q(s) = βπ(s)u₁(s)/u₁` (as
`u₁ = u₂`) and the nonmonetary budget (16.16.11) `∑ q b_{t+1} = K`, the nominal rate
(16.16.7) is `1`. (The book's display drops `n_t` twice, writing `g_t − τ_tⁿ`.) -/
theorem ck_R_one {β P u1 K : ℝ} {pc u1s bs Ps : S → ℝ} (hP : 0 < P) (hu : u1 ≠ 0) (hK : K ≠ 0)
    (hb : ∀ s, bs s ≠ 0) (hrule : ∀ s, Ps s * bs s = P * K)
    (hbud : ∑ s, β * pc s * u1s s / u1 * bs s = K) :
    (u1 / P) / (β * ∑ s, pc s * u1s s / Ps s) = 1 := by
  have hPs : ∀ s, Ps s = P * K / bs s := fun s => by
    rw [eq_div_iff (hb s)]
    exact hrule s
  have e : β * ∑ s, pc s * u1s s / Ps s =
      u1 / (P * K) * ∑ s, β * pc s * u1s s / u1 * bs s := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hPs]
    have := hb s
    field_simp
  rw [e, hbud]
  have hP' := hP.ne'
  field_simp

omit [Fintype S] in
/-- LS, pp. 721–722, why Assumption 2 is needed: the rule (16.16.18) sets
`P_{t+1}(s)b_{t+1}(s)` equal to one number `N` at all successors `s`; with positive price
levels, real debt cannot be positive in one successor state and negative in another. -/
theorem ck_sign_problem {N : ℝ} {Ps bs : S → ℝ} (hP : ∀ s, 0 < Ps s)
    (hrule : ∀ s, Ps s * bs s = N) (s1 s2 : S) : ¬ (0 < bs s1 ∧ bs s2 < 0) := by
  rintro ⟨h1, h2⟩
  have a := mul_pos (hP s1) h1
  have b := mul_neg_of_pos_of_neg (hP s2) h2
  rw [hrule] at a b
  linarith

/-- **(16.17.1)** (LS, p. 728): solving the rule (16.16.18) for `b_t` and substituting into
(16.16.17): the beginning-of-period nominal liabilities over the price level equal the real value
`V` of current and future surpluses. -/
theorem eq_16_17_1 {P b Pm1 Dm1 M B V : ℝ} (hP : P ≠ 0) (hrule : P * b = Pm1 * Dm1 + M + B)
    (h1617 : b = V) : (M + B + Pm1 * Dm1) / P = V := by
  rw [← h1617, div_eq_iff hP]
  linarith

/-- LS, §16.17.2–§16.17.3, pp. 729–730: the nominal rate (16.16.7) is unchanged when all price
levels are multiplied by `κ ≠ 0`. -/
theorem fp_scale_R {β κ P u1 : ℝ} {pc u1s Ps : S → ℝ} (hκ : κ ≠ 0) :
    (u1 / (κ * P)) / (β * ∑ s, pc s * u1s s / (κ * Ps s)) =
      (u1 / P) / (β * ∑ s, pc s * u1s s / Ps s) := by
  have e : β * ∑ s, pc s * u1s s / (κ * Ps s) = κ⁻¹ * (β * ∑ s, pc s * u1s s / Ps s) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by field_simp
  rw [e]
  rcases eq_or_ne (β * ∑ s, pc s * u1s s / Ps s) 0 with hX | hX
  · simp [hX]
  · field_simp

/-- LS, §16.17.2, p. 729: multiplying money, bonds and prices by `κ > 0` preserves the
cash-in-advance constraint (16.16.4) and the government budget (16.16.8); in particular the
quantity equation `P₀c₁₀ = M₁` scales: a time-0 open-market operation raises all prices
proportionately. -/
theorem fp_scale_budget {κ P c1 M' M B B' R Pm1 Dm1 : ℝ} (hκ : 0 < κ) :
    (κ * P * c1 ≤ κ * M' ↔ P * c1 ≤ M') ∧
      (κ * M' - κ * M + κ * B' / R = κ * B + κ * Pm1 * Dm1 ↔ M' - M + B' / R = B + Pm1 * Dm1) := by
  constructor
  · rw [mul_assoc]
    exact mul_le_mul_iff_of_pos_left hκ
  · constructor
    · intro h
      have : κ * (M' - M + B' / R) = κ * (B + Pm1 * Dm1) := by
        rw [mul_div_assoc] at h
        linarith
      exact mul_left_cancel₀ hκ.ne' this
    · intro h
      rw [mul_div_assoc]
      linear_combination κ * h

/-- LS, §16.17.3, pp. 730–731: sunspot indeterminacy under an interest-rate peg. Given the peg
and `P_t`, (16.16.7) fixes only `∑ a(s)/P_{t+1}(s)` (`a = βπu₁ > 0`); with two successor states
there are infinitely many positive price pairs with `a₁/P₁ + a₂/P₂ = V`. -/
theorem fp_sunspot {a1 a2 V : ℝ} (ha1 : 0 < a1) (ha2 : 0 < a2) (hV : 0 < V) :
    {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ a1 / p.1 + a2 / p.2 = V}.Infinite := by
  let f : ℝ → ℝ × ℝ := fun y => (1 / y, a2 / (V - a1 * y))
  have hinj : Set.InjOn f (Set.Ioo 0 (V / a1)) := by
    intro y _ y' _ hyy
    have := congrArg Prod.fst hyy
    simpa [f] using this
  have hmaps : f '' Set.Ioo 0 (V / a1) ⊆
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ a1 / p.1 + a2 / p.2 = V} := by
    rintro _ ⟨y, ⟨hy0, hy1⟩, rfl⟩
    have hy : a1 * y < V := by rwa [lt_div_iff₀ ha1, mul_comm] at hy1
    have hpos : 0 < V - a1 * y := by linarith
    refine ⟨one_div_pos.2 hy0, div_pos ha2 hpos, ?_⟩
    simp only [f]
    field_simp
    ring
  exact ((Set.Ioo_infinite (div_pos hV ha1)).image hinj).mono hmaps

/-- LS, §16.17.4, p. 731: with `R > 1` and `λ > 0`, (16.16.5d,e) give `μ = λ(1 − 1/R) > 0`, so
the cash-in-advance constraint binds (complementary slackness) and `P_t = M_{t+1}/c_{1t}`. -/
theorem fp_cia_binds {lam μ lamN R P c1 M' : ℝ} (hR : 1 < R) (hl : 0 < lam) (hc : c1 ≠ 0)
    (h5d : lam = μ + lamN) (h5e : lam / R = lamN) (hcs : μ * (M' - P * c1) = 0) :
    0 < μ ∧ P = M' / c1 := by
  have hR0 : 0 < R := by linarith
  have hμ : μ = lam * (1 - 1 / R) := by rw [← h5e] at h5d; field_simp at h5d ⊢; linarith
  have hpos : 0 < μ := by
    rw [hμ]
    have : 1 / R < 1 := by rw [div_lt_one hR0]; exact hR
    exact mul_pos hl (by linarith)
  refine ⟨hpos, ?_⟩
  have := (mul_eq_zero.1 hcs).resolve_left hpos.ne'
  rw [eq_div_iff hc]
  linarith

/-- **(16.17.4)** (LS, p. 731): the fiscal rule `τ^h = M_t/P_t − c_{1t}` together with the
cash-in-advance constraint at equality, `M_{t+1} = P_tc_{1t}`, is the budget (16.17.2),
`M_{t+1} − M_t = −P_tτ^h`. -/
theorem eq_16_17_4 {P M M' c1 τh : ℝ} (hP : P ≠ 0) (hrule : τh = M / P - c1)
    (hcia : M' = P * c1) : M' - M = -P * τh := by
  rw [hrule, hcia]
  field_simp
  ring

/-- LS, p. 731: for `t ≥ 1`, given the real transfer `τ^h` and `c_{1t}`, the fiscal rule
(16.17.4) with `M_t > 0` determines the price level: `P_t = M_t/(τ^h + c_{1t})`. -/
theorem fp_fiscal_determinate {M c1 τh P P' : ℝ} (hM : 0 < M) (hP : 0 < P) (hP' : 0 < P')
    (h : τh = M / P - c1) (h' : τh = M / P' - c1) : P = P' := by
  have e : M / P = M / P' := by linarith
  rw [div_eq_div_iff hP.ne' hP'.ne'] at e
  exact mul_left_cancel₀ hM.ne' (by linarith)

/-- **(16.17.5)** (LS, p. 732): at `t = 0`, with `M₀ = 0`, the fiscal rule is
`τ₀^h = −c₁₀`; every `P₀ > 0`, with `M₁ = P₀c₁₀`, satisfies (16.17.3), the cash-in-advance
constraint at equality and (16.17.4): the initial price level is indeterminate. -/
theorem eq_16_17_5 (c10 : ℝ) :
    {P0 : ℝ | 0 < P0 ∧ ∃ M1 τ0 : ℝ, τ0 = 0 / P0 - c10 ∧ M1 = -P0 * τ0 ∧ P0 * c10 = M1} =
      Set.Ioi 0 := by
  ext P0
  simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, P0 * c10, -c10, by simp, by ring, rfl⟩

end LS.OptimalTaxation
