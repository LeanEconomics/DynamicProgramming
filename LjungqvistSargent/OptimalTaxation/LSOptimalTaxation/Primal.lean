/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOptimalTaxation.Ramsey

/-!
# The primal approach to the Ramsey problem (LS §16.5, pp. 671–675)

Ljungqvist and Sargent (LS), §16.5. The government chooses an allocation directly, subject to
feasibility and an implementability condition that guarantees prices and taxes supporting it as
a competitive equilibrium.

* Step 1: the household's first-order conditions give the Arrow–Debreu prices
  `q_t⁰ = βᵗu_c(t)/u_c(0)` and the after-tax wage `(1 − τ_tⁿ)w_t = u_ℓ(t)/u_c(t)` (16.5.3), and the
  arbitrage condition (16.5.4) (`eq_16_5_3`, `eq_16_5_3a`, `eq_16_5_4`).
* Step 2: in every competitive equilibrium the implementability condition (16.5.5)–(16.5.6)
  holds, `∑ βᵗ[u_c(t)c_t − u_ℓ(t)n_t] = A` with `A = u_c(0){[(1 − τ_0^k)F_k(0) + 1 − δ]k_0 + b_0}`
  (`eq_16_5_5`).
* **The primal approach** on the infinite horizon (`pr_implementable_ce`, `pr_primal_approach`):
  an allocation is a competitive-equilibrium allocation for some policy with the given `τ_0^k`
  and `b_0` if and only if it is feasible, satisfies the implementability condition and the
  capital transversality condition `βᵗu_c(t)k_{t+1} → 0`. Prices and taxes are recovered as in
  Step 4, and the debt from the present value of the remaining primary surpluses. The capital
  transversality condition is needed in the converse, which the book's Step 3 leaves implicit.
  Hence the Ramsey problem is the primal problem (`pr_ramsey_iff_primal`); a concrete competitive
  equilibrium shows the definitions are not vacuous (`pr_ce_instance`).
* Step 3: the function `V` (16.5.7), the first-order conditions of the Lagrangian (16.5.8)
  (`pr_J_deriv_c`, `pr_J_deriv_n`, `pr_J_deriv_k`, `pr_J_deriv_c0`, `pr_J_deriv_n0`) and their
  consequences (16.5.9a–d) (`eq_16_5_9`); with `Φ = 0`, `V = u` and the conditions are the
  planner's (`pr_V_phi_zero`).
* §16.5.2: with a time-invariant limit, (16.5.11) and (16.5.12) hold and the limiting capital
  tax is zero (`eq_16_5_11`, `eq_16_5_12`, `pr_zero_capital_tax`).

The capital levy of §16.6 is in `LSOptimalTaxation.Levy`.
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- The summand of the implementability condition (16.5.5), `βᵗ[u_c(t)c_t − u_ℓ(t)n_t]`. -/
noncomputable def prImpl (E : RamseyEconomy) (c n : ℕ → ℝ) (t : ℕ) : ℝ :=
  E.β ^ t * (E.uc (c t) (1 - n t) * c t - E.ul (c t) (1 - n t) * n t)

/-- LS, (16.5.6), p. 673: `A = u_c(0){[(1 − τ_0^k)F_k(0) + 1 − δ]k_0 + b_0}`. -/
noncomputable def prA (E : RamseyEconomy) (c n k : ℕ → ℝ) (τk0 b0 : ℝ) : ℝ :=
  E.uc (c 0) (1 - n 0) * (((1 - τk0) * E.Fk (k 0) (n 0) + 1 - E.δ) * k 0 + b0)

/-- **(16.5.3)** (LS, p. 672): from the household's first-order conditions
`βᵗu_c(t) − λq_t⁰ = 0` and `−βᵗu_ℓ(t) + λq_t⁰(1 − τ_tⁿ)w_t = 0` with `q_0⁰ = 1`:
`q_t⁰ = βᵗu_c(t)/u_c(0)` and `(1 − τ_tⁿ)w_t = u_ℓ(t)/u_c(t)`. -/
theorem eq_16_5_3 {β lam q q0 uc uc0 ul τn w : ℝ} (t : ℕ) (hβ : β ≠ 0) (hq0 : q0 = 1)
    (huc0 : uc0 ≠ 0) (huc : uc ≠ 0) (h0 : β ^ 0 * uc0 - lam * q0 = 0)
    (hc : β ^ t * uc - lam * q = 0) (hn : -(β ^ t * ul) + lam * q * (1 - τn) * w = 0) :
    q = β ^ t * uc / uc0 ∧ (1 - τn) * w = ul / uc := by
  subst hq0
  have hlam : lam = uc0 := by simp at h0; linarith
  rw [hlam] at hc hn
  have hq : q = β ^ t * uc / uc0 := by field_simp; linarith
  refine ⟨hq, ?_⟩
  have hb : β ^ t ≠ 0 := pow_ne_zero _ hβ
  have hq' : uc0 * q = β ^ t * uc := by rw [hq]; field_simp
  have h2 : β ^ t * (uc * (1 - τn) * w - ul) = 0 := by
    linear_combination hn - (1 - τn) * w * hq'
  have := (mul_eq_zero.1 h2).resolve_left hb
  rw [eq_div_iff huc]
  linarith

/-- **(16.5.3a)** (LS, p. 672): with `u_c(t) = βu_c(t+1)R_t` (16.2.10), the price
`q_t⁰ = ∏_{i<t} R_i⁻¹` is `βᵗu_c(t)/u_c(0)`. -/
theorem eq_16_5_3a {β : ℝ} {uc R : ℕ → ℝ} (hβ : β ≠ 0) (huc : ∀ t, uc t ≠ 0)
    (hfoc : ∀ t, uc t = β * uc (t + 1) * R t) (t : ℕ) : hhQ R t = β ^ t * uc t / uc 0 := by
  induction t with
  | zero => simp [hhQ, huc 0]
  | succ t ih =>
    rw [hhQ_succ, ih]
    have hR : R t = uc t / (β * uc (t + 1)) := by
      field_simp [huc (t + 1)]
      linarith [hfoc t]
    rw [hR]
    field_simp [huc t, huc (t + 1), huc 0]
    ring

/-- **(16.5.4)** (LS, p. 672): `q_t⁰/q_{t+1}⁰ = (1 − τ_{t+1}^k)r_{t+1} + 1 − δ`. -/
theorem eq_16_5_4 {δ : ℝ} {R τk r : ℕ → ℝ} (t : ℕ) (hq : hhQ R t ≠ 0) (hR : R t ≠ 0)
    (hna : R t = (1 - τk (t + 1)) * r (t + 1) + 1 - δ) :
    hhQ R t / hhQ R (t + 1) = (1 - τk (t + 1)) * r (t + 1) + 1 - δ := by
  rw [hhQ_succ, ← hna]
  field_simp

/-- **(16.5.5)** (LS, p. 673), Step 2: in every competitive equilibrium with positive marginal
utility of consumption, the implementability condition holds:
`∑_{t=0}^∞ βᵗ[u_c(t)c_t − u_ℓ(t)n_t] = A(c_0, n_0, τ_0^k, b_0)`, as the limit of partial sums. -/
theorem eq_16_5_5 {E : RamseyEconomy} {c n k g τk τn b r w R : ℕ → ℝ} (hβ : E.β ≠ 0)
    (huc : ∀ t, 0 < E.uc (c t) (1 - n t)) (hce : rmIsCE E c n k g τk τn b r w R) :
    Tendsto (fun T => ∑ t ∈ Finset.range T, prImpl E c n t) atTop
      (𝓝 (prA E c n k (τk 0) (b 0))) := by
  obtain ⟨_, hfirm, hRpos, hfoc, hul, hna, hbud, htk, htb, _⟩ := hce
  have hR : ∀ t, R t ≠ 0 := fun t => (hRpos t).ne'
  have h := eq_16_2_14_partial hR hbud hna htk htb
  have hq := eq_16_5_3a (uc := fun t => E.uc (c t) (1 - n t)) hβ (fun t => (huc t).ne') hfoc
  have huc0 := (huc 0).ne'
  have e : ∀ t, prImpl E c n t =
      E.uc (c 0) (1 - n 0) * (hhQ R t * (c t - (1 - τn t) * w t * n t)) := by
    intro t
    rw [hq t]
    unfold prImpl
    rw [hul t]
    field_simp
  simp_rw [e, ← Finset.mul_sum]
  have := h.const_mul (E.uc (c 0) (1 - n 0))
  unfold prA
  rwa [← (hfirm 0).1]

/-- The return `R_t = u_c(t)/(βu_c(t+1))` supporting an allocation (Step 4, from (16.5.3a)). -/
noncomputable def prR (E : RamseyEconomy) (c n : ℕ → ℝ) (t : ℕ) : ℝ :=
  E.uc (c t) (1 - n t) / (E.β * E.uc (c (t + 1)) (1 - n (t + 1)))

/-- The labour tax from (16.5.3b): `τ_tⁿ = 1 − u_ℓ(t)/(u_c(t)F_n(t))`. -/
noncomputable def prTauN (E : RamseyEconomy) (c n k : ℕ → ℝ) (t : ℕ) : ℝ :=
  1 - E.ul (c t) (1 - n t) / (E.uc (c t) (1 - n t) * E.Fn (k t) (n t))

/-- The capital tax from (16.5.4): `τ_0^k` given and
`τ_{t+1}^k = 1 − (R_t − 1 + δ)/F_k(t+1)`. -/
noncomputable def prTauK (E : RamseyEconomy) (c n k : ℕ → ℝ) (τk0 : ℝ) : ℕ → ℝ
  | 0 => τk0
  | t + 1 => 1 - (prR E c n t - 1 + E.δ) / E.Fk (k (t + 1)) (n (t + 1))

/-- The household's wealth at `t` implied by the implementability condition:
`a_t = (A − ∑_{s<t} βˢ[u_c c − u_ℓ n](s))/(βᵗu_c(t))`, the value of the remaining present
value of consumption net of labour income. -/
noncomputable def prWealth (E : RamseyEconomy) (c n k : ℕ → ℝ) (τk0 b0 : ℝ) (t : ℕ) : ℝ :=
  (prA E c n k τk0 b0 - ∑ s ∈ Finset.range t, prImpl E c n s) /
    (E.β ^ t * E.uc (c t) (1 - n t))

/-- The government debt `b_t = a_t − [(1 − τ_t^k)F_k(t) + 1 − δ]k_t` supporting the allocation. -/
noncomputable def prDebt (E : RamseyEconomy) (c n k : ℕ → ℝ) (τk0 b0 : ℝ) (t : ℕ) : ℝ :=
  prWealth E c n k τk0 b0 t -
    ((1 - prTauK E c n k τk0 t) * E.Fk (k t) (n t) + 1 - E.δ) * k t

/-- LS, §16.5.1, Step 4 (p. 674), on the infinite horizon: a feasible allocation satisfying the
implementability condition (16.5.5) and the capital transversality condition
`βᵗu_c(t)k_{t+1} → 0` is a competitive equilibrium, supported by the prices `r = F_k`, `w = F_n`,
`R_t = u_c(t)/(βu_c(t+1))`, the taxes (16.5.3b), (16.5.4) and the debt `prDebt`, with the given
`τ_0^k` and `b_0`. -/
theorem pr_implementable_ce {E : RamseyEconomy} {c n k g : ℕ → ℝ} {τk0 b0 : ℝ}
    (hβ : 0 < E.β) (huc : ∀ t, 0 < E.uc (c t) (1 - n t)) (hFk : ∀ t, E.Fk (k t) (n t) ≠ 0)
    (hFn : ∀ t, E.Fn (k t) (n t) ≠ 0)
    (heul : ∀ t, E.F (k t) (n t) = E.Fk (k t) (n t) * k t + E.Fn (k t) (n t) * n t)
    (hfeas : rmFeasible E c n k g)
    (himpl : Tendsto (fun T => ∑ t ∈ Finset.range T, prImpl E c n t) atTop
      (𝓝 (prA E c n k τk0 b0)))
    (htvc : Tendsto (fun T => E.β ^ T * E.uc (c T) (1 - n T) * k (T + 1)) atTop (𝓝 0)) :
    rmIsCE E c n k g (prTauK E c n k τk0) (prTauN E c n k) (prDebt E c n k τk0 b0)
      (fun t => E.Fk (k t) (n t)) (fun t => E.Fn (k t) (n t)) (prR E c n) := by
  set A := prA E c n k τk0 b0 with hA
  set S : ℕ → ℝ := fun T => ∑ t ∈ Finset.range T, prImpl E c n t with hS
  have hβ0 : E.β ≠ 0 := hβ.ne'
  have hucne : ∀ t, E.uc (c t) (1 - n t) ≠ 0 := fun t => (huc t).ne'
  have hRpos : ∀ t, 0 < prR E c n t := fun t => by
    unfold prR
    have := huc t
    have := huc (t + 1)
    positivity
  have hfoc : ∀ t, E.uc (c t) (1 - n t) =
      E.β * E.uc (c (t + 1)) (1 - n (t + 1)) * prR E c n t := by
    intro t
    unfold prR
    field_simp [hucne (t + 1)]
  have hna : ∀ t, prR E c n t =
      (1 - prTauK E c n k τk0 (t + 1)) * E.Fk (k (t + 1)) (n (t + 1)) + 1 - E.δ := by
    intro t
    simp only [prTauK]
    field_simp [hFk (t + 1)]
    ring
  have hq := eq_16_5_3a (uc := fun t => E.uc (c t) (1 - n t)) hβ0 hucne hfoc
  -- wealth identities
  have hW : ∀ t, prWealth E c n k τk0 b0 t =
      ((1 - prTauK E c n k τk0 t) * E.Fk (k t) (n t) + 1 - E.δ) * k t +
        prDebt E c n k τk0 b0 t := by
    intro t; unfold prDebt; ring
  have hWsucc : ∀ t, prWealth E c n k τk0 b0 (t + 1) / prR E c n t =
      (A - S (t + 1)) / (E.β ^ t * E.uc (c t) (1 - n t)) := by
    intro t
    unfold prWealth prR
    rw [← hA]
    field_simp [hucne t, hucne (t + 1)]
    ring
  have hbud : ∀ t, c t + k (t + 1) + prDebt E c n k τk0 b0 (t + 1) / prR E c n t =
      (1 - prTauN E c n k t) * E.Fn (k t) (n t) * n t +
        ((1 - prTauK E c n k τk0 t) * E.Fk (k t) (n t) + 1 - E.δ) * k t +
          prDebt E c n k τk0 b0 t := by
    intro t
    have hd : prDebt E c n k τk0 b0 (t + 1) =
        prWealth E c n k τk0 b0 (t + 1) - prR E c n t * k (t + 1) := by
      unfold prDebt; rw [hna t]
    have e1 : k (t + 1) + prDebt E c n k τk0 b0 (t + 1) / prR E c n t =
        prWealth E c n k τk0 b0 (t + 1) / prR E c n t := by
      rw [hd]; field_simp [(hRpos t).ne']; ring
    have e2 : (1 - prTauN E c n k t) * E.Fn (k t) (n t) * n t =
        E.ul (c t) (1 - n t) / E.uc (c t) (1 - n t) * n t := by
      unfold prTauN; field_simp [hFn t, hucne t]; ring
    have e3 : S (t + 1) = S t + prImpl E c n t := by
      simp only [hS, Finset.sum_range_succ]
    have e4 : prWealth E c n k τk0 b0 t = (A - S t) / (E.β ^ t * E.uc (c t) (1 - n t)) := by
      unfold prWealth; rw [← hA]
    have key : c t + prWealth E c n k τk0 b0 (t + 1) / prR E c n t =
        (1 - prTauN E c n k t) * E.Fn (k t) (n t) * n t + prWealth E c n k τk0 b0 t := by
      rw [hWsucc t, e2, e4, e3]
      unfold prImpl
      have hbt : E.β ^ t ≠ 0 := pow_ne_zero _ hβ0
      field_simp [hucne t, hbt]
      ring
    linarith [hW t, e1, key]
  refine ⟨hfeas, fun t => ⟨rfl, rfl⟩, hRpos, hfoc, ?_, hna, hbud, ?_, ?_, ?_⟩
  · intro t
    unfold prTauN
    field_simp [hFn t, hucne t]
    ring
  · have e : ∀ T, hhQ (prR E c n) T * k (T + 1) =
        (E.β ^ T * E.uc (c T) (1 - n T) * k (T + 1)) / E.uc (c 0) (1 - n 0) := by
      intro T; rw [hq T]; ring
    simp_rw [e]
    simpa using htvc.div_const (E.uc (c 0) (1 - n 0))
  · have e : ∀ T, hhQ (prR E c n) T * (prDebt E c n k τk0 b0 (T + 1) / prR E c n T) =
        (A - S (T + 1)) / E.uc (c 0) (1 - n 0) -
          (E.β ^ T * E.uc (c T) (1 - n T) * k (T + 1)) / E.uc (c 0) (1 - n 0) := by
      intro T
      have hd : prDebt E c n k τk0 b0 (T + 1) =
          prWealth E c n k τk0 b0 (T + 1) - prR E c n T * k (T + 1) := by
        unfold prDebt; rw [hna T]
      have hRT := (hRpos T).ne'
      have : prDebt E c n k τk0 b0 (T + 1) / prR E c n T =
          prWealth E c n k τk0 b0 (T + 1) / prR E c n T - k (T + 1) := by
        rw [hd]; field_simp
      rw [this, mul_sub, hWsucc T, hq T]
      have hbt : E.β ^ T ≠ 0 := pow_ne_zero _ hβ0
      field_simp [hucne T, hucne 0, hbt]
    simp_rw [e]
    have h1 : Tendsto (fun T => A - S (T + 1)) atTop (𝓝 0) := by
      have := ((tendsto_add_atTop_iff_nat 1).2 himpl)
      simpa using (tendsto_const_nhds (x := A)).sub this
    simpa using (h1.div_const (E.uc (c 0) (1 - n 0))).sub
      (htvc.div_const (E.uc (c 0) (1 - n 0)))
  · intro t
    have hb := hbud t
    have hf := hfeas t
    have he := heul t
    unfold prTauN at hb ⊢
    linarith

/-- The supporting debt starts at the given `b_0`, and the capital tax at the given `τ_0^k`. -/
theorem pr_initial {E : RamseyEconomy} {c n k : ℕ → ℝ} {τk0 b0 : ℝ}
    (huc0 : E.uc (c 0) (1 - n 0) ≠ 0) :
    prDebt E c n k τk0 b0 0 = b0 ∧ prTauK E c n k τk0 0 = τk0 := by
  refine ⟨?_, rfl⟩
  unfold prDebt prWealth prA
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul, prTauK]
  field_simp
  ring

/-- **The primal approach** (LS, §16.5, pp. 671–674), on the infinite horizon: given `τ_0^k` and
`b_0`, an allocation `(c, n, k)` is a competitive-equilibrium allocation for some policy with
these initial values if and only if it is feasible (16.2.3), satisfies the implementability
condition (16.5.5) and the capital transversality condition `βᵗu_c(t)k_{t+1} → 0`. -/
theorem pr_primal_approach {E : RamseyEconomy} {c n k g : ℕ → ℝ} {τk0 b0 : ℝ}
    (hβ : 0 < E.β) (huc : ∀ t, 0 < E.uc (c t) (1 - n t)) (hFk : ∀ t, E.Fk (k t) (n t) ≠ 0)
    (hFn : ∀ t, E.Fn (k t) (n t) ≠ 0)
    (heul : ∀ t, E.F (k t) (n t) = E.Fk (k t) (n t) * k t + E.Fn (k t) (n t) * n t) :
    (∃ τk τn b r w R : ℕ → ℝ, rmIsCE E c n k g τk τn b r w R ∧ τk 0 = τk0 ∧ b 0 = b0) ↔
      rmFeasible E c n k g ∧
      Tendsto (fun T => ∑ t ∈ Finset.range T, prImpl E c n t) atTop
        (𝓝 (prA E c n k τk0 b0)) ∧
      Tendsto (fun T => E.β ^ T * E.uc (c T) (1 - n T) * k (T + 1)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨τk, τn, b, r, w, R, hce, hτ, hb⟩
    have himpl := eq_16_5_5 hβ.ne' huc hce
    rw [hτ, hb] at himpl
    refine ⟨hce.1, himpl, ?_⟩
    obtain ⟨_, _, _, hfoc, _, _, _, htk, _⟩ := hce
    have hq := eq_16_5_3a (uc := fun t => E.uc (c t) (1 - n t)) hβ.ne'
      (fun t => (huc t).ne') hfoc
    have e : ∀ T, E.β ^ T * E.uc (c T) (1 - n T) * k (T + 1) =
        E.uc (c 0) (1 - n 0) * (hhQ R T * k (T + 1)) := by
      intro T; rw [hq T]; field_simp [(huc 0).ne']
    simp_rw [e]
    simpa using htk.const_mul (E.uc (c 0) (1 - n 0))
  · rintro ⟨hfeas, himpl, htvc⟩
    have hi := pr_initial (k := k) (τk0 := τk0) (b0 := b0) (huc 0).ne'
    exact ⟨_, _, _, _, _, _, pr_implementable_ce hβ huc hFk hFn heul hfeas himpl htvc,
      hi.2, hi.1⟩

/-- LS, §16.5.1, Step 3 (p. 673): the primal problem: maximize `∑ βᵗu(c_t, 1 − n_t)` over
feasible allocations with the given `k_0` satisfying the implementability condition (16.5.5)
(with the given `τ_0^k`, `b_0`) and the capital transversality condition. -/
def prIsPrimalOpt (E : RamseyEconomy) (u : ℝ → ℝ → ℝ) (c n k g : ℕ → ℝ) (τk0 b0 : ℝ) : Prop :=
  rmFeasible E c n k g ∧
  Tendsto (fun T => ∑ t ∈ Finset.range T, prImpl E c n t) atTop (𝓝 (prA E c n k τk0 b0)) ∧
  Tendsto (fun T => E.β ^ T * E.uc (c T) (1 - n T) * k (T + 1)) atTop (𝓝 0) ∧
  ∃ W, HasSum (fun t => E.β ^ t * u (c t) (1 - n t)) W ∧
    ∀ c' n' k' : ℕ → ℝ, ∀ W' : ℝ, k' 0 = k 0 → rmFeasible E c' n' k' g →
      Tendsto (fun T => ∑ t ∈ Finset.range T, prImpl E c' n' t) atTop
        (𝓝 (prA E c' n' k' τk0 b0)) →
      Tendsto (fun T => E.β ^ T * E.uc (c' T) (1 - n' T) * k' (T + 1)) atTop (𝓝 0) →
      HasSum (fun t => E.β ^ t * u (c' t) (1 - n' t)) W' → W' ≤ W

/-- LS, §16.5, p. 673: the Ramsey problem is the primal problem. When marginal utility of
consumption is positive, the marginal products are nonzero and `F` has constant returns
everywhere, an allocation is the allocation of a Ramsey plan with initial values `τ_0^k`, `b_0`
if and only if it solves the primal problem of Step 3. -/
theorem pr_ramsey_iff_primal {E : RamseyEconomy} {u : ℝ → ℝ → ℝ} {c n k g : ℕ → ℝ}
    {τk0 b0 : ℝ} (hβ : 0 < E.β) (huc : ∀ x l, 0 < E.uc x l) (hFk : ∀ x m, E.Fk x m ≠ 0)
    (hFn : ∀ x m, E.Fn x m ≠ 0) (heul : ∀ x m, E.F x m = E.Fk x m * x + E.Fn x m * m) :
    (∃ τk τn b r w R : ℕ → ℝ, rmIsRamsey E u c n k g τk τn b r w R ∧ τk 0 = τk0 ∧ b 0 = b0) ↔
      prIsPrimalOpt E u c n k g τk0 b0 := by
  constructor
  · rintro ⟨τk, τn, b, r, w, R, ⟨hce, W, hW, hopt⟩, hτ, hb⟩
    obtain ⟨hfeas, himpl, htvc⟩ := (pr_primal_approach (g := g) (τk0 := τk0) (b0 := b0) hβ
      (fun t => huc _ _) (fun t => hFk _ _) (fun t => hFn _ _) (fun t => heul _ _)).1
      ⟨τk, τn, b, r, w, R, hce, hτ, hb⟩
    refine ⟨hfeas, himpl, htvc, W, hW, ?_⟩
    intro c' n' k' W' hk0 hfeas' himpl' htvc' hW'
    have hce' := pr_implementable_ce hβ (fun t => huc _ _) (fun t => hFk _ _)
      (fun t => hFn _ _) (fun t => heul _ _) hfeas' himpl' htvc'
    have hi := pr_initial (c := c') (n := n') (k := k') (τk0 := τk0) (b0 := b0) (huc _ _).ne'
    exact hopt _ _ _ _ _ _ _ _ _ W' hce' hk0 (by rw [hi.1, hb]) (by rw [hi.2, hτ]) hW'
  · rintro ⟨hfeas, himpl, htvc, W, hW, hopt⟩
    have hi := pr_initial (c := c) (n := n) (k := k) (τk0 := τk0) (b0 := b0) (huc _ _).ne'
    refine ⟨_, _, _, _, _, _, ⟨pr_implementable_ce hβ (fun t => huc _ _) (fun t => hFk _ _)
      (fun t => hFn _ _) (fun t => heul _ _) hfeas himpl htvc, W, hW, ?_⟩, hi.2, hi.1⟩
    intro c' n' k' τk' τn' b' r' w' R' W' hce' hk0 hb0 hτ0 hW'
    have himpl' := eq_16_5_5 hβ.ne' (fun t => huc _ _) hce'
    rw [hτ0, hb0, hi.1, hi.2] at himpl'
    obtain ⟨hfeas', himpl'', htvc'⟩ := (pr_primal_approach (g := g) (τk0 := τk0) (b0 := b0) hβ
      (fun t => huc _ _) (fun t => hFk _ _) (fun t => hFn _ _) (fun t => heul _ _)).1
      ⟨τk', τn', b', r', w', R', hce', by rw [hτ0, hi.2], by rw [hb0, hi.1]⟩
    exact hopt c' n' k' W' hk0 hfeas' himpl'' htvc' hW'

/-- A concrete economy: `β = 1/2`, `δ = 1/2`, the linear technology `F(k, n) = (3/2)k + 2n` and
`u = log c + log ℓ` (`u_c = 1/c`, `u_ℓ = 1/ℓ`). -/
noncomputable def prExample : RamseyEconomy where
  β := 1 / 2
  δ := 1 / 2
  F := fun x m => 3 / 2 * x + 2 * m
  Fk := fun _ _ => 3 / 2
  Fn := fun _ _ => 2
  uc := fun x _ => 1 / x
  ul := fun _ l => 1 / l

/-- LS, Definition (p. 668), not vacuous: in `prExample` the stationary allocation `c = 1`,
`n = 1/2`, `k = 1` with `g = 1`, `τ_0^k = 0` and `b_0 = −2` (the government owns claims whose
interest finances its purchases) is a competitive equilibrium. -/
theorem pr_ce_instance :
    ∃ τk τn b r w R : ℕ → ℝ, rmIsCE prExample (fun _ => 1) (fun _ => 1 / 2) (fun _ => 1)
      (fun _ => 1) τk τn b r w R ∧ τk 0 = 0 ∧ b 0 = -2 := by
  refine (pr_primal_approach (E := prExample) (by norm_num [prExample])
    (fun t => by norm_num [prExample]) (fun t => by norm_num [prExample])
    (fun t => by norm_num [prExample]) (fun t => by norm_num [prExample])).2 ⟨?_, ?_, ?_⟩
  · intro t
    norm_num [prExample]
  · have e : ∀ t, prImpl prExample (fun _ => 1) (fun _ => 1 / 2) t = 0 := by
      intro t; norm_num [prImpl, prExample]
    simp_rw [e]
    norm_num [prA, prExample]
  · have e : ∀ T, prExample.β ^ T * prExample.uc 1 (1 - 1 / 2) * 1 = (1 / 2 : ℝ) ^ T := by
      intro T; norm_num [prExample]
    simp_rw [e]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- LS, (16.5.7), p. 673: `V(c, n, Φ) = u(c, 1 − n) + Φ[u_c c − u_ℓ n]`. -/
noncomputable def prV (u uc ul : ℝ → ℝ → ℝ) (Φ x m : ℝ) : ℝ :=
  u x (1 - m) + Φ * (uc x (1 - m) * x - ul x (1 - m) * m)

/-- LS, p. 675: with `Φ = 0`, `V = u`, so the Ramsey first-order conditions are the planner's. -/
theorem pr_V_phi_zero (u uc ul : ℝ → ℝ → ℝ) (x m : ℝ) : prV u uc ul 0 x m = u x (1 - m) := by
  simp [prV]

/-- LS, p. 673: the first-order condition of (16.5.8) for `c_t`, `t ≥ 1`: the terms
`βᵗ[V(c_t, n_t, Φ) − θ_t c_t]` have derivative `βᵗ[V_c(t) − θ_t]`, zero iff `V_c(t) = θ_t`. -/
theorem pr_J_deriv_c {β θ Vc x : ℝ} {V : ℝ → ℝ} (hβ : 0 < β) (t : ℕ) (hV : HasDerivAt V Vc x) :
    HasDerivAt (fun y => β ^ t * (V y - θ * y)) (β ^ t * (Vc - θ)) x ∧
      (β ^ t * (Vc - θ) = 0 ↔ Vc = θ) := by
  refine ⟨?_, ?_⟩
  · simpa using (hV.sub ((hasDerivAt_id x).const_mul θ)).const_mul (β ^ t)
  · have hb : β ^ t ≠ 0 := pow_ne_zero _ hβ.ne'
    rw [mul_eq_zero, sub_eq_zero]
    tauto

/-- LS, p. 673: the first-order condition of (16.5.8) for `n_t`, `t ≥ 1`: the terms
`βᵗ[V(c_t, n_t, Φ) + θ_t F(k_t, n_t)]` have derivative `βᵗ[V_n(t) + θ_t F_n(t)]`, zero iff
`V_n(t) = −θ_t F_n(t)`. -/
theorem pr_J_deriv_n {β θ Vn Fn x : ℝ} {V G : ℝ → ℝ} (hβ : 0 < β) (t : ℕ)
    (hV : HasDerivAt V Vn x) (hG : HasDerivAt G Fn x) :
    HasDerivAt (fun y => β ^ t * (V y + θ * G y)) (β ^ t * (Vn + θ * Fn)) x ∧
      (β ^ t * (Vn + θ * Fn) = 0 ↔ Vn = -θ * Fn) := by
  refine ⟨(hV.add (hG.const_mul θ)).const_mul (β ^ t), ?_⟩
  have hb : β ^ t ≠ 0 := pow_ne_zero _ hβ.ne'
  constructor
  · intro h
    have := (mul_eq_zero.1 h).resolve_left hb
    linarith
  · intro h
    rw [h]
    ring

/-- LS, p. 673: the first-order condition of (16.5.8) for `k_{t+1}`, `t ≥ 0`,
`θ_t = βθ_{t+1}[F_k(t+1) + 1 − δ]`: Chamley's condition (16.4.2) with `Ψ = 0`. -/
theorem pr_J_deriv_k {β δ θ θ1 Fk1 k1 : ℝ} {G : ℝ → ℝ} (hβ : 0 < β) (t : ℕ)
    (hG : HasDerivAt G Fk1 k1) :
    HasDerivAt (rmChamleyK β δ θ θ1 0 0 G t) (β ^ t * (-θ + β * (θ1 * (Fk1 + 1 - δ)))) k1 ∧
      (β ^ t * (-θ + β * (θ1 * (Fk1 + 1 - δ))) = 0 ↔ θ = β * θ1 * (Fk1 + 1 - δ)) := by
  have h := eq_16_4_2 (Ψ1 := 0) (rt1 := 0) (θ := θ) (θ1 := θ1) (δ := δ) hβ t hG
  simp only [zero_mul, zero_add] at h
  refine ⟨h.1, ?_⟩
  rw [h.2, mul_assoc]

/-- LS, p. 673: the first-order condition of (16.5.8) for `c_0`: the terms
`V(c_0, n_0, Φ) − θ_0 c_0 − ΦA(c_0)` give `V_c(0) = θ_0 + ΦA_c`. -/
theorem pr_J_deriv_c0 {θ Φ Vc Ac x : ℝ} {V A : ℝ → ℝ} (hV : HasDerivAt V Vc x)
    (hA : HasDerivAt A Ac x) :
    HasDerivAt (fun y => V y - θ * y - Φ * A y) (Vc - θ - Φ * Ac) x ∧
      (Vc - θ - Φ * Ac = 0 ↔ Vc = θ + Φ * Ac) := by
  refine ⟨?_, by constructor <;> intro h <;> linarith⟩
  have h := (hV.sub ((hasDerivAt_id' x).const_mul θ)).sub (hA.const_mul Φ)
  rw [mul_one] at h
  exact h

/-- LS, p. 673: the first-order condition of (16.5.8) for `n_0`: the terms
`V(c_0, n_0, Φ) + θ_0F(k_0, n_0) − ΦA(n_0)` give `V_n(0) = −θ_0F_n(0) + ΦA_n`. -/
theorem pr_J_deriv_n0 {θ Φ Vn Fn An x : ℝ} {V G A : ℝ → ℝ} (hV : HasDerivAt V Vn x)
    (hG : HasDerivAt G Fn x) (hA : HasDerivAt A An x) :
    HasDerivAt (fun y => V y + θ * G y - Φ * A y) (Vn + θ * Fn - Φ * An) x ∧
      (Vn + θ * Fn - Φ * An = 0 ↔ Vn = -θ * Fn + Φ * An) :=
  ⟨(hV.add (hG.const_mul θ)).sub (hA.const_mul Φ), by constructor <;> intro h <;> linarith⟩

/-- **(16.5.9a–d)** (LS, p. 674): the first-order conditions of the Lagrangian (16.5.8) imply
`V_c(t) = βV_c(t+1)[F_k(t+1) + 1 − δ]` and `V_n(t) = −V_c(t)F_n(t)` for `t ≥ 1`,
`V_c(0) − ΦA_c = βV_c(1)[F_k(1) + 1 − δ]` and `V_n(0) = [ΦA_c − V_c(0)]F_n(0) + ΦA_n`. -/
theorem eq_16_5_9 {β δ Φ Ac An : ℝ} {Vc Vn θ Fk Fn : ℕ → ℝ}
    (hc : ∀ t, 1 ≤ t → Vc t = θ t) (hn : ∀ t, 1 ≤ t → Vn t = -θ t * Fn t)
    (hk : ∀ t, θ t = β * θ (t + 1) * (Fk (t + 1) + 1 - δ)) (hc0 : Vc 0 = θ 0 + Φ * Ac)
    (hn0 : Vn 0 = -θ 0 * Fn 0 + Φ * An) :
    (∀ t, 1 ≤ t → Vc t = β * Vc (t + 1) * (Fk (t + 1) + 1 - δ)) ∧
      (∀ t, 1 ≤ t → Vn t = -Vc t * Fn t) ∧
      Vc 0 - Φ * Ac = β * Vc 1 * (Fk 1 + 1 - δ) ∧
      Vn 0 = (Φ * Ac - Vc 0) * Fn 0 + Φ * An := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · rw [hc t ht, hc (t + 1) (by omega)]
    exact hk t
  · rw [hn t ht, hc t ht]
  · rw [hc 1 le_rfl, ← hk 0]
    linarith
  · have : θ 0 = Vc 0 - Φ * Ac := by linarith
    rw [hn0, this]
    ring

/-- **(16.5.11)** (LS, p. 675): if `V_c(t)` converges to a nonzero constant and the allocation
is time invariant, the stationary version of (16.5.9a) gives `1 = β(F_k + 1 − δ)`. -/
theorem eq_16_5_11 {β δ Vc Fk : ℝ} (hV : Vc ≠ 0) (h : Vc = β * Vc * (Fk + 1 - δ)) :
    1 = β * (Fk + 1 - δ) :=
  eq_16_4_4 hV h

/-- **(16.5.12)** (LS, p. 675): with constant consumption `q_t⁰/q_{t+1}⁰ = β⁻¹`, and the
no-arbitrage condition (16.5.4) becomes `1 = β[(1 − τ^k)F_k + 1 − δ]`. -/
theorem eq_16_5_12 {β δ uc R τk Fk : ℝ} (huc : uc ≠ 0) (hfoc : uc = β * uc * R)
    (hna : R = (1 - τk) * Fk + 1 - δ) : 1 = β * ((1 - τk) * Fk + 1 - δ) := by
  rw [← hna]
  have : uc * 1 = uc * (β * R) := by rw [mul_one]; nth_rewrite 1 [hfoc]; ring
  exact mul_left_cancel₀ huc this

/-- LS, §16.5.2, p. 675: if from date `T` on the allocation is time invariant (`u_c(t)`, `V_c(t)`
and `F_k(t)` constant, `V_c ≠ 0`, `u_c ≠ 0`, `F_k ≠ 0`), (16.5.9a), (16.2.10) and (16.5.4)
give a zero capital tax: `τ_{t+1}^k = 0` for all `t ≥ T`. -/
theorem pr_zero_capital_tax {β δ : ℝ} {uc Vc Fk R τk : ℕ → ℝ} {T : ℕ}
    (hucc : ∀ t, T ≤ t → uc t = uc T) (hVc : ∀ t, T ≤ t → Vc t = Vc T)
    (hFkc : ∀ t, T ≤ t → Fk t = Fk T) (huc : uc T ≠ 0) (hV : Vc T ≠ 0) (hF : Fk T ≠ 0)
    (h9a : ∀ t, Vc t = β * Vc (t + 1) * (Fk (t + 1) + 1 - δ))
    (hfoc : ∀ t, uc t = β * uc (t + 1) * R t)
    (hna : ∀ t, R t = (1 - τk (t + 1)) * Fk (t + 1) + 1 - δ) :
    ∀ t, T ≤ t → τk (t + 1) = 0 := by
  intro t ht
  have e1 : 1 = β * (Fk T + 1 - δ) := by
    have := h9a t
    rw [hVc t ht, hVc (t + 1) (by omega), hFkc (t + 1) (by omega)] at this
    exact eq_16_5_11 hV this
  have e2 : 1 = β * ((1 - τk (t + 1)) * Fk T + 1 - δ) := by
    have h1 := hfoc t
    rw [hucc t ht, hucc (t + 1) (by omega)] at h1
    have h2 := hna t
    rw [hFkc (t + 1) (by omega)] at h2
    exact eq_16_5_12 huc h1 h2
  have hβ : β ≠ 0 := by
    intro h; rw [h] at e1; simp at e1
  have : β * (τk (t + 1) * Fk T) = 0 := by linear_combination e2 - e1
  exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hβ)).resolve_right hF

end LS.OptimalTaxation
