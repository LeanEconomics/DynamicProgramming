/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecificLimits.Basic
import LSOptimalTaxation.LucasStokey

/-!
# Labour tax smoothing and lessons for debt policy (LS §16.13–§16.14, pp. 697–704)

Ljungqvist and Sargent (LS), §16.13 (examples of Lucas and Stokey, 1983) and §16.14.

* Example 1 (`g` constant): the allocation and the tax are the same at every node and the budget
  is balanced each period (`sm_ex1_constant`, `sm_ex1_tax`, `sm_ex1_balanced`).
* Example 2 (`g_t = 0` for `t ≠ T`): tax revenue is positive away from `T`
  (`sm_ex2_revenue`); the government accumulates assets before `T`, `b_t < b_{t−1} < 0`
  (`sm_ex2_debt`), and after `T` it rolls over a constant debt whose interest equals the tax
  revenue (`sm_ex2_rollover`).
* §16.13.4: with `u = log c + κℓ`, (16.12.4)–(16.12.5) become (16.13.1a,b) (`eq_16_13_1a`,
  `eq_16_13_1b`); `c₀ > c` iff `b₀ > 0` (`sm_c0_vs_c`), the period-0 tax is lower and the
  period-0 bond price higher (`sm_tax_order`, `sm_price_order`). The time inconsistency of the
  Ramsey plan (the "key outcome" of §16.12.3) at the level of first-order conditions: the
  constant continuation allocation satisfies a time-`t` Ramsey planner's conditions only if the
  debt it inherits is zero (`sm_time_inconsistent`).
* §16.14: repeated substitution of the budgets (`sm_forward`, `sm_forward_tendsto`), the weighted
  budget (`sm_weighted_budget`) and **(16.14.1)** (`eq_16_14_1`); with Markov purchases the
  conditional sums depend on the current state only (`sm_markov_nodeSum`) and so does the debt
  (`eq_16_14_1_markov`); (16.14.2) and (16.14.3) with capital (`eq_16_14_2`, `eq_16_14_3`).
-/

namespace LS.OptimalTaxation

open Filter Topology Miao.CompleteMarkets

variable {S : Type*} [Fintype S]

omit [Fintype S] in
/-- LS, §16.13.1, p. 697: with `g_t = g` at every node and `b₀ = 0`, the conditions (16.12.4)
(and (16.12.5), which coincide when `b₀ = 0`) are the same at every node, so the allocation is
constant if their residual has one root in `c`. -/
theorem sm_ex1_constant {D : ℝ → ℝ → ℝ} (huniq : ∀ g c c', D c g = 0 → D c' g = 0 → c = c')
    {g : ℝ} {c : List S → ℝ} (hD : ∀ h, D (c h) g = 0) (h h' : List S) : c h = c h' :=
  huniq _ _ _ (hD h) (hD h')

omit [Fintype S] in
/-- LS, §16.13.1, p. 697: a constant allocation is implemented by a constant tax, by (16.12.10a)
`1 − τⁿ = u_ℓ/u_c` with the marginal utilities functions of the allocation. -/
theorem sm_ex1_tax {Uc Ul : ℝ → ℝ} {c τ : List S → ℝ} (huc : ∀ h, Uc (c h) ≠ 0)
    (h5a : ∀ h, Ul (c h) = Uc (c h) * (1 - τ h)) (hc : ∀ h h', c h = c h') (h h' : List S) :
    τ h = τ h' := by
  have e1 := eq_16_12_10a (huc h) (h5a h)
  have e2 := eq_16_12_10a (huc h') (h5a h')
  rw [hc h h'] at e1
  linarith

/-- LS, §16.13.1, p. 697: with a constant allocation and tax, the period surplus `d = τⁿn − g`
is constant; with `b₀ = 0` the present-value condition (16.12.6) `∑ βᵗu_c d = 0` forces `d = 0`:
the budget is balanced each period. -/
theorem sm_ex1_balanced {β uc d : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (huc : uc ≠ 0)
    (h : HasSum (fun t : ℕ => β ^ t * (uc * d)) 0) : d = 0 := by
  have hg := (hasSum_geometric_of_lt_one hβ0 hβ1).mul_right (uc * d)
  have e := hg.unique h
  have h1 : (1 - β)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  rcases mul_eq_zero.1 e with h2 | h2
  · exact absurd h2 h1
  · rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 huc
    · exact h3

/-- LS, §16.13.2, p. 697: in a period with `g = 0` (so `c = n`), if `Φ > 0`, `u` is strictly
concave, `u_c > 0`, `n > 0` and (16.12.3a,b) hold, then tax revenue is positive:
`0 < c − (u_ℓ/u_c)n = τⁿn`. -/
theorem sm_ex2_revenue {Φ θ uc ul ucc ucl ull n τ : ℝ} (hΦ : 0 < Φ) (huc : 0 < uc) (hn : 0 < n)
    (hcc : ucc < 0) (hdet : 0 < ucc * ull - ucl ^ 2) (h5a : ul = uc * (1 - τ))
    (ha : (1 + Φ) * uc + Φ * (ucc * n - ucl * n) - θ = 0)
    (hb : -(1 + Φ) * ul - Φ * (ucl * n - ull * n) + θ = 0) : 0 < τ * n := by
  have e := eq_16_12_7a ha hb
  have hq := lu_fn8 (c := n) (n := n) hcc hdet (Or.inr hn.ne')
  have h1 : 0 < n * uc - n * ul := by nlinarith
  rw [h5a] at h1
  have h2 : 0 < uc * (τ * n) := by linarith
  exact pos_of_mul_pos_right h2 huc.le

/-- LS, §16.13.2, p. 698: before `T` the allocation is constant, the one-period bond price is
`β` and revenue `r = τ̂ⁿn̂ > 0`; the budgets `b_t = r + βb_{t+1}` with `b₀ = 0` give
`b_{t+1} < b_t` and `b_{t+1} < 0`: the government runs surpluses and accumulates assets. -/
theorem sm_ex2_debt {β r : ℝ} {N : ℕ} {b : ℕ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr : 0 < r)
    (hb0 : b 0 = 0) (hrec : ∀ t < N, b t = r + β * b (t + 1)) :
    ∀ t < N, b (t + 1) < b t ∧ b (t + 1) < 0 := by
  intro t
  induction t with
  | zero =>
    intro hN
    have e := hrec 0 hN
    rw [hb0] at e
    have h1 : β * b 1 < 0 := by linarith
    have h2 : b 1 < 0 := neg_of_mul_neg_right h1 hβ0.le
    exact ⟨by rw [hb0]; exact h2, h2⟩
  | succ t ih =>
    intro hN
    have hneg := (ih (by omega)).2
    have e := hrec (t + 1) hN
    have h1 : β * (b (t + 1 + 1) - b (t + 1)) < 0 := by nlinarith
    have h2 := neg_of_mul_neg_right h1 hβ0.le
    exact ⟨by linarith, by linarith⟩

/-- LS, §16.13.2, p. 698: after `T` the government rolls over a constant debt `b = r + βb`;
its interest payments `(1 − β)b` (`(R − 1)b/R` with `R = β⁻¹`) equal the tax revenue `r`, and
the debt is positive when `r > 0`. -/
theorem sm_ex2_rollover {β r b : ℝ} (hβ1 : β < 1) (hr : 0 < r) (h : b = r + β * b) :
    (1 - β) * b = r ∧ 0 < b := by
  have e : (1 - β) * b = r := by linarith
  refine ⟨e, ?_⟩
  have := e ▸ hr
  exact pos_of_mul_pos_right this (by linarith)

/-- **(16.13.1a)** (LS, p. 699): for `u = log c + κℓ` (`u_c = 1/c`, `u_cc = −1/c²`, `u_ℓ = κ`,
`u_cℓ = u_ℓℓ = 0`), condition (16.12.4) is `1/c = (1 + Φ)κ`. -/
theorem eq_16_13_1a {Φ κ c g : ℝ} (hc : c ≠ 0) :
    (1 + Φ) * (1 / c) + Φ * (c * (-1 / c ^ 2) - (c + g) * 0) =
        (1 + Φ) * κ + Φ * (c * 0 - (c + g) * 0) ↔ 1 / c = (1 + Φ) * κ := by
  have e : (1 + Φ) * (1 / c) + Φ * (c * (-1 / c ^ 2) - (c + g) * 0) = 1 / c := by
    field_simp
    ring
  rw [e]
  simp

/-- **(16.13.1b)** (LS, p. 699): for `u = log c + κℓ`, condition (16.12.5) is
`1/c₀ + Φb₀/c₀² = (1 + Φ)κ`. -/
theorem eq_16_13_1b {Φ κ c0 g0 b0 : ℝ} (hc : c0 ≠ 0) :
    (1 + Φ) * (1 / c0) + Φ * (c0 * (-1 / c0 ^ 2) - (c0 + g0) * 0) - Φ * (-1 / c0 ^ 2) * b0 =
        (1 + Φ) * κ + Φ * (c0 * 0 - (c0 + g0) * 0) - Φ * 0 * b0 ↔
      1 / c0 + Φ * b0 / c0 ^ 2 = (1 + Φ) * κ := by
  have e : (1 + Φ) * (1 / c0) + Φ * (c0 * (-1 / c0 ^ 2) - (c0 + g0) * 0) -
      Φ * (-1 / c0 ^ 2) * b0 = 1 / c0 + Φ * b0 / c0 ^ 2 := by
    field_simp
    ring
  rw [e]
  simp

/-- LS, p. 699: from (16.13.1a,b) with `Φ > 0`: `c₀ > c` iff `b₀ > 0`, and `c₀ < c` iff
`b₀ < 0`. -/
theorem sm_c0_vs_c {Φ κ c c0 b0 : ℝ} (hΦ : 0 < Φ) (hc : 0 < c) (hc0 : 0 < c0)
    (h1a : 1 / c = (1 + Φ) * κ) (h1b : 1 / c0 + Φ * b0 / c0 ^ 2 = (1 + Φ) * κ) :
    (c < c0 ↔ 0 < b0) ∧ (c0 < c ↔ b0 < 0) := by
  have key : 1 / c - 1 / c0 = Φ * b0 / c0 ^ 2 := by linarith
  have hsq : 0 < c0 ^ 2 := by positivity
  constructor
  · rw [← one_div_lt_one_div hc0 hc, ← sub_pos, key, div_pos_iff_of_pos_right hsq,
      mul_pos_iff_of_pos_left hΦ]
  · rw [← one_div_lt_one_div hc hc0, ← sub_neg, key, div_lt_iff₀ hsq, zero_mul]
    constructor <;> intro h <;> nlinarith

/-- LS, p. 699: by (16.12.10a), `1 − τⁿ = u_ℓ/u_c = κc`; so `τ₀ⁿ < τⁿ` iff `c < c₀`. -/
theorem sm_tax_order {κ c c0 τ τ0 : ℝ} (hκ : 0 < κ) (h : 1 - τ = κ * c) (h0 : 1 - τ0 = κ * c0) :
    τ0 < τ ↔ c < c0 := by
  constructor
  · intro hlt
    nlinarith
  · intro hlt
    nlinarith

/-- LS, p. 700: by (16.12.10b) the period-0 bond price is `p₀ = βu_c(c)/u_c(c₀) = βc₀/c`, which
exceeds the later price `p = β` iff `c < c₀`. -/
theorem sm_price_order {β c c0 : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    β < β * (1 / c) / (1 / c0) ↔ c < c0 := by
  have e : β * (1 / c) / (1 / c0) = β * c0 / c := by
    rcases eq_or_ne c0 0 with h0 | h0
    · simp [h0]
    · field_simp
  rw [e, lt_div_iff₀ hc]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- LS, §16.12.3, p. 696, the "key outcome", at the level of first-order conditions (example
of §16.13.4): a time-`t` Ramsey planner who inherits debt `b` has, by (16.13.1a,b), a
multiplier `Φ' > 0` with `1/c_{t+j} = (1 + Φ')κ` for `j ≥ 1` and `1/c_t + Φ'b/c_t² = (1 + Φ')κ`.
The continuation of the time-0 plan is a constant `c`; it can satisfy both conditions only if
`b = 0`. So with nonzero inherited debt the continuation is not a time-`t` Ramsey plan. -/
theorem sm_time_inconsistent {κ c b : ℝ} (hc : c ≠ 0)
    (h : ∃ Φ', 0 < Φ' ∧ 1 / c = (1 + Φ') * κ ∧ 1 / c + Φ' * b / c ^ 2 = (1 + Φ') * κ) :
    b = 0 := by
  obtain ⟨Φ', hΦ', h1, h2⟩ := h
  have e : Φ' * b / c ^ 2 = 0 := by linarith
  rcases mul_eq_zero.1 ((div_eq_zero_iff).1 e |>.resolve_right (by positivity)) with h3 | h3
  · exact absurd h3 hΦ'.ne'
  · exact h3

/-- LS, §16.14 (and §16.15): repeated substitution of a forward recursion
`X(sᵗ) = Z(sᵗ) + ∑_{s} X(s, sᵗ)` on the event tree:
`X(sᵗ) = ∑_{j<J} ∑_{date t+j} Z + ∑_{date t+J} X`. -/
theorem sm_forward {X Z : List S → ℝ} (hrec : ∀ h, X h = Z h + ∑ s, X (s :: h)) (J : ℕ)
    (h : List S) : X h = ∑ j ∈ Finset.range J, stNodeSum Z h j + stNodeSum X h J := by
  induction J with
  | zero => simp [stNodeSum]
  | succ J ih =>
    rw [ih, Finset.sum_range_succ, st_nodeSum_congr hrec J h, st_nodeSum_add, st_nodeSum_succ]
    ring

/-- LS, §16.14: if the date-`t+J` remainder vanishes (the transversality/debt-limit condition),
`X(sᵗ)` is the limit of the forward sums. -/
theorem sm_forward_tendsto {X Z : List S → ℝ} (hrec : ∀ h, X h = Z h + ∑ s, X (s :: h))
    (h : List S) (htvc : Tendsto (fun J => stNodeSum X h J) atTop (𝓝 0)) :
    Tendsto (fun J => ∑ j ∈ Finset.range J, stNodeSum Z h j) atTop (𝓝 (X h)) := by
  have e : (fun J => ∑ j ∈ Finset.range J, stNodeSum Z h j) =
      fun J => X h - stNodeSum X h J := funext fun J => by rw [sm_forward hrec J h]; ring
  rw [e]
  simpa using (tendsto_const_nhds (x := X h)).sub htvc

/-- LS, (16.14.1), p. 702: the budget `b = (τⁿn − g) + ∑ p b'` at a node with
`p(s) = βπ(s|sᵗ)u_c(s)/u_c`, multiplied by `βᵗπ_t u_c`, is the forward recursion of
`sm_forward` for `X = βᵗπ_t u_c b`. -/
theorem sm_weighted_budget {β : ℝ} {P : POProb S} {uc b d p : List S → ℝ} {h : List S}
    (hP : P.pr h ≠ 0) (huc : uc h ≠ 0)
    (hp : ∀ s, p (s :: h) = β * (P.pr (s :: h) / P.pr h) * uc (s :: h) / uc h)
    (hbud : b h = d h + ∑ s, p (s :: h) * b (s :: h)) :
    β ^ h.length * P.pr h * uc h * b h = β ^ h.length * P.pr h * uc h * d h +
      ∑ s, β ^ (s :: h).length * P.pr (s :: h) * uc (s :: h) * b (s :: h) := by
  rw [hbud, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hp, List.length_cons, pow_succ]
  field_simp

/-- **(16.14.1)** (LS, p. 702): with state-contingent debt, the debt at `sᵗ` times `βᵗπ_t u_c` is
the limit of the discounted surpluses `(1 − u_ℓ/u_c)(c + g) − g` (by (16.12.1) and (16.8.5a)),
weighted by `βʲπ u_c`, given the budgets and a vanishing remainder. -/
theorem eq_16_14_1 {β : ℝ} {P : POProb S} {c n g τ uc ul b p : List S → ℝ}
    (hP : ∀ h, P.pr h ≠ 0) (huc : ∀ h, uc h ≠ 0) (hfeas : ∀ h, c h + g h = n h)
    (h5a : ∀ h, ul h = uc h * (1 - τ h))
    (hp : ∀ s h, p (s :: h) = β * (P.pr (s :: h) / P.pr h) * uc (s :: h) / uc h)
    (hbud : ∀ h, b h = (τ h * n h - g h) + ∑ s, p (s :: h) * b (s :: h)) (h : List S)
    (htvc : Tendsto (fun J => stNodeSum (fun h' => β ^ h'.length * P.pr h' * uc h' * b h') h J)
      atTop (𝓝 0)) :
    Tendsto (fun J => ∑ j ∈ Finset.range J, stNodeSum (fun h' => β ^ h'.length * P.pr h' *
      uc h' * ((1 - ul h' / uc h') * (c h' + g h') - g h')) h j) atTop
      (𝓝 (β ^ h.length * P.pr h * uc h * b h)) := by
  have hsur : ∀ h', τ h' * n h' - g h' = (1 - ul h' / uc h') * (c h' + g h') - g h' := by
    intro h'
    rw [h5a, hfeas]
    field_simp [huc h']
    ring
  refine sm_forward_tendsto (X := fun h' => β ^ h'.length * P.pr h' * uc h' * b h') ?_ h htvc
  intro h'
  have := sm_weighted_budget (d := fun h => τ h * n h - g h) (hP h') (huc h') (fun s => hp s h')
    (hbud h')
  simpa only [hsur] using this

variable [DecidableEq S]

/-- LS, p. 702: with Markov shocks, `π_{t+1}(s, sᵗ) = π_t(sᵗ)Π(s_t, s)` (the current state of a
history `h` is `h.headD s₀`), the discounted node sums of a function of the state are
`β^{t+j}π_t(sᵗ)(Πʲf)(s_t)`: they depend on the history only through `π_t` and `s_t`. -/
theorem sm_markov_nodeSum {β : ℝ} {P : POProb S} {Pm : Matrix S S ℝ} {s0 : S}
    (hP : ∀ s h, P.pr (s :: h) = P.pr h * Pm (h.headD s0) s) (f : S → ℝ) (j : ℕ) (h : List S) :
    stNodeSum (fun h' => β ^ h'.length * P.pr h' * f (h'.headD s0)) h j =
      β ^ (h.length + j) * P.pr h * ((Pm ^ j).mulVec f) (h.headD s0) := by
  induction j generalizing h with
  | zero => simp [stNodeSum]
  | succ j ih =>
    simp only [stNodeSum]
    simp_rw [ih, hP, List.length_cons, List.headD_cons]
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show h.length + 1 + j = h.length + (j + 1) by ring]
    ring_nf

omit [DecidableEq S] in
/-- **(16.14.1)**, Markov case (LS, p. 702): if `g` (hence the allocation, `u_c` and the
surplus) is a function of a Markov state, the beginning-of-period debt is a function of the
current state only: two histories with the same current state carry the same debt. Here
`v = u_c z` is the weighted surplus and `hPV` is (16.14.1) (`eq_16_14_1`). -/
theorem eq_16_14_1_markov {β : ℝ} {P : POProb S} {Pm : Matrix S S ℝ} {s0 : S} {v ucs : S → ℝ}
    {b : List S → ℝ} (hβ : 0 < β) (hP : ∀ s h, P.pr (s :: h) = P.pr h * Pm (h.headD s0) s)
    (hpos : ∀ h, 0 < P.pr h) (huc : ∀ s, ucs s ≠ 0)
    (hPV : ∀ h, Tendsto (fun J => ∑ j ∈ Finset.range J, stNodeSum
      (fun h' => β ^ h'.length * P.pr h' * v (h'.headD s0)) h j) atTop
      (𝓝 (β ^ h.length * P.pr h * ucs (h.headD s0) * b h)))
    {h h' : List S} (hs : h.headD s0 = h'.headD s0) : b h = b h' := by
  classical
  have red : ∀ k : List S, Tendsto (fun J => ∑ j ∈ Finset.range J,
      β ^ j * ((Pm ^ j).mulVec v) (k.headD s0)) atTop (𝓝 (ucs (k.headD s0) * b k)) := by
    intro k
    have hpk : P.pr k ≠ 0 := (hpos k).ne'
    have hβk : β ^ k.length ≠ 0 := (pow_pos hβ _).ne'
    have e : (fun J => ∑ j ∈ Finset.range J, stNodeSum
        (fun h' => β ^ h'.length * P.pr h' * v (h'.headD s0)) k j) =
        fun J => (β ^ k.length * P.pr k) * ∑ j ∈ Finset.range J,
          β ^ j * ((Pm ^ j).mulVec v) (k.headD s0) := by
      funext J
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sm_markov_nodeSum hP, pow_add]
      ring
    have h0 := hPV k
    rw [e] at h0
    have h1 := h0.const_mul (β ^ k.length * P.pr k)⁻¹
    have e2 : (β ^ k.length * P.pr k)⁻¹ * (β ^ k.length * P.pr k * ucs (k.headD s0) * b k) =
        ucs (k.headD s0) * b k := by field_simp
    rw [e2] at h1
    refine h1.congr fun J => ?_
    field_simp
  have h1 := red h
  have h2 := red h'
  rw [← hs] at h2
  have := tendsto_nhds_unique h1 h2
  exact mul_left_cancel₀ (huc _) (by rw [this, hs])

omit [DecidableEq S] in
/-- **(16.14.2)** (LS, p. 703): multiplying the budgets (16.8.4) at the successors `s` of
`sᵗ⁻¹`, `c + k' + E = y + R^k k + b` (with `y = (1 − τⁿ)wn`, `R^k = (1 − τ^k)r + 1 − δ`,
`E = ∑ p b''` the value of new debt), by `p(s)` and summing, the no-arbitrage condition
`∑ p R^k = 1` (from (16.8.5b,c)) gives
`k + ∑ p b = ∑ p [c − (1 − τⁿ)wn + k' + ∑ p' b'']`. -/
theorem eq_16_14_2 {k : ℝ} {p c y kk E b Rk : S → ℝ}
    (hbud : ∀ s, c s + kk s + E s = y s + Rk s * k + b s) (hna : ∑ s, p s * Rk s = 1) :
    k + ∑ s, p s * b s = ∑ s, p s * (c s - y s + kk s + E s) := by
  have e : ∀ s, p s * (c s - y s + kk s + E s) = k * (p s * Rk s) + p s * b s := by
    intro s
    have := hbud s
    linear_combination p s * this
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, ← Finset.mul_sum, hna,
    mul_one]

omit [DecidableEq S] in
/-- **(16.14.3)** (LS, p. 703): if the end-of-period wealth `A(sᵗ) = k_{t+1} + ∑ p b` satisfies
(16.14.2) at every node and the date-`T` remainder `∑ q⁰A` vanishes (16.8.10), then
`q⁰(sᵗ)A(sᵗ)` is the limit of the Arrow–Debreu values of `c − (1 − τⁿ)wn` at later nodes; with
(16.8.5a) and (16.8.8) these are `βʲπ(u_c c − u_ℓ n)/u_c(s⁰)`. -/
theorem eq_16_14_3 {p A c y : List S → ℝ}
    (h214 : ∀ h, A h = ∑ s, p (s :: h) * (c (s :: h) - y (s :: h) + A (s :: h))) (h : List S)
    (htvc : Tendsto (fun J => stNodeSum (fun h' => stQ p h' * A h') h J) atTop (𝓝 0)) :
    Tendsto (fun J => ∑ j ∈ Finset.range J,
      stNodeSum (fun h' => stQ p h' * (c h' - y h')) h (j + 1)) atTop (𝓝 (stQ p h * A h)) := by
  have hrec : ∀ h', stQ p h' * A h' = (∑ s, stQ p (s :: h') * (c (s :: h') - y (s :: h'))) +
      ∑ s, stQ p (s :: h') * A (s :: h') := by
    intro h'
    rw [h214 h', Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [stQ]
    ring
  have := sm_forward_tendsto (X := fun h' => stQ p h' * A h')
    (Z := fun h' => ∑ s, stQ p (s :: h') * (c (s :: h') - y (s :: h'))) hrec h htvc
  refine this.congr fun J => Finset.sum_congr rfl fun j _ => ?_
  exact st_nodeSum_succ (fun h' => stQ p h' * (c h' - y h')) j h

end LS.OptimalTaxation
