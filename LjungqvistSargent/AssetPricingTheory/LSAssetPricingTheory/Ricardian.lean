/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingTheory.StateContingent
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Government debt and the Ricardian proposition

Ljungqvist and Sargent, §13.10.1, pp. 524–530 (with fns. 17–19).

The commodity space is the event tree of histories `h : List S` (the newest state first, as in
`LSCompleteMarkets`), with one-period state prices `Q h s ≥ 0` for a unit of consumption at the
successor `s :: h`. `ric_PV k F h = Σ_{h' ⊒ h, |h'| = |h| + k} q^t_{t+k}(h') F(h')` is the value
at `h` of the claim to `F` `k` periods ahead, `q` being the product (13.10.4) of the `Q`'s along
the path.

* (13.10.5)–(13.10.10) (`ric_iterate`, `eq_13_10_8`, `eq_13_10_9`, `eq_13_10_9_split`): the
  government's budget `b_{t−1} = τ − g + Σ_s Q b_t` iterated `k` times is
  `b_{t−1} = Σ_{j<k} PVⱼ(τ − g) + PV_k(b)`; under the transversality condition (13.10.10) the
  debt is the present value of the surpluses (13.10.9).
* Fn. 17 (`ric_PV_markov`): with Markov prices `Q h s = Q(s_t, s)` and state-dependent `g`,
  `PVⱼ g = Σ_{s'} Qʲ(s_t, s') g(s')`, the `Qⱼ` form of (13.10.9).
* (13.10.6) `eq_13_10_6`: with safe debt `Σ_s Q b = b/R₁`.
* p. 528 (`ric_surplus_somewhere`): positive debt must be backed by a primary surplus at some
  future node.
* (13.10.11)–(13.10.13) (`ric_iterate_le`, `eq_13_10_12`, `eq_13_10_13`): the household's
  budgets consolidate, under the arbitrage condition and the transversality conditions, to
  `Σ_j PVⱼ(c + τ) ≤ (p + y)N_{t−1} + b^d_{t−1}`.
* (13.10.14) and the Ricardian Proposition (`eq_13_10_14`, `ric_equilibrium_budget`): in
  equilibrium the household's present-value budget is `Σ PVⱼ c ≤ Σ PVⱼ(y − g)`, which involves
  no tax or debt variable, and `c = y − g` satisfies every sequential budget with equality
  under every tax and debt policy that satisfies the government's budget.
* (13.10.15) `eq_13_10_15`: `Σ Qⱼx = Rⱼ⁻¹Eₜx + covₜ(βʲu'(c_{t+j})/u'(cₜ), x)`.
* Fn. 19 `fn19_history_independent`: consumption does not depend on the history leading to a
  state.
-/

namespace LS.AssetPricingTheory

open Filter Topology Matrix

variable {S : Type*} [Fintype S]

/-- LS, (13.10.4) and (13.10.8), p. 526: the value at history `h` of a claim to `F` `k` periods
ahead, `∫ q^t_{t+k}(s^{t+k}) F(s^{t+k}) d(s^{t+k}|s^t)`, computed by backward recursion. -/
noncomputable def ric_PV (Q : List S → S → ℝ) : ℕ → (List S → ℝ) → List S → ℝ
  | 0, F => F
  | k + 1, F => fun h => ∑ s, Q h s * ric_PV Q k F (s :: h)

/-- `PVₖ` is additive. -/
theorem ric_PV_add (Q : List S → S → ℝ) (k : ℕ) (F G : List S → ℝ) (h : List S) :
    ric_PV Q k (fun h => F h + G h) h = ric_PV Q k F h + ric_PV Q k G h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    simp only [ric_PV, ih, mul_add, Finset.sum_add_distrib]

/-- `PVₖ` is subtractive. -/
theorem ric_PV_sub (Q : List S → S → ℝ) (k : ℕ) (F G : List S → ℝ) (h : List S) :
    ric_PV Q k (fun h => F h - G h) h = ric_PV Q k F h - ric_PV Q k G h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    simp only [ric_PV, ih, mul_sub, Finset.sum_sub_distrib]

/-- `PVₖ` commutes with finite sums. -/
theorem ric_PV_sum (Q : List S → S → ℝ) (k : ℕ) (n : ℕ) (F : ℕ → List S → ℝ) (h : List S) :
    ∑ j ∈ Finset.range n, ric_PV Q k (F j) h = ric_PV Q k (fun h => ∑ j ∈ Finset.range n, F j h) h
    := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    simp only [ric_PV, ← ih, Finset.mul_sum]
    exact Finset.sum_comm

/-- `PVₖ` is monotone when the state prices are nonnegative. -/
theorem ric_PV_mono {Q : List S → S → ℝ} (hQ : ∀ h s, 0 ≤ Q h s) (k : ℕ) {F G : List S → ℝ}
    (hFG : ∀ h, F h ≤ G h) (h : List S) : ric_PV Q k F h ≤ ric_PV Q k G h := by
  induction k generalizing h with
  | zero => exact hFG h
  | succ k ih =>
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ih (s :: h)) (hQ h s)

/-- `PV_{k+1} F = PVₖ (PV₁ F)`: claims `k + 1` periods ahead are valued by iterating. -/
theorem ric_PV_succ (Q : List S → S → ℝ) (k : ℕ) (F : List S → ℝ) (h : List S) :
    ric_PV Q (k + 1) F h = ric_PV Q k (ric_PV Q 1 F) h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    change ∑ s, Q h s * ric_PV Q (k + 1) F (s :: h) =
      ∑ s, Q h s * ric_PV Q k (ric_PV Q 1 F) (s :: h)
    simp only [ih]

/-- Iterated substitution: if `X(h) = F(h) + Σ_s Q(h, s)X(s :: h)` at every node then
`X(h) = Σ_{j<k} PVⱼ F(h) + PV_k X(h)`. -/
theorem ric_iterate {Q : List S → S → ℝ} {F X : List S → ℝ}
    (hX : ∀ h, X h = F h + ∑ s, Q h s * X (s :: h)) (k : ℕ) (h : List S) :
    X h = ∑ j ∈ Finset.range k, ric_PV Q j F h + ric_PV Q k X h := by
  induction k generalizing h with
  | zero => simp [ric_PV]
  | succ k ih =>
    rw [hX h]
    simp only [ih]
    rw [Finset.sum_range_succ', ric_PV]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [ric_PV]
    ring

/-- LS, (13.10.7)–(13.10.8), pp. 526–527: one substitution of the next period's budget,
`b_{t−1} = (τₜ − gₜ) + ∫q^t_{t+1}(τ − g) + ∫q^t_{t+2}b_{t+1}`. -/
theorem eq_13_10_8 {Q : List S → S → ℝ} {τ g bprev : List S → ℝ}
    (hb : ∀ h, bprev h = τ h - g h + ∑ s, Q h s * bprev (s :: h)) (h : List S) :
    bprev h = (τ h - g h) + ric_PV Q 1 (fun h => τ h - g h) h + ric_PV Q 2 bprev h := by
  rw [ric_iterate (F := fun h => τ h - g h) hb 2 h]
  simp [Finset.sum_range_succ, ric_PV]

/-- LS, (13.10.9)–(13.10.10), pp. 527–528: if the government's budget constraint (13.10.7)
holds at every node and the transversality condition (13.10.10) holds at `h`
(`PV_k b → 0`), then the debt is the present value of the primary surpluses:
`Σ_{j<k} PVⱼ(τ − g)(h) → b_{t−1}(h)`. -/
theorem eq_13_10_9 {Q : List S → S → ℝ} {τ g bprev : List S → ℝ}
    (hb : ∀ h, bprev h = τ h - g h + ∑ s, Q h s * bprev (s :: h)) {h : List S}
    (htvc : Tendsto (fun k => ric_PV Q k bprev h) atTop (𝓝 0)) :
    Tendsto (fun k => ∑ j ∈ Finset.range k, ric_PV Q j (fun h => τ h - g h) h) atTop
      (𝓝 (bprev h)) := by
  have e : ∀ k, ∑ j ∈ Finset.range k, ric_PV Q j (fun h => τ h - g h) h =
      bprev h - ric_PV Q k bprev h := fun k => by
    have := ric_iterate (F := fun h => τ h - g h) hb k h
    linarith
  simp only [e]
  simpa using (tendsto_const_nhds (x := bprev h)).sub htvc

/-- LS, (13.10.9), p. 527, second equality: when the present values of taxes and of spending
converge separately, `b_{t−1} = Σ PVⱼτ − Σ PVⱼg`. -/
theorem eq_13_10_9_split {Q : List S → S → ℝ} {τ g bprev : List S → ℝ}
    (hb : ∀ h, bprev h = τ h - g h + ∑ s, Q h s * bprev (s :: h)) {h : List S}
    (htvc : Tendsto (fun k => ric_PV Q k bprev h) atTop (𝓝 0)) {Tτ Tg : ℝ}
    (hτ : Tendsto (fun k => ∑ j ∈ Finset.range k, ric_PV Q j τ h) atTop (𝓝 Tτ))
    (hg : Tendsto (fun k => ∑ j ∈ Finset.range k, ric_PV Q j g h) atTop (𝓝 Tg)) :
    bprev h = Tτ - Tg := by
  have h1 := eq_13_10_9 hb htvc
  have e : ∀ k, ∑ j ∈ Finset.range k, ric_PV Q j (fun h => τ h - g h) h =
      ∑ j ∈ Finset.range k, ric_PV Q j τ h - ∑ j ∈ Finset.range k, ric_PV Q j g h := fun k => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => ric_PV_sub Q j τ g h
  simp only [e] at h1
  exact tendsto_nhds_unique h1 (hτ.sub hg)

/-- LS, fn. 17, p. 527: with Markov state prices `Q(h, s) = Q(sₜ, s)` and a state-dependent `F`,
`PVⱼF(h) = Σ_{s'} Qʲ(sₜ, s')f(s')` — the `j`-step pricing kernel `Qⱼ(s_{t+j}|sₜ)` of (13.10.3),
by exchanging the order of summation. -/
theorem ric_PV_markov [DecidableEq S] (Qm : Matrix S S ℝ) (s₀ : S) (f : S → ℝ) (k : ℕ)
    (h : List S) :
    ric_PV (fun h s => Qm (h.headD s₀) s) k (fun h => f (h.headD s₀)) h =
      (Qm ^ k *ᵥ f) (h.headD s₀) := by
  induction k generalizing h with
  | zero => simp [ric_PV]
  | succ k ih =>
    simp only [ric_PV, ih, List.headD_cons]
    rw [pow_succ', ← mulVec_mulVec]
    rfl

/-- LS, (13.10.6), p. 526: with one-period risk-free debt (`b(h, s) = b(h)` for every `s`),
`Σ_s Q(h, s)b(h, s) = b(h)/R₁(h)`, where `R₁(h)⁻¹ = Σ_s Q(h, s)`. -/
theorem eq_13_10_6 (Q : List S → S → ℝ) (b : List S → ℝ) (h : List S) :
    ∑ s, Q h s * b h = b h * ∑ s, Q h s := by
  rw [← Finset.sum_mul, mul_comm]

/-- If `F ≤ 0` at every node below `h`, then `PVₖ F(h) ≤ 0` (for `Q ≥ 0`). -/
theorem ric_PV_nonpos {Q : List S → S → ℝ} (hQ : ∀ h s, 0 ≤ Q h s) {F : List S → ℝ} (k : ℕ)
    {h : List S} (hF : ∀ l : List S, F (l ++ h) ≤ 0) : ric_PV Q k F h ≤ 0 := by
  induction k generalizing h with
  | zero => simpa [ric_PV] using hF []
  | succ k ih =>
    refine Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (hQ h s) (ih fun l => ?_)
    have := hF (l ++ [s])
    rwa [List.append_assoc, List.singleton_append] at this

/-- LS, p. 528: a government that starts with positive debt must run a primary surplus
`τ − g > 0` at some node of the future event tree. -/
theorem ric_surplus_somewhere {Q : List S → S → ℝ} (hQ : ∀ h s, 0 ≤ Q h s)
    {τ g bprev : List S → ℝ} (hb : ∀ h, bprev h = τ h - g h + ∑ s, Q h s * bprev (s :: h))
    {h : List S} (htvc : Tendsto (fun k => ric_PV Q k bprev h) atTop (𝓝 0))
    (hpos : 0 < bprev h) : ∃ l : List S, 0 < τ (l ++ h) - g (l ++ h) := by
  by_contra hc
  push Not at hc
  have hle : ∀ k, ∑ j ∈ Finset.range k, ric_PV Q j (fun h => τ h - g h) h ≤ 0 := fun k =>
    Finset.sum_nonpos fun j _ => ric_PV_nonpos hQ j hc
  have := le_of_tendsto' (eq_13_10_9 hb htvc) hle
  linarith

/-- Iterated substitution with inequalities: if `F(h) + Σ_s Q(h, s)X(s :: h) ≤ X(h)` at every node
and `Q ≥ 0`, then `Σ_{j<k} PVⱼF(h) + PV_kX(h) ≤ X(h)`. -/
theorem ric_iterate_le {Q : List S → S → ℝ} (hQ : ∀ h s, 0 ≤ Q h s) {F X : List S → ℝ}
    (hX : ∀ h, F h + ∑ s, Q h s * X (s :: h) ≤ X h) (k : ℕ) (h : List S) :
    ∑ j ∈ Finset.range k, ric_PV Q j F h + ric_PV Q k X h ≤ X h := by
  induction k generalizing h with
  | zero => simp [ric_PV]
  | succ k ih =>
    have eF : ∀ j, ric_PV Q (j + 1) F h = ∑ s, Q h s * ric_PV Q j F (s :: h) := fun j => rfl
    have eX : ric_PV Q (k + 1) X h = ∑ s, Q h s * ric_PV Q k X (s :: h) := rfl
    have e0 : ric_PV Q 0 F h = F h := rfl
    rw [Finset.sum_range_succ', eX]
    simp only [eF, e0]
    have hs : ∑ s, Q h s * (∑ j ∈ Finset.range k, ric_PV Q j F (s :: h) +
        ric_PV Q k X (s :: h)) ≤ ∑ s, Q h s * X (s :: h) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ih (s :: h)) (hQ h s)
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hs
    rw [Finset.sum_comm] at hs
    linarith [hX h]

/-- LS, (13.10.11)–(13.10.12), p. 528: with wealth `W(h) = (p(h) + y(h))N_{t−1}(h) +
b^d_{t−1}(h)` and the arbitrage condition `p(h) = Σ_s Q(h, s)(p(s :: h) + y(s :: h))` (the
expression in braces in (13.10.12) is zero), the household's budget (13.10.11) is
`c + τ + Σ_s Q(h, s)W(s :: h) ≤ W(h)`. -/
theorem eq_13_10_12 {Q : List S → S → ℝ} {c τ p y N : List S → ℝ} {bd : List S → S → ℝ}
    {W : List S → ℝ} (hW : ∀ h s, W (s :: h) = (p (s :: h) + y (s :: h)) * N h + bd h s)
    (harb : ∀ h, p h = ∑ s, Q h s * (p (s :: h) + y (s :: h))) (h : List S)
    (hbud : c h + τ h + p h * N h + ∑ s, Q h s * bd h s ≤ W h) :
    c h + τ h + ∑ s, Q h s * W (s :: h) ≤ W h := by
  have e : ∑ s, Q h s * W (s :: h) = p h * N h + ∑ s, Q h s * bd h s := by
    simp only [hW, mul_add, Finset.sum_add_distrib, harb h]
    congr 1
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  linarith

/-- LS, (13.10.13), p. 528: consolidating all future budgets, under the transversality
conditions (`PV_k W → 0`), the present value of consumption and taxes cannot exceed initial
wealth: if `Σ_{j<k} PVⱼ(c + τ)(h) → C` then `C ≤ W(h)`. -/
theorem eq_13_10_13 {Q : List S → S → ℝ} (hQ : ∀ h s, 0 ≤ Q h s) {c τ W : List S → ℝ}
    (hbud : ∀ h, c h + τ h + ∑ s, Q h s * W (s :: h) ≤ W h) {h : List S}
    (htvc : Tendsto (fun k => ric_PV Q k W h) atTop (𝓝 0)) {C : ℝ}
    (hC : Tendsto (fun k => ∑ j ∈ Finset.range k, ric_PV Q j (fun h => c h + τ h) h) atTop
      (𝓝 C)) : C ≤ W h := by
  have hle : ∀ k, ∑ j ∈ Finset.range k, ric_PV Q j (fun h => c h + τ h) h +
      ric_PV Q k W h ≤ W h := fun k => ric_iterate_le hQ hbud k h
  have := le_of_tendsto' (hC.add htvc) hle
  simpa using this

/-- LS, (13.10.14) and the Ricardian Proposition, pp. 529–530: in equilibrium
(`N_{t−1} = 1`, `b^d_{t−1} = b_{t−1}`, arbitrage pricing of the tree, the government's budget
(13.10.5) and the transversality conditions for the tree, the debt and the household's
wealth), if the present values of `c`, `τ`, `y`, `g` converge then
`Σ PVⱼ c ≤ Σ PVⱼ(y − g)`, an inequality in which no tax or debt variable appears. -/
theorem eq_13_10_14 {Q : List S → S → ℝ} (hQ : ∀ h s, 0 ≤ Q h s)
    {c τ g y p bprev : List S → ℝ}
    (hgov : ∀ h, bprev h = τ h - g h + ∑ s, Q h s * bprev (s :: h))
    (harb : ∀ h, p h = ∑ s, Q h s * (p (s :: h) + y (s :: h)))
    (hbud : ∀ h, c h + τ h + ∑ s, Q h s * ((p (s :: h) + y (s :: h)) * 1 + bprev (s :: h)) ≤
      (p h + y h) * 1 + bprev h) {h : List S}
    (htvcW : Tendsto (fun k => ric_PV Q k (fun h => (p h + y h) * 1 + bprev h) h) atTop (𝓝 0))
    (htvcp : Tendsto (fun k => ric_PV Q k (fun h => p h + y h) h) atTop (𝓝 0))
    (htvcb : Tendsto (fun k => ric_PV Q k bprev h) atTop (𝓝 0)) {Cc Cτ Cy Cg : ℝ}
    (hc : Tendsto (fun k => ∑ j ∈ Finset.range k, ric_PV Q j c h) atTop (𝓝 Cc))
    (hτ : Tendsto (fun k => ∑ j ∈ Finset.range k, ric_PV Q j τ h) atTop (𝓝 Cτ))
    (hy : Tendsto (fun k => ∑ j ∈ Finset.range k, ric_PV Q j y h) atTop (𝓝 Cy))
    (hg : Tendsto (fun k => ∑ j ∈ Finset.range k, ric_PV Q j g h) atTop (𝓝 Cg)) :
    Cc ≤ Cy - Cg := by
  -- the household's consolidated budget (13.10.13)
  have hsplit : ∀ k, ∑ j ∈ Finset.range k, ric_PV Q j (fun h => c h + τ h) h =
      ∑ j ∈ Finset.range k, ric_PV Q j c h + ∑ j ∈ Finset.range k, ric_PV Q j τ h := fun k => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => ric_PV_add Q j c τ h
  have h13 := eq_13_10_13 hQ hbud htvcW (C := Cc + Cτ) (by simpa only [hsplit] using hc.add hτ)
  -- the tree is worth the present value of its dividends
  have hZ : ∀ h, p h + y h = y h + ∑ s, Q h s * (p (s :: h) + y (s :: h)) := fun h => by
    rw [← harb h]
    ring
  have hfund : Tendsto (fun k => ∑ j ∈ Finset.range k, ric_PV Q j y h) atTop
      (𝓝 (p h + y h)) := by
    have e : ∀ k, ∑ j ∈ Finset.range k, ric_PV Q j y h =
        (p h + y h) - ric_PV Q k (fun h => p h + y h) h := fun k => by
      have := ric_iterate (F := y) (X := fun h => p h + y h) hZ k h
      linarith
    simp only [e]
    simpa using (tendsto_const_nhds (x := p h + y h)).sub htvcp
  have hpy : p h + y h = Cy := tendsto_nhds_unique hfund hy
  -- the government's present-value budget (13.10.9)
  have hb := eq_13_10_9_split hgov htvcb hτ hg
  rw [mul_one, hpy, hb] at h13
  linarith

/-- LS, p. 529 and the Ricardian Proposition, p. 530: under any tax and debt policy that satisfies
the government's budget (13.10.5) at `h`, the equilibrium allocation `c = y − g` with
`N_{t−1} = N_t = 1` and `b^d = b` satisfies the household's budget (13.10.11) with equality,
given arbitrage pricing of the tree. -/
theorem ric_equilibrium_budget {Q : List S → S → ℝ} {τ g y p : List S → ℝ}
    {b : List S → S → ℝ} {bprev : List S → ℝ} {h : List S}
    (hgov : bprev h = τ h - g h + ∑ s, Q h s * b h s) :
    (y h - g h) + τ h + p h * 1 + ∑ s, Q h s * b h s = (p h + y h) * 1 + bprev h := by
  rw [hgov]
  ring

/-- LS, (13.10.15), p. 530: `Σ_{s'} Qⱼ(s'|s)x(s') = Rⱼ(s)⁻¹ Eₜx + covₜ(βʲu'(c')/u'(c), x)`
(state-contingent prices discount by the risk-free rate plus a covariance term). -/
theorem eq_13_10_15 [DecidableEq S] {P : Matrix S S ℝ} {mu : S → ℝ} (β : ℝ) (j : ℕ) (s : S)
    (hrow : ∑ s', (P ^ j) s s' = 1) (x : S → ℝ) :
    ∑ s', sc_Q P mu β j s s' * x s' =
      ts_Rinv P mu β j s * apb_E ((P ^ j) s) x +
        apb_cov ((P ^ j) s) (fun s' => β ^ j * (mu s' / mu s)) x := by
  have hE : apb_E ((P ^ j) s) (fun s' => β ^ j * (mu s' / mu s)) = ts_Rinv P mu β j s := by
    unfold apb_E ts_Rinv
    simp only [mulVec, dotProduct, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s' _ => by ring
  rw [← hE, ← apb_E_mul_eq_add_cov hrow]
  unfold apb_E sc_Q
  exact Finset.sum_congr rfl fun s' _ => by ring

/-- LS, fn. 19, p. 529: if the first-order conditions
`u'(cₜ)q(h) = βʲu'(c(h))π(h)` hold at two histories `h, h̃` with the same ratio `q/π` (the
prices (13.10.4) give `q/π = βʲu'(y − g)(s_{t+j})/u'(y − g)(sₜ)`, which depends only on the
final state) and `u'` is injective, then `c(h) = c(h̃)`. -/
theorem fn19_history_independent {du : ℝ → ℝ} (hdu : Function.Injective du) {mu0 β : ℝ}
    {j : ℕ} (hβ : β ≠ 0) {q qt pr prt c ct : ℝ} (hpr : pr ≠ 0) (hprt : prt ≠ 0)
    (h1 : mu0 * q = β ^ j * du c * pr) (h2 : mu0 * qt = β ^ j * du ct * prt)
    (hratio : q / pr = qt / prt) : c = ct := by
  apply hdu
  have hb : β ^ j ≠ 0 := pow_ne_zero _ hβ
  have e1 : du c = mu0 * (q / pr) / β ^ j := by
    field_simp
    linarith
  have e2 : du ct = mu0 * (qt / prt) / β ^ j := by
    field_simp
    linarith
  rw [e1, e2, hratio]

end LS.AssetPricingTheory
