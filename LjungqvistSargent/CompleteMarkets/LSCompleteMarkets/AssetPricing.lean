/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.Examples

/-!
# Primer on asset pricing

Ljungqvist and Sargent (LS), §8.7, pp. 263–266.

* (8.7.1): the price `Σ_t Σ_{sᵗ} q⁰_t(sᵗ) d_t(sᵗ)` of a redundant asset is well defined, and any
  other price offers unbounded profits (`eq_8_7_1`, `eq_8_7_1_arbitrage`).
* (8.7.2) the riskless consol is the sum of the riskless strips (`eq_8_7_2`).
* Tail assets (8.7.3)–(8.7.6): `p⁰_τ(s^τ) = Σ_{sᵗ | s^τ} q⁰ d`, and in units of the date-`τ`
  good `p^τ_τ = Σ q^τ_t d` with `q^τ_t(sᵗ) = q⁰_t(sᵗ)/q⁰_τ(s^τ) =
  β^{t−τ} uᵢ'(cⁱ_t(sᵗ))/uᵢ'(cⁱ_τ(s^τ)) π_t(sᵗ | s^τ)` (`eq_8_7_4`, `eq_8_7_5`, `eq_8_7_6`).
* One-period returns: (8.7.7) `p = E_τ[β u'(c_{τ+1})/u'(c_τ) ω]` (`eq_8_7_7`), (8.7.8)
  `1 = E_τ[m R]` (`eq_8_7_8`) and, by iterated expectations, (8.7.9) `1 = E[m R]`
  (`eq_8_7_9`).
-/

namespace LS.CompleteMarkets

open Miao.CompleteMarkets

variable {ι S : Type*}

/-- LS, (8.7.1), p. 263: for prices `q⁰ ∈ L¹` and a bounded dividend stream `d` the price
`p⁰₀(s₀) = Σ_t Σ_{sᵗ} q⁰_t(sᵗ) d_t(sᵗ)` is an absolutely convergent sum. -/
theorem eq_8_7_1 {q d : List S → ℝ} (hq : q ∈ po_L1 S) (hd : d ∈ po_Linfty S) :
    Summable fun h => q h * d h :=
  eq_13_5 hq hd

/-- LS, p. 263 ("If this equation did not hold, someone could make unbounded profits by
synthesizing this asset … and then either buying or selling the asset"): if the asset trades at
`p ≠ Σ q⁰ d`, selling `n` units of the asset and buying the synthetic bundle (or the reverse)
yields the riskless profit `n (Σ q⁰ d − p)`, which exceeds any bound for a suitable `n`. -/
theorem eq_8_7_1_arbitrage {p V : ℝ} (hp : p ≠ V) (M : ℝ) : ∃ n : ℝ, M ≤ n * (V - p) := by
  have h : V - p ≠ 0 := sub_ne_zero.mpr hp.symm
  exact ⟨M / (V - p), by rw [div_mul_cancel₀ M h]⟩

/-- LS, (8.7.2) and §8.7.3, pp. 263–264: the price `Σ_t Σ_{sᵗ} q⁰_t(sᵗ)` of the riskless consol
is the sum over `t` of the prices `Σ_{sᵗ} q⁰_t(sᵗ)` of the time-`t` riskless strips. -/
theorem eq_8_7_2 [Fintype S] {q : List S → ℝ} (hq : q ∈ po_L1 S) :
    ∑' h, q h = ∑' t, ∑ f : Fin t → S, q (List.ofFn f) :=
  ls_tsum_dates (hq.of_abs)

/-- LS, (8.7.3)–(8.7.4), p. 264: the time-0 price `p⁰_τ(s^τ) = Σ_{t ≥ τ} Σ_{sᵗ | s^τ} q⁰_t d_t`
of the tail asset at `s^τ`, and its price `p^τ_τ(s^τ) = p⁰_τ(s^τ)/q⁰_τ(s^τ)` in units of the
date-`τ`, history-`s^τ` good. -/
noncomputable def ls_tailPrice (q d : List S → ℝ) (h : List S) : ℝ :=
  ls_tail (fun g => q g * d g) h / q h

/-- LS, (8.7.4), p. 264: `p^τ_τ(s^τ) = Σ_{t≥τ} Σ_{sᵗ|s^τ} (q⁰_t(sᵗ)/q⁰_τ(s^τ)) d_t(sᵗ)`. -/
theorem eq_8_7_4 (q d : List S → ℝ) (h : List S) :
    ls_tailPrice q d h = ∑' l, q (l ++ h) / q h * d (l ++ h) := by
  unfold ls_tailPrice ls_tail
  rw [← tsum_div_const]
  exact tsum_congr fun l => by ring

/-- LS, (8.7.5), p. 264: in an equilibrium with interior consumption, for a node `s^τ` of
positive probability and any `sᵗ = (s^τ, l)` following it,
`q^τ_t(sᵗ) = q⁰_t(sᵗ)/q⁰_τ(s^τ) = β^{t−τ} uᵢ'(cⁱ_t(sᵗ))/uᵢ'(cⁱ_τ(s^τ)) π_t(sᵗ | s^τ)`,
for every consumer `i`. -/
theorem eq_8_7_5 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (i : ι) (l h : List S) (hh : 0 < E.P.pr h) :
    q (l ++ h) / q h = E.β ^ l.length * deriv (E.u i) (c i (l ++ h)) /
      deriv (E.u i) (c i h) * po_condPr E.P (l ++ h) h := by
  have e1 := eq_8_5_4 E hE hq0 hu hpos i (l ++ h)
  have e2 := eq_8_5_4 E hE hq0 hu hpos i h
  have hm := (ls_deriv_pos (hu i) (hpos i [])).ne'
  have hd := (ls_deriv_pos (hu i) (hpos i h)).ne'
  have hb : E.β ^ h.length ≠ 0 := (pow_pos E.β_pos _).ne'
  have hqh : q h = E.β ^ h.length * deriv (E.u i) (c i h) * E.P.pr h / deriv (E.u i) (c i []) :=
    by field_simp; linarith
  have hqg : q (l ++ h) = E.β ^ (l ++ h).length * deriv (E.u i) (c i (l ++ h)) *
      E.P.pr (l ++ h) / deriv (E.u i) (c i []) := by field_simp; linarith
  rw [hqg, hqh, po_condPr, List.length_append, pow_add]
  field_simp

/-- LS, (8.7.6), p. 265: the tail-asset price is `p^τ_τ(s^τ) = Σ_{t≥τ} Σ_{sᵗ|s^τ} q^τ_t(sᵗ) d_t(sᵗ)`
with the pricing kernel `q^τ_t` of (8.7.5). -/
theorem eq_8_7_6 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (i : ι) (d : List S → ℝ) (h : List S) (hh : 0 < E.P.pr h) :
    ls_tailPrice q d h = ∑' l, E.β ^ l.length * deriv (E.u i) (c i (l ++ h)) /
      deriv (E.u i) (c i h) * po_condPr E.P (l ++ h) h * d (l ++ h) := by
  rw [eq_8_7_4]
  exact tsum_congr fun l => by rw [eq_8_7_5 E hE hq0 hu hpos i l h hh]

/-- LS, (8.7.7), p. 265: the price at `s^τ` of a claim to the random payoff `ω(s_{τ+1})` is
`p^τ_τ(s^τ) = Σ_{s_{τ+1}} q^τ_{τ+1}(s^{τ+1}) ω = E_τ[β u'(c_{τ+1})/u'(c_τ) ω(s_{τ+1})]`. -/
theorem eq_8_7_7 [Fintype ι] [Fintype S] (E : POEconomy ι S)
    {y : ι → List S → ℝ} {q : List S → ℝ} {c : ι → List S → ℝ} (hE : po_ADEquilibrium E y q c)
    (hq0 : q [] = 1) (hu : ∀ i, ls_Assumption (E.u i)) (hpos : ∀ i h, 0 < c i h)
    (i : ι) (ω : S → ℝ) (h : List S) (hh : 0 < E.P.pr h) :
    ∑ s, q (s :: h) / q h * ω s = ∑ s, po_condPr E.P (s :: h) h *
      (E.β * deriv (E.u i) (c i (s :: h)) / deriv (E.u i) (c i h) * ω s) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  have := eq_8_7_5 E hE hq0 hu hpos i [s] h hh
  simp only [List.singleton_append, List.length_singleton, pow_one] at this
  rw [this]
  ring

/-- LS, (8.7.8), p. 265: with the one-period gross return `R_{τ+1} = ω(s_{τ+1})/p^τ_τ(s^τ)` and the
stochastic discount factor `m_{τ+1} = β u'(c_{τ+1})/u'(c_τ)`, `1 = E_τ[m_{τ+1} R_{τ+1}]`. -/
theorem eq_8_7_8 {p : ℝ} (hp : p ≠ 0) {pc m ω : S → ℝ} [Fintype S]
    (h77 : p = ∑ s, pc s * (m s * ω s)) :
    1 = ∑ s, pc s * (m s * (ω s / p)) := by
  have : ∑ s, pc s * (m s * (ω s / p)) = (∑ s, pc s * (m s * ω s)) / p := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [this, ← h77, div_self hp]

/-- LS, (8.7.9), p. 266 (law of iterated expectations): if `E_τ[X_{τ+1}] = 1` at every date-`τ`
node of positive probability, then the unconditional expectation `E[X_{τ+1}]` is `1`. -/
theorem eq_8_7_9 [Fintype S] (P : POProb S) (X : List S → ℝ) (τ : ℕ)
    (hcond : ∀ g : List S, g.length = τ → 0 < P.pr g →
      ∑ s, po_condPr P (s :: g) g * X (s :: g) = 1) :
    ∑ f : Fin (τ + 1) → S, P.pr (List.ofFn f) * X (List.ofFn f) = 1 := by
  rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  rw [← po_sum_pr_time P τ]
  refine Finset.sum_congr rfl fun f _ => ?_
  rcases (P.nonneg (List.ofFn f)).lt_or_eq with hpos | hzero
  · have := hcond (List.ofFn f) (List.length_ofFn) hpos
    rw [← mul_one (P.pr (List.ofFn f)), ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold po_condPr
    field_simp
  · have hz : ∀ s, P.pr (s :: List.ofFn f) = 0 := by
      intro s
      have hsum := P.consistent (List.ofFn f)
      rw [← hzero] at hsum
      exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ => P.nonneg _).mp hsum s
        (Finset.mem_univ s)
    simp [hz, ← hzero]

end LS.CompleteMarkets
