/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRecursiveEquilibriumII.ArrowDebreu
import LSCompleteMarkets.Equivalence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Implied wealth dynamics and the type II firm's objective

Ljungqvist and Sargent (LS), §12.4.3, pp. 477–478, and §12.4.5, pp. 480–481.

Sums over the dates `τ ≥ t` and the histories `sτ | sᵗ` are taken date by date:
`wealth_depthSum G h j = Σ_{|l| = j} G(l ++ h)` is the sum over the date-`t + j` successors of
the node `h`, and the book's `Σ_{τ=t}^∞ Σ_{sτ|sᵗ}` is the series over `j` of these finite sums.
The date-sum recursion is Chapter 8's `LS.CompleteMarkets.ls_dates_succ`.

* (12.4.12): the type II firm's objective (12.4.10), truncated at a horizon, equals the
  rearranged form `k₀(−p_{k0} + r₀⁰ + q₀⁰(1 − δ)) + Σ k_{t+1}{…}` minus the value of the capital
  left at the horizon (`eq_12_4_12`); under (12.4.13) the type II firm earns zero profit
  (`wealth_typeII_zero_profit`).
* (12.4.15): the prices re-normalised to time-`t`, history-`sᵗ` goods (`eq_12_4_15a`).
* (12.4.16): the household's wealth `Υ_t(sᵗ) = [r_t^t(sᵗ) + 1 − δ] k_t(s^{t−1})`
  (`eq_12_4_16`), and at the root the household's budget (12.4.2) holds with equality,
  `Σ q⁰c − Σ w⁰n = p_{k0}k₀` (`wealth_budget_root`).

Departure: the fifth equality of (12.4.16) drops the value of the capital stock carried beyond
the horizon. That needs a transversality condition the book leaves implicit:
`Σ_{sᵀ | sᵗ} q_T⁰(sᵀ) k_{T+1}(sᵀ) → 0` as `T → ∞`. We state it explicitly, prove the identity
for the ordered series (and for the unconditional sum `ls_tail` of Chapter 8 when the terms are
summable, `wealth_eq_tail`), and prove that the hypotheses hold in a concrete economy
(`wealth_instance`).
-/

namespace LS.RecursiveEquilibriumII

open Filter Topology

variable {S : Type*} [Fintype S]

/-- The sum of `G` over the date-`t + j` successors `l ++ h` of a node `h` of date `t`. -/
noncomputable def wealth_depthSum (G : List S → ℝ) (h : List S) (j : ℕ) : ℝ :=
  ∑ f : Fin j → S, G (List.ofFn f ++ h)

theorem wealth_depthSum_zero (G : List S → ℝ) (h : List S) : wealth_depthSum G h 0 = G h := by
  simp [wealth_depthSum]

/-- The date sums split by the newest event (Chapter 8's `ls_dates_succ`). -/
theorem wealth_depthSum_succ (G : List S → ℝ) (h : List S) (j : ℕ) :
    wealth_depthSum G h (j + 1) = wealth_depthSum (fun g => ∑ s, G (s :: g)) h j := by
  unfold wealth_depthSum
  exact LS.CompleteMarkets.ls_dates_succ (fun g => G (g ++ h)) j

theorem wealth_depthSum_sub (G H : List S → ℝ) (h : List S) (j : ℕ) :
    wealth_depthSum (fun g => G g - H g) h j = wealth_depthSum G h j - wealth_depthSum H h j := by
  unfold wealth_depthSum
  rw [Finset.sum_sub_distrib]

theorem wealth_depthSum_congr {G H : List S → ℝ} (hGH : ∀ g, G g = H g) (h : List S) (j : ℕ) :
    wealth_depthSum G h j = wealth_depthSum H h j := by
  unfold wealth_depthSum
  simp only [hGH]

theorem wealth_depthSum_div (G : List S → ℝ) (h : List S) (j : ℕ) (a : ℝ) :
    wealth_depthSum (fun g => G g / a) h j = wealth_depthSum G h j / a := by
  unfold wealth_depthSum
  rw [Finset.sum_div]

/-- Telescoping over the subtree: if each node's term is `v(g) − Σ_s v(s, g)`, the sum of the
terms over the first `N` dates is `v(h)` minus the date-`N` sum of `v`. -/
theorem wealth_telescope {term v : List S → ℝ} (hterm : ∀ g, term g = v g - ∑ s, v (s :: g))
    (h : List S) (N : ℕ) :
    ∑ j ∈ Finset.range N, wealth_depthSum term h j = v h - wealth_depthSum v h N := by
  induction N with
  | zero => simp [wealth_depthSum_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, wealth_depthSum_succ, wealth_depthSum_congr hterm,
      wealth_depthSum_sub]
    ring

/-- The telescoped series converges to `v(h)` when the date-`N` sums of `v` vanish. -/
theorem wealth_telescope_tendsto {term v : List S → ℝ}
    (hterm : ∀ g, term g = v g - ∑ s, v (s :: g)) (h : List S)
    (htail : Tendsto (fun N => wealth_depthSum v h N) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, wealth_depthSum term h j) atTop (𝓝 (v h)) := by
  simp only [wealth_telescope hterm h]
  simpa using htail.const_sub (v h)

namespace TreeEconomy

variable (E : TreeEconomy S)

/-! ## The type II firm (12.4.10)–(12.4.12) -/

/-- LS, (12.4.12), p. 478: substituting `x_t = k_{t+1} − (1 − δ)k_t` into the type II firm's
objective (12.4.10) and summing over the first `N + 1` dates gives
`k_t[r_t⁰ + q_t⁰(1 − δ)] + Σ_{dates < N} k_{τ+1}{−q_τ⁰ + Σ_{s'}[r_{τ+1}⁰ + q_{τ+1}⁰(1 − δ)]}`
minus the value `Σ q_N⁰ k_{N+1}` of the capital left at the horizon (the purchase `−p_{k0}k₀`
is added at the root). -/
theorem eq_12_4_12 (k0 : ℝ) (K q r : List S → ℝ) (h : List S) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), wealth_depthSum (fun g => r g * kin k0 K g -
        q g * (K g - (1 - E.δ) * kin k0 K g)) h j =
      (r h + q h * (1 - E.δ)) * kin k0 K h +
      ∑ j ∈ Finset.range N, wealth_depthSum (fun g => K g *
        (-q g + ∑ s, (r (s :: g) + q (s :: g) * (1 - E.δ)))) h j -
      wealth_depthSum (fun g => q g * K g) h N := by
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, wealth_depthSum_zero,
      Finset.range_zero, Finset.sum_empty, add_zero]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h1 : wealth_depthSum (fun g => r g * kin k0 K g - q g * (K g - (1 - E.δ) *
        kin k0 K g)) h (N + 1) = wealth_depthSum (fun g => (r g + q g * (1 - E.δ)) *
        kin k0 K g) h (N + 1) - wealth_depthSum (fun g => q g * K g) h (N + 1) := by
      rw [← wealth_depthSum_sub]
      exact wealth_depthSum_congr (fun g => by ring) h _
    have h2 : wealth_depthSum (fun g => (r g + q g * (1 - E.δ)) * kin k0 K g) h (N + 1) =
        wealth_depthSum (fun g => K g * ∑ s, (r (s :: g) + q (s :: g) * (1 - E.δ))) h N := by
      rw [wealth_depthSum_succ]
      refine wealth_depthSum_congr (fun g => ?_) h N
      simp only [kin_cons]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    have h3 : wealth_depthSum (fun g => K g * (-q g + ∑ s, (r (s :: g) + q (s :: g) *
        (1 - E.δ)))) h N = wealth_depthSum (fun g => K g * ∑ s, (r (s :: g) + q (s :: g) *
        (1 - E.δ))) h N - wealth_depthSum (fun g => q g * K g) h N := by
      rw [← wealth_depthSum_sub]
      exact wealth_depthSum_congr (fun g => by ring) h _
    rw [h1, h2, h3]
    ring

/-- LS, §12.4.3–§12.4.4, p. 478: under the no-arbitrage conditions (12.4.13) and the
transversality condition, the type II firm's objective (12.4.10) is zero: the series of its
date-by-date net revenues converges to `p_{k0}k₀`, the price it paid for `k₀`. -/
theorem wealth_typeII_zero_profit {k0 pk0 : ℝ} {K q r : List S → ℝ}
    (h13a : pk0 = r [] + q [] * (1 - E.δ))
    (h13b : ∀ g, q g = ∑ s, (r (s :: g) + q (s :: g) * (1 - E.δ)))
    (htvc : Tendsto (fun N => wealth_depthSum (fun g => q g * K g) [] N) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, wealth_depthSum (fun g => r g * kin k0 K g -
        q g * (K g - (1 - E.δ) * kin k0 K g)) [] j) atTop (𝓝 (pk0 * k0)) := by
  have hterm : ∀ g, r g * kin k0 K g - q g * (K g - (1 - E.δ) * kin k0 K g) =
      (r g + q g * (1 - E.δ)) * kin k0 K g -
        ∑ s, (r (s :: g) + q (s :: g) * (1 - E.δ)) * kin k0 K (s :: g) := by
    intro g
    simp only [kin_cons]
    rw [← Finset.sum_mul, ← h13b g]
    ring
  have htail : Tendsto (fun N => wealth_depthSum
      (fun g => (r g + q g * (1 - E.δ)) * kin k0 K g) [] N) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine htvc.congr' (Eventually.of_forall fun N => ?_)
    change _ = wealth_depthSum _ _ (N + 1)
    rw [wealth_depthSum_succ]
    refine wealth_depthSum_congr (fun g => ?_) [] N
    simp only [kin_cons]
    rw [← Finset.sum_mul, ← h13b g]
  have hT := wealth_telescope_tendsto hterm [] htail
  simpa [h13a] using hT

/-! ## Re-normalised prices (12.4.15) and wealth (12.4.16) -/

/-- LS, (12.4.15a), p. 480: the price of history-`sτ` goods in units of history-`sᵗ` goods,
`q_τ^t = q_τ⁰/q_t⁰ = β^{τ−t} [u_c(sτ)/u_c(sᵗ)] π_τ(sτ|sᵗ)` with
`π_τ(sτ|sᵗ) = π_τ(sτ)/π_t(sᵗ)`, from (12.4.3a). -/
theorem eq_12_4_15a {k0 pk0 η : ℝ} {c n K q w r : List S → ℝ}
    (hAD : E.ADConditions k0 c n K q w r pk0 η) (hη : η ≠ 0) (hβ : E.β ≠ 0)
    (hU : ∀ g, E.Uc c n g ≠ 0) (hpr : ∀ g, E.pr g ≠ 0) (l h : List S) :
    q (l ++ h) / q h =
      E.β ^ l.length * (E.Uc c n (l ++ h) / E.Uc c n h) * (E.pr (l ++ h) / E.pr h) := by
  have hq : ∀ g, q g = E.β ^ g.length * E.Uc c n g * E.pr g / η := fun g => by
    rw [hAD.1 g]
    field_simp
  rw [hq, hq, List.length_append, pow_add]
  have := hU h
  have := hpr h
  have : E.β ^ h.length ≠ 0 := pow_ne_zero _ hβ
  field_simp

/-- LS, (12.4.16), p. 480: the household's wealth at `sᵗ`, the value of its net claims
`Σ_{τ ≥ t} Σ_{sτ|sᵗ} [q_τ^t c_τ − w_τ^t n_τ]` in time-`t`, history-`sᵗ` goods, as the ordered
series over dates. -/
noncomputable def wealth (c n q w : List S → ℝ) (h : List S) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, wealth_depthSum (fun g => q g / q h * c g - w g / q h * n g) h j

/-- LS, (12.4.16), pp. 480–481: in an Arrow–Debreu equilibrium with a constant-returns
technology (Euler's theorem along the allocation), feasibility, the factor prices (12.4.9) and
the no-arbitrage condition (12.4.13b), and under the transversality condition
`Σ_{sᵀ|sᵗ} q_T⁰ k_{T+1} → 0`, the household's wealth converges to
`Υ_t(sᵗ) = [r_t^t(sᵗ) + 1 − δ] k_t(s^{t−1})`. -/
theorem eq_12_4_16 {k0 : ℝ} {c n K q w r : List S → ℝ} (hfeas : E.Feasible k0 c n K)
    (heuler : ∀ g, E.F (kin k0 K g) (n g) =
      E.Fk (kin k0 K g) (n g) * kin k0 K g + E.Fn (kin k0 K g) (n g) * n g)
    (h9a : ∀ g, q g * E.A g * E.Fk (kin k0 K g) (n g) = r g)
    (h9b : ∀ g, q g * E.A g * E.Fn (kin k0 K g) (n g) = w g)
    (h13b : ∀ g, q g = ∑ s, (r (s :: g) + q (s :: g) * (1 - E.δ))) (h : List S)
    (hq : q h ≠ 0)
    (htvc : Tendsto (fun N => wealth_depthSum (fun g => q g * K g) h N) atTop (𝓝 0)) :
    Tendsto (wealth c n q w h) atTop (𝓝 ((r h / q h + (1 - E.δ)) * kin k0 K h)) := by
  set v : List S → ℝ := fun g => (r g + q g * (1 - E.δ)) * kin k0 K g with hv
  have hterm : ∀ g, q g * c g - w g * n g = v g - ∑ s, v (s :: g) := by
    intro g
    have hc : c g = E.A g * E.F (kin k0 K g) (n g) + (1 - E.δ) * kin k0 K g - K g := by
      linarith [hfeas g]
    have hs : ∑ s, v (s :: g) = q g * K g := by
      simp only [hv, kin_cons]
      rw [← Finset.sum_mul, ← h13b g]
    rw [hs, hc, heuler g]
    simp only [hv]
    linear_combination (kin k0 K g) * h9a g + n g * h9b g
  have htail : Tendsto (fun N => wealth_depthSum v h N) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine htvc.congr' (Eventually.of_forall fun N => ?_)
    change _ = wealth_depthSum _ _ (N + 1)
    rw [wealth_depthSum_succ]
    refine wealth_depthSum_congr (fun g => ?_) h N
    simp only [hv, kin_cons]
    rw [← Finset.sum_mul, ← h13b g]
  have h1 := (wealth_telescope_tendsto hterm h htail).div_const (q h)
  have h2 : (r h / q h + (1 - E.δ)) * kin k0 K h = v h / q h := by
    simp only [hv]
    field_simp
  rw [h2]
  refine h1.congr' (Eventually.of_forall fun N => ?_)
  simp only [wealth, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← wealth_depthSum_div]
  exact wealth_depthSum_congr (fun g => by field_simp) h j

/-- LS, (12.4.2) and §12.4.5: at the root, with `q₀⁰ = 1`, the household's net purchases
`Σ_t Σ_{sᵗ} [q_t⁰c_t − w_t⁰n_t]` converge to `p_{k0}k₀`: the budget constraint holds with
equality. -/
theorem wealth_budget_root {k0 pk0 : ℝ} {c n K q w r : List S → ℝ}
    (hfeas : E.Feasible k0 c n K)
    (heuler : ∀ g, E.F (kin k0 K g) (n g) =
      E.Fk (kin k0 K g) (n g) * kin k0 K g + E.Fn (kin k0 K g) (n g) * n g)
    (h9a : ∀ g, q g * E.A g * E.Fk (kin k0 K g) (n g) = r g)
    (h9b : ∀ g, q g * E.A g * E.Fn (kin k0 K g) (n g) = w g)
    (h13a : pk0 = r [] + q [] * (1 - E.δ))
    (h13b : ∀ g, q g = ∑ s, (r (s :: g) + q (s :: g) * (1 - E.δ))) (hq0 : q [] = 1)
    (htvc : Tendsto (fun N => wealth_depthSum (fun g => q g * K g) [] N) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ j ∈ Finset.range N,
      wealth_depthSum (fun g => q g * c g - w g * n g) [] j) atTop (𝓝 (pk0 * k0)) := by
  have h := E.eq_12_4_16 hfeas heuler h9a h9b h13b [] (by rw [hq0]; exact one_ne_zero) htvc
  rw [hq0, div_one, kin_nil] at h
  have hpk : pk0 * k0 = (r [] + (1 - E.δ)) * k0 := by rw [h13a, hq0, one_mul]
  rw [hpk]
  refine h.congr' (Eventually.of_forall fun N => ?_)
  simp only [wealth, hq0, div_one]

/-- LS, (12.4.16) and §8.2: when the net claims are summable over the tree, the ordered series
of (12.4.16) and Chapter 8's subtree sum `ls_tail` agree, so
`Σ_{sτ|sᵗ}[q_τ⁰c_τ − w_τ⁰n_τ] = q_t⁰[r_t^t + 1 − δ]k_t`. -/
theorem wealth_eq_tail {k0 : ℝ} {c n K q w r : List S → ℝ} (hfeas : E.Feasible k0 c n K)
    (heuler : ∀ g, E.F (kin k0 K g) (n g) =
      E.Fk (kin k0 K g) (n g) * kin k0 K g + E.Fn (kin k0 K g) (n g) * n g)
    (h9a : ∀ g, q g * E.A g * E.Fk (kin k0 K g) (n g) = r g)
    (h9b : ∀ g, q g * E.A g * E.Fn (kin k0 K g) (n g) = w g)
    (h13b : ∀ g, q g = ∑ s, (r (s :: g) + q (s :: g) * (1 - E.δ))) (h : List S)
    (hq : q h ≠ 0)
    (htvc : Tendsto (fun N => wealth_depthSum (fun g => q g * K g) h N) atTop (𝓝 0))
    (hsum : Summable fun g => q g * c g - w g * n g) :
    LS.CompleteMarkets.ls_tail (fun g => q g * c g - w g * n g) h =
      q h * ((r h / q h + (1 - E.δ)) * kin k0 K h) := by
  have hT := E.eq_12_4_16 hfeas heuler h9a h9b h13b h hq htvc
  have h1 := LS.CompleteMarkets.ls_summable_tail hsum h
  have hs : Summable fun x : (Σ j, Fin j → S) =>
      (fun l => q (l ++ h) * c (l ++ h) - w (l ++ h) * n (l ++ h))
        ((List.equivSigmaTuple (α := S)).symm x) :=
    h1.comp_injective (List.equivSigmaTuple (α := S)).symm.injective
  have hsd : Summable fun j => wealth_depthSum (fun g => q g * c g - w g * n g) h j := by
    refine hs.sigma.congr fun j => ?_
    rw [tsum_fintype]
    rfl
  have hlim := hsd.hasSum.tendsto_sum_nat
  rw [LS.CompleteMarkets.ls_tail_dates hsum h]
  have hT' := hT.const_mul (q h)
  have heq : ∀ N, q h * wealth c n q w h N =
      ∑ j ∈ Finset.range N, wealth_depthSum (fun g => q g * c g - w g * n g) h j := by
    intro N
    simp only [wealth, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : wealth_depthSum (fun g => q g / q h * c g - w g / q h * n g) h j =
        wealth_depthSum (fun g => q g * c g - w g * n g) h j / q h := by
      rw [← wealth_depthSum_div]
      exact wealth_depthSum_congr (fun g => by field_simp) h j
    rw [this, mul_div_cancel₀ _ hq]
  simp only [heq] at hT'
  exact tendsto_nhds_unique hlim hT'

end TreeEconomy

/-! ## A concrete economy satisfying the hypotheses of (12.4.16) -/

/-- A deterministic economy (`S = Unit`) with linear technology `F(k, n) = a k + b n`, `A ≡ 1`,
constant capital `k₀`, labour `1`, consumption `(a − δ)k₀ + b`. -/
def wealth_linearEconomy (β δ a b : ℝ) : TreeEconomy Unit where
  β := β
  δ := δ
  pr := fun _ => 1
  A := fun _ => 1
  uc := fun _ _ => 1
  ul := fun _ _ => 1
  F := fun k n => a * k + b * n
  Fk := fun _ _ => a
  Fn := fun _ _ => b

/-- The hypotheses of (12.4.16) hold in the linear economy with prices
`q_t⁰ = ρᵗ`, `ρ = 1/(a + 1 − δ)`, `r_t⁰ = aρᵗ`, `w_t⁰ = bρᵗ` when `a > δ` and `a + 1 − δ > 0`
(so `0 < ρ < 1` and the transversality condition holds), and the wealth at every node is
`(a + 1 − δ)k₀`. -/
theorem wealth_instance (β δ a b k0 : ℝ) (had : δ < a) (hpos : 0 < a + 1 - δ) (h : List Unit) :
    let ρ := 1 / (a + 1 - δ)
    let q : List Unit → ℝ := fun g => ρ ^ g.length
    Tendsto (TreeEconomy.wealth (fun _ => (a - δ) * k0 + b) (fun _ => 1) q
        (fun g => b * q g) h) atTop (𝓝 ((a + 1 - δ) * k0)) := by
  intro ρ q
  let E := wealth_linearEconomy β δ a b
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by
    simp only [ρ]
    rw [div_lt_one hpos]
    linarith
  have hfeas : E.Feasible k0 (fun _ => (a - δ) * k0 + b) (fun _ => 1) (fun _ => k0) := by
    intro g
    cases g <;> simp [E, wealth_linearEconomy] <;> ring
  have h13b : ∀ g : List Unit, q g = ∑ s : Unit, (a * q (s :: g) + q (s :: g) * (1 - E.δ)) := by
    intro g
    simp only [q, Finset.univ_unique, Finset.sum_singleton, List.length_cons, pow_succ, E,
      wealth_linearEconomy, ρ]
    field_simp
    ring
  have htvc : Tendsto (fun N => wealth_depthSum (fun g => q g * k0) h N) atTop (𝓝 0) := by
    have hd : ∀ N, wealth_depthSum (fun g => q g * k0) h N = ρ ^ h.length * k0 * ρ ^ N := by
      intro N
      simp only [wealth_depthSum, Finset.univ_unique, Finset.sum_singleton, q,
        List.length_append, List.length_ofFn, pow_add]
      ring
    simp only [hd]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul (ρ ^ h.length * k0)
  have hq : q h ≠ 0 := pow_ne_zero _ hρ0.ne'
  have hT := E.eq_12_4_16 (r := fun g => a * q g) (w := fun g => b * q g) hfeas
    (fun g => by simp [E, wealth_linearEconomy])
    (fun g => by simp [E, wealth_linearEconomy]; ring)
    (fun g => by simp [E, wealth_linearEconomy]; ring) h13b h hq htvc
  have hval : (a * q h / q h + (1 - E.δ)) * kin k0 (fun _ => k0) h = (a + 1 - δ) * k0 := by
    have hk : kin k0 (fun _ => k0) h = k0 := by cases h <;> rfl
    rw [mul_div_cancel_right₀ _ hq, hk]
    simp only [E, wealth_linearEconomy]
    ring
  rw [hval] at hT
  exact hT

end LS.RecursiveEquilibriumII
