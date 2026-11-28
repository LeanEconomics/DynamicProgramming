/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import LSFiscalMonetaryInflation.ShoppingTime

/-!
# Ten monetary doctrines (LS §27.3, pp. 1132–1143)

Ljungqvist and Sargent (LS), §27.3. The doctrines are statements about the stationary
seigniorage equation (27.2.22), `g − τ + B(R − 1)/R = f(R_m)(1 − R_m)`, and the initial price
level equation (27.2.23), `M_0/p_0 = f(R_m) − (g + B_0 − τ_0) + B/R`. Write
`s(R_m) = f(R_m)(1 − R_m)` for seigniorage and `D = g − τ + B(R − 1)/R` for the stationary
gross-of-interest deficit.

* §27.3.1, quantity theory: scaling `M_0` scales `p_0` and the price and money paths, leaving
  `R_m` unchanged (`doc_paths_scale`, `doc_quantity_theory`).
* §27.3.2, the Laffer curve: the roots of (27.2.22) in `[a, 1]` form a compact set with a
  highest root when nonempty (`docRoots`, `doc_high_root_exists`); above the highest root
  seigniorage is below the deficit (`doc_above_high_root`); with `s(1) = 0` the highest root is
  strictly decreasing in the deficit (`doc_high_root_anti`, the classical comparative dynamics).
  For `s(R_m) = R_m(1 − R_m)` there are two roots and the lower one moves the "perverse" way
  (`doc_quad_root_iff`, `doc_quad_high`, `doc_quad_low`, `doc_lower_root_perverse`).
* §27.3.3, zero inflation iff `B = R(τ − g)/(R − 1) = ∑_{t ≥ 0} R⁻ᵗ(τ − g)`
  (`doc_zero_inflation`).
* §27.3.4, unpleasant monetarist arithmetic: a bond sale lowers `R_m` (`doc_uma_Rm`); its effect
  on `p_0` can go either way (`doc_uma_p0_ambiguous`, two explicit economies).
* §27.3.5, the neutral open market operation (27.3.1) (`eq_27_3_1`, `doc_neutral_omo`).
* §27.3.6, the optimum quantity of money: satiation `H_{m/p} = 0` needs `R_m = R`
  (`doc_friedman_satiation`); any `R_m ∈ (1, β⁻¹)` is attained by a surplus
  (`doc_friedman_surplus`).
* §27.3.7, legal restrictions: raising money demand raises the highest root
  (`doc_legal_restrictions`).
* §27.3.8, one big open market operation (27.3.2) (`eq_27_3_2`, `doc_obomo_first_term_pos`,
  `doc_obomo_needs_lending`, `doc_obomo_example`, `doc_obomo_limit`).
* §27.3.9, the fiscal theory of the price level (27.3.3)–(27.3.5) (`eq_27_3_3`, `eq_27_3_4`,
  `eq_27_3_5`, `doc_ftpl_unique`, `doc_peg`).
* §27.3.10–§27.3.11, Kareken–Wallace indeterminacy and its fiscal resolution
  (`doc_kw_e_constant`, `eq_27_3_7`, `eq_27_3_8`, `eq_27_3_9`, `eq_27_3_10`, `eq_27_3_12`,
  `doc_kw_zero_seigniorage`).
-/

namespace LS.FiscalMonetaryInflation

open Filter Topology

/-- LS, §27.3.1 and §27.3.5: stationary price and money paths `p_{t+1} = p_t/R_m`,
`M_{t+1} = f p_t` are proportional when their initial price levels are: `p_0' = κ p_0` gives
`p_t' = κ p_t` and `M_{t+1}' = κ M_{t+1}`. -/
theorem doc_paths_scale {Rm f κ : ℝ} {p p' M M' : ℕ → ℝ} (hp : ∀ t, p (t + 1) = p t / Rm)
    (hp' : ∀ t, p' (t + 1) = p' t / Rm) (hM : ∀ t, M (t + 1) = f * p t)
    (hM' : ∀ t, M' (t + 1) = f * p' t) (h0 : p' 0 = κ * p 0) :
    (∀ t, p' t = κ * p t) ∧ ∀ t, M' (t + 1) = κ * M (t + 1) := by
  have hpt : ∀ t, p' t = κ * p t := by
    intro t
    induction t with
    | zero => exact h0
    | succ n ih => rw [hp', hp, ih]; ring
  exact ⟨hpt, fun t => by rw [hM', hM, hpt]; ring⟩

/-- LS, §27.3.1, p. 1132, the quantity theory of money. Multiplying `M_0` by `λ > 0` (fiscal
policy fixed) leaves (27.2.22), hence `R_m`, unchanged; (27.2.23) then holds with `λp_0`, and the
price and money paths are multiplied by `λ`. -/
theorem doc_quantity_theory {lam M0 p0 V Rm f : ℝ} {p p' M M' : ℕ → ℝ} (hlam : lam ≠ 0)
    (h23 : M0 / p0 = V) (hp : ∀ t, p (t + 1) = p t / Rm) (hp' : ∀ t, p' (t + 1) = p' t / Rm)
    (hM : ∀ t, M (t + 1) = f * p t) (hM' : ∀ t, M' (t + 1) = f * p' t) (hp0 : p 0 = p0)
    (hp'0 : p' 0 = lam * p0) :
    lam * M0 / (lam * p0) = V ∧ (∀ t, p' t = lam * p t) ∧ ∀ t, M' (t + 1) = lam * M (t + 1) := by
  refine ⟨?_, doc_paths_scale hp hp' hM hM' (by rw [hp'0, hp0])⟩
  rw [mul_div_mul_left _ _ hlam, h23]

/-- The roots of the stationary seigniorage equation `s(R_m) = D` in `[a, 1]`. -/
def docRoots (s : ℝ → ℝ) (a D : ℝ) : Set ℝ := Set.Icc a 1 ∩ s ⁻¹' {D}

/-- LS, §27.3.2, p. 1132: when (27.2.22) has a root in `[a, 1]` and seigniorage is continuous,
there is a highest root (the one the book selects). -/
theorem doc_high_root_exists {s : ℝ → ℝ} {a D : ℝ} (hs : ContinuousOn s (Set.Icc a 1))
    (hne : (docRoots s a D).Nonempty) : ∃ x, IsGreatest (docRoots s a D) x := by
  have hcl : IsClosed (docRoots s a D) :=
    hs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  exact (isCompact_Icc.of_isClosed_subset hcl Set.inter_subset_left).exists_isGreatest hne

/-- LS, §27.3.2, p. 1132: if `s(1) = 0 < D` and `x` is the highest root of `s = D`, then
seigniorage is strictly below the deficit on `(x, 1]` (by the intermediate value theorem). -/
theorem doc_above_high_root {s : ℝ → ℝ} {a D x : ℝ} (hs : ContinuousOn s (Set.Icc a 1))
    (hs1 : s 1 = 0) (hD : 0 < D) (hx : IsGreatest (docRoots s a D) x) {y : ℝ} (hxy : x < y)
    (hy1 : y ≤ 1) : s y < D := by
  by_contra h
  push Not at h
  have hax : a ≤ x := hx.1.1.1
  have hsub : Set.Icc y 1 ⊆ Set.Icc a 1 := Set.Icc_subset_Icc (by linarith) le_rfl
  obtain ⟨z, hz, hzD⟩ := intermediate_value_Icc' hy1 (hs.mono hsub) ⟨by rw [hs1]; exact hD.le, h⟩
  have : z ≤ x := hx.2 ⟨hsub hz, hzD⟩
  linarith [hz.1]

/-- LS, §27.3.2, pp. 1132–1133, the classical doctrine "sustained deficits cause inflation":
with continuous seigniorage, `s(1) = 0` and `0 < D₁ < D₂`, the highest root for the larger
deficit is strictly smaller: a larger stationary deficit lowers the rate of return on currency. -/
theorem doc_high_root_anti {s : ℝ → ℝ} {a D1 D2 x1 x2 : ℝ} (hs : ContinuousOn s (Set.Icc a 1))
    (hs1 : s 1 = 0) (hD1 : 0 < D1) (hD : D1 < D2) (hx1 : IsGreatest (docRoots s a D1) x1)
    (hx2 : IsGreatest (docRoots s a D2) x2) : x2 < x1 := by
  by_contra h
  push Not at h
  have h2 : s x2 = D2 := hx2.1.2
  rcases h.lt_or_eq with hlt | heq
  · have := doc_above_high_root hs hs1 hD1 hx1 hlt hx2.1.1.2
    linarith
  · have : s x1 = D1 := hx1.1.2
    rw [heq] at this
    linarith

/-- The roots of `x(1 − x) = r(1 − r)` are `r` and `1 − r`. -/
theorem doc_quad_root_iff {x r : ℝ} : x * (1 - x) = r * (1 - r) ↔ x = r ∨ x = 1 - r := by
  constructor
  · intro h
    have : (x - r) * (x - (1 - r)) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> ring

/-- LS, §27.3.2, Figure 27.2.1: for the seigniorage curve `s(R_m) = R_m(1 − R_m)` (money demand
`f(R_m) = R_m`) and `0 ≤ r ≤ 1/2`, the highest root of `s = r(1 − r)` in `[0, 1]` is `1 − r`. -/
theorem doc_quad_high {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    IsGreatest (docRoots (fun x => x * (1 - x)) 0 (r * (1 - r))) (1 - r) := by
  refine ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
  · simp only [Set.mem_preimage, Set.mem_singleton_iff]
    ring
  rintro x ⟨_, hx⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
  rcases doc_quad_root_iff.1 hx with rfl | rfl <;> linarith

/-- For `s(R_m) = R_m(1 − R_m)` and `0 ≤ r ≤ 1/2`, the lowest root of `s = r(1 − r)` is `r`. -/
theorem doc_quad_low {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    IsLeast (docRoots (fun x => x * (1 - x)) 0 (r * (1 - r))) r := by
  refine ⟨⟨⟨hr0, by linarith⟩, by simp only [Set.mem_preimage, Set.mem_singleton_iff]⟩, ?_⟩
  rintro x ⟨_, hx⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
  rcases doc_quad_root_iff.1 hx with rfl | rfl <;> linarith

/-- LS, §27.3.2, pp. 1132–1133: there can be two stationary rates of return, and the lower one
has "perverse" comparative dynamics. For `s(R_m) = R_m(1 − R_m)`, raising the deficit from
`3/16` to `2/9` lowers the highest root from `3/4` to `2/3` but raises the lowest root from
`1/4` to `1/3`. -/
theorem doc_lower_root_perverse :
    IsGreatest (docRoots (fun x => x * (1 - x)) 0 (3 / 16)) (3 / 4) ∧
      IsGreatest (docRoots (fun x => x * (1 - x)) 0 (2 / 9)) (2 / 3) ∧
      IsLeast (docRoots (fun x => x * (1 - x)) 0 (3 / 16)) (1 / 4) ∧
      IsLeast (docRoots (fun x => x * (1 - x)) 0 (2 / 9)) (1 / 3) ∧
      (3 / 16 : ℝ) < 2 / 9 ∧ (2 / 3 : ℝ) < 3 / 4 ∧ (1 / 4 : ℝ) < 1 / 3 := by
  have h1 := doc_quad_high (r := 1 / 4) (by norm_num) (by norm_num)
  have h2 := doc_quad_high (r := 1 / 3) (by norm_num) (by norm_num)
  have h3 := doc_quad_low (r := 1 / 4) (by norm_num) (by norm_num)
  have h4 := doc_quad_low (r := 1 / 3) (by norm_num) (by norm_num)
  norm_num at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4, by norm_num, by norm_num, by norm_num⟩

/-- LS, §27.3.3, p. 1133: with `R > 1`, `R_m = 1` solves (27.2.22) iff
`g − τ + B(R − 1)/R = 0` iff `B = R(τ − g)/(R − 1) = ∑_{t ≥ 0} R⁻ᵗ(τ − g)`: debt equals the
present value of net-of-interest surpluses, with no inflation tax. -/
theorem doc_zero_inflation {g τ B R : ℝ} (hR : 1 < R) (f : ℝ → ℝ) :
    (g - τ + B * (R - 1) / R = f 1 * (1 - 1) ↔ g - τ + B * (R - 1) / R = 0) ∧
      (g - τ + B * (R - 1) / R = 0 ↔ B = R / (R - 1) * (τ - g)) ∧
      R / (R - 1) * (τ - g) = ∑' t : ℕ, (1 / R) ^ t * (τ - g) := by
  have hR0 : R ≠ 0 := by linarith
  have hR1 : R - 1 ≠ 0 := by linarith
  refine ⟨by simp, ?_, ?_⟩
  · constructor <;> intro h
    · field_simp at h ⊢; linarith
    · rw [h]; field_simp; ring
  · rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity)
      ((div_lt_one (by linarith)).2 hR)]
    field_simp

/-- LS, §27.3.4, p. 1133, unpleasant monetarist arithmetic: an open market sale (`B₁ < B₂`,
fiscal policy otherwise fixed) raises the gross-of-interest deficit by `(R − 1)/R` times the
increase in `B`, and so (on the Laffer hypotheses of `doc_high_root_anti`) lowers the
stationary return on money `R_m`. -/
theorem doc_uma_Rm {s : ℝ → ℝ} {a g τ R B1 B2 x1 x2 : ℝ} (hR : 1 < R) (hB : B1 < B2)
    (hs : ContinuousOn s (Set.Icc a 1)) (hs1 : s 1 = 0) (hD1 : 0 < g - τ + B1 * (R - 1) / R)
    (hx1 : IsGreatest (docRoots s a (g - τ + B1 * (R - 1) / R)) x1)
    (hx2 : IsGreatest (docRoots s a (g - τ + B2 * (R - 1) / R)) x2) :
    g - τ + B2 * (R - 1) / R - (g - τ + B1 * (R - 1) / R) = (R - 1) / R * (B2 - B1) ∧
      x2 < x1 := by
  have hR0 : 0 < R := by linarith
  have hD : g - τ + B1 * (R - 1) / R < g - τ + B2 * (R - 1) / R := by
    have : B1 * (R - 1) / R < B2 * (R - 1) / R :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hB (by linarith)) hR0
    linarith
  exact ⟨by ring, doc_high_root_anti hs hs1 hD1 hD hx1 hx2⟩

/-- LS, §27.3.4, pp. 1133–1134: the effect of an open market sale on `p_0` can go either way.
Take `s(R_m) = R_m(1 − R_m)` (`f(R_m) = R_m`), `R = 5/4`, `g = τ`, `g + B_0 − τ_0 = 0` and
`M_0 > 0`, so `D = B/5` and `M_0/p_0 = R_m + B/R`. Raising `B` from `0` to `15/16` lowers the
highest root from `1` to `3/4` and lowers `p_0`; raising `B` from `75/64` to `5/4` lowers it
from `5/8` to `1/2` and raises `p_0`. -/
theorem doc_uma_p0_ambiguous {M0 : ℝ} (hM0 : 0 < M0) :
    IsGreatest (docRoots (fun x => x * (1 - x)) 0 (0 * (5 / 4 - 1) / (5 / 4))) 1 ∧
      IsGreatest (docRoots (fun x => x * (1 - x)) 0 (15 / 16 * (5 / 4 - 1) / (5 / 4))) (3 / 4) ∧
      M0 / (3 / 4 + 15 / 16 / (5 / 4)) < M0 / (1 + 0 / (5 / 4)) ∧
      IsGreatest (docRoots (fun x => x * (1 - x)) 0 (75 / 64 * (5 / 4 - 1) / (5 / 4))) (5 / 8) ∧
      IsGreatest (docRoots (fun x => x * (1 - x)) 0 (5 / 4 * (5 / 4 - 1) / (5 / 4))) (1 / 2) ∧
      M0 / (5 / 8 + 75 / 64 / (5 / 4)) < M0 / (1 / 2 + 5 / 4 / (5 / 4)) := by
  have h1 := doc_quad_high (r := 0) le_rfl (by norm_num)
  have h2 := doc_quad_high (r := 1 / 4) (by norm_num) (by norm_num)
  have h3 := doc_quad_high (r := 3 / 8) (by norm_num) (by norm_num)
  have h4 := doc_quad_high (r := 1 / 2) (by norm_num) (by norm_num)
  norm_num at h1 h2 h3 h4 ⊢
  refine ⟨h1, h2, ?_, h3, h4, ?_⟩
  · rw [div_lt_iff₀ (by norm_num)]; linarith
  · rw [div_lt_div_iff_of_pos_left hM0 (by norm_num) (by norm_num)]; norm_num

/-- LS, (27.3.1), p. 1134: an open market operation accompanied by the tax change
`(1 − 1/R)(B̂ − B̄) = τ̂ − τ̄` leaves the stationary deficit, hence the roots of (27.2.22) and
`R_m`, unchanged. -/
theorem eq_27_3_1 {g R Bbar Bhat τbar τhat : ℝ} (hR : R ≠ 0)
    (h : (1 - 1 / R) * (Bhat - Bbar) = τhat - τbar) (s : ℝ → ℝ) (a : ℝ) :
    g - τhat + Bhat * (R - 1) / R = g - τbar + Bbar * (R - 1) / R ∧
      docRoots s a (g - τhat + Bhat * (R - 1) / R) =
        docRoots s a (g - τbar + Bbar * (R - 1) / R) := by
  have e : g - τhat + Bhat * (R - 1) / R = g - τbar + Bbar * (R - 1) / R := by
    have : τhat = τbar + (1 - 1 / R) * (Bhat - Bbar) := by linarith
    rw [this]; field_simp; ring
  exact ⟨e, by rw [e]⟩

/-- LS, §27.3.5, p. 1134: under (27.3.1) with `τ̂_0 = τ̄_0`, the operation that raises `B`
lowers the price and money paths proportionally. With `R_m` unchanged, (27.2.23) gives
`M_0/p̂_0 = V̂ > V̄ = M_0/p̄_0`, so `p̂_t = κ p̄_t` and `M̂_{t+1} = κ M̄_{t+1}` with
`κ = V̄/V̂ < 1`. -/
theorem doc_neutral_omo {M0 R Rm f K Bbar Bhat : ℝ} {p p' M M' : ℕ → ℝ} (hM0 : 0 < M0)
    (hR : 0 < R) (hB : Bbar < Bhat) (hV : 0 < f - K + Bbar / R)
    (h23 : M0 / p 0 = f - K + Bbar / R) (h23' : M0 / p' 0 = f - K + Bhat / R)
    (hp : ∀ t, p (t + 1) = p t / Rm) (hp' : ∀ t, p' (t + 1) = p' t / Rm)
    (hM : ∀ t, M (t + 1) = f * p t) (hM' : ∀ t, M' (t + 1) = f * p' t) :
    (∀ t, p' t = (f - K + Bbar / R) / (f - K + Bhat / R) * p t) ∧
      (∀ t, M' (t + 1) = (f - K + Bbar / R) / (f - K + Bhat / R) * M (t + 1)) ∧
      (f - K + Bbar / R) / (f - K + Bhat / R) < 1 := by
  have hlt : Bbar / R < Bhat / R := div_lt_div_of_pos_right hB hR
  have hV' : 0 < f - K + Bhat / R := by linarith
  have hp0 : p 0 = M0 / (f - K + Bbar / R) := by
    rw [← h23]; have : p 0 ≠ 0 := by rintro h; rw [h, div_zero] at h23; linarith
    field_simp
  have hp0' : p' 0 = M0 / (f - K + Bhat / R) := by
    rw [← h23']; have : p' 0 ≠ 0 := by rintro h; rw [h, div_zero] at h23'; linarith
    field_simp
  have h0 : p' 0 = (f - K + Bbar / R) / (f - K + Bhat / R) * p 0 := by
    rw [hp0, hp0', div_mul_div_comm, mul_comm (f - K + Bbar / R) M0,
      mul_div_mul_right _ _ hV.ne']
  obtain ⟨h1, h2⟩ := doc_paths_scale hp hp' hM hM' h0
  exact ⟨h1, h2, (div_lt_one hV').2 (by linarith)⟩

/-- LS, §27.3.6, p. 1135: by (27.2.15) with `λ_t, μ_t > 0`, satiation in real balances
(`H_{m/p} = 0`) is attained iff `R_m = R`. -/
theorem doc_friedman_satiation {R Rm lt μt Hm : ℝ} (hR : 0 < R) (hl : 0 < lt) (hμ : 0 < μt)
    (h15 : (R - Rm) / R * lt = -μt * Hm) : Hm = 0 ↔ Rm = R := by
  constructor
  · intro h
    rw [h, mul_zero] at h15
    have : (R - Rm) / R = 0 := by
      rcases mul_eq_zero.1 h15 with h' | h'
      · exact h'
      · linarith
    rw [div_eq_zero_iff] at this
    rcases this with h' | h'
    · linarith
    · linarith
  · intro h
    rw [h, sub_self, zero_div, zero_mul] at h15
    have : μt * Hm = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact h'

/-- LS, §27.3.6, p. 1135: given `(g, B)` and a target `R_m ∈ (1, R)` with `f(R_m) > 0`, the tax
`τ = g + B(R − 1)/R − f(R_m)(1 − R_m)` satisfies (27.2.22) at `R_m`, and the gross-of-interest
deficit is negative: a surplus retires currency and creates the deflation. -/
theorem doc_friedman_surplus {g B R Rm : ℝ} (f : ℝ → ℝ) (hRm : 1 < Rm) (hf : 0 < f Rm) :
    g - (g + B * (R - 1) / R - f Rm * (1 - Rm)) + B * (R - 1) / R = f Rm * (1 - Rm) ∧
      g - (g + B * (R - 1) / R - f Rm * (1 - Rm)) + B * (R - 1) / R < 0 := by
  refine ⟨by ring, ?_⟩
  have : f Rm * (1 - Rm) < 0 := mul_neg_of_pos_of_neg hf (by linarith)
  linarith

/-- LS, §27.3.7, p. 1135, legal restrictions. If a restriction raises money demand so that
seigniorage `s̃ ≥ s` on `[a, 1]` (with `s̃` continuous, `s̃(1) = 0` and deficit `D > 0`), the
highest root rises weakly, and strictly when `s̃ > s` at the old root. -/
theorem doc_legal_restrictions {s st : ℝ → ℝ} {a D x xt : ℝ}
    (hst : ContinuousOn st (Set.Icc a 1)) (hst1 : st 1 = 0) (hD : 0 < D)
    (hle : ∀ y ∈ Set.Icc a 1, s y ≤ st y) (hx : IsGreatest (docRoots s a D) x)
    (hxt : IsGreatest (docRoots st a D) xt) :
    x ≤ xt ∧ (s x < st x → x < xt) := by
  have hsx : s x = D := hx.1.2
  have key : x ≤ xt := by
    by_contra h
    push Not at h
    have := doc_above_high_root hst hst1 hD hxt h hx.1.1.2
    have := hle x hx.1.1
    linarith
  refine ⟨key, fun hlt => lt_of_le_of_ne key ?_⟩
  rintro rfl
  have : st x = D := hxt.1.2
  linarith

/-- LS, (27.3.2), p. 1137: eliminating `f(R_m)` between (27.2.22) and (27.2.23) (with
`R_m ≠ 1`) gives `M_0/p_0 = ((R − R_m)/(1 − R_m)) B/R + (g − τ)/(1 − R_m) − (g + B_0 − τ_0)`. -/
theorem eq_27_3_2 {g τ τ0 B B0 R Rm f M0 p0 : ℝ} (hR : R ≠ 0) (hRm : Rm ≠ 1)
    (h22 : g - τ + B * (R - 1) / R = f * (1 - Rm))
    (h23 : M0 / p0 = f - (g + B0 - τ0) + B / R) :
    M0 / p0 = (R - Rm) / (1 - Rm) * (B / R) + (g - τ) / (1 - Rm) - (g + B0 - τ0) := by
  have h1 : 1 - Rm ≠ 0 := sub_ne_zero.2 (Ne.symm hRm)
  have hf : f = (g - τ + B * (R - 1) / R) / (1 - Rm) := by
    rw [h22]; field_simp
  rw [h23, hf]
  field_simp
  ring

/-- LS, p. 1137: when `B < 0` and `1 < R_m < R`, the first term of (27.3.2) is positive. -/
theorem doc_obomo_first_term_pos {B R Rm : ℝ} (hB : B < 0) (h1 : 1 < Rm) (hR : Rm < R) :
    0 < (R - Rm) / (1 - Rm) * (B / R) := by
  have hR0 : 0 < R := by linarith
  have : (R - Rm) / (1 - Rm) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
  exact mul_pos_of_neg_of_neg this (div_neg_of_neg_of_pos hB hR0)

/-- LS, p. 1137: with a nonnegative net-of-interest deficit `g − τ ≥ 0`, a target `R_m > 1` and
`f(R_m) > 0`, (27.2.22) requires `B < 0`: the government must be a net lender. -/
theorem doc_obomo_needs_lending {g τ B R Rm f : ℝ} (hR : 1 < R) (hgτ : 0 ≤ g - τ)
    (hRm : 1 < Rm) (hf : 0 < f) (h22 : g - τ + B * (R - 1) / R = f * (1 - Rm)) : B < 0 := by
  have hneg : f * (1 - Rm) < 0 := mul_neg_of_pos_of_neg hf (by linarith)
  have : B * (R - 1) / R < 0 := by linarith
  have hR0 : 0 < R := by linarith
  rw [div_neg_iff] at this
  rcases this with ⟨_, h⟩ | ⟨h, _⟩
  · linarith
  · by_contra hB
    push Not at hB
    have : 0 ≤ B * (R - 1) := mul_nonneg hB (by linarith)
    linarith

/-- LS, p. 1137, the example `g − τ = 0`, `g + B_0 − τ_0 = 0`: then
`M_0/p_0 = (R − R_m) f(R_m)/(R − 1) > 0` for `1 < R_m < R`, and
`M_0/p_0 = B/R + M_1/p_0`. -/
theorem doc_obomo_example {g τ τ0 B B0 R Rm f M0 p0 : ℝ} (hRm : 1 < Rm)
    (hRmR : Rm < R) (hf : 0 < f) (hgτ : g - τ = 0) (h0 : g + B0 - τ0 = 0)
    (h22 : g - τ + B * (R - 1) / R = f * (1 - Rm))
    (h23 : M0 / p0 = f - (g + B0 - τ0) + B / R) :
    M0 / p0 = (R - Rm) * f / (R - 1) ∧ 0 < M0 / p0 ∧ M0 / p0 = B / R + f := by
  have hR0 : R ≠ 0 := by linarith
  have hR1 : R - 1 ≠ 0 := by linarith
  have hB : B / R = f * (1 - Rm) / (R - 1) := by
    rw [hgτ, zero_add] at h22
    field_simp at h22 ⊢
    linarith
  have e : M0 / p0 = (R - Rm) * f / (R - 1) := by
    rw [h23, h0, hB]; field_simp; ring
  refine ⟨e, ?_, by rw [h23, h0]; ring⟩
  rw [e]
  exact div_pos (mul_pos (by linarith) hf) (by linarith)

/-- LS, p. 1137: as `R_m → R` (an arbitrarily large open market operation) with `f` continuous
at `R`, `M_0/p_0 = (R − R_m)f(R_m)/(R − 1) → 0`: a hyperinflation at time 0. -/
theorem doc_obomo_limit {R : ℝ} {f : ℝ → ℝ} (hf : ContinuousAt f R) :
    Tendsto (fun Rm => (R - Rm) * f Rm / (R - 1)) (𝓝 R) (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := R)).sub tendsto_id).mul hf.tendsto
  have h2 := h.div_const (R - 1)
  simpa using h2

/-- LS, (27.3.3), p. 1139: with `R > 1`, (27.2.22) rearranges to
`B/R = (τ − g)/(R − 1) + f(R_m)(1 − R_m)/(R − 1)`, and
`(τ − g)/(R − 1) = ∑_{t ≥ 1} R⁻ᵗ(τ − g)`. -/
theorem eq_27_3_3 {g τ B R Rm f : ℝ} (hR : 1 < R)
    (h22 : g - τ + B * (R - 1) / R = f * (1 - Rm)) :
    B / R = (τ - g) / (R - 1) + f * (1 - Rm) / (R - 1) ∧
      (τ - g) / (R - 1) = ∑' t : ℕ, (1 / R) ^ (t + 1) * (τ - g) := by
  have hR0 : R ≠ 0 := by linarith
  have hR1 : R - 1 ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · field_simp at h22 ⊢; linarith
  · simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_mul_right, tsum_geometric_of_lt_one (by positivity)
      ((div_lt_one (by linarith)).2 hR)]
    field_simp

/-- LS, (27.3.4), p. 1139: substituting (27.3.3) into (27.2.23),
`M_0/p_0 + B_0 = (τ_0 − g) + ∑_{t ≥ 1} R⁻ᵗ(τ − g) + ∑_{t ≥ 1} R⁻ᵗ f(R_m)(R − R_m)`: the price
level equates the real value of initial government liabilities to the present value of
surpluses including seigniorage. -/
theorem eq_27_3_4 {g τ τ0 B B0 R Rm f M0 p0 : ℝ} (hR : 1 < R)
    (h22 : g - τ + B * (R - 1) / R = f * (1 - Rm))
    (h23 : M0 / p0 = f - (g + B0 - τ0) + B / R) :
    M0 / p0 + B0 = (τ0 - g) + (τ - g) / (R - 1) + f * (1 + (1 - Rm) / (R - 1)) ∧
      M0 / p0 + B0 = (τ0 - g) + ∑' t : ℕ, (1 / R) ^ (t + 1) * (τ - g) +
        ∑' t : ℕ, (1 / R) ^ (t + 1) * (f * (R - Rm)) := by
  obtain ⟨h3, h3'⟩ := eq_27_3_3 hR h22
  have hR1 : R - 1 ≠ 0 := by linarith
  have e1 : M0 / p0 + B0 = (τ0 - g) + (τ - g) / (R - 1) + f * (1 + (1 - Rm) / (R - 1)) := by
    rw [h23, h3]; field_simp; ring
  refine ⟨e1, ?_⟩
  rw [e1, ← h3']
  have h4 : f * (1 + (1 - Rm) / (R - 1)) = ∑' t : ℕ, (1 / R) ^ (t + 1) * (f * (R - Rm)) := by
    have := (eq_27_3_3 (g := 0) (τ := f * (R - Rm)) (B := f * (R - Rm) * R / (R - 1))
      (Rm := 1) (f := 0) hR (by field_simp; ring)).2
    simp only [sub_zero] at this
    rw [← this]
    field_simp
    ring
  rw [h4]

/-- LS, (27.3.5), p. 1139: real balances are then given by the demand function,
`M_1/p_0 = f(R_m)`, i.e. `M_1 = f(R_m) p_0` is endogenous. -/
theorem eq_27_3_5 {M1 p0 f : ℝ} (hp0 : p0 ≠ 0) : M1 / p0 = f ↔ M1 = f * p0 := by
  rw [div_eq_iff hp0]

/-- LS, §27.3.9, pp. 1139–1140: under the Sims–Woodford assignment the government chooses
`(g, τ, τ_0, R_m)`; then (27.3.3) determines `B` and (27.3.4) determines `p_0` uniquely (when
its right side `W` is positive and `M_0 > 0`). -/
theorem doc_ftpl_unique {M0 B0 W p0 p0' : ℝ} (hM0 : 0 < M0) (h : M0 / p0 + B0 = W)
    (h' : M0 / p0' + B0 = W) (hp0 : p0 ≠ 0) (hp0' : p0' ≠ 0) : p0 = p0' := by
  have : M0 / p0 = M0 / p0' := by linarith
  field_simp at this
  nlinarith

/-- LS, p. 1139: in a stationary equilibrium `R = 1/β`, so with `1 + i = R/R_m`,
`β(1 + i) = 1/R_m`: pegging the nominal rate pegs the inflation rate. -/
theorem doc_peg {β Rm i : ℝ} (hβ : β ≠ 0) (hRm : Rm ≠ 0) (hi : 1 + i = (1 / β) / Rm) :
    β * (1 + i) = 1 / Rm := by
  rw [hi]; field_simp

/-- LS, §27.3.10, p. 1141: if both currencies are valued and bear the same return,
`p_{1t}/p_{1,t+1} = p_{2t}/p_{2,t+1}`, then the exchange rate `e_t = p_{1t}/p_{2t}` is
constant. -/
theorem doc_kw_e_constant {p1 p2 : ℕ → ℝ} (h1 : ∀ t, 0 < p1 t) (h2 : ∀ t, 0 < p2 t)
    (h : ∀ t, p1 t / p1 (t + 1) = p2 t / p2 (t + 1)) : ∀ t, p1 t / p2 t = p1 0 / p2 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    have hh := h n
    have := (h1 n).ne'
    have := (h1 (n + 1)).ne'
    have := (h2 n).ne'
    have := (h2 (n + 1)).ne'
    field_simp at hh ⊢
    linarith

/-- LS, (27.3.7), p. 1141: government `i`'s stationary budget constraint
`g_i = τ_i + B_i/R − B_i + (M_{i,t+1} − M_{it})/p_{it}` reads
`τ_i = g_i − B_i(1 − R)/R − (M_{i,t+1} − M_{it})/p_{it}`. -/
theorem eq_27_3_7 {g τ B R M0 M1 p : ℝ} (hR : R ≠ 0) :
    g = τ + B / R - B + (M1 - M0) / p ↔ τ = g - B * (1 - R) / R - (M1 - M0) / p := by
  constructor <;> intro h
  · rw [h]; field_simp; ring
  · rw [h]; field_simp; ring

/-- LS, (27.3.8), p. 1141, Kareken–Wallace indeterminacy: with `M_{11}, M_{21} > 0` and
`f(R_m) > 0`, every `e > 0` is an equilibrium exchange rate: `p_{10} = (M_{11} + eM_{21})/f`
clears the world money market and `p_{20} = p_{10}/e > 0`; the set of equilibrium exchange
rates is `(0, ∞)`. -/
theorem eq_27_3_8 {M11 M21 f : ℝ} (hM1 : 0 < M11) (hM2 : 0 < M21) (hf : 0 < f) :
    {e : ℝ | 0 < e ∧ ∃ p10, 0 < p10 ∧ 0 < p10 / e ∧ (M11 + e * M21) / p10 = f} = Set.Ioi 0 := by
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
  constructor
  · exact fun h => h.1
  · intro he
    have hp : 0 < (M11 + e * M21) / f := div_pos (by positivity) hf
    refine ⟨he, (M11 + e * M21) / f, hp, div_pos hp he, ?_⟩
    have : M11 + e * M21 ≠ 0 := by positivity
    field_simp

/-- LS, (27.3.9), p. 1142: with a real seigniorage target `x_i = (M_{i,t+1} − M_{it})/p_{it}`,
government `i`'s budget reads `τ_i = g_i − B_i(1 − R)/R − x_i`. -/
theorem eq_27_3_9 {g τ B R M0 M1 p x : ℝ} (hR : R ≠ 0) (hx : (M1 - M0) / p = x) :
    g = τ + B / R - B + (M1 - M0) / p ↔ τ = g - B * (1 - R) / R - x := by
  rw [← hx]; exact eq_27_3_7 hR

/-- LS, (27.3.10)–(27.3.11), p. 1142: with common money growth `M_{t+1} = (1 + ε)M_t`, the
return `R_m = (1 + ε)⁻¹` and world real balances `M_{t+1}/p_{1t} = f(R_m)`, world seigniorage
is `(M_{t+1} − M_t)/p_{1t} = f(R_m)(1 − R_m)`, so the targets satisfy
`x₁ + x₂ = f(R_m)(1 − R_m)`. -/
theorem eq_27_3_10 {ε M0 M1 p f x1 x2 : ℝ} (hε : 1 + ε ≠ 0) (hp : p ≠ 0)
    (hM : M1 = (1 + ε) * M0) (hf : M1 / p = f) (hx : (M1 - M0) / p = x1 + x2) :
    (M1 - M0) / p = f * (1 - (1 + ε)⁻¹) ∧ x1 + x2 = f * (1 - (1 + ε)⁻¹) := by
  have e : (M1 - M0) / p = f * (1 - (1 + ε)⁻¹) := by
    rw [← hf, hM]; field_simp
  exact ⟨e, by rw [← hx, e]⟩

/-- LS, (27.3.12), p. 1142, and the exchange rate: if `εM_{it}/p_{it} = x_i` with
`x₁, x₂ ≠ 0`, then `e = p_{1t}/p_{2t} = M_{1t}x₂/(M_{2t}x₁)`; with `M_{it} = (1 + ε)ᵗM_{i0}`
this is `M_{10}x₂/(M_{20}x₁)`, the same at every date: the exchange rate is determinate. -/
theorem eq_27_3_12 {ε x1 x2 M10 M20 : ℝ} {M1 M2 p1 p2 : ℕ → ℝ} (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0)
    (hp1 : ∀ t, p1 t ≠ 0) (hp2 : ∀ t, p2 t ≠ 0) (hM2 : ∀ t, M2 t ≠ 0)
    (h1 : ∀ t, ε * M1 t / p1 t = x1) (h2 : ∀ t, ε * M2 t / p2 t = x2)
    (hM1g : ∀ t, M1 t = (1 + ε) ^ t * M10) (hM2g : ∀ t, M2 t = (1 + ε) ^ t * M20) (t : ℕ) :
    p1 t / p2 t = M1 t * x2 / (M2 t * x1) ∧ p1 t / p2 t = M10 * x2 / (M20 * x1) := by
  have hε : ε ≠ 0 := by
    rintro rfl
    have := h1 t
    simp at this
    exact hx1 this.symm
  have e1 : p1 t = ε * M1 t / x1 := by
    have := h1 t; have := hp1 t; field_simp at * ; linarith
  have e2 : p2 t = ε * M2 t / x2 := by
    have := h2 t; have := hp2 t; field_simp at * ; linarith
  have key : p1 t / p2 t = M1 t * x2 / (M2 t * x1) := by
    rw [e1, e2]; have := hM2 t; field_simp
  refine ⟨key, ?_⟩
  rw [key, hM1g, hM2g]
  have hpow : (1 + ε) ^ t ≠ 0 := by
    intro h0
    have := hM2 t
    rw [hM2g, h0, zero_mul] at this
    exact this rfl
  field_simp

/-- LS, pp. 1142–1143: with zero seigniorage targets `x₁ = x₂ = 0` and `f(R_m) > 0`, (27.3.10)
forces `R_m = 1`, so `ε = 0`; then (27.3.12) holds at all price levels and every `e > 0`
clears the world money market: the exchange rate is indeterminate. -/
theorem doc_kw_zero_seigniorage {Rm f M11 M21 : ℝ} (hf : 0 < f) (hM1 : 0 < M11) (hM2 : 0 < M21)
    (h10 : (0 : ℝ) + 0 = f * (1 - Rm)) :
    Rm = 1 ∧ (∀ M p : ℝ, (Rm⁻¹ - 1) * M / p = 0) ∧
      ∀ e : ℝ, 0 < e → ∃ p10, 0 < p10 ∧ (M11 + e * M21) / p10 = f := by
  have hRm : Rm = 1 := by
    have : f * (1 - Rm) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  refine ⟨hRm, fun M p => by rw [hRm]; simp, fun e he => ?_⟩
  have h := (eq_27_3_8 hM1 hM2 hf).symm ▸ (Set.mem_Ioi.2 he)
  obtain ⟨_, p10, hp, _, hp'⟩ := h
  exact ⟨p10, hp, hp'⟩

end LS.FiscalMonetaryInflation
