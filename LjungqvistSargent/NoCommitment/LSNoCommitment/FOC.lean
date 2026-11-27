/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSNoCommitment.Bellman
import LSNoCommitment.PathValue

/-!
# First-order conditions and the interval rule

LS, §22.3, pp. 937–938, and §22.4.1, pp. 938–940. With multipliers `μ`, `βΠ_jλ_j`, `βΠ_jθ_j` on
(22.3.1b,c,d), the first-order conditions are (22.3.3a,b) and the envelope condition is (22.3.4).
Write `g⁻¹(c) = −u'(1 − c)/u'(c)` (`ginv`), the inverse of the map `g` of (22.4.1).

Proved: (22.3.5a,b) (`eq_22_3_5a`, `eq_22_3_5b`) and (22.4.2) (`eq_22_4_2`); `g⁻¹` is strictly
decreasing and negative when `u'` is positive and strictly decreasing (`foc_ginv_strictAnti`,
`foc_ginv_neg`); the three regions of p. 939 (`foc_region_1`, `foc_region_2`, `foc_region_3`);
the **interval rule (22.4.3)** `c_j = max(c̲_j, min(c, c̄_j))` from the first-order and
complementary-slackness conditions (`eq_22_4_3_foc`); and the sufficiency of these conditions
for (22.3.1) when `u` and the `Q_j` are concave, stated with supergradient inequalities
(`foc_sufficiency`).
-/

namespace LS.NoCommitment

open Finset

variable {S : ℕ}

/-- `g⁻¹(c) = −u'(1 − c)/u'(c)`, the slope of the frontier at which `c` is optimal (22.3.5a). -/
noncomputable def ginv (du : ℝ → ℝ) (c : ℝ) : ℝ := -du (1 - c) / du c

/-- LS, (22.3.5a), p. 938: from (22.3.3a) `−u'(1 − c) + μ u'(c) = 0` and the envelope condition
(22.3.4) `Q_s'(x) = −μ`, `Q_s'(x) = −u'(1 − c)/u'(c)`. -/
theorem eq_22_3_5a {du1 duc μ dQs : ℝ} (h3a : -du1 + μ * duc = 0) (h4 : dQs = -μ)
    (hduc : duc ≠ 0) : dQs = -du1 / duc := by
  rw [h4, eq_div_iff hduc]
  linarith

/-- LS, (22.3.5b), p. 938: from (22.3.3b) and (22.3.4), `Q_s'(x) = (1 + θ_j) Q_j'(χ_j) + λ_j`. -/
theorem eq_22_3_5b {β pj dQj μ lj tj dQs : ℝ}
    (h3b : β * pj * dQj + μ * β * pj + β * pj * lj + β * pj * tj * dQj = 0) (h4 : dQs = -μ)
    (hβp : β * pj ≠ 0) : dQs = (1 + tj) * dQj + lj := by
  rw [h4]
  have : β * pj * (dQj + μ + lj + tj * dQj) = 0 := by linarith
  have h := (mul_eq_zero.mp this).resolve_left hβp
  linarith

/-- LS, (22.4.2), p. 938: `g⁻¹(c) = (1 + θ_j) g⁻¹(c_j) + λ_j`, from (22.3.5a) in the current state
and (22.3.5b), where `c_j` is next period's consumption in state `j`. -/
theorem eq_22_4_2 {du : ℝ → ℝ} {c cj dQs dQj lj tj : ℝ} (hc : dQs = ginv du c)
    (hcj : dQj = ginv du cj) (h5b : dQs = (1 + tj) * dQj + lj) :
    ginv du c = (1 + tj) * ginv du cj + lj := by
  rw [← hc, ← hcj, h5b]

/-- LS, p. 938: `g⁻¹` is strictly decreasing on `(0, 1)` when `u'` is positive and strictly
decreasing there (strictly concave `u`). -/
theorem foc_ginv_strictAnti {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hanti : StrictAntiOn du (Set.Ioo 0 1)) : StrictAntiOn (ginv du) (Set.Ioo 0 1) := by
  intro c hc c' hc' hcc
  have m1 : 1 - c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have m2 : 1 - c' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc'.2], by linarith [hc'.1]⟩
  have h1 : du (1 - c) < du (1 - c') := hanti m2 m1 (by linarith)
  have h2 : du c' < du c := hanti hc hc' hcc
  have p1 := hpos c hc
  have p2 := hpos c' hc'
  have p3 := hpos _ m1
  unfold ginv
  rw [neg_div, neg_div, neg_lt_neg_iff, div_lt_div_iff₀ p1 p2]
  nlinarith

/-- LS, p. 940: `g⁻¹(c) < 0` on `(0, 1)` ("`g⁻¹(·)` is a negative number"). -/
theorem foc_ginv_neg {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x) {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) : ginv du c < 0 := by
  have m1 : 1 - c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  unfold ginv
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (hpos _ m1)) (hpos c hc)

/-- LS, p. 939, region 1: with no binding participation constraint (`λ_j = θ_j = 0`), `c = c_j`
(full insurance). -/
theorem foc_region_1 {du : ℝ → ℝ} (hg : StrictAntiOn (ginv du) (Set.Ioo 0 1)) {c cj : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcj : cj ∈ Set.Ioo (0 : ℝ) 1)
    (h : ginv du c = (1 + 0) * ginv du cj + 0) : c = cj := by
  have h' : ginv du c = ginv du cj := by rw [h]; ring
  exact hg.injOn hc hcj h'

/-- LS, p. 939, region 2: if type 1's participation constraint binds (`λ_j > 0`, `θ_j = 0`) then
`c < c_j`. -/
theorem foc_region_2 {du : ℝ → ℝ} (hg : StrictAntiOn (ginv du) (Set.Ioo 0 1)) {c cj lj : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcj : cj ∈ Set.Ioo (0 : ℝ) 1) (hl : 0 < lj)
    (h : ginv du c = (1 + 0) * ginv du cj + lj) : c < cj := by
  by_contra hcon
  rcases (not_lt.mp hcon).lt_or_eq with h1 | h1
  · have := hg hcj hc h1
    linarith
  · subst h1; linarith

/-- LS, p. 939–940, region 3: if type 2's participation constraint binds (`θ_j > 0`, `λ_j = 0`)
then `c > c_j`, because `g⁻¹ < 0`. -/
theorem foc_region_3 {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hg : StrictAntiOn (ginv du) (Set.Ioo 0 1)) {c cj tj : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcj : cj ∈ Set.Ioo (0 : ℝ) 1) (ht : 0 < tj)
    (h : ginv du c = (1 + tj) * ginv du cj + 0) : cj < c := by
  have hn := foc_ginv_neg hpos hcj
  have hlt : ginv du c < ginv du cj := by nlinarith
  by_contra hcon
  rcases (not_lt.mp hcon).lt_or_eq with h1 | h1
  · have := hg hc hcj h1
    linarith
  · subst h1; linarith

/-- LS, (22.4.3), p. 940: given the first-order condition (22.4.2), at most one binding
participation constraint, and complementary slackness (`λ_j > 0` gives `χ_j = 0`, i.e.
`c_j = c̲_j`; `θ_j > 0` gives `Q_j(χ_j) = 0`, i.e. `c_j = c̄_j`), next period's consumption follows
the interval rule `c_j = max(c̲_j, min(c, c̄_j))`. -/
theorem eq_22_4_3_foc {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hanti : StrictAntiOn du (Set.Ioo 0 1)) {lo hi c cj lj tj : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hcj : cj ∈ Set.Ioo (0 : ℝ) 1) (hint : cj ∈ Set.Icc lo hi)
    (hl : 0 ≤ lj) (ht : 0 ≤ tj) (hone : lj = 0 ∨ tj = 0) (hlb : 0 < lj → cj = lo)
    (htb : 0 < tj → cj = hi) (h42 : ginv du c = (1 + tj) * ginv du cj + lj) :
    cj = max lo (min c hi) := by
  have hg := foc_ginv_strictAnti hpos hanti
  rcases hl.lt_or_eq with hl' | hl'
  · have ht0 : tj = 0 := hone.resolve_left hl'.ne'
    rw [ht0] at h42
    have h1 := foc_region_2 hg hc hcj hl' h42
    have h2 := hlb hl'
    rw [min_eq_left (by linarith [hint.2]), max_eq_left (by linarith)]
    exact h2
  rcases ht.lt_or_eq with ht' | ht'
  · rw [← hl'] at h42
    have h1 := foc_region_3 hpos hg hc hcj ht' h42
    have h2 := htb ht'
    rw [min_eq_right (by linarith), max_eq_right (by linarith [hint.1])]
    exact h2
  · rw [← hl', ← ht'] at h42
    have h1 := foc_region_1 hg hc hcj h42
    subst h1
    rw [min_eq_left hint.2, max_eq_right hint.1]

/-- LS, (22.3.3)–(22.3.5), pp. 937–938, sufficiency: if `(c, χ)` satisfies the constraints of
(22.3.1), the first-order conditions (22.3.3a,b) with nonnegative multipliers, complementary
slackness, and the supergradient inequalities of the concave functions `u(1 − ·)`, `u` and `Q_j`
at the candidate, then `(c, χ)` attains the maximum in (22.3.1). -/
theorem foc_sufficiency {u : ℝ → ℝ} {β : ℝ} {p y : Fin S → ℝ} {Q : Fin S → ℝ → ℝ}
    {dQ lam th χ : Fin S → ℝ} {s : Fin S} {x c μ du1 duc : ℝ} (hβ : 0 ≤ β)
    (hp : ∀ j, 0 ≤ p j) (hμ : 0 ≤ μ) (hl : ∀ j, 0 ≤ lam j) (ht : ∀ j, 0 ≤ th j)
    (h3a : -du1 + μ * duc = 0)
    (h3b : ∀ j, β * p j * dQ j + μ * β * p j + β * p j * lam j + β * p j * th j * dQ j = 0)
    (hcsμ : μ * (u c - u (y s) + β * ∑ j, p j * χ j - x) = 0)
    (hcsl : ∀ j, lam j * χ j = 0) (hcst : ∀ j, th j * Q j (χ j) = 0)
    (hsg1 : ∀ c', u (1 - c') ≤ u (1 - c) - du1 * (c' - c))
    (hsg2 : ∀ c', u c' ≤ u c + duc * (c' - c))
    (hsgQ : ∀ j z, Q j z ≤ Q j (χ j) + dQ j * (z - χ j)) {c' : ℝ} {χ' : Fin S → ℝ}
    (h' : twFeas u β p y Q s x c' χ') :
    twObj u β p y Q s c' χ' ≤ twObj u β p y Q s c χ := by
  obtain ⟨hpk, hχ0, hQ0, -⟩ := h'
  have hj : ∀ j, β * (p j * Q j (χ' j)) + β * (p j * (lam j * χ' j)) +
      β * (p j * (th j * Q j (χ' j))) + μ * β * (p j * χ' j) ≤
      β * (p j * Q j (χ j)) + β * (p j * (lam j * χ j)) + β * (p j * (th j * Q j (χ j))) +
        μ * β * (p j * χ j) := by
    intro j
    have hk : 0 ≤ β * p j * (1 + th j) := mul_nonneg (mul_nonneg hβ (hp j)) (by linarith [ht j])
    have h1 := mul_le_mul_of_nonneg_left (hsgQ j (χ' j)) hk
    have h3 : (β * p j * dQ j + μ * β * p j + β * p j * lam j + β * p j * th j * dQ j) *
        (χ' j - χ j) = 0 := by rw [h3b j, zero_mul]
    linarith
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => hj j
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have hz1 : ∑ j, p j * (lam j * χ j) = 0 := sum_eq_zero fun j _ => by rw [hcsl j, mul_zero]
  have hz2 : ∑ j, p j * (th j * Q j (χ j)) = 0 := sum_eq_zero fun j _ => by rw [hcst j, mul_zero]
  have hn1 : 0 ≤ ∑ j, p j * (lam j * χ' j) :=
    sum_nonneg fun j _ => mul_nonneg (hp j) (mul_nonneg (hl j) (hχ0 j))
  have hn2 : 0 ≤ ∑ j, p j * (th j * Q j (χ' j)) :=
    sum_nonneg fun j _ => mul_nonneg (hp j) (mul_nonneg (ht j) (hQ0 j))
  have hc1 := hsg1 c'
  have hc2 := mul_le_mul_of_nonneg_left (hsg2 c') hμ
  have hpk' := mul_le_mul_of_nonneg_left hpk hμ
  have ha : (-du1 + μ * duc) * (c' - c) = 0 := by rw [h3a, zero_mul]
  have hb1 := mul_nonneg hβ hn1
  have hb2 := mul_nonneg hβ hn2
  have hz1' : β * ∑ j, p j * (lam j * χ j) = 0 := by rw [hz1, mul_zero]
  have hz2' : β * ∑ j, p j * (th j * Q j (χ j)) = 0 := by rw [hz2, mul_zero]
  unfold twObj
  linarith

end LS.NoCommitment
