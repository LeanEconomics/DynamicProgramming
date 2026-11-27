/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSNoCommitment.FOC
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The consumption intervals

LS, §22.4.2–§22.4.4, pp. 940–944. The interval `[c̲_s, c̄_s]` of state `s` is defined by
`g⁻¹(c̲_s) = Q_s'(0)` and `g⁻¹(c̄_s) = Q_s'(x̄_s)` (p. 938). The regularity of the frontiers
(strict concavity, differentiability, monotonicity) is assumed as in the book and enters as
explicit hypotheses; the shift identity (22.4.5) is proved for every fixed point of the Bellman
equation in `LSNoCommitment.Bellman` (`eq_22_4_5`).

Proved: the derivative form (22.4.6) of the shift identity (`eq_22_4_6`); (22.4.7)
(`eq_22_4_7`); `x̄_k > x̄_q + u(y_q) − u(y_k)` (`iv_xbar_gt`); (22.4.8) (`eq_22_4_8`); the
**ordering (22.4.4)** of the upper endpoints (`eq_22_4_4_upper`) and of the lower endpoints
(the book leaves this "symmetric argument" to the reader; `eq_22_4_4_lower`); (22.4.9): `y_s ≤ c̄_s`
(`eq_22_4_9_le`), `y_s ≥ c̲_s` (`eq_22_4_9_ge`), `χ_j = x̄_j` and `y_S = c̄_S` at `(S, x̄_S)`
(`eq_22_4_9_top`), and `χ_j = 0` and `y_1 = c̲_1` at `(1, 0)` (`eq_22_4_9_bottom`, again left to
the reader in the book); and §22.4.4: one degenerate interval forces `x̄_j = 0` for all `j`
(`iv_degenerate`).
-/

namespace LS.NoCommitment

open Finset Filter Topology

variable {S : ℕ}

/-- The derivative of a strictly concave function is strictly decreasing (used in (22.4.8)). -/
theorem iv_deriv_lt {Q : ℝ → ℝ} {D : Set ℝ} (hQ : StrictConcaveOn ℝ D Q) {x y a b : ℝ}
    (hx : x ∈ D) (hy : y ∈ D) (hxy : x < y) (ha : HasDerivAt Q a x) (hb : HasDerivAt Q b y) :
    b < a :=
  (hQ.lt_slope_of_hasDerivAt hx hy hxy hb).trans (hQ.slope_lt_of_hasDerivAt hx hy hxy ha)

/-- LS, (22.4.6), p. 941: differentiating the shift identity (22.4.5),
`Q_k'(x + u(y_q) − u(y_k)) = Q_q'(x)`. -/
theorem eq_22_4_6 {Qk Qq : ℝ → ℝ} {d e x₀ a b : ℝ}
    (hshift : ∀ᶠ x in 𝓝 x₀, Qk (x + d) = Qq x + e) (ha : HasDerivAt Qk a (x₀ + d))
    (hb : HasDerivAt Qq b x₀) : a = b := by
  have h1 : HasDerivAt (fun x => Qk (x + d)) a x₀ := by
    have := ha.comp x₀ ((hasDerivAt_id x₀).add_const d)
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun x => Qk (x + d)) b x₀ :=
    ((hasDerivAt_add_const_iff e).mpr hb).congr_of_eventuallyEq hshift
  exact h1.unique h2

/-- LS, (22.4.7), p. 941: at `x = x̄_q`, `Q_k(x̄_q + u(y_q) − u(y_k)) = u(1 − y_q) − u(1 − y_k) > 0`
when `y_k > y_q` and `u` is strictly increasing. -/
theorem eq_22_4_7 {u Qk Qq : ℝ → ℝ} {yk yq xq : ℝ}
    (hshift : Qk (xq + u yq - u yk) = Qq xq + u (1 - yq) - u (1 - yk)) (hQq : Qq xq = 0)
    (hu : StrictMonoOn u (Set.Icc 0 1)) (hyk : yk ∈ Set.Icc (0 : ℝ) 1)
    (hyq : yq ∈ Set.Icc (0 : ℝ) 1) (hkq : yq < yk) :
    Qk (xq + u yq - u yk) = u (1 - yq) - u (1 - yk) ∧ 0 < Qk (xq + u yq - u yk) := by
  have h := hu ⟨by linarith [hyk.2], by linarith [hyk.1]⟩
    ⟨by linarith [hyq.2], by linarith [hyq.1]⟩ (show 1 - yk < 1 - yq by linarith)
  rw [hshift, hQq, zero_add]
  exact ⟨rfl, by linarith⟩

/-- LS, p. 941: since `Q_k` is decreasing with `Q_k(x̄_k) = 0` and
`Q_k(x̄_q + u(y_q) − u(y_k)) > 0`, `x̄_k > x̄_q + u(y_q) − u(y_k)`. -/
theorem iv_xbar_gt {Qk : ℝ → ℝ} {D : Set ℝ} (hQ : AntitoneOn Qk D) {xk z : ℝ} (hxk : xk ∈ D)
    (hz : z ∈ D) (hQxk : Qk xk = 0) (hpos : 0 < Qk z) : z < xk := by
  by_contra h
  have := hQ hxk hz (not_lt.mp h)
  linarith

/-- LS, (22.4.8), p. 942: by strict concavity, `Q_k'(x̄_k) < Q_k'(x̄_q + u(y_q) − u(y_k))`. -/
theorem eq_22_4_8 {Qk : ℝ → ℝ} {D : Set ℝ} (hQ : StrictConcaveOn ℝ D Qk) {xk z a b : ℝ}
    (hz : z ∈ D) (hxk : xk ∈ D) (hzx : z < xk) (ha : HasDerivAt Qk a z)
    (hb : HasDerivAt Qk b xk) : b < a :=
  iv_deriv_lt hQ hz hxk hzx ha hb

/-- LS, (22.4.4), p. 940, upper endpoints: if `y_k > y_q` then `c̄_k > c̄_q`. Hypotheses: the
shift identity near `x̄_q`, `Q_q(x̄_q) = Q_k(x̄_k) = 0`, `Q_k` decreasing and strictly concave on a
set containing `x̄_q + u(y_q) − u(y_k)` and `x̄_k`, the derivatives, the definitions
`g⁻¹(c̄_s) = Q_s'(x̄_s)`, and `u'` positive and strictly decreasing on `(0, 1)`. -/
theorem eq_22_4_4_upper {u du Qk Qq : ℝ → ℝ} {D : Set ℝ} {yk yq xk xq ak aq bk ck cq : ℝ}
    (hu : StrictMonoOn u (Set.Icc 0 1)) (hyk : yk ∈ Set.Icc (0 : ℝ) 1)
    (hyq : yq ∈ Set.Icc (0 : ℝ) 1) (hkq : yq < yk)
    (hshift : ∀ᶠ x in 𝓝 xq, Qk (x + (u yq - u yk)) = Qq x + (u (1 - yq) - u (1 - yk)))
    (hQq : Qq xq = 0) (hQk : Qk xk = 0) (hanti : AntitoneOn Qk D)
    (hconc : StrictConcaveOn ℝ D Qk) (hzD : xq + (u yq - u yk) ∈ D) (hxkD : xk ∈ D)
    (hdz : HasDerivAt Qk bk (xq + (u yq - u yk))) (hdk : HasDerivAt Qk ak xk)
    (hdq : HasDerivAt Qq aq xq) (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hduanti : StrictAntiOn du (Set.Ioo 0 1)) (hck : ck ∈ Set.Ioo (0 : ℝ) 1)
    (hcq : cq ∈ Set.Ioo (0 : ℝ) 1) (hgk : ginv du ck = ak) (hgq : ginv du cq = aq) :
    cq < ck := by
  have h7 := eq_22_4_7 (u := u) (Qk := Qk) (Qq := Qq) (xq := xq)
    (by have := hshift.self_of_nhds; rw [← add_sub_assoc] at this; rw [this]; ring) hQq hu hyk hyq
    hkq
  have hlt := iv_xbar_gt hanti hxkD hzD hQk (by rw [← add_sub_assoc]; exact h7.2)
  have h8 := eq_22_4_8 hconc hzD hxkD hlt hdz hdk
  have h6 := eq_22_4_6 hshift hdz hdq
  have hg := foc_ginv_strictAnti hpos hduanti
  by_contra hcon
  rcases (not_lt.mp hcon).lt_or_eq with h | h
  · have := hg hck hcq h
    linarith
  · subst h; linarith

/-- LS, (22.4.4), p. 940, lower endpoints ("a symmetric argument", p. 942): if `y_k > y_q` then
`c̲_k > c̲_q`. Swapping `k` and `q` in (22.4.5) and differentiating at `x = 0` gives
`Q_q'(u(y_k) − u(y_q)) = Q_k'(0)`; strict concavity of `Q_q` gives
`Q_q'(u(y_k) − u(y_q)) < Q_q'(0)`. -/
theorem eq_22_4_4_lower {u du Qk Qq : ℝ → ℝ} {D : Set ℝ} {yk yq aq ak bq ck cq : ℝ}
    (hu : StrictMonoOn u (Set.Icc 0 1)) (hyk : yk ∈ Set.Icc (0 : ℝ) 1)
    (hyq : yq ∈ Set.Icc (0 : ℝ) 1) (hkq : yq < yk)
    (hshift : ∀ᶠ x in 𝓝 0, Qq (x + (u yk - u yq)) = Qk x + (u (1 - yk) - u (1 - yq)))
    (hconc : StrictConcaveOn ℝ D Qq) (h0D : (0 : ℝ) ∈ D) (hdD : u yk - u yq ∈ D)
    (hdq0 : HasDerivAt Qq aq 0) (hdqd : HasDerivAt Qq bq (0 + (u yk - u yq)))
    (hdk0 : HasDerivAt Qk ak 0) (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hduanti : StrictAntiOn du (Set.Ioo 0 1)) (hck : ck ∈ Set.Ioo (0 : ℝ) 1)
    (hcq : cq ∈ Set.Ioo (0 : ℝ) 1) (hgk : ginv du ck = ak) (hgq : ginv du cq = aq) :
    cq < ck := by
  have hd : 0 < u yk - u yq := sub_pos.mpr (hu hyq hyk hkq)
  have h6 := eq_22_4_6 hshift hdqd hdk0
  rw [zero_add] at hdqd
  have h8 := iv_deriv_lt hconc h0D hdD hd hdq0 hdqd
  have hg := foc_ginv_strictAnti hpos hduanti
  by_contra hcon
  rcases (not_lt.mp hcon).lt_or_eq with h | h
  · have := hg hck hcq h
    linarith
  · subst h; linarith

/-- LS, (22.4.9)–(22.4.10), p. 942: at `x = x̄_s`,
`u(1 − c̄_s) − u(1 − y_s) + β Σ_j Π_j Q_j(χ_j) = 0`
with `Q_j(χ_j) ≥ 0`, so `u(1 − c̄_s) ≤ u(1 − y_s)` and `y_s ≤ c̄_s`. -/
theorem eq_22_4_9_le {u : ℝ → ℝ} {β : ℝ} (hβ : 0 ≤ β) {p qv : Fin S → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hq : ∀ j, 0 ≤ qv j) (hu : StrictMonoOn u (Set.Icc 0 1)) {ys cs : ℝ}
    (hys : ys ∈ Set.Icc (0 : ℝ) 1) (hcs : cs ∈ Set.Icc (0 : ℝ) 1)
    (h10 : u (1 - cs) - u (1 - ys) + β * ∑ j, p j * qv j = 0) : ys ≤ cs := by
  have hs : 0 ≤ β * ∑ j, p j * qv j :=
    mul_nonneg hβ (sum_nonneg fun j _ => mul_nonneg (hp j) (hq j))
  have hle : u (1 - cs) ≤ u (1 - ys) := by linarith
  have := (hu.le_iff_le ⟨by linarith [hcs.2], by linarith [hcs.1]⟩
    ⟨by linarith [hys.2], by linarith [hys.1]⟩).mp hle
  linarith

/-- LS, (22.4.9), p. 943 ("a symmetric argument"): at `x = 0` promise keeping binds,
`u(c̲_s) − u(y_s) + β Σ_j Π_j χ_j = 0` with `χ_j ≥ 0`, so `c̲_s ≤ y_s`. -/
theorem eq_22_4_9_ge {u : ℝ → ℝ} {β : ℝ} (hβ : 0 ≤ β) {p χ : Fin S → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hχ : ∀ j, 0 ≤ χ j) (hu : StrictMonoOn u (Set.Icc 0 1)) {ys cs : ℝ}
    (hys : ys ∈ Set.Icc (0 : ℝ) 1) (hcs : cs ∈ Set.Icc (0 : ℝ) 1)
    (h0 : u cs - u ys + β * ∑ j, p j * χ j = 0) : cs ≤ ys := by
  have hs : 0 ≤ β * ∑ j, p j * χ j := mul_nonneg hβ (sum_nonneg fun j _ => mul_nonneg (hp j) (hχ j))
  exact (hu.le_iff_le hcs hys).mp (by linarith)

/-- LS, (22.4.9), pp. 942–943: in the top state `S` at `x = x̄_S`, the first-order conditions
(22.3.5b), complementary slackness, `Q_S'(x̄_S) < Q_j'(x̄_j)` for `j < S` (from (22.4.8)) and the
strict monotonicity of `Q_j` and `Q_j'` on `[0, x̄_j]` force `χ_j = x̄_j` for every `j`; then
(22.4.10)
gives `u(1 − c̄_S) = u(1 − y_S)`, i.e. `y_S = c̄_S`. -/
theorem eq_22_4_9_top {u : ℝ → ℝ} {β : ℝ} {p : Fin S → ℝ} {Q dQ : Fin S → ℝ → ℝ}
    {xbar χ lam th : Fin S → ℝ} {top : Fin S} {ys cs : ℝ} (hl : ∀ j, 0 ≤ lam j)
    (hχ : ∀ j, χ j ∈ Set.Icc 0 (xbar j)) (hQ : ∀ j, StrictAntiOn (Q j) (Set.Icc 0 (xbar j)))
    (hQx : ∀ j, Q j (xbar j) = 0) (hdQ : ∀ j, StrictAntiOn (dQ j) (Set.Icc 0 (xbar j)))
    (hlt : ∀ j, j ≠ top → dQ top (xbar top) < dQ j (xbar j))
    (h5b : ∀ j, dQ top (xbar top) = (1 + th j) * dQ j (χ j) + lam j)
    (hcst : ∀ j, th j * Q j (χ j) = 0) (hu : StrictMonoOn u (Set.Icc 0 1))
    (hys : ys ∈ Set.Icc (0 : ℝ) 1) (hcs : cs ∈ Set.Icc (0 : ℝ) 1)
    (h10 : u (1 - cs) - u (1 - ys) + β * ∑ j, p j * Q j (χ j) = 0) :
    (∀ j, χ j = xbar j) ∧ cs = ys := by
  have hx0 : ∀ j, 0 ≤ xbar j := fun j => (hχ j).1.trans (hχ j).2
  have hmem : ∀ j, xbar j ∈ Set.Icc 0 (xbar j) := fun j => ⟨hx0 j, le_rfl⟩
  have hQeq : ∀ j, Q j (χ j) = 0 → χ j = xbar j := by
    intro j h
    by_contra hne
    have := hQ j (hχ j) (hmem j) (lt_of_le_of_ne (hχ j).2 hne)
    linarith [hQx j]
  have hall : ∀ j, χ j = xbar j := by
    intro j
    by_cases hj : j = top
    · subst hj
      by_contra hne
      have hlt' : χ j < xbar j := lt_of_le_of_ne (hχ j).2 hne
      have hQp : 0 < Q j (χ j) := by
        have := hQ j (hχ j) (hmem j) hlt'
        linarith [hQx j]
      have ht0 : th j = 0 := by
        rcases mul_eq_zero.mp (hcst j) with h | h
        · exact h
        · linarith
      have hd := hdQ j (hχ j) (hmem j) hlt'
      have := h5b j
      rw [ht0] at this
      linarith [hl j]
    · by_contra hne
      have hlt' : χ j < xbar j := lt_of_le_of_ne (hχ j).2 hne
      have hQp : 0 < Q j (χ j) := by
        have := hQ j (hχ j) (hmem j) hlt'
        linarith [hQx j]
      have ht0 : th j = 0 := by
        rcases mul_eq_zero.mp (hcst j) with h | h
        · exact h
        · linarith
      have hd := hdQ j (hχ j) (hmem j) hlt'
      have := h5b j
      rw [ht0] at this
      linarith [hl j, hlt j hj]
  refine ⟨hall, ?_⟩
  have hz : ∑ j, p j * Q j (χ j) = 0 := sum_eq_zero fun j _ => by rw [hall j, hQx j, mul_zero]
  rw [hz, mul_zero, add_zero, sub_eq_zero] at h10
  have := hu.injOn ⟨by linarith [hcs.2], by linarith [hcs.1]⟩
    ⟨by linarith [hys.2], by linarith [hys.1]⟩ h10
  linarith

/-- LS, (22.4.9), p. 943 ("a symmetric argument"): in the bottom state `1` at `x = 0`, the
first-order conditions (22.3.5b) with `Q_j' ≤ 0`, complementary slackness `λ_j χ_j = 0`, and
`Q_j'(0) < Q_1'(0)` for `j > 1` force `χ_j = 0` for every `j`; binding promise keeping then gives
`u(c̲_1) = u(y_1)`, i.e. `y_1 = c̲_1`. -/
theorem eq_22_4_9_bottom {u : ℝ → ℝ} {β : ℝ} {p : Fin S → ℝ} {dQ : Fin S → ℝ → ℝ}
    {xbar χ lam th : Fin S → ℝ} {bot : Fin S} {ys cs : ℝ} (ht : ∀ j, 0 ≤ th j)
    (hχ : ∀ j, χ j ∈ Set.Icc 0 (xbar j)) (hdQ : ∀ j, StrictAntiOn (dQ j) (Set.Icc 0 (xbar j)))
    (hneg : ∀ j, dQ j (χ j) ≤ 0) (hgt : ∀ j, j ≠ bot → dQ j 0 < dQ bot 0)
    (h5b : ∀ j, dQ bot 0 = (1 + th j) * dQ j (χ j) + lam j) (hcsl : ∀ j, lam j * χ j = 0)
    (hu : StrictMonoOn u (Set.Icc 0 1)) (hys : ys ∈ Set.Icc (0 : ℝ) 1)
    (hcs : cs ∈ Set.Icc (0 : ℝ) 1) (hpk : u cs - u ys + β * ∑ j, p j * χ j = 0) :
    (∀ j, χ j = 0) ∧ cs = ys := by
  have hmem : ∀ j, (0 : ℝ) ∈ Set.Icc 0 (xbar j) := fun j => ⟨le_rfl, (hχ j).1.trans (hχ j).2⟩
  have hall : ∀ j, χ j = 0 := by
    intro j
    by_contra hne
    have hpos : 0 < χ j := lt_of_le_of_ne (hχ j).1 (Ne.symm hne)
    have hl0 : lam j = 0 := by
      rcases mul_eq_zero.mp (hcsl j) with h | h
      · exact h
      · linarith
    have hd := hdQ j (hmem j) (hχ j) hpos
    have h1 := h5b j
    rw [hl0, add_zero] at h1
    have h2 : (1 + th j) * dQ j (χ j) ≤ dQ j (χ j) := by nlinarith [ht j, hneg j]
    by_cases hj : j = bot
    · subst hj; linarith
    · linarith [hgt j hj]
  refine ⟨hall, ?_⟩
  have hz : ∑ j, p j * χ j = 0 := sum_eq_zero fun j _ => by rw [hall j, mul_zero]
  rw [hz, mul_zero, add_zero, sub_eq_zero] at hpk
  exact hu.injOn hcs hys hpk

/-- LS, §22.4.4, pp. 943–944: if the interval of `y_k` is degenerate (`c = y_k`, `χ_k ∈ {0}`), then
`0 = β Σ_j Π_j χ_j` forces `χ_j = 0`, and `0 = Q_k(0) = β Σ_j Π_j Q_j(χ_j)` forces `Q_j(χ_j) = 0`,
i.e. `χ_j = x̄_j`; hence `x̄_j = 0` for all `j`: autarky is the only sustainable allocation. -/
theorem iv_degenerate {β : ℝ} (hβ : 0 < β) {p : Fin S → ℝ} (hp : ∀ j, 0 < p j)
    {Q : Fin S → ℝ → ℝ} {xbar χ : Fin S → ℝ} (hχ : ∀ j, χ j ∈ Set.Icc 0 (xbar j))
    (hQ : ∀ j, StrictAntiOn (Q j) (Set.Icc 0 (xbar j))) (hQx : ∀ j, Q j (xbar j) = 0)
    (h1 : β * ∑ j, p j * χ j = 0) (h2 : β * ∑ j, p j * Q j (χ j) = 0) : ∀ j, xbar j = 0 := by
  intro j
  have hQ0 : ∀ j, 0 ≤ Q j (χ j) := fun j => by
    rw [← hQx j]
    exact (hQ j).antitoneOn (hχ j) ⟨(hχ j).1.trans (hχ j).2, le_rfl⟩ (hχ j).2
  have hs1 := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hp j).le (hχ j).1).mp
    ((mul_eq_zero.mp h1).resolve_left hβ.ne') j (mem_univ j)
  have hs2 := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hp j).le (hQ0 j)).mp
    ((mul_eq_zero.mp h2).resolve_left hβ.ne') j (mem_univ j)
  have hχ0 : χ j = 0 := (mul_eq_zero.mp hs1).resolve_left (hp j).ne'
  have hQ0' : Q j (χ j) = 0 := (mul_eq_zero.mp hs2).resolve_left (hp j).ne'
  by_contra hne
  have hlt : χ j < xbar j := by
    rw [hχ0]
    exact lt_of_le_of_ne ((hχ j).1.trans (hχ j).2) (Ne.symm hne)
  have := hQ j (hχ j) ⟨(hχ j).1.trans (hχ j).2, le_rfl⟩ hlt
  linarith [hQx j]

end LS.NoCommitment
