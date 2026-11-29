/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRicardianEquivalence.NaturalLimit
import EulerTransversality.GrowthModel
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Preferences: the period utility function and lifetime utility

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §10.2, p. 380.

The household orders consumption streams by `∑ βᵗ u(c_t)` (10.2.1), with `u` strictly increasing,
strictly concave and differentiable, and the Inada condition `lim_{c↓0} u'(c) = +∞`. The book also
assumes `u` twice differentiable; nothing here needs the second derivative. The structure
`Utility` records these assumptions on `[0, ∞)`, with derivative `du` on `(0, ∞)`; `sqrtUtility`
(`u = √·`) is an instance. We prove:

* tangent-line inequalities (weak and strict), `u' > 0`, and `u'` strictly decreasing;
* summability of `βᵗ u(c_t)` whenever `c ≥ 0` has summable discounted value, so lifetime utility is
  a genuine sum on every budget set of the chapter;
* the effect on lifetime utility of changing consumption at one date;
* optimality of a constant consumption stream `κ > 0` among all streams with present value at most
  `κ/(1 − β)`, uniquely (the argument behind Examples 1, 4 and 5).

The tangent inequality is `DPExtensions.EulerTransversality.concave_tangent`.
-/

open Filter Topology

namespace LS.RicardianEquivalence

/-- LS, p. 380: a period utility function, strictly increasing and strictly concave on
`[0, ∞)`, differentiable on `(0, ∞)` with derivative `du`, satisfying the Inada condition
`lim_{c↓0} u'(c) = +∞`. -/
structure Utility where
  /-- The period utility function. -/
  u : ℝ → ℝ
  /-- Its derivative on `(0, ∞)`. -/
  du : ℝ → ℝ
  strictMono : StrictMonoOn u (Set.Ici 0)
  strictConcave : StrictConcaveOn ℝ (Set.Ici 0) u
  hasDeriv : ∀ c, 0 < c → HasDerivAt u (du c) c
  inada : Tendsto du (𝓝[>] 0) atTop

/-- The square-root utility `u(c) = √c` satisfies all of the chapter's assumptions. -/
noncomputable def sqrtUtility : Utility where
  u := fun c => √c
  du := fun c => 1 / (2 * √c)
  strictMono := fun _ ha _ _ hab => Real.sqrt_lt_sqrt ha hab
  strictConcave := Real.strictConcaveOn_sqrt
  hasDeriv := fun _ hc => Real.hasDerivAt_sqrt hc.ne'
  inada := by
    have h : Tendsto (fun c : ℝ => 2 * √c) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun c hc => ?_⟩
      · have := ((Real.continuous_sqrt.tendsto 0).const_mul 2).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using this
      · have : 0 < √c := Real.sqrt_pos.2 hc
        simp only [Set.mem_Ioi]
        positivity
    exact h.inv_tendsto_nhdsGT_zero.congr fun c => by simp only [Pi.inv_apply, one_div]

namespace Utility

variable (U : Utility)

/-- The tangent-line inequality `u(c') ≤ u(c) + u'(c)(c' − c)` for `c > 0`, `c' ≥ 0`. -/
theorem tangent {c c' : ℝ} (hc : 0 < c) (hc' : 0 ≤ c') : U.u c' ≤ U.u c + U.du c * (c' - c) :=
  DPExtensions.EulerTransversality.concave_tangent U.strictConcave.concaveOn
    (Set.mem_Ici.2 hc.le) (Set.mem_Ici.2 hc') (U.hasDeriv c hc)

/-- The strict tangent-line inequality for `c' ≠ c`. -/
theorem tangent_strict {c c' : ℝ} (hc : 0 < c) (hc' : 0 ≤ c') (hne : c' ≠ c) :
    U.u c' < U.u c + U.du c * (c' - c) := by
  have hm := U.strictConcave.2 (Set.mem_Ici.2 hc.le) (Set.mem_Ici.2 hc') hne.symm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hm
  have ht := U.tangent hc (by positivity : 0 ≤ 1 / 2 * c + 1 / 2 * c')
  nlinarith

/-- Marginal utility is positive. -/
theorem du_pos {c : ℝ} (hc : 0 < c) : 0 < U.du c := by
  have h1 := U.tangent hc (by linarith : 0 ≤ c + 1)
  have h2 := U.strictMono (Set.mem_Ici.2 hc.le) (Set.mem_Ici.2 (by linarith : 0 ≤ c + 1))
    (by linarith : c < c + 1)
  nlinarith

/-- Marginal utility is strictly decreasing on `(0, ∞)`. -/
theorem du_strictAnti {a b : ℝ} (ha : 0 < a) (hab : a < b) : U.du b < U.du a := by
  have h1 := U.tangent_strict ha (by linarith) hab.ne'
  have h2 := U.tangent_strict (ha.trans hab) ha.le hab.ne
  nlinarith

/-- Marginal utility is decreasing on `(0, ∞)`. -/
theorem du_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : U.du b ≤ U.du a := by
  rcases hab.lt_or_eq with h | h
  · exact (U.du_strictAnti ha h).le
  · rw [h]

/-- Marginal utility is injective on `(0, ∞)`. -/
theorem du_inj {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : U.du a = U.du b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (U.du_strictAnti ha hab).ne'
  · exact hab
  · exact absurd h (U.du_strictAnti hb hab).ne

/-- The affine bounds `u(0) ≤ u(c) ≤ u(1) + u'(1)(c − 1)` for `c ≥ 0`. -/
theorem u_bounds {c : ℝ} (hc : 0 ≤ c) : U.u 0 ≤ U.u c ∧ U.u c ≤ U.u 1 + U.du 1 * (c - 1) :=
  ⟨U.strictMono.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hc) hc,
    U.tangent one_pos hc⟩

/-- LS, (10.2.1), p. 380: lifetime utility `∑ βᵗ u(c_t)`. -/
noncomputable def lifetime (β : ℝ) (c : ℕ → ℝ) : ℝ := ∑' t, β ^ t * U.u (c t)

/-- Lifetime utility is a genuine (summable) sum whenever `c ≥ 0` has summable discounted
value. -/
theorem summable_utility {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {c : ℕ → ℝ} (hc0 : ∀ t, 0 ≤ c t)
    (hc : Summable fun t => β ^ t * c t) : Summable fun t => β ^ t * U.u (c t) := by
  have hg : Summable fun t => β ^ t * (|U.u 0| + |U.u 1|) + U.du 1 * (β ^ t * c t) :=
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right _).add (hc.mul_left _)
  refine Summable.of_norm_bounded hg fun t => ?_
  obtain ⟨h1, h2⟩ := U.u_bounds (hc0 t)
  have hd := U.du_pos one_pos
  have hp : 0 ≤ β ^ t := pow_nonneg hβ0 t
  have hct := hc0 t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  have habs : |U.u (c t)| ≤ |U.u 0| + |U.u 1| + U.du 1 * c t := by
    rw [abs_le]
    constructor
    · nlinarith [neg_abs_le (U.u 0), abs_nonneg (U.u 1)]
    · nlinarith [le_abs_self (U.u 1), abs_nonneg (U.u 0)]
  nlinarith

/-- Lifetime utility of a constant stream: `∑ βᵗ u(κ) = u(κ)/(1 − β)`. -/
theorem lifetime_const {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (κ : ℝ) :
    U.lifetime β (fun _ => κ) = U.u κ / (1 - β) := by
  unfold lifetime
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, div_eq_inv_mul]

/-- Changing consumption at the single date `t` to `x` changes lifetime utility by
`βᵗ(u(x) − u(c_t))`, and keeps the utility sum summable. -/
theorem lifetime_update {β : ℝ} {c : ℕ → ℝ} (hs : Summable fun s => β ^ s * U.u (c s)) (t : ℕ)
    (x : ℝ) :
    (Summable fun s => β ^ s * U.u (Function.update c t x s)) ∧
      U.lifetime β (Function.update c t x) =
        U.lifetime β c + β ^ t * (U.u x - U.u (c t)) := by
  have hf : (fun s => β ^ s * U.u (Function.update c t x s)) =
      fun s => β ^ s * U.u (c s) +
        (Pi.single t (β ^ t * (U.u x - U.u (c t))) : ℕ → ℝ) s := by
    funext s
    by_cases h : s = t
    · subst h
      simp only [Function.update_self, Pi.single_eq_same]
      ring
    · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
  have hsingle := (hasSum_pi_single (α := ℝ) t (β ^ t * (U.u x - U.u (c t)))).summable
  refine ⟨hf ▸ hs.add hsingle, ?_⟩
  unfold lifetime
  rw [hf, hs.tsum_add hsingle, tsum_pi_single]

/-- Raising consumption at one date strictly raises lifetime utility. -/
theorem lifetime_update_lt {β : ℝ} (hβ : 0 < β) {c : ℕ → ℝ}
    (hs : Summable fun s => β ^ s * U.u (c s)) {t : ℕ} (hct : 0 ≤ c t) {x : ℝ} (hx : c t < x) :
    U.lifetime β c < U.lifetime β (Function.update c t x) := by
  rw [(U.lifetime_update hs t x).2]
  have := U.strictMono (Set.mem_Ici.2 hct) (Set.mem_Ici.2 (hct.trans hx.le)) hx
  have := pow_pos hβ t
  nlinarith

/-- **Optimality of constant consumption.** If `κ > 0` and `c' ≥ 0` has present value
`∑ βᵗ c'_t ≤ κ/(1 − β)`, then `∑ βᵗ u(c'_t) ≤ ∑ βᵗ u(κ)`, strictly unless `c' ≡ κ`. -/
theorem constant_optimal {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {κ : ℝ} (hκ : 0 < κ)
    {c' : ℕ → ℝ} (hc0 : ∀ t, 0 ≤ c' t) (hc : Summable fun t => β ^ t * c' t)
    (hpv : ∑' t, β ^ t * c' t ≤ κ / (1 - β)) :
    U.lifetime β c' ≤ U.lifetime β (fun _ => κ) ∧
      (c' ≠ (fun _ => κ) → U.lifetime β c' < U.lifetime β (fun _ => κ)) := by
  have hgeo := summable_geometric_of_lt_one hβ0.le hβ1
  have hg : Summable fun t => β ^ t * (U.u κ - U.du κ * κ) + U.du κ * (β ^ t * c' t) :=
    (hgeo.mul_right _).add (hc.mul_left _)
  have hf := U.summable_utility hβ0.le hβ1 hc0 hc
  have hpt : ∀ t, β ^ t * U.u (c' t) ≤
      β ^ t * (U.u κ - U.du κ * κ) + U.du κ * (β ^ t * c' t) := by
    intro t
    have := U.tangent hκ (hc0 t)
    have := pow_pos hβ0 t
    nlinarith
  have hsum : ∑' t, (β ^ t * (U.u κ - U.du κ * κ) + U.du κ * (β ^ t * c' t)) ≤
      U.lifetime β (fun _ => κ) := by
    rw [(hgeo.mul_right _).tsum_add (hc.mul_left _), tsum_mul_right, tsum_mul_left,
      tsum_geometric_of_lt_one hβ0.le hβ1, U.lifetime_const hβ0.le hβ1]
    have hd := U.du_pos hκ
    have h1 : (0 : ℝ) < 1 - β := by linarith
    have h2 : U.du κ * ∑' t, β ^ t * c' t ≤ U.du κ * (κ / (1 - β)) :=
      mul_le_mul_of_nonneg_left hpv hd.le
    rw [div_eq_mul_inv] at h2 ⊢
    have h3 : U.du κ * (κ * (1 - β)⁻¹) = U.du κ * κ * (1 - β)⁻¹ := by ring
    nlinarith
  refine ⟨le_trans (hf.tsum_le_tsum hpt hg) hsum, fun hne => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, c' t ≠ κ := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hlt : β ^ t * U.u (c' t) < β ^ t * (U.u κ - U.du κ * κ) + U.du κ * (β ^ t * c' t) := by
    have := U.tangent_strict hκ (hc0 t) ht
    have := pow_pos hβ0 t
    nlinarith
  exact lt_of_lt_of_le (hf.tsum_lt_tsum hpt hlt hg) hsum

end Utility

end LS.RicardianEquivalence
