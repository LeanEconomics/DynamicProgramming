import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue
import EulerTransversality.Sufficiency
import EulerTransversality.GrowthModel
import HMBasicModels.AppendixA2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Deriv
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The economy: preferences, technology, Euler equation and sufficiency tools

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §15.2 (pp. 633–635).

* **Preferences** (15.2.1): `lsU σ c = (c^{1−σ} − 1)/(1 − σ)`, and `ln c` at `σ = 1`, with
  marginal utility `c^{−σ}` (`basics_lsU_hasDerivAt`) and the tangent-line (supergradient)
  inequality `u(c′) ≤ u(c) + c^{−σ}(c′ − c)` for `σ ≥ 0` and `c, c′ > 0` (`basics_lsU_le`).
  The Euler equation (15.2.8) is equivalent to (15.2.9) (`eq_15_2_9`). Footnote 2: a path
  growing at `1 + µ` has finite utility iff `β(1 + µ)^{1−σ} < 1` (`fn_2`; always for log
  utility, `fn_2_log`). Constant-elasticity utility is the only class allowing balanced growth
  (p. 635, from Heer and Maußner, `basics_bgp_needs_crra`).
* **Technology** (15.2.2): `F(K, X) = Xf(K/X)` (`crsF`); a structure `Tech` collects the
  hypotheses on `f` (positive, strictly decreasing, continuous marginal product, concavity and
  the Inada conditions), with the Cobb–Douglas instance `cdTech` (`cdTech_f`). Proved: the
  partial derivatives (15.2.5a,b) (`eq_15_2_5a`, `eq_15_2_5b`), Euler's theorem (15.2.3)
  (`eq_15_2_3`), (15.2.4) from the Inada conditions on `F₁` (`eq_15_2_4`), and footnote 5's
  "all factors essential", `f(K̂) → 0` as `K̂ → 0` (`fn_5`), by the Barro–Sala-i-Martin
  argument from the Inada condition on `F₂`.
* **Sufficiency tools** (beyond the text). The supergradient inequalities for `Xf(K/X)`
  (`basics_crs_supergradient`) and for Cobb–Douglas `a^αb^{1−α}` (`basics_cd_supergradient`);
  a time-varying version of the Euler-plus-transversality sufficiency theorem of
  `Extensions/EulerTransversality` (`basics_tv_bound`, `basics_tv_sufficient`); and the
  AK problem `max ∑βᵗu(c_t)`, `c_t = ak_t − bk_{t+1}`, whose balanced path is optimal
  (`basics_ak_optimal`), proved from `euler_tvc_sufficient`.

Departure: feasible sets require strictly positive consumption, since `ln 0` and `0^{1−σ}`
(`σ > 1`) are junk values in Lean, not `−∞`.
-/

namespace LS.EconomicGrowth

open Filter Topology

/-- LS, (15.2.1), p. 633: the period utility `u(c) = (c^{1−σ} − 1)/(1 − σ)`, `σ ∈ [0, ∞)`, with
`σ = 1` taken to be logarithmic utility. -/
noncomputable def lsU (σ c : ℝ) : ℝ := if σ = 1 then Real.log c else (c ^ (1 - σ) - 1) / (1 - σ)

/-- LS, (15.2.1), p. 633: marginal utility is `u′(c) = c^{−σ}` (also at `σ = 1`). -/
theorem basics_lsU_hasDerivAt (σ : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (lsU σ) (c ^ (-σ)) c := by
  by_cases h : σ = 1
  · subst h
    have he : lsU 1 = Real.log := by funext x; simp [lsU]
    rw [he, Real.rpow_neg_one]
    exact Real.hasDerivAt_log hc.ne'
  · have he : lsU σ = fun x => (x ^ (1 - σ) - 1) / (1 - σ) := by funext x; simp [lsU, h]
    rw [he]
    have h1 : (1 - σ) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have := ((Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hc.ne')).sub_const 1).div_const
      (1 - σ)
    convert this using 1
    rw [show 1 - σ - 1 = -σ by ring]
    field_simp

/-- The elementary inequality `(x^p − 1)/p ≤ x − 1` for `x > 0`, `p ≠ 0`, `p ≤ 1`. -/
theorem basics_rpow_tangent {x p : ℝ} (hx : 0 < x) (hp : p ≠ 0) (hp1 : p ≤ 1) :
    (x ^ p - 1) / p ≤ x - 1 := by
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · have h1 : 1 + p * Real.log x ≤ x ^ p := by
      rw [Real.rpow_def_of_pos hx]
      linarith [Real.add_one_le_exp (Real.log x * p)]
    have h2 : p * (x - 1) ≤ p * Real.log x :=
      mul_le_mul_of_nonpos_left (Real.log_le_sub_one_of_pos hx) hneg.le
    rw [div_le_iff_of_neg hneg]
    linarith
  · have := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hpos.le hp1
    rw [add_sub_cancel] at this
    rw [div_le_iff₀ hpos]
    linarith

/-- LS, (15.2.1): **the supergradient inequality** `u(c′) ≤ u(c) + u′(c)(c′ − c)` for
`σ ≥ 0` and `c, c′ > 0` (concavity of `u`). -/
theorem basics_lsU_le {σ c c' : ℝ} (hσ : 0 ≤ σ) (hc : 0 < c) (hc' : 0 < c') :
    lsU σ c' ≤ lsU σ c + c ^ (-σ) * (c' - c) := by
  by_cases h : σ = 1
  · subst h
    simp only [lsU, ite_true, Real.rpow_neg_one]
    have := Real.log_le_sub_one_of_pos (div_pos hc' hc)
    rw [Real.log_div hc'.ne' hc.ne'] at this
    have e : c⁻¹ * (c' - c) = c' / c - 1 := by field_simp
    linarith
  · have hp : 1 - σ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    simp only [lsU, h, ↓reduceIte]
    have key := basics_rpow_tangent (div_pos hc' hc) hp (by linarith)
    rw [Real.div_rpow hc'.le hc.le] at key
    have hcp : 0 < c ^ (1 - σ) := Real.rpow_pos_of_pos hc _
    have hcs : c ^ (1 - σ) = c ^ (-σ) * c := by
      rw [show 1 - σ = -σ + 1 by ring, Real.rpow_add hc, Real.rpow_one]
    have e1 : (c' ^ (1 - σ) - 1) / (1 - σ) - (c ^ (1 - σ) - 1) / (1 - σ) =
        c ^ (1 - σ) * ((c' ^ (1 - σ) / c ^ (1 - σ) - 1) / (1 - σ)) := by
      field_simp
      ring
    have e2 : c ^ (-σ) * (c' - c) = c ^ (1 - σ) * (c' / c - 1) := by
      rw [hcs]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left key hcp.le]

/-- LS, (15.2.8) ⇔ (15.2.9), p. 634: with `u′(c) = c^{−σ}`, the Euler equation
`u′(c_t) = βu′(c_{t+1})R_{t+1}`, `R_{t+1} = f′(K̂_{t+1}) + 1 − δ`, holds iff
`(c_{t+1}/c_t)^σ = βR_{t+1}`. -/
theorem eq_15_2_9 {σ β R c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    c ^ (-σ) = β * c' ^ (-σ) * R ↔ (c' / c) ^ σ = β * R := by
  rw [Real.div_rpow hc'.le hc.le, Real.rpow_neg hc.le, Real.rpow_neg hc'.le]
  have h1 : 0 < c ^ σ := Real.rpow_pos_of_pos hc σ
  have h2 : 0 < c' ^ σ := Real.rpow_pos_of_pos hc' σ
  rw [div_eq_iff h1.ne']
  constructor <;> intro h
  · field_simp at h
    linarith
  · field_simp
    linarith

/-- Powers commute: `(γ^t)^s = (γ^s)^t` for `γ ≥ 0`. -/
theorem basics_pow_rpow {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ) (s : ℝ) : (γ ^ t) ^ s = (γ ^ s) ^ t := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hγ, ← Real.rpow_mul hγ,
    mul_comm]

/-- LS, footnote 2, p. 635: for `σ ≠ 1`, `β ∈ (0, 1)`, `1 + µ = γ > 0` and `c₀ > 0`, the path
`c_t = (1 + µ)ᵗc₀` has finite utility, `∑βᵗu(c_t)` summable, iff `β(1 + µ)^{1−σ} < 1`. -/
theorem fn_2 {σ β γ c0 : ℝ} (hσ : σ ≠ 1) (hβ : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ)
    (hc0 : 0 < c0) :
    Summable (fun t : ℕ => β ^ t * lsU σ (γ ^ t * c0)) ↔ β * γ ^ (1 - σ) < 1 := by
  have hp : 1 - σ ≠ 0 := sub_ne_zero.2 (Ne.symm hσ)
  have hC : c0 ^ (1 - σ) / (1 - σ) ≠ 0 := div_ne_zero (Real.rpow_pos_of_pos hc0 _).ne' hp
  have hb : Summable (fun t : ℕ => β ^ t / (1 - σ)) :=
    (summable_geometric_of_lt_one hβ.le hβ1).div_const _
  have heq : (fun t : ℕ => β ^ t * lsU σ (γ ^ t * c0)) =
      fun t => (β * γ ^ (1 - σ)) ^ t * (c0 ^ (1 - σ) / (1 - σ)) - β ^ t / (1 - σ) := by
    funext t
    simp only [lsU, hσ, ↓reduceIte]
    rw [Real.mul_rpow (pow_nonneg hγ.le t) hc0.le, basics_pow_rpow hγ.le, mul_pow]
    field_simp
  rw [heq]
  constructor
  · intro h
    have h2 : Summable (fun t : ℕ => (β * γ ^ (1 - σ)) ^ t * (c0 ^ (1 - σ) / (1 - σ))) :=
      (h.add hb).congr fun t => by ring
    rw [summable_mul_right_iff hC, summable_geometric_iff_norm_lt_one] at h2
    exact lt_of_abs_lt h2
  · intro h
    have h0 : 0 ≤ β * γ ^ (1 - σ) := mul_nonneg hβ.le (Real.rpow_pos_of_pos hγ _).le
    exact ((summable_geometric_of_lt_one h0 h).mul_right _).sub hb

/-- LS, footnote 2, p. 635, logarithmic utility: for `0 ≤ β < 1`, `γ, c₀ > 0` the utility of
`c_t = γᵗc₀` is always finite. -/
theorem fn_2_log {β γ c0 : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) (hγ : 0 < γ) (hc0 : 0 < c0) :
    Summable (fun t : ℕ => β ^ t * lsU 1 (γ ^ t * c0)) := by
  have hn : ‖β‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hβ]; exact hβ1
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left (Real.log γ)
  have h2 := (summable_geometric_of_lt_one hβ hβ1).mul_left (Real.log c0)
  refine (h1.add h2).congr fun t => ?_
  simp only [lsU, ite_true]
  rw [Real.log_mul (pow_pos hγ t).ne' hc0.ne', Real.log_pow]
  ring

/-- LS, p. 635 (converse, from Heer and Maußner, (A.2.7)): if the Euler ratio is the same at
every consumption level on every balanced path, `u′((1 + γ)c) = Mu′(c)`, then `u` has constant
elasticity: `u = u′(1)c^{1−η}/(1 − η) + v₂` or `u′(1) ln c + u(1)`. "These preferences allow for
balanced growth paths", and only they do. -/
theorem basics_bgp_needs_crra {u u1 u11 : ℝ → ℝ} (hu : ∀ c, 0 < c → HasDerivAt u (u1 c) c)
    (hu1 : ∀ c, 0 < c → HasDerivAt u1 (u11 c) c) (hpos : ∀ c, 0 < c → 0 < u1 c)
    (hbgp : ∀ γ, -1 < γ → ∃ M, ∀ c, 0 < c → u1 ((1 + γ) * c) = M * u1 c) :
    ∃ η, (∀ c, 0 < c → u1 c = u1 1 * c ^ (-η)) ∧
      (η = 1 → ∀ c, 0 < c → u c = u1 1 * Real.log c + u 1) ∧
      (η ≠ 1 → ∃ v₂, ∀ c, 0 < c → u c = u1 1 * c ^ (1 - η) / (1 - η) + v₂) := by
  obtain ⟨η, -, h2, h3, h4⟩ := HM.BasicModels.eq_A_2_7 hu hu1 hpos hbgp
  exact ⟨η, h2, h3, h4⟩

/-- LS, §15.2, pp. 633–634: an intensive production function `f` with positive, strictly
decreasing, continuous marginal product `df`, concave, with the Inada conditions (15.2.4) on
`F₁ = f′` and the Inada conditions on the wage `F₂ = f(K̂) − K̂f′(K̂)`. The Cobb–Douglas
instance is `cdTech`. -/
structure Tech where
  /-- intensive production function -/
  f : ℝ → ℝ
  /-- its derivative -/
  df : ℝ → ℝ
  hasDerivAt : ∀ k, 0 < k → HasDerivAt f (df k) k
  concave : ConcaveOn ℝ (Set.Ioi 0) f
  df_pos : ∀ k, 0 < k → 0 < df k
  df_anti : StrictAntiOn df (Set.Ioi 0)
  df_cont : ContinuousOn df (Set.Ioi 0)
  inada_zero : Tendsto df (𝓝[>] 0) atTop
  inada_top : Tendsto df atTop (𝓝 0)
  f_nonneg : ∀ k, 0 < k → 0 ≤ f k
  wage_zero : Tendsto (fun k => f k - k * df k) (𝓝[>] 0) (𝓝 0)
  wage_top : Tendsto (fun k => f k - k * df k) atTop atTop

/-- LS, (15.2.2), p. 633: the constant-returns production function `F(K, X) = Xf(K/X)`. -/
noncomputable def crsF (f : ℝ → ℝ) (K X : ℝ) : ℝ := X * f (K / X)

/-- The Cobb–Douglas technology `f(K̂) = K̂^α`, `0 < α < 1`, as a `Tech`. -/
noncomputable def cdTech (α : ℝ) (h0 : 0 < α) (h1 : α < 1) : Tech where
  f k := k ^ α
  df k := α * k ^ (α - 1)
  hasDerivAt k hk := Real.hasDerivAt_rpow_const (Or.inl hk.ne')
  concave := (Real.strictConcaveOn_rpow h0 h1).concaveOn.subset Set.Ioi_subset_Ici_self
    (convex_Ioi 0)
  df_pos k hk := mul_pos h0 (Real.rpow_pos_of_pos hk _)
  df_anti x hx y _ hxy :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx hxy (by linarith)) h0
  df_cont := fun k hk =>
    ((Real.continuousAt_rpow_const k (α - 1) (Or.inl (ne_of_gt hk))).const_mul
      α).continuousWithinAt
  inada_zero := (tendsto_rpow_neg_nhdsGT_zero (by linarith)).const_mul_atTop h0
  inada_top := by
    have := (tendsto_rpow_neg_atTop (y := 1 - α) (by linarith)).const_mul α
    rw [mul_zero] at this
    exact this.congr fun k => by rw [neg_sub]
  f_nonneg k hk := Real.rpow_nonneg hk.le α
  wage_zero := by
    have hc : Tendsto (fun k : ℝ => (1 - α) * k ^ α) (𝓝[>] 0) (𝓝 ((1 - α) * 0 ^ α)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((Real.continuousAt_rpow_const 0 α (Or.inr h0.le)).tendsto.const_mul (1 - α))
    rw [Real.zero_rpow h0.ne', mul_zero] at hc
    refine hc.congr' (eventually_nhdsWithin_of_forall fun k (hk : 0 < k) => ?_)
    change (1 - α) * k ^ α = k ^ α - k * (α * k ^ (α - 1))
    rw [Real.rpow_sub_one hk.ne']
    field_simp
  wage_top := by
    refine ((tendsto_rpow_atTop h0).const_mul_atTop (by linarith : 0 < 1 - α)).congr'
      ((eventually_gt_atTop 0).mono fun k (hk : 0 < k) => ?_)
    change (1 - α) * k ^ α = k ^ α - k * (α * k ^ (α - 1))
    rw [Real.rpow_sub_one hk.ne']
    field_simp

/-- The Cobb–Douglas `Tech` has `f(K̂) = K̂^α` and `f′(K̂) = αK̂^{α−1}`. -/
theorem cdTech_f {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (k : ℝ) :
    (cdTech α h0 h1).f k = k ^ α ∧ (cdTech α h0 h1).df k = α * k ^ (α - 1) := ⟨rfl, rfl⟩

/-- LS, (15.2.5a), p. 634: `F₁(K, X) = f′(K̂)`, `K̂ = K/X`. -/
theorem eq_15_2_5a (T : Tech) {K X : ℝ} (hK : 0 < K) (hX : 0 < X) :
    HasDerivAt (fun K => crsF T.f K X) (T.df (K / X)) K := by
  have h := ((T.hasDerivAt (K / X) (div_pos hK hX)).comp K
    ((hasDerivAt_id' K).div_const X)).const_mul X
  have e : X * (T.df (K / X) * (1 / X)) = T.df (K / X) := by field_simp
  rw [e] at h
  exact h

/-- LS, (15.2.5b), p. 634: `F₂(K, X) = f(K̂) − f′(K̂)K̂`. -/
theorem eq_15_2_5b (T : Tech) {K X : ℝ} (hK : 0 < K) (hX : 0 < X) :
    HasDerivAt (fun X => crsF T.f K X) (T.f (K / X) - T.df (K / X) * (K / X)) X := by
  have hin : HasDerivAt (fun x : ℝ => K / x) (-(K / X ^ 2)) X := by
    have := (hasDerivAt_inv hX.ne').const_mul K
    convert this using 1
    · funext x; ring
    · ring
  have hc := (T.hasDerivAt (K / X) (div_pos hK hX)).comp X hin
  have h := (hasDerivAt_id' X).mul hc
  have e : 1 * (T.f ∘ HDiv.hDiv K) X + X * (T.df (K / X) * -(K / X ^ 2)) =
      T.f (K / X) - T.df (K / X) * (K / X) := by simp only [Function.comp_apply]; field_simp; ring
  rw [e] at h
  exact h

/-- LS, (15.2.3), p. 633: **Euler's theorem** `F(K, X) = F₁(K, X)K + F₂(K, X)X`. -/
theorem eq_15_2_3 (T : Tech) {K X : ℝ} (hX : 0 < X) :
    crsF T.f K X = T.df (K / X) * K + (T.f (K / X) - T.df (K / X) * (K / X)) * X := by
  unfold crsF
  field_simp
  ring

/-- LS, (15.2.4), p. 634: the Inada conditions on `F₁(K, X) = f′(K/X)` (`K → 0`, `K → ∞`, for
every `X > 0`) are equivalent to `lim_{K̂→0} f′(K̂) = ∞` and `lim_{K̂→∞} f′(K̂) = 0`. -/
theorem eq_15_2_4 {df : ℝ → ℝ} :
    ((∀ X : ℝ, 0 < X → Tendsto (fun K => df (K / X)) (𝓝[>] 0) atTop) ∧
      (∀ X : ℝ, 0 < X → Tendsto (fun K => df (K / X)) atTop (𝓝 0))) ↔
      (Tendsto df (𝓝[>] 0) atTop ∧ Tendsto df atTop (𝓝 0)) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa using h1 1 one_pos, by simpa using h2 1 one_pos⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun X hX => h1.comp ?_, fun X hX => h2.comp (tendsto_id.atTop_div_const hX)⟩
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_,
      eventually_nhdsWithin_of_forall fun K (hK : 0 < K) => div_pos hK hX⟩
    simpa using ((continuous_id.div_const X).tendsto (0 : ℝ))

/-- LS, footnote 5, p. 639 (Barro and Sala-i-Martin): **all factors are essential**. Under the
Inada condition `F₂ → 0` as `X → ∞` (that is, `f(K̂) − K̂f′(K̂) → 0` as `K̂ → 0`), concavity and
`f ≥ 0`, output per unit of `X` vanishes: `f(K̂) → 0` as `K̂ → 0`, so `f(0) = 0` by continuity. -/
theorem fn_5 (T : Tech) : Tendsto T.f (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => eventually_nhdsWithin_of_forall fun k (hk : 0 < k) =>
    lt_of_lt_of_le ha (T.f_nonneg k hk), fun a ha => ?_⟩
  obtain ⟨k1, hk1, hk1pos⟩ := ((T.wage_zero.eventually (gt_mem_nhds (half_pos ha))).and
    self_mem_nhdsWithin).exists
  have hk1' : (0 : ℝ) < k1 := hk1pos
  have hd := T.df_pos k1 hk1'
  have hm : 0 < min k1 (a / (2 * T.df k1)) := lt_min hk1' (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hm] with e he
  have he0 : 0 < e := he.1
  have hek : e * T.df k1 < a / 2 := by
    have : e < a / (2 * T.df k1) := lt_of_lt_of_le he.2 (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have ht := DPExtensions.EulerTransversality.concave_tangent T.concave (Set.mem_Ioi.2 hk1')
    (Set.mem_Ioi.2 he0) (T.hasDerivAt k1 hk1')
  nlinarith

/-- LS, (15.2.5b): the wage `F₂ = f(K̂) − K̂f′(K̂)` is strictly increasing in `K̂`. -/
theorem basics_wage_strictMono (T : Tech) :
    StrictMonoOn (fun k => T.f k - k * T.df k) (Set.Ioi 0) := by
  intro k1 hk1 k2 hk2 h
  have ht := DPExtensions.EulerTransversality.concave_tangent T.concave hk2 hk1
    (T.hasDerivAt k2 hk2)
  have hd := T.df_anti hk1 hk2 h
  have hk1' : (0 : ℝ) < k1 := hk1
  simp only
  nlinarith

/-- `f` is continuous on `(0, ∞)`. -/
theorem basics_f_cont (T : Tech) : ContinuousOn T.f (Set.Ioi 0) :=
  fun k hk => (T.hasDerivAt k hk).continuousAt.continuousWithinAt

/-- **A unique positive root**: a continuous strictly increasing `g` on `(0, ∞)` that takes
values below and above `y` there takes the value `y` exactly once. -/
theorem basics_exists_unique_root {g : ℝ → ℝ} (hc : ContinuousOn g (Set.Ioi 0))
    (hm : StrictMonoOn g (Set.Ioi 0)) {y : ℝ} (ha : ∃ a, 0 < a ∧ g a < y)
    (hb : ∃ b, 0 < b ∧ y < g b) : ∃! k, 0 < k ∧ g k = y := by
  obtain ⟨a, ha0, ha⟩ := ha
  obtain ⟨b, hb0, hb⟩ := hb
  have hab : a < b := (hm.lt_iff_lt ha0 hb0).1 (ha.trans hb)
  obtain ⟨k, hk, hgk⟩ := intermediate_value_Icc hab.le
    (hc.mono fun x hx => lt_of_lt_of_le ha0 hx.1) ⟨ha.le, hb.le⟩
  have hk0 : 0 < k := lt_of_lt_of_le ha0 hk.1
  exact ⟨k, ⟨hk0, hgk⟩, fun k' hk' => hm.injOn hk'.1 hk0 (hk'.2.trans hgk.symm)⟩

/-- **Supergradient of `F(K, X) = Xf(K/X)`** (beyond the text): for positive inputs,
`F(K′, X′) ≤ F(K, X) + F₁(K, X)(K′ − K) + F₂(K, X)(X′ − X)` (joint concavity). -/
theorem basics_crs_supergradient (T : Tech) {K X K' X' : ℝ} (hK : 0 < K) (hX : 0 < X)
    (hK' : 0 < K') (hX' : 0 < X') :
    crsF T.f K' X' ≤ crsF T.f K X + T.df (K / X) * (K' - K) +
      (T.f (K / X) - T.df (K / X) * (K / X)) * (X' - X) := by
  have h := DPExtensions.EulerTransversality.concave_tangent T.concave
    (Set.mem_Ioi.2 (div_pos hK hX))
    (Set.mem_Ioi.2 (div_pos hK' hX')) (T.hasDerivAt _ (div_pos hK hX))
  have h2 := mul_le_mul_of_nonneg_left h hX'.le
  have e1 : X' * (T.f (K / X) + T.df (K / X) * (K' / X' - K / X)) =
      X' * T.f (K / X) + T.df (K / X) * K' - T.df (K / X) * (K / X) * X' := by
    field_simp
    ring
  have e2 : X * T.f (K / X) + T.df (K / X) * (K' - K) +
      (T.f (K / X) - T.df (K / X) * (K / X)) * (X' - X) =
      X' * T.f (K / X) + T.df (K / X) * K' - T.df (K / X) * (K / X) * X' := by
    field_simp
    ring
  unfold crsF
  linarith

/-- **Supergradient of Cobb–Douglas** (beyond the text): for `0 ≤ α ≤ 1`, `a, b ≥ 0` and
`k, h > 0`, `a^αb^{1−α} ≤ Y(αa/k + (1 − α)b/h)` with `Y = k^αh^{1−α}`; equivalently
`Y(a, b) ≤ Y + (αY/k)(a − k) + ((1 − α)Y/h)(b − h)`. -/
theorem basics_cd_supergradient {α a b k h : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hk : 0 < k) (hh : 0 < h) :
    a ^ α * b ^ (1 - α) ≤ k ^ α * h ^ (1 - α) * (α * (a / k) + (1 - α) * (b / h)) := by
  have := Real.geom_mean_le_arith_mean2_weighted hα0 (by linarith : 0 ≤ 1 - α)
    (div_nonneg ha hk.le) (div_nonneg hb hh.le) (by ring)
  rw [Real.div_rpow ha hk.le, Real.div_rpow hb hh.le] at this
  have hk' : 0 < k ^ α := Real.rpow_pos_of_pos hk _
  have hh' : 0 < h ^ (1 - α) := Real.rpow_pos_of_pos hh _
  calc a ^ α * b ^ (1 - α) = k ^ α * h ^ (1 - α) *
        (a ^ α / k ^ α * (b ^ (1 - α) / h ^ (1 - α))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Finite-horizon bound, time-varying returns** (beyond the text; the time-varying form of
`EulerTransversality.finite_horizon_bound`): with supergradients `(p_t, q_t)` of `F_t` at
`(x*_t, x*_{t+1})` on `G_t` and the Euler equation `q_t + βp_{t+1} = 0`, every feasible path has
`∑_{t<T}βᵗF_t(x_t, x_{t+1}) + β^Tp_T(x_T) ≤ ∑_{t<T}βᵗF_t(x*_t, x*_{t+1}) + β^Tp_T(x*_T)`. -/
theorem basics_tv_bound {G : ℕ → Set (E × E)} {F : ℕ → E → E → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    {xs : ℕ → E} {p q : ℕ → E →ₗ[ℝ] ℝ}
    (hsup : ∀ t a b, (a, b) ∈ G t →
      F t a b ≤ F t (xs t) (xs (t + 1)) + p t (a - xs t) + q t (b - xs (t + 1)))
    (heuler : ∀ t v, q t v + β * p (t + 1) v = 0) {x : ℕ → E} (hx0 : x 0 = xs 0)
    (hx : ∀ t, (x t, x (t + 1)) ∈ G t) (T : ℕ) :
    ∑ t ∈ Finset.range T, β ^ t * F t (x t) (x (t + 1)) + β ^ T * p T (x T) ≤
      ∑ t ∈ Finset.range T, β ^ t * F t (xs t) (xs (t + 1)) + β ^ T * p T (xs T) := by
  induction T with
  | zero => simp [hx0]
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 := hsup T (x T) (x (T + 1)) (hx T)
    have h2 := heuler T (x (T + 1) - xs (T + 1))
    simp only [map_sub] at h1 h2
    have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hβ T)
    have h4 : β ^ T * (q T (x (T + 1)) - q T (xs (T + 1)) +
        β * (p (T + 1) (x (T + 1)) - p (T + 1) (xs (T + 1)))) = 0 := by rw [h2, mul_zero]
    rw [pow_succ]
    linarith

/-- **Euler equation and transversality are sufficient, time-varying returns** (beyond the
text): under the hypotheses of `basics_tv_bound`, if `p_t(x_t) ≥ 0` along feasible paths and
`βᵗp_t(x*_t) → 0`, then `x*` is catching-up optimal. -/
theorem basics_tv_sufficient {G : ℕ → Set (E × E)} {F : ℕ → E → E → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    {xs : ℕ → E} {p q : ℕ → E →ₗ[ℝ] ℝ}
    (hsup : ∀ t a b, (a, b) ∈ G t →
      F t a b ≤ F t (xs t) (xs (t + 1)) + p t (a - xs t) + q t (b - xs (t + 1)))
    (heuler : ∀ t v, q t v + β * p (t + 1) v = 0)
    (hnn : ∀ x : ℕ → E, x 0 = xs 0 → (∀ t, (x t, x (t + 1)) ∈ G t) → ∀ t, 0 ≤ p t (x t))
    (htvc : Tendsto (fun t => β ^ t * p t (xs t)) atTop (𝓝 0)) :
    ∀ x : ℕ → E, x 0 = xs 0 → (∀ t, (x t, x (t + 1)) ∈ G t) → ∀ ε > 0, ∀ᶠ T in atTop,
      ∑ t ∈ Finset.range T, β ^ t * F t (x t) (x (t + 1)) ≤
        ∑ t ∈ Finset.range T, β ^ t * F t (xs t) (xs (t + 1)) + ε := by
  intro x hx0 hx ε hε
  filter_upwards [htvc.eventually (gt_mem_nhds hε)] with T hT
  have h := basics_tv_bound hβ hsup heuler hx0 hx T
  have := mul_nonneg (pow_nonneg hβ T) (hnn x hx0 hx T)
  linarith

/-- The AK feasible set: `k, k′ > 0` and consumption `ak − bk′ > 0`. -/
def akG (a b : ℝ) : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ 0 < x.2 ∧ b * x.2 < a * x.1}

/-- The AK return `u(ak − bk′)`. -/
noncomputable def akF (σ a b : ℝ) (k k' : ℝ) : ℝ := lsU σ (a * k - b * k')

/-- **The AK balanced path is optimal** (beyond the text; the discrete-time sufficiency step for
LS §15.4 and §15.6): in `max ∑βᵗu(c_t)`, `c_t = ak_t − bk_{t+1}`, with `a, b > 0`, a growth
factor `γ > 0` with `γ^σ = βa/b` and `bγ < a` (positive consumption, equivalently finite
utility) makes `k_t = k₀γᵗ` feasible and catching-up optimal. -/
theorem basics_ak_optimal {σ β a b γ k0 : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β) (ha : 0 < a)
    (hb : 0 < b) (hγ : 0 < γ) (hγσ : γ ^ σ = β * (a / b)) (hγa : b * γ < a) (hk0 : 0 < k0) :
    (∀ t, ((fun t : ℕ => k0 * γ ^ t) t, (fun t : ℕ => k0 * γ ^ t) (t + 1)) ∈ akG a b) ∧
      DPExtensions.EulerTransversality.CatchingUp (akG a b) (akF σ a b) β
        (fun t : ℕ => k0 * γ ^ t) := by
  set ks : ℕ → ℝ := fun t => k0 * γ ^ t with hks
  have hc0 : 0 < (a - b * γ) * k0 := mul_pos (by linarith) hk0
  set c0 := (a - b * γ) * k0
  have hc : ∀ t, a * ks t - b * ks (t + 1) = c0 * γ ^ t := fun t => by
    simp only [hks, c0, pow_succ]; ring
  have hcpos : ∀ t, 0 < c0 * γ ^ t := fun t => mul_pos hc0 (pow_pos hγ t)
  set m : ℕ → ℝ := fun t => (c0 * γ ^ t) ^ (-σ)
  have hm : ∀ t, m t = c0 ^ (-σ) * (γ ^ (-σ)) ^ t := fun t => by
    simp only [m]; rw [Real.mul_rpow hc0.le (pow_nonneg hγ.le t), basics_pow_rpow hγ.le]
  have hgs : β * a * γ ^ (-σ) = b := by
    rw [Real.rpow_neg hγ.le, hγσ]; field_simp
  have hfeas : ∀ t, (ks t, ks (t + 1)) ∈ akG a b := fun t => by
    refine ⟨mul_pos hk0 (pow_pos hγ t), mul_pos hk0 (pow_pos hγ (t + 1)), ?_⟩
    have := hc t
    simp only at this ⊢
    linarith [hcpos t]
  refine ⟨hfeas, DPExtensions.EulerTransversality.euler_tvc_sufficient hβ.le
    (p := fun t => (m t * a) • LinearMap.id) (q := fun t => (-(m t * b)) • LinearMap.id)
    (fun t k k' hkk => ?_) (fun t v => ?_) (fun x hx t => ?_) ?_ |>.1⟩
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, akF]
    obtain ⟨_, _, h3⟩ := hkk
    have h := basics_lsU_le hσ (hcpos t) (by linarith : 0 < a * k - b * k')
    have e : (c0 * γ ^ t) ^ (-σ) * (a * k - b * k' - c0 * γ ^ t) =
        (c0 * γ ^ t) ^ (-σ) * a * (k - ks t) + -((c0 * γ ^ t) ^ (-σ) * b) * (k' - ks (t + 1)) := by
      rw [← hc t]; ring
    rw [← hc t] at h e
    simp only [m]
    rw [← hc t]
    linarith
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    rw [hm, hm, pow_succ]
    linear_combination (c0 ^ (-σ) * (γ ^ (-σ)) ^ t * v) * hgs
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have hxt : 0 < x t := by
      rcases t with _ | t
      · rw [hx.1]; exact mul_pos hk0 (by simp)
      · exact (hx.2 t).2.1
    exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (hcpos t) _).le ha.le) hxt.le
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have hr0 : 0 ≤ β * γ ^ (-σ) * γ := by positivity
    have hr1 : β * γ ^ (-σ) * γ < 1 := by
      have : β * γ ^ (-σ) * γ = b * γ / a := by
        rw [eq_div_iff ha.ne']; linear_combination γ * hgs
      rw [this, div_lt_one ha]; exact hγa
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (c0 ^ (-σ) * a * k0)
    rw [mul_zero] at hlim
    refine hlim.congr fun t => ?_
    rw [hm, hks]
    simp only [mul_pow]
    ring

/-- LS, footnote 2 (the maintained assumption): if `γ^σ = βR` and `βγ^{1−σ} < 1`, then `R > 0`,
`γ < R` (consumption can be positive along the balanced path) and `βRγ^{−σ} = 1`. -/
theorem basics_gamma_lt {σ β γ R : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hfin : β * γ ^ (1 - σ) < 1)
    (heq : γ ^ σ = β * R) : γ < R ∧ 0 < R ∧ β * R * γ ^ (-σ) = 1 := by
  have hγs : 0 < γ ^ σ := Real.rpow_pos_of_pos hγ σ
  have hR0 : 0 < R := pos_of_mul_pos_right (heq ▸ hγs) hβ.le
  refine ⟨?_, hR0, ?_⟩
  · have h1 : γ ^ (1 - σ) = γ / γ ^ σ := by rw [Real.rpow_sub hγ, Real.rpow_one]
    rw [h1, heq, mul_div_assoc', div_lt_one (by positivity)] at hfin
    nlinarith
  · rw [Real.rpow_neg hγ.le, heq]
    field_simp

/-- The transversality limit along a balanced path: with `βRγ^{−σ} = 1` and `0 < γ < R`,
`C(βγ^{−σ}γ)ᵗ → 0`. -/
theorem basics_tvc_geometric {σ β γ R : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hR : 0 < R)
    (hgs : β * R * γ ^ (-σ) = 1) (hγR : γ < R) (C : ℝ) :
    Tendsto (fun t : ℕ => C * (β * γ ^ (-σ) * γ) ^ t) atTop (𝓝 0) := by
  have hr0 : 0 ≤ β * γ ^ (-σ) * γ := by positivity
  have hr1 : β * γ ^ (-σ) * γ < 1 := by
    have : β * γ ^ (-σ) * γ = γ / R := by
      rw [eq_div_iff hR.ne']; linear_combination γ * hgs
    rw [this, div_lt_one hR]; exact hγR
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C

end LS.EconomicGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Fixed labour and exogenous growth

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §15.2.1 (p. 635) and
§15.3 (pp. 635–636).

* **Fixed labour** (p. 635): the right side of (15.2.9) tends to `β(1 − δ) < 1` as `K̂ → ∞`, so
  capital accumulation alone cannot sustain growth (`exog_no_growth`); the no-growth steady state
  (15.2.10) exists and is unique (`eq_15_2_10`).
* **Exogenous labour-augmenting growth** `X_t = A_tL`, `A_t = (1 + μ)A_{t−1}`: the steady-state
  ratio of (15.3.1) exists and is unique (`eq_15_3_1`); it rises with `β` and falls with `σ`
  (when `μ > 0`) and with `δ` (`exog_cs_beta`, `exog_cs_sigma`, `exog_cs_delta`).
* **Factor payments** (15.3.2): the wage is `F₂A` (`eq_15_3_2`) and `rK + wL = F(K, AL)`
  (`exog_factor_exhaustion`); if `A` were a factor paid its marginal product, payments would
  exceed output (`exog_A_factor_overpay`), since the wage `F₂` is positive (`exog_wage_pos`).
* **Pareto optimality** (p. 636, "straightforward to verify"): the balanced path with `K̂*` from
  (15.3.1) is catching-up optimal for the planner when `β(1 + μ)^{1−σ} < 1`
  (`exog_bgp_optimal`), by the time-varying Euler–transversality theorem.
-/

namespace LS.EconomicGrowth

open Filter Topology

/-- LS, (15.2.5b): the wage `F₂ = f(K̂) − K̂f′(K̂)` is positive for `K̂ > 0`. -/
theorem exog_wage_pos (T : Tech) {k : ℝ} (hk : 0 < k) : 0 < T.f k - k * T.df k := by
  have hm := basics_wage_strictMono T
  have hk2 : (0 : ℝ) < k / 2 := half_pos hk
  have h0 : (0 : ℝ) ≤ T.f (k / 2) - k / 2 * T.df (k / 2) := by
    refine le_of_tendsto T.wage_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hk2] with e he
    exact (hm he.1 hk2 he.2).le
  have := hm hk2 hk (by linarith)
  simp only at this
  linarith

/-- LS, p. 635: **no sustained growth with fixed labour.** The right side of (15.2.9),
`β(f′(K̂) + 1 − δ)`, tends to `β(1 − δ)` as `K̂ → ∞`, which is below `1`; so consumption
eventually falls if `K̂` grows without bound. -/
theorem exog_no_growth (T : Tech) {β δ : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) :
    Tendsto (fun k => β * (T.df k + 1 - δ)) atTop (𝓝 (β * (1 - δ))) ∧ β * (1 - δ) < 1 := by
  refine ⟨?_, by nlinarith⟩
  have := ((T.inada_top.add_const (1 - δ)).const_mul β)
  rw [zero_add] at this
  exact this.congr fun k => by ring

/-- LS, (15.2.10), p. 635: with fixed labour, a steady state with constant consumption has
`f′(K̂*) = β⁻¹ − (1 − δ)` (by (15.2.9) with `c_{t+1} = c_t`), and such a `K̂* > 0` exists and is
unique for `β ∈ (0, 1)`, `δ ≥ 0`. -/
theorem eq_15_2_10 (T : Tech) {β δ : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) :
    (∀ k c : ℝ, 0 < c → ((c / c) ^ (1 : ℝ) = β * (T.df k + 1 - δ) ↔
      T.df k = β⁻¹ - (1 - δ))) ∧
    ∃! k, 0 < k ∧ T.df k = β⁻¹ - (1 - δ) := by
  refine ⟨fun k c hc => ?_, ?_⟩
  · rw [div_self hc.ne', Real.one_rpow]
    constructor <;> intro h
    · field_simp; linarith
    · rw [h]; field_simp; ring
  · have hy : 0 < β⁻¹ - (1 - δ) := by
      have : 1 < β⁻¹ := (one_lt_inv₀ hβ).2 hβ1
      linarith
    obtain ⟨k, ⟨hk, hk'⟩, huniq⟩ := basics_exists_unique_root (g := fun k => -T.df k)
      (T.df_cont.neg) T.df_anti.neg (y := -(β⁻¹ - (1 - δ)))
      (by
        obtain ⟨a, ha, ha0⟩ := ((T.inada_zero.eventually (eventually_gt_atTop
          (β⁻¹ - (1 - δ)))).and self_mem_nhdsWithin).exists
        exact ⟨a, ha0, by linarith⟩)
      (by
        obtain ⟨b, hb, hb0⟩ := ((T.inada_top.eventually (gt_mem_nhds hy)).and
          (eventually_gt_atTop 0)).exists
        exact ⟨b, hb0, by linarith⟩)
    refine ⟨k, ⟨hk, by linarith⟩, fun k' hk'' => ?_⟩
    exact huniq k' ⟨hk''.1, by linarith [hk''.2]⟩

/-- LS, (15.3.1), p. 636: for `μ ≥ 0`, `σ ≥ 0`, `β ∈ (0, 1)` and `δ ≥ 0` there is a unique
`K̂* > 0` with `(1 + μ)^σ = β[f′(K̂*) + 1 − δ]`. -/
theorem eq_15_3_1 (T : Tech) {β δ σ μ : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ)
    (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) :
    ∃! k, 0 < k ∧ (1 + μ) ^ σ = β * (T.df k + 1 - δ) := by
  have h1 : 1 ≤ (1 + μ) ^ σ := Real.one_le_rpow (by linarith) hσ
  have hy : 0 < (1 + μ) ^ σ / β - (1 - δ) := by
    have : 1 < (1 + μ) ^ σ / β := by rw [lt_div_iff₀ hβ]; linarith
    linarith
  have hiff : ∀ k, (1 + μ) ^ σ = β * (T.df k + 1 - δ) ↔
      -T.df k = -((1 + μ) ^ σ / β - (1 - δ)) := fun k => by
    constructor <;> intro h
    · rw [h]; field_simp; ring
    · have : T.df k = (1 + μ) ^ σ / β - (1 - δ) := by linarith
      rw [this]; field_simp; ring
  obtain ⟨k, ⟨hk, hk'⟩, huniq⟩ := basics_exists_unique_root (g := fun k => -T.df k)
    (T.df_cont.neg) T.df_anti.neg (y := -((1 + μ) ^ σ / β - (1 - δ)))
    (by
      obtain ⟨a, ha, ha0⟩ := ((T.inada_zero.eventually (eventually_gt_atTop
        ((1 + μ) ^ σ / β - (1 - δ)))).and self_mem_nhdsWithin).exists
      exact ⟨a, ha0, by linarith⟩)
    (by
      obtain ⟨b, hb, hb0⟩ := ((T.inada_top.eventually (gt_mem_nhds hy)).and
        (eventually_gt_atTop 0)).exists
      exact ⟨b, hb0, by linarith⟩)
  exact ⟨k, ⟨hk, (hiff k).2 hk'⟩, fun k' hk'' => huniq k' ⟨hk''.1, (hiff k').1 hk''.2⟩⟩

/-- LS, p. 636: **comparative statics in `β`.** A more patient economy (`β₁ < β₂`) has a higher
steady-state ratio `K̂*` in (15.3.1). -/
theorem exog_cs_beta (T : Tech) {β₁ β₂ δ σ μ k₁ k₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ < β₂)
    (hμ : 0 ≤ μ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (h₁ : (1 + μ) ^ σ = β₁ * (T.df k₁ + 1 - δ))
    (h₂ : (1 + μ) ^ σ = β₂ * (T.df k₂ + 1 - δ)) : k₁ < k₂ := by
  have hpos : 0 < (1 + μ) ^ σ := Real.rpow_pos_of_pos (by linarith) σ
  have hR1 : 0 < T.df k₁ + 1 - δ := pos_of_mul_pos_right (h₁ ▸ hpos) hβ₁.le
  have : T.df k₂ < T.df k₁ := by nlinarith
  exact (StrictAntiOn.lt_iff_gt T.df_anti hk₂ hk₁).1 this

/-- LS, p. 636: **comparative statics in `σ`.** With positive growth `μ > 0`, a higher
willingness to substitute (`σ₂ < σ₁`, lower `σ`) gives a higher `K̂*`. -/
theorem exog_cs_sigma (T : Tech) {β δ σ₁ σ₂ μ k₁ k₂ : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (hσ : σ₂ < σ₁) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (h₁ : (1 + μ) ^ σ₁ = β * (T.df k₁ + 1 - δ))
    (h₂ : (1 + μ) ^ σ₂ = β * (T.df k₂ + 1 - δ)) : k₁ < k₂ := by
  have hlt : (1 + μ) ^ σ₂ < (1 + μ) ^ σ₁ := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hσ
  have : T.df k₂ < T.df k₁ := by
    rw [h₁, h₂] at hlt
    have := (mul_lt_mul_iff_of_pos_left hβ).1 hlt
    linarith
  exact (StrictAntiOn.lt_iff_gt T.df_anti hk₂ hk₁).1 this

/-- LS, p. 636: **comparative statics in `δ`.** A more durable capital stock (`δ₂ < δ₁`) gives a
higher `K̂*`. -/
theorem exog_cs_delta (T : Tech) {β δ₁ δ₂ σ μ k₁ k₂ : ℝ} (hβ : 0 < β) (hδ : δ₂ < δ₁)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (h₁ : (1 + μ) ^ σ = β * (T.df k₁ + 1 - δ₁))
    (h₂ : (1 + μ) ^ σ = β * (T.df k₂ + 1 - δ₂)) : k₁ < k₂ := by
  have : T.df k₂ < T.df k₁ := by
    have := h₁.symm.trans h₂
    have := mul_left_cancel₀ hβ.ne' this
    linarith
  exact (StrictAntiOn.lt_iff_gt T.df_anti hk₂ hk₁).1 this

/-- LS, (15.3.2), p. 636: the marginal product of labour in `F(K, A_tL)` is
`w_t = F₂(K_t, X_t)A_t`. -/
theorem eq_15_3_2 (T : Tech) {K A L : ℝ} (hK : 0 < K) (hA : 0 < A) (hL : 0 < L) :
    HasDerivAt (fun L => crsF T.f K (A * L))
      ((T.f (K / (A * L)) - T.df (K / (A * L)) * (K / (A * L))) * A) L := by
  have h := (eq_15_2_5b T hK (mul_pos hA hL)).comp L ((hasDerivAt_id' L).const_mul A)
  rw [mul_one] at h
  exact h

/-- LS, p. 636: **factor payments exhaust output**: `r_tK_t + w_tL = F(K_t, A_tL)` with
`r_t = f′(K̂_t)` and `w_t = F₂A_t`. -/
theorem exog_factor_exhaustion (T : Tech) {K A L : ℝ} (hA : 0 < A) (hL : 0 < L) :
    T.df (K / (A * L)) * K +
      ((T.f (K / (A * L)) - T.df (K / (A * L)) * (K / (A * L))) * A) * L =
      crsF T.f K (A * L) := by
  rw [eq_15_2_3 T (mul_pos hA hL)]
  ring

/-- LS, p. 636: **`A` cannot be a paid factor.** The marginal product of `A` in `F(K, AL)` is
`F₂L`; paying `K`, `L` and `A` their marginal products costs `F + F₂AL > F`. -/
theorem exog_A_factor_overpay (T : Tech) {K A L : ℝ} (hK : 0 < K) (hA : 0 < A) (hL : 0 < L) :
    HasDerivAt (fun A => crsF T.f K (A * L))
      ((T.f (K / (A * L)) - T.df (K / (A * L)) * (K / (A * L))) * L) A ∧
    crsF T.f K (A * L) < T.df (K / (A * L)) * K +
      ((T.f (K / (A * L)) - T.df (K / (A * L)) * (K / (A * L))) * A) * L +
      ((T.f (K / (A * L)) - T.df (K / (A * L)) * (K / (A * L))) * L) * A := by
  refine ⟨?_, ?_⟩
  · have h := (eq_15_2_5b T hK (mul_pos hA hL)).comp A ((hasDerivAt_id' A).mul_const L)
    rw [one_mul] at h
    exact h
  · rw [exog_factor_exhaustion T hA hL]
    have := exog_wage_pos T (div_pos hK (mul_pos hA hL))
    have : 0 < (T.f (K / (A * L)) - T.df (K / (A * L)) * (K / (A * L))) * L * A :=
      mul_pos (mul_pos (by linarith) hL) hA
    linarith

/-- LS, p. 636: **the exogenous-growth balanced path is Pareto optimal.** With
`X_t = A₀γᵗL`, `γ = 1 + μ > 0`, finite utility `βγ^{1−σ} < 1` and `K̂* > 0` solving (15.3.1),
the path `K_t = K̂*X_t` is catching-up optimal for the planner
`max ∑βᵗu(C_t)`, `C_t = F(K_t, X_t) + (1 − δ)K_t − K_{t+1} > 0`. -/
theorem exog_bgp_optimal (T : Tech) {σ β δ γ A0 L k : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β)
    (hγ : 0 < γ) (hfin : β * γ ^ (1 - σ) < 1) (hk : 0 < k)
    (heq : γ ^ σ = β * (T.df k + 1 - δ)) (hA0 : 0 < A0) (hL : 0 < L) :
    let X : ℕ → ℝ := fun t => A0 * γ ^ t * L
    let G : ℕ → Set (ℝ × ℝ) := fun t =>
      {x | 0 < x.1 ∧ 0 < x.2 ∧ x.2 < crsF T.f x.1 (X t) + (1 - δ) * x.1}
    let F : ℕ → ℝ → ℝ → ℝ := fun t K K' => lsU σ (crsF T.f K (X t) + (1 - δ) * K - K')
    let Ks : ℕ → ℝ := fun t => k * X t
    (∀ t, (Ks t, Ks (t + 1)) ∈ G t) ∧
    ∀ x : ℕ → ℝ, x 0 = Ks 0 → (∀ t, (x t, x (t + 1)) ∈ G t) → ∀ ε > 0, ∀ᶠ N in atTop,
      ∑ t ∈ Finset.range N, β ^ t * F t (x t) (x (t + 1)) ≤
        ∑ t ∈ Finset.range N, β ^ t * F t (Ks t) (Ks (t + 1)) + ε := by
  intro X G F Ks
  have hX : ∀ t, 0 < X t := fun t => by positivity
  set R := T.df k + 1 - δ with hR
  have hγs : 0 < γ ^ σ := Real.rpow_pos_of_pos hγ σ
  have hγR : γ < R := by
    have h1 : γ ^ (1 - σ) = γ / γ ^ σ := by rw [Real.rpow_sub hγ, Real.rpow_one]
    rw [h1, heq] at hfin
    have hR0 : 0 < R := by
      by_contra hc; push Not at hc
      nlinarith
    rw [mul_div_assoc', div_lt_one (by positivity)] at hfin
    nlinarith
  have hw := exog_wage_pos T hk
  set c0 := T.f k + (1 - δ) * k - γ * k with hc0def
  have hc0 : 0 < c0 := by
    have : 0 < k * (R - γ) := mul_pos hk (by linarith)
    simp only [hc0def]
    rw [hR] at this
    nlinarith
  have hXs : ∀ t, X (t + 1) = γ * X t := fun t => by simp only [X, pow_succ]; ring
  have hcrs : ∀ t, crsF T.f (Ks t) (X t) = T.f k * X t := fun t => by
    simp only [crsF, Ks]
    rw [mul_div_cancel_right₀ k (hX t).ne']
    ring
  have hcons : ∀ t, crsF T.f (Ks t) (X t) + (1 - δ) * Ks t - Ks (t + 1) = c0 * X t :=
    fun t => by
      rw [hcrs t]
      simp only [Ks, hXs t, hc0def]
      ring
  have hcpos : ∀ t, 0 < c0 * X t := fun t => mul_pos hc0 (hX t)
  set m : ℕ → ℝ := fun t => (c0 * X t) ^ (-σ) with hm
  have hm1 : ∀ t, m (t + 1) = γ ^ (-σ) * m t := fun t => by
    simp only [hm, hXs t]
    rw [show c0 * (γ * X t) = γ * (c0 * X t) by ring, Real.mul_rpow hγ.le (hcpos t).le]
  have hgs : β * R * γ ^ (-σ) = 1 := by
    rw [Real.rpow_neg hγ.le, heq]
    have : 0 < β * R := by rw [← heq]; exact hγs
    have hR0 : 0 < R := pos_of_mul_pos_right this hβ.le
    field_simp
  refine ⟨fun t => ⟨mul_pos hk (hX t), mul_pos hk (hX (t + 1)), ?_⟩, ?_⟩
  · have := hcons t
    simp only at this ⊢
    linarith [hcpos t]
  refine basics_tv_sufficient (E := ℝ) hβ.le
    (p := fun t => (m t * R) • LinearMap.id) (q := fun t => (-m t) • LinearMap.id)
    (fun t a b hab => ?_) (fun t v => ?_) (fun x hx0 hx t => ?_) ?_
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, F]
    obtain ⟨ha, _, hab⟩ := hab
    simp only at ha hab
    have hu := basics_lsU_le hσ (hcpos t) (by linarith :
      0 < crsF T.f a (X t) + (1 - δ) * a - b)
    have hs := basics_crs_supergradient T (mul_pos hk (hX t)) (hX t) ha (hX t)
    rw [sub_self, mul_zero, add_zero] at hs
    have hkX : Ks t / X t = k := by
      have := (hX t).ne'
      simp only [Ks]; field_simp
    simp only [Ks] at hs hkX
    rw [hkX] at hs
    rw [hcons t]
    have hmpos : 0 < (c0 * X t) ^ (-σ) := Real.rpow_pos_of_pos (hcpos t) _
    have := mul_le_mul_of_nonneg_left hs hmpos.le
    have e : crsF T.f (k * X t) (X t) = c0 * X t + Ks (t + 1) - (1 - δ) * Ks t := by
      have := hcons t; simp only [Ks] at this ⊢; linarith
    simp only [Ks] at e
    rw [e] at this
    simp only [hm, Ks, hR]
    nlinarith
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    rw [hm1]
    linear_combination (m t * v) * hgs
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have hxt : 0 < x t := by
      rcases t with _ | t
      · rw [hx0]; exact mul_pos hk (hX 0)
      · exact (hx t).2.1
    have hR0 : 0 < R := by linarith
    exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (hcpos t) _).le hR0.le) hxt.le
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have hr0 : 0 ≤ β * γ ^ (-σ) * γ := by positivity
    have hr1 : β * γ ^ (-σ) * γ < 1 := by
      have : β * γ ^ (-σ) * γ = γ / R := by
        have hR0 : 0 < R := by linarith
        rw [eq_div_iff hR0.ne']; linear_combination γ * hgs
      rw [this, div_lt_one (by linarith)]; exact hγR
    have hmt : ∀ t, m t = m 0 * (γ ^ (-σ)) ^ t := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [hm1, ih, pow_succ]; ring
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
      (m 0 * R * (k * X 0))
    rw [mul_zero] at hlim
    refine hlim.congr fun t => ?_
    rw [hmt t]
    have hKt : Ks t = k * X 0 * γ ^ t := by simp only [Ks, X]; ring
    rw [hKt, mul_pow, mul_pow]
    ring

end LS.EconomicGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Externality from spillovers

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §15.4 (pp. 637–638):
Romer (1986)/Frankel (1962) spillovers `X_t = K̄_tL`, `K̄_t = K_t/L`.

* **Equilibrium growth** (15.4.1): with `K̂_t = 1`, (15.2.9) gives a time-invariant growth factor;
  any consumption path satisfying it grows at `[β(f′(1) + 1 − δ)]^{1/σ}` from `t = 0`, with no
  transition dynamics (`eq_15_4_1`). Growth is positive iff `β[f′(1) + 1 − δ] > 1`
  (`spill_growth_pos_iff`); the book's `≥ 1` gives only nonnegative growth
  (`spill_printed_growth_false`).
* **The equilibrium is an equilibrium**: taking the spillover path `K̄_t = k₀γᵗ` as given, the
  agent's choice `k_t = K̄_t` is catching-up optimal in his problem
  `c_t + k_{t+1} = K̄_tf(k_t/K̄_t) + (1 − δ)k_t` (`spill_equilibrium`).
* **Social return** (15.4.2): `dF(K, (K/L)L)/dK = F₁ + F₂ = f(1)` (`eq_15_4_2`), and the
  planner's resource constraint is `C_t + K_{t+1} = [f(1) + 1 − δ]K_t` (`spill_planner_resource`).
* **Planner growth** (15.4.3): the AK path at `[β(f(1) + 1 − δ)]^{1/σ}` is optimal
  (`eq_15_4_3`), and it exceeds equilibrium growth since `f(1) > f′(1)`
  (`spill_planner_gt_equilibrium`).
-/

namespace LS.EconomicGrowth

open Filter Topology

/-- LS, (15.4.1), p. 637: with spillovers `K̂_t = K_t/(K̄_tL) = 1`, and (15.2.9) holding every
period with `σ > 0` and `c_t > 0`, consumption grows at the constant factor
`γ = [β(f′(1) + 1 − δ)]^{1/σ}` from `t = 0`: `c_t = c₀γᵗ`, whatever the initial capital. -/
theorem eq_15_4_1 (T : Tech) {σ β δ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) {K : ℕ → ℝ}
    (hK : ∀ t, 0 < K t) {c : ℕ → ℝ} (hc : ∀ t, 0 < c t)
    (heul : ∀ t, (c (t + 1) / c t) ^ σ =
      β * (T.df (K (t + 1) / (K (t + 1) / L * L)) + 1 - δ)) :
    (∀ t, K t / (K t / L * L) = 1) ∧
      ∀ t, c t = c 0 * ((β * (T.df 1 + 1 - δ)) ^ (1 / σ)) ^ t := by
  have hK1 : ∀ t, K t / (K t / L * L) = 1 := fun t => by
    rw [div_mul_cancel₀ _ hL.ne', div_self (hK t).ne']
  refine ⟨hK1, fun t => ?_⟩
  have hstep : ∀ t, c (t + 1) = c t * (β * (T.df 1 + 1 - δ)) ^ (1 / σ) := fun t => by
    have h := heul t
    rw [hK1] at h
    have hq : 0 < c (t + 1) / c t := div_pos (hc (t + 1)) (hc t)
    have : c (t + 1) / c t = (β * (T.df 1 + 1 - δ)) ^ (1 / σ) := by
      rw [← h, one_div, Real.rpow_rpow_inv hq.le hσ.ne']
    rw [div_eq_iff (hc t).ne'] at this
    linarith [this]
  induction t with
  | zero => simp
  | succ t ih => rw [hstep t, ih, pow_succ]; ring

/-- LS, p. 637: for `x = β[f′(1) + 1 − δ] > 0` and `σ > 0`, the growth factor `x^{1/σ}` exceeds
one iff `x > 1`, and is at least one iff `x ≥ 1`. -/
theorem spill_growth_pos_iff {x σ : ℝ} (hx : 0 < x) (hσ : 0 < σ) :
    (1 < x ^ (1 / σ) ↔ 1 < x) ∧ (1 ≤ x ^ (1 / σ) ↔ 1 ≤ x) := by
  have he : 0 < 1 / σ := by positivity
  refine ⟨⟨fun h => ?_, fun h => Real.one_lt_rpow h he⟩,
    ⟨fun h => ?_, fun h => Real.one_le_rpow h he.le⟩⟩
  · by_contra h'
    push Not at h'
    exact absurd h (not_lt.2 (Real.rpow_le_one hx.le h' he.le))
  · by_contra h'
    push Not at h'
    exact absurd h (not_le.2 (Real.rpow_lt_one hx.le h' he))

/-- LS, p. 637, **printed claim corrected**: "to ensure a positive growth rate, we require
`β[f′(1) + 1 − δ] ≥ 1`". At equality growth is zero: with Cobb–Douglas `f(K̂) = K̂^{1/2}`
(`f′(1) = 1/2`), `δ = 0`, `β = 2/3`, `β[f′(1) + 1 − δ] = 1` and the growth factor is exactly `1`
for every `σ`. -/
theorem spill_printed_growth_false (σ : ℝ) :
    let T := cdTech (1 / 2) (by norm_num) (by norm_num)
    1 ≤ (2 / 3 : ℝ) * (T.df 1 + 1 - 0) ∧
      ¬ 1 < ((2 / 3 : ℝ) * (T.df 1 + 1 - 0)) ^ (1 / σ) := by
  intro T
  have h : (2 / 3 : ℝ) * (T.df 1 + 1 - 0) = 1 := by
    simp only [T, (cdTech_f _ _ _).2, Real.one_rpow]
    norm_num
  rw [h, Real.one_rpow]
  exact ⟨le_rfl, lt_irrefl 1⟩

/-- LS, p. 638: **the spillover balanced path is a competitive equilibrium.** Take the spillover
path `K̄_t = k₀γᵗ` (one unit of labour per agent) with `γ^σ = β[f′(1) + 1 − δ]` (15.4.1) and
finite utility `βγ^{1−σ} < 1`. In the agent's problem
`max ∑βᵗu(c_t)`, `c_t = K̄_tf(k_t/K̄_t) + (1 − δ)k_t − k_{t+1} > 0`, with `K̄` taken as given, the
choice `k_t = K̄_t` is feasible and catching-up optimal; so the private return is
`f′(1) + 1 − δ`. -/
theorem spill_equilibrium (T : Tech) {σ β δ γ k0 : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β) (hγ : 0 < γ)
    (hfin : β * γ ^ (1 - σ) < 1) (heq : γ ^ σ = β * (T.df 1 + 1 - δ)) (hk0 : 0 < k0) :
    let Kbar : ℕ → ℝ := fun t => k0 * γ ^ t * 1
    let G : ℕ → Set (ℝ × ℝ) := fun t =>
      {x | 0 < x.1 ∧ 0 < x.2 ∧ x.2 < crsF T.f x.1 (Kbar t) + (1 - δ) * x.1}
    let F : ℕ → ℝ → ℝ → ℝ := fun t k k' => lsU σ (crsF T.f k (Kbar t) + (1 - δ) * k - k')
    let ks : ℕ → ℝ := fun t => 1 * Kbar t
    (∀ t, (ks t, ks (t + 1)) ∈ G t) ∧
    ∀ x : ℕ → ℝ, x 0 = ks 0 → (∀ t, (x t, x (t + 1)) ∈ G t) → ∀ ε > 0, ∀ᶠ N in atTop,
      ∑ t ∈ Finset.range N, β ^ t * F t (x t) (x (t + 1)) ≤
        ∑ t ∈ Finset.range N, β ^ t * F t (ks t) (ks (t + 1)) + ε :=
  exog_bgp_optimal T hσ hβ hγ hfin one_pos heq hk0 one_pos

/-- LS, (15.4.2), p. 637: **the social return to capital** is
`dF(K, (K/L)L)/dK = F₁(K, K) + F₂(K, K) = f(1)`. -/
theorem eq_15_4_2 (T : Tech) {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    HasDerivAt (fun K => crsF T.f K (K / L * L)) (T.f 1) K ∧
      T.df (K / K) + (T.f (K / K) - T.df (K / K) * (K / K)) = T.f 1 := by
  refine ⟨?_, by rw [div_self hK.ne']; ring⟩
  have h : HasDerivAt (fun K : ℝ => K * T.f 1) (T.f 1) K := by
    simpa using (hasDerivAt_id' K).mul_const (T.f 1)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hK] with y hy
  simp only [crsF]
  rw [div_mul_cancel₀ _ hL.ne', div_self hy.ne']

/-- LS, p. 638: the planner's resource constraint with the spillover internalised,
`F(K, (K/L)L) + (1 − δ)K = [f(1) + 1 − δ]K`. -/
theorem spill_planner_resource (T : Tech) {K L δ : ℝ} (hK : 0 < K) (hL : 0 < L) :
    crsF T.f K (K / L * L) + (1 - δ) * K = (T.f 1 + 1 - δ) * K := by
  simp only [crsF]
  rw [div_mul_cancel₀ _ hL.ne', div_self hK.ne']
  ring

/-- LS, (15.4.3), p. 638: **planner growth.** With `R_s = f(1) + 1 − δ > 0`, a growth factor
`γ > 0` with `γ^σ = βR_s` and `γ < R_s` (finite utility), the AK path `K_t = K₀γᵗ` is feasible
and catching-up optimal for `max ∑βᵗu(C_t)`, `C_t = R_sK_t − K_{t+1}`. -/
theorem eq_15_4_3 (T : Tech) {σ β δ γ K0 : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β)
    (hR : 0 < T.f 1 + 1 - δ) (hγ : 0 < γ) (hγσ : γ ^ σ = β * (T.f 1 + 1 - δ))
    (hγR : γ < T.f 1 + 1 - δ) (hK0 : 0 < K0) :
    (∀ t, ((fun t : ℕ => K0 * γ ^ t) t, (fun t : ℕ => K0 * γ ^ t) (t + 1)) ∈
      akG (T.f 1 + 1 - δ) 1) ∧
    DPExtensions.EulerTransversality.CatchingUp (akG (T.f 1 + 1 - δ) 1)
      (akF σ (T.f 1 + 1 - δ) 1) β (fun t : ℕ => K0 * γ ^ t) :=
  basics_ak_optimal hσ hβ hR one_pos hγ (by rw [div_one]; exact hγσ) (by linarith) hK0

/-- LS, p. 638: **the planner grows faster than the market.** Since `f(1) > f′(1)` (the wage
`F₂(1, 1) = f(1) − f′(1)` is positive), `[β(f(1) + 1 − δ)]^{1/σ} > [β(f′(1) + 1 − δ)]^{1/σ}`
whenever `β(f′(1) + 1 − δ) > 0` and `σ > 0`. -/
theorem spill_planner_gt_equilibrium (T : Tech) {σ β δ : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (hpos : 0 < β * (T.df 1 + 1 - δ)) :
    T.df 1 < T.f 1 ∧
      (β * (T.df 1 + 1 - δ)) ^ (1 / σ) < (β * (T.f 1 + 1 - δ)) ^ (1 / σ) := by
  have hw := exog_wage_pos T one_pos
  rw [one_mul] at hw
  refine ⟨by linarith, Real.rpow_lt_rpow hpos.le ?_ (by positivity)⟩
  nlinarith

end LS.EconomicGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# All factors reproducible: the one-sector model

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §15.5.1 (pp. 639–640):
human capital `X_t` is produced like physical capital, with depreciation rates `δ_X`, `δ_K`.

* **Equal returns** (15.5.3): `F₁ − δ_K = F₂ − δ_X` reads `f(K̂) − (1 + K̂)f′(K̂) = δ_X − δ_K`
  (`repro_returns_equal`). Footnote 5: the left side is strictly increasing (`repro_lhs_strictMono`,
  proved from concavity, without `f″`), tends to `−∞` at `0` and `+∞` at `∞`, so (15.5.3) has a
  unique root (`eq_15_5_3`); the alternative expression `(1 + X̂)g′(X̂) − g(X̂)` with
  `F = Kg(X/K)` is the same function (`fn_5_g`).
* **Growth** (15.5.4) (`eq_15_5_4`), and footnote 6: with `F(K, X) = F̃(2K, 2X)`, `K̂* = 1` and
  `δ_K = δ_X`, (15.5.4) equals the planner's (15.4.3) for `F̃` (`fn_6`).
* **Pareto optimality** (p. 640): the balanced path `K_t = K̂*X_t`, `X_t = X₀γᵗ` with
  `γ^σ = β(f′(K̂*) + 1 − δ_K)` and `βγ^{1−σ} < 1` is catching-up optimal for the planner
  `C_t + K_{t+1} + X_{t+1} = F(K_t, X_t) + (1 − δ_K)K_t + (1 − δ_X)X_t` (`repro_bgp_optimal`),
  from `euler_tvc_sufficient` on `ℝ × ℝ`.
-/

namespace LS.EconomicGrowth

open Filter Topology

/-- LS, p. 639: equality of the net returns `F₁ − δ_K = F₂ − δ_X`, with (15.2.5), is (15.5.3):
`f(K̂) − (1 + K̂)f′(K̂) = δ_X − δ_K`. -/
theorem repro_returns_equal (T : Tech) {k δK δX : ℝ} :
    T.df k - δK = (T.f k - T.df k * k) - δX ↔ T.f k - (1 + k) * T.df k = δX - δK := by
  constructor <;> intro h <;> linarith

/-- LS, footnote 5, p. 639: the left side of (15.5.3), `f(K̂) − (1 + K̂)f′(K̂) = F₂ − F₁`, is
strictly increasing (the wage rises and the rental falls with `K̂`). -/
theorem repro_lhs_strictMono (T : Tech) :
    StrictMonoOn (fun k => T.f k - (1 + k) * T.df k) (Set.Ioi 0) := by
  intro a ha b hb hab
  have h1 := basics_wage_strictMono T ha hb hab
  have h2 := T.df_anti ha hb hab
  simp only at h1 ⊢
  linarith

/-- LS, (15.5.3) and footnote 5, p. 639: for any depreciation rates there is a unique `K̂* > 0`
with `f(K̂*) − (1 + K̂*)f′(K̂*) = δ_X − δ_K`. -/
theorem eq_15_5_3 (T : Tech) (δK δX : ℝ) :
    ∃! k, 0 < k ∧ T.f k - (1 + k) * T.df k = δX - δK := by
  refine basics_exists_unique_root (fun k hk => ?_) (repro_lhs_strictMono T) ?_ ?_
  · exact ((basics_f_cont T k hk).sub (((continuousWithinAt_const).add
      continuousWithinAt_id).mul (T.df_cont k hk)))
  · obtain ⟨a, ha, ha1⟩ := ((T.inada_zero.eventually (eventually_gt_atTop
      (T.f 1 - 1 * T.df 1 - (δX - δK)))).and
        (Ioo_mem_nhdsGT one_pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo 0 1)).exists
    refine ⟨a, ha1.1, ?_⟩
    have := basics_wage_strictMono T ha1.1 (Set.mem_Ioi.2 one_pos) ha1.2
    simp only at this ⊢
    linarith
  · have hlim : Tendsto (fun k => (T.f k - k * T.df k) + -T.df k) atTop atTop := by
      have := T.wage_top.atTop_add T.inada_top.neg
      simpa using this
    obtain ⟨b, hb, hb0⟩ := ((hlim.eventually (eventually_gt_atTop (δX - δK))).and
      (eventually_gt_atTop 0)).exists
    refine ⟨b, hb0, ?_⟩
    linarith

/-- LS, footnote 5, p. 639: writing `F(K, X) = Kg(X̂)`, `X̂ = X/K`, so `g(y) = yf(1/y)`, the left
side of (15.5.3) is `(1 + X̂)g′(X̂) − g(X̂)` at `X̂ = 1/K̂`. -/
theorem fn_5_g (T : Tech) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => y * T.f (1 / y)) (T.f (1 / y) - T.df (1 / y) / y) y ∧
      (1 + y) * (T.f (1 / y) - T.df (1 / y) / y) - y * T.f (1 / y) =
        T.f (1 / y) - (1 + 1 / y) * T.df (1 / y) := by
  refine ⟨?_, by field_simp; ring⟩
  have hin : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / y ^ 2)) y := by
    have := hasDerivAt_inv hy.ne'
    simpa [one_div] using this
  have hc := (T.hasDerivAt (1 / y) (by positivity)).comp y hin
  have h := (hasDerivAt_id' y).mul hc
  have e : 1 * (T.f ∘ fun x : ℝ => 1 / x) y + y * (T.df (1 / y) * -(1 / y ^ 2)) =
      T.f (1 / y) - T.df (1 / y) / y := by simp only [Function.comp_apply]; field_simp; ring
  rw [e] at h
  exact h

/-- LS, (15.5.4), p. 640: substituting `f′(K̂*)` from (15.5.3) into (15.2.9),
`β[f′(K̂*) + 1 − δ_K] = β[f(K̂*)/(1 + K̂*) + 1 − (δ_X + K̂*δ_K)/(1 + K̂*)]`. -/
theorem eq_15_5_4 (T : Tech) {k δK δX β : ℝ} (hk : 0 < k)
    (h : T.f k - (1 + k) * T.df k = δX - δK) :
    β * (T.df k + 1 - δK) = β * (T.f k / (1 + k) + 1 - (δX + k * δK) / (1 + k)) := by
  have hk1 : (1 + k) ≠ 0 := by positivity
  have : T.df k = (T.f k - δX + δK) / (1 + k) := by
    rw [eq_div_iff hk1]; linarith
  rw [this]
  field_simp
  ring

/-- LS, footnote 6, p. 640: if `F(K, X) = F̃(2K, 2X)` (both constant-returns, `F = Xf(K/X)`,
`F̃ = Xf̃(K/X)`) then `f = 2f̃`; and with `K̂* = 1` and `δ_K = δ_X = δ` the one-sector growth
rate (15.5.4) equals the spillover planner's (15.4.3) for `f̃`. -/
theorem fn_6 {f ft : ℝ → ℝ} (hF : ∀ K X, 0 < X → crsF f K X = crsF ft (2 * K) (2 * X))
    {δ β : ℝ} :
    (∀ k, f k = 2 * ft k) ∧
      β * (f 1 / (1 + 1) + 1 - (δ + 1 * δ) / (1 + 1)) = β * (ft 1 + 1 - δ) := by
  have hf : ∀ k, f k = 2 * ft k := fun k => by
    have := hF k 1 one_pos
    simp only [crsF] at this
    rw [div_one, one_mul, mul_div_mul_left _ _ (two_ne_zero), div_one] at this
    linarith
  refine ⟨hf, ?_⟩
  rw [hf 1]
  ring

/-- LS, p. 640: **the one-sector balanced path is Pareto optimal.** With `K̂* = k > 0` solving
(15.5.3), `γ > 0` with `γ^σ = β(f′(k) + 1 − δ_K)` and `βγ^{1−σ} < 1`, the path
`(K_t, X_t) = (kX₀γᵗ, X₀γᵗ)` is feasible and catching-up optimal for
`max ∑βᵗu(C_t)`, `C_t = F(K_t, X_t) + (1 − δ_K)K_t + (1 − δ_X)X_t − K_{t+1} − X_{t+1} > 0`. -/
theorem repro_bgp_optimal (T : Tech) {σ β δK δX γ k X0 : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β)
    (hγ : 0 < γ) (hfin : β * γ ^ (1 - σ) < 1) (hk : 0 < k)
    (h553 : T.f k - (1 + k) * T.df k = δX - δK) (heq : γ ^ σ = β * (T.df k + 1 - δK))
    (hX0 : 0 < X0) :
    let G : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {x | 0 < x.1.1 ∧ 0 < x.1.2 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
      x.2.1 + x.2.2 < crsF T.f x.1.1 x.1.2 + (1 - δK) * x.1.1 + (1 - δX) * x.1.2}
    let F : ℝ × ℝ → ℝ × ℝ → ℝ := fun x x' =>
      lsU σ (crsF T.f x.1 x.2 + (1 - δK) * x.1 + (1 - δX) * x.2 - x'.1 - x'.2)
    let xs : ℕ → ℝ × ℝ := fun t => (k * (X0 * γ ^ t), X0 * γ ^ t)
    (∀ t, (xs t, xs (t + 1)) ∈ G) ∧ DPExtensions.EulerTransversality.CatchingUp G F β xs := by
  intro G F xs
  set R := T.df k + 1 - δK with hR
  obtain ⟨hγR, hR0, hgs⟩ := basics_gamma_lt hβ hγ hfin heq
  have hRX : T.f k - T.df k * k + 1 - δX = R := by simp only [hR]; linarith
  set X : ℕ → ℝ := fun t => X0 * γ ^ t with hXdef
  have hX : ∀ t, 0 < X t := fun t => by positivity
  have hXs : ∀ t, X (t + 1) = γ * X t := fun t => by simp only [X, pow_succ]; ring
  set cb := (1 + k) * (R - γ) with hcb
  have hcb0 : 0 < cb := mul_pos (by linarith) (by linarith)
  have hcons : ∀ t, crsF T.f (k * X t) (X t) + (1 - δK) * (k * X t) + (1 - δX) * X t -
      k * X (t + 1) - X (t + 1) = cb * X t := fun t => by
    simp only [crsF]
    rw [mul_div_cancel_right₀ k (hX t).ne', hXs t]
    simp only [hcb, hR]
    linear_combination X t * h553
  have hcpos : ∀ t, 0 < cb * X t := fun t => mul_pos hcb0 (hX t)
  set m : ℕ → ℝ := fun t => (cb * X t) ^ (-σ) with hm
  have hm1 : ∀ t, m (t + 1) = γ ^ (-σ) * m t := fun t => by
    simp only [hm, hXs t]
    rw [show cb * (γ * X t) = γ * (cb * X t) by ring, Real.mul_rpow hγ.le (hcpos t).le]
  have hmpos : ∀ t, 0 < m t := fun t => Real.rpow_pos_of_pos (hcpos t) _
  refine ⟨fun t => ⟨mul_pos hk (hX t), hX t, mul_pos hk (hX (t + 1)), hX (t + 1), ?_⟩, ?_⟩
  · have := hcons t
    simp only [xs] at this ⊢
    linarith [hcpos t]
  refine DPExtensions.EulerTransversality.euler_tvc_sufficient hβ.le
    (p := fun t => (m t * R) • LinearMap.fst ℝ ℝ ℝ +
      (m t * (T.f k - T.df k * k + 1 - δX)) • LinearMap.snd ℝ ℝ ℝ)
    (q := fun t => (-m t) • (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ))
    (fun t a b hab => ?_) (fun t v => ?_) (fun x hx t => ?_) ?_ |>.1
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul, Prod.fst_sub, Prod.snd_sub, F, xs]
    obtain ⟨ha1, ha2, -, -, hab⟩ := hab
    simp only at ha1 ha2 hab
    have hu := basics_lsU_le hσ (hcpos t) (by linarith :
      0 < crsF T.f a.1 a.2 + (1 - δK) * a.1 + (1 - δX) * a.2 - b.1 - b.2)
    have hs := basics_crs_supergradient T (mul_pos hk (hX t)) (hX t) ha1 ha2
    rw [mul_div_cancel_right₀ k (hX t).ne'] at hs
    have := mul_le_mul_of_nonneg_left hs (hmpos t).le
    have hmt : m t = (cb * X t) ^ (-σ) := rfl
    rw [← hmt] at hu
    rw [show X0 * γ ^ (t + 1) = X (t + 1) from rfl, show X0 * γ ^ t = X t from rfl, hcons t]
    have e2 := congrArg (fun y => m t * y) (hcons t)
    simp only [hR]
    linarith
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
    rw [hm1, hRX]
    linear_combination (m t * (v.1 + v.2)) * hgs
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
    have hxt : 0 < (x t).1 ∧ 0 < (x t).2 := by
      rcases t with _ | t
      · rw [hx.1]; exact ⟨mul_pos hk (hX 0), hX 0⟩
      · exact ⟨(hx.2 t).2.2.1, (hx.2 t).2.2.2.1⟩
    rw [hRX]
    exact add_nonneg (mul_nonneg (mul_nonneg (hmpos t).le hR0.le) hxt.1.le)
      (mul_nonneg (mul_nonneg (hmpos t).le hR0.le) hxt.2.le)
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
    have hmt : ∀ t, m t = m 0 * (γ ^ (-σ)) ^ t := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [hm1, ih, pow_succ]; ring
    refine (basics_tvc_geometric hβ hγ hR0 hgs hγR (m 0 * R * ((k + 1) * X0))).congr
      fun t => ?_
    rw [hmt t, hRX]
    simp only [xs, mul_pow]
    ring

end LS.EconomicGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# All factors reproducible: the Uzawa–Lucas two-sector model

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §15.5.2 (pp. 641–643):
`C_t + K_{t+1} = K_t^α(φ_tX_t)^{1−α} + (1 − δ)K_t` (15.5.5a) and
`X_{t+1} − X_t = A(1 − φ_t)X_t` (15.5.5b).

* **Balanced growth**: the Euler equation (15.5.6) (`eq_15_5_6`); (15.5.7) (`eq_15_5_7`), so `C`
  and `K` grow at the same rate (`ul_consumption_capital_same_rate`); human capital grows at the
  same rate too (`ul_human_capital_growth`); (15.5.8) (`eq_15_5_8`); the price of human capital
  is constant (`ul_price_constant`); and (15.5.9), `1 + µ = [β(1 + A)]^{1/σ}` (`eq_15_5_9`).
* **Growth and feasibility** (p. 642): growth is positive iff `β(1 + A) > 1`
  (`ul_growth_pos_iff`; the book's `≥ 1` gives only nonnegative growth), and the feasibility
  restriction `[β(1 + A)]^{1/σ} < 1 + A` is *equivalent* to finite utility
  `β(1 + µ)^{1−σ} < 1` (`ul_feasible_iff_finite`; the book says it "also ensures" it).
* **Pareto optimality** (p. 642): for the general two-sector technology
  `C = BK^αH^{1−α} + (1 − δ)K − K′`, `H = ((1 + A)X − X′)/A = φX`, the balanced path with
  `αB(K/H)^{α−1} = A + δ`, `γ^σ = β(1 + A)`, `1 ≤ γ` and `βγ^{1−σ} < 1` is catching-up optimal
  (`ul_bgp_optimal`), from `euler_tvc_sufficient` with the Cobb–Douglas supergradient. The same
  theorem gives the Romer (1990) planner (module `Romer1990`).
-/

namespace LS.EconomicGrowth

open Filter Topology

/-- LS, (15.5.6), p. 641: the marginal product of capital in `K^α(φX)^{1−α}` is
`αK^{α−1}(φX)^{1−α}`, and the Euler equation (15.2.8) along `c_{t+1} = (1 + µ)c_t` reads
`(1 + µ)^σ = β[αK^{α−1}(φX)^{1−α} + 1 − δ]`. -/
theorem eq_15_5_6 {α σ β δ K H γ c : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hc : 0 < c) :
    HasDerivAt (fun K => K ^ α * H ^ (1 - α)) (α * K ^ (α - 1) * H ^ (1 - α)) K ∧
      (c ^ (-σ) = β * (γ * c) ^ (-σ) * (α * K ^ (α - 1) * H ^ (1 - α) + 1 - δ) ↔
        γ ^ σ = β * (α * K ^ (α - 1) * H ^ (1 - α) + 1 - δ)) := by
  refine ⟨(Real.hasDerivAt_rpow_const (Or.inl hK.ne')).mul_const _, ?_⟩
  rw [eq_15_2_9 hc (mul_pos hγ hc), mul_div_cancel_right₀ γ hc.ne']

/-- LS, (15.5.7), p. 641: dividing (15.5.5a) by `K_t` and using (15.5.6),
`C_t/K_t + K_{t+1}/K_t = [(1 + µ)^σβ⁻¹ − (1 − α)(1 − δ)]/α`. -/
theorem eq_15_5_7 {α σ β δ K H γ C K' : ℝ} (hα : 0 < α) (hβ : 0 < β) (hK : 0 < K)
    (hres : C + K' = K ^ α * H ^ (1 - α) + (1 - δ) * K)
    (h56 : γ ^ σ = β * (α * K ^ (α - 1) * H ^ (1 - α) + 1 - δ)) :
    C / K + K' / K = (γ ^ σ * β⁻¹ - (1 - α) * (1 - δ)) / α := by
  rw [Real.rpow_sub_one hK.ne'] at h56
  rw [h56]
  field_simp
  have : C + K' = K ^ α * H ^ (1 - α) + (1 - δ) * K := hres
  field_simp at this ⊢
  linear_combination α * this

/-- LS, p. 641: with `K_{t+1}/K_t = g` constant and (15.5.7) holding with the same right side in
two periods, `C_t/K_t` is constant, so consumption grows at the rate of capital. -/
theorem ul_consumption_capital_same_rate {C K : ℕ → ℝ} {g r : ℝ} (hK : ∀ t, 0 < K t)
    (hg : ∀ t, K (t + 1) = g * K t) (h57 : ∀ t, C t / K t + K (t + 1) / K t = r) :
    ∀ t, C (t + 1) = g * C t := by
  intro t
  have h1 := h57 t
  have h2 := h57 (t + 1)
  rw [hg t, mul_div_cancel_right₀ g (hK t).ne'] at h1
  rw [hg (t + 1), mul_div_cancel_right₀ g (hK (t + 1)).ne'] at h2
  have : C (t + 1) / K (t + 1) = C t / K t := by linarith
  rw [hg t, div_eq_div_iff (mul_pos (by
    have := hg t; have := hK (t + 1); have := hK t
    nlinarith [this]) (hK t)).ne' (hK t).ne'] at this
  have hg0 : 0 < g := by
    have := hg t; have h1 := hK (t + 1); have h2 := hK t
    rw [this] at h1
    exact pos_of_mul_pos_left h1 h2.le
  field_simp at this
  nlinarith [hK t]

/-- `K^{α−1}H^{1−α} = (H/K)^{1−α}`. -/
theorem ul_mpk_ratio {α K H : ℝ} (hK : 0 < K) (hH : 0 < H) :
    K ^ (α - 1) * H ^ (1 - α) = (H / K) ^ (1 - α) := by
  rw [Real.div_rpow hH.le hK.le, show α - 1 = -(1 - α) by ring, Real.rpow_neg hK.le]
  ring

/-- LS, p. 641: **human capital grows at the rate of physical capital.** If `K′ = (1 + µ)K` and
the marginal product of capital is the same in both periods with constant `φ`,
`K′^{α−1}(φX′)^{1−α} = K^{α−1}(φX)^{1−α}`, then `X′ = (1 + µ)X` (`α < 1`). -/
theorem ul_human_capital_growth {α γ φ K X K' X' : ℝ} (hα : α < 1) (hφ : 0 < φ) (hK : 0 < K)
    (hX : 0 < X) (hX' : 0 < X') (hγ : 0 < γ) (hK' : K' = γ * K)
    (hmpk : K' ^ (α - 1) * (φ * X') ^ (1 - α) = K ^ (α - 1) * (φ * X) ^ (1 - α)) :
    X' = γ * X := by
  have hK'0 : 0 < K' := hK' ▸ mul_pos hγ hK
  rw [ul_mpk_ratio hK'0 (mul_pos hφ hX'), ul_mpk_ratio hK (mul_pos hφ hX)] at hmpk
  have he : (1 - α) ≠ 0 := by linarith
  have h1 := congrArg (fun y => y ^ (1 - α)⁻¹) hmpk
  rw [Real.rpow_rpow_inv (by positivity) he, Real.rpow_rpow_inv (by positivity) he, hK'] at h1
  field_simp at h1
  linarith

/-- LS, (15.5.8), p. 642: with `X_{t+1} − X_t = A(1 − φ)X_t` and `X_{t+1} = (1 + µ)X_t`,
`1 + µ = 1 + A(1 − φ)`. -/
theorem eq_15_5_8 {A φ γ X X' : ℝ} (hX : 0 < X) (h55b : X' - X = A * (1 - φ) * X)
    (hg : X' = γ * X) : γ = 1 + A * (1 - φ) := by
  rw [hg] at h55b
  have := mul_right_cancel₀ hX.ne' (show γ * X = (1 + A * (1 - φ)) * X by linarith)
  exact this

/-- LS, p. 642: equal marginal products of human capital, `p_tA = (1 − α)K_t^α(φX_t)^{−α}`;
along a balanced path (`K` and `X` both grow by `γ > 0`, `φ` constant) the price `p_t` is
constant. -/
theorem ul_price_constant {α A φ γ K X p p' : ℝ} (hA : 0 < A) (hφ : 0 < φ) (hK : 0 < K)
    (hX : 0 < X) (hγ : 0 < γ) (hp : p * A = (1 - α) * K ^ α * (φ * X) ^ (-α))
    (hp' : p' * A = (1 - α) * (γ * K) ^ α * (φ * (γ * X)) ^ (-α)) : p' = p := by
  have e : (γ * K) ^ α * (φ * (γ * X)) ^ (-α) = K ^ α * (φ * X) ^ (-α) := by
    rw [Real.mul_rpow hγ.le hK.le, show φ * (γ * X) = γ * (φ * X) by ring,
      Real.mul_rpow hγ.le (by positivity), Real.rpow_neg hγ.le]
    have : 0 < γ ^ α := Real.rpow_pos_of_pos hγ α
    field_simp
  rw [mul_assoc, e, ← mul_assoc, ← hp] at hp'
  exact mul_right_cancel₀ hA.ne' hp'

/-- LS, (15.5.9), p. 642: with a constant price of human capital, equal returns
`p(1 + A)/p = MPK + 1 − δ` and (15.5.6) give `(1 + µ)^σ = β(1 + A)`, so for `σ > 0`,
`1 + µ = [β(1 + A)]^{1/σ}`. -/
theorem eq_15_5_9 {β σ A p mpk δ γ : ℝ} (hσ : 0 < σ) (hp : 0 < p) (hγ : 0 < γ)
    (hret : p * (1 + A) / p = mpk + 1 - δ) (h56 : γ ^ σ = β * (mpk + 1 - δ)) :
    γ ^ σ = β * (1 + A) ∧ γ = (β * (1 + A)) ^ (1 / σ) := by
  rw [mul_div_cancel_left₀ _ hp.ne'] at hret
  rw [← hret] at h56
  refine ⟨h56, ?_⟩
  rw [← h56, one_div, Real.rpow_rpow_inv hγ.le hσ.ne']

/-- LS, p. 642: the growth rate (15.5.9) is positive iff `β(1 + A) > 1`, nonnegative iff
`β(1 + A) ≥ 1` (the book: "positive as long as `β(1 + A) ≥ 1`"). -/
theorem ul_growth_pos_iff {β σ A : ℝ} (hpos : 0 < β * (1 + A)) (hσ : 0 < σ) :
    (1 < (β * (1 + A)) ^ (1 / σ) ↔ 1 < β * (1 + A)) ∧
      (1 ≤ (β * (1 + A)) ^ (1 / σ) ↔ 1 ≤ β * (1 + A)) :=
  spill_growth_pos_iff hpos hσ

/-- LS, p. 642: with `1 + µ = [β(1 + A)]^{1/σ}`, the feasibility restriction `1 + µ < 1 + A` is
equivalent to finite utility, `β(1 + µ)^{1−σ} < 1`. -/
theorem ul_feasible_iff_finite {β σ A : ℝ} (hβ : 0 < β) (hA : 0 < 1 + A) (hσ : 0 < σ) :
    (β * (1 + A)) ^ (1 / σ) < 1 + A ↔ β * ((β * (1 + A)) ^ (1 / σ)) ^ (1 - σ) < 1 := by
  set γ := (β * (1 + A)) ^ (1 / σ) with hγdef
  have hγ : 0 < γ := Real.rpow_pos_of_pos (by positivity) _
  have hγσ : γ ^ σ = β * (1 + A) := by
    rw [hγdef, one_div, Real.rpow_inv_rpow (by positivity) hσ.ne']
  have h1 : β * γ ^ (1 - σ) = γ / (1 + A) := by
    rw [Real.rpow_sub hγ, Real.rpow_one, hγσ]
    field_simp
  rw [h1, div_lt_one hA]

/-- Effective human capital in goods production, `φX = ((1 + A)X − X′)/A` by (15.5.5b). -/
noncomputable def ulH (A X X' : ℝ) : ℝ := ((1 + A) * X - X') / A

/-- The two-sector feasible set: `K, X, K′ > 0`, `X ≤ X′ ≤ (1 + A)X` (`φ ∈ [0, 1]`) and
positive consumption. -/
def ulG (B α δ A : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {x | 0 < x.1.1 ∧ 0 < x.1.2 ∧ 0 < x.2.1 ∧ x.1.2 ≤ x.2.2 ∧ x.2.2 ≤ (1 + A) * x.1.2 ∧
    x.2.1 < B * x.1.1 ^ α * (ulH A x.1.2 x.2.2) ^ (1 - α) + (1 - δ) * x.1.1}

/-- The two-sector return `u(BK^α(φX)^{1−α} + (1 − δ)K − K′)`. -/
noncomputable def ulF (σ B α δ A : ℝ) (x x' : ℝ × ℝ) : ℝ :=
  lsU σ (B * x.1 ^ α * (ulH A x.2 x'.2) ^ (1 - α) + (1 - δ) * x.1 - x'.1)

/-- `(κH)^αH^{1−α} = κ^αH`. -/
theorem ul_cd_scale {α κ H : ℝ} (hκ : 0 < κ) (hH : 0 < H) :
    (κ * H) ^ α * H ^ (1 - α) = κ ^ α * H := by
  rw [Real.mul_rpow hκ.le hH.le, mul_assoc, ← Real.rpow_add hH, show α + (1 - α) = 1 by ring,
    Real.rpow_one]

/-- LS, p. 642: **the two-sector balanced path is Pareto optimal.** Let `B > 0`, `0 < α < 1`,
`A > 0`, `A + δ > 0`, `κ > 0` with `αBκ^{α−1} = A + δ` (written `αBκ^α = (A + δ)κ`), and
`γ ≥ 1` with `γ^σ = β(1 + A)` and `βγ^{1−σ} < 1`. With `φ = (1 + A − γ)/A`,
`X_t = X₀γᵗ` and `K_t = κφX_t`, the path is feasible and catching-up optimal for
`max ∑βᵗu(C_t)`, `C_t = BK_t^α(φ_tX_t)^{1−α} + (1 − δ)K_t − K_{t+1}`. -/
theorem ul_bgp_optimal {σ β B α δ A κ γ X0 : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β) (hB : 0 < B)
    (hα0 : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hAδ : 0 < A + δ) (hκ : 0 < κ)
    (hκeq : α * B * κ ^ α = (A + δ) * κ) (hγ1 : 1 ≤ γ) (hγσ : γ ^ σ = β * (1 + A))
    (hfin : β * γ ^ (1 - σ) < 1) (hX0 : 0 < X0) :
    let xs : ℕ → ℝ × ℝ := fun t =>
      (κ * ((1 + A - γ) / A * (X0 * γ ^ t)), X0 * γ ^ t)
    (∀ t, (xs t, xs (t + 1)) ∈ ulG B α δ A) ∧
      DPExtensions.EulerTransversality.CatchingUp (ulG B α δ A) (ulF σ B α δ A) β xs := by
  intro xs
  have hγ : 0 < γ := by linarith
  obtain ⟨hγR, hR0, hgs⟩ := basics_gamma_lt hβ hγ hfin hγσ
  set φ := (1 + A - γ) / A with hφ
  have hφ0 : 0 < φ := div_pos (by linarith) hA
  set X : ℕ → ℝ := fun t => X0 * γ ^ t with hXdef
  have hX : ∀ t, 0 < X t := fun t => by positivity
  have hXs : ∀ t, X (t + 1) = γ * X t := fun t => by simp only [X, pow_succ]; ring
  have hHt : ∀ t, ulH A (X t) (X (t + 1)) = φ * X t := fun t => by
    simp only [ulH, hXs t, hφ]; field_simp
  have hH : ∀ t, 0 < φ * X t := fun t => mul_pos hφ0 (hX t)
  set w := (1 - α) * B * κ ^ α with hw
  have hκα : 0 < κ ^ α := Real.rpow_pos_of_pos hκ α
  have hw0 : 0 < w := by positivity
  set cb := B * κ ^ α + (1 - δ) * κ - γ * κ with hcb
  have hcb0 : 0 < cb := by
    have h1 : B * κ ^ α = (A + δ) * κ / α := by rw [eq_div_iff hα0.ne', ← hκeq]; ring
    have h2 : (A + δ) * κ < (A + δ) * κ / α := by
      rw [lt_div_iff₀ hα0]; nlinarith [mul_pos hAδ hκ]
    simp only [hcb]
    nlinarith
  have hY : ∀ t, B * (κ * (φ * X t)) ^ α * (φ * X t) ^ (1 - α) = B * κ ^ α * (φ * X t) :=
    fun t => by rw [mul_assoc, ul_cd_scale hκ (hH t), mul_assoc]
  have hcons : ∀ t, B * (κ * (φ * X t)) ^ α * (ulH A (X t) (X (t + 1))) ^ (1 - α) +
      (1 - δ) * (κ * (φ * X t)) - κ * (φ * X (t + 1)) = cb * (φ * X t) := fun t => by
    rw [hHt t, hY t, hXs t]
    simp only [hcb]
    ring
  have hcpos : ∀ t, 0 < cb * (φ * X t) := fun t => mul_pos hcb0 (hH t)
  set m : ℕ → ℝ := fun t => (cb * (φ * X t)) ^ (-σ) with hm
  have hm1 : ∀ t, m (t + 1) = γ ^ (-σ) * m t := fun t => by
    simp only [hm, hXs t]
    rw [show cb * (φ * (γ * X t)) = γ * (cb * (φ * X t)) by ring,
      Real.mul_rpow hγ.le (hcpos t).le]
  have hmpos : ∀ t, 0 < m t := fun t => Real.rpow_pos_of_pos (hcpos t) _
  set Lm : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + (w / A) • LinearMap.snd ℝ ℝ ℝ with hLm
  have hLapp : ∀ v : ℝ × ℝ, Lm v = v.1 + w / A * v.2 := fun v => by
    simp only [hLm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
  refine ⟨fun t => ⟨mul_pos hκ (hH t), hX t, mul_pos hκ (hH (t + 1)), ?_, ?_, ?_⟩, ?_⟩
  · simp only [xs]; rw [show X0 * γ ^ (t + 1) = X (t + 1) from rfl, hXs t]; nlinarith [hX t]
  · simp only [xs]; rw [show X0 * γ ^ (t + 1) = X (t + 1) from rfl, hXs t]; nlinarith [hX t]
  · have := hcons t
    simp only [xs]
    rw [show X0 * γ ^ (t + 1) = X (t + 1) from rfl, show X0 * γ ^ t = X t from rfl]
    linarith [hcpos t]
  refine DPExtensions.EulerTransversality.euler_tvc_sufficient hβ.le
    (p := fun t => (m t * (1 + A)) • Lm) (q := fun t => (-m t) • Lm)
    (fun t a b hab => ?_) (fun t v => ?_) (fun x hx t => ?_) ?_ |>.1
  · simp only [LinearMap.smul_apply, smul_eq_mul, hLapp, Prod.fst_sub, Prod.snd_sub, ulF, xs]
    rw [show X0 * γ ^ (t + 1) = X (t + 1) from rfl, show X0 * γ ^ t = X t from rfl, hcons t]
    obtain ⟨ha1, ha2, -, hb1, hb2, hab⟩ := hab
    set h := ulH A a.2 b.2 with hhdef
    have hh0 : 0 ≤ h := div_nonneg (by linarith) hA.le
    have hu := basics_lsU_le hσ (hcpos t) (by linarith :
      0 < B * a.1 ^ α * h ^ (1 - α) + (1 - δ) * a.1 - b.1)
    have hcd := basics_cd_supergradient hα0.le hα1.le ha1.le hh0 (mul_pos hκ (hH t)) (hH t)
    rw [ul_cd_scale hκ (hH t)] at hcd
    have hYa : B * a.1 ^ α * h ^ (1 - α) ≤ (A + δ) * a.1 + w * h := by
      have := mul_le_mul_of_nonneg_left hcd hB.le
      have e : ∀ H : ℝ, 0 < H → B * (κ ^ α * H * (α * (a.1 / (κ * H)) +
          (1 - α) * (h / H))) = (A + δ) * a.1 + w * h := by
        intro H hH0
        have hk' : α * B * κ ^ α / κ = A + δ := by rw [hκeq]; field_simp
        calc _ = (α * B * κ ^ α / κ) * a.1 + (1 - α) * B * κ ^ α * h := by
              field_simp
          _ = _ := by rw [hk']
      rw [mul_assoc, ← e _ (hH t)]
      exact this
    have hCt : cb * (φ * X t) = (1 + A) * (κ * (φ * X t)) + w * (φ * X t) -
        κ * (φ * X (t + 1)) := by
      rw [hXs t]; simp only [hcb, hw]; linear_combination (φ * X t) * hκeq
    have hhd : h - φ * X t = ((1 + A) * (a.2 - X t) - (b.2 - X (t + 1))) / A := by
      rw [← hHt t]; simp only [hhdef, ulH]; field_simp; ring
    have hmt : m t = (cb * (φ * X t)) ^ (-σ) := rfl
    rw [← hmt] at hu
    have key : m t * (B * a.1 ^ α * h ^ (1 - α) + (1 - δ) * a.1 - b.1 - cb * (φ * X t)) ≤
        m t * ((1 + A) * (a.1 - κ * (φ * X t)) + w * (h - φ * X t) -
          (b.1 - κ * (φ * X (t + 1)))) := by
      apply mul_le_mul_of_nonneg_left _ (hmpos t).le
      rw [hCt]; linarith
    rw [hhd] at key
    have e3 : m t * ((1 + A) * (a.1 - κ * (φ * X t)) +
        w * (((1 + A) * (a.2 - X t) - (b.2 - X (t + 1))) / A) - (b.1 - κ * (φ * X (t + 1)))) =
        m t * (1 + A) * (a.1 - κ * (φ * X t) + w / A * (a.2 - X t)) +
          -m t * (b.1 - κ * (φ * X (t + 1)) + w / A * (b.2 - X (t + 1))) := by
      field_simp; ring
    linarith
  · simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [hm1]
    linear_combination (m t * Lm v) * hgs
  · simp only [LinearMap.smul_apply, smul_eq_mul, hLapp]
    have hxt : 0 < (x t).1 ∧ 0 < (x t).2 := by
      rcases t with _ | t
      · rw [hx.1]; exact ⟨mul_pos hκ (hH 0), hX 0⟩
      · refine ⟨(hx.2 t).2.2.1, ?_⟩
        have h1 := (hx.2 t).2.1
        have h2 := (hx.2 t).2.2.2.1
        linarith
    have : 0 ≤ (x t).1 + w / A * (x t).2 := by
      have := div_pos hw0 hA
      nlinarith
    exact mul_nonneg (mul_nonneg (hmpos t).le hR0.le) this
  · simp only [LinearMap.smul_apply, smul_eq_mul, hLapp]
    have hmt : ∀ t, m t = m 0 * (γ ^ (-σ)) ^ t := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [hm1, ih, pow_succ]; ring
    refine (basics_tvc_geometric hβ hγ hR0 hgs hγR
      (m 0 * (1 + A) * (κ * φ * X0 + w / A * X0))).congr fun t => ?_
    rw [hmt t]
    simp only [xs, mul_pow]
    ring

end LS.EconomicGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Research and monopolistic competition: Romer (1987)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §15.6 (pp. 643–648):
`C_t + ∫₀^{A_{t+1}}Z_{t+1}(i)di + (A_{t+1} − A_t)κ = L^{1−α}∫₀^{A_t}Z_t(i)^αdi` (15.6.1).

* **Symmetric allocations** (15.6.2) (`eq_15_6_2`); marginal products (15.6.3)–(15.6.4)
  (`eq_15_6_3_4`).
* **The monopolist** (15.6.5)–(15.6.8): the demand elasticity is `−(1 − α)⁻¹` and the markup rule
  (15.6.6) gives the price `(1 + R)/α` (`eq_15_6_6`); the profit-maximising quantity is
  `Z_m = (α²/(1 + R))^{1/(1−α)}L` (`eq_15_6_7`, a global maximum, from `rm_max`), and the profit
  is `Ω_m(R) = (1 − α)α^{1/(1−α)}(α/(1 + R))^{α/(1−α)}L` (`eq_15_6_8`).
* **Free entry** (15.6.9)–(15.6.10) (`eq_15_6_9`, `eq_15_6_10`), footnote 7 (`fn_7`); `Ω_m` is
  positive, strictly
  decreasing and convex (`rm_omega_props`); `Rκ = Ω_m(R)` has a unique root `R_m > 0`
  (`rm_unique_rate`); positive scale effects (`rm_scale_effect`); growth (15.6.11) and the range of
  inputs growing with consumption (`eq_15_6_11`, `rm_variety_consumption_same_rate`).
* **The planner** (15.6.12)–(15.6.14): the per-input optimum `Z_s` (`eq_15_6_12`); the first-order
  condition (15.6.13) is equivalent to (15.6.14) (`eq_15_6_13_14`); the balanced path is
  catching-up optimal among symmetric allocations, in the variables `(A_t, M_t = A_tZ_t)`
  where the technology `L^{1−α}A^{1−α}M^α` is jointly concave (`rm_planner_optimal`).
* **Comparison**: (15.6.15) (`eq_15_6_15`), `R_s > R_m` (`rm_rs_gt_rm`), and (15.6.16) with
  `Z_m < Z_s` (`eq_15_6_16`).

Departure: the planner is optimised over symmetric allocations `Z_t(i) = Z_t`, the reduction the
book makes in its first step (justified pointwise by `eq_15_6_12`).
-/

namespace LS.EconomicGrowth

open Filter Topology

/-- LS, (15.6.2), p. 643: with `Z_t(i) = Z_t` on `[0, A_t]`, `∫₀^{A}Z di = AZ` and
`L^{1−α}∫₀^{A}Z^α di = L^{1−α}AZ^α`. -/
theorem eq_15_6_2 (A Z L α : ℝ) :
    (∫ _ in (0 : ℝ)..A, Z) = A * Z ∧
      L ^ (1 - α) * (∫ _ in (0 : ℝ)..A, Z ^ α) = L ^ (1 - α) * A * Z ^ α := by
  refine ⟨by simp, ?_⟩
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- LS, (15.6.3)–(15.6.4), p. 644: the wage is the derivative of `L^{1−α}S` in `L`,
`(1 − α)L^{−α}S`, and the price of input `i` is the derivative of `L^{1−α}Z^α` in `Z`,
`αL^{1−α}Z^{α−1}`. -/
theorem eq_15_6_3_4 {α L Z S : ℝ} (hL : 0 < L) (hZ : 0 < Z) :
    HasDerivAt (fun L => L ^ (1 - α) * S) ((1 - α) * L ^ (-α) * S) L ∧
      HasDerivAt (fun Z => L ^ (1 - α) * Z ^ α) (α * L ^ (1 - α) * Z ^ (α - 1)) Z := by
  refine ⟨?_, ?_⟩
  · have := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hL.ne')).mul_const S
    rw [show 1 - α - 1 = -α by ring] at this
    exact this
  · have := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hZ.ne')).const_mul (L ^ (1 - α))
    convert this using 1
    ring

/-- `(c^{1/(1−α)})^{α−1} = c⁻¹` for `c > 0`, `α ≠ 1`. -/
theorem rm_root_pow {α c : ℝ} (hα : α ≠ 1) (hc : 0 < c) :
    (c ^ (1 / (1 - α))) ^ (α - 1) = c⁻¹ := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα)
  rw [← Real.rpow_mul hc.le, show 1 / (1 - α) * (α - 1) = -1 by field_simp; ring,
    Real.rpow_neg_one]

/-- **The per-input maximisation** behind (15.6.7b) and (15.6.12): for `a, b > 0` and
`0 < α < 1`, `Z* = (αa/b)^{1/(1−α)}` satisfies `αaZ*^{α−1} = b` and maximises `aZ^α − bZ` over
`Z ≥ 0`. -/
theorem rm_max {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) (hb : 0 < b) :
    α * a * ((α * a / b) ^ (1 / (1 - α))) ^ (α - 1) = b ∧
      ∀ Z, 0 ≤ Z → a * Z ^ α - b * Z ≤
        a * ((α * a / b) ^ (1 / (1 - α))) ^ α - b * (α * a / b) ^ (1 / (1 - α)) := by
  have hc : 0 < α * a / b := by positivity
  have hfoc : α * a * ((α * a / b) ^ (1 / (1 - α))) ^ (α - 1) = b := by
    rw [rm_root_pow hα1.ne hc]; field_simp
  refine ⟨hfoc, fun Z hZ => ?_⟩
  set Zs := (α * a / b) ^ (1 / (1 - α))
  have hZs : 0 < Zs := Real.rpow_pos_of_pos hc _
  have ht := DPExtensions.EulerTransversality.concave_tangent
    (Real.strictConcaveOn_rpow hα0 hα1).concaveOn (Set.mem_Ici.2 hZs.le) (Set.mem_Ici.2 hZ)
    (Real.hasDerivAt_rpow_const (p := α) (Or.inl hZs.ne'))
  have := mul_le_mul_of_nonneg_left ht ha.le
  nlinarith

/-- `(c·L^{1−α})^{1/(1−α)} = c^{1/(1−α)}L`. -/
theorem rm_root_scale {α c L : ℝ} (hα : α < 1) (hc : 0 ≤ c) (hL : 0 < L) :
    (c * L ^ (1 - α)) ^ (1 / (1 - α)) = c ^ (1 / (1 - α)) * L := by
  rw [Real.mul_rpow hc (Real.rpow_nonneg hL.le _), one_div,
    Real.rpow_rpow_inv hL.le (by linarith)]

/-- `(c^{1/(1−α)}L)^αL^{1−α} = c^{α/(1−α)}L`. -/
theorem rm_output_scale {α c L : ℝ} (hc : 0 ≤ c) (hL : 0 < L) :
    (c ^ (1 / (1 - α)) * L) ^ α * L ^ (1 - α) = c ^ (α / (1 - α)) * L := by
  rw [Real.mul_rpow (Real.rpow_nonneg hc _) hL.le, ← Real.rpow_mul hc, mul_assoc,
    ← Real.rpow_add hL, show α + (1 - α) = 1 by ring, Real.rpow_one, one_div_mul_eq_div]

/-- LS, (15.6.6), p. 644: the inverse demand `p(Z) = αL^{1−α}Z^{α−1}` (15.6.4) has elasticity
`ε = (p′Z/p)⁻¹ = −(1 − α)⁻¹`, and the markup rule `p = (1 + R)/(1 + ε⁻¹)` gives
`p = (1 + R)/α`. -/
theorem eq_15_6_6 {α L Z R : ℝ} (hα0 : 0 < α) (hL : 0 < L) (hZ : 0 < Z) :
    HasDerivAt (fun Z => α * L ^ (1 - α) * Z ^ (α - 1))
        (α * L ^ (1 - α) * ((α - 1) * Z ^ (α - 1 - 1))) Z ∧
      (α * L ^ (1 - α) * ((α - 1) * Z ^ (α - 1 - 1)) * Z /
        (α * L ^ (1 - α) * Z ^ (α - 1)))⁻¹ = -(1 - α)⁻¹ ∧
      (1 + R) / (1 + (-(1 - α)⁻¹)⁻¹) = (1 + R) / α := by
  refine ⟨(Real.hasDerivAt_rpow_const (Or.inl hZ.ne')).const_mul _, ?_, ?_⟩
  · have hZ1 : Z ^ (α - 1 - 1) * Z = Z ^ (α - 1) := by
      rw [← Real.rpow_add_one hZ.ne']; ring_nf
    have hL' : 0 < L ^ (1 - α) := Real.rpow_pos_of_pos hL _
    have hZ' : 0 < Z ^ (α - 1) := Real.rpow_pos_of_pos hZ _
    rw [show α * L ^ (1 - α) * ((α - 1) * Z ^ (α - 1 - 1)) * Z =
      (α - 1) * (α * L ^ (1 - α) * (Z ^ (α - 1 - 1) * Z)) by ring, hZ1]
    field_simp
    rw [show (α - 1) = -(1 - α) by ring, div_neg]
  · rw [inv_neg, inv_inv]; ring_nf

/-- The monopoly quantity `Z_m = (α²/(1 + R))^{1/(1−α)}L` (15.6.7b). -/
noncomputable def rmZm (α L R : ℝ) : ℝ := (α ^ 2 / (1 + R)) ^ (1 / (1 - α)) * L

/-- The planner's quantity `Z_s = (α/(1 + R))^{1/(1−α)}L` (15.6.12). -/
noncomputable def rmZs (α L R : ℝ) : ℝ := (α / (1 + R)) ^ (1 / (1 - α)) * L

/-- The planner's "profit" `Ω_s(R) = (1 − α)(α/(1 + R))^{α/(1−α)}L` (15.6.14). -/
noncomputable def rmOmegaS (α L R : ℝ) : ℝ := (1 - α) * (α / (1 + R)) ^ (α / (1 - α)) * L

/-- The monopoly profit `Ω_m(R) = (1 − α)α^{1/(1−α)}(α/(1 + R))^{α/(1−α)}L` (15.6.8). -/
noncomputable def rmOmegaM (α L R : ℝ) : ℝ :=
  (1 - α) * α ^ (1 / (1 - α)) * (α / (1 + R)) ^ (α / (1 - α)) * L

/-- LS, (15.6.7), p. 645: the profit `[p(Z) − (1 + R)]Z = αL^{1−α}Z^α − (1 + R)Z` is maximised
over `Z ≥ 0` at `Z_m = (α²/(1 + R))^{1/(1−α)}L` (15.6.7b), where the price is
`p = αL^{1−α}Z_m^{α−1} = (1 + R)/α` (15.6.7a). -/
theorem eq_15_6_7 {α L R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) (hR : 0 < 1 + R) :
    α * L ^ (1 - α) * (rmZm α L R) ^ (α - 1) = (1 + R) / α ∧
      ∀ Z, 0 ≤ Z → α * L ^ (1 - α) * Z ^ α - (1 + R) * Z ≤
        α * L ^ (1 - α) * (rmZm α L R) ^ α - (1 + R) * rmZm α L R := by
  have hL' : 0 < L ^ (1 - α) := Real.rpow_pos_of_pos hL _
  obtain ⟨hfoc, hmax⟩ := rm_max hα0 hα1 (mul_pos hα0 hL') hR
  have hZ : (α * (α * L ^ (1 - α)) / (1 + R)) ^ (1 / (1 - α)) = rmZm α L R := by
    rw [rmZm, ← rm_root_scale hα1 (by positivity) hL]
    congr 1
    ring
  rw [hZ] at hfoc hmax
  refine ⟨?_, hmax⟩
  rw [eq_div_iff hα0.ne']
  linarith [hfoc]

/-- LS, (15.6.8), p. 645: the steady-state profit flow `[(1 + R)/α − (1 + R)]Z_m` equals
`Ω_m(R)`. -/
theorem eq_15_6_8 {α L R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < 1 + R) :
    ((1 + R) / α - (1 + R)) * rmZm α L R = rmOmegaM α L R := by
  have hc : 0 < α / (1 + R) := div_pos hα0 hR
  have h1 : (α ^ 2 / (1 + R)) ^ (1 / (1 - α)) =
      α ^ (1 / (1 - α)) * ((α / (1 + R)) ^ (α / (1 - α)) * (α / (1 + R))) := by
    rw [show α ^ 2 / (1 + R) = α * (α / (1 + R)) by ring, Real.mul_rpow hα0.le hc.le]
    congr 1
    rw [← Real.rpow_add_one hc.ne']
    congr 1
    have : (1 - α) ≠ 0 := (sub_pos.2 hα1).ne'
    field_simp
    ring
  rw [rmZm, rmOmegaM, h1]
  field_simp

/-- LS, (15.6.9), p. 645: for `R > 0` the discounted profit stream
`∑_{t≥1}(1 + R)^{−t}Ω` is `Ω/R`. -/
theorem eq_15_6_9 {R Ω : ℝ} (hR : 0 < R) :
    HasSum (fun t : ℕ => ((1 + R)⁻¹) ^ (t + 1) * Ω) (Ω / R) := by
  have h0 : 0 ≤ (1 + R)⁻¹ := by positivity
  have h1 : (1 + R)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have := ((hasSum_geometric_of_lt_one h0 h1).mul_left ((1 + R)⁻¹)).mul_right Ω
  convert this using 1
  · funext t; rw [pow_succ]; ring
  · field_simp
    rw [show 1 + R - 1 = R by ring]
    field_simp

/-- LS, (15.6.10), p. 645: free entry `κ = Ω_m(R)/R` is `Rκ = Ω_m(R)` (`R > 0`). -/
theorem eq_15_6_10 {R κ Ω : ℝ} (hR : 0 < R) : κ = Ω / R ↔ R * κ = Ω := by
  rw [eq_div_iff hR.ne']
  constructor <;> intro h <;> linarith

/-- The map `R ↦ (1 + R)^{−e}`, `e > 0`, is convex on `(−1, ∞)`. -/
theorem rm_rpow_neg_convex {e : ℝ} (he : 0 < e) :
    ConvexOn ℝ (Set.Ioi (-1 : ℝ)) (fun R : ℝ => (1 + R) ^ (-e)) := by
  have hd : ∀ R ∈ Set.Ioi (-1 : ℝ), HasDerivAt (fun R => (1 + R) ^ (-e))
      (-e * (1 + R) ^ (-e - 1)) R := fun R hR => by
    have h1 : (0 : ℝ) < 1 + R := by have : (-1 : ℝ) < R := hR; linarith
    have := ((hasDerivAt_id' R).const_add 1).rpow_const (p := -e) (Or.inl h1.ne')
    convert this using 1
    ring
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi _)
    (fun R hR => (hd R hR).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun R hR => (hd R hR).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    have hx1 : (0 : ℝ) < 1 + x := by have : (-1 : ℝ) < x := hx; linarith
    have := Real.rpow_le_rpow_of_nonpos hx1 (by linarith : 1 + x ≤ 1 + y)
      (by linarith : -e - 1 ≤ 0)
    nlinarith

/-- `(α/(1 + R))^e = α^e(1 + R)^{−e}`. -/
theorem rm_ratio_rpow {α R e : ℝ} (hα : 0 < α) (hR : 0 < 1 + R) :
    (α / (1 + R)) ^ e = α ^ e * (1 + R) ^ (-e) := by
  rw [Real.div_rpow hα.le hR.le, Real.rpow_neg hR.le, div_eq_mul_inv]

/-- LS, p. 645: **the profit function `Ω_m(R)` is positive, strictly decreasing and convex** on
`R > −1` (so is `Ω_s`). -/
theorem rm_omega_props {α L : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) :
    (∀ R, -1 < R → 0 < rmOmegaM α L R) ∧ StrictAntiOn (rmOmegaM α L) (Set.Ioi (-1)) ∧
      ConvexOn ℝ (Set.Ioi (-1)) (rmOmegaM α L) ∧ StrictAntiOn (rmOmegaS α L) (Set.Ioi (-1)) := by
  have he : 0 < α / (1 - α) := div_pos hα0 (by linarith)
  have hC : 0 < (1 - α) * α ^ (1 / (1 - α)) * α ^ (α / (1 - α)) * L := by
    have := Real.rpow_pos_of_pos hα0 (1 / (1 - α))
    have := Real.rpow_pos_of_pos hα0 (α / (1 - α))
    have : 0 < 1 - α := by linarith
    positivity
  have hform : ∀ R, -1 < R → rmOmegaM α L R =
      (1 - α) * α ^ (1 / (1 - α)) * α ^ (α / (1 - α)) * L * (1 + R) ^ (-(α / (1 - α))) :=
    fun R hR => by rw [rmOmegaM, rm_ratio_rpow hα0 (by linarith)]; ring
  have hanti : ∀ x y : ℝ, -1 < x → x < y →
      (1 + y) ^ (-(α / (1 - α))) < (1 + x) ^ (-(α / (1 - α))) := fun x y hx hxy =>
    Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) (by linarith)
  refine ⟨fun R hR => ?_, fun x hx y hy hxy => ?_, ?_, fun x hx y hy hxy => ?_⟩
  · rw [hform R hR]; exact mul_pos hC (Real.rpow_pos_of_pos (by linarith) _)
  · rw [hform x hx, hform y hy]
    exact mul_lt_mul_of_pos_left (hanti x y hx hxy) hC
  · refine ((rm_rpow_neg_convex he).smul hC.le).congr fun R hR => ?_
    rw [hform R hR]; rfl
  · have hx' : (-1 : ℝ) < x := hx
    have hy' : (-1 : ℝ) < y := hy
    have hC' : 0 < (1 - α) * α ^ (α / (1 - α)) * L := by
      have := Real.rpow_pos_of_pos hα0 (α / (1 - α))
      have : 0 < 1 - α := by linarith
      positivity
    simp only [rmOmegaS]
    rw [rm_ratio_rpow hα0 (by linarith), rm_ratio_rpow hα0 (by linarith)]
    have := mul_lt_mul_of_pos_left (hanti x y hx' hxy) hC'
    linarith

/-- LS, p. 645: for `κ > 0` and a positive, strictly decreasing, continuous profit function
`Ω` on `[0, ∞)`, `Rκ = Ω(R)` has a unique root `R > 0`. -/
theorem rm_unique_root {κ : ℝ} {Ω : ℝ → ℝ} (hκ : 0 < κ) (hpos : ∀ R, 0 ≤ R → 0 < Ω R)
    (hanti : StrictAntiOn Ω (Set.Ici 0)) (hcont : ContinuousOn Ω (Set.Ioi 0)) :
    ∃! R, 0 < R ∧ R * κ - Ω R = 0 := by
  refine basics_exists_unique_root (g := fun R => R * κ - Ω R)
    ((continuousOn_id.mul continuousOn_const).sub hcont) ?_ ?_ ?_
  · intro x hx y hy hxy
    have := hanti (Set.mem_Ici.2 (le_of_lt hx)) (Set.mem_Ici.2 (le_of_lt hy)) hxy
    simp only
    nlinarith
  · have h1 := hpos 1 zero_le_one
    refine ⟨min 1 (Ω 1 / (2 * κ)), lt_min one_pos (by positivity), ?_⟩
    have hle : Ω 1 ≤ Ω (min 1 (Ω 1 / (2 * κ))) := by
      rcases eq_or_lt_of_le (min_le_left 1 (Ω 1 / (2 * κ))) with h | h
      · rw [h]
      · exact (hanti (Set.mem_Ici.2 (le_of_lt (lt_min one_pos (by positivity))))
          (Set.mem_Ici.2 zero_le_one) h).le
    have : min 1 (Ω 1 / (2 * κ)) * κ ≤ Ω 1 / 2 := by
      have hm := mul_le_mul_of_nonneg_right (min_le_right 1 (Ω 1 / (2 * κ))) hκ.le
      have e : Ω 1 / (2 * κ) * κ = Ω 1 / 2 := by field_simp
      linarith
    linarith
  · have h0 := hpos 0 le_rfl
    refine ⟨Ω 0 / κ + 1, by positivity, ?_⟩
    have := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by positivity)) (by positivity :
      (0 : ℝ) < Ω 0 / κ + 1)
    have e : (Ω 0 / κ + 1) * κ = Ω 0 + κ := by field_simp
    linarith

/-- LS, p. 645: **the laissez-faire interest rate.** For `κ > 0` there is a unique `R_m > 0` with
`R_mκ = Ω_m(R_m)`. -/
theorem rm_unique_rate {α L κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) (hκ : 0 < κ) :
    ∃! R, 0 < R ∧ R * κ = rmOmegaM α L R := by
  obtain ⟨hp, ha, -, -⟩ := rm_omega_props hα0 hα1 hL
  have hc : ContinuousOn (rmOmegaM α L) (Set.Ioi 0) := fun R hR => by
    have hR' : (0 : ℝ) < 1 + R := by have : (0 : ℝ) < R := hR; linarith
    have h1 : ContinuousAt (fun x : ℝ => α / (1 + x)) R :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) hR'.ne'
    have h2 : ContinuousAt (fun x : ℝ => (α / (1 + x)) ^ (α / (1 - α))) R :=
      h1.rpow_const (Or.inl (div_pos hα0 hR').ne')
    change ContinuousWithinAt
      (fun R => (1 - α) * α ^ (1 / (1 - α)) * (α / (1 + R)) ^ (α / (1 - α)) * L) _ R
    exact ((continuousAt_const.mul h2).mul continuousAt_const).continuousWithinAt
  obtain ⟨R, ⟨hR, h⟩, hu⟩ := rm_unique_root hκ (fun R hR => hp R (by linarith))
    (ha.mono fun x (hx : 0 ≤ x) => show -1 < x by linarith) hc
  exact ⟨R, ⟨hR, by linarith⟩, fun R' hR' => hu R' ⟨hR'.1, by linarith [hR'.2]⟩⟩

/-- LS, footnote 7, p. 645: **no inventions when the technology is unproductive.** If the
free-entry rate `R_m` (`R_mκ = Ω_m(R_m)`) is below `R₀ = β⁻¹ − 1`, then at the interest rate
`R₀` (the rate supported by constant consumption) the discounted profits of a new input fall short
of its cost, `Ω_m(R₀)/R₀ < κ`: nobody invents, the range of inputs stays constant. -/
theorem fn_7 {α L κ Rm R0 : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) (hκ : 0 < κ)
    (hRm : 0 < Rm) (hm : Rm * κ = rmOmegaM α L Rm) (hR : Rm < R0) :
    rmOmegaM α L R0 / R0 < κ := by
  obtain ⟨-, ha, -, -⟩ := rm_omega_props hα0 hα1 hL
  have h1 : rmOmegaM α L R0 < rmOmegaM α L Rm :=
    ha (show -1 < Rm by linarith) (show -1 < R0 by linarith) hR
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- LS, p. 646: **positive scale effects.** If `R_iκ = L_iω(R_i)` with `ω` positive and strictly
decreasing, and `L₁ < L₂`, then `R₁ < R₂` (as `Ω_m(R) = Lω(R)`). -/
theorem rm_scale_effect {ω : ℝ → ℝ} {κ L₁ L₂ R₁ R₂ : ℝ} (hω : ∀ R, 0 < ω R)
    (hanti : StrictAnti ω) (hκ : 0 < κ) (hL₁ : 0 < L₁) (hL : L₁ < L₂)
    (h₁ : R₁ * κ = L₁ * ω R₁) (h₂ : R₂ * κ = L₂ * ω R₂) : R₁ < R₂ := by
  by_contra hc
  push Not at hc
  have h1 : ω R₁ ≤ ω R₂ := hanti.antitone hc
  nlinarith [mul_le_mul_of_nonneg_left h1 hL₁.le, mul_lt_mul_of_pos_right hL (hω R₂),
    mul_le_mul_of_nonneg_right hc hκ.le]

/-- LS, (15.6.11), p. 645, with footnote 7: the Euler equation at the interest rate `R_m` is
`(c_{t+1}/c_t)^σ = β(1 + R_m)`; growth is positive iff `β(1 + R_m) > 1` and nonnegative iff
`1 + R_m ≥ β⁻¹` (the book's condition). -/
theorem eq_15_6_11 {σ β R c c' : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hR : 0 < 1 + R) (hc : 0 < c)
    (hc' : 0 < c') :
    (c ^ (-σ) = β * c' ^ (-σ) * (1 + R) ↔ (c' / c) ^ σ = β * (1 + R)) ∧
      (1 < (β * (1 + R)) ^ (1 / σ) ↔ 1 < β * (1 + R)) ∧
      (1 ≤ (β * (1 + R)) ^ (1 / σ) ↔ β⁻¹ ≤ 1 + R) := by
  refine ⟨eq_15_2_9 hc hc', (spill_growth_pos_iff (by positivity) hσ).1, ?_⟩
  rw [(spill_growth_pos_iff (by positivity) hσ).2, inv_le_iff_one_le_mul₀' hβ]

/-- LS, p. 645: **the range of inputs grows at the rate of consumption.** With a constant
quantity `Z`, (15.6.2) divided by `A_t` shows that a constant `A_{t+1}/A_t = g` makes `C_t/A_t`
constant: `C_{t+1} = gC_t`. -/
theorem rm_variety_consumption_same_rate {α L Z κ g : ℝ} {A C : ℕ → ℝ}
    (hg : ∀ t, A (t + 1) = g * A t)
    (hres : ∀ t, C t + A (t + 1) * Z + (A (t + 1) - A t) * κ = L ^ (1 - α) * A t * Z ^ α) :
    ∀ t, C (t + 1) = g * C t := by
  intro t
  have h1 := hres t
  have h2 := hres (t + 1)
  rw [hg (t + 1)] at h2
  rw [hg t] at h1
  have hc1 : C t = A t * (L ^ (1 - α) * Z ^ α - g * Z - g * κ + κ) := by linarith
  have hc2 : C (t + 1) = A (t + 1) * (L ^ (1 - α) * Z ^ α - g * Z - g * κ + κ) := by linarith
  rw [hc2, hc1, hg t]
  ring

/-- LS, (15.6.12), p. 647: for a social rate `1 + R > 0` the planner's per-input quantity
`Z_s = (α/(1 + R))^{1/(1−α)}L` satisfies `αL^{1−α}Z_s^{α−1} = 1 + R` and maximises
`L^{1−α}Z^α − (1 + R)Z` over `Z ≥ 0`; the maximum is `Ω_s(R)`. -/
theorem eq_15_6_12 {α L R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) (hR : 0 < 1 + R) :
    α * L ^ (1 - α) * (rmZs α L R) ^ (α - 1) = 1 + R ∧
      (∀ Z, 0 ≤ Z → L ^ (1 - α) * Z ^ α - (1 + R) * Z ≤
        L ^ (1 - α) * (rmZs α L R) ^ α - (1 + R) * rmZs α L R) ∧
      L ^ (1 - α) * (rmZs α L R) ^ α - (1 + R) * rmZs α L R = rmOmegaS α L R := by
  have hL' : 0 < L ^ (1 - α) := Real.rpow_pos_of_pos hL _
  obtain ⟨hfoc, hmax⟩ := rm_max hα0 hα1 hL' hR
  have hZ : (α * L ^ (1 - α) / (1 + R)) ^ (1 / (1 - α)) = rmZs α L R := by
    rw [rmZs, ← rm_root_scale hα1 (by positivity) hL]
    congr 1
    ring
  rw [hZ] at hfoc hmax
  refine ⟨hfoc, hmax, ?_⟩
  have hZs : 0 < rmZs α L R := by
    simp only [rmZs]; exact mul_pos (Real.rpow_pos_of_pos (div_pos hα0 hR) _) hL
  have hval : (1 + R) * rmZs α L R = α * (L ^ (1 - α) * (rmZs α L R) ^ α) := by
    rw [← hfoc]
    have : (rmZs α L R) ^ (α - 1) * rmZs α L R = (rmZs α L R) ^ α := by
      rw [← Real.rpow_add_one hZs.ne']; ring_nf
    linear_combination (α * L ^ (1 - α)) * this
  have hout : L ^ (1 - α) * (rmZs α L R) ^ α = (α / (1 + R)) ^ (α / (1 - α)) * L := by
    rw [mul_comm, rmZs, rm_output_scale (div_pos hα0 hR).le hL]
  rw [hval, hout, rmOmegaS]
  ring

/-- LS, (15.6.13)–(15.6.14), p. 647: the planner's first-order condition in `A_{t+1}`,
`(L^{1−α}Z_s^α + κ)/(Z_s + κ) = 1 + R_s`, is equivalent to `R_sκ = Ω_s(R_s)`. -/
theorem eq_15_6_13_14 {α L R κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) (hR : 0 < 1 + R)
    (hκ : 0 < κ) :
    (L ^ (1 - α) * (rmZs α L R) ^ α + κ) / (rmZs α L R + κ) = 1 + R ↔
      R * κ = rmOmegaS α L R := by
  obtain ⟨-, -, hval⟩ := eq_15_6_12 hα0 hα1 hL hR
  have hZs : 0 < rmZs α L R := by
    simp only [rmZs]; exact mul_pos (Real.rpow_pos_of_pos (div_pos hα0 hR) _) hL
  rw [div_eq_iff (by positivity), ← hval]
  constructor <;> intro h <;> linarith

/-- The symmetric planner's feasible set in `(A, M)`, `M = AZ`: positive states and positive
consumption `L^{1−α}A^{1−α}M^α + κA − M′ − κA′`. -/
def rmG (α L κ : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {x | 0 < x.1.1 ∧ 0 < x.1.2 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
    x.2.2 + κ * x.2.1 < L ^ (1 - α) * x.1.2 ^ α * x.1.1 ^ (1 - α) + κ * x.1.1}

/-- The symmetric planner's return `u(L^{1−α}M^αA^{1−α} + κA − M′ − κA′)`. -/
noncomputable def rmF (σ α L κ : ℝ) (x x' : ℝ × ℝ) : ℝ :=
  lsU σ (L ^ (1 - α) * x.2 ^ α * x.1 ^ (1 - α) + κ * x.1 - x'.2 - κ * x'.1)

/-- LS, pp. 647–648: **the planner's balanced path is optimal** (among symmetric allocations).
With `R_s > 0` solving (15.6.14), `Z_s` from (15.6.12), `γ > 0` with `γ^σ = β(1 + R_s)` and
`βγ^{1−σ} < 1`, the path `A_t = A₀γᵗ`, `M_t = Z_sA_t` (so `Z_t(i) = Z_s`) is feasible and
catching-up optimal for `max ∑βᵗu(C_t)` subject to (15.6.2). -/
theorem rm_planner_optimal {σ β α L κ R γ A0 : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β) (hα0 : 0 < α)
    (hα1 : α < 1) (hL : 0 < L) (hκ : 0 < κ) (hR : 0 < R) (h14 : R * κ = rmOmegaS α L R)
    (hγ : 0 < γ) (hγσ : γ ^ σ = β * (1 + R)) (hfin : β * γ ^ (1 - σ) < 1) (hA0 : 0 < A0) :
    let xs : ℕ → ℝ × ℝ := fun t => (A0 * γ ^ t, rmZs α L R * (A0 * γ ^ t))
    (∀ t, (xs t, xs (t + 1)) ∈ rmG α L κ) ∧
      DPExtensions.EulerTransversality.CatchingUp (rmG α L κ) (rmF σ α L κ) β xs := by
  intro xs
  obtain ⟨hγR, hR0, hgs⟩ := basics_gamma_lt hβ hγ hfin hγσ
  have hR1 : 0 < 1 + R := by linarith
  obtain ⟨hfoc, -, hval⟩ := eq_15_6_12 hα0 hα1 hL hR1
  set Z := rmZs α L R with hZdef
  have hZ : 0 < Z := by
    simp only [hZdef, rmZs]; exact mul_pos (Real.rpow_pos_of_pos (div_pos hα0 hR1) _) hL
  set Y := L ^ (1 - α) * Z ^ α with hYdef
  have hY : 0 < Y := mul_pos (Real.rpow_pos_of_pos hL _) (Real.rpow_pos_of_pos hZ _)
  -- the marginal products: `αY/Z = 1 + R` and `(1 − α)Y = Rκ`
  have hmpM : α * Y = (1 + R) * Z := by
    have : Z ^ (α - 1) * Z = Z ^ α := by rw [← Real.rpow_add_one hZ.ne']; ring_nf
    rw [← hfoc, hYdef]; linear_combination (-(α * L ^ (1 - α))) * this
  have hmpA : (1 - α) * Y = R * κ := by rw [h14]; linarith
  set X : ℕ → ℝ := fun t => A0 * γ ^ t with hXdef
  have hX : ∀ t, 0 < X t := fun t => by positivity
  have hXs : ∀ t, X (t + 1) = γ * X t := fun t => by simp only [X, pow_succ]; ring
  have hCD : ∀ t, L ^ (1 - α) * (Z * X t) ^ α * (X t) ^ (1 - α) = Y * X t := fun t => by
    rw [Real.mul_rpow hZ.le (hX t).le, hYdef]
    rw [show L ^ (1 - α) * (Z ^ α * X t ^ α) * X t ^ (1 - α) =
      L ^ (1 - α) * Z ^ α * (X t ^ α * X t ^ (1 - α)) by ring, ← Real.rpow_add (hX t),
      show α + (1 - α) = 1 by ring, Real.rpow_one]
  set cb := Y + κ - γ * (Z + κ) with hcb
  have hcb0 : 0 < cb := by
    have : Y + κ = (1 + R) * (Z + κ) := by linarith
    simp only [hcb]; rw [this]; nlinarith
  have hcons : ∀ t, L ^ (1 - α) * (Z * X t) ^ α * (X t) ^ (1 - α) + κ * X t -
      Z * X (t + 1) - κ * X (t + 1) = cb * X t := fun t => by
    rw [hCD t, hXs t]; simp only [hcb]; ring
  have hcpos : ∀ t, 0 < cb * X t := fun t => mul_pos hcb0 (hX t)
  set m : ℕ → ℝ := fun t => (cb * X t) ^ (-σ) with hm
  have hm1 : ∀ t, m (t + 1) = γ ^ (-σ) * m t := fun t => by
    simp only [hm, hXs t]
    rw [show cb * (γ * X t) = γ * (cb * X t) by ring, Real.mul_rpow hγ.le (hcpos t).le]
  have hmpos : ∀ t, 0 < m t := fun t => Real.rpow_pos_of_pos (hcpos t) _
  set Lm : ℝ × ℝ →ₗ[ℝ] ℝ := κ • LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ with hLm
  have hLapp : ∀ v : ℝ × ℝ, Lm v = κ * v.1 + v.2 := fun v => by
    simp only [hLm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
  refine ⟨fun t => ⟨hX t, mul_pos hZ (hX t), hX (t + 1), mul_pos hZ (hX (t + 1)), ?_⟩, ?_⟩
  · have := hcons t
    simp only [xs]
    rw [show A0 * γ ^ (t + 1) = X (t + 1) from rfl, show A0 * γ ^ t = X t from rfl]
    linarith [hcpos t]
  refine DPExtensions.EulerTransversality.euler_tvc_sufficient hβ.le
    (p := fun t => (m t * (1 + R)) • Lm) (q := fun t => (-m t) • Lm)
    (fun t a b hab => ?_) (fun t v => ?_) (fun x hx t => ?_) ?_ |>.1
  · simp only [LinearMap.smul_apply, smul_eq_mul, hLapp, Prod.fst_sub, Prod.snd_sub, rmF, xs]
    rw [show A0 * γ ^ (t + 1) = X (t + 1) from rfl, show A0 * γ ^ t = X t from rfl, hcons t]
    obtain ⟨ha1, ha2, -, -, hab⟩ := hab
    have hu := basics_lsU_le hσ (hcpos t) (by linarith :
      0 < L ^ (1 - α) * a.2 ^ α * a.1 ^ (1 - α) + κ * a.1 - b.2 - κ * b.1)
    have hcd := basics_cd_supergradient hα0.le hα1.le ha2.le ha1.le (mul_pos hZ (hX t)) (hX t)
    have hYa : L ^ (1 - α) * a.2 ^ α * a.1 ^ (1 - α) ≤ (1 + R) * a.2 + R * κ * a.1 := by
      have hle := mul_le_mul_of_nonneg_left hcd (Real.rpow_pos_of_pos hL (1 - α)).le
      have e : L ^ (1 - α) * ((Z * X t) ^ α * X t ^ (1 - α) *
          (α * (a.2 / (Z * X t)) + (1 - α) * (a.1 / X t))) =
          (1 + R) * a.2 + R * κ * a.1 := by
        rw [← mul_assoc, ← mul_assoc, hCD t]
        have hX0 := (hX t).ne'
        have hZ0 := hZ.ne'
        calc Y * X t * (α * (a.2 / (Z * X t)) + (1 - α) * (a.1 / X t)) =
            (α * Y) * a.2 / Z + ((1 - α) * Y) * a.1 := by field_simp
          _ = _ := by rw [hmpM, hmpA]; field_simp
      calc L ^ (1 - α) * a.2 ^ α * a.1 ^ (1 - α) =
          L ^ (1 - α) * (a.2 ^ α * a.1 ^ (1 - α)) := by ring
        _ ≤ _ := hle
        _ = _ := e
    have hCt : cb * X t = (1 + R) * (Z * X t) + R * κ * X t + κ * X t - Z * X (t + 1) -
        κ * X (t + 1) := by
      rw [← hcons t, hCD t]; linear_combination (X t) * (hmpM + hmpA)
    have hmt : m t = (cb * X t) ^ (-σ) := rfl
    rw [← hmt] at hu
    have key : m t * (L ^ (1 - α) * a.2 ^ α * a.1 ^ (1 - α) + κ * a.1 - b.2 - κ * b.1 -
        cb * X t) ≤ m t * ((1 + R) * (a.2 - Z * X t) + (1 + R) * κ * (a.1 - X t) -
          (b.2 - Z * X (t + 1)) - κ * (b.1 - X (t + 1))) := by
      apply mul_le_mul_of_nonneg_left _ (hmpos t).le
      rw [hCt]; linarith
    nlinarith [hu, key]
  · simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [hm1]
    linear_combination (m t * Lm v) * hgs
  · simp only [LinearMap.smul_apply, smul_eq_mul, hLapp]
    have hxt : 0 < (x t).1 ∧ 0 < (x t).2 := by
      rcases t with _ | t
      · rw [hx.1]; exact ⟨hX 0, mul_pos hZ (hX 0)⟩
      · exact ⟨(hx.2 t).2.2.1, (hx.2 t).2.2.2.1⟩
    exact mul_nonneg (mul_nonneg (hmpos t).le hR0.le) (by nlinarith)
  · simp only [LinearMap.smul_apply, smul_eq_mul, hLapp]
    have hmt : ∀ t, m t = m 0 * (γ ^ (-σ)) ^ t := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [hm1, ih, pow_succ]; ring
    refine (basics_tvc_geometric hβ hγ hR0 hgs hγR
      (m 0 * (1 + R) * (κ * A0 + Z * A0))).congr fun t => ?_
    rw [hmt t]
    simp only [xs, mul_pow]
    ring

/-- LS, (15.6.15), p. 647: `Ω_m(R) = α^{1/(1−α)}Ω_s(R)`. -/
theorem eq_15_6_15 (α L R : ℝ) : rmOmegaM α L R = α ^ (1 / (1 - α)) * rmOmegaS α L R := by
  simp only [rmOmegaM, rmOmegaS]
  ring

/-- LS, p. 647: **the social rate exceeds the laissez-faire rate**, `R_s > R_m`, since
`Ω_s > Ω_m` and both are decreasing. -/
theorem rm_rs_gt_rm {α L κ Rs Rm : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L)
    (hRs : 0 < Rs) (hRm : 0 < Rm) (hs : Rs * κ = rmOmegaS α L Rs)
    (hm : Rm * κ = rmOmegaM α L Rm) : Rm < Rs := by
  obtain ⟨hp, -, -, hanti⟩ := rm_omega_props hα0 hα1 hL
  have hlt : α ^ (1 / (1 - α)) < 1 := Real.rpow_lt_one hα0.le hα1 (by
    have : 0 < 1 - α := by linarith
    positivity)
  have hS : 0 < rmOmegaS α L Rm := by
    have := hp Rm (by linarith)
    rw [eq_15_6_15] at this
    exact pos_of_mul_pos_right this (Real.rpow_nonneg hα0.le _)
  by_contra hc
  push Not at hc
  have h1 : rmOmegaS α L Rm ≤ rmOmegaS α L Rs := by
    rcases eq_or_lt_of_le hc with h | h
    · rw [h]
    · exact (hanti (show -1 < Rs by linarith) (show -1 < Rm by linarith) h).le
  have h2 : rmOmegaM α L Rm < rmOmegaS α L Rm := by
    rw [eq_15_6_15]; nlinarith
  have hκ : 0 < κ := by
    by_contra hk; push Not at hk
    nlinarith [hp Rm (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hc hκ.le]

/-- LS, (15.6.16), p. 648: `Z_m < Z_s ⇔ α(1 + R_s)/(1 + R_m) < 1`, and at the two balanced
growth rates (`R_sκ = Ω_s(R_s)`, `R_mκ = Ω_m(R_m)`) this holds: the laissez-faire supply of each
input falls short of the social optimum. -/
theorem eq_15_6_16 {α L κ Rs Rm : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L)
    (hκ : 0 < κ) (hRs : 0 < Rs) (hRm : 0 < Rm) (hs : Rs * κ = rmOmegaS α L Rs)
    (hm : Rm * κ = rmOmegaM α L Rm) :
    (rmZm α L Rm < rmZs α L Rs ↔ α * (1 + Rs) / (1 + Rm) < 1) ∧
      α * (1 + Rs) / (1 + Rm) < 1 := by
  have he : 0 < 1 / (1 - α) := div_pos one_pos (by linarith)
  have he' : 0 < α / (1 - α) := div_pos hα0 (by linarith)
  have hRs1 : 0 < 1 + Rs := by linarith
  have hRm1 : 0 < 1 + Rm := by linarith
  have hratio : rmZm α L Rm = (α * (1 + Rs) / (1 + Rm)) ^ (1 / (1 - α)) * rmZs α L Rs := by
    simp only [rmZm, rmZs]
    rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 2
    field_simp
  have hZs : 0 < rmZs α L Rs := by
    simp only [rmZs]; exact mul_pos (Real.rpow_pos_of_pos (div_pos hα0 hRs1) _) hL
  refine ⟨?_, ?_⟩
  · rw [hratio]
    constructor
    · intro h
      have h' : (α * (1 + Rs) / (1 + Rm)) ^ (1 / (1 - α)) < 1 := by
        by_contra hc; push Not at hc; nlinarith
      by_contra hc; push Not at hc
      exact absurd h' (not_lt.2 (Real.one_le_rpow hc he.le))
    · intro h
      have := Real.rpow_lt_one (by positivity) h he
      nlinarith
  · by_contra hc
    push Not at hc
    rw [le_div_iff₀ hRm1, one_mul] at hc
    -- `α/(1 + R_s) ≤ α²/(1 + R_m)`, so `Ω_s(R_s) ≤ α^{α/(1−α)}Ω_s(R_m) = Ω_m(R_m)/α`
    have hle : α / (1 + Rs) ≤ α * (α / (1 + Rm)) := by
      rw [div_le_iff₀ hRs1]
      have : α * (α / (1 + Rm)) * (1 + Rs) = α * (α * (1 + Rs)) / (1 + Rm) := by ring
      rw [this, le_div_iff₀ hRm1]
      nlinarith
    have h1 : (α / (1 + Rs)) ^ (α / (1 - α)) ≤
        α ^ (α / (1 - α)) * (α / (1 + Rm)) ^ (α / (1 - α)) := by
      rw [← Real.mul_rpow hα0.le (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hle he'.le
    have hexp : α ^ (1 / (1 - α)) = α ^ (α / (1 - α)) * α := by
      rw [← Real.rpow_add_one hα0.ne']; congr 1
      have : (1 - α) ≠ 0 := (sub_pos.2 hα1).ne'
      field_simp; ring
    have h2 : Rs * κ * α ≤ Rm * κ := by
      rw [hs, hm]
      simp only [rmOmegaS, rmOmegaM]
      rw [hexp]
      have : 0 < 1 - α := by linarith
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 - α) * L * α)
      nlinarith
    have h3 : Rs * α ≤ Rm := by nlinarith
    nlinarith

end LS.EconomicGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A "core" of capital goods: Rebelo (1991)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §15.7.1 (pp. 648–650):
`C_t = L^{1−α}(φ_tK_t)^α`, `I_t = A(1 − φ_t)K_t`, `K_{t+1} = (1 − δ)K_t + I_t` (15.7.1).

* The rental rate (15.7.2) (`eq_15_7_2`); capital growth `1 + ρ(φ)` (15.7.3) (`eq_15_7_3`);
  price and consumption growth (15.7.4a,b) (`eq_15_7_4`); the equilibrium condition (15.7.7)
  `[1 + ρ]^{1−α(1−σ)} = β(1 − δ + A)` (`eq_15_7_7`).
* Growth is positive iff `β(1 − δ + A) > 1` (`eq_15_7_8a`; the book's `≥ 1` gives nonnegative
  growth); finite utility is equivalent to (15.7.8b) `β(1 − δ + A)^{α(1−σ)} < 1`
  (`eq_15_7_8b`).
* Under (15.7.8) and `0 < δ ≤ 1` there is a unique equilibrium `φ ∈ (0, 1)`
  (`rebelo_unique_phi`).
* **Social efficiency** (p. 650): the balanced path is catching-up optimal for the planner
  `max ∑βᵗu(L^{1−α}s_t^α)`, `s_t = ((1 − δ + A)K_t − K_{t+1})/A` (`rebelo_bgp_optimal`).

Departure: at `φ = 1` the left side of (15.7.7) is `(1 − δ)^{1−α(1−σ)}`, strictly below the
right side only if `δ > 0` or `β(1 − δ + A) > 1`; we assume `δ > 0`.
-/

namespace LS.EconomicGrowth

open Filter Topology

/-- LS, (15.7.2), p. 649: the marginal product of capital in the consumption sector is
`αL^{1−α}(φK)^{α−1}`; equating it to `pA` gives the relative price `p = αL^{1−α}(φK)^{α−1}/A`. -/
theorem eq_15_7_2 {α L φ K A p : ℝ} (hφK : 0 < φ * K) (hA : 0 < A) :
    HasDerivAt (fun s => L ^ (1 - α) * s ^ α) (α * L ^ (1 - α) * (φ * K) ^ (α - 1)) (φ * K) ∧
      (α * L ^ (1 - α) * (φ * K) ^ (α - 1) = p * A ↔
        p = α * L ^ (1 - α) * (φ * K) ^ (α - 1) / A) := by
  refine ⟨?_, ?_⟩
  · convert (Real.hasDerivAt_rpow_const (p := α) (Or.inl hφK.ne')).const_mul (L ^ (1 - α))
      using 1
    ring
  · rw [eq_div_iff hA.ne']
    constructor <;> intro h <;> linarith

/-- LS, (15.7.3), p. 649: `K_{t+1}/K_t = (1 − δ) + A(1 − φ) ≡ 1 + ρ(φ)`. -/
theorem eq_15_7_3 {δ A φ K K' : ℝ} (hK : 0 < K) (h : K' = (1 - δ) * K + A * (1 - φ) * K) :
    K' / K = (1 - δ) + A * (1 - φ) := by
  rw [h]; field_simp

/-- LS, (15.7.4), p. 649: with `K_{t+1} = (1 + ρ)K_t`, constant `φ` and `p_t` from (15.7.2),
`p_{t+1}/p_t = (1 + ρ)^{α−1}` (15.7.4a), `C_{t+1}/C_t = (1 + ρ)^α`, and
`p_{t+1}K_{t+1}/(p_tK_t) = (1 + ρ)^α` (15.7.4b). -/
theorem eq_15_7_4 {α L φ K A g : ℝ} (hα : 0 < α) (hφ : 0 < φ) (hK : 0 < K) (hg : 0 < g) (hA : 0 < A)
    (hL : 0 < L) :
    let p : ℝ → ℝ := fun K => α * L ^ (1 - α) * (φ * K) ^ (α - 1) / A
    let C : ℝ → ℝ := fun K => L ^ (1 - α) * (φ * K) ^ α
    p (g * K) / p K = g ^ (α - 1) ∧ C (g * K) / C K = g ^ α ∧
      p (g * K) * (g * K) / (p K * K) = g ^ α := by
  intro p C
  have hφK : 0 < φ * K := mul_pos hφ hK
  have e1 : ∀ e : ℝ, (φ * (g * K)) ^ e = g ^ e * (φ * K) ^ e := fun e => by
    rw [show φ * (g * K) = g * (φ * K) by ring, Real.mul_rpow hg.le hφK.le]
  have h1 : 0 < (φ * K) ^ (α - 1) := Real.rpow_pos_of_pos hφK _
  have h2 : 0 < (φ * K) ^ α := Real.rpow_pos_of_pos hφK _
  have h3 : 0 < L ^ (1 - α) := Real.rpow_pos_of_pos hL _
  have hga : g ^ (α - 1) * g = g ^ α := by rw [← Real.rpow_add_one hg.ne']; ring_nf
  refine ⟨?_, ?_, ?_⟩
  · simp only [p, e1]
    field_simp
  · simp only [C, e1]
    field_simp
  · simp only [p, e1]
    field_simp
    rw [← hga]

/-- LS, (15.7.7), p. 649: from the Euler equation (15.7.6) with `r_{t+1} = p_{t+1}A` and the
rates (15.7.4), `[(1 + ρ)^α]^σ = β((1 − δ)p_{t+1} + r_{t+1})/p_t` holds iff
`(1 + ρ)^{1−α(1−σ)} = β(1 − δ + A)`. -/
theorem eq_15_7_7 {α σ β δ A g : ℝ} (hg : 0 < g) :
    (g ^ α) ^ σ = β * ((1 - δ) * g ^ (α - 1) + g ^ (α - 1) * A) ↔
      g ^ (1 - α * (1 - σ)) = β * (1 - δ + A) := by
  have hpos : 0 < g ^ (α - 1) := Real.rpow_pos_of_pos hg _
  have e : (g ^ α) ^ σ = g ^ (1 - α * (1 - σ)) * g ^ (α - 1) := by
    rw [← Real.rpow_mul hg.le, ← Real.rpow_add hg]; ring_nf
  rw [e, show β * ((1 - δ) * g ^ (α - 1) + g ^ (α - 1) * A) =
    β * (1 - δ + A) * g ^ (α - 1) by ring]
  exact mul_left_inj' hpos.ne'

/-- LS, (15.7.8a), p. 650: with `n = 1 − α(1 − σ) > 0` and `x = 1 − δ + A > 0`, the growth factor
`(βx)^{1/n}` of (15.7.7) exceeds one iff `βx > 1`, and is at least one iff `βx ≥ 1`. -/
theorem eq_15_7_8a {α σ β δ A : ℝ} (hn : 0 < 1 - α * (1 - σ)) (hx : 0 < β * (1 - δ + A)) :
    (1 < (β * (1 - δ + A)) ^ (1 / (1 - α * (1 - σ))) ↔ 1 < β * (1 - δ + A)) ∧
      (1 ≤ (β * (1 - δ + A)) ^ (1 / (1 - α * (1 - σ))) ↔ 1 ≤ β * (1 - δ + A)) :=
  spill_growth_pos_iff hx hn

/-- LS, (15.7.8b), p. 650: with `1 + ρ = (βx)^{1/n}`, `n = 1 − α(1 − σ) > 0`, consumption grows
at `(1 + ρ)^α`, and finite utility `β[(1 + ρ)^α]^{1−σ} < 1`, that is
`β(βx)^{α(1−σ)/n} < 1`, is equivalent to `βx^{α(1−σ)} < 1`. -/
theorem eq_15_7_8b {α σ β x : ℝ} (hn : 0 < 1 - α * (1 - σ)) (hβ : 0 < β) (hx : 0 < x) :
    β * (((β * x) ^ (1 / (1 - α * (1 - σ)))) ^ α) ^ (1 - σ) < 1 ↔ β * x ^ (α * (1 - σ)) < 1 := by
  set n := 1 - α * (1 - σ) with hndef
  have hβx : 0 < β * x := mul_pos hβ hx
  have e1 : (((β * x) ^ (1 / n)) ^ α) ^ (1 - σ) = (β * x) ^ (α * (1 - σ) / n) := by
    rw [← Real.rpow_mul hβx.le, ← Real.rpow_mul hβx.le]; ring_nf
  rw [e1]
  have hl : 0 < β * (β * x) ^ (α * (1 - σ) / n) := mul_pos hβ (Real.rpow_pos_of_pos hβx _)
  have e2 : (β * (β * x) ^ (α * (1 - σ) / n)) ^ n = β * x ^ (α * (1 - σ)) := by
    rw [Real.mul_rpow hβ.le (Real.rpow_nonneg hβx.le _), ← Real.rpow_mul hβx.le,
      show α * (1 - σ) / n * n = α * (1 - σ) by field_simp, Real.mul_rpow hβ.le hx.le,
      ← mul_assoc, ← Real.rpow_add hβ, show n + α * (1 - σ) = 1 by rw [hndef]; ring,
      Real.rpow_one]
  rw [← e2]
  constructor
  · intro h; exact Real.rpow_lt_one hl.le h hn
  · intro h
    by_contra hc; push Not at hc
    exact absurd h (not_lt.2 (Real.one_le_rpow hc hn.le))

/-- LS, p. 650: **the equilibrium `φ` is unique.** With `n = 1 − α(1 − σ) > 0`, `A > 0`,
`0 < δ ≤ 1`, (15.7.8a) `β(1 − δ + A) ≥ 1` and (15.7.8b) `β(1 − δ + A)^{α(1−σ)} < 1`, there is a
unique `φ ∈ (0, 1)` with `[1 − δ + A(1 − φ)]^n = β(1 − δ + A)`. -/
theorem rebelo_unique_phi {α σ β δ A : ℝ} (hn : 0 < 1 - α * (1 - σ)) (hA : 0 < A)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (h8a : 1 ≤ β * (1 - δ + A))
    (h8b : β * (1 - δ + A) ^ (α * (1 - σ)) < 1) :
    ∃! φ, 0 < φ ∧ φ < 1 ∧ (1 - δ + A * (1 - φ)) ^ (1 - α * (1 - σ)) = β * (1 - δ + A) := by
  set n := 1 - α * (1 - σ) with hndef
  set x := 1 - δ + A with hxdef
  have hx : 0 < x := by simp only [hxdef]; linarith
  set h : ℝ → ℝ := fun φ => (1 - δ + A * (1 - φ)) ^ n with hh
  have hanti : StrictAntiOn h (Set.Icc 0 1) := fun a ha b hb hab => by
    simp only [hh]
    exact Real.rpow_lt_rpow (by nlinarith [hb.2]) (by nlinarith) hn
  have hcont : ContinuousOn h (Set.Icc 0 1) := fun φ hφ =>
    ((continuousAt_const.add (continuousAt_const.mul (continuousAt_const.sub
      continuousAt_id))).rpow_const (Or.inr hn.le)).continuousWithinAt
  have h0 : β * x < h 0 := by
    simp only [hh, sub_zero, mul_one]
    rw [← hxdef]
    have e : x ^ n = x * x ^ (-(α * (1 - σ))) := by
      have h' : (1 : ℝ) + -(α * (1 - σ)) ≠ 0 := by
        have : (1 : ℝ) + -(α * (1 - σ)) = n := by rw [hndef]; ring
        rw [this]; exact hn.ne'
      rw [← Real.rpow_one_add' hx.le h']
      congr 1
    rw [e, Real.rpow_neg hx.le]
    have hxe : 0 < x ^ (α * (1 - σ)) := Real.rpow_pos_of_pos hx _
    rw [lt_mul_inv_iff₀ hxe]
    nlinarith
  have h1 : h 1 < β * x := by
    simp only [hh, sub_self, mul_zero, add_zero]
    have : (1 - δ) ^ n < 1 := Real.rpow_lt_one (by linarith) (by linarith) hn
    linarith
  obtain ⟨φ, hφ, hφeq⟩ := intermediate_value_Icc' (zero_le_one) hcont ⟨h1.le, h0.le⟩
  have hφ0 : 0 < φ := by
    rcases eq_or_lt_of_le hφ.1 with e | e
    · rw [← e] at hφeq; linarith
    · exact e
  have hφ1 : φ < 1 := by
    rcases eq_or_lt_of_le hφ.2 with e | e
    · rw [e] at hφeq; linarith
    · exact e
  refine ⟨φ, ⟨hφ0, hφ1, hφeq⟩, fun ψ ⟨hψ0, hψ1, hψ⟩ => ?_⟩
  exact hanti.injOn ⟨hψ0.le, hψ1.le⟩ hφ (hψ.trans hφeq.symm)

/-- The Rebelo planner's feasible set: `K, K′ > 0`, nonnegative investment `K′ ≥ (1 − δ)K` and
positive consumption, `K′ < (1 − δ + A)K`. -/
def rebeloG (δ A : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 < x.1 ∧ 0 < x.2 ∧ (1 - δ) * x.1 ≤ x.2 ∧ x.2 < (1 - δ + A) * x.1}

/-- The Rebelo planner's return `u(L^{1−α}s^α)`, `s = ((1 − δ + A)K − K′)/A = φK`. -/
noncomputable def rebeloF (σ α L δ A : ℝ) (k k' : ℝ) : ℝ :=
  lsU σ (L ^ (1 - α) * (((1 - δ + A) * k - k') / A) ^ α)

/-- LS, p. 650: **the Rebelo balanced path is socially efficient.** With `0 < α < 1`, `A > 0`,
`g > 0` solving (15.7.7), `g^{1−α(1−σ)} = β(1 − δ + A)`, `1 − δ ≤ g < 1 − δ + A` (so
`φ = (1 − δ + A − g)/A ∈ (0, 1]`), the path `K_t = K₀gᵗ` is feasible and catching-up optimal for
`max ∑βᵗu(L^{1−α}(φ_tK_t)^α)` subject to (15.7.1). -/
theorem rebelo_bgp_optimal {σ β α L δ A g K0 : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β) (hα0 : 0 < α)
    (hα1 : α < 1) (hL : 0 < L) (hA : 0 < A) (hg : 0 < g)
    (hgeq : g ^ (1 - α * (1 - σ)) = β * (1 - δ + A)) (hg1 : 1 - δ ≤ g)
    (hgx : g < 1 - δ + A) (hK0 : 0 < K0) :
    (∀ t, ((fun t : ℕ => K0 * g ^ t) t, (fun t : ℕ => K0 * g ^ t) (t + 1)) ∈ rebeloG δ A) ∧
      DPExtensions.EulerTransversality.CatchingUp (rebeloG δ A) (rebeloF σ α L δ A) β
        (fun t : ℕ => K0 * g ^ t) := by
  set x := 1 - δ + A with hxdef
  have hx : 0 < x := by linarith
  set φ := (x - g) / A with hφ
  have hφ0 : 0 < φ := div_pos (by linarith) hA
  set K : ℕ → ℝ := fun t => K0 * g ^ t with hK
  have hKp : ∀ t, 0 < K t := fun t => by positivity
  have hKs : ∀ t, K (t + 1) = g * K t := fun t => by simp only [K, pow_succ]; ring
  have hs : ∀ t, (x * K t - K (t + 1)) / A = φ * K t := fun t => by
    rw [hKs t, hφ]; field_simp
  have hsp : ∀ t, 0 < φ * K t := fun t => mul_pos hφ0 (hKp t)
  have hL' : 0 < L ^ (1 - α) := Real.rpow_pos_of_pos hL _
  set c0 := L ^ (1 - α) * (φ * K0) ^ α with hc0
  have hc0p : 0 < c0 := mul_pos hL' (Real.rpow_pos_of_pos (mul_pos hφ0 hK0) _)
  have hC : ∀ t, L ^ (1 - α) * (φ * K t) ^ α = c0 * (g ^ α) ^ t := fun t => by
    simp only [K, hc0]
    rw [show φ * (K0 * g ^ t) = φ * K0 * g ^ t by ring,
      Real.mul_rpow (mul_pos hφ0 hK0).le (pow_nonneg hg.le t), basics_pow_rpow hg.le]
    ring
  set r0 := α * L ^ (1 - α) * (φ * K0) ^ (α - 1) with hr0
  have hr0p : 0 < r0 := mul_pos (mul_pos hα0 hL') (Real.rpow_pos_of_pos (mul_pos hφ0 hK0) _)
  have hr : ∀ t, α * L ^ (1 - α) * (φ * K t) ^ (α - 1) = r0 * (g ^ (α - 1)) ^ t := fun t => by
    simp only [K, hr0]
    rw [show φ * (K0 * g ^ t) = φ * K0 * g ^ t by ring,
      Real.mul_rpow (mul_pos hφ0 hK0).le (pow_nonneg hg.le t), basics_pow_rpow hg.le]
    ring
  have hga : 0 < g ^ α := Real.rpow_pos_of_pos hg _
  set m : ℕ → ℝ := fun t => (c0 * (g ^ α) ^ t) ^ (-σ) with hm
  have hm' : ∀ t, m t = c0 ^ (-σ) * ((g ^ α) ^ (-σ)) ^ t := fun t => by
    simp only [hm]; rw [Real.mul_rpow hc0p.le (pow_nonneg hga.le t), basics_pow_rpow hga.le]
  have hmpos : ∀ t, 0 < m t := fun t => Real.rpow_pos_of_pos (by positivity) _
  -- the key growth identity `β x (g^α)^{−σ} g^{α−1} = 1`
  have hkey : β * x * ((g ^ α) ^ (-σ) * g ^ (α - 1)) = 1 := by
    have e : (g ^ α) ^ (-σ) * g ^ (α - 1) = (g ^ (1 - α * (1 - σ)))⁻¹ := by
      rw [← Real.rpow_mul hg.le, ← Real.rpow_add hg, ← Real.rpow_neg hg.le]; ring_nf
    rw [e, hgeq]
    have : 0 < β * x := by rw [← hgeq]; exact Real.rpow_pos_of_pos hg _
    field_simp
  set P : ℕ → ℝ := fun t => m t * (r0 * (g ^ (α - 1)) ^ t) with hP
  have hPpos : ∀ t, 0 < P t := fun t => mul_pos (hmpos t) (mul_pos hr0p (by positivity))
  have hP1 : ∀ t, P (t + 1) = P t * ((g ^ α) ^ (-σ) * g ^ (α - 1)) := fun t => by
    simp only [hP, hm', pow_succ]; ring
  refine ⟨fun t => ⟨hKp t, hKp (t + 1), ?_, ?_⟩, ?_⟩
  · rw [hKs t]
    exact mul_le_mul_of_nonneg_right hg1 (hKp t).le
  · rw [hKs t]
    exact mul_lt_mul_of_pos_right hgx (hKp t)
  refine DPExtensions.EulerTransversality.euler_tvc_sufficient hβ.le
    (p := fun t => (P t * x / A) • LinearMap.id) (q := fun t => (-(P t / A)) • LinearMap.id)
    (fun t a b hab => ?_) (fun t v => ?_) (fun y hy t => ?_) ?_ |>.1
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, rebeloF]
    obtain ⟨ha, -, -, hab⟩ := hab
    simp only at ha hab
    rw [← hxdef, hs t]
    set s := (x * a - b) / A with hsdef
    have hs0 : 0 < s := div_pos (by linarith) hA
    have ht := DPExtensions.EulerTransversality.concave_tangent
      (Real.strictConcaveOn_rpow hα0 hα1).concaveOn (Set.mem_Ici.2 (hsp t).le)
      (Set.mem_Ici.2 hs0.le) (Real.hasDerivAt_rpow_const (p := α) (Or.inl (hsp t).ne'))
    have hCa : L ^ (1 - α) * s ^ α ≤ L ^ (1 - α) * (φ * K t) ^ α +
        α * L ^ (1 - α) * (φ * K t) ^ (α - 1) * (s - φ * K t) := by
      have := mul_le_mul_of_nonneg_left ht hL'.le
      linarith
    have hu := basics_lsU_le hσ (mul_pos hL' (Real.rpow_pos_of_pos (hsp t) α)) (mul_pos hL'
      (Real.rpow_pos_of_pos hs0 α))
    rw [hC t, hr t] at hCa
    rw [hC t] at hu ⊢
    have hmt : m t = (c0 * (g ^ α) ^ t) ^ (-σ) := rfl
    rw [← hmt] at hu
    have hsd : s - φ * K t = (x * (a - K t) - (b - K (t + 1))) / A := by
      rw [← hs t, hsdef]; field_simp; ring
    rw [hsd] at hCa
    have key := mul_le_mul_of_nonneg_left (sub_le_sub_right hCa (c0 * (g ^ α) ^ t))
      (hmpos t).le
    have e : m t * (c0 * (g ^ α) ^ t + r0 * (g ^ (α - 1)) ^ t *
        ((x * (a - K t) - (b - K (t + 1))) / A) - c0 * (g ^ α) ^ t) =
        P t * x / A * (a - K t) + -(P t / A) * (b - K (t + 1)) := by
      simp only [hP]; field_simp; ring
    linarith
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    rw [hP1]
    field_simp
    linear_combination (P t * v) * hkey
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have hyt : 0 < y t := by
      rcases t with _ | t
      · rw [hy.1]; exact hKp 0
      · exact (hy.2 t).2.1
    exact mul_nonneg (div_nonneg (mul_nonneg (hPpos t).le hx.le) hA.le) hyt.le
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have hPt : ∀ t, P t = P 0 * ((g ^ α) ^ (-σ) * g ^ (α - 1)) ^ t := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [hP1, ih, pow_succ]; ring
    have hr1 : β * ((g ^ α) ^ (-σ) * g ^ (α - 1)) * g < 1 := by
      have : β * ((g ^ α) ^ (-σ) * g ^ (α - 1)) * g = g / x := by
        rw [eq_div_iff hx.ne']; linear_combination g * hkey
      rw [this, div_lt_one hx]; exact hgx
    have hr0' : 0 ≤ β * ((g ^ α) ^ (-σ) * g ^ (α - 1)) * g := by positivity
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0' hr1).const_mul (P 0 * x / A * K0)
    rw [mul_zero] at hlim
    refine hlim.congr fun t => ?_
    rw [hPt t]
    simp only [mul_pow]
    ring

end LS.EconomicGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Research labour enjoying an externality: Romer (1990)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §15.7.2 (pp. 650–652):
`A_{t+1} − A_t = ηA_t(1 − φ_t)L`.

* Without the externality (`A_{t+1} − A_t = η(1 − φ_t)L ≤ ηL`) no growth factor above one can be
  sustained (`rm90_no_growth_without_externality`); with it, (15.7.9) (`eq_15_7_9`).
* (15.7.10) is (15.6.7b)–(15.6.8) with `φL` for `L` (`eq_15_7_10`); the indifference condition
  gives `φ = R_m/(αηL)` (15.7.11) (`eq_15_7_11`) and the growth factor (15.7.12)
  (`eq_15_7_12`).
* (15.7.13): a solution `R_m ∈ (0, αηL)` exists iff `β(1 + αηL) > 1`, and it is unique
  (`eq_15_7_13`); scale effect (`rm90_scale_effect`).
* **The planner** (beyond the text: "it can also be shown"): in the variables `(M, A)`,
  `M = AZ`, the planner's problem is the two-sector problem of `UzawaLucas` with
  `B = L^{1−α}`, `δ = 1` and `ηL` in place of `A`; its balanced path is optimal
  (`rm90_planner_optimal`), grows at `[β(1 + ηL)]^{1/σ}`, above the laissez-faire rate
  (`rm90_growth_below_optimum`).
* **Correction** (p. 652): "the laissez-faire outcome continues to produce a smaller quantity of
  each input" is false in general: at `α = 1/2`, `β = 9/10`, `η = L = 1`, `σ = 1`,
  `Z_m = 319/12800 > Z_s = 1/80` (`rm90_inputs_printed_false`).
-/

namespace LS.EconomicGrowth

open Filter Topology

/-- LS, p. 650: **without the externality there is no sustained growth.** If
`A_{t+1} − A_t ≤ ηL` (inventions `η(1 − φ_t)L` bounded by `ηL`), no growth factor `γ > 1` can
be sustained: `A_{t+1} ≥ γA_t` for all `t` is impossible when `A₀ > 0`. -/
theorem rm90_no_growth_without_externality {η L γ : ℝ} {A : ℕ → ℝ} (hA0 : 0 < A 0)
    (hγ : 1 < γ) (hbound : ∀ t, A (t + 1) - A t ≤ η * L) : ¬ ∀ t, γ * A t ≤ A (t + 1) := by
  intro hg
  have hgrow : ∀ t, γ ^ t * A 0 ≤ A t := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ]
      nlinarith [hg t]
  have htend : Tendsto (fun t : ℕ => (γ - 1) * (γ ^ t * A 0)) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hγ).atTop_mul_const hA0).const_mul_atTop (by linarith)
  obtain ⟨t, ht⟩ := (htend.eventually (eventually_gt_atTop (η * L))).exists
  have := hg t
  have := hgrow t
  have := hbound t
  nlinarith

/-- LS, (15.7.9), p. 651: with the externality, `A_{t+1}/A_t = 1 + η(1 − φ_t)L`. -/
theorem eq_15_7_9 {η L φ A A' : ℝ} (hA : 0 < A) (h : A' - A = η * A * (1 - φ) * L) :
    A' / A = 1 + η * (1 - φ) * L := by
  rw [div_eq_iff hA.ne']; linarith

/-- LS, (15.7.10), p. 651: with `φL` workers in final goods, the monopolist's quantity and profit
are (15.6.7b) and (15.6.8) with `φL` for `L`; the profit is proportional to `φL`. -/
theorem eq_15_7_10 {α φ L R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < 1 + R) :
    ((1 + R) / α - (1 + R)) * rmZm α (φ * L) R = rmOmegaM α (φ * L) R ∧
      rmOmegaM α (φ * L) R = φ * L * rmOmegaM α 1 R := by
  refine ⟨eq_15_6_8 hα0 hα1 hR, ?_⟩
  simp only [rmOmegaM]
  ring

/-- LS, (15.7.11), p. 651: the indifference condition
`(1 − α)(φL)^{−α}A_tZ_m^α = ηA_tΩ_m(R_m)/R_m` holds iff `φ = R_m/(αηL)`. -/
theorem eq_15_7_11 {α η L φ A R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η) (hL : 0 < L)
    (hφ : 0 < φ) (hA : 0 < A) (hR : 0 < R) :
    (1 - α) * (φ * L) ^ (-α) * A * (rmZm α (φ * L) R) ^ α =
        η * A * rmOmegaM α (φ * L) R / R ↔ φ = R / (α * η * L) := by
  have hR1 : 0 < 1 + R := by linarith
  have hW : 0 < φ * L := mul_pos hφ hL
  have hc : 0 < α / (1 + R) := div_pos hα0 hR1
  have h1α : 0 < 1 - α := by linarith
  set q := (α / (1 + R)) ^ (α / (1 - α)) with hq
  have hqp : 0 < q := Real.rpow_pos_of_pos hc _
  have hZ : (rmZm α (φ * L) R) ^ α * (φ * L) ^ (-α) = α ^ (α / (1 - α)) * q := by
    simp only [rmZm]
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hW.le, mul_assoc,
      ← Real.rpow_add hW, add_neg_cancel, Real.rpow_zero, mul_one, ← Real.rpow_mul
      (by positivity), show α ^ 2 / (1 + R) = α * (α / (1 + R)) by ring,
      Real.mul_rpow hα0.le hc.le, hq]
    congr 2 <;> ring
  have hexp : α ^ (1 / (1 - α)) = α ^ (α / (1 - α)) * α := by
    rw [← Real.rpow_add_one hα0.ne']; congr 1; field_simp; ring
  have hαe : 0 < α ^ (α / (1 - α)) := Real.rpow_pos_of_pos hα0 _
  have hlhs : (1 - α) * (φ * L) ^ (-α) * A * (rmZm α (φ * L) R) ^ α =
      (1 - α) * A * (α ^ (α / (1 - α)) * q) := by rw [← hZ]; ring
  have hrhs : η * A * rmOmegaM α (φ * L) R / R =
      (1 - α) * A * (α ^ (α / (1 - α)) * q) * (α * η * φ * L / R) := by
    simp only [rmOmegaM]; rw [hexp, ← hq]; field_simp
  rw [hlhs, hrhs]
  have hpos : 0 < (1 - α) * A * (α ^ (α / (1 - α)) * q) := by positivity
  constructor
  · intro h
    have : α * η * φ * L / R = 1 := by
      have := mul_left_cancel₀ hpos.ne' (h.symm.trans (mul_one _).symm)
      exact this
    rw [div_eq_one_iff_eq hR.ne'] at this
    rw [eq_div_iff (by positivity)]; linarith
  · intro h
    rw [h]; field_simp

/-- LS, (15.7.12), p. 651: substituting (15.7.11) into (15.7.9),
`A_{t+1}/A_t = 1 + ηL − R_m/α`. -/
theorem eq_15_7_12 {α η L R : ℝ} (hα : 0 < α) (hη : 0 < η) (hL : 0 < L) :
    1 + η * (1 - R / (α * η * L)) * L = 1 + η * L - R / α := by
  field_simp
  ring

/-- LS, (15.7.13), p. 652: with `σ > 0`, `β ∈ (0, 1)` and `αηL > 0`, the equation
`1 + ηL − R/α = [β(1 + R)]^{1/σ}` has a solution `R ∈ (0, αηL)` (positive growth, `φ ∈ (0, 1)`)
iff `β(1 + αηL) > 1`, and at most one solution in `[0, αηL]`. -/
theorem eq_15_7_13 {α η L σ β : ℝ} (hα : 0 < α) (hη : 0 < η) (hL : 0 < L) (hσ : 0 < σ)
    (hβ : 0 < β) (hβ1 : β < 1) :
    ((∃ R, 0 < R ∧ R < α * η * L ∧ 1 + η * L - R / α = (β * (1 + R)) ^ (1 / σ)) ↔
      1 < β * (1 + α * η * L)) ∧
    ∀ R₁ R₂, 0 ≤ R₁ → R₁ ≤ α * η * L → 0 ≤ R₂ → R₂ ≤ α * η * L →
      1 + η * L - R₁ / α = (β * (1 + R₁)) ^ (1 / σ) →
      1 + η * L - R₂ / α = (β * (1 + R₂)) ^ (1 / σ) → R₁ = R₂ := by
  set g : ℝ → ℝ := fun R => (β * (1 + R)) ^ (1 / σ) - (1 + η * L - R / α) with hg
  have he : 0 < 1 / σ := by positivity
  have hmono : StrictMonoOn g (Set.Ici 0) := fun a ha b hb hab => by
    have ha' : (0 : ℝ) ≤ a := ha
    have h1 : (β * (1 + a)) ^ (1 / σ) < (β * (1 + b)) ^ (1 / σ) :=
      Real.rpow_lt_rpow (by positivity) (by nlinarith) he
    have h2 : a / α < b / α := div_lt_div_of_pos_right hab hα
    simp only [hg]
    linarith
  have hcont : ContinuousOn g (Set.Icc 0 (α * η * L)) := fun R hR => by
    have hR0 : (0 : ℝ) ≤ R := hR.1
    refine ContinuousAt.continuousWithinAt ?_
    refine ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).rpow_const
      (Or.inr he.le)).sub ?_
    exact continuousAt_const.sub (continuousAt_id.div_const α)
  have hg0 : g 0 < 0 := by
    simp only [hg, add_zero, mul_one, zero_div, sub_zero]
    have : β ^ (1 / σ) < 1 := Real.rpow_lt_one hβ.le hβ1 he
    nlinarith [mul_pos hη hL]
  have hgtop : g (α * η * L) = (β * (1 + α * η * L)) ^ (1 / σ) - 1 := by
    simp only [hg]; field_simp; ring
  have hroot : ∀ R, (1 + η * L - R / α = (β * (1 + R)) ^ (1 / σ) ↔ g R = 0) := fun R => by
    simp only [hg]; constructor <;> intro h <;> linarith
  refine ⟨⟨fun ⟨R, hR0, hR1, hR⟩ => ?_, fun h => ?_⟩, fun R₁ R₂ h1 _ h2 _ e1 e2 => ?_⟩
  · have hgR : g R = 0 := (hroot R).1 hR
    have hlt : g R < g (α * η * L) := hmono (Set.mem_Ici.2 hR0.le)
      (Set.mem_Ici.2 (by positivity)) hR1
    rw [hgtop, hgR] at hlt
    have : 1 < (β * (1 + α * η * L)) ^ (1 / σ) := by linarith
    exact (spill_growth_pos_iff (by positivity) hσ).1.1 this
  · have htop : 0 < g (α * η * L) := by
      rw [hgtop]
      linarith [(spill_growth_pos_iff (by positivity) hσ).1.2 h]
    obtain ⟨R, hR, hgR⟩ := intermediate_value_Icc (by positivity) hcont ⟨hg0.le, htop.le⟩
    have hR0 : 0 < R := by
      rcases eq_or_lt_of_le hR.1 with e | e
      · rw [← e] at hgR; linarith
      · exact e
    have hR1 : R < α * η * L := by
      rcases eq_or_lt_of_le hR.2 with e | e
      · rw [e] at hgR; linarith
      · exact e
    exact ⟨R, hR0, hR1, (hroot R).2 hgR⟩
  · exact hmono.injOn h1 h2 (((hroot R₁).1 e1).trans ((hroot R₂).1 e2).symm)

/-- LS, p. 652: **scale effect.** If `R_i` solves (15.7.13) at labour force `L_i`, with
`R₂ ≥ 0`, and `L₁ < L₂`, then `R₁ < R₂`. -/
theorem rm90_scale_effect {α η σ β L₁ L₂ R₁ R₂ : ℝ} (hα : 0 < α) (hη : 0 < η) (hσ : 0 < σ)
    (hβ : 0 < β) (hR₂ : 0 ≤ R₂) (hL : L₁ < L₂)
    (h₁ : 1 + η * L₁ - R₁ / α = (β * (1 + R₁)) ^ (1 / σ))
    (h₂ : 1 + η * L₂ - R₂ / α = (β * (1 + R₂)) ^ (1 / σ)) : R₁ < R₂ := by
  by_contra hc
  push Not at hc
  have he : 0 < 1 / σ := by positivity
  have h1 : (β * (1 + R₂)) ^ (1 / σ) ≤ (β * (1 + R₁)) ^ (1 / σ) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) he.le
  have h2 : R₂ / α ≤ R₁ / α := div_le_div_of_nonneg_right hc hα.le
  nlinarith [mul_lt_mul_of_pos_left hL hη]

/-- LS, p. 652 (beyond the text): **the Romer (1990) planner's balanced path is optimal.** In the
variables `(M, A)` (`M = AZ` total intermediates, `A` the variety), with
`φA = ((1 + ηL)A − A′)/(ηL)`, the planner's consumption is `L^{1−α}M^α(φA)^{1−α} − M′`: the
two-sector technology with `B = L^{1−α}`, `δ = 1` and `ηL` for `A`. If `κ > 0` has
`αL^{1−α}κ^α = (1 + ηL)κ` (so `Z = κφ` and `1 + R_s = 1 + ηL`), and `γ ≥ 1` has
`γ^σ = β(1 + ηL)` and `βγ^{1−σ} < 1`, the path `A_t = A₀γᵗ`, `M_t = κφA_t`,
`φ = (1 + ηL − γ)/(ηL)`, is catching-up optimal. -/
theorem rm90_planner_optimal {σ β α η L κ γ A0 : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β) (hα0 : 0 < α)
    (hα1 : α < 1) (hη : 0 < η) (hL : 0 < L) (hκ : 0 < κ)
    (hκeq : α * L ^ (1 - α) * κ ^ α = (η * L + 1) * κ) (hγ1 : 1 ≤ γ)
    (hγσ : γ ^ σ = β * (1 + η * L)) (hfin : β * γ ^ (1 - σ) < 1) (hA0 : 0 < A0) :
    let xs : ℕ → ℝ × ℝ := fun t =>
      (κ * ((1 + η * L - γ) / (η * L) * (A0 * γ ^ t)), A0 * γ ^ t)
    (∀ t, (xs t, xs (t + 1)) ∈ ulG (L ^ (1 - α)) α 1 (η * L)) ∧
      DPExtensions.EulerTransversality.CatchingUp (ulG (L ^ (1 - α)) α 1 (η * L))
        (ulF σ (L ^ (1 - α)) α 1 (η * L)) β xs :=
  ul_bgp_optimal hσ hβ (Real.rpow_pos_of_pos hL _) hα0 hα1 (mul_pos hη hL)
    (by linarith [mul_pos hη hL]) hκ hκeq hγ1 hγσ hfin hA0

/-- LS, p. 652: **laissez-faire growth is below the optimum.** If `R_m < αηL` (`φ_m > 0`), then
`[β(1 + R_m)]^{1/σ} < [β(1 + ηL)]^{1/σ}` (`α < 1`). -/
theorem rm90_growth_below_optimum {α η L σ β R : ℝ} (hα1 : α < 1) (hη : 0 < η) (hL : 0 < L)
    (hσ : 0 < σ) (hβ : 0 < β) (hR : 0 ≤ R) (hRm : R < α * η * L) :
    (β * (1 + R)) ^ (1 / σ) < (β * (1 + η * L)) ^ (1 / σ) := by
  have : α * η * L < η * L := by nlinarith [mul_pos hη hL]
  exact Real.rpow_lt_rpow (by positivity) (by nlinarith) (by positivity)

/-- LS, p. 652, **printed claim false**: "the laissez-faire outcome continues to produce a smaller
quantity of each input". At `α = 1/2`, `β = 9/10`, `η = L = 1`, `σ = 1`: the laissez-faire rate
`R_m = 11/29` solves (15.7.13) in `(0, αηL)`, with `φ_m = 22/29` and
`Z_m = (α²/(1 + R_m))^{1/(1−α)}φ_mL = 319/12800`; the planner's balanced path (`γ = 9/5`,
`φ_s = 1/5`, `κ = 1/16`) is optimal and has `Z_s = κφ_s = 1/80 < Z_m`. -/
theorem rm90_inputs_printed_false :
    (1 + 1 * 1 - (11 / 29 : ℝ) / (1 / 2) = ((9 / 10 : ℝ) * (1 + 11 / 29)) ^ (1 / (1 : ℝ))) ∧
    (0 : ℝ) < 11 / 29 ∧ (11 / 29 : ℝ) < 1 / 2 * 1 * 1 ∧
    (11 / 29 : ℝ) / (1 / 2 * 1 * 1) = 22 / 29 ∧
    rmZm (1 / 2) (22 / 29 * 1) (11 / 29) = 319 / 12800 ∧
    (1 / 2 : ℝ) * (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) * (1 / 16 : ℝ) ^ (1 / 2 : ℝ) =
      (1 * 1 + 1) * (1 / 16) ∧
    (9 / 5 : ℝ) ^ (1 : ℝ) = 9 / 10 * (1 + 1 * 1) ∧
    (1 + 1 * 1 - 9 / 5 : ℝ) / (1 * 1) = 1 / 5 ∧
    (1 / 16 : ℝ) * (1 / 5) = 1 / 80 ∧ (1 / 80 : ℝ) < 319 / 12800 := by
  have hsq : (1 / 16 : ℝ) ^ (1 / 2 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ (2 : ℝ) by norm_num [Real.rpow_two],
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hZ : rmZm (1 / 2) (22 / 29 * 1) (11 / 29) = 319 / 12800 := by
    simp only [rmZm]
    rw [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num, Real.rpow_two]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hZ, ?_, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  rw [hsq, Real.one_rpow]
  norm_num

/-- LS, p. 652: the planner's path in `rm90_inputs_printed_false` is optimal: the parameters
`α = 1/2`, `β = 9/10`, `η = L = 1`, `σ = 1`, `κ = 1/16`, `γ = 9/5` satisfy the hypotheses of
`rm90_planner_optimal`. -/
theorem rm90_inputs_printed_false_optimal {A0 : ℝ} (hA0 : 0 < A0) :
    DPExtensions.EulerTransversality.CatchingUp (ulG ((1 : ℝ) ^ (1 - (1 / 2 : ℝ))) (1 / 2) 1
      (1 * 1)) (ulF 1 ((1 : ℝ) ^ (1 - (1 / 2 : ℝ))) (1 / 2) 1 (1 * 1)) (9 / 10)
      (fun t : ℕ => ((1 / 16 : ℝ) * ((1 + 1 * 1 - 9 / 5) / (1 * 1) * (A0 * (9 / 5) ^ t)),
        A0 * (9 / 5 : ℝ) ^ t)) := by
  have hsq : (1 / 16 : ℝ) ^ (1 / 2 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ (2 : ℝ) by norm_num [Real.rpow_two],
      ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (rm90_planner_optimal (σ := 1) (β := 9 / 10) (α := 1 / 2) (η := 1) (L := 1)
    (κ := 1 / 16) (γ := 9 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [hsq, Real.one_rpow]; norm_num)
    (by norm_num) (by rw [Real.rpow_one]; norm_num)
    (by rw [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero]; norm_num) hA0).2

end LS.EconomicGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises of Chapter 15

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, Exercises 15.1–15.6
(pp. 654–659), all donated by Rodolfo Manuelli. The analytic parts are proved.

* **15.1** (productive government spending): the interior first-order conditions
  (`exercise_15_1_a_static`, `exercise_15_1_a_euler`, from the perturbation lemma
  `ex15_euler_of_localMax`), the steady state (`exercise_15_1_b`), comparative statics in `β` for
  Cobb–Douglas (`exercise_15_1_c`), and `I/Y = αδ/(ρ + δ)`, `G/Y = η` independent of `z`
  (`exercise_15_1_d`).
* **15.2** (leisure): the capital–labour ratio is unique and independent of `g`
  (`exercise_15_2_a`); the marginal rate of substitution (`exercise_15_2_b_mrs`) and Cobb–Douglas
  employment in closed form (`exercise_15_2_b`); without government spending employment does not
  depend on `z` and output rises with `z`, with `g > 0` employment falls with productivity, and
  higher `z` raises `k/n` (`exercise_15_2_b_z`, `exercise_15_2_b_kappa`); `g` never raises `k/n`,
  but raises employment and output per capita when `µ < 1` (`exercise_15_2_c`).
* **15.3** (vintage capital): the steady state exists and is unique (`exercise_15_3_b`); with
  strictly concave utility no period-two cycle satisfies the Euler equations
  (`exercise_15_3_c_no_cycle`); with linear utility period-two cycles are optimal
  (`exercise_15_3_c_cycle`, an instance `exercise_15_3_c_example`).
* **15.4** (excess capacity): the optimal utilisation rule (`exercise_15_4_a`); at the steady
  state capital is fully utilised (`exercise_15_4_bc`), and no steady state has idle capacity
  (`exercise_15_4_idle`); utilisation is full at every productivity level (`exercise_15_4_d`).
* **15.5** (heterogeneity): the steady-state interest rate is `β⁻¹ − 1` whatever the `uᵢ`
  (`exercise_15_5_b_i`); consumption mirrors initial wealth, `cᵢ = rkᵢ₀ + w`
  (`exercise_15_5_b_ii`); the policy experiments (`exercise_15_5_c`).
* **15.6** (taxes): the second planner's Euler equation and steady state (`exercise_15_6_a`);
  a lower tax rate raises steady-state capital, output and consumption (`exercise_15_6_b`); the
  competitive version: the after-tax return is `β⁻¹ − 1 + δ` and the pre-tax rental falls with
  the tax rate (`exercise_15_6_c`).

Not formalised: global convergence in 15.6(a) and the transition in 15.6(b) (dynamics of an
equilibrium with distorting taxes, beyond the text, deferred).
-/

namespace LS.EconomicGrowth

open Filter Topology

/-- **The two-period perturbation** (the Euler equation as a necessary condition): if
`ε ↦ u(a − ε) + βu(b + F(ε))` has a local maximum at `0`, with `F(0) = 0`, `F′(0) = R`, then
`u′(a) = βu′(b)R`. -/
theorem ex15_euler_of_localMax {u : ℝ → ℝ} {F : ℝ → ℝ} {ua ub β a b R : ℝ}
    (hua : HasDerivAt u ua a) (hub : HasDerivAt u ub b) (hF : HasDerivAt F R 0) (hF0 : F 0 = 0)
    (hmax : IsLocalMax (fun e => u (a - e) + β * u (b + F e)) 0) : ua = β * ub * R := by
  have h1 : HasDerivAt (fun e => u (a - e)) (ua * (-1)) 0 := by
    have hua' : HasDerivAt u ua (a - 0) := by rwa [sub_zero]
    exact hua'.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_sub a)
  have h2 : HasDerivAt (fun e => u (b + F e)) (ub * R) 0 := by
    have hub' : HasDerivAt u ub (b + F 0) := by rwa [hF0, add_zero]
    exact hub'.comp (0 : ℝ) (hF.const_add b)
  have h0 := hmax.hasDerivAt_eq_zero (h1.add (h2.const_mul β))
  linarith

/-- LS, Exercise 15.1(a), p. 654: **the static condition.** If `g ↦ f(k, g) − g` has a local
maximum at an interior `g` with derivative `f_g`, then `f_g(k, g) = 1`; conversely, for `f`
concave in `g`, `f_g(k, g) = 1` makes `g` a global maximiser. -/
theorem exercise_15_1_a_static {h : ℝ → ℝ} {g fg : ℝ} (hd : HasDerivAt h fg g) :
    (IsLocalMax (fun g => h g - g) g → fg = 1) ∧
      (ConcaveOn ℝ Set.univ h → fg = 1 → ∀ g', h g' - g' ≤ h g - g) := by
  refine ⟨fun hmax => ?_, fun hc h1 g' => ?_⟩
  · have := hmax.hasDerivAt_eq_zero (hd.sub (hasDerivAt_id' g))
    linarith
  · have := DPExtensions.EulerTransversality.concave_tangent hc (Set.mem_univ g)
      (Set.mem_univ g') hd
    rw [h1] at this
    linarith

/-- LS, Exercise 15.1(a), p. 654: **the Euler equation.** If moving one unit of consumption from
`t` into `k_{t+1}` (output `f(k_{t+1}, g_{t+1})`, depreciation `δ`) is not locally improving, then
`u′(c_t) = βu′(c_{t+1})[f_k(k_{t+1}, g_{t+1}) + 1 − δ]`. -/
theorem exercise_15_1_a_euler {u f : ℝ → ℝ} {ua ub β δ ct ct1 k fk : ℝ}
    (hua : HasDerivAt u ua ct) (hub : HasDerivAt u ub ct1) (hf : HasDerivAt f fk k)
    (hmax : IsLocalMax (fun e => u (ct - e) + β * u (ct1 + (f (k + e) - f k + (1 - δ) * e)))
      0) :
    ua = β * ub * (fk + 1 - δ) := by
  have hF : HasDerivAt (fun e => f (k + e) - f k + (1 - δ) * e) (fk + (1 - δ)) 0 := by
    have h1 : HasDerivAt (fun e => f (k + e)) fk 0 := by
      have hf' : HasDerivAt f fk (k + 0) := by rwa [add_zero]
      exact hf'.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add k) |>.congr_deriv (mul_one _)
    exact (h1.sub_const (f k)).add ((hasDerivAt_id' (0 : ℝ)).const_mul (1 - δ))
      |>.congr_deriv (by ring)
  have := ex15_euler_of_localMax hua hub hF (by simp) hmax
  rw [this]; ring

/-- LS, Exercise 15.1(b), p. 654: **the steady state.** With constant consumption and
`u′(c) > 0`, the Euler equation holds iff `f_k(k, g) = β⁻¹ − (1 − δ)`; together with the static
condition `f_g(k, g) = 1` this characterises the steady state. -/
theorem exercise_15_1_b {uc β δ fk : ℝ} (huc : 0 < uc) (hβ : 0 < β) :
    uc = β * uc * (fk + 1 - δ) ↔ fk = β⁻¹ - (1 - δ) := by
  constructor <;> intro h
  · have : 1 = β * (fk + 1 - δ) := by
      have := mul_right_cancel₀ huc.ne' (show 1 * uc = (β * (fk + 1 - δ)) * uc by linarith)
      exact this
    field_simp; linarith
  · rw [h]; field_simp; ring

/-- LS, Exercise 15.1(d), p. 655: **Cobb–Douglas ratios.** With `f(k, g, z) = zk^αg^η`,
`y = zk^αg^η`, the steady-state conditions `f_g = zηk^αg^{η−1} = 1` and
`f_k = zαk^{α−1}g^η = ρ + δ` (`ρ = β⁻¹ − 1`) give `G/Y = η` and
`I/Y = δk/y = αδ/(ρ + δ)`, independent of the technology level `z`. -/
theorem exercise_15_1_d {z α η ρ δ k g : ℝ} (hη : 0 < η) (hk : 0 < k) (hg : 0 < g)
    (hρδ : 0 < ρ + δ)
    (hfg : z * η * k ^ α * g ^ (η - 1) = 1) (hfk : z * α * k ^ (α - 1) * g ^ η = ρ + δ) :
    g / (z * k ^ α * g ^ η) = η ∧ δ * k / (z * k ^ α * g ^ η) = α * δ / (ρ + δ) ∧
      g = η * (z * k ^ α * g ^ η) ∧ (ρ + δ) * k = α * (z * k ^ α * g ^ η) := by
  rw [Real.rpow_sub_one hg.ne'] at hfg
  rw [Real.rpow_sub_one hk.ne'] at hfk
  have hy1 : g = η * (z * k ^ α * g ^ η) := by
    field_simp at hfg; linarith
  have hy2 : (ρ + δ) * k = α * (z * k ^ α * g ^ η) := by
    field_simp at hfk; linarith
  have hy : 0 < z * k ^ α * g ^ η := pos_of_mul_pos_right (hy1 ▸ hg) hη.le
  refine ⟨?_, ?_, hy1, hy2⟩
  · rw [div_eq_iff hy.ne']; exact hy1
  · rw [div_eq_div_iff hy.ne' hρδ.ne']; linear_combination δ * hy2

/-- LS, Exercise 15.1(c), p. 655: **steady states rise with patience** (Cobb–Douglas,
`0 < α, η`, `α + η < 1`, `z > 0`). If `(kᵢ, gᵢ)` satisfy `gᵢ = ηyᵢ` and `(ρᵢ + δ)kᵢ = αyᵢ` with
`yᵢ = zkᵢ^αgᵢ^η` and `ρ₂ < ρ₁` (`β₁ < β₂`), then `y₁ < y₂`, `g₁ < g₂` and `k₁ < k₂`. -/
theorem exercise_15_1_c {z α η δ ρ₁ ρ₂ k₁ k₂ g₁ g₂ : ℝ} (hz : 0 < z) (hα : 0 < α)
    (hη : 0 < η) (hαη : α + η < 1) (hρ : ρ₂ < ρ₁) (hρδ : 0 < ρ₂ + δ) (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (h1g : g₁ = η * (z * k₁ ^ α * g₁ ^ η)) (h1k : (ρ₁ + δ) * k₁ = α * (z * k₁ ^ α * g₁ ^ η))
    (h2g : g₂ = η * (z * k₂ ^ α * g₂ ^ η)) (h2k : (ρ₂ + δ) * k₂ = α * (z * k₂ ^ α * g₂ ^ η)) :
    z * k₁ ^ α * g₁ ^ η < z * k₂ ^ α * g₂ ^ η ∧ g₁ < g₂ ∧ k₁ < k₂ := by
  -- `y^{1−α−η} = z(α/(ρ + δ))^αη^η`
  have key : ∀ ρ k g : ℝ, 0 < ρ + δ → 0 < k → 0 < g → g = η * (z * k ^ α * g ^ η) →
      (ρ + δ) * k = α * (z * k ^ α * g ^ η) →
      (z * k ^ α * g ^ η) ^ (1 - α - η) = z * (α / (ρ + δ)) ^ α * η ^ η := by
    intro ρ k g hρ hk hg hg' hk'
    set y := z * k ^ α * g ^ η with hy
    have hyp : 0 < y := by rw [hy]; positivity
    have ek : k = α / (ρ + δ) * y := by field_simp; linarith
    have hyy : y = z * (α / (ρ + δ)) ^ α * η ^ η * y ^ (α + η) := by
      conv_lhs => rw [hy, ek, hg']
      rw [Real.mul_rpow (by positivity) hyp.le, Real.mul_rpow hη.le hyp.le,
        Real.rpow_add hyp]
      ring
    have : y ^ (1 - α - η) * y ^ (α + η) = y := by
      rw [← Real.rpow_add hyp]; ring_nf; exact Real.rpow_one y
    have hpos : 0 < y ^ (α + η) := Real.rpow_pos_of_pos hyp _
    exact mul_right_cancel₀ hpos.ne' (this.trans hyy)
  have hρδ₁ : 0 < ρ₁ + δ := by linarith
  have e1 := key ρ₁ k₁ g₁ hρδ₁ hk₁ hg₁ h1g h1k
  have e2 := key ρ₂ k₂ g₂ hρδ hk₂ hg₂ h2g h2k
  have hlt : z * (α / (ρ₁ + δ)) ^ α * η ^ η < z * (α / (ρ₂ + δ)) ^ α * η ^ η := by
    have : (α / (ρ₁ + δ)) ^ α < (α / (ρ₂ + δ)) ^ α :=
      Real.rpow_lt_rpow (by positivity) (div_lt_div_of_pos_left hα hρδ (by linarith)) hα
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left this hz) (Real.rpow_pos_of_pos hη η)
  have hy1 : 0 < z * k₁ ^ α * g₁ ^ η := by positivity
  have hy : z * k₁ ^ α * g₁ ^ η < z * k₂ ^ α * g₂ ^ η := by
    by_contra hc; push Not at hc
    have := Real.rpow_le_rpow (by positivity) hc (by linarith : 0 ≤ 1 - α - η)
    linarith
  refine ⟨hy, by rw [h1g, h2g]; exact mul_lt_mul_of_pos_left hy hη, ?_⟩
  have : (ρ₁ + δ) * k₁ < (ρ₁ + δ) * k₂ := by
    calc (ρ₁ + δ) * k₁ = α * (z * k₁ ^ α * g₁ ^ η) := h1k
      _ < α * (z * k₂ ^ α * g₂ ^ η) := mul_lt_mul_of_pos_left hy hα
      _ = (ρ₂ + δ) * k₂ := h2k.symm
      _ < (ρ₁ + δ) * k₂ := mul_lt_mul_of_pos_right (by linarith) hk₂
  exact lt_of_mul_lt_mul_left this hρδ₁.le

/-- LS, Exercise 15.2(a), p. 655: **the steady-state capital–labour ratio.** With constant
returns `f(k, n) = nf̂(k/n)` (a `Tech`), the Euler equation at a steady state is
`zf̂′(k/n) = β⁻¹ − (1 − δ)`, which has a unique solution `k/n > 0` for `z > 0`, `β ∈ (0, 1)`,
`δ ≥ 0`; it does not involve government spending `g`. -/
theorem exercise_15_2_a (T : Tech) {z β δ : ℝ} (hz : 0 < z) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 ≤ δ) : ∃! κ, 0 < κ ∧ z * T.df κ = β⁻¹ - (1 - δ) := by
  have hy : 0 < (β⁻¹ - (1 - δ)) / z := by
    have : 1 < β⁻¹ := (one_lt_inv₀ hβ).2 hβ1
    exact div_pos (by linarith) hz
  obtain ⟨κ, ⟨hκ, hκ'⟩, hu⟩ := basics_exists_unique_root (g := fun k => -T.df k)
    (T.df_cont.neg) T.df_anti.neg (y := -((β⁻¹ - (1 - δ)) / z))
    (by
      obtain ⟨a, ha, ha0⟩ := ((T.inada_zero.eventually (eventually_gt_atTop
        ((β⁻¹ - (1 - δ)) / z))).and self_mem_nhdsWithin).exists
      exact ⟨a, ha0, by linarith⟩)
    (by
      obtain ⟨b, hb, hb0⟩ := ((T.inada_top.eventually (gt_mem_nhds hy)).and
        (eventually_gt_atTop 0)).exists
      exact ⟨b, hb0, by linarith⟩)
  have hiff : ∀ k, z * T.df k = β⁻¹ - (1 - δ) ↔ -T.df k = -((β⁻¹ - (1 - δ)) / z) := fun k => by
    rw [neg_inj, eq_div_iff hz.ne', mul_comm]
  exact ⟨κ, ⟨hκ, (hiff κ).2 hκ'⟩, fun k hk => hu k ⟨hk.1, (hiff k).1 hk.2⟩⟩

/-- LS, Exercise 15.2(b), p. 655: **Cobb–Douglas employment.** With `f = k^αn^{1−α}`,
`u = [c^µ(1 − n)^{1−µ}]^{1−σ}/(1 − σ)`, let `κ = k/n` solve `zακ^α = (ρ + δ)κ`, `W = zκ^α`
(output per hour), `s = 1 − αδ/(ρ + δ)`. The resource constraint `c = n(W − δκ) − g` and the
labour condition `(1 − µ)c = µ(1 − n)(1 − α)W` (marginal rate of substitution
`(1 − µ)c/(µ(1 − n))` equal to the wage `(1 − α)W`) give
`n = [µ(1 − α)W + (1 − µ)g]/([(1 − µ)s + µ(1 − α)]W)`. -/
theorem exercise_15_2_b {z α μ ρ δ κ W c n g : ℝ} (hα : 0 < α) (hα1 : α < 1) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) (hρ : 0 ≤ ρ) (hρδ : 0 < ρ + δ) (hW : W = z * κ ^ α) (hWp : 0 < W)
    (hfoc : z * α * κ ^ α = (ρ + δ) * κ) (hres : c = n * (W - δ * κ) - g)
    (hlab : (1 - μ) * c = μ * (1 - n) * (1 - α) * W) :
    n = (μ * (1 - α) * W + (1 - μ) * g) /
      (((1 - μ) * (1 - α * δ / (ρ + δ)) + μ * (1 - α)) * W) := by
  have hdk : δ * κ = α * δ / (ρ + δ) * W := by
    rw [hW, div_mul_eq_mul_div, eq_div_iff hρδ.ne']; linear_combination (-δ) * hfoc
  have hs : 0 < (1 - μ) * (1 - α * δ / (ρ + δ)) + μ * (1 - α) := by
    have hd : 0 < 1 - α * δ / (ρ + δ) := by
      rw [sub_pos, div_lt_one hρδ]
      nlinarith [mul_pos (sub_pos.2 hα1) hρδ, mul_nonneg hα.le hρ]
    have : 0 ≤ 1 - μ := by linarith
    nlinarith [mul_pos hμ (by linarith : 0 < 1 - α)]
  rw [eq_div_iff (mul_pos hs hWp).ne']
  rw [hres, hdk] at hlab
  linear_combination hlab

/-- LS, Exercise 15.2(b), p. 655: **the marginal rate of substitution.** For
`u(c, ℓ) = [c^µℓ^{1−µ}]^{1−σ}/(1 − σ)` (`σ ≠ 1`, leisure `ℓ = 1 − n`), with `V = c^µℓ^{1−µ}`,
`u_c = µc^{µ−1}ℓ^{1−µ}V^{−σ}`, `u_ℓ = (1 − µ)c^µℓ^{−µ}V^{−σ}` and
`u_ℓ/u_c = (1 − µ)c/(µℓ)`. -/
theorem exercise_15_2_b_mrs {μ σ c l : ℝ} (hσ : σ ≠ 1) (hμ : 0 < μ) (hc : 0 < c) (hl : 0 < l) :
    HasDerivAt (fun c => (c ^ μ * l ^ (1 - μ)) ^ (1 - σ) / (1 - σ))
        (μ * c ^ (μ - 1) * l ^ (1 - μ) * (c ^ μ * l ^ (1 - μ)) ^ (-σ)) c ∧
      HasDerivAt (fun l => (c ^ μ * l ^ (1 - μ)) ^ (1 - σ) / (1 - σ))
        ((1 - μ) * c ^ μ * l ^ (-μ) * (c ^ μ * l ^ (1 - μ)) ^ (-σ)) l ∧
      ((1 - μ) * c ^ μ * l ^ (-μ) * (c ^ μ * l ^ (1 - μ)) ^ (-σ)) /
        (μ * c ^ (μ - 1) * l ^ (1 - μ) * (c ^ μ * l ^ (1 - μ)) ^ (-σ)) =
        (1 - μ) * c / (μ * l) := by
  have h1 : (1 - σ) ≠ 0 := sub_ne_zero.2 (Ne.symm hσ)
  have hV : 0 < c ^ μ * l ^ (1 - μ) := mul_pos (Real.rpow_pos_of_pos hc _)
    (Real.rpow_pos_of_pos hl _)
  have hexp : 1 - σ - 1 = -σ := by ring
  refine ⟨?_, ?_, ?_⟩
  · have := ((((Real.hasDerivAt_rpow_const (p := μ) (Or.inl hc.ne')).mul_const
      (l ^ (1 - μ))).rpow_const (p := 1 - σ) (Or.inl hV.ne')).div_const (1 - σ))
    rw [hexp] at this
    convert this using 1
    field_simp
  · have := ((((Real.hasDerivAt_rpow_const (p := 1 - μ) (Or.inl hl.ne')).const_mul
      (c ^ μ)).rpow_const (p := 1 - σ) (Or.inl hV.ne')).div_const (1 - σ))
    rw [hexp, show 1 - μ - 1 = -μ by ring] at this
    convert this using 1
    field_simp
  · have hVs : 0 < (c ^ μ * l ^ (1 - μ)) ^ (-σ) := Real.rpow_pos_of_pos hV _
    have e1 : c ^ (μ - 1) = c ^ μ / c := Real.rpow_sub_one hc.ne' μ
    have e2 : l ^ (1 - μ) = l * l ^ (-μ) := by
      rw [show 1 - μ = 1 + -μ by ring, Real.rpow_add hl, Real.rpow_one]
    have hcm : 0 < c ^ μ := Real.rpow_pos_of_pos hc _
    have hlm : 0 < l ^ (-μ) := Real.rpow_pos_of_pos hl _
    rw [e1, e2]
    field_simp

/-- LS, Exercise 15.2(b), p. 655: **effect of productivity.** With `D > 0`, employment
`n(W) = [µ(1 − α)W + (1 − µ)g]/(DW)` is independent of `W` (so of `z`) when `g = 0`, and output
per capita `Wn(W)` then rises with `W`; with `g > 0` and `µ < 1`, employment falls with `W`.
Higher `z` raises `κ = k/n` and `W` (`z₁ < z₂` with `z_iακ_i^{α−1} = ρ + δ` gives `κ₁ < κ₂`). -/
theorem exercise_15_2_b_z {α μ D g W₁ W₂ : ℝ} (hα1 : α < 1) (hμ : 0 < μ) (hμ1 : μ < 1)
    (hD : 0 < D) (hW₁ : 0 < W₁) (hW : W₁ < W₂) :
    (g = 0 → (μ * (1 - α) * W₁ + (1 - μ) * g) / (D * W₁) =
        (μ * (1 - α) * W₂ + (1 - μ) * g) / (D * W₂) ∧
      W₁ * ((μ * (1 - α) * W₁ + (1 - μ) * g) / (D * W₁)) <
        W₂ * ((μ * (1 - α) * W₂ + (1 - μ) * g) / (D * W₂))) ∧
    (0 < g → (μ * (1 - α) * W₂ + (1 - μ) * g) / (D * W₂) <
        (μ * (1 - α) * W₁ + (1 - μ) * g) / (D * W₁)) := by
  have hW₂ : 0 < W₂ := by linarith
  have hb : 0 < μ * (1 - α) := mul_pos hμ (by linarith)
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · subst hg
    refine ⟨by field_simp; ring, ?_⟩
    field_simp
    nlinarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (mul_pos (by linarith : 0 < 1 - μ) hg) (mul_pos hD (by linarith :
      0 < W₂ - W₁))]

/-- LS, Exercise 15.2(b): **higher productivity raises `k/n`.** If `z_iακ_i^{α−1} = ρ + δ > 0`
with `0 < α < 1` and `0 < z₁ < z₂`, then `κ₁ < κ₂`. -/
theorem exercise_15_2_b_kappa {z₁ z₂ α ρ δ κ₁ κ₂ : ℝ} (hz₁ : 0 < z₁) (hz : z₁ < z₂)
    (hα0 : 0 < α) (hα1 : α < 1) (hκ₂ : 0 < κ₂)
    (h₁ : z₁ * α * κ₁ ^ (α - 1) = ρ + δ) (h₂ : z₂ * α * κ₂ ^ (α - 1) = ρ + δ) : κ₁ < κ₂ := by
  by_contra hc; push Not at hc
  have h3 : κ₁ ^ (α - 1) ≤ κ₂ ^ (α - 1) := Real.rpow_le_rpow_of_nonpos hκ₂ hc (by linarith)
  have h4 : 0 < κ₂ ^ (α - 1) := Real.rpow_pos_of_pos hκ₂ _
  nlinarith [mul_lt_mul_of_pos_right hz (mul_pos hα0 h4), mul_le_mul_of_nonneg_left h3
    (mul_pos hz₁ hα0).le]

/-- LS, Exercise 15.2(c), p. 655: **government spending.** The steady-state `k/n` solves
`zf̂′(k/n) = β⁻¹ − (1 − δ)` (Exercise 15.2(a)), which does not involve `g`: two steady states
with different `g` have the same `k/n`, so no condition makes `g` raise it. With Cobb–Douglas
and `µ < 1`, employment `n(g) = [µ(1 − α)W + (1 − µ)g]/(DW)` and output per capita `Wn(g)`
strictly increase with `g` (the income effect on leisure). -/
theorem exercise_15_2_c (T : Tech) {z β δ κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (h₁ : z * T.df κ₁ = β⁻¹ - (1 - δ)) (h₂ : z * T.df κ₂ = β⁻¹ - (1 - δ)) (hz : 0 < z)
    {α μ D W g₁ g₂ : ℝ} (hμ1 : μ < 1) (hD : 0 < D) (hW : 0 < W) (hg : g₁ < g₂) :
    κ₁ = κ₂ ∧
      (μ * (1 - α) * W + (1 - μ) * g₁) / (D * W) < (μ * (1 - α) * W + (1 - μ) * g₂) / (D * W) ∧
      W * ((μ * (1 - α) * W + (1 - μ) * g₁) / (D * W)) <
        W * ((μ * (1 - α) * W + (1 - μ) * g₂) / (D * W)) := by
  have hk : κ₁ = κ₂ := by
    have : T.df κ₁ = T.df κ₂ := mul_left_cancel₀ hz.ne' (h₁.trans h₂.symm)
    exact T.df_anti.injOn hκ₁ hκ₂ this
  have hlt : (μ * (1 - α) * W + (1 - μ) * g₁) / (D * W) <
      (μ * (1 - α) * W + (1 - μ) * g₂) / (D * W) :=
    div_lt_div_of_pos_right (by nlinarith) (mul_pos hD hW)
  exact ⟨hk, hlt, mul_lt_mul_of_pos_left hlt hW⟩

/-- LS, Exercise 15.3(b), p. 656: **the vintage steady state.** With `c + k′ = zf(k + k₋₁)` the
Euler equation `u′(c_t) = βzf′(K_{t+1})u′(c_{t+1}) + β²zf′(K_{t+2})u′(c_{t+2})` at a steady
state (`K = 2k`) reads `(β + β²)zf′(2k) = 1`, which has a unique solution `k > 0`. -/
theorem exercise_15_3_b (T : Tech) {z β : ℝ} (hz : 0 < z) (hβ : 0 < β) :
    ∃! k, 0 < k ∧ (β + β ^ 2) * z * T.df (2 * k) = 1 := by
  have hc : 0 < (β + β ^ 2) * z := by positivity
  obtain ⟨K, ⟨hK, hK'⟩, hu⟩ := basics_exists_unique_root (g := fun k => -T.df k)
    (T.df_cont.neg) T.df_anti.neg (y := -(1 / ((β + β ^ 2) * z)))
    (by
      obtain ⟨a, ha, ha0⟩ := ((T.inada_zero.eventually (eventually_gt_atTop
        (1 / ((β + β ^ 2) * z)))).and self_mem_nhdsWithin).exists
      exact ⟨a, ha0, by linarith⟩)
    (by
      obtain ⟨b, hb, hb0⟩ := ((T.inada_top.eventually (gt_mem_nhds
        (by positivity : (0 : ℝ) < 1 / ((β + β ^ 2) * z)))).and (eventually_gt_atTop 0)).exists
      exact ⟨b, hb0, by linarith⟩)
  have hiff : ∀ k, (β + β ^ 2) * z * T.df k = 1 ↔ -T.df k = -(1 / ((β + β ^ 2) * z)) :=
    fun k => by rw [neg_inj, eq_div_iff hc.ne', mul_comm]
  refine ⟨K / 2, ⟨by positivity, ?_⟩, fun k hk => ?_⟩
  · rw [mul_div_cancel₀ K two_ne_zero]; exact (hiff K).2 hK'
  · have := hu (2 * k) ⟨by linarith [hk.1], (hiff _).1 hk.2⟩
    linarith

/-- LS, Exercise 15.3(c), p. 656: **no period-two cycles with strictly concave utility.** Along a
period-two path `(k^o, k^e, k^o, …)` total capital `K = k^o + k^e` is constant, so
`m = zf′(K)` is constant. If the Euler equations
`u′(c_o) = βmu′(c_e) + β²mu′(c_o)` and `u′(c_e) = βmu′(c_o) + β²mu′(c_e)` hold with `u′`
injective (`u` strictly concave), `m > 0` and `β ∈ (0, 1)`, then `c_o = c_e`,
`(β + β²)m = 1` (the steady-state condition), and by the resource constraints
`c_o + k^e = c_e + k^o` also `k^o = k^e`: the cycle is a steady state. -/
theorem exercise_15_3_c_no_cycle {u' : ℝ → ℝ} {β m co ce ko ke : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hm : 0 < m) (hinj : Set.InjOn u' (Set.Ioi 0)) (hpos : ∀ c, 0 < c → 0 < u' c)
    (hco : 0 < co) (hce : 0 < ce)
    (ho : u' co = β * m * u' ce + β ^ 2 * m * u' co)
    (he : u' ce = β * m * u' co + β ^ 2 * m * u' ce) (hres : co + ke = ce + ko) :
    co = ce ∧ (β + β ^ 2) * m = 1 ∧ ko = ke := by
  have hdiff : (u' co - u' ce) * (1 + β * m * (1 - β)) = 0 := by linear_combination ho - he
  have hne : 1 + β * m * (1 - β) ≠ 0 := by
    have : 0 < β * m * (1 - β) := by have := mul_pos hβ hm; nlinarith
    linarith
  have hu : u' co = u' ce := by
    have := (mul_eq_zero.1 hdiff).resolve_right hne
    linarith
  have hc : co = ce := hinj hco hce hu
  refine ⟨hc, ?_, by rw [hc] at hres; linarith⟩
  have h1 : u' co * (1 - (β + β ^ 2) * m) = 0 := by rw [hu] at ho ⊢; linear_combination ho
  have := (mul_eq_zero.1 h1).resolve_left (hpos co hco).ne'
  linarith

/-- The vintage-capital feasible set with linear utility, in the state `(k_t, k_{t−1})`:
`k_{t+1} > 0`, the second coordinate shifts (`x′.2 = x.1`), positive capital, and
`k_{t+1} ≤ zf(k_t + k_{t−1})`. -/
def ex153G (f : ℝ → ℝ) (z : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {x | x.2.2 = x.1.1 ∧ 0 < x.1.1 ∧ 0 < x.1.2 ∧ 0 < x.2.1 ∧ x.2.1 ≤ z * f (x.1.1 + x.1.2)}

/-- The vintage-capital return with linear utility, `c_t = zf(k_t + k_{t−1}) − k_{t+1}`. -/
noncomputable def ex153F (f : ℝ → ℝ) (z : ℝ) (x x' : ℝ × ℝ) : ℝ := z * f (x.1 + x.2) - x'.1

/-- The alternating path `(k_t, k_{t−1})`: `(k^e, k^o)` at even `t`, `(k^o, k^e)` at odd `t`. -/
def ex153Path (ko ke : ℝ) (t : ℕ) : ℝ × ℝ := if Even t then (ke, ko) else (ko, ke)

/-- LS, Exercise 15.3(c), p. 656: **with linear utility, period-two cycles are optimal.** Let
`u(c) = c`, `β ∈ (0, 1)`, `z > 0`, and `K* > 0` with `(β + β²)zf′(K*) = 1`. Any
`k^o, k^e > 0` with `k^o + k^e = K*` and `max(k^o, k^e) ≤ zf(K*)` give a catching-up optimal
period-two path `(k^e, k^o, k^e, …)`. -/
theorem exercise_15_3_c_cycle (T : Tech) {z β ko ke : ℝ} (hz : 0 < z) (hβ : 0 < β)
    (hβ1 : β < 1) (hko : 0 < ko) (hke : 0 < ke)
    (hK : (β + β ^ 2) * z * T.df (ko + ke) = 1)
    (hfo : ko ≤ z * T.f (ko + ke)) (hfe : ke ≤ z * T.f (ko + ke)) :
    (∀ t, (ex153Path ko ke t, ex153Path ko ke (t + 1)) ∈ ex153G T.f z) ∧
      DPExtensions.EulerTransversality.CatchingUp (ex153G T.f z) (ex153F T.f z) β
        (ex153Path ko ke) := by
  set m := z * T.df (ko + ke) with hm
  have hm0 : 0 < m := mul_pos hz (T.df_pos _ (by linarith))
  have hsum : ∀ t, (ex153Path ko ke t).1 + (ex153Path ko ke t).2 = ko + ke := fun t => by
    unfold ex153Path; split_ifs <;> simp only [add_comm]
  have hshift : ∀ t, (ex153Path ko ke (t + 1)).2 = (ex153Path ko ke t).1 := fun t => by
    unfold ex153Path
    rcases Nat.even_or_odd t with h | h
    · have : ¬ Even (t + 1) := Nat.not_even_iff_odd.2 (Even.add_one h)
      simp only [h, this, ↓reduceIte]
    · have : Even (t + 1) := Odd.add_one h
      have h' : ¬ Even t := Nat.not_even_iff_odd.2 h
      simp only [h', this, ↓reduceIte]
  have hpos1 : ∀ t, 0 < (ex153Path ko ke t).1 := fun t => by
    unfold ex153Path; split_ifs <;> assumption
  have hpos2 : ∀ t, 0 < (ex153Path ko ke t).2 := fun t => by
    unfold ex153Path; split_ifs <;> assumption
  have hle : ∀ t, (ex153Path ko ke t).1 ≤ z * T.f (ko + ke) := fun t => by
    unfold ex153Path; split_ifs <;> assumption
  have hfeas : ∀ t, (ex153Path ko ke t, ex153Path ko ke (t + 1)) ∈ ex153G T.f z := fun t => by
    refine ⟨hshift t, hpos1 t, hpos2 t, hpos1 (t + 1), ?_⟩
    simp only
    rw [hsum t]; exact hle (t + 1)
  refine ⟨hfeas, DPExtensions.EulerTransversality.euler_tvc_sufficient hβ.le
    (p := fun _ => (m + β * m) • LinearMap.fst ℝ ℝ ℝ + m • LinearMap.snd ℝ ℝ ℝ)
    (q := fun _ => (-1 : ℝ) • LinearMap.fst ℝ ℝ ℝ + (-(β * m)) • LinearMap.snd ℝ ℝ ℝ)
    (fun t a b hab => ?_) (fun t v => ?_) (fun x hx t => ?_) ?_ |>.1⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul, Prod.fst_sub, Prod.snd_sub, ex153F]
    obtain ⟨hb2, ha1, ha2, -, -⟩ := hab
    simp only at hb2 ha1 ha2 ⊢
    have ht := DPExtensions.EulerTransversality.concave_tangent T.concave
      (Set.mem_Ioi.2 (by linarith : (0 : ℝ) < ko + ke)) (Set.mem_Ioi.2 (by linarith :
        (0 : ℝ) < a.1 + a.2)) (T.hasDerivAt _ (by linarith))
    have ht' : z * T.f (a.1 + a.2) ≤ z * T.f (ko + ke) + m * (a.1 + a.2 - (ko + ke)) := by
      have := mul_le_mul_of_nonneg_left ht hz.le
      simp only [hm]
      linarith
    have e1 := hsum t
    have e2 := hshift t
    have e3 : m * (ex153Path ko ke t).1 + m * (ex153Path ko ke t).2 = m * (ko + ke) := by
      rw [← e1]; ring
    rw [hsum t, hb2, e2]
    linarith
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
    linear_combination v.1 * hK
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
    have hxt : 0 < (x t).1 ∧ 0 < (x t).2 := by
      rcases t with _ | t
      · rw [hx.1]; exact ⟨hpos1 0, hpos2 0⟩
      · exact ⟨(hx.2 t).2.2.2.1, by rw [(hx.2 t).1]; exact (hx.2 t).2.1⟩
    exact add_nonneg (mul_nonneg (add_nonneg hm0.le (mul_nonneg hβ.le hm0.le)) hxt.1.le)
      (mul_nonneg hm0.le hxt.2.le)
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul]
    have hb : ∀ t, (m + β * m) * (ex153Path ko ke t).1 + m * (ex153Path ko ke t).2 ≤
        (m + β * m + m) * (ko + ke) := fun t => by
      have h1 : (ex153Path ko ke t).1 ≤ ko + ke := by linarith [hsum t, hpos2 t]
      have h2 : (ex153Path ko ke t).2 ≤ ko + ke := by linarith [hsum t, hpos1 t]
      nlinarith [mul_le_mul_of_nonneg_left h1 (add_nonneg hm0.le (mul_nonneg hβ.le hm0.le)),
        mul_le_mul_of_nonneg_left h2 hm0.le]
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).mul_const
      ((m + β * m + m) * (ko + ke))
    rw [zero_mul] at hlim
    refine squeeze_zero (fun t => ?_) (fun t => ?_) hlim
    · exact mul_nonneg (pow_nonneg hβ.le t) (add_nonneg (mul_nonneg (add_nonneg hm0.le
        (mul_nonneg hβ.le hm0.le)) (hpos1 t).le) (mul_nonneg hm0.le (hpos2 t).le))
    · exact mul_le_mul_of_nonneg_left (hb t) (pow_nonneg hβ.le t)

/-- LS, Exercise 15.3(c): **an example of an optimal cycle**: `f(K) = K^{1/2}`, `β = 1/2`,
`z = 8/3` (so `(β + β²)zf′(1) = 1`), `k^o = 1/4`, `k^e = 3/4`. -/
theorem exercise_15_3_c_example :
    DPExtensions.EulerTransversality.CatchingUp
      (ex153G (cdTech (1 / 2) (by norm_num) (by norm_num)).f (8 / 3))
      (ex153F (cdTech (1 / 2) (by norm_num) (by norm_num)).f (8 / 3)) (1 / 2)
      (ex153Path (1 / 4) (3 / 4)) ∧ (1 / 4 : ℝ) ≠ 3 / 4 := by
  refine ⟨(exercise_15_3_c_cycle (cdTech (1 / 2) (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_).2, by norm_num⟩
  · simp only [(cdTech_f _ _ _).2]
    rw [show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.one_rpow]; norm_num
  · simp only [(cdTech_f _ _ _).1]
    rw [show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.one_rpow]; norm_num
  · simp only [(cdTech_f _ _ _).1]
    rw [show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.one_rpow]; norm_num

/-- LS, Exercise 15.4(a), p. 657: **the utilisation rule.** With `c_t + k_{t+1} =
zf(κ_t) + k_t − δκ_t` and `0 ≤ κ_t ≤ k_t`, the utilisation `κ` maximises `zf(κ) − δκ` on
`[0, k]`: if `zf′(k) ≥ δ`, full utilisation `κ = k` is optimal; if `zf′(κ̄) = δ` with
`κ̄ ≤ k`, then `κ̄` is optimal (idle capacity). -/
theorem exercise_15_4_a {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) {z δ k kb fk fkb : ℝ}
    (hz : 0 < z) (hk : 0 ≤ k) (hdk : HasDerivAt f fk k) (hdkb : HasDerivAt f fkb kb)
    (hkb : 0 ≤ kb) :
    (δ ≤ z * fk → ∀ κ, 0 ≤ κ → κ ≤ k → z * f κ - δ * κ ≤ z * f k - δ * k) ∧
      (z * fkb = δ → ∀ κ, 0 ≤ κ → z * f κ - δ * κ ≤ z * f kb - δ * kb) := by
  refine ⟨fun h κ hκ0 hκk => ?_, fun h κ hκ0 => ?_⟩
  · have ht := DPExtensions.EulerTransversality.concave_tangent hf (Set.mem_Ici.2 hk)
      (Set.mem_Ici.2 hκ0) hdk
    nlinarith [mul_le_mul_of_nonneg_left ht hz.le]
  · have ht := DPExtensions.EulerTransversality.concave_tangent hf (Set.mem_Ici.2 hkb)
      (Set.mem_Ici.2 hκ0) hdkb
    nlinarith [mul_le_mul_of_nonneg_left ht hz.le]

/-- LS, Exercise 15.4(b)–(c), p. 657: **the steady state is fully utilised.** At full
utilisation the return to capital is `zf′(k) + 1 − δ`, and a steady state requires
`zf′(k*) = β⁻¹ − (1 − δ)`; this has a unique solution, and since `β⁻¹ > 1`,
`zf′(k*) > δ`: by part (a) full utilisation `κ = k*` is optimal at the steady state. -/
theorem exercise_15_4_bc (T : Tech) {z β δ : ℝ} (hz : 0 < z) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 ≤ δ) :
    ∃! k, 0 < k ∧ z * T.df k = β⁻¹ - (1 - δ) ∧ δ < z * T.df k :=
  by
  obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := exercise_15_2_a T hz hβ hβ1 hδ
  have : 1 < β⁻¹ := (one_lt_inv₀ hβ).2 hβ1
  exact ⟨k, ⟨hk, hk', by linarith⟩, fun k' h => hu k' ⟨h.1, h.2.1⟩⟩

/-- LS, Exercise 15.4(b): **no steady state with idle capacity.** With `κ < k` an extra machine
is idle and its gross return is `1`, so the Euler equation `u′(c_t) = βu′(c_{t+1})` with
`β < 1` and `u′ > 0` strictly decreasing forces `c_{t+1} < c_t`. -/
theorem exercise_15_4_idle {u' : ℝ → ℝ} {β c c' : ℝ} (hβ1 : β < 1) (hanti : StrictAntiOn u'
    (Set.Ioi 0)) (hpos : 0 < u' c') (hc : 0 < c) (hc' : 0 < c') (heul : u' c = β * u' c') :
    c' < c := by
  have : u' c < u' c' := by nlinarith
  by_contra h; push Not at h
  rcases eq_or_lt_of_le h with e | e
  · rw [e] at this; exact lt_irrefl _ this
  · exact absurd (hanti hc hc' e) (not_lt.2 this.le)

/-- LS, Exercise 15.4(d), p. 657: **utilisation does not explain cross-country differences.**
For any two technology levels `0 < z₁ < z₂` the steady states are fully utilised
(`zᵢf′(kᵢ) > δ`) and `k₁ < k₂`: steady-state output differences come with full utilisation
everywhere. -/
theorem exercise_15_4_d (T : Tech) {z₁ z₂ β δ k₁ k₂ : ℝ} (hz₁ : 0 < z₁) (hz : z₁ < z₂)
    (hβ : 0 < β) (hβ1 : β < 1) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h₁ : z₁ * T.df k₁ = β⁻¹ - (1 - δ)) (h₂ : z₂ * T.df k₂ = β⁻¹ - (1 - δ)) :
    δ < z₁ * T.df k₁ ∧ δ < z₂ * T.df k₂ ∧ k₁ < k₂ := by
  have h1 : 1 < β⁻¹ := (one_lt_inv₀ hβ).2 hβ1
  refine ⟨by linarith, by linarith, ?_⟩
  have hd : T.df k₂ < T.df k₁ := by
    have := T.df_pos k₂ hk₂
    nlinarith [mul_lt_mul_of_pos_right hz this]
  exact (StrictAntiOn.lt_iff_gt T.df_anti hk₂ hk₁).1 hd

/-- LS, Exercise 15.5(b)(i), p. 658: **the steady-state interest rate is independent of the
`uᵢ`.** If household `i` has constant consumption `cᵢ` with `uᵢ′(cᵢ) > 0` and its Euler equation
`uᵢ′(cᵢ) = β(1 + r)uᵢ′(cᵢ)` holds, then `1 + r = β⁻¹`; the steady-state capital then solves
`f′(k) = β⁻¹ − (1 − δ)` uniquely (`eq_15_2_10`): economist A is right. -/
theorem exercise_15_5_b_i (T : Tech) {β δ r : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ)
    {ι : Type*} [Nonempty ι] {ud : ι → ℝ} (hud : ∀ i, 0 < ud i)
    (heul : ∀ i, ud i = β * (1 + r) * ud i) :
    1 + r = β⁻¹ ∧ ∃! k, 0 < k ∧ T.df k = β⁻¹ - (1 - δ) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have h : β * (1 + r) = 1 := by
    have := mul_right_cancel₀ (hud i).ne'
      (show 1 * ud i = β * (1 + r) * ud i by rw [one_mul]; exact heul i)
    linarith
  exact ⟨eq_inv_of_mul_eq_one_right h, (eq_15_2_10 T hβ hβ1 hδ).2⟩

/-- LS, Exercise 15.5(b)(ii), p. 658: **consumption mirrors initial wealth.** In the steady state
(`r > 0`, wage `w`), a household with constant consumption `c` and capital following
`k_{t+1} = (1 + r)k_t + w − c` that satisfies the transversality condition
`(1 + r)^{−t}k_t → 0` has `c = rk₀ + w`. So `cᵢ − cⱼ = r(kᵢ₀ − kⱼ₀)` (economist A is right),
and households with different initial capital never consume the same (B is wrong). -/
theorem exercise_15_5_b_ii {r w c : ℝ} {k : ℕ → ℝ} (hr : 0 < r)
    (hk : ∀ t, k (t + 1) = (1 + r) * k t + w - c)
    (htvc : Tendsto (fun t : ℕ => ((1 + r)⁻¹) ^ t * k t) atTop (𝓝 0)) :
    c = r * k 0 + w := by
  set d := k 0 - (c - w) / r with hd
  have hkt : ∀ t, k t = (1 + r) ^ t * d + (c - w) / r := fun t => by
    induction t with
    | zero => simp [hd]
    | succ t ih => rw [hk t, ih, pow_succ]; field_simp; ring
  have hq0 : 0 ≤ (1 + r)⁻¹ := by positivity
  have hq1 : (1 + r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hlim : Tendsto (fun t : ℕ => ((1 + r)⁻¹) ^ t * k t) atTop (𝓝 (d + 0 * ((c - w) / r))) := by
    refine (tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const
      ((c - w) / r))).congr fun t => ?_
    rw [hkt t, mul_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by linarith), one_pow, one_mul]
  rw [zero_mul, add_zero] at hlim
  have : d = 0 := tendsto_nhds_unique hlim htvc
  rw [hd, sub_eq_zero, eq_div_iff hr.ne'] at this
  linarith

/-- LS, Exercise 15.5(c), p. 658: **the policy experiments at the steady state.** With
`1 + r = β⁻¹` fixed and household `i` paying a lump-sum tax `Tᵢ` (negative for a transfer) or
holding redistributed capital `kᵢ`, its consumption is `cᵢ = rkᵢ + w − Tᵢ`
(`exercise_15_5_b_ii` with income `w − Tᵢ`). Summing over households, aggregate consumption is
`rK + nw − ∑Tᵢ`: (i) redistribution with `K` unchanged and (ii) balanced transfers `∑Tᵢ = 0`
leave aggregates unchanged and only reallocate consumption; (iii) taxes financing a public good
`g = ∑Tᵢ` lower aggregate consumption by exactly `g`, with capital and the interest rate
unchanged. -/
theorem exercise_15_5_c {ι : Type*} (s : Finset ι) {r w : ℝ} (kk T c : ι → ℝ)
    (hc : ∀ i ∈ s, c i = r * kk i + (w - T i)) :
    ∑ i ∈ s, c i = r * ∑ i ∈ s, kk i + s.card * w - ∑ i ∈ s, T i := by
  rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- LS, Exercise 15.6(a), p. 659: **the second planner's Euler equation and steady state.**
Taking `v_t` as given, the perturbation argument gives
`u′(c_t) = βu′(c_{t+1})[(1 − τ)f′(k_{t+1}) + 1 − δ]`; at a steady state this is
`(1 − τ)f′(k*) = β⁻¹ − (1 − δ)`, which has a unique solution for `τ < 1`. -/
theorem exercise_15_6_a (T : Tech) {u : ℝ → ℝ} {ua ub β δ τ ct ct1 k : ℝ}
    (hua : HasDerivAt u ua ct) (hub : HasDerivAt u ub ct1) (hk : 0 < k)
    (hmax : IsLocalMax (fun e => u (ct - e) + β * u (ct1 +
      ((1 - τ) * (T.f (k + e) - T.f k) + (1 - δ) * e))) 0)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτ1 : τ < 1) :
    ua = β * ub * ((1 - τ) * T.df k + 1 - δ) ∧
      ∃! k, 0 < k ∧ (1 - τ) * T.df k = β⁻¹ - (1 - δ) := by
  refine ⟨?_, exercise_15_2_a T (by linarith) hβ hβ1 hδ⟩
  have hF : HasDerivAt (fun e => (1 - τ) * (T.f (k + e) - T.f k) + (1 - δ) * e)
      ((1 - τ) * T.df k + (1 - δ)) 0 := by
    have h1 : HasDerivAt (fun e => T.f (k + e)) (T.df k) 0 := by
      have hf' : HasDerivAt T.f (T.df k) (k + 0) := by rw [add_zero]; exact T.hasDerivAt k hk
      exact hf'.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add k) |>.congr_deriv (mul_one _)
    exact ((h1.sub_const (T.f k)).const_mul (1 - τ)).add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (1 - δ)) |>.congr_deriv (by ring)
  have := ex15_euler_of_localMax hua hub hF (by simp) hmax
  rw [this]; ring

/-- LS, Exercise 15.6(b), p. 659: **a tax cut raises steady-state capital, output and
consumption.** If `(1 − τᵢ)f′(kᵢ) = β⁻¹ − (1 − δ)` with `τ′ = τ₂ < τ₁ = τ` (both in `(0, 1)`),
then `k₁ < k₂`, `f(k₁) < f(k₂)`, investment `δk` does not fall, and consumption
`c = f(k) − δk − g` rises (both steady states are below the golden rule, `f′(kᵢ) > δ`). -/
theorem exercise_15_6_b (T : Tech) {β δ g τ₁ τ₂ k₁ k₂ : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 ≤ δ) (hτ : τ₂ < τ₁) (hτ₂ : 0 < τ₂) (hτ₁ : τ₁ < 1) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h₁ : (1 - τ₁) * T.df k₁ = β⁻¹ - (1 - δ)) (h₂ : (1 - τ₂) * T.df k₂ = β⁻¹ - (1 - δ)) :
    k₁ < k₂ ∧ T.f k₁ < T.f k₂ ∧ δ * k₁ ≤ δ * k₂ ∧
      T.f k₁ - δ * k₁ - g < T.f k₂ - δ * k₂ - g := by
  have hb : 1 < β⁻¹ := (one_lt_inv₀ hβ).2 hβ1
  have hd2 := T.df_pos k₂ hk₂
  have hd1 := T.df_pos k₁ hk₁
  have hlt : T.df k₂ < T.df k₁ := by
    have : (1 - τ₁) * T.df k₂ < (1 - τ₂) * T.df k₂ := mul_lt_mul_of_pos_right (by linarith) hd2
    nlinarith
  have hk : k₁ < k₂ := (StrictAntiOn.lt_iff_gt T.df_anti hk₂ hk₁).1 hlt
  have ht := DPExtensions.EulerTransversality.concave_tangent T.concave (Set.mem_Ioi.2 hk₂)
    (Set.mem_Ioi.2 hk₁) (T.hasDerivAt k₂ hk₂)
  have hgold : δ < T.df k₂ := by
    have : δ < β⁻¹ - (1 - δ) := by linarith
    nlinarith
  refine ⟨hk, by nlinarith, mul_le_mul_of_nonneg_left hk.le hδ, by nlinarith⟩

/-- LS, Exercise 15.6(c), p. 659: **the competitive version.** With households paying the income
tax `τ` on `r_tk_t + w_tn_t` (the book prints `w_t, n_t`), the steady-state Euler equation
`1 = β[(1 − τ)r + 1 − δ]` gives the pre-tax rental `r = (β⁻¹ − 1 + δ)/(1 − τ)`; the after-tax
net return `(1 − τ)r − δ = β⁻¹ − 1` is the same at every tax rate, and a tax cut
`τ′ < τ` lowers the pre-tax rental (when `β⁻¹ − 1 + δ > 0`). -/
theorem exercise_15_6_c {β δ τ τ' : ℝ} (hβ : 0 < β) (hτ : τ < 1) (hτ' : τ' < τ)
    (hpos : 0 < β⁻¹ - 1 + δ) :
    (∀ t r, t < 1 → (1 = β * ((1 - t) * r + 1 - δ) ↔ r = (β⁻¹ - 1 + δ) / (1 - t))) ∧
      (1 - τ) * ((β⁻¹ - 1 + δ) / (1 - τ)) - δ = β⁻¹ - 1 ∧
      (β⁻¹ - 1 + δ) / (1 - τ') < (β⁻¹ - 1 + δ) / (1 - τ) := by
  have h1τ : (1 - τ) ≠ 0 := (sub_pos.2 hτ).ne'
  refine ⟨fun t r ht => ?_, by rw [mul_div_cancel₀ _ h1τ]; ring, ?_⟩
  · have h1 : (1 - t) ≠ 0 := (sub_pos.2 ht).ne'
    have hb := mul_inv_cancel₀ hβ.ne'
    rw [eq_div_iff h1]
    constructor <;> intro h
    · have e : β * (r * (1 - t)) = β * (β⁻¹ - 1 + δ) := by
        rw [show β * (β⁻¹ - 1 + δ) = β * β⁻¹ - β + β * δ by ring, hb]; linarith
      exact mul_left_cancel₀ hβ.ne' e
    · rw [show (1 - t) * r = r * (1 - t) by ring, h,
        show β⁻¹ - 1 + δ + 1 - δ = β⁻¹ by ring, hb]
  · exact div_lt_div_of_pos_left hpos (by linarith) (by linarith)

end LS.EconomicGrowth

set_option linter.style.longLine false
#print axioms LS.EconomicGrowth.lsU
#print axioms LS.EconomicGrowth.basics_lsU_hasDerivAt
#print axioms LS.EconomicGrowth.basics_rpow_tangent
#print axioms LS.EconomicGrowth.basics_lsU_le
#print axioms LS.EconomicGrowth.eq_15_2_9
#print axioms LS.EconomicGrowth.basics_pow_rpow
#print axioms LS.EconomicGrowth.fn_2
#print axioms LS.EconomicGrowth.fn_2_log
#print axioms LS.EconomicGrowth.basics_bgp_needs_crra
#print axioms LS.EconomicGrowth.Tech
#print axioms LS.EconomicGrowth.Tech.mk
#print axioms LS.EconomicGrowth.Tech.f
#print axioms LS.EconomicGrowth.Tech.df
#print axioms LS.EconomicGrowth.Tech.hasDerivAt
#print axioms LS.EconomicGrowth.Tech.concave
#print axioms LS.EconomicGrowth.Tech.df_pos
#print axioms LS.EconomicGrowth.Tech.df_anti
#print axioms LS.EconomicGrowth.Tech.df_cont
#print axioms LS.EconomicGrowth.Tech.inada_zero
#print axioms LS.EconomicGrowth.Tech.inada_top
#print axioms LS.EconomicGrowth.Tech.f_nonneg
#print axioms LS.EconomicGrowth.Tech.wage_zero
#print axioms LS.EconomicGrowth.Tech.wage_top
#print axioms LS.EconomicGrowth.crsF
#print axioms LS.EconomicGrowth.cdTech
#print axioms LS.EconomicGrowth.cdTech_f
#print axioms LS.EconomicGrowth.eq_15_2_5a
#print axioms LS.EconomicGrowth.eq_15_2_5b
#print axioms LS.EconomicGrowth.eq_15_2_3
#print axioms LS.EconomicGrowth.eq_15_2_4
#print axioms LS.EconomicGrowth.fn_5
#print axioms LS.EconomicGrowth.basics_wage_strictMono
#print axioms LS.EconomicGrowth.basics_f_cont
#print axioms LS.EconomicGrowth.basics_exists_unique_root
#print axioms LS.EconomicGrowth.basics_crs_supergradient
#print axioms LS.EconomicGrowth.basics_cd_supergradient
#print axioms LS.EconomicGrowth.basics_tv_bound
#print axioms LS.EconomicGrowth.basics_tv_sufficient
#print axioms LS.EconomicGrowth.akG
#print axioms LS.EconomicGrowth.akF
#print axioms LS.EconomicGrowth.basics_ak_optimal
#print axioms LS.EconomicGrowth.basics_gamma_lt
#print axioms LS.EconomicGrowth.basics_tvc_geometric
#print axioms LS.EconomicGrowth.exog_wage_pos
#print axioms LS.EconomicGrowth.exog_no_growth
#print axioms LS.EconomicGrowth.eq_15_2_10
#print axioms LS.EconomicGrowth.eq_15_3_1
#print axioms LS.EconomicGrowth.exog_cs_beta
#print axioms LS.EconomicGrowth.exog_cs_sigma
#print axioms LS.EconomicGrowth.exog_cs_delta
#print axioms LS.EconomicGrowth.eq_15_3_2
#print axioms LS.EconomicGrowth.exog_factor_exhaustion
#print axioms LS.EconomicGrowth.exog_A_factor_overpay
#print axioms LS.EconomicGrowth.exog_bgp_optimal
#print axioms LS.EconomicGrowth.eq_15_4_1
#print axioms LS.EconomicGrowth.spill_growth_pos_iff
#print axioms LS.EconomicGrowth.spill_printed_growth_false
#print axioms LS.EconomicGrowth.spill_equilibrium
#print axioms LS.EconomicGrowth.eq_15_4_2
#print axioms LS.EconomicGrowth.spill_planner_resource
#print axioms LS.EconomicGrowth.eq_15_4_3
#print axioms LS.EconomicGrowth.spill_planner_gt_equilibrium
#print axioms LS.EconomicGrowth.repro_returns_equal
#print axioms LS.EconomicGrowth.repro_lhs_strictMono
#print axioms LS.EconomicGrowth.eq_15_5_3
#print axioms LS.EconomicGrowth.fn_5_g
#print axioms LS.EconomicGrowth.eq_15_5_4
#print axioms LS.EconomicGrowth.fn_6
#print axioms LS.EconomicGrowth.repro_bgp_optimal
#print axioms LS.EconomicGrowth.eq_15_5_6
#print axioms LS.EconomicGrowth.eq_15_5_7
#print axioms LS.EconomicGrowth.ul_consumption_capital_same_rate
#print axioms LS.EconomicGrowth.ul_mpk_ratio
#print axioms LS.EconomicGrowth.ul_human_capital_growth
#print axioms LS.EconomicGrowth.eq_15_5_8
#print axioms LS.EconomicGrowth.ul_price_constant
#print axioms LS.EconomicGrowth.eq_15_5_9
#print axioms LS.EconomicGrowth.ul_growth_pos_iff
#print axioms LS.EconomicGrowth.ul_feasible_iff_finite
#print axioms LS.EconomicGrowth.ulH
#print axioms LS.EconomicGrowth.ulG
#print axioms LS.EconomicGrowth.ulF
#print axioms LS.EconomicGrowth.ul_cd_scale
#print axioms LS.EconomicGrowth.ul_bgp_optimal
#print axioms LS.EconomicGrowth.eq_15_6_2
#print axioms LS.EconomicGrowth.eq_15_6_3_4
#print axioms LS.EconomicGrowth.rm_root_pow
#print axioms LS.EconomicGrowth.rm_max
#print axioms LS.EconomicGrowth.rm_root_scale
#print axioms LS.EconomicGrowth.rm_output_scale
#print axioms LS.EconomicGrowth.eq_15_6_6
#print axioms LS.EconomicGrowth.rmZm
#print axioms LS.EconomicGrowth.rmZs
#print axioms LS.EconomicGrowth.rmOmegaS
#print axioms LS.EconomicGrowth.rmOmegaM
#print axioms LS.EconomicGrowth.eq_15_6_7
#print axioms LS.EconomicGrowth.eq_15_6_8
#print axioms LS.EconomicGrowth.eq_15_6_9
#print axioms LS.EconomicGrowth.eq_15_6_10
#print axioms LS.EconomicGrowth.rm_rpow_neg_convex
#print axioms LS.EconomicGrowth.rm_ratio_rpow
#print axioms LS.EconomicGrowth.rm_omega_props
#print axioms LS.EconomicGrowth.rm_unique_root
#print axioms LS.EconomicGrowth.rm_unique_rate
#print axioms LS.EconomicGrowth.fn_7
#print axioms LS.EconomicGrowth.rm_scale_effect
#print axioms LS.EconomicGrowth.eq_15_6_11
#print axioms LS.EconomicGrowth.rm_variety_consumption_same_rate
#print axioms LS.EconomicGrowth.eq_15_6_12
#print axioms LS.EconomicGrowth.eq_15_6_13_14
#print axioms LS.EconomicGrowth.rmG
#print axioms LS.EconomicGrowth.rmF
#print axioms LS.EconomicGrowth.rm_planner_optimal
#print axioms LS.EconomicGrowth.eq_15_6_15
#print axioms LS.EconomicGrowth.rm_rs_gt_rm
#print axioms LS.EconomicGrowth.eq_15_6_16
#print axioms LS.EconomicGrowth.eq_15_7_2
#print axioms LS.EconomicGrowth.eq_15_7_3
#print axioms LS.EconomicGrowth.eq_15_7_4
#print axioms LS.EconomicGrowth.eq_15_7_7
#print axioms LS.EconomicGrowth.eq_15_7_8a
#print axioms LS.EconomicGrowth.eq_15_7_8b
#print axioms LS.EconomicGrowth.rebelo_unique_phi
#print axioms LS.EconomicGrowth.rebeloG
#print axioms LS.EconomicGrowth.rebeloF
#print axioms LS.EconomicGrowth.rebelo_bgp_optimal
#print axioms LS.EconomicGrowth.rm90_no_growth_without_externality
#print axioms LS.EconomicGrowth.eq_15_7_9
#print axioms LS.EconomicGrowth.eq_15_7_10
#print axioms LS.EconomicGrowth.eq_15_7_11
#print axioms LS.EconomicGrowth.eq_15_7_12
#print axioms LS.EconomicGrowth.eq_15_7_13
#print axioms LS.EconomicGrowth.rm90_scale_effect
#print axioms LS.EconomicGrowth.rm90_planner_optimal
#print axioms LS.EconomicGrowth.rm90_growth_below_optimum
#print axioms LS.EconomicGrowth.rm90_inputs_printed_false
#print axioms LS.EconomicGrowth.rm90_inputs_printed_false_optimal
#print axioms LS.EconomicGrowth.ex15_euler_of_localMax
#print axioms LS.EconomicGrowth.exercise_15_1_a_static
#print axioms LS.EconomicGrowth.exercise_15_1_a_euler
#print axioms LS.EconomicGrowth.exercise_15_1_b
#print axioms LS.EconomicGrowth.exercise_15_1_d
#print axioms LS.EconomicGrowth.exercise_15_1_c
#print axioms LS.EconomicGrowth.exercise_15_2_a
#print axioms LS.EconomicGrowth.exercise_15_2_b
#print axioms LS.EconomicGrowth.exercise_15_2_b_mrs
#print axioms LS.EconomicGrowth.exercise_15_2_b_z
#print axioms LS.EconomicGrowth.exercise_15_2_b_kappa
#print axioms LS.EconomicGrowth.exercise_15_2_c
#print axioms LS.EconomicGrowth.exercise_15_3_b
#print axioms LS.EconomicGrowth.exercise_15_3_c_no_cycle
#print axioms LS.EconomicGrowth.ex153G
#print axioms LS.EconomicGrowth.ex153F
#print axioms LS.EconomicGrowth.ex153Path
#print axioms LS.EconomicGrowth.exercise_15_3_c_cycle
#print axioms LS.EconomicGrowth.exercise_15_3_c_example
#print axioms LS.EconomicGrowth.exercise_15_4_a
#print axioms LS.EconomicGrowth.exercise_15_4_bc
#print axioms LS.EconomicGrowth.exercise_15_4_idle
#print axioms LS.EconomicGrowth.exercise_15_4_d
#print axioms LS.EconomicGrowth.exercise_15_5_b_i
#print axioms LS.EconomicGrowth.exercise_15_5_b_ii
#print axioms LS.EconomicGrowth.exercise_15_5_c
#print axioms LS.EconomicGrowth.exercise_15_6_a
#print axioms LS.EconomicGrowth.exercise_15_6_b
#print axioms LS.EconomicGrowth.exercise_15_6_c
