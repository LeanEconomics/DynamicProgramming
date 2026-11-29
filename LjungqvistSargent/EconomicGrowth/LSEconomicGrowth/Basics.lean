/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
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
