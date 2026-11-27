/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOverview.SavingsProblem
import LSSelfInsurance.IIDDivergence
import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# §18.5.2: supermartingale convergence again

Ljungqvist and Sargent (LS), §18.5.2, pp. 799–800. With `M_t = β^t(1 + r)^t u′(c_t) ≥ 0`:

* `sm_increment`: `M_{t+1} − M_t = β^t(1 + r)^t[β(1 + r)u′(c_{t+1}) − u′(c_t)]`.
* `eq_18_5_9`: the Euler inequality (18.5.8) in conditional-expectation form,
  `β(1 + r)E_t u′(c_{t+1}) ≤ u′(c_t)`, makes `M_t` a supermartingale (18.5.9).
* `sm_converges`: being nonnegative, `M_t` converges almost surely (supermartingale
  convergence theorem, through LS Chapter 1's `overview_marginal_utility_converges`).
* `sm_case1` (case 1, `β(1 + r) > 1`): almost surely `u′(c_t) → 0`, hence `c_t → +∞` when `u′`
  is positive and decreasing on `(0, ∞)`.
* `sm_case2_example` (case 2, `β(1 + r) < 1`, nonstochastic): along the Euler equation
  `u′(c_{t+1}) = u′(c_t)/(β(1 + r))`, `u′(c_t) → +∞`: the household impoverishes itself.
* `sm_zmax_contradiction` (case 3, `β(1 + r) = 1`, i.i.d. `s`, Aiyagari's argument, p. 800): no
  upper bound `z_max = ws_max + (1 + r)A(z_max) − rφ` on cash on hand is compatible with the
  Euler equation and a strictly decreasing `v′` when some lower income has positive probability.
* `sm_case3_divergence`: the almost-sure statement behind it — cash on hand, consumption diverge
  and `u′(c_t) → 0` — is LS Chapter 17's `iid_divergence` (proved on the path space of i.i.d.
  income; Chamberlain–Wilson for the general case is beyond the text).
-/

namespace LS.IncompleteMarkets

open MeasureTheory Filter Topology ProbabilityTheory

/-- LS, p. 799: `M_{t+1} − M_t = β^t(1 + r)^t[β(1 + r)u′(c_{t+1}) − u′(c_t)]` for
`M_t = (β(1 + r))^t u′(c_t)`. -/
theorem sm_increment (β R : ℝ) (du : ℕ → ℝ) (t : ℕ) :
    (β * R) ^ (t + 1) * du (t + 1) - (β * R) ^ t * du t =
      β ^ t * R ^ t * (β * R * du (t + 1) - du t) := by
  rw [pow_succ, mul_pow]
  ring

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0}

/-- **LS, (18.5.8)–(18.5.9), p. 799**: if marginal utility `X_t = u′(c_t)` is adapted and
integrable and satisfies the Euler inequality `β(1 + r)E_t X_{t+1} ≤ X_t` almost surely, with
`β(1 + r) ≥ 0`, then `M_t = (β(1 + r))^t X_t` is a supermartingale: `E_t(M_{t+1} − M_t) ≤ 0`. -/
theorem eq_18_5_9 {X : ℕ → Ω → ℝ} {β R : ℝ} (hβR : 0 ≤ β * R)
    (hadp : StronglyAdapted ℱ X) (hint : ∀ t, Integrable (X t) μ)
    (heuler : ∀ t, (fun ω => β * R * μ[X (t + 1) | ℱ t] ω) ≤ᵐ[μ] X t) :
    Supermartingale (fun t ω => (β * R) ^ t * X t ω) ℱ μ := by
  refine supermartingale_nat (fun t => ?_) (fun t => (hint t).const_mul _) fun t => ?_
  · exact (hadp t).const_mul _
  · have hs := condExp_smul (μ := μ) ((β * R) ^ (t + 1)) (X (t + 1)) (ℱ t)
    filter_upwards [hs, heuler t] with ω h1 h2
    have e : (fun ω => (β * R) ^ (t + 1) * X (t + 1) ω) = (β * R) ^ (t + 1) • X (t + 1) := by
      funext ω; simp
    rw [e, h1]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hp : 0 ≤ (β * R) ^ t := pow_nonneg hβR t
    calc (β * R) ^ (t + 1) * μ[X (t + 1) | ℱ t] ω
        = (β * R) ^ t * (β * R * μ[X (t + 1) | ℱ t] ω) := by ring
      _ ≤ (β * R) ^ t * X t ω := mul_le_mul_of_nonneg_left h2 hp

/-- LS, p. 799: because `M_t ≥ 0`, the supermartingale convergence theorem gives
`M_t → M̄` almost surely. -/
theorem sm_converges {X : ℕ → Ω → ℝ} {β R : ℝ} (hβR : 0 ≤ β * R)
    (hadp : StronglyAdapted ℱ X) (hint : ∀ t, Integrable (X t) μ)
    (heuler : ∀ t, (fun ω => β * R * μ[X (t + 1) | ℱ t] ω) ≤ᵐ[μ] X t)
    (hnn : ∀ t ω, 0 ≤ X t ω) :
    ∀ᵐ ω ∂μ, ∃ L, Tendsto (fun t => (β * R) ^ t * X t ω) atTop (𝓝 L) :=
  LS.Overview.overview_marginal_utility_converges _ (eq_18_5_9 hβR hadp hint heuler)
    fun t ω => mul_nonneg (pow_nonneg hβR t) (hnn t ω)

/-- If `q^t x_t` converges and `q > 1`, then `x_t → 0`. -/
theorem sm_tendsto_zero_of_scaled {q : ℝ} (hq : 1 < q) {x : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun t => q ^ t * x t) atTop (𝓝 L)) : Tendsto x atTop (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have hinv : Tendsto (fun t : ℕ => (q⁻¹) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.2 hq0).le (inv_lt_one_of_one_lt₀ hq)
  have hprod := hinv.mul h
  rw [zero_mul] at hprod
  refine hprod.congr fun t => ?_
  rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq0.ne'), one_mul]

/-- If `u′ > 0` is decreasing on `(0, ∞)`, `c_t > 0` and `u′(c_t) → 0`, then `c_t → +∞`. -/
theorem sm_cons_tendsto_top {du : ℝ → ℝ} (hpos : ∀ c, 0 < c → 0 < du c)
    (hanti : AntitoneOn du (Set.Ioi 0)) {c : ℕ → ℝ} (hc : ∀ t, 0 < c t)
    (h : Tendsto (fun t => du (c t)) atTop (𝓝 0)) : Tendsto c atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  set K' := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hev := (tendsto_order.1 h).2 (du K') (hpos K' hK')
  filter_upwards [hev] with t ht
  by_contra hlt
  have hle : c t ≤ K' := (lt_of_not_ge hlt).le.trans (le_max_left _ _)
  have := hanti (Set.mem_Ioi.2 (hc t)) (Set.mem_Ioi.2 hK') hle
  linarith

/-- **LS, p. 799, case 1 (`β(1 + r) > 1`)**: with the Euler inequality, almost surely
`u′(c_t) → 0`; when `u′` is positive and decreasing on `(0, ∞)` and consumption positive,
`c_t → +∞` almost surely. -/
theorem sm_case1 {c : ℕ → Ω → ℝ} {du : ℝ → ℝ} {β R : ℝ} (hβR : 1 < β * R)
    (hadp : StronglyAdapted ℱ fun t ω => du (c t ω))
    (hint : ∀ t, Integrable (fun ω => du (c t ω)) μ)
    (heuler : ∀ t, (fun ω => β * R * μ[fun ω => du (c (t + 1) ω) | ℱ t] ω) ≤ᵐ[μ]
      fun ω => du (c t ω))
    (hpos : ∀ x, 0 < x → 0 < du x) (hanti : AntitoneOn du (Set.Ioi 0))
    (hc : ∀ t ω, 0 < c t ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => du (c t ω)) atTop (𝓝 0) ∧
      Tendsto (fun t => c t ω) atTop atTop := by
  filter_upwards [sm_converges (X := fun t ω => du (c t ω)) (by linarith) hadp hint heuler
    fun t ω => (hpos _ (hc t ω)).le] with ω ⟨L, hL⟩
  have h0 := sm_tendsto_zero_of_scaled hβR hL
  exact ⟨h0, sm_cons_tendsto_top hpos hanti (fun t => hc t ω) h0⟩

/-- **LS, p. 799, case 2 (`β(1 + r) < 1`), the nonstochastic example**: along the Euler
equation `u′(c_{t+1}) = u′(c_t)/(β(1 + r))` (natural borrowing limit, never binding),
`u′(c_t) = u′(c₀)(β(1 + r))^{−t} → +∞`: marginal utility diverges. -/
theorem sm_case2_example {x : ℕ → ℝ} {β R : ℝ} (hβR0 : 0 < β * R) (hβR : β * R < 1)
    (h0 : 0 < x 0) (heuler : ∀ t, x (t + 1) = x t / (β * R)) : Tendsto x atTop atTop := by
  have hform : ∀ t, x t = x 0 * ((β * R)⁻¹) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [heuler, ih, pow_succ]; ring
  have hq : 1 < (β * R)⁻¹ := one_lt_inv_iff₀.2 ⟨hβR0, hβR⟩
  have := (tendsto_pow_atTop_atTop_of_one_lt hq).const_mul_atTop h0
  exact this.congr fun t => (hform t).symm

/-- **LS, p. 800 (Aiyagari's argument, case 3, `β(1 + r) = 1`, i.i.d. `s`)**: let `v′` be strictly
decreasing (strict concavity of `v`), `w > 0`, and let the state `s̄_{max}` be the highest income
with some lower income `s̄ⱼ < s̄_{max}` of positive probability `pⱼ`. Then `z_max =
ws̄_{max} + (1 + r)A(z_max) − rφ` cannot satisfy the Euler equation with the
Benveniste–Scheinkman formula, `v′(z_max) ≥ ∑ⱼ pⱼ v′(ws̄ⱼ + (1 + r)A(z_max) − rφ)`. -/
theorem sm_zmax_contradiction {m : ℕ} {p sbar : Fin m → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp1 : ∑ j, p j = 1) {jmax : Fin m} (hmax : ∀ j, sbar j ≤ sbar jmax)
    (hlow : ∃ j, 0 < p j ∧ sbar j < sbar jmax) {dv : ℝ → ℝ} (hdv : StrictAnti dv)
    {w R Az r φ : ℝ} (hw : 0 < w) :
    ¬ dv (w * sbar jmax + R * Az - r * φ) ≥
      ∑ j, p j * dv (w * sbar j + R * Az - r * φ) := by
  intro h
  set zmax := w * sbar jmax + R * Az - r * φ
  have hle : ∀ j ∈ Finset.univ, p j * dv zmax ≤ p j * dv (w * sbar j + R * Az - r * φ) :=
    fun j _ => mul_le_mul_of_nonneg_left (hdv.antitone (by nlinarith [hmax j])) (hp j)
  obtain ⟨j, hpj, hj⟩ := hlow
  have hlt : p j * dv zmax < p j * dv (w * sbar j + R * Az - r * φ) :=
    mul_lt_mul_of_pos_left (hdv (by nlinarith)) hpj
  have hsum := Finset.sum_lt_sum hle ⟨j, Finset.mem_univ _, hlt⟩
  rw [← Finset.sum_mul, hp1, one_mul] at hsum
  linarith

/-- **LS, p. 800 (case 3, the almost-sure statement)**: with `β(1 + r) = 1`, i.i.d. income
`y_t = ws_t` of the model's law, non-degenerate at both ends, cash on hand `z_t → +∞`,
consumption `c_t → +∞` and `u′(c_t) → 0` almost surely (LS Chapter 17's `iid_divergence`, in
Miao's income-fluctuation model). -/
theorem sm_case3_divergence {M : Miao.IncompleteMarkets.SIModel} (S : M.Solution)
    (hβR : M.β * M.R = 1) (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t))
    (hind : iIndepFun Y μ) (hlaw : ∀ t, μ.map (Y t) = M.law) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : 2 * δ < M.ymax - M.ymin) (hlow : 0 < M.law (Set.Iic (M.ymin + δ)))
    (hhigh : 0 < M.law (Set.Ici (M.ymax - δ))) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => LS.SelfInsurance.iidPath S Y t ω) atTop atTop ∧
      Tendsto (fun t => S.cons (LS.SelfInsurance.iidPath S Y t ω)) atTop atTop ∧
      Tendsto (fun t => S.dV (LS.SelfInsurance.iidPath S Y t ω)) atTop (𝓝 0) :=
  LS.SelfInsurance.iid_divergence S hβR Y hY hind hlaw hδ0 hδ hlow hhigh

end LS.IncompleteMarkets
