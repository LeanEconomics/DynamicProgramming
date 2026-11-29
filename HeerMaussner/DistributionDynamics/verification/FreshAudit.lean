import HMStationaryDistributions.Lottery
import HMStationaryDistributions.HeterogeneousModel
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import IncompleteMarkets.BWKrusellSmith
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import HMDifferenceEquations.Discretization
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The distribution as a state variable (HM §9.2)

Heer and Maußner (HM), §9.2, pp. 486–489. Outside the stationary state the distribution `F` of
`(ε, a)` is a state variable with law of motion `F′ = G(F)`, (9.5). We work, as the book's
algorithms do, with distributions on a finite grid: a distribution is a function
`f : E → A → ℝ` of the employment state `ε ∈ E` and the asset-grid index `a ∈ A`, and the asset
policy maps grid indices to grid indices.

* `dd_push`, (9.5) as a push-forward: `f′(ε′, a′) = Σ_ε π(ε′|ε) Σ_{a : a′(ε, a) = a′} f(ε, a)`.
  This needs no invertibility of the policy. It preserves nonnegativity (`eq_9_5_nonneg`) and
  total mass (`eq_9_5_mass`), and aggregate capital next period is the mean of the chosen assets,
  `K′ = Σ f(ε, a) a′(ε, a)` (`eq_9_5_mean`); (9.3) is `dd_aggK`, employment (9.23b) `dd_mass`.
* The printed inverse-policy form of (9.5): with a strictly increasing policy `g(ε, ·)` and a
  point `y = g⁻¹(ε, x)` with `g(ε, y) = x`, the next-period distribution function is
  `F′(ε′, x) = Σ_ε π(ε′|ε) F(ε, g⁻¹(ε, x))` (`eq_9_5`).
* Footnote 4, p. 488: two distributions with the same mean `K` generally have different
  next-period means (`fn4_same_mean_different_next`); the next-period mean is a function of
  `K` (and of the employment masses) when the policy is affine in wealth with a common slope
  (`fn4_affine_policy`), the Gorman case of §8.2.

Departure: the book writes (9.5) with the inverse `a′⁻¹(ε, a′)` of the policy and assumes it
exists; the push-forward form `dd_push` is the general statement and the inverse form is the
special case `eq_9_5`.
-/

namespace HM.DistributionDynamics

open Finset

variable {E A : Type*} [Fintype E] [Fintype A]

/-- HM, (9.3), p. 486: aggregate capital `K = Σ_ε Σ_a a f(ε, a)` of a grid distribution, with
`av a` the asset value of grid point `a`. -/
def dd_aggK (av : A → ℝ) (f : E → A → ℝ) : ℝ := ∑ e, ∑ a, f e a * av a

/-- HM, (9.23b), p. 507: the mass of agents in employment state `e`, `L = Σ_a f(e, a)`. -/
def dd_mass (f : E → A → ℝ) (e : E) : ℝ := ∑ a, f e a

variable [DecidableEq A]

/-- HM, (9.5), p. 487, as a push-forward: the next-period distribution
`f′(ε′, a′) = Σ_ε π(ε′|ε) Σ_{a : σ(ε, a) = a′} f(ε, a)` for an asset policy `σ` on the grid. -/
def dd_push (pr : E → E → ℝ) (σ : E → A → A) (f : E → A → ℝ) : E → A → ℝ :=
  fun e' a' => ∑ e, pr e e' * ∑ a ∈ univ.filter (fun a => σ e a = a'), f e a

/-- HM, (9.5): the law of motion maps nonnegative distributions to nonnegative distributions. -/
theorem eq_9_5_nonneg {pr : E → E → ℝ} (hpr : ∀ e e', 0 ≤ pr e e') (σ : E → A → A)
    {f : E → A → ℝ} (hf : ∀ e a, 0 ≤ f e a) (e' : E) (a' : A) : 0 ≤ dd_push pr σ f e' a' :=
  sum_nonneg fun e _ => mul_nonneg (hpr e e') (sum_nonneg fun a _ => hf e a)

/-- HM, (9.5): with row-stochastic `π`, the law of motion preserves total mass. -/
theorem eq_9_5_mass {pr : E → E → ℝ} (hpr1 : ∀ e, ∑ e', pr e e' = 1) (σ : E → A → A)
    (f : E → A → ℝ) : ∑ e', ∑ a', dd_push pr σ f e' a' = ∑ e, ∑ a, f e a := by
  have h : ∀ e e', ∑ a', ∑ a ∈ univ.filter (fun a => σ e a = a'), pr e e' * f e a =
      pr e e' * ∑ a, f e a := fun e e' => by
    rw [sum_fiberwise univ (σ e) (fun a => pr e e' * f e a), mul_sum]
  calc ∑ e', ∑ a', dd_push pr σ f e' a'
      = ∑ e', ∑ e, ∑ a', ∑ a ∈ univ.filter (fun a => σ e a = a'), pr e e' * f e a := by
        refine sum_congr rfl fun e' _ => ?_
        simp only [dd_push, mul_sum]
        exact sum_comm
    _ = ∑ e, ∑ e', pr e e' * ∑ a, f e a := by
        rw [sum_comm]; simp only [h]
    _ = ∑ e, ∑ a, f e a := by simp only [← sum_mul, hpr1, one_mul]

/-- HM, (9.3) with (9.5), p. 487: next-period aggregate capital is the mean of the assets
chosen, `K′ = Σ_{ε′, a′} a′ f′(ε′, a′) = Σ_{ε, a} f(ε, a) a′(ε, a)`. -/
theorem eq_9_5_mean {pr : E → E → ℝ} (hpr1 : ∀ e, ∑ e', pr e e' = 1) (σ : E → A → A)
    (av : A → ℝ) (f : E → A → ℝ) :
    dd_aggK av (dd_push pr σ f) = ∑ e, ∑ a, f e a * av (σ e a) := by
  have h : ∀ e e', ∑ a', ∑ a ∈ univ.filter (fun a => σ e a = a'), pr e e' * f e a * av a' =
      pr e e' * ∑ a, f e a * av (σ e a) := fun e e' => by
    rw [mul_sum, ← sum_fiberwise univ (σ e) (fun a => pr e e' * (f e a * av (σ e a)))]
    refine sum_congr rfl fun a' _ => sum_congr rfl fun a ha => ?_
    rw [(mem_filter.1 ha).2]; ring
  calc dd_aggK av (dd_push pr σ f)
      = ∑ e', ∑ e, ∑ a', ∑ a ∈ univ.filter (fun a => σ e a = a'), pr e e' * f e a * av a' := by
        refine sum_congr rfl fun e' _ => ?_
        simp only [dd_push, mul_sum, sum_mul]
        exact sum_comm
    _ = ∑ e, ∑ e', pr e e' * ∑ a, f e a * av (σ e a) := by
        rw [sum_comm]; simp only [h]
    _ = ∑ e, ∑ a, f e a * av (σ e a) := by simp only [← sum_mul, hpr1, one_mul]

omit [DecidableEq A] in
/-- HM, (9.5), p. 487, the printed inverse-policy form: if every `g(ε, ·)` is strictly increasing
and `h(ε) = g⁻¹(ε, x)` satisfies `g(ε, h(ε)) = x`, then
`F′(ε′, x) = Σ_ε π(ε′|ε) F(ε, g⁻¹(ε, x))` with `F(ε, y) = Σ_{a_a ≤ y} f(ε, a)`. -/
theorem eq_9_5 (pr : E → E → ℝ) {g : E → ℝ → ℝ} (hg : ∀ e, StrictMono (g e)) (av : A → ℝ)
    (f : E → A → ℝ) (e' : E) {x : ℝ} {h : E → ℝ} (hh : ∀ e, g e (h e) = x) :
    ∑ e, pr e e' * ∑ a ∈ univ.filter (fun a => g e (av a) ≤ x), f e a =
      ∑ e, pr e e' * ∑ a ∈ univ.filter (fun a => av a ≤ h e), f e a := by
  refine sum_congr rfl fun e _ => ?_
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [mem_filter, mem_univ, true_and]
  rw [← hh e]
  exact (hg e).le_iff_le

/-- HM, footnote 4, p. 488: if the asset policy is affine in wealth with a common slope,
`a′(ε, a) = s a + c(ε)`, then next-period capital depends on the distribution only through
`K` and the employment masses: `K′ = sK + Σ_ε c(ε) m(ε)`. -/
theorem fn4_affine_policy {pr : E → E → ℝ} (hpr1 : ∀ e, ∑ e', pr e e' = 1) {σ : E → A → A}
    {av : A → ℝ} {s : ℝ} {c : E → ℝ} (hσ : ∀ e a, av (σ e a) = s * av a + c e)
    (f : E → A → ℝ) :
    dd_aggK av (dd_push pr σ f) = s * dd_aggK av f + ∑ e, c e * dd_mass f e := by
  rw [eq_9_5_mean hpr1, dd_aggK, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [hσ, dd_mass, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by ring

/-- HM, footnote 4, p. 488: two distributions with the same mean `K = 1` (a point mass at `1`,
and equal mass at `0` and `2`) have different next-period means `0` and `1` under the
saving policy `a′ = 0` for `a ≤ 1`, `a′ = 2` for `a = 2` (one employment state, grid
`{0, 1, 2}`): "only by chance" do they agree. -/
theorem fn4_same_mean_different_next :
    let av : Fin 3 → ℝ := ![0, 1, 2]
    let σ : Unit → Fin 3 → Fin 3 := fun _ => ![0, 0, 2]
    let f₁ : Unit → Fin 3 → ℝ := fun _ => ![0, 1, 0]
    let f₂ : Unit → Fin 3 → ℝ := fun _ => ![1 / 2, 0, 1 / 2]
    dd_aggK av f₁ = 1 ∧ dd_aggK av f₂ = 1 ∧
      dd_aggK av (dd_push (fun _ _ => 1) σ f₁) = 0 ∧
      dd_aggK av (dd_push (fun _ _ => 1) σ f₂) = 1 := by
  intro av σ f₁ f₂
  have h1 : ∀ e : Unit, ∑ e' : Unit, (fun _ _ => (1 : ℝ)) e e' = 1 := fun _ => by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [dd_aggK, av, f₁, Fin.sum_univ_three]
  · simp [dd_aggK, av, f₂, Fin.sum_univ_three]
  · rw [eq_9_5_mean h1]; simp [av, σ, f₁, Fin.sum_univ_three]
  · rw [eq_9_5_mean h1]; simp [av, σ, f₂, Fin.sum_univ_three]

end HM.DistributionDynamics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Example 9.3.1: prices, the balanced budget and labour supply (HM §9.3)

Heer and Maußner (HM), §9.2–9.3.1, pp. 486–500.

* Prices (9.6)–(9.7) with Cobb–Douglas technology, `r = α(L/K)^{1−α} − δ`,
  `w = (1 − α)(K/L)^α`: factor payments exhaust output net of depreciation,
  `wL + (r + δ)K = K^αL^{1−α}` (`ex_9_3_1_factor_income`).
* The balanced budget (9.4) and the replacement rate `ζ = b/((1 − τ)w)`, p. 492: the unique
  solution `τ = ζ(1 − N)w/(Y + ζ(1 − N)w)`, `b = ζwY/(Y + ζ(1 − N)w)`, with `0 ≤ τ < 1`
  (`p492_tax_closed_form`, `p492_tax_unit_interval`).
* Correction: Example 9.3.1 (p. 490) taxes `T = τ(wL + rK)`, but p. 492 and (9.4) tax
  `τK^αL^{1−α} = τY`; the bases differ by `δK` (`ex_9_3_1_tax_base`), so the two budgets give
  different tax rates whenever `δK > 0` (`ex_9_3_1_tax_rates_differ`).
* Correction: p. 492 prints `b = ζ(1 − τ)(1 − α)(K/L)^{−α}`; the wage is `(1 − α)(K/L)^α`, and the
  two agree only when `K = L` (`p492_b_printed`).
* The initial value function, p. 494: consuming current income forever is worth
  `Σβᵗu(y) = u(y)/(1 − β)` (`p494_initial_value`, from Ch 8's `alg_8_4_1_initial_value`).
* Labour supply with utility (9.14), `u = (c(1 − l)^θ)^{1−η}/(1 − η)`, p. 499: with
  `c = y + ωl` the derivative of the Cobb–Douglas aggregate `c(1 − l)^θ` in `l` vanishes iff
  `ω(1 − l) = θc` (`eq_9_14_foc`), so the interior labour supply is
  `l = (ω − θy)/((1 + θ)ω)` (`eq_9_14_labour_supply`), strictly decreasing in non-labour income
  `y` (`eq_9_14_labour_wealth`): labour supply depends on wealth, which is why (9.15) makes
  `L` depend on the distribution, pp. 499–500.
-/

namespace HM.DistributionDynamics

open Real

/-- HM, (9.7) with Example 9.3.1, p. 489: the interest rate `r = α(L/K)^{1−α} − δ`. -/
noncomputable def tm_r (α δ K L : ℝ) : ℝ := α * (L / K) ^ (1 - α) - δ

/-- HM, (9.6) with Example 9.3.1, p. 489: the wage `w = (1 − α)(K/L)^α`. -/
noncomputable def tm_w (α K L : ℝ) : ℝ := (1 - α) * (K / L) ^ α

/-- HM, Example 9.3.1, p. 489: factor payments exhaust output net of depreciation,
`wL + (r + δ)K = K^αL^{1−α}`. -/
theorem ex_9_3_1_factor_income {α δ K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    tm_w α K L * L + (tm_r α δ K L + δ) * K = K ^ α * L ^ (1 - α) := by
  have h1 : (K / L) ^ α * L = K ^ α * L ^ (1 - α) := by
    rw [div_rpow hK.le hL.le, rpow_sub hL, rpow_one]
    field_simp
  have h2 : (L / K) ^ (1 - α) * K = K ^ α * L ^ (1 - α) := by
    rw [div_rpow hL.le hK.le, rpow_sub hK, rpow_one]
    field_simp
  unfold tm_w tm_r
  linear_combination (1 - α) * h1 + α * h2

/-- HM, Example 9.3.1 (p. 490) against (9.4) and p. 492: the tax base `wL + rK` of the example
is output less depreciation, `τ(wL + rK) = τY − τδK`. -/
theorem ex_9_3_1_tax_base {α δ K L τ : ℝ} (hK : 0 < K) (hL : 0 < L) :
    τ * (tm_w α K L * L + tm_r α δ K L * K) = τ * (K ^ α * L ^ (1 - α)) - τ * δ * K := by
  rw [← ex_9_3_1_factor_income (δ := δ) hK hL]
  ring

/-- HM, pp. 490 and 492: the two budget rules give different tax rates. If `τ₁Y = B` (p. 492)
and `τ₂(wL + rK) = B` (Example 9.3.1) with `B > 0` and `0 < δK < Y`, then `τ₂ > τ₁`. -/
theorem ex_9_3_1_tax_rates_differ {α δ K L τ₁ τ₂ B : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hδ : 0 < δ) (hB : 0 < B) (hY : δ * K < K ^ α * L ^ (1 - α))
    (h₁ : τ₁ * (K ^ α * L ^ (1 - α)) = B) (h₂ : τ₂ * (tm_w α K L * L + tm_r α δ K L * K) = B) :
    τ₁ < τ₂ := by
  have hb := ex_9_3_1_factor_income (α := α) (δ := δ) hK hL
  set Y := K ^ α * L ^ (1 - α)
  have hbase : tm_w α K L * L + tm_r α δ K L * K = Y - δ * K := by linarith
  rw [hbase] at h₂
  have hpos : 0 < Y - δ * K := by linarith
  have hYpos : 0 < Y := by nlinarith [mul_pos hδ hK]
  have ht1 : τ₁ = B / Y := by field_simp; linarith
  have ht2 : τ₂ = B / (Y - δ * K) := by field_simp; linarith
  rw [ht1, ht2]
  exact div_lt_div_of_pos_left hB hpos (by nlinarith [mul_pos hδ hK])

/-- HM, p. 492: the balanced budget `τY = (1 − N)b` with the replacement rate
`b = ζ(1 − τ)w` has the unique solution `τ = ζ(1 − N)w/(Y + ζ(1 − N)w)`,
`b = ζwY/(Y + ζ(1 − N)w)`. -/
theorem p492_tax_closed_form {Y N w ζ τ b : ℝ} (hD : Y + ζ * (1 - N) * w ≠ 0) :
    (τ * Y = (1 - N) * b ∧ b = ζ * (1 - τ) * w) ↔
      (τ = ζ * (1 - N) * w / (Y + ζ * (1 - N) * w) ∧
        b = ζ * w * Y / (Y + ζ * (1 - N) * w)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hτ : τ = ζ * (1 - N) * w / (Y + ζ * (1 - N) * w) := by
      rw [eq_div_iff hD]; rw [h2] at h1; linarith
    refine ⟨hτ, ?_⟩
    rw [h2, hτ]; field_simp; ring
  · rintro ⟨h1, h2⟩
    have hk : 1 - ζ * (1 - N) * w / (Y + ζ * (1 - N) * w) = Y / (Y + ζ * (1 - N) * w) := by
      field_simp; ring
    constructor
    · rw [h1, h2]; field_simp
    · rw [h1, h2, mul_assoc ζ, hk]; field_simp

/-- HM, p. 492: with output `Y > 0`, wage `w ≥ 0`, replacement rate `ζ ≥ 0` and employment
`N ≤ 1`, the budget-balancing tax rate lies in `[0, 1)`. -/
theorem p492_tax_unit_interval {Y N w ζ : ℝ} (hY : 0 < Y) (hw : 0 ≤ w) (hζ : 0 ≤ ζ)
    (hN : N ≤ 1) :
    0 ≤ ζ * (1 - N) * w / (Y + ζ * (1 - N) * w) ∧ ζ * (1 - N) * w / (Y + ζ * (1 - N) * w) < 1 := by
  have h0 : 0 ≤ ζ * (1 - N) * w := mul_nonneg (mul_nonneg hζ (by linarith)) hw
  have hD : 0 < Y + ζ * (1 - N) * w := by linarith
  refine ⟨div_nonneg h0 hD.le, ?_⟩
  rw [div_lt_one hD]; linarith

/-- HM, p. 492, printed formula: `b = ζ(1 − τ)(1 − α)(K/L)^{−α}` equals the replacement rule
`b = ζ(1 − τ)w`, `w = (1 − α)(K/L)^α`, only if `K = L` (for `0 < α < 1`, `ζ(1 − τ) ≠ 0`);
the exponent should be `α`. -/
theorem p492_b_printed {α ζ τ K L : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hζ : ζ * (1 - τ) ≠ 0)
    (hK : 0 < K) (hL : 0 < L)
    (h : ζ * (1 - τ) * (1 - α) * (K / L) ^ (-α) = ζ * (1 - τ) * tm_w α K L) : K = L := by
  have hx : 0 < K / L := div_pos hK hL
  have hy : 0 < (K / L) ^ α := rpow_pos_of_pos hx α
  have h1 : (1 - α) ≠ 0 := by linarith
  have h2 : ((K / L) ^ α)⁻¹ = (K / L) ^ α := by
    rw [← rpow_neg hx.le]
    unfold tm_w at h
    have := mul_left_cancel₀ (mul_ne_zero hζ h1) (by linarith [h] : ζ * (1 - τ) * (1 - α) *
      (K / L) ^ (-α) = ζ * (1 - τ) * (1 - α) * (K / L) ^ α)
    exact this
  have hsq : (K / L) ^ α * (K / L) ^ α = 1 := by
    calc (K / L) ^ α * (K / L) ^ α = ((K / L) ^ α)⁻¹ * (K / L) ^ α := by rw [h2]
      _ = 1 := inv_mul_cancel₀ hy.ne'
  have hone : (K / L) ^ α = 1 := by nlinarith
  rcases lt_trichotomy (K / L) 1 with hlt | heq | hgt
  · have := rpow_lt_one hx.le hlt hα0; linarith
  · rw [div_eq_one_iff_eq hL.ne'] at heq; exact heq
  · have := one_lt_rpow hgt hα0; linarith

/-- HM, p. 494: the initial value function of Algorithm 9.3.1 is the value of consuming
current income `y` forever, `Σβᵗu(y) = u(y)/(1 − β)` (Ch 8's `alg_8_4_1_initial_value`). -/
theorem p494_initial_value {β uy : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) :
    HasSum (fun t : ℕ => β ^ t * uy) (uy / (1 - β)) := by
  have := HM.StationaryDistributions.alg_8_4_1_initial_value (u := uy) h0 h1
  rwa [one_div_mul_eq_div] at this

/-- HM, (9.14), p. 499: with consumption `c = y + ωl` (non-labour income `y`, net wage `ω`),
the Cobb–Douglas aggregate `φ(l) = c(1 − l)^θ` of (9.14) has derivative
`ω(1 − l)^θ − θc(1 − l)^{θ−1}` at `l < 1`, which vanishes iff `ω(1 − l) = θc` (the
intratemporal condition `u_l/u_c = θc/(1 − l) = ω`). -/
theorem eq_9_14_foc {θ y ω l : ℝ} (hl : l < 1) :
    HasDerivAt (fun x => (y + ω * x) * (1 - x) ^ θ)
      (ω * (1 - l) ^ θ - θ * (y + ω * l) * (1 - l) ^ (θ - 1)) l ∧
    (ω * (1 - l) ^ θ - θ * (y + ω * l) * (1 - l) ^ (θ - 1) = 0 ↔
      ω * (1 - l) = θ * (y + ω * l)) := by
  have hpos : 0 < 1 - l := by linarith
  constructor
  · have h1 : HasDerivAt (fun x => y + ω * x) ω l := by
      simpa using ((hasDerivAt_id l).const_mul ω).const_add y
    have h2 : HasDerivAt (fun x => 1 - x) (-1) l := by
      simpa using (hasDerivAt_id l).const_sub 1
    have h3 : HasDerivAt (fun x => (1 - x) ^ θ) (-1 * θ * (1 - l) ^ (θ - 1)) l :=
      h2.rpow_const (Or.inl hpos.ne')
    convert h1.mul h3 using 1
    ring
  · have hp : (1 - l) ^ θ = (1 - l) ^ (θ - 1) * (1 - l) := by
      rw [← rpow_add_one hpos.ne']; ring_nf
    have hq : 0 < (1 - l) ^ (θ - 1) := rpow_pos_of_pos hpos _
    rw [hp]
    constructor
    · intro h
      have : (1 - l) ^ (θ - 1) * (ω * (1 - l) - θ * (y + ω * l)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · linarith
      · linarith
    · intro h
      have : ω * ((1 - l) ^ (θ - 1) * (1 - l)) = (1 - l) ^ (θ - 1) * (ω * (1 - l)) := by ring
      rw [this, h]; ring

/-- HM, (9.14)–(9.15), pp. 499–500: the interior labour supply solving `ω(1 − l) = θ(y + ωl)`
is `l = (ω − θy)/((1 + θ)ω)`. -/
theorem eq_9_14_labour_supply {θ y ω l : ℝ} (hω : ω ≠ 0) (hθ : 1 + θ ≠ 0) :
    ω * (1 - l) = θ * (y + ω * l) ↔ l = (ω - θ * y) / ((1 + θ) * ω) := by
  rw [eq_div_iff (mul_ne_zero hθ hω)]
  constructor <;> intro h <;> linarith

/-- HM, pp. 499–500: individual labour supply `l = (ω − θy)/((1 + θ)ω)` is strictly decreasing
in non-labour income `y` (which contains wealth `(1 + (1 − τ)r)a`) when `θ, ω > 0`: labour
supply depends on individual wealth, so aggregate labour (9.15) depends on the distribution. -/
theorem eq_9_14_labour_wealth {θ ω : ℝ} (hθ : 0 < θ) (hω : 0 < ω) :
    StrictAnti fun y : ℝ => (ω - θ * y) / ((1 + θ) * ω) := by
  intro y₁ y₂ h
  have hD : 0 < (1 + θ) * ω := by positivity
  exact div_lt_div_of_pos_right (by nlinarith) hD

end HM.DistributionDynamics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The perceived law of motion and its accuracy (HM §9.3.1, §9.4.2)

Heer and Maußner (HM), §9.3.1, pp. 490–500, and §9.4.2, pp. 508–513. The perceived law (9.12)
`ln K′ = γ₀ + γ₁ ln K` (and its two-regime form (9.26)) is Miao's `bw_ksLaw`; the outer loop of
Algorithms 9.3.1 and 9.4.1 (Steps 5–7) is Miao's `bw_ksUpdate`: for a FIXED simulated shock path
`zs`, the coefficients are mapped to the OLS coefficients of the capital path they generate, and
an equilibrium of the algorithm is a fixed point (`bw_ksConsistent`).

* (9.12): the fixed point of the law is `K̄ = exp(γ₀/(1 − γ₁))` (`eq_9_12_fixed_point`),
  equivalently `γ₀ = (1 − γ₁) ln K̄` (`fn11_intercept`, footnote 11); along the law,
  `ln K_n − ln K̄ = γ₁ⁿ(ln K₀ − ln K̄)` (`eq_9_12_iterate`), so `K_n → K̄` from `K₀ ≠ K̄` iff
  `|γ₁| < 1` (`eq_9_12_converges_iff`). Footnote 11 calls `γ₁ < 1` "the stability condition";
  `γ₁ = −2 < 1` does not converge (`fn11_stability_printed`).
* p. 499: `K̄` is very sensitive to `γ₀, γ₁` when `γ₁` is near one: `∂K̄/∂γ₀ = K̄/(1 − γ₁)`,
  `∂K̄/∂γ₁ = K̄γ₀/(1 − γ₁)²` (`p499_sensitivity`).
* Steps 6–7: an exact law is a fixed point with `R² = 1` (`alg_9_3_1_consistent_of_exact`,
  `alg_9_4_1_consistent_of_exact`); an instance where the hypotheses hold
  (`alg_9_3_1_fixed_point_instance`); a fixed point need not be an exact law
  (`ks_fixed_point_not_exact`), which is why Step 8 tests the fit.
* Den Haan's test (9.27): the corrected recursion `dh_tilde`, `ln K̃_{t′+n} = γ₀(Z_{t′+n−1}) +
  γ₁(Z_{t′+n−1}) ln K̃_{t′+n−1}` (`eq_9_27a`, `eq_9_27b`), whose first step is the one-step
  forecast `K̂_{t′+1} = H(K_{t′}, Z_{t′})` (`eq_9_27_one_step`). The printed (9.27b) indexes the
  regime by `Z_{t′+n}` (`dh_printed`), which disagrees with `K̂_{t′+1}`
  (`eq_9_27b_printed_index`), and has `K̃` instead of `ln K̃` on the left, which never reproduces
  an exact law since `ln K < K` (`eq_9_27b_printed_lhs`).
* Error accumulation, p. 515: if one-step errors are at most `ε` and `|γ₁| ≤ g`, the `n`-step
  error is at most `ε Σ_{j<n} gʲ` (`dh_error_bound`), at most `ε/(1 − g)` for `g < 1`
  (`dh_error_le`), and grows by at most `εgᵐ/(1 − g)` after horizon `m`
  (`dh_bound_saturates`): errors accumulate but level off, as Figure 9.8 shows.
-/

namespace HM.DistributionDynamics

open Real Filter Topology Finset Miao.IncompleteMarkets

/-- HM, (9.12), p. 492, and footnote 11, p. 494: for `K > 0` and `γ₁ ≠ 1`, `K` is a fixed point
of the law `K′ = exp(γ₀ + γ₁ ln K)` iff `K = exp(γ₀/(1 − γ₁))`. -/
theorem eq_9_12_fixed_point {Z : Type*} (b0 b1 : Z → ℝ) (z : Z) {K : ℝ} (hK : 0 < K)
    (h1 : b1 z ≠ 1) : bw_ksLaw b0 b1 z K = K ↔ K = exp (b0 z / (1 - b1 z)) := by
  have hne : 1 - b1 z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  unfold bw_ksLaw
  constructor
  · intro h
    have hl : b0 z + b1 z * log K = log K := by
      have := congrArg log h; rwa [log_exp] at this
    rw [← exp_log hK]
    congr 1
    field_simp
    linarith
  · intro h
    have hl : log K = b0 z / (1 - b1 z) := by rw [h, log_exp]
    conv_rhs => rw [← exp_log hK]
    congr 1
    rw [hl]
    field_simp
    ring

/-- HM, footnote 11, p. 494: in the steady state of (9.12), `γ₀ = (1 − γ₁) ln K̄`. -/
theorem fn11_intercept {γ0 γ1 Kbar : ℝ} (hK : 0 < Kbar) (h1 : γ1 ≠ 1) :
    Kbar = exp (γ0 / (1 - γ1)) ↔ γ0 = (1 - γ1) * log Kbar := by
  have hne : 1 - γ1 ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  constructor
  · intro h; rw [h, log_exp]; field_simp
  · intro h; rw [h, mul_div_cancel_left₀ _ hne, exp_log hK]

/-- HM, (9.12): along the law `x_{n+1} = γ₀ + γ₁xₙ` (`x = ln K`), with `x̄ = γ₀/(1 − γ₁)`,
`xₙ − x̄ = γ₁ⁿ(x₀ − x̄)`; in particular `xₙ = γ₀(1 − γ₁ⁿ)/(1 − γ₁) + γ₁ⁿx₀`. -/
theorem eq_9_12_iterate {γ0 γ1 : ℝ} (h1 : γ1 ≠ 1) {x : ℕ → ℝ}
    (hx : ∀ n, x (n + 1) = γ0 + γ1 * x n) (n : ℕ) :
    x n - γ0 / (1 - γ1) = γ1 ^ n * (x 0 - γ0 / (1 - γ1)) ∧
      x n = γ0 * (1 - γ1 ^ n) / (1 - γ1) + γ1 ^ n * x 0 := by
  have hne : 1 - γ1 ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hfix : γ0 + γ1 * (γ0 / (1 - γ1)) = γ0 / (1 - γ1) := by field_simp; ring
  have h : x n - γ0 / (1 - γ1) = γ1 ^ n * (x 0 - γ0 / (1 - γ1)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [hx, pow_succ]; linear_combination γ1 * ih + hfix
  refine ⟨h, ?_⟩
  have e : x n = γ0 / (1 - γ1) + γ1 ^ n * (x 0 - γ0 / (1 - γ1)) := by linarith
  rw [e]; field_simp; ring

/-- HM, (9.12) and footnote 11: from `ln K₀ ≠ ln K̄` the log-linear law converges to its
steady state iff `|γ₁| < 1`. -/
theorem eq_9_12_converges_iff {γ0 γ1 : ℝ} (h1 : γ1 ≠ 1) {x : ℕ → ℝ}
    (hx : ∀ n, x (n + 1) = γ0 + γ1 * x n) (h0 : x 0 ≠ γ0 / (1 - γ1)) :
    Tendsto x atTop (𝓝 (γ0 / (1 - γ1))) ↔ |γ1| < 1 := by
  set c := x 0 - γ0 / (1 - γ1) with hc
  have hc0 : c ≠ 0 := sub_ne_zero.2 h0
  have hform : ∀ n, x n = γ0 / (1 - γ1) + γ1 ^ n * c := fun n => by
    have := (eq_9_12_iterate h1 hx n).1; linarith
  rw [← tendsto_pow_atTop_nhds_zero_iff]
  constructor
  · intro h
    have h2 : Tendsto (fun n => (x n - γ0 / (1 - γ1)) / c) atTop (𝓝 0) := by
      have := (h.sub_const (γ0 / (1 - γ1))).div_const c
      simpa using this
    refine h2.congr fun n => ?_
    rw [hform n]; field_simp; ring
  · intro h
    have h2 := (h.mul_const c).const_add (γ0 / (1 - γ1))
    simp only [zero_mul, add_zero] at h2
    exact h2.congr fun n => (hform n).symm

/-- HM, footnote 11, p. 494, printed: "`γ₁ < 1`" is not sufficient for stability: with
`γ₁ = −2 < 1` the law diverges from any `ln K₀ ≠ ln K̄`. -/
theorem fn11_stability_printed {γ0 : ℝ} {x : ℕ → ℝ} (hx : ∀ n, x (n + 1) = γ0 + (-2) * x n)
    (h0 : x 0 ≠ γ0 / (1 - (-2))) : (-2 : ℝ) < 1 ∧ ¬ Tendsto x atTop (𝓝 (γ0 / (1 - (-2)))) := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := (eq_9_12_converges_iff (by norm_num) hx h0).1 h
  norm_num at this

/-- HM, p. 499: the steady state `K̄ = exp(γ₀/(1 − γ₁))` reacts to the coefficients with
`∂K̄/∂γ₀ = K̄/(1 − γ₁)` and `∂K̄/∂γ₁ = K̄γ₀/(1 − γ₁)²`, both large when `γ₁` is close to one:
"small errors in the estimation of `γᵢ` imply large errors in the computation of `K̄`". -/
theorem p499_sensitivity {γ0 γ1 : ℝ} (h1 : γ1 ≠ 1) :
    HasDerivAt (fun c => exp (c / (1 - γ1))) (exp (γ0 / (1 - γ1)) / (1 - γ1)) γ0 ∧
      HasDerivAt (fun g => exp (γ0 / (1 - g)))
        (exp (γ0 / (1 - γ1)) * (γ0 / (1 - γ1) ^ 2)) γ1 := by
  have hne : 1 - γ1 ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  constructor
  · have := ((hasDerivAt_id' γ0).div_const (1 - γ1)).exp
    convert this using 1
    ring
  · have hd : HasDerivAt (fun g => 1 - g) (-1) γ1 := by
      simpa using (hasDerivAt_id γ1).const_sub 1
    have hq := (HasDerivAt.div (hasDerivAt_const γ1 γ0) hd hne).exp
    convert hq using 1
    simp only [Pi.div_apply]; ring

/-- HM, Algorithm 9.3.1, Steps 6–7, p. 492 (one regime, `Z = Unit`): if the capital path
simulated under the perceived law (9.12) obeys it exactly on the sample `[T₀, T)` and `ln K`
varies there, the coefficients are a fixed point of the OLS update and `R² = 1`. -/
theorem alg_9_3_1_consistent_of_exact {sim : (Unit → ℝ) → (Unit → ℝ) → ℕ → ℝ} {T0 T : ℕ}
    {b0 b1 : Unit → ℝ}
    (hlaw : ∀ t, T0 ≤ t → t < T → sim b0 b1 (t + 1) = bw_ksLaw b0 b1 () (sim b0 b1 t))
    (hvar : ∑ t ∈ bw_ksSample (fun _ => ()) T0 T (),
      (log (sim b0 b1 t) - bw_mean (bw_ksSample (fun _ => ()) T0 T ())
        (fun t => log (sim b0 b1 t))) ^ 2 ≠ 0) :
    bw_ksConsistent sim (fun _ => ()) T0 T b0 b1 ∧
      bw_rsq (bw_ksSample (fun _ => ()) T0 T ()) (fun t => log (sim b0 b1 t))
        (fun t => log (sim b0 b1 (t + 1))) = 1 := by
  refine ⟨bw_ks_fixed_point_of_exact hlaw fun _ => hvar, ?_⟩
  refine bw_rsq_exact (b0 := b0 ()) (b1 := b1 ()) (fun t ht => ?_) hvar
  simp only [bw_ksSample, Finset.mem_filter, Finset.mem_Ico] at ht
  rw [hlaw t ht.1.1 ht.1.2, (eq_17_12 b0 b1 _ _).1]

/-- HM, Algorithm 9.4.1, Steps 6–7, p. 512, with the two-regime law (9.26) (`Z = Bool`,
`true` = good times): for a fixed simulated shock path `zs`, an exactly obeyed law is a fixed
point of the regime-by-regime OLS update and each regression has `R² = 1`. -/
theorem alg_9_4_1_consistent_of_exact {sim : (Bool → ℝ) → (Bool → ℝ) → ℕ → ℝ} {zs : ℕ → Bool}
    {T0 T : ℕ} {b0 b1 : Bool → ℝ}
    (hlaw : ∀ t, T0 ≤ t → t < T → sim b0 b1 (t + 1) = bw_ksLaw b0 b1 (zs t) (sim b0 b1 t))
    (hvar : ∀ z, ∑ t ∈ bw_ksSample zs T0 T z,
      (log (sim b0 b1 t) - bw_mean (bw_ksSample zs T0 T z) (fun t => log (sim b0 b1 t))) ^ 2
        ≠ 0) :
    bw_ksConsistent sim zs T0 T b0 b1 ∧ ∀ z,
      bw_rsq (bw_ksSample zs T0 T z) (fun t => log (sim b0 b1 t))
        (fun t => log (sim b0 b1 (t + 1))) = 1 := by
  refine ⟨bw_ks_fixed_point_of_exact hlaw hvar, fun z => ?_⟩
  refine bw_rsq_exact (b0 := b0 z) (b1 := b1 z) (fun t ht => ?_) (hvar z)
  simp only [bw_ksSample, Finset.mem_filter, Finset.mem_Ico] at ht
  rw [hlaw t ht.1.1 ht.1.2, (eq_17_12 b0 b1 _ _).1, ht.2]

/-- HM, Algorithm 9.3.1: the hypotheses of `alg_9_3_1_consistent_of_exact` hold for the
simulator in which capital follows the perceived law itself (exact aggregation, as for the
representative agent): with `γ₀ = 0`, `γ₁ = 1/2`, `K₀ = e` and the sample `{0, 1}`, the
coefficients `(0, 1/2)` are a fixed point of the update. -/
theorem alg_9_3_1_fixed_point_instance :
    bw_ksConsistent (fun b0 b1 t => (fun K => bw_ksLaw b0 b1 () K)^[t] (exp 1)) (fun _ => ())
      0 2 (fun _ => 0) (fun _ => 1 / 2) := by
  refine (alg_9_3_1_consistent_of_exact (fun t _ _ => ?_) ?_).1
  · simp only [Function.iterate_succ_apply']
  · have hs : bw_ksSample (fun _ => ()) 0 2 () = {0, 1} := by decide
    rw [hs]
    simp [bw_mean, bw_ksLaw]
    norm_num

/-- HM, Algorithm 9.3.1, Step 8, p. 493: a fixed point of the update need not be an exact
law. If the simulated path does not depend on the coefficients and `ln K_t = t²`
(`t = 0, 1, 2, 3`), the OLS coefficients are a fixed point, but they do not reproduce the path
on the sample: hence the goodness-of-fit test of Step 8. -/
theorem ks_fixed_point_not_exact :
    ∃ (sim : (Unit → ℝ) → (Unit → ℝ) → ℕ → ℝ) (b0 b1 : Unit → ℝ),
      bw_ksConsistent sim (fun _ => ()) 0 3 b0 b1 ∧
      ∃ t ∈ bw_ksSample (fun _ => ()) 0 3 (),
        log (sim b0 b1 (t + 1)) ≠ b0 () + b1 () * log (sim b0 b1 t) := by
  set sim : (Unit → ℝ) → (Unit → ℝ) → ℕ → ℝ := fun _ _ t => exp ((t : ℝ) ^ 2)
  set c := bw_ksUpdate sim (fun _ => ()) 0 3 (fun _ => 0) (fun _ => 0)
  refine ⟨sim, c.1, c.2, rfl, ?_⟩
  by_contra! hall
  have hs : ∀ t, t < 3 → t ∈ bw_ksSample (fun _ => ()) 0 3 () := fun t ht => by
    simp [bw_ksSample, ht]
  have e0 := hall 0 (hs 0 (by norm_num))
  have e1 := hall 1 (hs 1 (by norm_num))
  have e2 := hall 2 (hs 2 (by norm_num))
  simp only [sim, log_exp] at e0 e1 e2
  norm_num at e0 e1 e2
  linarith

/-- HM, (9.27), p. 513, corrected: Den Haan's `n`-period forecast `ln K̃_{t′+n}`, started at the
actual `ln K_{t′}` (`x = ln K`) and iterated on the perceived law with the regime of the period
being forecast from, `ln K̃_{t′+n} = γ₀(Z_{t′+n−1}) + γ₁(Z_{t′+n−1}) ln K̃_{t′+n−1}`. -/
noncomputable def dh_tilde {Z : Type*} (γ0 γ1 : Z → ℝ) (zs : ℕ → Z) (x : ℕ → ℝ) (t0 : ℕ) :
    ℕ → ℝ
  | 0 => x t0
  | n + 1 => γ0 (zs (t0 + n)) + γ1 (zs (t0 + n)) * dh_tilde γ0 γ1 zs x t0 n

/-- HM, (9.27b) as printed: the regime index is `Z_{t′+n}`. -/
noncomputable def dh_printed {Z : Type*} (γ0 γ1 : Z → ℝ) (zs : ℕ → Z) (x : ℕ → ℝ) (t0 : ℕ) :
    ℕ → ℝ
  | 0 => x t0
  | n + 1 => γ0 (zs (t0 + n + 1)) + γ1 (zs (t0 + n + 1)) * dh_printed γ0 γ1 zs x t0 n

/-- HM, (9.27a), p. 513: `K̃_{t′} = K_{t′}`. -/
theorem eq_9_27a {Z : Type*} (γ0 γ1 : Z → ℝ) (zs : ℕ → Z) (x : ℕ → ℝ) (t0 : ℕ) :
    dh_tilde γ0 γ1 zs x t0 0 = x t0 := rfl

/-- HM, (9.27b), p. 513, corrected: `ln K̃_{t′+n+1} = γ₀(Z_{t′+n}) + γ₁(Z_{t′+n}) ln K̃_{t′+n}`. -/
theorem eq_9_27b {Z : Type*} (γ0 γ1 : Z → ℝ) (zs : ℕ → Z) (x : ℕ → ℝ) (t0 n : ℕ) :
    dh_tilde γ0 γ1 zs x t0 (n + 1) =
      γ0 (zs (t0 + n)) + γ1 (zs (t0 + n)) * dh_tilde γ0 γ1 zs x t0 n := rfl

/-- HM, p. 512: the first step of the corrected (9.27) is the one-step forecast
`ln K̂_{t′+1} = γ₀(Z_{t′}) + γ₁(Z_{t′}) ln K_{t′}`. -/
theorem eq_9_27_one_step {Z : Type*} (γ0 γ1 : Z → ℝ) (zs : ℕ → Z) (x : ℕ → ℝ) (t0 : ℕ) :
    dh_tilde γ0 γ1 zs x t0 1 = γ0 (zs t0) + γ1 (zs t0) * x t0 := by
  simp [dh_tilde]

/-- HM, (9.27b), p. 513, printed regime index: with the regime switching from good to bad
between `t′` and `t′ + 1`, the printed recursion's first step differs from the one-step
forecast `K̂_{t′+1} = H(K_{t′}, Z_{t′})` of p. 512. -/
theorem eq_9_27b_printed_index :
    let γ0 : Bool → ℝ := fun z => if z then 1 else 0
    let zs : ℕ → Bool := fun t => t = 0
    dh_printed γ0 (fun _ => 0) zs (fun _ => 0) 0 1 ≠
      γ0 (zs 0) + (fun _ => (0 : ℝ)) (zs 0) * 0 := by
  intro γ0 zs
  simp [dh_printed, γ0, zs]

/-- HM, (9.27b), p. 513, printed left-hand side: read literally, `K̃ = γ₀ + γ₁ ln K̃` gives
`K̃_{t′+1} = ln K_{t′+1}` even when the law is exact, and `ln K < K` for every `K > 0`, so the
printed recursion never reproduces the capital path; the left-hand side should be `ln K̃`. -/
theorem eq_9_27b_printed_lhs {K : ℝ} (hK : 0 < K) : log K < K := by
  have := log_le_sub_one_of_pos hK
  linarith

/-- HM, p. 515: if the one-step errors are at most `ε`,
`|ln K_{t+1} − γ₀(Z_t) − γ₁(Z_t) ln K_t| ≤ ε`, and `|γ₁(Z)| ≤ g`, the `n`-period forecast
error is at most `ε Σ_{j<n} gʲ`: errors accumulate with the horizon. -/
theorem dh_error_bound {Z : Type*} {γ0 γ1 : Z → ℝ} {zs : ℕ → Z} {x : ℕ → ℝ} {ε g : ℝ}
    (hε : ∀ t, |x (t + 1) - (γ0 (zs t) + γ1 (zs t) * x t)| ≤ ε) (hg0 : 0 ≤ g)
    (hg : ∀ z, |γ1 z| ≤ g) (t0 n : ℕ) :
    |dh_tilde γ0 γ1 zs x t0 n - x (t0 + n)| ≤ ε * ∑ j ∈ range n, g ^ j := by
  induction n with
  | zero => simp [dh_tilde]
  | succ n ih =>
    have e : dh_tilde γ0 γ1 zs x t0 (n + 1) - x (t0 + (n + 1)) =
        γ1 (zs (t0 + n)) * (dh_tilde γ0 γ1 zs x t0 n - x (t0 + n)) -
          (x (t0 + n + 1) - (γ0 (zs (t0 + n)) + γ1 (zs (t0 + n)) * x (t0 + n))) := by
      rw [eq_9_27b, ← add_assoc]; ring
    have hs : ∑ j ∈ range (n + 1), g ^ j = 1 + g * ∑ j ∈ range n, g ^ j := by
      rw [sum_range_succ', mul_sum]; simp only [pow_succ, pow_zero]
      rw [add_comm]; congr 1; exact sum_congr rfl fun j _ => by ring
    rw [e, hs]
    calc _ ≤ |γ1 (zs (t0 + n)) * (dh_tilde γ0 γ1 zs x t0 n - x (t0 + n))| +
          |x (t0 + n + 1) - (γ0 (zs (t0 + n)) + γ1 (zs (t0 + n)) * x (t0 + n))| := abs_sub _ _
      _ ≤ g * (ε * ∑ j ∈ range n, g ^ j) + ε := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul (hg _) ih (abs_nonneg _) hg0) (hε _)
      _ = ε * (1 + g * ∑ j ∈ range n, g ^ j) := by ring

/-- HM, p. 515: with `0 ≤ g < 1` and `ε ≥ 0`, the accumulated error bound never exceeds
`ε/(1 − g)`. -/
theorem dh_error_le {ε g : ℝ} (hε : 0 ≤ ε) (hg0 : 0 ≤ g) (hg1 : g < 1) (n : ℕ) :
    ε * ∑ j ∈ range n, g ^ j ≤ ε / (1 - g) := by
  have hpos : 0 < 1 - g := by linarith
  have hs : ∑ j ∈ range n, g ^ j ≤ 1 / (1 - g) := by
    rw [le_div_iff₀ hpos, mul_comm, mul_neg_geom_sum]
    linarith [pow_nonneg hg0 n]
  calc ε * ∑ j ∈ range n, g ^ j ≤ ε * (1 / (1 - g)) := mul_le_mul_of_nonneg_left hs hε
    _ = ε / (1 - g) := by ring

/-- HM, p. 515 ("the errors do not increase significantly beyond `n = 25`"): beyond horizon `m`
the error bound grows by at most `εgᵐ/(1 − g)`. -/
theorem dh_bound_saturates {ε g : ℝ} (hε : 0 ≤ ε) (hg0 : 0 ≤ g) (hg1 : g < 1) (m k : ℕ) :
    ε * ∑ j ∈ range (m + k), g ^ j - ε * ∑ j ∈ range m, g ^ j ≤ ε * g ^ m / (1 - g) := by
  rw [sum_range_add, mul_add, add_sub_cancel_left]
  have e : ∑ j ∈ range k, g ^ (m + j) = g ^ m * ∑ j ∈ range k, g ^ j := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => pow_add _ _ _
  rw [e, ← mul_assoc, mul_comm ε, mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (dh_error_le hε hg0 hg1 k) (pow_nonneg hg0 m)

end HM.DistributionDynamics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The household problem with a perceived law of motion (HM (9.11), Algorithms 9.3.1, 9.4.1)

Heer and Maußner (HM), §9.3.1, pp. 491–495, and §9.4.2, pp. 508–509. In Step 4 of
Algorithms 9.3.1 and 9.4.1 the household solves the Bellman equation (9.11)
`v(ε, a, K) = max_{a′} u(c) + β Σ_{ε′} π(ε′|ε) v(ε′, a′, K′(K))` on a grid
`(ε, aᵢ, K_j)`; the perceived next-period capital `K′ = e^{γ₀+γ₁ ln K_j}` is generally not a
grid point and `v(·, ·, K′)` is evaluated by linear interpolation between the neighbouring
`K` nodes (p. 494).

* `pb_T`: the Bellman operator `(Tv)(s) = max_{a ∈ C(s)} R(s, a) + β Σ_{s′} P(s, a, s′)v(s′)`
  on functions of a finite state set, for any nonnegative weights `P` summing to one.
* `pb_T_dist_le`, `pb_T_contracting`: `T` is a `β`-contraction in the sup norm, so (9.11) has a
  unique solution and value function iteration converges to it from every initial guess,
  e.g. the "consume current income forever" guess of p. 494 (`pb_vfi_converges`).
* `pb_interpKernel`, `pb_interpKernel_nonneg`, `pb_interpKernel_sum`: the continuation weights
  of Step 4, `P((ε, i, j), k, (ε′, i′, j′)) = π(ε′|ε)·[i′ = k]·w_{j′}(K′(ε, j))`, with
  `w` the linear-interpolation (lottery) weights of `K′` between grid nodes (Ch 8's
  `lotteryWeight`), are nonnegative and sum to one, so linear interpolation in `K` preserves
  the contraction (`alg_9_3_1_step4_contraction`). With `ε` replaced by the pair `(Z, ε)` and
  `K′` depending on `Z`, this is Step 4 of Algorithm 9.4.1 with the law (9.26).

The book gives no convergence statement for Step 4; it refers to the methods of Part I.
-/

namespace HM.DistributionDynamics

open Finset

variable {S A : Type*} [Fintype S]

/-- The Bellman operator `(Tv)(s) = max_{a ∈ C(s)} R(s, a) + β Σ_{s′} P(s, a, s′) v(s′)` on a
finite state set with nonempty choice sets `C(s)` (HM, (9.11), p. 491). -/
noncomputable def pb_T (C : S → Finset A) (hC : ∀ s, (C s).Nonempty) (R : S → A → ℝ)
    (P : S → A → S → ℝ) (β : ℝ) (v : S → ℝ) : S → ℝ :=
  fun s => (C s).sup' (hC s) fun a => R s a + β * ∑ s', P s a s' * v s'

omit [Fintype S] in
/-- Maxima over a nonempty finite set differ by at most the largest pointwise difference. -/
theorem pb_sup'_sub {s : Finset A} (h : s.Nonempty) {f g : A → ℝ} {M : ℝ}
    (hfg : ∀ a ∈ s, |f a - g a| ≤ M) : |s.sup' h f - s.sup' h g| ≤ M := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le h _ fun a ha => ?_
    have := (abs_sub_le_iff.1 (hfg a ha)).1
    linarith [Finset.le_sup' g ha]
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le h _ fun a ha => ?_
    have := (abs_sub_le_iff.1 (hfg a ha)).2
    linarith [Finset.le_sup' f ha]

/-- HM, (9.11): with nonnegative continuation weights summing to one and `β ≥ 0`, the Bellman
operator satisfies `‖Tv − Tw‖ ≤ β‖v − w‖` in the sup norm. -/
theorem pb_T_dist_le {C : S → Finset A} (hC : ∀ s, (C s).Nonempty) (R : S → A → ℝ)
    {P : S → A → S → ℝ} (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1)
    {β : ℝ} (hβ : 0 ≤ β) (v w : S → ℝ) :
    dist (pb_T C hC R P β v) (pb_T C hC R P β w) ≤ β * dist v w := by
  refine (dist_pi_le_iff (mul_nonneg hβ dist_nonneg)).2 fun s => ?_
  rw [Real.dist_eq]
  refine pb_sup'_sub (hC s) fun a _ => ?_
  have hsum : |∑ s', P s a s' * v s' - ∑ s', P s a s' * w s'| ≤ dist v w := by
    rw [← sum_sub_distrib]
    calc |∑ s', (P s a s' * v s' - P s a s' * w s')|
        ≤ ∑ s', |P s a s' * v s' - P s a s' * w s'| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ s', P s a s' * dist v w := by
          refine sum_le_sum fun s' _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hP0 s a s'), ← Real.dist_eq]
          exact mul_le_mul_of_nonneg_left (dist_le_pi_dist v w s') (hP0 s a s')
      _ = dist v w := by rw [← sum_mul, hP1, one_mul]
  have e : R s a + β * ∑ s', P s a s' * v s' - (R s a + β * ∑ s', P s a s' * w s') =
      β * (∑ s', P s a s' * v s' - ∑ s', P s a s' * w s') := by ring
  rw [e, abs_mul, abs_of_nonneg hβ]
  exact mul_le_mul_of_nonneg_left hsum hβ

/-- HM, (9.11): for `0 ≤ β < 1` the Bellman operator is a contraction with modulus `β`. -/
theorem pb_T_contracting {C : S → Finset A} (hC : ∀ s, (C s).Nonempty) (R : S → A → ℝ)
    {P : S → A → S → ℝ} (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith ⟨β, hβ0⟩ (pb_T C hC R P β) :=
  ⟨NNReal.coe_lt_coe.1 (by rw [NNReal.coe_one]; exact hβ1),
    LipschitzWith.of_dist_le_mul fun v w => pb_T_dist_le hC R hP0 hP1 hβ0 v w⟩

/-- HM, (9.11), Step 4 of Algorithms 9.3.1 and 9.4.1: the Bellman equation has a unique
solution `v*`, and value function iteration converges to it from every initial guess `v₀`. -/
theorem pb_vfi_converges {C : S → Finset A} (hC : ∀ s, (C s).Nonempty) (R : S → A → ℝ)
    {P : S → A → S → ℝ} (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃! vs : S → ℝ, pb_T C hC R P β vs = vs ∧
      ∀ v₀, Filter.Tendsto (fun n => (pb_T C hC R P β)^[n] v₀) Filter.atTop (nhds vs) := by
  have hc := pb_T_contracting hC R hP0 hP1 hβ0 hβ1
  refine ⟨ContractingWith.fixedPoint _ hc, ⟨ContractingWith.fixedPoint_isFixedPt hc,
    fun v₀ => ContractingWith.tendsto_iterate_fixedPoint hc v₀⟩, fun w hw => ?_⟩
  exact ContractingWith.fixedPoint_unique hc hw.1

variable {E : Type*} [Fintype E] {m nK : ℕ}

/-- HM, p. 494: the continuation weights of Step 4 of Algorithm 9.3.1 on states
`(ε, aᵢ, K_j)` with choice `a′ = a_k`: `π(ε′|ε)·[i′ = k]·w_{j′}(K′(ε, j))`, where `w` are the
linear-interpolation weights of `K′ = K′(ε, j)` between the nodes `K_{J(ε, j)}` and
`K_{J(ε, j)+1}` of the capital grid `Kg`. -/
noncomputable def pb_interpKernel (pr : E → E → ℝ) (Kg : ℕ → ℝ) (J : E → Fin (nK + 2) → ℕ)
    (Kp : E → Fin (nK + 2) → ℝ) :
    E × Fin m × Fin (nK + 2) → Fin m → E × Fin m × Fin (nK + 2) → ℝ :=
  fun s k s' => pr s.1 s'.1 * (if s'.2.1 = k then 1 else 0) *
    HM.StationaryDistributions.lotteryWeight Kg (J s.1 s.2.2) (Kp s.1 s.2.2) s'.2.2

omit [Fintype E] in
/-- HM, p. 494: the interpolation weights are nonnegative when `π` is and `K′` lies in its
cell of the capital grid. -/
theorem pb_interpKernel_nonneg {pr : E → E → ℝ} (hpr0 : ∀ e e', 0 ≤ pr e e') {Kg : ℕ → ℝ}
    (hK : StrictMono Kg) {J : E → Fin (nK + 2) → ℕ} {Kp : E → Fin (nK + 2) → ℝ}
    (hcell : ∀ e j, Kg (J e j) ≤ Kp e j ∧ Kp e j ≤ Kg (J e j + 1))
    (s : E × Fin m × Fin (nK + 2)) (k : Fin m) (s' : E × Fin m × Fin (nK + 2)) :
    0 ≤ pb_interpKernel pr Kg J Kp s k s' := by
  unfold pb_interpKernel
  refine mul_nonneg (mul_nonneg (hpr0 _ _) (by split_ifs <;> norm_num)) ?_
  exact HM.StationaryDistributions.lottery_nonneg (hK (Nat.lt_add_one _))
    (hcell _ _).1 (hcell _ _).2 _

/-- HM, p. 494: the interpolation weights sum to one when `π` is row-stochastic and every cell
index is at most `nK`. -/
theorem pb_interpKernel_sum {pr : E → E → ℝ} (hpr1 : ∀ e, ∑ e', pr e e' = 1) {Kg : ℕ → ℝ}
    (hK : StrictMono Kg) {J : E → Fin (nK + 2) → ℕ} (hJ : ∀ e j, J e j ≤ nK)
    (Kp : E → Fin (nK + 2) → ℝ) (s : E × Fin m × Fin (nK + 2)) (k : Fin m) :
    ∑ s', pb_interpKernel pr Kg J Kp s k s' = 1 := by
  have hw : ∑ j' : Fin (nK + 2),
      HM.StationaryDistributions.lotteryWeight Kg (J s.1 s.2.2) (Kp s.1 s.2.2) j' = 1 := by
    rw [Fin.sum_univ_eq_sum_range
      (fun j => HM.StationaryDistributions.lotteryWeight Kg (J s.1 s.2.2) (Kp s.1 s.2.2) j)]
    exact HM.StationaryDistributions.lottery_sum_one (hK (Nat.lt_add_one _)).ne
      (by have := hJ s.1 s.2.2; omega)
  simp only [pb_interpKernel, Fintype.sum_prod_type]
  have hi : ∀ e', ∑ i' : Fin m, ∑ j' : Fin (nK + 2), pr s.1 e' * (if i' = k then 1 else 0) *
      HM.StationaryDistributions.lotteryWeight Kg (J s.1 s.2.2) (Kp s.1 s.2.2) j' =
      pr s.1 e' := fun e' => by
    simp only [← mul_sum, hw, mul_one, mul_ite, mul_zero, sum_ite_eq', mem_univ,
      ↓reduceIte]
  simp only [hi, hpr1]

/-- HM, Algorithm 9.3.1, Step 4, p. 494 (and Algorithm 9.4.1 with `ε` replaced by `(Z, ε)`):
with the perceived next-period capital `K′` interpolated linearly on the capital grid, the
Bellman operator of (9.11) on the grid `(ε, aᵢ, K_j)` is a `β`-contraction; hence it has a
unique fixed point and value function iteration converges. -/
theorem alg_9_3_1_step4_contraction {pr : E → E → ℝ} (hpr0 : ∀ e e', 0 ≤ pr e e')
    (hpr1 : ∀ e, ∑ e', pr e e' = 1) {Kg : ℕ → ℝ} (hK : StrictMono Kg)
    {J : E → Fin (nK + 2) → ℕ} (hJ : ∀ e j, J e j ≤ nK) {Kp : E → Fin (nK + 2) → ℝ}
    (hcell : ∀ e j, Kg (J e j) ≤ Kp e j ∧ Kp e j ≤ Kg (J e j + 1))
    {C : E × Fin m × Fin (nK + 2) → Finset (Fin m)} (hC : ∀ s, (C s).Nonempty)
    (R : E × Fin m × Fin (nK + 2) → Fin m → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃! vs, pb_T C hC R (pb_interpKernel pr Kg J Kp) β vs = vs ∧
      ∀ v₀, Filter.Tendsto (fun n => (pb_T C hC R (pb_interpKernel pr Kg J Kp) β)^[n] v₀)
        Filter.atTop (nhds vs) :=
  pb_vfi_converges hC R (pb_interpKernel_nonneg hpr0 hK hcell)
    (pb_interpKernel_sum hpr1 hK hJ Kp) hβ0 hβ1

end HM.DistributionDynamics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Guessing a finite time path for the factor prices (HM §9.3.2, Algorithm 9.3.2)

Heer and Maußner (HM), §9.3.2, pp. 500–505 (Ríos-Rull's method).

* Step 4, backward induction (9.19): from the terminal value `v_T` (the new stationary value
  function), `v_t = T_t v_{t+1}` for `t = T − 1, …, 0`, where `T_t` is the Bellman operator at
  the guessed period-`t` prices (`ps_value`, `eq_9_19`, `ps_value_terminal`); the path is
  uniquely determined (`alg_9_3_2_step4_unique`), and if the prices are at their stationary
  values in every period, `v_t = v_T` throughout (`alg_9_3_2_stationary`).
* Step 5, forward simulation: the distribution path `f_{t+1} = f_t Q_t` with the period-`t`
  lottery kernels of Ch 8 preserves mass, and `K_{t+1}` is the mean of the assets chosen in `t`
  (`alg_9_3_2_step5`).
* Step 6, the damped (tâtonnement) update `Kⁱ = (1 − φ)Kⁱ⁻¹ + φK̃ⁱ` on the interior periods
  `t = 1, …, T − 1`, p. 503 (`ps_damp`): its fixed points are exactly the paths reproduced by the
  simulation (`p503_damped_fixed_iff`); if the guess-to-simulation map `Φ` is a sup-norm
  contraction with modulus `q < 1`, the damped map is one with modulus `1 − φ(1 − q)`
  (`ps_damp_dist_le`) and the iteration converges to the unique consistent path
  (`ps_damp_converges`). Damping can make a non-convergent iteration converge
  (`ps_damping_example`). The book states no convergence claim for Algorithm 9.3.2.
-/

namespace HM.DistributionDynamics

open Finset Matrix

variable {X : Type*}

/-- Backward induction from the terminal value `v_T`: `ps_back k` is the value `k` periods
before `T`. -/
def ps_back (Tt : ℕ → X → X) (T : ℕ) (vT : X) : ℕ → X
  | 0 => vT
  | k + 1 => Tt (T - (k + 1)) (ps_back Tt T vT k)

/-- HM, Algorithm 9.3.2, Step 4, p. 502: the period-`t` value function of the backward
induction (9.19), `v_t = ps_back (T − t)`. -/
def ps_value (Tt : ℕ → X → X) (T : ℕ) (vT : X) (t : ℕ) : X := ps_back Tt T vT (T - t)

/-- HM, Algorithm 9.3.2, Step 4: the recursion starts at the stationary value, `v_T = v_T`. -/
theorem ps_value_terminal (Tt : ℕ → X → X) (T : ℕ) (vT : X) : ps_value Tt T vT T = vT := by
  simp [ps_value, ps_back]

/-- HM, (9.19), p. 502: `v_t = T_t v_{t+1}` for `t < T`, with `T_t` the Bellman operator at the
period-`t` prices `(r_t, w_t, b_t, τ_t)`. -/
theorem eq_9_19 (Tt : ℕ → X → X) {T t : ℕ} (vT : X) (ht : t < T) :
    ps_value Tt T vT t = Tt t (ps_value Tt T vT (t + 1)) := by
  have e : T - t = (T - (t + 1)) + 1 := by omega
  rw [ps_value, e, ps_back]
  congr 1
  omega

/-- HM, Algorithm 9.3.2, Step 4: the backward induction determines the value functions: any
path with `v_T` given and `v_t = T_t v_{t+1}` for `t < T` is `ps_value`. -/
theorem alg_9_3_2_step4_unique (Tt : ℕ → X → X) {T : ℕ} (vT : X) {v : ℕ → X} (hT : v T = vT)
    (hv : ∀ t, t < T → v t = Tt t (v (t + 1))) : ∀ t, t ≤ T → v t = ps_value Tt T vT t := by
  have key : ∀ k, k ≤ T → v (T - k) = ps_back Tt T vT k := by
    intro k
    induction k with
    | zero => intro _; simpa [ps_back] using hT
    | succ k ih =>
      intro hk
      have e : T - k = T - (k + 1) + 1 := by omega
      rw [hv _ (by omega), ← e, ih (by omega), ps_back]
  intro t ht
  have := key (T - t) (by omega)
  rwa [show T - (T - t) = t by omega] at this

/-- HM, p. 502: if the guessed prices equal the stationary prices in every period (`T_t = T*`)
and `v_T` is the stationary value function (`T* v_T = v_T`), the backward induction stays at
`v_T` in every period. -/
theorem alg_9_3_2_stationary {Ts : X → X} {T : ℕ} {vT : X} (hfix : Ts vT = vT) (t : ℕ) :
    ps_value (fun _ => Ts) T vT t = vT := by
  unfold ps_value
  generalize T - t = k
  induction k with
  | zero => rfl
  | succ k ih => simp only [ps_back, ih, hfix]

variable {E : Type*} [Fintype E] {n : ℕ}

/-- HM, Algorithm 9.3.2, Step 5, p. 502: simulating the distribution forward with the lottery
kernels `Q_t` of the period-`t` policies (Ch 8, Algorithm 8.4.3), `f_{t+1} = f_t Q_t`, keeps
total mass `Σ f_t = Σ f₀` and gives `K_{t+1} = Σ f_t(ε, aᵢ) a′_t(ε, aᵢ)`. -/
theorem alg_9_3_2_step5 {pr : E → E → ℝ} (hpr1 : ∀ e, ∑ e', pr e e' = 1) {a : ℕ → ℝ}
    (ha : StrictMono a) {σ : ℕ → E → ℕ → ℝ} {J : ℕ → E → ℕ → ℕ}
    (hJ : ∀ t e (i : Fin (n + 2)), J t e i ≤ n) {f : ℕ → E × Fin (n + 2) → ℝ}
    (hf : ∀ t, f (t + 1) = f t ᵥ* HM.StationaryDistributions.lotteryKernel pr a (σ t) (J t)) :
    ∀ t, (∑ x, f t x = ∑ x, f 0 x) ∧ ∑ z, f (t + 1) z * a z.2 = ∑ x, f t x * σ t x.1 x.2 := by
  intro t
  refine ⟨?_, ?_⟩
  · induction t with
    | zero => rfl
    | succ t ih => rw [hf, HM.StationaryDistributions.alg_8_4_3_mass hpr1 ha (hJ t), ih]
  · rw [hf, HM.StationaryDistributions.alg_8_4_3_mean hpr1 ha (hJ t)]

/-- HM, p. 503: the damped update of the interior capital path `(K₁, …, K_{T−1})`,
`Kⁱ = (1 − φ)Kⁱ⁻¹ + φK̃ⁱ`, where `K̃ⁱ = Φ(Kⁱ⁻¹)` is the path simulated under the guess. -/
def ps_damp {m : ℕ} (φ : ℝ) (Φ : (Fin m → ℝ) → Fin m → ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun t => (1 - φ) * x t + φ * Φ x t

/-- HM, p. 503: for `φ ≠ 0` a path is a fixed point of the damped update iff the simulation
reproduces it, `K̃ = K`. -/
theorem p503_damped_fixed_iff {m : ℕ} {φ : ℝ} (hφ : φ ≠ 0) (Φ : (Fin m → ℝ) → Fin m → ℝ)
    (x : Fin m → ℝ) : ps_damp φ Φ x = x ↔ Φ x = x := by
  constructor
  · intro h
    funext t
    have ht := congrFun h t
    simp only [ps_damp] at ht
    have : φ * (Φ x t - x t) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hφ
    · linarith
  · intro h
    funext t
    simp only [ps_damp, h]
    ring

/-- HM, p. 503: if `Φ` is `q`-Lipschitz in the sup norm and `0 ≤ φ ≤ 1`, the damped update is
`(1 − φ + φq)`-Lipschitz. -/
theorem ps_damp_dist_le {m : ℕ} {φ q : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (hq : 0 ≤ q)
    {Φ : (Fin m → ℝ) → Fin m → ℝ} (hΦ : ∀ x y, dist (Φ x) (Φ y) ≤ q * dist x y)
    (x y : Fin m → ℝ) : dist (ps_damp φ Φ x) (ps_damp φ Φ y) ≤ (1 - φ + φ * q) * dist x y := by
  have h1 : 0 ≤ 1 - φ := by linarith
  refine (dist_pi_le_iff (mul_nonneg (by nlinarith) dist_nonneg)).2 fun t => ?_
  rw [Real.dist_eq]
  have e : ps_damp φ Φ x t - ps_damp φ Φ y t = (1 - φ) * (x t - y t) + φ * (Φ x t - Φ y t) := by
    simp only [ps_damp]; ring
  rw [e]
  have hx : |x t - y t| ≤ dist x y := by rw [← Real.dist_eq]; exact dist_le_pi_dist x y t
  have hΦt : |Φ x t - Φ y t| ≤ q * dist x y := by
    rw [← Real.dist_eq]; exact (dist_le_pi_dist _ _ t).trans (hΦ x y)
  calc |(1 - φ) * (x t - y t) + φ * (Φ x t - Φ y t)|
      ≤ |(1 - φ) * (x t - y t)| + |φ * (Φ x t - Φ y t)| := abs_add_le _ _
    _ = (1 - φ) * |x t - y t| + φ * |Φ x t - Φ y t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg hφ0]
    _ ≤ (1 - φ) * dist x y + φ * (q * dist x y) :=
        add_le_add (mul_le_mul_of_nonneg_left hx h1) (mul_le_mul_of_nonneg_left hΦt hφ0)
    _ = (1 - φ + φ * q) * dist x y := by ring

/-- HM, p. 503: if the guess-to-simulation map `Φ` is a sup-norm contraction (`q < 1`) and
`0 < φ ≤ 1`, the damped iteration converges from every initial guess to the unique path with
`Φ(K) = K`, the transition path consistent with the simulation. -/
theorem ps_damp_converges {m : ℕ} {φ q : ℝ} (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q < 1) {Φ : (Fin m → ℝ) → Fin m → ℝ} (hΦ : ∀ x y, dist (Φ x) (Φ y) ≤ q * dist x y) :
    ∃! K : Fin m → ℝ, Φ K = K ∧
      ∀ K₀, Filter.Tendsto (fun i => (ps_damp φ Φ)^[i] K₀) Filter.atTop (nhds K) := by
  have hm0 : 0 ≤ 1 - φ + φ * q := by nlinarith
  have hm1 : 1 - φ + φ * q < 1 := by nlinarith
  have hc : ContractingWith ⟨1 - φ + φ * q, hm0⟩ (ps_damp φ Φ) :=
    ⟨NNReal.coe_lt_coe.1 (by rw [NNReal.coe_one]; exact hm1),
      LipschitzWith.of_dist_le_mul fun x y => ps_damp_dist_le hφ0.le hφ1 hq0 hΦ x y⟩
  refine ⟨ContractingWith.fixedPoint _ hc, ⟨(p503_damped_fixed_iff hφ0.ne' Φ _).1
    (ContractingWith.fixedPoint_isFixedPt hc),
    fun K₀ => ContractingWith.tendsto_iterate_fixedPoint hc K₀⟩, fun K hK => ?_⟩
  exact ContractingWith.fixedPoint_unique hc ((p503_damped_fixed_iff hφ0.ne' Φ K).2 hK.1)

/-- HM, p. 503: damping can be essential. For `Φ(K) = −K` (modulus one) the undamped iteration
alternates between `K₀` and `−K₀` and does not converge for `K₀ ≠ 0`, while the damped update
with `φ = 1/2` reaches the consistent path `0` in one step. -/
theorem ps_damping_example {m : ℕ} (K₀ : Fin m → ℝ) :
    (∀ i : ℕ, (fun K : Fin m → ℝ => -K)^[2 * i + 1] K₀ = -K₀) ∧
      ps_damp (1 / 2) (fun K => -K) K₀ = 0 := by
  refine ⟨fun i => ?_, ?_⟩
  · induction i with
    | zero => simp
    | succ i ih =>
      rw [show 2 * (i + 1) + 1 = 2 + (2 * i + 1) by ring, Function.iterate_add_apply, ih]
      simp
  · funext t
    simp only [ps_damp, Pi.neg_apply, Pi.zero_apply]
    ring

end HM.DistributionDynamics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Aggregate uncertainty: the Krusell–Smith economy (HM §9.4)

Heer and Maußner (HM), §9.4, pp. 505–517. The joint process of aggregate technology
`Z ∈ {Z^g, Z^b}` and employment `ε ∈ {e, u}` is a Markov chain `p_{(Z,ε),(Z′,ε′)}` on four
states; here `ε = true` is employment and `ε = false` unemployment.

* (9.20)–(9.21): Cobb–Douglas prices with technology `Z`; factor payments exhaust
  `Y − δK` (`eq_9_21_factor_income`).
* Footnote 21, p. 508: `p_{ZZ′}` is the sum of either ROW of the `(Z, Z′)` block of `Γ`
  (`fn21_row`); the sum of all four elements of the block, as printed, is `2p_{ZZ′}`
  (`fn21_block_sum`), never `p_{ZZ′}` unless it is zero (`fn21_printed`).
* (9.24) and the law of large numbers, p. 508: `ar_nextU` is next period's unemployment rate
  among agents who move from `Z` to `Z′`; the masses add to one (`eq_9_24_mass`); under (9.24)
  unemployment is `u_{Z_t}` along every technology path started at `u_{Z_0}`
  (`eq_9_24_path`), so aggregate employment depends on `Z` only (footnote 22).
* Calibration, pp. 513–514: with unemployed agents staying unemployed from good to bad times,
  (9.24) gives `p_{(g,e),(b,e)}/p_{gb} = (1 − u_b)/(1 − u_g)` (`ks_calib_gb`); with employed
  agents staying employed from bad to good times, `p_{(b,u),(g,u)}/p_{bg} = u_g/u_b`
  (`ks_calib_bg`); both are probabilities iff `u_g ≤ u_b` (`ks_calib_feasible`).
* The printed employment matrices, p. 513: the second row of `Γ(ε′|Z^g, Z^g)` sums to `1.0073`
  (`ks_good_row_printed`); the stated `u_g = 3.86%` follows from `p_ue = 0.9581`, i.e.
  `p_uu = 0.0419` (`ks_ug`), not from `p_uu = 0.0492` (`ks_ug_printed`); `u_b = 10.73%`
  (`ks_ub`); (9.28) has mean duration five years (`eq_9_28_duration`).
* `ks_chain`: the full four-state chain of the corrected calibration, row-stochastic and
  satisfying (9.24) for all four `(Z, Z′)` (`ks_chain_stochastic`, `ks_chain_restriction`).
* p. 510: the initial capital stock is computed from "`1/β − δ = α(L/K)^{1−α}`"; with the
  steady-state Euler equation `1/β = 1 + r`, `r = α(L/K)^{1−α} − δ`, the left side is
  `1/β − 1 + δ`; both hold only if `δ = 1/2` (`p510_initial_K_printed`), and at the book's
  calibration the printed rule gives `K < L = 0.95` while the correct one gives `K > 2.4`
  (`p510_initial_K_values`), against a simulated mean `K̄ = 4.30`.
-/

namespace HM.DistributionDynamics

open Real

/-- HM, (9.20)–(9.21), p. 506: with technology `Z`, `w = Z(1 − α)(K/L)^α`,
`r = Zα(L/K)^{1−α} − δ`, factor payments exhaust output net of depreciation,
`wL + (r + δ)K = ZK^αL^{1−α}`. -/
theorem eq_9_21_factor_income {Z α δ K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    Z * tm_w α K L * L + (Z * α * (L / K) ^ (1 - α) - δ + δ) * K =
      Z * (K ^ α * L ^ (1 - α)) := by
  have h := ex_9_3_1_factor_income (α := α) (δ := 0) hK hL
  unfold tm_r at h
  rw [← h]
  ring

variable {Z : Type*}

/-- HM, footnote 21, p. 508: if the rows of each `(Z, Z′)` block sum to `p_{ZZ′}` (employment
transitions conditional on `(Z, Z′)`), then `p_{ZZ′}` is the sum of either row of the block. -/
theorem fn21_row {p : Z × Bool → Z × Bool → ℝ} {pZ : Z → Z → ℝ}
    (hblock : ∀ z ε z', p (z, ε) (z', true) + p (z, ε) (z', false) = pZ z z') (z z' : Z)
    (ε : Bool) : pZ z z' = p (z, ε) (z', true) + p (z, ε) (z', false) := (hblock z ε z').symm

/-- HM, footnote 21, p. 508: the sum of all four elements of the `(Z, Z′)` block is
`2p_{ZZ′}`. -/
theorem fn21_block_sum {p : Z × Bool → Z × Bool → ℝ} {pZ : Z → Z → ℝ}
    (hblock : ∀ z ε z', p (z, ε) (z', true) + p (z, ε) (z', false) = pZ z z') (z z' : Z) :
    p (z, true) (z', true) + p (z, true) (z', false) + p (z, false) (z', true) +
      p (z, false) (z', false) = 2 * pZ z z' := by
  linarith [hblock z true z', hblock z false z']

/-- HM, footnote 21, p. 508, printed: "`p_{Z^gZ^g}` is equal to the sum of the elements in the
upper left `2 × 2` submatrix of `Γ`" is false whenever `p_{Z^gZ^g} ≠ 0`; with (9.28),
`p_{gg} = 0.8`, the block sums to `1.6`. -/
theorem fn21_printed {p : Z × Bool → Z × Bool → ℝ} {pZ : Z → Z → ℝ}
    (hblock : ∀ z ε z', p (z, ε) (z', true) + p (z, ε) (z', false) = pZ z z') {z z' : Z}
    (h : pZ z z' ≠ 0) :
    p (z, true) (z', true) + p (z, true) (z', false) + p (z, false) (z', true) +
      p (z, false) (z', false) ≠ pZ z z' := by
  rw [fn21_block_sum hblock]
  intro h2
  exact h (by linarith)

/-- HM, (9.24), p. 508: the unemployment rate in `t + 1` among agents moving from `Z` to `Z′`
when the rate in `t` is `u`, `u′ = [u p_{(Z,u),(Z′,u)} + (1 − u)p_{(Z,e),(Z′,u)}]/p_{ZZ′}`. -/
noncomputable def ar_nextU (p : Z × Bool → Z × Bool → ℝ) (pZ : Z → Z → ℝ) (u : ℝ) (z z' : Z) :
    ℝ :=
  (u * p (z, false) (z', false) + (1 - u) * p (z, true) (z', false)) / pZ z z'

/-- HM, (9.24): the employment rate in `t + 1` among agents moving from `Z` to `Z′`. -/
noncomputable def ar_nextE (p : Z × Bool → Z × Bool → ℝ) (pZ : Z → Z → ℝ) (u : ℝ) (z z' : Z) :
    ℝ :=
  (u * p (z, false) (z', true) + (1 - u) * p (z, true) (z', true)) / pZ z z'

/-- HM, (9.24): with block rows summing to `p_{ZZ′} ≠ 0`, next period's employment and
unemployment rates add to one. -/
theorem eq_9_24_mass {p : Z × Bool → Z × Bool → ℝ} {pZ : Z → Z → ℝ}
    (hblock : ∀ z ε z', p (z, ε) (z', true) + p (z, ε) (z', false) = pZ z z') {z z' : Z}
    (h : pZ z z' ≠ 0) (u : ℝ) : ar_nextE p pZ u z z' + ar_nextU p pZ u z z' = 1 := by
  unfold ar_nextE ar_nextU
  rw [← add_div, div_eq_one_iff_eq h]
  linear_combination u * hblock z false z' + (1 - u) * hblock z true z'

/-- HM, (9.24), p. 508, and footnote 22: if (9.24) holds for all `Z, Z′`, then along every
technology path `(Z_t)` started at `u_{Z_0}` the law-of-large-numbers unemployment rate is
`u_t = u_{Z_t}` in every period; aggregate employment `1 − u_{Z_t}` is a function of `Z_t`. -/
theorem eq_9_24_path {p : Z × Bool → Z × Bool → ℝ} {pZ : Z → Z → ℝ} {uZ : Z → ℝ}
    (hres : ∀ z z', ar_nextU p pZ (uZ z) z z' = uZ z') (zs : ℕ → Z) {U : ℕ → ℝ}
    (h0 : U 0 = uZ (zs 0)) (hU : ∀ t, U (t + 1) = ar_nextU p pZ (U t) (zs t) (zs (t + 1))) :
    ∀ t, U t = uZ (zs t) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => rw [hU, ih, hres]

/-- HM, p. 514: with all unemployed staying unemployed from good to bad times
(`p_{(g,u),(b,u)} = p_{gb}`), (9.24) for `(Z, Z′) = (g, b)` gives
`p_{(g,e),(b,e)}/p_{gb} = (1 − u_b)/(1 − u_g)`. -/
theorem ks_calib_gb {p : Z × Bool → Z × Bool → ℝ} {pZ : Z → Z → ℝ} {uZ : Z → ℝ} {g b : Z}
    (hu : p (g, false) (b, false) = pZ g b)
    (he : p (g, true) (b, true) + p (g, true) (b, false) = pZ g b) (hp : pZ g b ≠ 0)
    (hug : uZ g ≠ 1) (hres : ar_nextU p pZ (uZ g) g b = uZ b) :
    p (g, true) (b, true) / pZ g b = (1 - uZ b) / (1 - uZ g) := by
  have h1 : 1 - uZ g ≠ 0 := sub_ne_zero.2 (Ne.symm hug)
  unfold ar_nextU at hres
  rw [hu, div_eq_iff hp] at hres
  rw [div_eq_div_iff hp h1]
  have : p (g, true) (b, true) = pZ g b - p (g, true) (b, false) := by linarith
  rw [this]
  linear_combination -hres

/-- HM, p. 514: with all employed staying employed from bad to good times
(`p_{(b,e),(g,u)} = 0`), (9.24) for `(Z, Z′) = (b, g)` gives
`p_{(b,u),(g,u)}/p_{bg} = u_g/u_b`. -/
theorem ks_calib_bg {p : Z × Bool → Z × Bool → ℝ} {pZ : Z → Z → ℝ} {uZ : Z → ℝ} {g b : Z}
    (he : p (b, true) (g, false) = 0) (hp : pZ b g ≠ 0) (hub : uZ b ≠ 0)
    (hres : ar_nextU p pZ (uZ b) b g = uZ g) :
    p (b, false) (g, false) / pZ b g = uZ g / uZ b := by
  unfold ar_nextU at hres
  rw [he, mul_zero, add_zero, div_eq_iff hp] at hres
  rw [div_eq_div_iff hp hub]
  linarith

/-- HM, p. 514: the calibrated conditional probabilities `(1 − u_b)/(1 − u_g)` and `u_g/u_b`
lie in `[0, 1]` iff `u_g ≤ u_b` (for `0 < u_g`, `u_b < 1`). -/
theorem ks_calib_feasible {ug ub : ℝ} (hg0 : 0 < ug) (hb1 : ub < 1) (hg1 : ug < 1)
    (hb0 : 0 < ub) :
    ((1 - ub) / (1 - ug) ≤ 1 ↔ ug ≤ ub) ∧ (ug / ub ≤ 1 ↔ ug ≤ ub) ∧
      0 ≤ (1 - ub) / (1 - ug) ∧ 0 ≤ ug / ub := by
  refine ⟨?_, ?_, div_nonneg (by linarith) (by linarith), div_nonneg hg0.le hb0.le⟩
  · rw [div_le_one (by linarith)]; constructor <;> intro h <;> linarith
  · rw [div_le_one hb0]

/-- HM, p. 513, printed: the second row `(0.9581, 0.0492)` of `Γ(ε′|Z^g, Z^g)` sums to
`1.0073`, not to one. -/
theorem ks_good_row_printed : (0.9581 : ℝ) + 0.0492 = 1.0073 ∧ (0.9581 : ℝ) + 0.0492 ≠ 1 := by
  norm_num

/-- HM, p. 513: the ergodic unemployment rate of `Γ(ε′|Z^g, Z^g)` with `p_eu = 0.0385` and
`p_ue = 0.9581` (so `p_uu = 0.0419`) is `p_eu/(p_eu + p_ue) ∈ (3.86%, 3.865%)`, the stated
`u_g = 3.86%`; the corrected matrix is row-stochastic. -/
theorem ks_ug : (0.0386 : ℝ) < 0.0385 / (0.0385 + 0.9581) ∧
    (0.0385 : ℝ) / (0.0385 + 0.9581) < 0.03865 ∧ (0.9581 : ℝ) + 0.0419 = 1 ∧
    (0.9615 : ℝ) + 0.0385 = 1 := by
  norm_num

/-- HM, p. 513, printed: reading the printed `p_uu = 0.0492` as correct (`p_ue = 0.9508`) gives
`u_g > 3.89%`, not the stated `3.86%`; the misprint is in `p_uu`. -/
theorem ks_ug_printed : (0.0389 : ℝ) < 0.0385 / (0.0385 + (1 - 0.0492)) := by norm_num

/-- HM, p. 513: the ergodic unemployment rate of `Γ(ε′|Z^b, Z^b)` is
`0.0475/(0.0475 + 0.3952) ∈ (10.72%, 10.735%)`, the stated `u_b = 10.73%`. -/
theorem ks_ub : (0.1072 : ℝ) < 0.0475 / (0.0475 + 0.3952) ∧
    (0.0475 : ℝ) / (0.0475 + 0.3952) < 0.10735 ∧ (0.9525 : ℝ) + 0.0475 = 1 ∧
    (0.3952 : ℝ) + 0.6048 = 1 := by
  norm_num

/-- HM, (9.28), p. 513: booms and recessions with persistence `0.8` last `1/(1 − 0.8) = 5`
years on average (Ch 8's `fn22_duration`). -/
theorem eq_9_28_duration :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * (0.8 : ℝ) ^ k * (1 - 0.8)) (1 / (1 - 0.8)) ∧
      (1 : ℝ) / (1 - 0.8) = 5 :=
  ⟨(HM.StationaryDistributions.fn22_duration (by norm_num) (by norm_num)).1, by norm_num⟩

/-- The ergodic unemployment rates of the corrected calibration, `u_g = 385/9966`,
`u_b = 475/4427` (HM, p. 513). -/
noncomputable def ks_u (z : Bool) : ℝ := if z then 385 / 9966 else 475 / 4427

/-- HM, pp. 513–514: the four-state chain of the corrected calibration (`true` = good times /
employed): within a regime `p = 0.8·Γ(ε′|Z, Z)` with the matrices of p. 513 (`p_uu = 0.0419`
in good times); from good to bad times the unemployed stay unemployed and
`p_{(g,e),(b,e)} = 0.2(1 − u_b)/(1 − u_g)`; from bad to good times the employed stay employed
and `p_{(b,u),(g,u)} = 0.2u_g/u_b`. -/
noncomputable def ks_chain : Bool × Bool → Bool × Bool → ℝ := fun x y =>
  match x.1, x.2, y.1, y.2 with
  | true, true, true, true => 0.8 * 0.9615
  | true, true, true, false => 0.8 * 0.0385
  | true, false, true, true => 0.8 * 0.9581
  | true, false, true, false => 0.8 * 0.0419
  | false, true, false, true => 0.8 * 0.9525
  | false, true, false, false => 0.8 * 0.0475
  | false, false, false, true => 0.8 * 0.3952
  | false, false, false, false => 0.8 * 0.6048
  | true, true, false, true => 0.2 * (1 - ks_u false) / (1 - ks_u true)
  | true, true, false, false => 0.2 - 0.2 * (1 - ks_u false) / (1 - ks_u true)
  | true, false, false, true => 0
  | true, false, false, false => 0.2
  | false, true, true, true => 0.2
  | false, true, true, false => 0
  | false, false, true, true => 0.2 - 0.2 * ks_u true / ks_u false
  | false, false, true, false => 0.2 * ks_u true / ks_u false

/-- The technology chain (9.28): `p_{ZZ′} = 0.8` if `Z′ = Z`, `0.2` otherwise. -/
noncomputable def ks_pZ (z z' : Bool) : ℝ := if z = z' then 0.8 else 0.2

/-- HM, pp. 513–514: the corrected Krusell–Smith chain is row-stochastic and its `(Z, Z′)`
blocks have row sums `p_{ZZ′}` of (9.28). -/
theorem ks_chain_stochastic :
    (∀ x y, 0 ≤ ks_chain x y) ∧ (∀ z ε z', ks_chain (z, ε) (z', true) +
      ks_chain (z, ε) (z', false) = ks_pZ z z') ∧
    ∀ x, ∑ y, ks_chain x y = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;> norm_num [ks_chain, ks_u]
  · rintro (_ | _) (_ | _) (_ | _) <;> norm_num [ks_chain, ks_pZ, ks_u]
  · rintro ⟨_ | _, _ | _⟩ <;>
      simp [Fintype.sum_prod_type, ks_chain, ks_u] <;> norm_num

/-- HM, (9.24), pp. 508 and 514: the corrected Krusell–Smith chain satisfies the restriction
(9.24) for all four `(Z, Z′)` with `u_g = 385/9966`, `u_b = 475/4427`; hence (`eq_9_24_path`)
unemployment is `u_{Z_t}` along every technology path. -/
theorem ks_chain_restriction : ∀ z z', ar_nextU ks_chain ks_pZ (ks_u z) z z' = ks_u z' := by
  rintro (_ | _) (_ | _) <;> norm_num [ar_nextU, ks_chain, ks_pZ, ks_u]

/-- HM, p. 510, printed: the equation `1/β − δ = α(L/K)^{1−α}` and the steady-state
conditions `β(1 + r) = 1`, `r = α(L/K)^{1−α} − δ` hold together only if `δ = 1/2`. -/
theorem p510_initial_K_printed {α β δ x : ℝ} (hβ : β ≠ 0) (hprinted : 1 / β - δ = α * x)
    (heuler : β * (1 + (α * x - δ)) = 1) : δ = 1 / 2 := by
  have : 1 + (α * x - δ) = 1 / β := by field_simp; linarith
  linarith

/-- HM, p. 510, with `α = 0.36`, `β = 0.96`, `δ = 0.1`: the printed rule
`K/L = (α/(1/β − δ))^{1/(1−α)}` gives `K/L < 1` (so `K < L = 0.95`), while the steady-state
rule `K/L = (α/(1/β − 1 + δ))^{1/(1−α)}` gives `K/L > 2.54` (so `K > 2.4`), against the
simulated mean `K̄ = 4.30`. -/
theorem p510_initial_K_values :
    (0.36 / (1 / 0.96 - 0.1) : ℝ) ^ (1 / (1 - 0.36) : ℝ) < 1 ∧
      (2.54 : ℝ) < (0.36 / (1 / 0.96 - 1 + 0.1) : ℝ) ^ (1 / (1 - 0.36) : ℝ) := by
  constructor
  · exact rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  · have hb : (1 : ℝ) ≤ 0.36 / (1 / 0.96 - 1 + 0.1) := by norm_num
    calc (2.54 : ℝ) < 0.36 / (1 / 0.96 - 1 + 0.1) := by norm_num
      _ = (0.36 / (1 / 0.96 - 1 + 0.1) : ℝ) ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le hb (by norm_num)

end HM.DistributionDynamics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Applications: costs of business cycles and the income distribution (HM §9.5)

Heer and Maußner (HM), §9.5, pp. 517–540.

İmrohoroğlu (1989a), §9.5.1:
* (9.35) as printed, `[p_uu p_ue; p_eu p_ee] = [0.5 0.5; 0.9565 0.0435]`, has stationary
  unemployment above 65% (`eq_9_35_printed`); with the entries of the second row swapped (as in
  the calibration of p. 493) it is the stated 8% (`eq_9_35_corrected`).
* (9.36) is row-stochastic (`eq_9_36_stochastic`); its exact stationary distribution gives
  unemployment `4.28%` in good and `11.78%` in bad times, as stated, and `8.03%` on average
  (`eq_9_36_stationary`); mean unemployment durations `5/3` periods (10 weeks) and `≈ 2.33`
  periods (14 weeks), and mean phase length 16 periods (24 months) (`eq_9_36_durations`).
* p. 522: average income `0.92 · 1 + 0.08 · 0.25 = 0.94` (`p522_mean_income`).
* The resource identities, pp. 522–524: in a stationary distribution (mean assets constant)
  with budget `a′ = (1 + r(a))a + y − c`, `c̄ = ȳ + mean(r(a)a)` (`p524_budget_mean`): with
  storage `c̄ = ȳ` (`p522_storage_consumption`); with borrowing at `r_b` and lending at `0`,
  `c̄ = ȳ − r_b × (assets borrowed)` (`p524_resource_identity`), and with the book's figures
  `0.940 − 0.01 × 0.510 ∈ [0.9345, 0.9355)`, the printed `c̄ = 0.935` (`p524_numbers`). The
  lottery stationary density keeps mean assets constant (`p522_stationary_mean`).
* The consumption-equivalent welfare measure, pp. 524–525: CRRA utility is homogeneous,
  `W((1 + λ)c) = (1 + λ)^{1−η}W(c)` (`ce_homogeneous`), so the gain `λ` with
  `W((1 + λ)c) = W′` is `(W′/W)^{1/(1−η)} − 1` (`ce_formula`).

Castañeda et al. (1998b), §9.5.2:
* The matrix root `P^{1/n} = VD^{1/n}V⁻¹` of a diagonalisable `P = VDV⁻¹` with nonnegative
  eigenvalues satisfies `(P^{1/n})ⁿ = P` (`eq_9_47_root_pow`) and inherits unit row sums
  (`eq_9_47_root_rowsum`). Footnote 44: it can have negative entries (`fn44_root_negative`), and
  clipping and renormalising it gives a matrix whose square is not `P`
  (`fn44_clipped_not_root`). Mathlib has no real functional calculus for non-symmetric
  matrices; the theorems are stated for the diagonalisable case, which (9.46) is.
* The calibration of pp. 532–533 keeps employment history-independent: the within-regime
  ergodic condition, the good-to-bad and the bad-to-good conditions each give (9.24)
  (`castaneda_within`, `castaneda_gb`, `castaneda_bg`), hence `N_t = N(Z_t)` on every
  technology path (`castaneda_employment_constant`).
* p. 532: `π((u, g)|(u, g)) = 0.4π(g|g)` means unemployment lasts `5/3` periods, 10 weeks
  (`p532_duration`). p. 533: the printed `π₁(ε′|ε)` has first row `(0.9033, 0.09067)` summing
  to `0.99397`; the stated ergodic employment `0.8612` needs `p_eu = 0.0967`
  (`p533_pi1_printed`). (9.46): row 2 sums to `0.99` (`eq_9_46_row_sums`). p. 534:
  "`1/β = 1 + r − δ`" double counts depreciation, since `r` in (9.43) is already net of `δ`
  (`p534_euler_printed`).
-/

namespace HM.DistributionDynamics

open Finset Matrix Real

/-- HM, (9.35), p. 520, printed: with the ordering `[p_uu p_ue; p_eu p_ee]` of (9.34), the
printed matrix `[0.5 0.5; 0.9565 0.0435]` has stationary distribution
`(0.9565, 0.5)/1.4565` over `(u, e)`: unemployment above 65%. -/
theorem eq_9_35_printed :
    vecMul ![0.9565 / (0.5 + 0.9565), 0.5 / (0.5 + 0.9565)]
        (HM.DifferenceEquations.twoState 0.5 0.9565) =
      ![0.9565 / (0.5 + 0.9565), 0.5 / (0.5 + 0.9565)] ∧
    (0.65 : ℝ) < 0.9565 / (0.5 + 0.9565) :=
  ⟨HM.DifferenceEquations.twoState_stationary (by norm_num), by norm_num⟩

/-- HM, (9.35) corrected (as in the calibration of p. 493): `[0.5 0.5; 0.0435 0.9565]` has
stationary unemployment `0.0435/0.5435 ∈ (8.00%, 8.01%)`, the stated 8%. -/
theorem eq_9_35_corrected :
    vecMul ![0.0435 / (0.5 + 0.0435), 0.5 / (0.5 + 0.0435)]
        (HM.DifferenceEquations.twoState 0.5 0.0435) =
      ![0.0435 / (0.5 + 0.0435), 0.5 / (0.5 + 0.0435)] ∧
    (0.08 : ℝ) < 0.0435 / (0.5 + 0.0435) ∧ (0.0435 : ℝ) / (0.5 + 0.0435) < 0.0801 :=
  ⟨HM.DifferenceEquations.twoState_stationary (by norm_num), by norm_num, by norm_num⟩

/-- HM, (9.36), p. 520: the four-state matrix over `(e, g), (u, g), (e, b), (u, b)`. -/
noncomputable def imr_P : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0.9141, 0.0234, 0.0587, 0.0038; 0.5625, 0.3750, 0.0269, 0.0356;
    0.0608, 0.0016, 0.8813, 0.0563; 0.0375, 0.0250, 0.4031, 0.5344]

/-- HM, (9.36): the matrix is row-stochastic. -/
theorem eq_9_36_stochastic : (∀ i j, 0 ≤ imr_P i j) ∧ ∀ i, ∑ j, imr_P i j = 1 := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [imr_P]
  · fin_cases i <;> simp [imr_P, Fin.sum_univ_four] <;> norm_num

/-- The exact stationary distribution of (9.36). -/
noncomputable def imr_pi : Fin 4 → ℝ :=
  ![2521389250 / 5272068649, 225566499 / 10544137298, 2327281250 / 5272068649,
    621229799 / 10544137298]

/-- HM, p. 520: the stationary distribution of (9.36) gives unemployment rates
`u_g ∈ (4.28%, 4.285%)` and `u_b ∈ (11.775%, 11.78%)` (stated: 4.28% and 11.78%), and average
unemployment `∈ (8.03%, 8.04%)` (calibration target: 8%). -/
theorem eq_9_36_stationary :
    vecMul imr_pi imr_P = imr_pi ∧ ∑ i, imr_pi i = 1 ∧
      (0.0428 : ℝ) < imr_pi 1 / (imr_pi 0 + imr_pi 1) ∧
      imr_pi 1 / (imr_pi 0 + imr_pi 1) < 0.04285 ∧
      (0.11775 : ℝ) < imr_pi 3 / (imr_pi 2 + imr_pi 3) ∧
      imr_pi 3 / (imr_pi 2 + imr_pi 3) < 0.1178 ∧
      (0.0803 : ℝ) < imr_pi 1 + imr_pi 3 ∧ imr_pi 1 + imr_pi 3 < 0.0804 := by
  refine ⟨?_, ?_, ?_⟩
  · ext j
    fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_four, imr_pi, imr_P] <;> norm_num
  · simp [Fin.sum_univ_four, imr_pi]; norm_num
  · simp [imr_pi]; norm_num

/-- HM, p. 519, with (9.36): the conditional probability of staying unemployed is
`0.375/0.9375 = 0.4` in good times, so unemployment lasts `1/(1 − 0.4) = 5/3` periods
(10 weeks of six-week periods); in bad times `0.5344/0.9375` gives a mean duration in
`(2.32, 2.33)` periods (≈ 14 weeks); good and bad times persist with probability `0.9375`, so
they last 16 periods (24 months). -/
theorem eq_9_36_durations :
    (0.375 : ℝ) / 0.9375 = 0.4 ∧ (1 : ℝ) / (1 - 0.4) = 5 / 3 ∧ (5 / 3 : ℝ) * 6 = 10 ∧
      (2.32 : ℝ) < 1 / (1 - 0.5344 / 0.9375) ∧ (1 : ℝ) / (1 - 0.5344 / 0.9375) < 2.33 ∧
      (1 : ℝ) / (1 - 0.9375) = 16 ∧ (16 : ℝ) * 1.5 = 24 := by
  norm_num

/-- HM, p. 522: average income with 8% unemployment and home production `θ = 0.25` is
`ȳ = 0.92 · 1 + 0.08 · 0.25 = 0.94`. -/
theorem p522_mean_income : (0.92 : ℝ) * 1 + 0.08 * 0.25 = 0.94 := by norm_num

/-- HM, pp. 522–524: in a stationary distribution `μ` on a finite set of individual states, with
the budget `a′ = (1 + r(a))a + y − c` and mean assets constant (`Σμa′ = Σμa`), average
consumption is average income plus average interest, `c̄ = ȳ + Σμ r(a)a`. -/
theorem p524_budget_mean {X : Type*} [Fintype X] {μ a a' y c r : X → ℝ}
    (hbud : ∀ x, a' x = (1 + r x) * a x + y x - c x)
    (hstat : ∑ x, μ x * a' x = ∑ x, μ x * a x) :
    ∑ x, μ x * c x = ∑ x, μ x * y x + ∑ x, μ x * (r x * a x) := by
  have h : ∀ x, μ x * c x = μ x * y x + μ x * (r x * a x) + μ x * a x - μ x * a' x :=
    fun x => by rw [hbud]; ring
  simp only [h, sum_sub_distrib, sum_add_distrib, hstat]
  ring

/-- HM, p. 522: in the storage economy (`r = 0`) average consumption equals average income. -/
theorem p522_storage_consumption {X : Type*} [Fintype X] {μ a a' y c : X → ℝ}
    (hbud : ∀ x, a' x = a x + y x - c x) (hstat : ∑ x, μ x * a' x = ∑ x, μ x * a x) :
    ∑ x, μ x * c x = ∑ x, μ x * y x := by
  have := p524_budget_mean (μ := μ) (a := a) (a' := a') (y := y) (c := c) (r := fun _ => 0)
    (fun x => by simp only [hbud]; ring) hstat
  rw [this]; simp

/-- HM, p. 524: with borrowing at `r_b` (`a < 0`) and lending at `r_l = 0`, average
consumption is average income less the borrowing rate times average assets borrowed,
`c̄ = ȳ − r_b Σμ max(−a, 0)`: the intermediation costs are private costs. -/
theorem p524_resource_identity {X : Type*} [Fintype X] {μ a a' y c : X → ℝ} {rb : ℝ}
    (hbud : ∀ x, a' x = (1 + if a x < 0 then rb else 0) * a x + y x - c x)
    (hstat : ∑ x, μ x * a' x = ∑ x, μ x * a x) :
    ∑ x, μ x * c x = ∑ x, μ x * y x - rb * ∑ x, μ x * max (-a x) 0 := by
  rw [p524_budget_mean hbud hstat, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : a x < 0
  · simp only [h, ↓reduceIte, max_eq_left (by linarith : (0 : ℝ) ≤ -a x)]; ring
  · simp only [h, ↓reduceIte, max_eq_right (by linarith : -a x ≤ 0)]; ring

/-- HM, p. 524: with `r_b = 1%` per period, average income `0.940` and average assets borrowed
`0.510`, `ȳ − r_b × 0.510 = 0.9349`, the printed `c̄ = 0.935`. -/
theorem p524_numbers : (0.940 : ℝ) - 0.01 * 0.510 = 0.9349 ∧ (0.9345 : ℝ) ≤ 0.9349 ∧
    (0.9349 : ℝ) < 0.9355 := by norm_num

/-- HM, p. 522: a stationary density of the lottery kernel of Algorithm 8.4.3 keeps mean
assets constant, `Σ f(ε, aᵢ) aᵢ = Σ f(ε, aᵢ) a′(ε, aᵢ)`, as `p524_budget_mean` assumes. -/
theorem p522_stationary_mean {E : Type*} [Fintype E] {n : ℕ}
    {pr : E → E → ℝ} (hpr1 : ∀ e, ∑ e', pr e e' = 1) {a : ℕ → ℝ} (ha : StrictMono a)
    {σ : E → ℕ → ℝ} {J : E → ℕ → ℕ} (hJ : ∀ e (i : Fin (n + 2)), J e i ≤ n)
    {f : E × Fin (n + 2) → ℝ} (hf : f ᵥ* HM.StationaryDistributions.lotteryKernel pr a σ J = f) :
    ∑ x, f x * a x.2 = ∑ x, f x * σ x.1 x.2 := by
  have := HM.StationaryDistributions.alg_8_4_3_mean (σ := σ) hpr1 ha hJ f
  rwa [hf] at this

/-- HM, pp. 524–525: CRRA utility `u(c) = c^{1−η}/(1 − η)` is homogeneous, so scaling every
consumption level by `1 + λ > 0` scales any weighted welfare sum `W(c) = Σwᵢu(cᵢ)` by
`(1 + λ)^{1−η}`. -/
theorem ce_homogeneous {ι : Type*} (s : Finset ι) (w c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    {η l : ℝ} (hl : 0 ≤ 1 + l) :
    ∑ i ∈ s, w i * (((1 + l) * c i) ^ (1 - η) / (1 - η)) =
      (1 + l) ^ (1 - η) * ∑ i ∈ s, w i * (c i ^ (1 - η) / (1 - η)) := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_rpow hl (hc i hi)]
  ring

/-- HM, pp. 524–525: the consumption-equivalent gain. If welfare `W ≠ 0` scales as
`W((1 + λ)c) = (1 + λ)^{1−η}W(c)` and `W′/W > 0`, `η ≠ 1`, then `W((1 + λ)c) = W′` iff
`λ = (W′/W)^{1/(1−η)} − 1`. -/
theorem ce_formula {W W' η l : ℝ} (hW : W ≠ 0) (hpos : 0 < W' / W) (hη : η ≠ 1)
    (hl : 0 < 1 + l) : (1 + l) ^ (1 - η) * W = W' ↔ l = (W' / W) ^ (1 - η)⁻¹ - 1 := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  constructor
  · intro h
    have hq : (1 + l) ^ (1 - η) = W' / W := by rw [← h]; field_simp
    rw [← hq, rpow_rpow_inv hl.le h1]; ring
  · intro h
    have : 1 + l = (W' / W) ^ (1 - η)⁻¹ := by linarith
    rw [this, rpow_inv_rpow hpos.le h1]
    field_simp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugation commutes with powers: `(VDV⁻¹)ᵏ = VDᵏV⁻¹` when `V⁻¹V = 1` and `VV⁻¹ = 1`. -/
theorem mr_conj_pow {V Vi D : Matrix n n ℝ} (h1 : Vi * V = 1) (h2 : V * Vi = 1) (k : ℕ) :
    (V * D * Vi) ^ k = V * D ^ k * Vi := by
  induction k with
  | zero => simp [h2]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc V * D ^ k * Vi * (V * D * Vi) = V * D ^ k * (Vi * V) * D * Vi := by
          simp only [Matrix.mul_assoc]
      _ = V * (D ^ k * D) * Vi := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- HM, (9.47) and (12.31), p. 531: for `P = VDV⁻¹` with nonnegative eigenvalues `dᵢ`, the root
`R = V diag(dᵢ^{1/m}) V⁻¹` satisfies `Rᵐ = P` (`m = 40` turns the 5-year matrix (9.46) into a
six-week one). -/
theorem eq_9_47_root_pow {V Vi : Matrix n n ℝ} (h1 : Vi * V = 1) (h2 : V * Vi = 1) {d : n → ℝ}
    (hd : ∀ i, 0 ≤ d i) {m : ℕ} (hm : m ≠ 0) :
    (V * diagonal (fun i => d i ^ ((m : ℝ)⁻¹)) * Vi) ^ m = V * diagonal d * Vi := by
  rw [mr_conj_pow h1 h2, diagonal_pow]
  congr
  funext i
  exact rpow_inv_natCast_pow (hd i) hm

/-- HM, (9.47) and footnote 44, p. 531: if `P = VDV⁻¹` has unit row sums, so does its root
`R = VD^{1/m}V⁻¹` (the eigenvalue one is kept, `1^{1/m} = 1`). -/
theorem eq_9_47_root_rowsum {V Vi : Matrix n n ℝ} (h1 : Vi * V = 1) (h2 : V * Vi = 1)
    {d : n → ℝ} (m : ℕ)
    (hP : (V * diagonal d * Vi) *ᵥ (fun _ => 1) = fun _ => 1) :
    (V * diagonal (fun i => d i ^ ((m : ℝ)⁻¹)) * Vi) *ᵥ (fun _ => 1) = fun _ => 1 := by
  set c := Vi *ᵥ (fun _ : n => (1 : ℝ)) with hc
  have hVc : V *ᵥ c = fun _ => 1 := by rw [hc, mulVec_mulVec, h2, one_mulVec]
  have hDc : diagonal d *ᵥ c = c := by
    have e : V *ᵥ (diagonal d *ᵥ c) = V *ᵥ c := by
      rw [hVc, hc, mulVec_mulVec, mulVec_mulVec, hP]
    have := congrArg (fun v => Vi *ᵥ v) e
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, h1, Matrix.one_mul, one_mulVec] using this
  have hD'c : diagonal (fun i => d i ^ ((m : ℝ)⁻¹)) *ᵥ c = c := by
    funext i
    have hi := congrFun hDc i
    rw [mulVec_diagonal] at hi ⊢
    by_cases h0 : c i = 0
    · rw [h0, mul_zero]
    · have : d i = 1 := by
        have := mul_right_cancel₀ h0 (hi.trans (one_mul (c i)).symm)
        exact this
      rw [this, one_rpow, one_mul]
  rw [← mulVec_mulVec, ← hc, ← mulVec_mulVec, hD'c, hVc]

/-- HM, footnote 44, p. 531: the stochastic matrix `P = [1/4 3/4 0; 0 1/9 8/9; 0 0 1]` has
the eigen-decomposition `P = VDV⁻¹` with `D = diag(1/4, 1/9, 1)`; its root
`R = V diag(1/2, 1/3, 1) V⁻¹` (`dᵢ = (1/2)², (1/3)², 1²`) satisfies `R² = P` and has unit row
sums, but `R₁₃ = −2/5 < 0`: the matrix root of a stochastic matrix need not be stochastic. -/
theorem fn44_root_negative :
    let P : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 4, 3 / 4, 0; 0, 1 / 9, 8 / 9; 0, 0, 1]
    let V : Matrix (Fin 3) (Fin 3) ℝ := !![1, -27 / 5, 1; 0, 1, 1; 0, 0, 1]
    let Vi : Matrix (Fin 3) (Fin 3) ℝ := !![1, 27 / 5, -32 / 5; 0, 1, -1; 0, 0, 1]
    let R : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 2, 9 / 10, -2 / 5; 0, 1 / 3, 2 / 3; 0, 0, 1]
    Vi * V = 1 ∧ V * Vi = 1 ∧ P = V * diagonal ![1 / 4, 1 / 9, 1] * Vi ∧
      R = V * diagonal ![1 / 2, 1 / 3, 1] * Vi ∧ (∀ i, (![1 / 2, 1 / 3, 1] i : ℝ) ^ 2 =
        ![1 / 4, 1 / 9, 1] i) ∧ R ^ 2 = P ∧ R *ᵥ (fun _ => 1) = (fun _ => 1) ∧ R 0 2 < 0 := by
  intro P V Vi R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [V, Vi, Matrix.mul_apply, Fin.sum_univ_three]
      <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [V, Vi, Matrix.mul_apply, Fin.sum_univ_three]
      <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, V, Vi, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, V, Vi, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three] <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, R, pow_two, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · funext i; fin_cases i <;> simp [R, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · simp [R]; norm_num

/-- HM, footnote 44, p. 531: clipping the negative entry of the root `R` of `fn44_root_negative`
to zero and renormalising the row gives `R̃` with first row `(5/14, 9/14, 0)`, and `R̃² ≠ P`
(`(R̃²)₁₃ = 3/7` but `P₁₃ = 0`): the procedure of `matroot` only approximates the root. -/
theorem fn44_clipped_not_root :
    let Rt : Matrix (Fin 3) (Fin 3) ℝ := !![5 / 14, 9 / 14, 0; 0, 1 / 3, 2 / 3; 0, 0, 1]
    (Rt ^ 2) 0 2 = 3 / 7 ∧ (Rt ^ 2) 0 2 ≠ (!![1 / 4, 3 / 4, 0; 0, 1 / 9, 8 / 9; 0, 0, 1] :
      Matrix (Fin 3) (Fin 3) ℝ) 0 2 := by
  intro Rt
  have h : (Rt ^ 2) 0 2 = 3 / 7 := by
    simp [Rt, pow_two, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  refine ⟨h, ?_⟩
  rw [h]; simp

/-- HM, p. 533: within a regime, `π_i((ε′, Z)|(ε, Z)) = π_i(ε′|ε)π(Z|Z)`; if the unemployment
rate `u = 1 − N_i(Z)` is stationary for `π_i(ε′|ε)`, (9.24) holds for `(Z, Z)`. -/
theorem castaneda_within {p : Bool × Bool → Bool × Bool → ℝ} {pZ : Bool → Bool → ℝ} {z : Bool}
    {quu qeu u : ℝ} (hp : pZ z z ≠ 0) (huu : p (z, false) (z, false) = quu * pZ z z)
    (heu : p (z, true) (z, false) = qeu * pZ z z) (hstat : u * quu + (1 - u) * qeu = u) :
    ar_nextU p pZ u z z = u := by
  unfold ar_nextU
  rw [huu, heu, div_eq_iff hp]
  linear_combination pZ z z * hstat

/-- HM, p. 533: from good to bad times, if the unemployed stay unemployed,
`π_i((u, b)|(u, g)) = π(b|g)`, the employed rows sum to `π(b|g)` and
`N(g)π_i((e, b)|(e, g)) = N(b)π(b|g)`, then (9.24) holds for `(g, b)` with `u = 1 − N`. -/
theorem castaneda_gb {p : Bool × Bool → Bool × Bool → ℝ} {pZ : Bool → Bool → ℝ} {g b : Bool}
    {Ng Nb : ℝ} (hp : pZ g b ≠ 0) (hu : p (g, false) (b, false) = pZ g b)
    (hrow : p (g, true) (b, true) + p (g, true) (b, false) = pZ g b)
    (hN : Ng * p (g, true) (b, true) = Nb * pZ g b) :
    ar_nextU p pZ (1 - Ng) g b = 1 - Nb := by
  unfold ar_nextU
  rw [hu, div_eq_iff hp]
  linear_combination Ng * hrow - hN

/-- HM, p. 533: from bad to good times, if the employed stay employed,
`π_i((u, g)|(e, b)) = 0`, and `(1 − N(g))π(g|b) = π_i((u, g)|(u, b))(1 − N(b))`, then (9.24)
holds for `(b, g)` with `u = 1 − N`. -/
theorem castaneda_bg {p : Bool × Bool → Bool × Bool → ℝ} {pZ : Bool → Bool → ℝ} {g b : Bool}
    {Ng Nb : ℝ} (hp : pZ b g ≠ 0) (he : p (b, true) (g, false) = 0)
    (hN : (1 - Ng) * pZ b g = p (b, false) (g, false) * (1 - Nb)) :
    ar_nextU p pZ (1 - Nb) b g = 1 - Ng := by
  unfold ar_nextU
  rw [he, div_eq_iff hp]
  linear_combination -hN

/-- HM, pp. 529 and 532–533: under the four calibration conditions (within-regime ergodic
employment in both regimes, the good-to-bad and the bad-to-good conditions), the number of
employed agents of a type is `N_t = N(Z_t)` along every technology path started at
`N(Z_0)`: it does not depend on the history of `Z` (`true` = good times). -/
theorem castaneda_employment_constant {p : Bool × Bool → Bool × Bool → ℝ}
    {pZ : Bool → Bool → ℝ} {N : Bool → ℝ}
    (hres : ∀ z z', ar_nextU p pZ (1 - N z) z z' = 1 - N z') (zs : ℕ → Bool) {Nt : ℕ → ℝ}
    (h0 : Nt 0 = N (zs 0))
    (hN : ∀ t, 1 - Nt (t + 1) = ar_nextU p pZ (1 - Nt t) (zs t) (zs (t + 1))) :
    ∀ t, Nt t = N (zs t) := by
  intro t
  have := eq_9_24_path (uZ := fun z => 1 - N z) hres zs (U := fun t => 1 - Nt t)
    (by simp [h0]) hN t
  simp only [sub_right_inj] at this
  exact this

/-- HM, p. 532: `π_i((u, Z^g)|(u, Z^g)) = 0.4π(Z^g|Z^g)` with `π(Z^g|Z^g) = 0.9722` makes the
conditional probability of staying unemployed `0.4`, so unemployment lasts `5/3` six-week
periods, 10 weeks; booms and recessions last `1/0.0278` periods, about 4.5 years. -/
theorem p532_duration : (0.4 : ℝ) * 0.9722 / 0.9722 = 0.4 ∧ (1 : ℝ) / (1 - 0.4) * 6 = 10 ∧
    (4.49 : ℝ) < 1 / 0.0278 / 8 ∧ (1 : ℝ) / 0.0278 / 8 < 4.5 := by
  norm_num

/-- HM, p. 533, printed: the first row `(0.9033, 0.09067)` of `π₁(ε′|ε)` sums to `0.99397`;
the stated ergodic employment `0.8612` follows from `p_eu = 0.0967`, `p_ue = 0.6`
(`0.6/0.6967 ∈ (0.8612, 0.8613)`), while `p_eu = 0.09067` would give more than `0.868`. -/
theorem p533_pi1_printed : (0.9033 : ℝ) + 0.09067 = 0.99397 ∧ (0.9033 : ℝ) + 0.0967 = 1 ∧
    (0.8612 : ℝ) < 0.6 / (0.6 + 0.0967) ∧ (0.6 : ℝ) / (0.6 + 0.0967) < 0.8613 ∧
    (0.868 : ℝ) < 0.6 / (0.6 + 0.09067) := by
  norm_num

/-- HM, (9.46), p. 531: rows 1 and 3–5 of the five-year earnings transition matrix sum to one,
row 2 to `0.99` (rounding in the data). -/
theorem eq_9_46_row_sums : (0.58 : ℝ) + 0.28 + 0.09 + 0.03 + 0.02 = 1 ∧
    (0.22 : ℝ) + 0.44 + 0.22 + 0.08 + 0.03 = 0.99 ∧ (0.10 : ℝ) + 0.15 + 0.43 + 0.23 + 0.09 = 1 ∧
    (0.06 : ℝ) + 0.09 + 0.18 + 0.46 + 0.21 = 1 ∧ (0.06 : ℝ) + 0.02 + 0.06 + 0.21 + 0.65 = 1 := by
  norm_num

/-- HM, p. 534, printed: with `r` net of depreciation as in (9.43), the representative-agent
steady state is `β(1 + r) = 1`; the printed `1/β = 1 + r − δ` is compatible with it only if
`δ = 0`. -/
theorem p534_euler_printed {β r δ : ℝ} (hβ : β ≠ 0) (heuler : β * (1 + r) = 1)
    (hprinted : 1 / β = 1 + r - δ) : δ = 0 := by
  have : 1 + r = 1 / β := by field_simp; linarith
  linarith

end HM.DistributionDynamics

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Problems 9.1–9.5 (HM pp. 541–542)

Heer and Maußner (HM), end-of-chapter Problems, pp. 541–542. All five problems ask for
computations; the analytic parts are formalised here.

* Problem 9.1.3: with utility (9.14) and `θ = 0.5`, interior labour supply is
  `l = (ω − y/2)/(1.5ω)` (`problem_9_1_3_labour`), decreasing in wealth.
* Problem 9.2.2: `z_t = 0.9z_{t−1} + η_t`, `η_t ∼ N(0, 0.01)` (variance `0.01`): the
  unconditional variance is `0.01/(1 − 0.81) = 1/19` (`problem_9_2_2_variance`); Tauchen's
  matrices with 5 and 9 states are Markov matrices (`problem_9_2_2_tauchen`), and Rouwenhorst's
  chains with 5 and 9 states have conditional variance exactly `0.01` in every state
  (`problem_9_2_2_rouwenhorst`).
* Problem 9.3: the printed `Π(β′|β)` has invariant distribution `(1/4, 1/2, 1/4)`
  (`problem_9_3_stationary`), not the stated `(0.1, 0.8, 0.1)`
  (`problem_9_3_printed_not_stationary`). In the family `[1 − a, a, 0; b, 1 − 2b, b; 0, a, 1 − a]`
  the invariant distribution is `(b, a, b)/(a + 2b)` (`problem_9_3_family`); `b = a/8` gives
  `(0.1, 0.8, 0.1)`, e.g. `a = 0.02`, `b = 0.0025` (`problem_9_3_corrected`).
* Problem 9.4.2: CRRA utility `c^{1−η}/(1 − η)`, `η > 0`, `η ≠ 1`, is strictly increasing and
  concave on `(0, ∞)` (`problem_9_4_crra`); with perfect insurance each agent consumes mean
  income `ȳ_Z`, and the consumption-equivalent gain `λ` from replacing `ȳ_Z` by its mean
  (`Σw u((1 + λ)ȳ_Z) = u(Σwȳ_Z)`) is nonnegative (`problem_9_4_ce_nonneg`,
  `problem_9_4_perfect_insurance`).
* Problem 9.5: the printed restrictions `π((ε′, Z^g)|(ε, Z^b)) = π((ε′, Z^b)|(ε, Z^b))` make the
  rows of the joint matrix sum to `2π(Z^b|Z^b) = 1.9444` (`problem_9_5_printed`). Read as
  equal employment transitions conditional on `(Z, Z′)`, next period's unemployment after a
  switch from bad to good times is `u q_uu + (1 − u)q_eu` with the bad-times probabilities
  (`problem_9_5_recursion`): it depends on current employment, `L′ = L′(L, Z, Z′)`, and from
  `u_b` it stays at `u_b ≠ u_g` (`problem_9_5_not_function_of_Z`).
-/

namespace HM.DistributionDynamics

open Finset Matrix Real

/-- **Problem 9.1.3** (HM, p. 541): with utility (9.14) and `θ = 0.5`, the interior labour
supply solving `ω(1 − l) = θ(y + ωl)` is `l = (ω − y/2)/(1.5ω)`. -/
theorem problem_9_1_3_labour {y ω l : ℝ} (hω : ω ≠ 0) :
    ω * (1 - l) = 0.5 * (y + ω * l) ↔ l = (ω - 0.5 * y) / (1.5 * ω) := by
  have := eq_9_14_labour_supply (θ := 0.5) (y := y) (l := l) hω (by norm_num)
  norm_num at this ⊢
  exact this

/-- **Problem 9.2.2** (HM, p. 541): for `z_t = 0.9z_{t−1} + η_t` with `Var(η) = 0.01`, the
unconditional variance is `σ_Y² = 0.01/(1 − 0.9²) = 1/19`. -/
theorem problem_9_2_2_variance : HM.DifferenceEquations.sigmaY 0.9 0.1 ^ 2 = 1 / 19 := by
  unfold HM.DifferenceEquations.sigmaY
  rw [div_pow, sq_sqrt (by norm_num)]
  norm_num

/-- **Problem 9.2.2** (HM, p. 541): Tauchen's method (Algorithm 16.4.1, `λ = 3`) with 5 and with
9 states gives Markov matrices for `ρ = 0.9`, `σ = 0.1`. -/
theorem problem_9_2_2_tauchen :
    SargentStachurski.MarkovDynamics.IsMarkov
        (HM.DifferenceEquations.hmTauchen 0.9 0.1 3 5 (by norm_num)
          (by rw [abs_of_pos (by norm_num)]; norm_num) (by norm_num) (by norm_num)).P ∧
      SargentStachurski.MarkovDynamics.IsMarkov
        (HM.DifferenceEquations.hmTauchen 0.9 0.1 3 9 (by norm_num)
          (by rw [abs_of_pos (by norm_num)]; norm_num) (by norm_num) (by norm_num)).P :=
  ⟨HM.DifferenceEquations.algorithm_16_4_1_markov,
    HM.DifferenceEquations.algorithm_16_4_1_markov⟩

/-- **Problem 9.2.2** (HM, p. 541): Rouwenhorst's chains with 5 (`n = 4`) and 9 (`n = 8`) states
for `ρ = 0.9`, `σ = 0.1` have conditional variance `0.01` in every state. -/
theorem problem_9_2_2_rouwenhorst :
    (∀ i ≤ 4, ∑ j ∈ range (4 + 1), HM.DifferenceEquations.hmRouwenhorst ((1 + 0.9) / 2)
      ((1 + 0.9) / 2) 4 i j * (HM.DifferenceEquations.rwGridHM 0.9 0.1 4 j -
        0.9 * HM.DifferenceEquations.rwGridHM 0.9 0.1 4 i) ^ 2 = 0.01) ∧
    ∀ i ≤ 8, ∑ j ∈ range (8 + 1), HM.DifferenceEquations.hmRouwenhorst ((1 + 0.9) / 2)
      ((1 + 0.9) / 2) 8 i j * (HM.DifferenceEquations.rwGridHM 0.9 0.1 8 j -
        0.9 * HM.DifferenceEquations.rwGridHM 0.9 0.1 8 i) ^ 2 = 0.01 := by
  have hρ : |(0.9 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  constructor
  · intro i hi
    rw [HM.DifferenceEquations.algorithm_16_4_2_cond_var hρ 0.1 (by norm_num) hi]; norm_num
  · intro i hi
    rw [HM.DifferenceEquations.algorithm_16_4_2_cond_var hρ 0.1 (by norm_num) hi]; norm_num

/-- HM, Problem 9.3, p. 542: the printed matrix `Π(β′|β)`. -/
noncomputable def p93_Pi : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0.98, 0.02, 0; 0.01, 0.98, 0.01; 0, 0.02, 0.98]

/-- **Problem 9.3** (HM, p. 542): the printed `Π(β′|β)` is a Markov matrix with no transition
between the extreme values, and its invariant distribution is `(1/4, 1/2, 1/4)`. -/
theorem problem_9_3_stationary :
    (∀ i, ∑ j, p93_Pi i j = 1) ∧ p93_Pi 0 2 = 0 ∧ p93_Pi 2 0 = 0 ∧
      vecMul ![1 / 4, 1 / 2, 1 / 4] p93_Pi = ![1 / 4, 1 / 2, 1 / 4] := by
  refine ⟨fun i => ?_, by simp [p93_Pi], by simp [p93_Pi], ?_⟩
  · fin_cases i <;> simp [p93_Pi, Fin.sum_univ_three] <;> norm_num
  · ext j; fin_cases j <;> simp [p93_Pi, vecMul, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- **Problem 9.3** (HM, p. 542), printed: `(0.1, 0.8, 0.1)` is not invariant for the printed
`Π(β′|β)`: the first component maps to `0.106`. -/
theorem problem_9_3_printed_not_stationary :
    vecMul ![0.1, 0.8, 0.1] p93_Pi 0 = 0.106 ∧
      vecMul ![0.1, 0.8, 0.1] p93_Pi ≠ ![0.1, 0.8, 0.1] := by
  have h : vecMul ![0.1, 0.8, 0.1] p93_Pi 0 = 0.106 := by
    simp [p93_Pi, vecMul, dotProduct, Fin.sum_univ_three]; norm_num
  refine ⟨h, fun h' => ?_⟩
  have := congrFun h' 0
  rw [h] at this
  norm_num at this

/-- **Problem 9.3** (HM, p. 542): the symmetric tridiagonal family
`[1 − a, a, 0; b, 1 − 2b, b; 0, a, 1 − a]` has invariant distribution `(b, a, b)/(a + 2b)`. -/
theorem problem_9_3_family {a b : ℝ} (hab : a + 2 * b ≠ 0) :
    vecMul ![b / (a + 2 * b), a / (a + 2 * b), b / (a + 2 * b)]
        !![1 - a, a, 0; b, 1 - 2 * b, b; 0, a, 1 - a] =
      ![b / (a + 2 * b), a / (a + 2 * b), b / (a + 2 * b)] := by
  ext j
  fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_three] <;> field_simp <;> ring

/-- **Problem 9.3** (HM, p. 542), corrected: to have the stated invariant distribution
`(0.1, 0.8, 0.1)` the middle row must be `(0.0025, 0.995, 0.0025)` when the outer rows are
`(0.98, 0.02, 0)`, `(0, 0.02, 0.98)`. -/
theorem problem_9_3_corrected :
    vecMul (![0.1, 0.8, 0.1] : Fin 3 → ℝ)
        !![0.98, 0.02, 0; 0.0025, 0.995, 0.0025; 0, 0.02, 0.98] = ![0.1, 0.8, 0.1] := by
  ext j; fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- **Problem 9.4.2** (HM, p. 542): CRRA utility `u(c) = c^{1−η}/(1 − η)` with `η > 0`, `η ≠ 1`
is strictly increasing and concave on `(0, ∞)`. -/
theorem problem_9_4_crra {η : ℝ} (hη0 : 0 < η) (hη1 : η ≠ 1) :
    StrictMonoOn (fun c : ℝ => c ^ (1 - η) / (1 - η)) (Set.Ioi 0) ∧
      ConcaveOn ℝ (Set.Ioi 0) (fun c : ℝ => c ^ (1 - η) / (1 - η)) := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη1)
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun c : ℝ => c ^ (1 - η) / (1 - η)) (x ^ (-η)) x := fun x hx => by
    have := (hasDerivAt_rpow_const (p := 1 - η) (Or.inl (ne_of_gt hx))).div_const (1 - η)
    convert this using 1
    rw [show 1 - η - 1 = -η by ring]
    field_simp
  have hc : ContinuousOn (fun c : ℝ => c ^ (1 - η) / (1 - η)) (Set.Ioi 0) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hder : ∀ x ∈ Set.Ioi (0 : ℝ), deriv (fun c : ℝ => c ^ (1 - η) / (1 - η)) x = x ^ (-η) :=
    fun x hx => (hd x hx).deriv
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hc fun x hx => ?_
    rw [interior_Ioi] at hx
    rw [hder x hx]
    exact rpow_pos_of_pos hx _
  · refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0) hc ?_ ?_
    · rw [interior_Ioi]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx y hy hxy
      rw [hder x hx, hder y hy]
      exact rpow_le_rpow_of_nonpos hx hxy (by linarith)

/-- **Problem 9.4.2** (HM, p. 542): for a strictly increasing concave utility on `(0, ∞)`,
weights `w ≥ 0` summing to one and incomes `ȳ_Z > 0`, if `λ` (with `1 + λ > 0`) equates
`Σ w u((1 + λ)ȳ_Z)` to `u(Σ w ȳ_Z)`, then `λ ≥ 0`: removing aggregate fluctuations in mean
income never lowers welfare. -/
theorem problem_9_4_ce_nonneg {ι : Type*} (s : Finset ι) {u : ℝ → ℝ}
    (hmono : StrictMonoOn u (Set.Ioi 0)) (hconc : ConcaveOn ℝ (Set.Ioi 0) u) {w y : ι → ℝ}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hy : ∀ i ∈ s, 0 < y i) {l : ℝ}
    (hl : 0 < 1 + l) (hce : ∑ i ∈ s, w i * u ((1 + l) * y i) = u (∑ i ∈ s, w i * y i)) :
    0 ≤ l := by
  by_contra hneg
  push Not at hneg
  have hj := hconc.le_map_sum hw0 hw1 (p := y) (fun i hi => hy i hi)
  simp only [smul_eq_mul] at hj
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hw1
    exact zero_ne_one hw1
  have hlt : ∑ i ∈ s, w i * u ((1 + l) * y i) < ∑ i ∈ s, w i * u (y i) := by
    have hle : ∀ i ∈ s, w i * u ((1 + l) * y i) ≤ w i * u (y i) := fun i hi =>
      mul_le_mul_of_nonneg_left ((hmono.lt_iff_lt (mul_pos hl (hy i hi)) (hy i hi)).2
        (by nlinarith [hy i hi])).le (hw0 i hi)
    obtain ⟨j, hjs, hwj⟩ : ∃ j ∈ s, 0 < w j := by
      by_contra h
      push Not at h
      have : ∑ i ∈ s, w i ≤ 0 := sum_nonpos h
      linarith
    refine sum_lt_sum hle ⟨j, hjs, ?_⟩
    exact mul_lt_mul_of_pos_left ((hmono.lt_iff_lt (mul_pos hl (hy j hjs)) (hy j hjs)).2
      (by nlinarith [hy j hjs])) hwj
  linarith

/-- **Problem 9.4.2** (HM, p. 542): with perfect insurance and CRRA utility (`η > 0`, `η ≠ 1`;
the book's `η = 1.5`), the consumption-equivalent gain from eliminating fluctuations of mean
income `ȳ_Z` is nonnegative. -/
theorem problem_9_4_perfect_insurance {ι : Type*} (s : Finset ι) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≠ 1) {w y : ι → ℝ} (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hy : ∀ i ∈ s, 0 < y i) {l : ℝ} (hl : 0 < 1 + l)
    (hce : ∑ i ∈ s, w i * (((1 + l) * y i) ^ (1 - η) / (1 - η)) =
      (∑ i ∈ s, w i * y i) ^ (1 - η) / (1 - η)) : 0 ≤ l :=
  problem_9_4_ce_nonneg s (problem_9_4_crra hη0 hη1).1 (problem_9_4_crra hη0 hη1).2 hw0 hw1 hy
    hl hce

/-- **Problem 9.5** (HM, p. 542), printed: if `π((ε′, Z^g)|(ε, Z^b)) = π((ε′, Z^b)|(ε, Z^b))` for
both `ε′` and the `(Z^b, Z^b)` block rows sum to `π(Z^b|Z^b) = 0.9722`, the row of `(ε, Z^b)`
sums to `1.9444`: the printed matrix is not stochastic. -/
theorem problem_9_5_printed {p : Bool × Bool → Bool × Bool → ℝ} {ε : Bool}
    (hcopy : ∀ ε', p (false, ε) (true, ε') = p (false, ε) (false, ε'))
    (hrow : p (false, ε) (false, true) + p (false, ε) (false, false) = 0.9722) :
    p (false, ε) (true, true) + p (false, ε) (true, false) + p (false, ε) (false, true) +
      p (false, ε) (false, false) = 1.9444 := by
  rw [hcopy, hcopy]; linarith

/-- **Problem 9.5** (HM, p. 542), read as equal employment transitions conditional on `(Z, Z′)`:
if `π((ε′, Z^g)|(ε, Z^b)) = q(ε′|ε)π(Z^g|Z^b)` with the bad-times probabilities `q`, then after
a switch to good times unemployment is `u q_uu + (1 − u)q_eu`, a function of current employment:
`L′ = L′(L, Z, Z′)`. -/
theorem problem_9_5_recursion {p : Bool × Bool → Bool × Bool → ℝ} {pZ : Bool → Bool → ℝ}
    {quu qeu u : ℝ} (hp : pZ false true ≠ 0)
    (huu : p (false, false) (true, false) = quu * pZ false true)
    (heu : p (false, true) (true, false) = qeu * pZ false true) :
    ar_nextU p pZ u false true = u * quu + (1 - u) * qeu := by
  unfold ar_nextU
  rw [huu, heu, div_eq_iff hp]
  ring

/-- **Problem 9.5** (HM, p. 542): under the modified calibration, if `u_b` is the stationary
unemployment rate of the bad-times transitions, then after a switch to good times unemployment
stays at `u_b`; when `u_b ≠ u_g` the restriction (9.24) fails for `(Z^b, Z^g)`, so aggregate
employment is no longer a function of `Z′` alone. -/
theorem problem_9_5_not_function_of_Z {p : Bool × Bool → Bool × Bool → ℝ}
    {pZ : Bool → Bool → ℝ} {quu qeu ub ug : ℝ} (hp : pZ false true ≠ 0)
    (huu : p (false, false) (true, false) = quu * pZ false true)
    (heu : p (false, true) (true, false) = qeu * pZ false true)
    (hstat : ub * quu + (1 - ub) * qeu = ub) (hne : ub ≠ ug) :
    ar_nextU p pZ ub false true = ub ∧ ar_nextU p pZ ub false true ≠ ug := by
  rw [problem_9_5_recursion hp huu heu, hstat]
  exact ⟨rfl, hne⟩

end HM.DistributionDynamics

set_option linter.style.longLine false
#print axioms HM.DistributionDynamics.dd_aggK
#print axioms HM.DistributionDynamics.dd_mass
#print axioms HM.DistributionDynamics.dd_push
#print axioms HM.DistributionDynamics.eq_9_5_nonneg
#print axioms HM.DistributionDynamics.eq_9_5_mass
#print axioms HM.DistributionDynamics.eq_9_5_mean
#print axioms HM.DistributionDynamics.eq_9_5
#print axioms HM.DistributionDynamics.fn4_affine_policy
#print axioms HM.DistributionDynamics.fn4_same_mean_different_next
#print axioms HM.DistributionDynamics.tm_r
#print axioms HM.DistributionDynamics.tm_w
#print axioms HM.DistributionDynamics.ex_9_3_1_factor_income
#print axioms HM.DistributionDynamics.ex_9_3_1_tax_base
#print axioms HM.DistributionDynamics.ex_9_3_1_tax_rates_differ
#print axioms HM.DistributionDynamics.p492_tax_closed_form
#print axioms HM.DistributionDynamics.p492_tax_unit_interval
#print axioms HM.DistributionDynamics.p492_b_printed
#print axioms HM.DistributionDynamics.p494_initial_value
#print axioms HM.DistributionDynamics.eq_9_14_foc
#print axioms HM.DistributionDynamics.eq_9_14_labour_supply
#print axioms HM.DistributionDynamics.eq_9_14_labour_wealth
#print axioms HM.DistributionDynamics.eq_9_12_fixed_point
#print axioms HM.DistributionDynamics.fn11_intercept
#print axioms HM.DistributionDynamics.eq_9_12_iterate
#print axioms HM.DistributionDynamics.eq_9_12_converges_iff
#print axioms HM.DistributionDynamics.fn11_stability_printed
#print axioms HM.DistributionDynamics.p499_sensitivity
#print axioms HM.DistributionDynamics.alg_9_3_1_consistent_of_exact
#print axioms HM.DistributionDynamics.alg_9_4_1_consistent_of_exact
#print axioms HM.DistributionDynamics.alg_9_3_1_fixed_point_instance
#print axioms HM.DistributionDynamics.ks_fixed_point_not_exact
#print axioms HM.DistributionDynamics.dh_tilde
#print axioms HM.DistributionDynamics.dh_printed
#print axioms HM.DistributionDynamics.eq_9_27a
#print axioms HM.DistributionDynamics.eq_9_27b
#print axioms HM.DistributionDynamics.eq_9_27_one_step
#print axioms HM.DistributionDynamics.eq_9_27b_printed_index
#print axioms HM.DistributionDynamics.eq_9_27b_printed_lhs
#print axioms HM.DistributionDynamics.dh_error_bound
#print axioms HM.DistributionDynamics.dh_error_le
#print axioms HM.DistributionDynamics.dh_bound_saturates
#print axioms HM.DistributionDynamics.pb_T
#print axioms HM.DistributionDynamics.pb_sup'_sub
#print axioms HM.DistributionDynamics.pb_T_dist_le
#print axioms HM.DistributionDynamics.pb_T_contracting
#print axioms HM.DistributionDynamics.pb_vfi_converges
#print axioms HM.DistributionDynamics.pb_interpKernel
#print axioms HM.DistributionDynamics.pb_interpKernel_nonneg
#print axioms HM.DistributionDynamics.pb_interpKernel_sum
#print axioms HM.DistributionDynamics.alg_9_3_1_step4_contraction
#print axioms HM.DistributionDynamics.ps_back
#print axioms HM.DistributionDynamics.ps_value
#print axioms HM.DistributionDynamics.ps_value_terminal
#print axioms HM.DistributionDynamics.eq_9_19
#print axioms HM.DistributionDynamics.alg_9_3_2_step4_unique
#print axioms HM.DistributionDynamics.alg_9_3_2_stationary
#print axioms HM.DistributionDynamics.alg_9_3_2_step5
#print axioms HM.DistributionDynamics.ps_damp
#print axioms HM.DistributionDynamics.p503_damped_fixed_iff
#print axioms HM.DistributionDynamics.ps_damp_dist_le
#print axioms HM.DistributionDynamics.ps_damp_converges
#print axioms HM.DistributionDynamics.ps_damping_example
#print axioms HM.DistributionDynamics.eq_9_21_factor_income
#print axioms HM.DistributionDynamics.fn21_row
#print axioms HM.DistributionDynamics.fn21_block_sum
#print axioms HM.DistributionDynamics.fn21_printed
#print axioms HM.DistributionDynamics.ar_nextU
#print axioms HM.DistributionDynamics.ar_nextE
#print axioms HM.DistributionDynamics.eq_9_24_mass
#print axioms HM.DistributionDynamics.eq_9_24_path
#print axioms HM.DistributionDynamics.ks_calib_gb
#print axioms HM.DistributionDynamics.ks_calib_bg
#print axioms HM.DistributionDynamics.ks_calib_feasible
#print axioms HM.DistributionDynamics.ks_good_row_printed
#print axioms HM.DistributionDynamics.ks_ug
#print axioms HM.DistributionDynamics.ks_ug_printed
#print axioms HM.DistributionDynamics.ks_ub
#print axioms HM.DistributionDynamics.eq_9_28_duration
#print axioms HM.DistributionDynamics.ks_u
#print axioms HM.DistributionDynamics.ks_chain
#print axioms HM.DistributionDynamics.ks_pZ
#print axioms HM.DistributionDynamics.ks_chain_stochastic
#print axioms HM.DistributionDynamics.ks_chain_restriction
#print axioms HM.DistributionDynamics.p510_initial_K_printed
#print axioms HM.DistributionDynamics.p510_initial_K_values
#print axioms HM.DistributionDynamics.eq_9_35_printed
#print axioms HM.DistributionDynamics.eq_9_35_corrected
#print axioms HM.DistributionDynamics.imr_P
#print axioms HM.DistributionDynamics.eq_9_36_stochastic
#print axioms HM.DistributionDynamics.imr_pi
#print axioms HM.DistributionDynamics.eq_9_36_stationary
#print axioms HM.DistributionDynamics.eq_9_36_durations
#print axioms HM.DistributionDynamics.p522_mean_income
#print axioms HM.DistributionDynamics.p524_budget_mean
#print axioms HM.DistributionDynamics.p522_storage_consumption
#print axioms HM.DistributionDynamics.p524_resource_identity
#print axioms HM.DistributionDynamics.p524_numbers
#print axioms HM.DistributionDynamics.p522_stationary_mean
#print axioms HM.DistributionDynamics.ce_homogeneous
#print axioms HM.DistributionDynamics.ce_formula
#print axioms HM.DistributionDynamics.mr_conj_pow
#print axioms HM.DistributionDynamics.eq_9_47_root_pow
#print axioms HM.DistributionDynamics.eq_9_47_root_rowsum
#print axioms HM.DistributionDynamics.fn44_root_negative
#print axioms HM.DistributionDynamics.fn44_clipped_not_root
#print axioms HM.DistributionDynamics.castaneda_within
#print axioms HM.DistributionDynamics.castaneda_gb
#print axioms HM.DistributionDynamics.castaneda_bg
#print axioms HM.DistributionDynamics.castaneda_employment_constant
#print axioms HM.DistributionDynamics.p532_duration
#print axioms HM.DistributionDynamics.p533_pi1_printed
#print axioms HM.DistributionDynamics.eq_9_46_row_sums
#print axioms HM.DistributionDynamics.p534_euler_printed
#print axioms HM.DistributionDynamics.problem_9_1_3_labour
#print axioms HM.DistributionDynamics.problem_9_2_2_variance
#print axioms HM.DistributionDynamics.problem_9_2_2_tauchen
#print axioms HM.DistributionDynamics.problem_9_2_2_rouwenhorst
#print axioms HM.DistributionDynamics.p93_Pi
#print axioms HM.DistributionDynamics.problem_9_3_stationary
#print axioms HM.DistributionDynamics.problem_9_3_printed_not_stationary
#print axioms HM.DistributionDynamics.problem_9_3_family
#print axioms HM.DistributionDynamics.problem_9_3_corrected
#print axioms HM.DistributionDynamics.problem_9_4_crra
#print axioms HM.DistributionDynamics.problem_9_4_ce_nonneg
#print axioms HM.DistributionDynamics.problem_9_4_perfect_insurance
#print axioms HM.DistributionDynamics.problem_9_5_printed
#print axioms HM.DistributionDynamics.problem_9_5_recursion
#print axioms HM.DistributionDynamics.problem_9_5_not_function_of_Z
