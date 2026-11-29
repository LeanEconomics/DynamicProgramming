/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMStationaryDistributions.Lottery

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
