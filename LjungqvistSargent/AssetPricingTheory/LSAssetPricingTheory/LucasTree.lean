/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingTheory.Basics
import StochasticDiscounting.AssetPricing
import StochasticDiscounting.PerronFrobenius
import AKMMAssetPrices.MehraPrescott
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lucas's tree: equilibrium prices without bubbles, and three closed forms

Ljungqvist and Sargent, §§13.5–13.7, pp. 511–516 (with fn. 13).

The dividend `yₜ = σ(sₜ)` follows a finite Markov chain with stochastic matrix `P`, and in
equilibrium `cₜ = yₜ`, so marginal utility is `mu s = u'(σ(s)) > 0`.

* (13.5.1) `eq_13_5_1`: `u'(yₜ)Rₜ⁻¹ = βEₜu'(yₜ₊₁)`; (13.5.2) `lt_IsPrice`: the share-price
  Euler equation.
* (13.7.2) `eq_13_7_2`: with `v = u'(σ)p` and `αₖ = βΣₗσₗu'(σₗ)Pₖₗ`, the Euler equation is
  `v = α + βPv`.
* (13.6.1) `eq_13_6_1`: iterating `k` times,
  `v = Σ_{j<k}(βP)ʲα + (βP)ᵏv`; the remainder is the bubble term.
* (13.6.2) `eq_13_6_2`, `eq_13_6_2_kernel`: in a finite-state economy the remainder vanishes
  (`(βP)ᵏv → 0`), so `p(s) = Σ_{j≥1} βʲ E[u'(y_{t+j})y_{t+j}|s]/u'(y_t)`: no bubbles.
* Fn. 13 (`fn13_specRad`, `fn13_neumann`): the spectral radius of `βP` is `β`, so `I − βP` is
  invertible with inverse `I + βP + β²P² + ⋯`; (13.7.3) (`eq_13_7_3`, `lt_price_exists`):
  `v = (I − βP)⁻¹α` is the unique solution.
* (13.7.1) `eq_13_7_1`: with `u = ln`, `p = βy/(1 − β)` is the unique equilibrium price
  (`eq_13_7_1_series`: `Σ_{j≥1}βʲ = β/(1 − β)`).
* (13.7.4) (`eq_13_7_4_step`, `eq_13_7_4`, `lt_growth_iff`, `lt_growth_rowsum`): with
  `yₜ₊₁ = λₜ₊₁yₜ` and CRRA utility, `pₜ = wᵢyₜ` solves the Euler equation iff
  `wᵢ = βΣⱼPᵢⱼλⱼ^{1−γ}(wⱼ + 1)`; this has the unique solution `w = (I − A)⁻¹A𝟙`,
  `A = βPΛ^{1−γ}`, when `ρ(A) < 1`, and `ρ(A) < 1` is necessary and sufficient for a unique
  positive solution (Sargent–Stachurski, Exercise 6.3.1); row sums below one suffice.
-/

namespace LS.AssetPricingTheory

open Filter Topology Matrix SargentStachurski.StochasticDiscounting

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- LS, (13.5.2), p. 512, in a Markov economy:
`u'(σ(s))p(s) = βΣ_{s'}P(s, s')(σ(s') + p(s'))u'(σ(s'))`. -/
def lt_IsPrice (P : Matrix S S ℝ) (mu σ : S → ℝ) (β : ℝ) (p : S → ℝ) : Prop :=
  ∀ s, mu s * p s = β * ∑ s', P s s' * ((σ s' + p s') * mu s')

/-- LS, (13.7.2), p. 514: `αₖ = βΣₗσₗu'(σₗ)Pₖₗ`. -/
def lt_alpha (P : Matrix S S ℝ) (mu σ : S → ℝ) (β : ℝ) : S → ℝ :=
  (β • P) *ᵥ fun s => σ s * mu s

omit [DecidableEq S] in
/-- LS, (13.5.1), p. 512: with `cₜ = yₜ`, `u'(yₜ)Rₜ⁻¹ = βEₜu'(yₜ₊₁)`, where
`R⁻¹(s) = βΣ_{s'}u'(σ(s'))/u'(σ(s))P(s, s')` as in (13.4.4). -/
theorem eq_13_5_1 (P : Matrix S S ℝ) {mu : S → ℝ} (hmu : ∀ s, 0 < mu s) (β : ℝ) (s : S) :
    mu s * (β * ∑ s', mu s' / mu s * P s s') = β * ∑ s', P s s' * mu s' := by
  have := (hmu s).ne'
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  field_simp

omit [DecidableEq S] in
/-- LS, (13.7.2), p. 514: the Euler equation (13.5.2) in the variable `v = u'(σ)p` is
`v = α + βPv`. -/
theorem eq_13_7_2 (P : Matrix S S ℝ) (mu σ : S → ℝ) (β : ℝ) (p : S → ℝ) :
    lt_IsPrice P mu σ β p ↔
      (fun s => mu s * p s) = lt_alpha P mu σ β + (β • P) *ᵥ fun s => mu s * p s := by
  constructor
  · intro h
    funext s
    rw [h s]
    simp only [lt_alpha, Pi.add_apply, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring
  · intro h s
    have := congrFun h s
    simp only [lt_alpha, Pi.add_apply, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib] at this
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring

omit [Fintype S] [DecidableEq S] in
/-- LS, (13.6.1), p. 512: iterating `v = α + Mv` (`M = βP`) `k` times gives
`v = Σ_{j<k} Mʲα + Mᵏv`, the last term being the bubble term `βᵏEₜu'(y_{t+k})p_{t+k}`. -/
theorem eq_13_6_1 [Fintype S] [DecidableEq S] {M : Matrix S S ℝ} {α v : S → ℝ}
    (hv : v = α + M *ᵥ v) (k : ℕ) :
    v = ∑ j ∈ Finset.range k, (M ^ j) *ᵥ α + (M ^ k) *ᵥ v := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : M ^ k *ᵥ v = M ^ k *ᵥ α + M ^ (k + 1) *ᵥ v := by
      conv_lhs => rw [hv]
      rw [mulVec_add, mulVec_mulVec, ← pow_succ]
    rw [Finset.sum_range_succ, add_assoc, ← h]
    exact ih

omit [DecidableEq S] in
/-- The vector `|v|`-bound used for the vanishing of the bubble term. -/
theorem lt_abs_le_sum (v : S → ℝ) (s : S) : |v s| ≤ ∑ s', |v s'| :=
  Finset.single_le_sum (f := fun s' => |v s'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s)

/-- LS, (13.6.2), p. 513: in a finite-state Lucas economy (`P` stochastic, `0 ≤ β < 1`) every
solution of `v = α + βPv` is the sum of discounted future dividends, `v = Σ_{j≥0}(βP)ʲα`: the
bubble term `(βP)ᵏv` of (13.6.1) vanishes. -/
theorem eq_13_6_2 {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {α v : S → ℝ} (hv : v = α + (β • P) *ᵥ v) (s : S) :
    HasSum (fun j => ((β • P) ^ j *ᵥ α) s) (v s) := by
  have hb : ∀ j, ‖((β • P) ^ j *ᵥ α) s‖ ≤ β ^ j * ∑ s', |α s'| := fun j => by
    rw [Real.norm_eq_abs]
    exact apb_abs_pow_mulVec_le hP hsum hβ0 (lt_abs_le_sum α) j s
  have hsm : Summable fun j => ((β • P) ^ j *ᵥ α) s :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_right _) hb
  rw [hsm.hasSum_iff_tendsto_nat]
  have hrem := apb_tendsto_pow_mulVec hP hsum hβ0 hβ1 v s
  have e : ∀ k, ∑ j ∈ Finset.range k, ((β • P) ^ j *ᵥ α) s = v s - ((β • P) ^ k *ᵥ v) s :=
    fun k => by
      have := congrFun (eq_13_6_1 hv k) s
      rw [Pi.add_apply, Finset.sum_apply] at this
      linarith
  simp only [e]
  simpa using (tendsto_const_nhds (x := v s)).sub hrem

/-- LS, (13.6.2), p. 513, in the book's form: `(βP)ʲα = β^{j+1}P^{j+1}(σu'(σ))`, so
`u'(σ(s))p(s) = Σ_{j≥1} βʲ E[u'(y_{t+j})y_{t+j} | sₜ = s]`. -/
theorem eq_13_6_2_kernel (P : Matrix S S ℝ) (mu σ : S → ℝ) (β : ℝ) (j : ℕ) :
    (β • P) ^ j *ᵥ lt_alpha P mu σ β = (β ^ (j + 1) • P ^ (j + 1)) *ᵥ fun s => σ s * mu s := by
  unfold lt_alpha
  rw [mulVec_mulVec, ← pow_succ, smul_pow]

omit [DecidableEq S] in
/-- LS, fn. 13, p. 515: for a stochastic matrix `P` and `β ≥ 0`, the eigenvalue of maximum
modulus of `βP` has modulus `β`: `ρ(βP) = β`. -/
theorem fn13_specRad [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) : specRad (β • P) = β := by
  refine specRad_eq_of_rowsum_eq _ (fun i j => ?_) hβ0 fun i => ?_
  · simpa using mul_nonneg hβ0 (hP i j)
  · simp [Matrix.smul_apply, ← Finset.mul_sum, hsum]

/-- LS, fn. 13, p. 515: for `0 ≤ β < 1`, `I − βP` is invertible and
`(I − βP)⁻¹ = I + βP + β²P² + ⋯`. -/
theorem fn13_neumann [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    IsUnit (1 - β • P) ∧ (1 - β • P)⁻¹ = ∑' k : ℕ, (β • P) ^ k :=
  neumann_series _ (by rw [fn13_specRad hP hsum hβ0]; exact hβ1)

/-- LS, (13.7.3), p. 515: `v = α + βPv` has the unique solution `v = (I − βP)⁻¹α`. -/
theorem eq_13_7_3 [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (α v : S → ℝ) :
    v = α + (β • P) *ᵥ v ↔ v = (1 - β • P)⁻¹ *ᵥ α :=
  eq_add_mulVec_iff (by rw [fn13_specRad hP hsum hβ0]; exact hβ1) α v

/-- LS, (13.7.3), p. 515: the equilibrium price exists and is unique:
`p(σₖ) = vₖ/u'(σₖ)` with `v = (I − βP)⁻¹α`. -/
theorem lt_price_exists [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {mu : S → ℝ}
    (hmu : ∀ s, 0 < mu s) (σ : S → ℝ) (p : S → ℝ) :
    lt_IsPrice P mu σ β p ↔ p = fun s => ((1 - β • P)⁻¹ *ᵥ lt_alpha P mu σ β) s / mu s := by
  rw [eq_13_7_2, eq_13_7_3 hP hsum hβ0 hβ1]
  constructor
  · intro h
    funext s
    rw [← h]
    field_simp [(hmu s).ne']
  · intro h
    funext s
    rw [h]
    field_simp [(hmu s).ne']

/-- LS, (13.7.3) and p. 515: `v = (I + βP + β²P² + ⋯)α`. -/
theorem lt_price_series [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (α : S → ℝ) :
    (1 - β • P)⁻¹ *ᵥ α = ∑' k : ℕ, (β • P) ^ k *ᵥ α :=
  inv_mulVec_eq_tsum (by rw [fn13_specRad hP hsum hβ0]; exact hβ1) α

/-- LS, (13.7.1), p. 514: `Σ_{j≥1} βʲ = β/(1 − β)`, so with `u = ln` (`u'(y)y = 1`) the price
(13.6.2) is `pₜ = Σ_{j≥1}βʲ(yₜ/y_{t+j})y_{t+j} = βyₜ/(1 − β)`. -/
theorem eq_13_7_1_series {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (y : ℝ) :
    HasSum (fun j : ℕ => β ^ (j + 1) * y) (β * y / (1 - β)) := by
  have := ((hasSum_geometric_of_lt_one hβ0 hβ1).mul_left (β * y))
  have e : β * y * (1 - β)⁻¹ = β * y / (1 - β) := by ring
  rw [e] at this
  convert this using 1
  funext j
  ring

omit [DecidableEq S] in
/-- LS, (13.7.1), p. 514: in the Markov economy with `u = ln` (`u'(σ) = 1/σ`, `σ > 0`), the
unique equilibrium price is `p = βσ/(1 − β)`. -/
theorem eq_13_7_1 [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {σ : S → ℝ}
    (hσ : ∀ s, 0 < σ s) (p : S → ℝ) :
    lt_IsPrice P (fun s => 1 / σ s) σ β p ↔ p = fun s => β * σ s / (1 - β) := by
  classical
  have h1 : (1 - β) ≠ 0 := by linarith
  have hsol : lt_IsPrice P (fun s => 1 / σ s) σ β fun s => β * σ s / (1 - β) := by
    intro s
    have : ∀ s', P s s' * ((σ s' + β * σ s' / (1 - β)) * (1 / σ s')) = P s s' * (1 / (1 - β)) :=
      fun s' => by
        have := (hσ s').ne'
        field_simp
        ring
    simp only [this, ← Finset.sum_mul, hsum]
    have := (hσ s).ne'
    field_simp
  constructor
  · intro hp
    have e := (lt_price_exists hP hsum hβ0 hβ1 (fun s => one_div_pos.2 (hσ s)) σ p).1 hp
    have e' := (lt_price_exists hP hsum hβ0 hβ1 (fun s => one_div_pos.2 (hσ s)) σ _).1 hsol
    rw [e, ← e']
  · rintro rfl
    exact hsol

omit [Fintype S] [DecidableEq S] in
/-- LS, (13.7.4), p. 515, the one-step algebra: with `yₜ₊₁ = λyₜ`, `cₜ = yₜ`, CRRA
`u'(c) = c^{−γ}` and `pₜ = wyₜ`, the summand `β(cₜ₊₁/cₜ)^{−γ}(pₜ₊₁ + yₜ₊₁)/yₜ` equals
`βλ^{1−γ}(wₜ₊₁ + 1)` (AKMM's `mp_pd_step`). -/
theorem eq_13_7_4_step {β γ lam y w' : ℝ} (hlam : 0 < lam) (hy : 0 < y) :
    β * lam ^ (-γ) * (lam * y + w' * (lam * y)) / y = β * lam ^ (1 - γ) * (w' + 1) := by
  rw [AKMM.AssetPrices.mp_pd_step hlam hy, add_comm w']

/-- LS, (13.7.4), p. 515: the price-dividend ratio equation `wᵢ = βΣⱼPᵢⱼλⱼ^{1−γ}(wⱼ + 1)`,
i.e. `w = A(𝟙 + w)` with `A = βPΛ^{1−γ}`. -/
noncomputable def lt_growthA (P : Matrix S S ℝ) (lam : S → ℝ) (β γ : ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j => β * (P i j * lam j ^ (1 - γ))

omit [DecidableEq S] in
/-- LS, (13.7.4), p. 515: the ex-dividend tree price `pₜ = wᵢyₜ` (in growth state `i`, for
every dividend level `y > 0`) satisfies the Euler equation `pₜ = Eₜβ(cₜ₊₁/cₜ)^{−γ}(pₜ₊₁ +
yₜ₊₁)` iff `w` solves (13.7.4). -/
theorem eq_13_7_4 (P : Matrix S S ℝ) {lam : S → ℝ} (hlam : ∀ j, 0 < lam j) (β γ : ℝ)
    (w : S → ℝ) :
    (∀ i, ∀ y > 0, w i * y = ∑ j, P i j * (β * lam j ^ (-γ) * (w j * (lam j * y) + lam j * y)))
      ↔ ∀ i, w i = ∑ j, lt_growthA P lam β γ i j * (w j + 1) := by
  constructor
  · intro h i
    have := h i 1 one_pos
    rw [mul_one] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e := eq_13_7_4_step (β := β) (γ := γ) (w' := w j) (hlam j) one_pos
    simp only [lt_growthA, Matrix.of_apply, div_one] at e ⊢
    rw [show w j * (lam j * 1) + lam j * 1 = lam j * 1 + w j * (lam j * 1) by ring, e]
    ring
  · intro h i y hy
    rw [h i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e := eq_13_7_4_step (β := β) (γ := γ) (w' := w j) (hlam j) one_pos
    simp only [mul_one, div_one] at e
    simp only [lt_growthA, Matrix.of_apply]
    linear_combination (-(P i j * y)) * e

/-- LS, (13.7.4), p. 515: when `ρ(βPΛ^{1−γ}) < 1`, (13.7.4) has the unique solution
`w = (I − A)⁻¹A𝟙` (Sargent–Stachurski, Exercise 6.3.6), which equals `Σ_{t≥1}Aᵗ𝟙`. -/
theorem lt_growth_unique [Nonempty S] {P : Matrix S S ℝ} {lam : S → ℝ} {β γ : ℝ}
    (hρ : specRad (lt_growthA P lam β γ) < 1) (w : S → ℝ) :
    (∀ i, w i = ∑ j, lt_growthA P lam β γ i j * (w j + 1)) ↔
      w = (1 - lt_growthA P lam β γ)⁻¹ *ᵥ (lt_growthA P lam β γ *ᵥ fun _ => 1) := by
  rw [← isPDRatio_iff hρ, IsPDRatio]
  constructor
  · intro h
    funext i
    rw [h i]
    simp only [Pi.add_apply, mulVec, dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro h i
    have := congrFun h i
    simp only [Pi.add_apply, mulVec, dotProduct, ← Finset.sum_add_distrib] at this
    rw [this]
    exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq S] in
/-- LS, (13.7.4), p. 515: `ρ(βPΛ^{1−γ}) < 1` is necessary and sufficient for (13.7.4) to have a
unique positive solution (Sargent–Stachurski, Exercise 6.3.1, with `m(i, j) = βλⱼ^{1−γ}` and
the unit dividend). -/
theorem lt_growth_iff [Nonempty S] {P : Matrix S S ℝ} (hP : IsMarkov P) {lam : S → ℝ}
    (hlam : ∀ j, 0 < lam j) {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    specRad (lt_growthA P lam β γ) < 1 ↔
      ∃! w : S → ℝ, (∀ i, 0 < w i) ∧ IsExDivPrice (lt_growthA P lam β γ) (fun _ => 1) w := by
  have e : lt_growthA P lam β γ = adOp (fun _ j => β * lam j ^ (1 - γ)) P := by
    ext i j
    simp only [lt_growthA, Matrix.of_apply, adOp, discountOp]
    ring
  rw [e]
  exact specRad_lt_one_iff_existsUnique_pos_exDivPrice
    (fun _ j => mul_pos hβ (Real.rpow_pos_of_pos (hlam j) _)) hP (fun _ => one_pos)

omit [DecidableEq S] in
/-- LS, (13.7.4), p. 515: a sufficient condition, every row sum `βΣⱼPᵢⱼλⱼ^{1−γ}` at most
`C < 1`. -/
theorem lt_growth_rowsum [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    {lam : S → ℝ} (hlam : ∀ j, 0 < lam j) {β : ℝ} (hβ : 0 ≤ β) (γ : ℝ) {C : ℝ} (hC : C < 1)
    (hrow : ∀ i, ∑ j, β * (P i j * lam j ^ (1 - γ)) ≤ C) :
    specRad (lt_growthA P lam β γ) < 1 := by
  classical
  refine lt_of_le_of_lt (specRad_le_of_rowsum_le _ (fun i j => ?_) fun i => ?_) hC
  · exact mul_nonneg hβ (mul_nonneg (hP i j) (Real.rpow_pos_of_pos (hlam j) _).le)
  · simpa [lt_growthA] using hrow i

end LS.AssetPricingTheory
