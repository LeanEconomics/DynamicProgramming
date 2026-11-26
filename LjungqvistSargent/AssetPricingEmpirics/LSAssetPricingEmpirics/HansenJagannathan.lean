/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.Lognormal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Hansen–Jagannathan bounds

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.5, pp. 557–562.

There are finitely many primitive securities `j ∈ ι` with square-integrable payoffs `x j` and
prices `q j`. A portfolio `c` has payoff `c · x` (`hj_payoff`); `P` is the set of such payoffs.

* §14.5.1, the law of one price: a price functional with `φ(c · x) = c · q` exists iff two
  portfolios with the same payoff cost the same (`hj_loop_iff`); it is then linear on the payoff
  space, (14.5.1) (`eq_14_5_1`); for returns `φ(c · x) = c · 1` (`hj_returns_price`).
* §14.5.2, stochastic discount factors `y` with `q = E(yx)` (14.5.3) (`hj_IsSDF`): the candidate
  `y* = x′(Exx′)^{−1}q` of fn. 10 is one (`hj_ystar_isSDF`) and prices every portfolio as in
  (14.5.2) (`eq_14_5_2`); `y* + e` with `e ⊥ x` is one, the difference of two is orthogonal to `x`
  (`hj_sdf_add_orth`, `hj_sdf_sub_orth`); `y*` is the only one in the payoff space
  (`hj_sdf_unique_in_payoffs`); `φ(p) = E y E p + cov(y, p)` and `φ(1) = E y` (p. 559:
  `hj_price_cov`, `hj_price_one`).
* §14.5.3, the bound: the population regression (14.5.5) with
  `b = cov(x, x)^{−1}[q − E(y)E(x)]` (14.5.6) has residual `e` with mean zero and orthogonal to
  `x` (`eq_14_5_5`, `eq_14_5_6`); the variance decomposition and the bound (14.5.7) and (14.5.9)
  (`hj_variance_decomposition`, `eq_14_5_7`, `eq_14_5_9`); the bound is a parabola in `E y`
  (`hj_bound_parabola`); for returns (14.5.8) (`eq_14_5_8`); with a risk-free return `z`,
  `E y = 1/z` (fn. 13, `hj_fn13`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]

/-- LS, p. 558: the payoff `c · x = ∑ c_j x_j` of the portfolio `c`. -/
def hj_payoff (x : ι → Ω → ℝ) (c : ι → ℝ) : Ω → ℝ := fun ω => ∑ j, c j * x j ω

omit [MeasurableSpace Ω] in
/-- LS, (14.5.1), p. 558: the law of one price. A price functional on payoffs with
`φ(c · x) = c · q` exists iff portfolios with the same payoff have the same cost. -/
theorem hj_loop_iff (x : ι → Ω → ℝ) (q : ι → ℝ) :
    (∃ φ : (Ω → ℝ) → ℝ, ∀ c, φ (hj_payoff x c) = c ⬝ᵥ q) ↔
      ∀ c c', hj_payoff x c = hj_payoff x c' → c ⬝ᵥ q = c' ⬝ᵥ q := by
  classical
  constructor
  · rintro ⟨φ, hφ⟩ c c' h
    rw [← hφ c, ← hφ c', h]
  · intro h
    refine ⟨fun p => if hp : ∃ c, hj_payoff x c = p then hp.choose ⬝ᵥ q else 0, fun c => ?_⟩
    have hp : ∃ c', hj_payoff x c' = hj_payoff x c := ⟨c, rfl⟩
    simp only [hp, dite_true]
    exact h _ _ hp.choose_spec

omit [MeasurableSpace Ω] in
/-- LS, (14.5.1), p. 558: a price functional obeying the law of one price is linear on the
payoff space `P`. -/
theorem eq_14_5_1 {x : ι → Ω → ℝ} {q : ι → ℝ} {φ : (Ω → ℝ) → ℝ}
    (hφ : ∀ c, φ (hj_payoff x c) = c ⬝ᵥ q) (c₁ c₂ : ι → ℝ) (a b : ℝ) :
    φ (fun ω => a * hj_payoff x c₁ ω + b * hj_payoff x c₂ ω) =
      a * φ (hj_payoff x c₁) + b * φ (hj_payoff x c₂) := by
  have e : (fun ω => a * hj_payoff x c₁ ω + b * hj_payoff x c₂ ω) =
      hj_payoff x (a • c₁ + b • c₂) := by
    funext ω
    simp only [hj_payoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, hφ, hφ, hφ, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]

omit [MeasurableSpace Ω] in
/-- LS, p. 558: if the `x`'s are returns (`q = 1`), `φ(c · x) = c · 1`. -/
theorem hj_returns_price {x : ι → Ω → ℝ} {φ : (Ω → ℝ) → ℝ}
    (hφ : ∀ c, φ (hj_payoff x c) = c ⬝ᵥ fun _ => 1) (c : ι → ℝ) :
    φ (hj_payoff x c) = ∑ j, c j := by
  rw [hφ]
  simp [dotProduct]

/-- LS, (14.5.3), p. 559: `y` is a stochastic discount factor for the payoffs `x` and prices
`q` if `E(y x_j) = q_j` for every `j`. -/
def hj_IsSDF (P : Measure Ω) (x : ι → Ω → ℝ) (q : ι → ℝ) (y : Ω → ℝ) : Prop :=
  ∀ j, ∫ ω, y ω * x j ω ∂P = q j

/-- The second-moment matrix `E xx′`. -/
noncomputable def hj_gram (P : Measure Ω) (x : ι → Ω → ℝ) : Matrix ι ι ℝ :=
  fun i j => ∫ ω, x i ω * x j ω ∂P

/-- LS, fn. 10, p. 560: the candidate discount factor `y* = x′(Exx′)^{−1}q`. -/
noncomputable def hj_ystar [DecidableEq ι] (P : Measure Ω) (x : ι → Ω → ℝ) (q : ι → ℝ) :
    Ω → ℝ :=
  hj_payoff x ((hj_gram P x)⁻¹ *ᵥ q)

/-- `E[(c · x) y] = ∑_j c_j E[x_j y]`. -/
theorem hj_integral_payoff_mul {x : ι → Ω → ℝ} {y : Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P)
    (hy : MemLp y 2 P) (c : ι → ℝ) :
    ∫ ω, hj_payoff x c ω * y ω ∂P = ∑ j, c j * ∫ ω, x j ω * y ω ∂P := by
  simp only [hj_payoff, Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => ?_]
  · exact Finset.sum_congr rfl fun j _ => by
      rw [← integral_const_mul]
      congr 1
      funext ω
      ring
  · have := ((hx j).integrable_mul hy).const_mul (c j)
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.mul_apply]
    ring

/-- LS, fn. 10, p. 560: `y* = x′(Exx′)^{−1}q` is a stochastic discount factor:
`E(y* x) = E[xx′](Exx′)^{−1}q = q`. -/
theorem hj_ystar_isSDF [DecidableEq ι] {x : ι → Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P) (q : ι → ℝ)
    (hG : IsUnit (hj_gram P x).det) : hj_IsSDF P x q (hj_ystar P x q) := by
  intro j
  rw [hj_ystar, hj_integral_payoff_mul hx (hx j)]
  have h := congrFun (mulVec_mulVec q (hj_gram P x) (hj_gram P x)⁻¹) j
  rw [mul_nonsing_inv _ hG, one_mulVec] at h
  rw [← h]
  simp only [mulVec, dotProduct, hj_gram]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  congr 1
  congr 1
  funext ω
  ring

/-- LS, (14.5.2), p. 559: a stochastic discount factor prices every portfolio:
`φ(c · x) = E(y · (c · x)) = c · q`. -/
theorem eq_14_5_2 {x : ι → Ω → ℝ} {q : ι → ℝ} {y : Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P)
    (hy : MemLp y 2 P) (hsdf : hj_IsSDF P x q y) (c : ι → ℝ) :
    ∫ ω, y ω * hj_payoff x c ω ∂P = c ⬝ᵥ q := by
  have e : (fun ω => y ω * hj_payoff x c ω) = fun ω => hj_payoff x c ω * y ω := by
    funext ω; ring
  rw [e, hj_integral_payoff_mul hx hy]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hsdf j]
  congr 2
  funext ω
  ring

omit [Fintype ι] in
/-- LS, fn. 10, p. 560: if `y` is a stochastic discount factor and `e` is orthogonal to `x`
(`E(e x_j) = 0`), then `y + e` is a stochastic discount factor. -/
theorem hj_sdf_add_orth {x : ι → Ω → ℝ} {q : ι → ℝ} {y e : Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P)
    (hy : MemLp y 2 P) (he : MemLp e 2 P) (hsdf : hj_IsSDF P x q y)
    (horth : ∀ j, ∫ ω, e ω * x j ω ∂P = 0) : hj_IsSDF P x q (fun ω => y ω + e ω) := by
  intro j
  simp only [add_mul]
  rw [integral_add (f := fun ω => y ω * x j ω) (g := fun ω => e ω * x j ω)
    (hy.integrable_mul (hx j)) (he.integrable_mul (hx j)), hsdf j, horth j, add_zero]

omit [Fintype ι] in
/-- LS, fn. 10, p. 560: the difference of two stochastic discount factors is orthogonal to `x`. -/
theorem hj_sdf_sub_orth {x : ι → Ω → ℝ} {q : ι → ℝ} {y₁ y₂ : Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P)
    (h₁ : MemLp y₁ 2 P) (h₂ : MemLp y₂ 2 P) (hs₁ : hj_IsSDF P x q y₁)
    (hs₂ : hj_IsSDF P x q y₂) (j : ι) : ∫ ω, (y₁ ω - y₂ ω) * x j ω ∂P = 0 := by
  simp only [sub_mul]
  rw [integral_sub (f := fun ω => y₁ ω * x j ω) (g := fun ω => y₂ ω * x j ω)
    (h₁.integrable_mul (hx j)) (h₂.integrable_mul (hx j)), hs₁ j, hs₂ j, sub_self]

/-- LS, fn. 10, p. 560: `y*` is the only stochastic discount factor in the payoff space: if
`c · x` is one, then `c = (Exx′)^{−1}q`. -/
theorem hj_sdf_unique_in_payoffs [DecidableEq ι] {x : ι → Ω → ℝ} {q : ι → ℝ}
    (hx : ∀ j, MemLp (x j) 2 P) (hG : IsUnit (hj_gram P x).det) {c : ι → ℝ}
    (hsdf : hj_IsSDF P x q (hj_payoff x c)) : c = (hj_gram P x)⁻¹ *ᵥ q := by
  have hGc : hj_gram P x *ᵥ c = q := by
    funext j
    rw [← hsdf j, hj_integral_payoff_mul hx (hx j)]
    simp only [mulVec, dotProduct, hj_gram]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 1
    congr 1
    funext ω
    ring
  rw [← hGc, mulVec_mulVec, nonsing_inv_mul _ hG, one_mulVec]

/-- LS, p. 559: `φ(p) = E(yp) = E(y)E(p) + cov(y, p)`. -/
theorem hj_price_cov [IsProbabilityMeasure P] {y p : Ω → ℝ} (hy : MemLp y 2 P)
    (hp : MemLp p 2 P) :
    ∫ ω, y ω * p ω ∂P = (∫ ω, y ω ∂P) * (∫ ω, p ω ∂P) + cov[y, p; P] := by
  rw [covariance_eq_sub hy hp]
  simp only [Pi.mul_apply]
  ring

/-- LS, p. 559: `φ(1) = E(y)`: the mean discount factor is the price of a sure unit payoff. -/
theorem hj_price_one {y : Ω → ℝ} : ∫ ω, y ω * 1 ∂P = ∫ ω, y ω ∂P := by
  simp

/-- LS, (14.5.5)–(14.5.6), p. 561: the covariance matrix `cov(x, x)`. -/
noncomputable def hj_cov (P : Measure Ω) (x : ι → Ω → ℝ) : Matrix ι ι ℝ :=
  fun i j => cov[x i, x j; P]

/-- LS, (14.5.6), p. 561: the regression slope `b = cov(x, x)^{−1}[q − E(y)E(x)]`. -/
noncomputable def hj_b [DecidableEq ι] (P : Measure Ω) (x : ι → Ω → ℝ) (q : ι → ℝ) (Ey : ℝ) :
    ι → ℝ :=
  (hj_cov P x)⁻¹ *ᵥ (q - Ey • fun j => ∫ ω, x j ω ∂P)

omit [Fintype ι] in
/-- LS, p. 561: for a stochastic discount factor, `cov(x_j, y) = q_j − E(y)E(x_j)`. -/
theorem hj_cov_xy [IsProbabilityMeasure P] {x : ι → Ω → ℝ} {q : ι → ℝ} {y : Ω → ℝ}
    (hx : ∀ j, MemLp (x j) 2 P) (hy : MemLp y 2 P) (hsdf : hj_IsSDF P x q y) (j : ι) :
    cov[x j, y; P] = q j - (∫ ω, y ω ∂P) * ∫ ω, x j ω ∂P := by
  rw [covariance_eq_sub (hx j) hy, ← hsdf j]
  simp only [Pi.mul_apply]
  rw [show (fun ω => x j ω * y ω) = fun ω => y ω * x j ω from funext fun ω => mul_comm _ _]
  ring

/-- `cov(c · x, z) = ∑ c_j cov(x_j, z)`. -/
theorem hj_cov_payoff_left [IsProbabilityMeasure P] {x : ι → Ω → ℝ} {z : Ω → ℝ}
    (hx : ∀ j, MemLp (x j) 2 P) (hz : MemLp z 2 P) (c : ι → ℝ) :
    cov[hj_payoff x c, z; P] = ∑ j, c j * cov[x j, z; P] := by
  unfold hj_payoff
  rw [covariance_fun_sum_left (fun j => (hx j).const_mul (c j)) hz]
  exact Finset.sum_congr rfl fun j _ => covariance_const_mul_left _

/-- The payoff `c · x` of square-integrable payoffs is square integrable. -/
theorem hj_payoff_memLp {x : ι → Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P) (c : ι → ℝ) :
    MemLp (hj_payoff x c) 2 P := by
  unfold hj_payoff
  have := memLp_finsetSum' (Finset.univ : Finset ι) (fun j _ => (hx j).const_mul (c j))
  refine this.congr_norm ?_ ?_
  · exact (memLp_finsetSum' Finset.univ fun j _ =>
      (hx j).const_mul (c j)).aestronglyMeasurable.congr (Filter.Eventually.of_forall
      fun ω => by simp [Finset.sum_apply])
  · exact Filter.Eventually.of_forall fun ω => by simp [Finset.sum_apply]

/-- LS, (14.5.5)–(14.5.6), p. 561: with `b` from (14.5.6) and `a = E y − E(x)′b`, the residual
`e = y − a − x′b` of the regression `y = a + x′b + e` has mean zero and is uncorrelated with
(hence, with mean zero, orthogonal to) every `x_j`. -/
theorem eq_14_5_5 [IsProbabilityMeasure P] [DecidableEq ι] {x : ι → Ω → ℝ} {q : ι → ℝ}
    {y : Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P) (hy : MemLp y 2 P) (hsdf : hj_IsSDF P x q y)
    (hSig : IsUnit (hj_cov P x).det) :
    let b := hj_b P x q (∫ ω, y ω ∂P)
    let a := (∫ ω, y ω ∂P) - (fun j => ∫ ω, x j ω ∂P) ⬝ᵥ b
    let e := fun ω => y ω - a - hj_payoff x b ω
    ∫ ω, e ω ∂P = 0 ∧ ∀ j, cov[x j, e; P] = 0 := by
  intro b a e
  have hpb := hj_payoff_memLp hx b
  constructor
  · simp only [e]
    rw [integral_sub (f := fun ω => y ω - a) (g := hj_payoff x b)
      ((hy.integrable one_le_two).sub (integrable_const a)) (hpb.integrable one_le_two),
      integral_sub (f := y) (g := fun _ => a) (hy.integrable one_le_two) (integrable_const a)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, a]
    have : ∫ ω, hj_payoff x b ω ∂P = (fun j => ∫ ω, x j ω ∂P) ⬝ᵥ b := by
      have h := hj_integral_payoff_mul hx (memLp_const (1 : ℝ)) b
      simp only [mul_one] at h
      rw [h, dotProduct]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [this]
    ring
  · intro j
    simp only [e]
    rw [covariance_fun_sub_right (Y := fun ω => y ω - a) (Z := hj_payoff x b) (hx j)
      (hy.sub (memLp_const a)) hpb,
      covariance_sub_const_right (hy.integrable one_le_two),
      covariance_comm (X := x j) (Y := hj_payoff x b), hj_cov_payoff_left hx (hx j)]
    rw [hj_cov_xy hx hy hsdf j]
    have hS : hj_cov P x *ᵥ b = q - (∫ ω, y ω ∂P) • fun j => ∫ ω, x j ω ∂P := by
      simp only [b, hj_b, mulVec_mulVec, mul_nonsing_inv _ hSig, one_mulVec]
    have hj := congrFun hS j
    simp only [mulVec, dotProduct, hj_cov, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj
    rw [← hj]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [covariance_comm, mul_comm]

/-- LS, (14.5.6), p. 561: the slope of the population regression of `y` on `x` is
`cov(x, x)^{−1}cov(x, y)`, which equals `cov(x, x)^{−1}[q − E(y)E(x)]` for a stochastic
discount factor. -/
theorem eq_14_5_6 [IsProbabilityMeasure P] [DecidableEq ι] {x : ι → Ω → ℝ} {q : ι → ℝ}
    {y : Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P) (hy : MemLp y 2 P) (hsdf : hj_IsSDF P x q y) :
    (hj_cov P x)⁻¹ *ᵥ (fun j => cov[x j, y; P]) = hj_b P x q (∫ ω, y ω ∂P) := by
  unfold hj_b
  congr 1
  funext j
  rw [hj_cov_xy hx hy hsdf j]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- LS, p. 561: the variance decomposition `var(y) = var(x′b) + var(e)` for the regression of
`eq_14_5_5`. -/
theorem hj_variance_decomposition [IsProbabilityMeasure P] [DecidableEq ι] {x : ι → Ω → ℝ}
    {q : ι → ℝ} {y : Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P) (hy : MemLp y 2 P)
    (hsdf : hj_IsSDF P x q y) (hSig : IsUnit (hj_cov P x).det) :
    Var[y; P] = Var[hj_payoff x (hj_b P x q (∫ ω, y ω ∂P)); P] +
      Var[fun ω => y ω - ((∫ ω, y ω ∂P) - (fun j => ∫ ω, x j ω ∂P) ⬝ᵥ
        hj_b P x q (∫ ω, y ω ∂P)) - hj_payoff x (hj_b P x q (∫ ω, y ω ∂P)) ω; P] := by
  set b := hj_b P x q (∫ ω, y ω ∂P)
  set a := (∫ ω, y ω ∂P) - (fun j => ∫ ω, x j ω ∂P) ⬝ᵥ b
  have hpb := hj_payoff_memLp hx b
  have he : MemLp (fun ω => y ω - a - hj_payoff x b ω) 2 P := (hy.sub (memLp_const a)).sub hpb
  have horth := (eq_14_5_5 hx hy hsdf hSig).2
  have hc : cov[hj_payoff x b, fun ω => y ω - a - hj_payoff x b ω; P] = 0 := by
    rw [hj_cov_payoff_left hx he]
    exact Finset.sum_eq_zero fun j _ => by rw [horth j, mul_zero]
  have hsum : y = fun ω => (hj_payoff x b ω + (y ω - a - hj_payoff x b ω)) + a := by
    funext ω; ring
  have h := variance_add hpb he
  rw [hc, mul_zero, add_zero] at h
  conv_lhs => rw [hsum]
  exact (variance_add_const (hpb.add he).aestronglyMeasurable a).trans h

/-- LS, (14.5.7), p. 561: the Hansen–Jagannathan bound `[var(x′b)]^{1/2} ≤ σ(y)` for every
stochastic discount factor with the mean `E y` used in (14.5.6). -/
theorem eq_14_5_7 [IsProbabilityMeasure P] [DecidableEq ι] {x : ι → Ω → ℝ} {q : ι → ℝ}
    {y : Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P) (hy : MemLp y 2 P) (hsdf : hj_IsSDF P x q y)
    (hSig : IsUnit (hj_cov P x).det) :
    Real.sqrt Var[hj_payoff x (hj_b P x q (∫ ω, y ω ∂P)); P] ≤ Real.sqrt Var[y; P] := by
  apply Real.sqrt_le_sqrt
  rw [hj_variance_decomposition hx hy hsdf hSig]
  exact le_add_of_nonneg_right (variance_nonneg _ _)

/-- LS, (14.5.9), p. 562: `var(x′b) = b′cov(x, x)b`. -/
theorem hj_var_payoff [IsProbabilityMeasure P] {x : ι → Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P)
    (b : ι → ℝ) : Var[hj_payoff x b; P] = b ⬝ᵥ (hj_cov P x *ᵥ b) := by
  rw [← covariance_self (hj_payoff_memLp hx b).aemeasurable, hj_cov_payoff_left hx
    (hj_payoff_memLp hx b)]
  simp only [dotProduct, mulVec, hj_cov]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_comm, hj_cov_payoff_left hx (hx j)]
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [covariance_comm]; ring

/-- LS, (14.5.9), p. 562: the bound `(b′cov(x, x)b)^{1/2} ≤ σ(y)`. -/
theorem eq_14_5_9 [IsProbabilityMeasure P] [DecidableEq ι] {x : ι → Ω → ℝ} {q : ι → ℝ}
    {y : Ω → ℝ} (hx : ∀ j, MemLp (x j) 2 P) (hy : MemLp y 2 P) (hsdf : hj_IsSDF P x q y)
    (hSig : IsUnit (hj_cov P x).det) :
    Real.sqrt (hj_b P x q (∫ ω, y ω ∂P) ⬝ᵥ (hj_cov P x *ᵥ hj_b P x q (∫ ω, y ω ∂P))) ≤
      Real.sqrt Var[y; P] := by
  rw [← hj_var_payoff hx]
  exact eq_14_5_7 hx hy hsdf hSig

/-- LS, (14.5.8), p. 561: for returns (`q = 1`), `b = cov(x, x)^{−1}[1 − E(y)E(x)]`, and the
bound (14.5.9) holds for every stochastic discount factor of the returns. -/
theorem eq_14_5_8 [IsProbabilityMeasure P] [DecidableEq ι] {x : ι → Ω → ℝ} {y : Ω → ℝ}
    (hx : ∀ j, MemLp (x j) 2 P) (hy : MemLp y 2 P) (hsdf : hj_IsSDF P x (fun _ => 1) y)
    (hSig : IsUnit (hj_cov P x).det) :
    hj_b P x (fun _ => 1) (∫ ω, y ω ∂P) =
        (hj_cov P x)⁻¹ *ᵥ (fun j => 1 - (∫ ω, y ω ∂P) * ∫ ω, x j ω ∂P) ∧
      Real.sqrt (hj_b P x (fun _ => 1) (∫ ω, y ω ∂P) ⬝ᵥ
        (hj_cov P x *ᵥ hj_b P x (fun _ => 1) (∫ ω, y ω ∂P))) ≤ Real.sqrt Var[y; P] :=
  ⟨by unfold hj_b; congr 1, eq_14_5_9 hx hy hsdf hSig⟩

/-- LS, p. 562: "the bound is a parabola as a function of `E(y)`": with `S = cov(x, x)`
symmetric and invertible and `d(v) = q − v E(x)`, `b(v)′S b(v) = d′S^{−1}d`
`= q′S^{−1}q − 2v q′S^{−1}E(x) + v² E(x)′S^{−1}E(x)`. -/
theorem hj_bound_parabola [DecidableEq ι] (S : Matrix ι ι ℝ) (hS : Sᵀ = S) (hdet : IsUnit S.det)
    (q Ex : ι → ℝ) (v : ℝ) :
    (S⁻¹ *ᵥ (q - v • Ex)) ⬝ᵥ (S *ᵥ (S⁻¹ *ᵥ (q - v • Ex))) =
      q ⬝ᵥ (S⁻¹ *ᵥ q) - 2 * v * (q ⬝ᵥ (S⁻¹ *ᵥ Ex)) + v ^ 2 * (Ex ⬝ᵥ (S⁻¹ *ᵥ Ex)) := by
  have hinvT : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hS]
  rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hsym : ∀ u w : ι → ℝ, (S⁻¹ *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (S⁻¹ *ᵥ w) := by
    intro u w
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hinvT, dotProduct_comm]
  rw [hsym, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hqx : Ex ⬝ᵥ (S⁻¹ *ᵥ q) = q ⬝ᵥ (S⁻¹ *ᵥ Ex) := by rw [← hsym, dotProduct_comm]
  rw [hqx]
  ring

/-- LS, fn. 13, p. 562: if a risk-free return `z` (a constant) is among the returns priced by
`y`, then `E(y) = 1/z`: only one point of the frontier is of interest. -/
theorem hj_fn13 {y : Ω → ℝ} {z : ℝ} (hz : z ≠ 0) (h : ∫ ω, y ω * z ∂P = 1) :
    ∫ ω, y ω ∂P = 1 / z := by
  rw [integral_mul_const] at h
  field_simp
  linarith

end LS.AssetPricingEmpirics
