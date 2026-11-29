/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingTheory.LucasTree
import MathematicalPreliminaries.Blackwell

/-!
# Harrison–Kreps heterogeneous beliefs

Ljungqvist and Sargent, Appendix 13.A, pp. 535–541 (with fn. 23), and the operator of
Exercise 13.2(c).

The asset pays `d(s)` and investors of type `h` believe the transition matrix `Pₕ`; all are
risk neutral with discount factor `β`. `hk_val P d p s = Σ_{s'} P(s, s')(p(s') + d(s'))` is the
expected payoff of holding the asset from `s` to the next period.

* (13.A.1) `eq_13_A_1`: with one type, `p = βPₕ(p + d)` iff `p = (I − βPₕ)⁻¹βPₕd`.
* (13.A.2)–(13.A.3) `hk_Tmax`: the Harrison–Kreps operator `T p(s) = β max_h hk_val Pₕ d p s`;
  it is monotone and discounts (`hk_Tmax_mono`, `hk_Tmax_discount`: Blackwell's conditions,
  Exercise 13.2(c)), so it is a contraction of modulus `β` (`hk_Tmax_contraction`, via SLP
  Theorem 3.3) with a unique fixed point reached by iteration from any guess (`hk_Tmax_fixed`).
* (13.A.4) `hk_Tmin`: the pessimistic operator, with the same properties (`hk_Tmin_fixed`).
* p. 538 and p. 540: the optimistic price weakly exceeds each homogeneous-belief price,
  the pessimistic price lies weakly below each (`hk_le_max_price`, `hk_min_price_le`).
* The book's example (`hk_Pa`, `hk_Pb`, `β = 3/4`, `d = (0, 1)`): the invariant
  distributions `(4/7, 3/7)`, `(3/7, 4/7)` (`hk_invariant`); temporary and long-run optimism
  (`hk_optimism`); Table 13.A.1 exactly: `pₐ = (4/3, 11/9)`, `p_b = (16/11, 21/11)`,
  `p = (24/13, 27/13)` with the marginal investor of type `a` in state 1 and `b` in state 2,
  `p̂ₐ = (24/13, 22/13)`, `p̂_b = (22/13, 27/13)`, `p̌ = (1, 1)`
  (`hk_table_pa`, `hk_table_pb`, `hk_table_p`, `hk_table_phat`, `hk_table_pcheck`), the
  printed two-decimal values (`hk_table_rounding`), and the strict comparisons of the text
  (`hk_table_bubble`).
-/

namespace LS.AssetPricingTheory

open Matrix SargentStachurski.StochasticDiscounting StokeyLucasPrescott.MathematicalPreliminaries

variable {S : Type*} [Fintype S]

/-- The expected payoff `Σ_{s'} P(s, s')(p(s') + d(s'))`. -/
def hk_val (P : Matrix S S ℝ) (d p : S → ℝ) (s : S) : ℝ := ∑ s', P s s' * (p s' + d s')

/-- LS, (13.A.1), p. 537: with a single type of investor, `p = βPₕ(p + d)` has the unique
solution `p = (I − βPₕ)⁻¹βPₕd`. -/
theorem eq_13_A_1 [DecidableEq S] [Nonempty S] {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s')
    (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (d p : S → ℝ) :
    (∀ s, p s = β * hk_val P d p s) ↔ p = (1 - β • P)⁻¹ *ᵥ ((β • P) *ᵥ d) := by
  rw [← eq_13_7_3 hP hsum hβ0 hβ1]
  constructor
  · intro h
    funext s
    rw [h s]
    simp only [hk_val, Pi.add_apply, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s' _ => by ring
  · intro h s
    have := congrFun h s
    simp only [Pi.add_apply, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib] at this
    rw [this, hk_val, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring

/-- LS, (13.A.2)–(13.A.3), p. 538: the Harrison–Kreps operator
`T p(s) = β max{hk_val Pₐ d p s, hk_val P_b d p s}`. -/
noncomputable def hk_Tmax (β : ℝ) (Pa Pb : Matrix S S ℝ) (d p : S → ℝ) (s : S) : ℝ :=
  β * max (hk_val Pa d p s) (hk_val Pb d p s)

/-- LS, (13.A.4), p. 540: the pessimistic operator `p̌(s) = β min{…}`. -/
noncomputable def hk_Tmin (β : ℝ) (Pa Pb : Matrix S S ℝ) (d p : S → ℝ) (s : S) : ℝ :=
  β * min (hk_val Pa d p s) (hk_val Pb d p s)

theorem hk_val_mono {P : Matrix S S ℝ} (hP : ∀ s s', 0 ≤ P s s') (d : S → ℝ) {p q : S → ℝ}
    (hpq : p ≤ q) (s : S) : hk_val P d p s ≤ hk_val P d q s :=
  Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (by linarith [hpq s']) (hP s s')

theorem hk_val_add_const {P : Matrix S S ℝ} (hsum : ∀ s, ∑ s', P s s' = 1) (d p : S → ℝ)
    (a : ℝ) (s : S) : hk_val P d (fun x => p x + a) s = hk_val P d p s + a := by
  have : ∀ s', P s s' * (p s' + a + d s') = P s s' * (p s' + d s') + a * P s s' :=
    fun s' => by ring
  simp only [hk_val, this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one]

/-- LS, Exercise 13.2(c), p. 545 (Blackwell's monotonicity): `p ≤ q ⇒ Tp ≤ Tq`. -/
theorem hk_Tmax_mono {Pa Pb : Matrix S S ℝ} (hPa : ∀ s s', 0 ≤ Pa s s')
    (hPb : ∀ s s', 0 ≤ Pb s s') {β : ℝ} (hβ : 0 ≤ β) (d : S → ℝ) {p q : S → ℝ} (hpq : p ≤ q) :
    hk_Tmax β Pa Pb d p ≤ hk_Tmax β Pa Pb d q := fun s =>
  mul_le_mul_of_nonneg_left (max_le_max (hk_val_mono hPa d hpq s) (hk_val_mono hPb d hpq s)) hβ

/-- LS, Exercise 13.2(c), p. 545 (Blackwell's discounting): `T(p + a) = Tp + βa`. -/
theorem hk_Tmax_discount {Pa Pb : Matrix S S ℝ} (hPa : ∀ s, ∑ s', Pa s s' = 1)
    (hPb : ∀ s, ∑ s', Pb s s' = 1) (β : ℝ) (d p : S → ℝ) (a : ℝ) (s : S) :
    hk_Tmax β Pa Pb d (fun x => p x + a) s = hk_Tmax β Pa Pb d p s + β * a := by
  simp only [hk_Tmax, hk_val_add_const hPa, hk_val_add_const hPb, max_add_add_right]
  ring

/-- The pessimistic operator is monotone. -/
theorem hk_Tmin_mono {Pa Pb : Matrix S S ℝ} (hPa : ∀ s s', 0 ≤ Pa s s')
    (hPb : ∀ s s', 0 ≤ Pb s s') {β : ℝ} (hβ : 0 ≤ β) (d : S → ℝ) {p q : S → ℝ} (hpq : p ≤ q) :
    hk_Tmin β Pa Pb d p ≤ hk_Tmin β Pa Pb d q := fun s =>
  mul_le_mul_of_nonneg_left (min_le_min (hk_val_mono hPa d hpq s) (hk_val_mono hPb d hpq s)) hβ

/-- The pessimistic operator discounts. -/
theorem hk_Tmin_discount {Pa Pb : Matrix S S ℝ} (hPa : ∀ s, ∑ s', Pa s s' = 1)
    (hPb : ∀ s, ∑ s', Pb s s' = 1) (β : ℝ) (d p : S → ℝ) (a : ℝ) (s : S) :
    hk_Tmin β Pa Pb d (fun x => p x + a) s = hk_Tmin β Pa Pb d p s + β * a := by
  simp only [hk_Tmin, hk_val_add_const hPa, hk_val_add_const hPb, min_add_add_right]
  ring

/-- LS, Exercise 13.2(c), p. 545: by Blackwell's sufficient conditions (SLP Theorem 3.3),
`‖Tp − Tq‖ ≤ β‖p − q‖` in the sup norm. -/
theorem hk_Tmax_contraction [Nonempty S] {Pa Pb : Matrix S S ℝ} (hPa0 : ∀ s s', 0 ≤ Pa s s')
    (hPb0 : ∀ s s', 0 ≤ Pb s s') (hPa : ∀ s, ∑ s', Pa s s' = 1) (hPb : ∀ s, ∑ s', Pb s s' = 1)
    {β : ℝ} (hβ : 0 ≤ β) (d : S → ℝ) {p q : S → ℝ} (hp : IsBdd p) (hq : IsBdd q) :
    supDist (hk_Tmax β Pa Pb d p) (hk_Tmax β Pa Pb d q) ≤ β * supDist p q :=
  theorem_3_3 (fun _ _ _ _ hfg => hk_Tmax_mono hPa0 hPb0 hβ d hfg)
    (fun f _ a _ s => le_of_eq (hk_Tmax_discount hPa hPb β d f a s)) hp hq

omit [Fintype S] in
/-- A monotone operator that discounts constants exactly shrinks sup-distances by `β`. -/
theorem hk_shrink {T : (S → ℝ) → (S → ℝ)} {β : ℝ}
    (hmono : ∀ p q : S → ℝ, p ≤ q → T p ≤ T q)
    (hdisc : ∀ (p : S → ℝ) (a : ℝ) (s : S), T (fun x => p x + a) s = T p s + β * a)
    (p q : S → ℝ) (D : ℝ) (hD : ∀ s, |p s - q s| ≤ D) (s : S) : |T p s - T q s| ≤ β * D := by
  have h1 : p ≤ fun x => q x + D := fun x => by linarith [(abs_le.1 (hD x)).2]
  have h2 : q ≤ fun x => p x + D := fun x => by linarith [(abs_le.1 (hD x)).1]
  have e1 := hmono _ _ h1 s
  have e2 := hmono _ _ h2 s
  rw [hdisc] at e1 e2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- LS, (13.A.3), p. 538: the Harrison–Kreps equation (13.A.2) has a unique solution, and the
iterates `p_{j+1} = T pⱼ` converge to it from any initial guess. -/
theorem hk_Tmax_fixed [Nonempty S] {Pa Pb : Matrix S S ℝ} (hPa0 : ∀ s s', 0 ≤ Pa s s')
    (hPb0 : ∀ s s', 0 ≤ Pb s s') (hPa : ∀ s, ∑ s', Pa s s' = 1) (hPb : ∀ s, ∑ s', Pb s s' = 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (d : S → ℝ) :
    ∃ p, hk_Tmax β Pa Pb d p = p ∧ (∀ q, hk_Tmax β Pa Pb d q = q → q = p) ∧
      ∀ p₀, Filter.Tendsto (fun n => (hk_Tmax β Pa Pb d)^[n] p₀) Filter.atTop (nhds p) :=
  apb_exists_unique_fixed hβ0 hβ1 (hk_shrink (fun _ _ h => hk_Tmax_mono hPa0 hPb0 hβ0 d h)
    (hk_Tmax_discount hPa hPb β d))

/-- LS, (13.A.4), p. 540: the pessimistic equation has a unique solution, computable by
iteration. -/
theorem hk_Tmin_fixed [Nonempty S] {Pa Pb : Matrix S S ℝ} (hPa0 : ∀ s s', 0 ≤ Pa s s')
    (hPb0 : ∀ s s', 0 ≤ Pb s s') (hPa : ∀ s, ∑ s', Pa s s' = 1) (hPb : ∀ s, ∑ s', Pb s s' = 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (d : S → ℝ) :
    ∃ p, hk_Tmin β Pa Pb d p = p ∧ (∀ q, hk_Tmin β Pa Pb d q = q → q = p) ∧
      ∀ p₀, Filter.Tendsto (fun n => (hk_Tmin β Pa Pb d)^[n] p₀) Filter.atTop (nhds p) :=
  apb_exists_unique_fixed hβ0 hβ1 (hk_shrink (fun _ _ h => hk_Tmin_mono hPa0 hPb0 hβ0 d h)
    (hk_Tmin_discount hPa hPb β d))

/-- LS, p. 538: the Harrison–Kreps price weakly exceeds the homogeneous-belief price of type
`a` (and, symmetrically, of type `b`): `p ≥ pₐ`. -/
theorem hk_le_max_price {Pa Pb : Matrix S S ℝ} (hPa0 : ∀ s s', 0 ≤ Pa s s')
    (hPa : ∀ s, ∑ s', Pa s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {d p pa : S → ℝ}
    (hp : ∀ s, p s = hk_Tmax β Pa Pb d p s) (hpa : ∀ s, pa s = β * hk_val Pa d pa s) (s : S) :
    pa s ≤ p s := by
  have := apb_nonneg_of_le_mulVec hPa0 hPa hβ0 hβ1 (x := fun s => p s - pa s) (fun s => by
    have h1 : β * hk_val Pa d p s ≤ p s := by
      rw [hp s]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hβ0
    have e : β * ∑ s', Pa s s' * (p s' - pa s') = β * hk_val Pa d p s - β * hk_val Pa d pa s := by
      simp only [hk_val, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun s' _ => by ring
    rw [e]
    linarith [hpa s]) s
  linarith

/-- LS, p. 540: the pessimistic price lies weakly below the homogeneous-belief price of type `a`
(and, symmetrically, of type `b`): `p̌ ≤ pₐ`. -/
theorem hk_min_price_le {Pa Pb : Matrix S S ℝ} (hPa0 : ∀ s s', 0 ≤ Pa s s')
    (hPa : ∀ s, ∑ s', Pa s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {d p pa : S → ℝ}
    (hp : ∀ s, p s = hk_Tmin β Pa Pb d p s) (hpa : ∀ s, pa s = β * hk_val Pa d pa s) (s : S) :
    p s ≤ pa s := by
  have := apb_nonneg_of_le_mulVec hPa0 hPa hβ0 hβ1 (x := fun s => pa s - p s) (fun s => by
    have h1 : p s ≤ β * hk_val Pa d p s := by
      rw [hp s]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) hβ0
    have e : β * ∑ s', Pa s s' * (pa s' - p s') = β * hk_val Pa d pa s - β * hk_val Pa d p s := by
      simp only [hk_val, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun s' _ => by ring
    rw [e]
    linarith [hpa s]) s
  linarith

/-! ### The book's example (Table 13.A.1) -/

/-- LS, p. 535: type `a`'s beliefs `Pₐ = [1/2 1/2; 2/3 1/3]`. -/
noncomputable def hk_Pa : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 2 / 3, 1 / 3]

/-- LS, p. 536: type `b`'s beliefs `P_b = [2/3 1/3; 1/4 3/4]`. -/
noncomputable def hk_Pb : Matrix (Fin 2) (Fin 2) ℝ := !![2 / 3, 1 / 3; 1 / 4, 3 / 4]

/-- LS, p. 535: the dividend `d = 0` in state 1 and `1` in state 2. -/
noncomputable def hk_d : Fin 2 → ℝ := ![0, 1]

/-- LS, p. 536: the invariant distributions are `πₐ = (4/7, 3/7) ≈ (.57, .43)` and
`π_b = (3/7, 4/7) ≈ (.43, .57)`. -/
theorem hk_invariant :
    ![(4 : ℝ) / 7, 3 / 7] ᵥ* hk_Pa = ![4 / 7, 3 / 7] ∧
      ![(3 : ℝ) / 7, 4 / 7] ᵥ* hk_Pb = ![3 / 7, 4 / 7] := by
  constructor <;> funext j <;> fin_cases j <;>
    simp [hk_Pa, hk_Pb, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- LS, §13.A.1, p. 536: in state 1 type `a` puts more probability on the high dividend next
period, in state 2 type `b` does, and in the long run type `b` is the more optimistic. -/
theorem hk_optimism :
    hk_Pb 0 1 < hk_Pa 0 1 ∧ hk_Pa 1 1 < hk_Pb 1 1 ∧ (3 : ℝ) / 7 < 4 / 7 := by
  simp [hk_Pa, hk_Pb]
  norm_num

/-- LS, Table 13.A.1, row 1, p. 539: `pₐ = (4/3, 11/9)` solves (13.A.1) under `Pₐ`. -/
theorem hk_table_pa : ∀ s, ![(4 : ℝ) / 3, 11 / 9] s = 3 / 4 * hk_val hk_Pa hk_d ![4 / 3, 11 / 9] s
    := by
  intro s
  fin_cases s <;> simp [hk_val, hk_Pa, hk_d, Fin.sum_univ_two] <;> norm_num

/-- LS, Table 13.A.1, row 2, p. 539: `p_b = (16/11, 21/11)` solves (13.A.1) under `P_b`. -/
theorem hk_table_pb :
    ∀ s, ![(16 : ℝ) / 11, 21 / 11] s = 3 / 4 * hk_val hk_Pb hk_d ![16 / 11, 21 / 11] s := by
  intro s
  fin_cases s <;> simp [hk_val, hk_Pb, hk_d, Fin.sum_univ_two] <;> norm_num

/-- LS, Table 13.A.1, row 3, p. 539: `p = (24/13, 27/13)` solves (13.A.2); type `a` is the
marginal (more optimistic) investor in state 1 and type `b` in state 2. -/
theorem hk_table_p :
    (∀ s, ![(24 : ℝ) / 13, 27 / 13] s = hk_Tmax (3 / 4) hk_Pa hk_Pb hk_d ![24 / 13, 27 / 13] s) ∧
      hk_val hk_Pb hk_d ![24 / 13, 27 / 13] 0 < hk_val hk_Pa hk_d ![24 / 13, 27 / 13] 0 ∧
      hk_val hk_Pa hk_d ![24 / 13, 27 / 13] 1 < hk_val hk_Pb hk_d ![24 / 13, 27 / 13] 1 := by
  refine ⟨fun s => ?_, ?_, ?_⟩
  · fin_cases s <;> simp [hk_Tmax, hk_val, hk_Pa, hk_Pb, hk_d, Fin.sum_univ_two] <;> norm_num
  · simp [hk_val, hk_Pa, hk_Pb, hk_d, Fin.sum_univ_two]
    norm_num
  · simp [hk_val, hk_Pa, hk_Pb, hk_d, Fin.sum_univ_two]
    norm_num

/-- LS, Table 13.A.1, rows 4–5, pp. 538–539: `p̂ₐ = (p(1), βhk_val Pₐ(2)) = (24/13, 22/13)`,
`p̂_b = (βhk_val P_b(1), p(2)) = (22/13, 27/13)`, so `p̂ₐ(2) < p(2)` and `p̂_b(1) < p(1)`. -/
theorem hk_table_phat :
    3 / 4 * hk_val hk_Pa hk_d ![24 / 13, 27 / 13] 1 = 22 / 13 ∧
      3 / 4 * hk_val hk_Pb hk_d ![24 / 13, 27 / 13] 0 = 22 / 13 ∧
      (22 : ℝ) / 13 < 27 / 13 ∧ (22 : ℝ) / 13 < 24 / 13 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩ <;>
    simp [hk_val, hk_Pa, hk_Pb, hk_d, Fin.sum_univ_two] <;> norm_num

/-- LS, Table 13.A.1, row 6, p. 539: `p̌ = (1, 1)` solves (13.A.4). -/
theorem hk_table_pcheck :
    ∀ s, ![(1 : ℝ), 1] s = hk_Tmin (3 / 4) hk_Pa hk_Pb hk_d ![1, 1] s := by
  intro s
  fin_cases s <;> simp [hk_Tmin, hk_val, hk_Pa, hk_Pb, hk_d, Fin.sum_univ_two] <;> norm_num

/-- LS, pp. 538 and 540: in the example the inequalities are strict: `p > max(pₐ, p_b)` (a
bubble: every investor values the asset above its fundamental value) and
`p̌ < min(pₐ, p_b)` in both states. -/
theorem hk_table_bubble :
    (4 : ℝ) / 3 < 24 / 13 ∧ (16 : ℝ) / 11 < 24 / 13 ∧ (11 : ℝ) / 9 < 27 / 13 ∧
      (21 : ℝ) / 11 < 27 / 13 ∧ (1 : ℝ) < 4 / 3 ∧ (1 : ℝ) < 16 / 11 ∧ (1 : ℝ) < 11 / 9 ∧
      (1 : ℝ) < 21 / 11 := by
  norm_num

/-- LS, Table 13.A.1, p. 539: the printed values are the exact prices rounded to two decimals
(`|exact − printed| < 0.005`). -/
theorem hk_table_rounding :
    |(4 : ℝ) / 3 - 1.33| < 0.005 ∧ |(11 : ℝ) / 9 - 1.22| < 0.005 ∧
      |(16 : ℝ) / 11 - 1.45| < 0.005 ∧ |(21 : ℝ) / 11 - 1.91| < 0.005 ∧
      |(24 : ℝ) / 13 - 1.85| < 0.005 ∧ |(27 : ℝ) / 13 - 2.08| < 0.005 ∧
      |(22 : ℝ) / 13 - 1.69| < 0.005 := by
  norm_num [abs_lt]

end LS.AssetPricingTheory
