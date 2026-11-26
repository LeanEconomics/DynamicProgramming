/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingTheory.Euler
import LSAssetPricingTheory.HarrisonKreps
import LSCompleteMarkets.Recursive

/-!
# Exercises of Chapter 13

Ljungqvist and Sargent, Exercises 13.1–13.5, pp. 544–548.

* 13.1 (Markov economy, CRRA, `C_{t+1} = λ_{t+1}C_t`): (a) Arrow prices `Qᵢⱼ = βPᵢⱼλ̄ⱼ^{−γ}`
  (`exercise_13_1_a`); (b) two-step prices `Q²` (`exercise_13_1_b`); (c) the tree price
  `p = wC`, `w = (I − βPΛ^{1−γ})⁻¹βPΛ^{1−γ}𝟙`, with `βPΛ^{1−γ} = QΛ` (`exercise_13_1_c`);
  (d)–(e) the call-option Bellman operator `TY(i, C) = max{wᵢC − p̌, Σⱼ QᵢⱼY(j, λ̄ⱼC)}` shrinks
  the `C`-weighted sup distance by the largest row sum `κ` of `βPΛ^{1−γ}`
  (`exercise_13_1_e`), so it has at most one solution with weighted-bounded differences when
  `κ < 1` (`exercise_13_1_e_unique`).
* 13.2: (a), (b) the counterparts of Table 13.A.1 (`exercise_13_2_a`, `exercise_13_2_b`);
  (c) Blackwell's conditions for the operator of (13.A.2) (`exercise_13_2_c`).
* 13.3 (consol): (a) the Euler equation (`exercise_13_3_a`); (b) `p(λ) = ζ(I − A)⁻¹A𝟙` with
  `A = βPΛ^{−γ}`, and `ρ(A) < 1` iff a unique positive price exists (`exercise_13_3_b`,
  `exercise_13_3_b_iff`); (c) call and (d) put options on the consol: their Bellman equations have
  unique solutions computed by iteration when the row sums of `A` are below one
  (`exercise_13_3_c`, `exercise_13_3_d`).
* 13.4 (deterministic baby Lucas): (a) `c_{t+1}/c_t = (Q(t, t+1)/β)^{−1/γ}` (`exercise_13_4_a`);
  (b) the constant growth factor with `X_t = φᵗX₀` (`exercise_13_4_b`); (c) the plan
  `c_t = (1 − ρ)gᵗ`, its time-0 budget and bond holdings `b_t = gᵗ` (`exercise_13_4_c`); (d) with
  `δ = β`, `γ = θ`, `g = φ` and prices are those that support `c ∝ X`, but `c = X` only if
  `X₀ = 1 − βφ^{1−γ}` (`exercise_13_4_d`, `exercise_13_4_d_cannot`).
* 13.5 (stochastic baby Lucas): (a) the first-order conditions force `c ∝ x`
  (`exercise_13_5_a_growth`, `exercise_13_5_a_euler`); the value `v = x + Qv` exists, is unique
  and positive (`exercise_13_5_a_value`); the plan `c = x/v(s₀)` with Arrow holdings
  `a(i → j) = v(j)/v(s₀)` satisfies the budgets (`exercise_13_5_a_budget`); (b) the prices are
  those that support `c ∝ x` (`exercise_13_5_b`).
-/

namespace LS.AssetPricingTheory

open Matrix Filter Topology SargentStachurski.StochasticDiscounting

/-! ### Exercise 13.1 -/

/-- LS, Exercise 13.1(a), p. 544: the price of the Arrow security paying in growth state `j`
next period is `Qᵢⱼ = βPᵢⱼU'(λ̄ⱼC)/U'(C) = βPᵢⱼλ̄ⱼ^{−γ}`. -/
theorem exercise_13_1_a {β P lam C γ : ℝ} (hlam : 0 < lam) (hC : 0 < C) :
    β * P * ((lam * C) ^ (-γ) / C ^ (-γ)) = β * P * lam ^ (-γ) := by
  rw [Real.mul_rpow hlam.le hC.le, mul_div_assoc, div_self (Real.rpow_pos_of_pos hC _).ne',
    mul_one]

/-- The one-step Arrow price matrix of Exercise 13.1, `Qᵢⱼ = βPᵢⱼλ̄ⱼ^{−γ}`. -/
noncomputable def ex_Q {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (β γ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => β * P i j * lam j ^ (-γ)

/-- LS, Exercise 13.1(b), p. 544: the two-step Arrow price (from state `i` to state `j` in two
periods) is `Σₖ β²PᵢₖPₖⱼ(λ̄ₖλ̄ⱼ)^{−γ} = (Q²)ᵢⱼ`. -/
theorem exercise_13_1_b {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) {lam : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) (β γ : ℝ) (i j : Fin n) :
    ∑ k, β ^ 2 * P i k * P k j * (lam k * lam j) ^ (-γ) = (ex_Q P lam β γ ^ 2) i j := by
  rw [show ex_Q P lam β γ ^ 2 = ex_Q P lam β γ * ex_Q P lam β γ from pow_two _, mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ex_Q, Matrix.of_apply]
  rw [Real.mul_rpow (hlam k).le (hlam j).le]
  ring

/-- LS, Exercise 13.1(c), p. 544: the tree price is `p(i, C) = wᵢC`, where (by the resolvent
formula) `w = (I − A)⁻¹A𝟙`, `A = βPΛ^{1−γ} = QΛ`, whenever `ρ(A) < 1`. -/
theorem exercise_13_1_c {n : ℕ} [NeZero n] (P : Matrix (Fin n) (Fin n) ℝ) {lam : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) {β γ : ℝ} (hρ : specRad (lt_growthA P lam β γ) < 1)
    (w : Fin n → ℝ) :
    (∀ i, w i = ∑ j, ex_Q P lam β γ i j * lam j * (w j + 1)) ↔
      w = (1 - lt_growthA P lam β γ)⁻¹ *ᵥ (lt_growthA P lam β γ *ᵥ fun _ => 1) := by
  have e : ∀ i j, ex_Q P lam β γ i j * lam j = lt_growthA P lam β γ i j := fun i j => by
    simp only [ex_Q, lt_growthA, Matrix.of_apply]
    rw [sub_eq_add_neg, add_comm, Real.rpow_add (hlam j), Real.rpow_one]
    ring
  simp only [e]
  exact lt_growth_unique hρ w

/-- LS, Exercise 13.1(d), p. 544: the Bellman operator for the infinite-horizon call option on
the tree struck at `p̌`: `TY(i, C) = max{wᵢC − p̌, Σⱼ QᵢⱼY(j, λ̄ⱼC)}`. -/
noncomputable def ex_callOp {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (lam w : Fin n → ℝ)
    (pcheck : ℝ) (Y : Fin n → ℝ → ℝ) (i : Fin n) (C : ℝ) : ℝ :=
  max (w i * C - pcheck) (∑ j, Q i j * Y j (lam j * C))

/-- LS, Exercise 13.1(e), p. 544: the operator `T` is a contraction in the `C`-weighted sup
distance: if `|Y₁ − Y₂|(j, C') ≤ DC'` for all `j` and `C' > 0`, then
`|TY₁ − TY₂|(i, C) ≤ κDC`, where `κ ≥ Σⱼ Qᵢⱼλ̄ⱼ` (the row sums of `βPΛ^{1−γ}`). -/
theorem exercise_13_1_e {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i j, 0 ≤ Q i j)
    {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) {κ : ℝ} (hκ : ∀ i, ∑ j, Q i j * lam j ≤ κ)
    (w : Fin n → ℝ) (pcheck : ℝ) {Y₁ Y₂ : Fin n → ℝ → ℝ} {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ j C', 0 < C' → |Y₁ j C' - Y₂ j C'| ≤ D * C') (i : Fin n) {C : ℝ} (hC : 0 < C) :
    |ex_callOp Q lam w pcheck Y₁ i C - ex_callOp Q lam w pcheck Y₂ i C| ≤ κ * D * C := by
  unfold ex_callOp
  rw [max_comm (w i * C - pcheck), max_comm (w i * C - pcheck)]
  refine (abs_max_sub_max_le_abs _ _ (w i * C - pcheck)).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |Q i j * Y₁ j (lam j * C) - Q i j * Y₂ j (lam j * C)|
      ≤ ∑ j, Q i j * lam j * (D * C) := Finset.sum_le_sum fun j _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hQ i j), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hQ i j)
        have := hD j (lam j * C) (mul_pos (hlam j) hC)
        linarith
    _ = (∑ j, Q i j * lam j) * (D * C) := by rw [Finset.sum_mul]
    _ ≤ κ * (D * C) := mul_le_mul_of_nonneg_right (hκ i) (mul_nonneg hD0 hC.le)
    _ = κ * D * C := by ring

/-- LS, Exercise 13.1(e), p. 544: when `κ < 1`, two solutions of the call-option Bellman
equation whose difference is bounded by `DC` coincide (for `C > 0`). -/
theorem exercise_13_1_e_unique {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i j, 0 ≤ Q i j)
    {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hκ : ∀ i, ∑ j, Q i j * lam j ≤ κ) (w : Fin n → ℝ) (pcheck : ℝ)
    {Y₁ Y₂ : Fin n → ℝ → ℝ} (h₁ : ∀ i C, 0 < C → Y₁ i C = ex_callOp Q lam w pcheck Y₁ i C)
    (h₂ : ∀ i C, 0 < C → Y₂ i C = ex_callOp Q lam w pcheck Y₂ i C) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ j C', 0 < C' → |Y₁ j C' - Y₂ j C'| ≤ D * C') :
    ∀ i C, 0 < C → Y₁ i C = Y₂ i C := by
  have hk : ∀ k : ℕ, ∀ j C', 0 < C' → |Y₁ j C' - Y₂ j C'| ≤ κ ^ k * D * C' := by
    intro k
    induction k with
    | zero => simpa using hD
    | succ k ih =>
      intro j C' hC'
      rw [h₁ j C' hC', h₂ j C' hC']
      have := exercise_13_1_e hQ hlam hκ w pcheck (mul_nonneg (pow_nonneg hκ0 k) hD0) ih j hC'
      calc _ ≤ κ * (κ ^ k * D) * C' := this
        _ = κ ^ (k + 1) * D * C' := by ring
  intro i C hC
  have ht : Tendsto (fun k : ℕ => κ ^ k * D * C) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const D).mul_const C
  have h0 : |Y₁ i C - Y₂ i C| ≤ 0 := ge_of_tendsto' ht fun k => hk k i C hC
  have := abs_nonpos_iff.1 h0
  linarith

/-! ### Exercise 13.2 -/

/-- LS, Exercise 13.2(a), p. 545: with `Pₐ = [1/2 1/2; 3/4 1/4]`, `P_b = [3/4 1/4; 1/2 1/2]` and
`β = 3/4`: `pₐ = (24/19, 21/19)`, `p_b = (12/13, 15/13)`, the optimistic price
`p = (3/2, 3/2)` (type `a` marginal in state 1, `b` in state 2), `p̂ₐ(2) = p̂_b(1) = 21/16`,
and the pessimistic price `p̌ = (3/4, 3/4)`. -/
theorem exercise_13_2_a :
    let Pa : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 3 / 4, 1 / 4]
    let Pb : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 2, 1 / 2]
    (∀ s, ![(24 : ℝ) / 19, 21 / 19] s = 3 / 4 * hk_val Pa hk_d ![24 / 19, 21 / 19] s) ∧
    (∀ s, ![(12 : ℝ) / 13, 15 / 13] s = 3 / 4 * hk_val Pb hk_d ![12 / 13, 15 / 13] s) ∧
    (∀ s, ![(3 : ℝ) / 2, 3 / 2] s = hk_Tmax (3 / 4) Pa Pb hk_d ![3 / 2, 3 / 2] s) ∧
    hk_val Pb hk_d ![3 / 2, 3 / 2] 0 < hk_val Pa hk_d ![3 / 2, 3 / 2] 0 ∧
    hk_val Pa hk_d ![3 / 2, 3 / 2] 1 < hk_val Pb hk_d ![3 / 2, 3 / 2] 1 ∧
    3 / 4 * hk_val Pa hk_d ![3 / 2, 3 / 2] 1 = 21 / 16 ∧
    3 / 4 * hk_val Pb hk_d ![3 / 2, 3 / 2] 0 = 21 / 16 ∧
    (∀ s, ![(3 : ℝ) / 4, 3 / 4] s = hk_Tmin (3 / 4) Pa Pb hk_d ![3 / 4, 3 / 4] s) := by
  intro Pa Pb
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, ?_, ?_, ?_, ?_, fun s => ?_⟩ <;>
    try fin_cases s
  all_goals simp [Pa, Pb, hk_Tmax, hk_Tmin, hk_val, hk_d, Fin.sum_univ_two]
  all_goals norm_num

/-- LS, Exercise 13.2(b), p. 545: with `Pₐ = [1/2 1/2; 1/2 1/2]`, `P_b = [3/4 1/4; 2/3 1/3]` and
`β = 3/4`: `pₐ = (3/2, 3/2)`, `p_b = (4/5, 13/15)`, the optimistic price `p = pₐ` (type `a` is
marginal in both states), `p̂_b(1) = 21/16`, and the pessimistic price `p̌ = p_b`. -/
theorem exercise_13_2_b :
    let Pa : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
    let Pb : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 2 / 3, 1 / 3]
    (∀ s, ![(3 : ℝ) / 2, 3 / 2] s = 3 / 4 * hk_val Pa hk_d ![3 / 2, 3 / 2] s) ∧
    (∀ s, ![(4 : ℝ) / 5, 13 / 15] s = 3 / 4 * hk_val Pb hk_d ![4 / 5, 13 / 15] s) ∧
    (∀ s, ![(3 : ℝ) / 2, 3 / 2] s = hk_Tmax (3 / 4) Pa Pb hk_d ![3 / 2, 3 / 2] s) ∧
    (∀ s, hk_val Pb hk_d ![3 / 2, 3 / 2] s < hk_val Pa hk_d ![3 / 2, 3 / 2] s) ∧
    3 / 4 * hk_val Pb hk_d ![3 / 2, 3 / 2] 0 = 21 / 16 ∧
    (∀ s, ![(4 : ℝ) / 5, 13 / 15] s = hk_Tmin (3 / 4) Pa Pb hk_d ![4 / 5, 13 / 15] s) := by
  intro Pa Pb
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, ?_, fun s => ?_⟩ <;>
    try fin_cases s
  all_goals simp [Pa, Pb, hk_Tmax, hk_Tmin, hk_val, hk_d, Fin.sum_univ_two]
  all_goals norm_num

/-- LS, Exercise 13.2(c), p. 545: the operator `T` of (13.A.2) satisfies Blackwell's sufficient
conditions — monotonicity and discounting `T(p + a) = Tp + βa` — and hence is a contraction of
modulus `β` in the sup norm. -/
theorem exercise_13_2_c {S : Type*} [Fintype S] [Nonempty S] {Pa Pb : Matrix S S ℝ}
    (hPa0 : ∀ s s', 0 ≤ Pa s s') (hPb0 : ∀ s s', 0 ≤ Pb s s') (hPa : ∀ s, ∑ s', Pa s s' = 1)
    (hPb : ∀ s, ∑ s', Pb s s' = 1) {β : ℝ} (hβ : 0 ≤ β) (d : S → ℝ) :
    (∀ p q : S → ℝ, p ≤ q → hk_Tmax β Pa Pb d p ≤ hk_Tmax β Pa Pb d q) ∧
      (∀ (p : S → ℝ) (a : ℝ) (s : S),
        hk_Tmax β Pa Pb d (fun x => p x + a) s = hk_Tmax β Pa Pb d p s + β * a) ∧
      ∀ p q : S → ℝ, StokeyLucasPrescott.MathematicalPreliminaries.IsBdd p →
        StokeyLucasPrescott.MathematicalPreliminaries.IsBdd q →
        StokeyLucasPrescott.MathematicalPreliminaries.supDist (hk_Tmax β Pa Pb d p)
          (hk_Tmax β Pa Pb d q) ≤ β * StokeyLucasPrescott.MathematicalPreliminaries.supDist p q :=
  ⟨fun _ _ h => hk_Tmax_mono hPa0 hPb0 hβ d h, hk_Tmax_discount hPa hPb β d,
    fun _ _ hp hq => hk_Tmax_contraction hPa0 hPb0 hPa hPb hβ d hp hq⟩

/-! ### Exercise 13.3 -/

/-- LS, Exercise 13.3(a), p. 546: an investor who takes the consol price process and her own
consumption plan as given, and is at an interior optimum in her consol holding `N`, satisfies
`u'(c_t)p_t = βE_t[u'(c_{t+1})(ζ + p_{t+1})]` ((13.2.5) with dividend `ζ`). -/
theorem exercise_13_3_a {S : Type*} [Fintype S] {u : ℝ → ℝ} {V : S → ℝ → ℝ} {pr p' du' : S → ℝ}
    {β A Rinv p L N du ζ : ℝ} (hu : HasDerivAt u du (A - Rinv * L - p * N))
    (hV : ∀ s, HasDerivAt (V s) (du' s) (L + (p' s + ζ) * N))
    (hmax : IsLocalMax (fun N' => eu_obj u V pr p' (fun _ => ζ) β A Rinv p L N') N) :
    du * p = β * ∑ s, pr s * ((ζ + p' s) * du' s) :=
  eq_13_2_5 hu hV hmax

/-- LS, Exercise 13.3(b), p. 546: with `c_{t+1} = λ_{t+1}c_t` the stochastic discount factor is
`λ^{−γ} = λ^{1−(γ+1)}`, so the consol price `p(λ)` solves
`p_i = Σⱼ Aᵢⱼ(ζ + pⱼ)`, `A = βPΛ^{−γ}` (`lt_growthA` at `γ + 1`). When `ρ(A) < 1` its unique
solution is `p = ζ(I − A)⁻¹A𝟙`. -/
theorem exercise_13_3_b {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    {β γ ζ : ℝ} (hζ : ζ ≠ 0) (hρ : specRad (lt_growthA P lam β (γ + 1)) < 1) (p : Fin n → ℝ) :
    (∀ i, p i = ∑ j, lt_growthA P lam β (γ + 1) i j * (ζ + p j)) ↔
      p = ζ • ((1 - lt_growthA P lam β (γ + 1))⁻¹ *ᵥ (lt_growthA P lam β (γ + 1) *ᵥ fun _ => 1))
      := by
  have e := lt_growth_unique hρ (fun i => p i / ζ)
  constructor
  · intro h
    have hw : ∀ i, p i / ζ = ∑ j, lt_growthA P lam β (γ + 1) i j * (p j / ζ + 1) := fun i => by
      rw [h i, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by field_simp; ring
    have := e.1 hw
    funext i
    have hi := congrFun this i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [← hi]
    field_simp
  · intro h
    have hw : (fun i => p i / ζ) =
        (1 - lt_growthA P lam β (γ + 1))⁻¹ *ᵥ (lt_growthA P lam β (γ + 1) *ᵥ fun _ => 1) := by
      funext i
      rw [h]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    have := e.2 hw
    intro i
    have hi := this i
    have hpi : p i = ζ * (p i / ζ) := by field_simp
    rw [hpi, hi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by field_simp; ring

/-- LS, Exercise 13.3(b), p. 546: with growth rates `λ > 0`, `β > 0` and a Markov `P`,
`ρ(βPΛ^{−γ}) < 1` is necessary and sufficient for a unique positive consol price-coupon
ratio. -/
theorem exercise_13_3_b_iff {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsMarkov P)
    {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    specRad (lt_growthA P lam β (γ + 1)) < 1 ↔
      ∃! w : Fin n → ℝ, (∀ i, 0 < w i) ∧
        IsExDivPrice (lt_growthA P lam β (γ + 1)) (fun _ => 1) w :=
  lt_growth_iff hP hlam hβ (γ + 1)

/-- An operator `w ↦ max(g, Aw)` (`A ≥ 0` with row sums at most `κ`) shrinks sup distances by
`κ`. -/
theorem ex_option_shrink {S : Type*} [Fintype S] {A : Matrix S S ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {κ : ℝ} (hκ : ∀ i, ∑ j, A i j ≤ κ) (g : S → ℝ) (f f' : S → ℝ) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ s, |f s - f' s| ≤ D) (i : S) :
    |max (g i) (∑ j, A i j * f j) - max (g i) (∑ j, A i j * f' j)| ≤ κ * D := by
  rw [max_comm (g i), max_comm (g i)]
  refine (abs_max_sub_max_le_abs _ _ (g i)).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |A i j * f j - A i j * f' j| ≤ ∑ j, A i j * D := Finset.sum_le_sum fun j _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hA i j)]
        exact mul_le_mul_of_nonneg_left (hD j) (hA i j)
    _ = (∑ j, A i j) * D := by rw [Finset.sum_mul]
    _ ≤ κ * D := mul_le_mul_of_nonneg_right (hκ i) hD0

/-- An operator `w ↦ max(g, Aw)` with nonnegative `A` whose row sums are at most `κ < 1` has a
unique fixed point, reached by iteration from any start. -/
theorem ex_option_fixed {S : Type*} [Fintype S] [Nonempty S] {A : Matrix S S ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hκ : ∀ i, ∑ j, A i j ≤ κ)
    (g : S → ℝ) :
    ∃ w, (fun i => max (g i) (∑ j, A i j * w j)) = w ∧
      (∀ w', (fun i => max (g i) (∑ j, A i j * w' j)) = w' → w' = w) ∧
      ∀ w₀, Tendsto (fun k => (fun f : S → ℝ => fun i => max (g i) (∑ j, A i j * f j))^[k] w₀)
        atTop (𝓝 w) := by
  refine apb_exists_unique_fixed hκ0 hκ1 fun f f' D hD s => ?_
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD s)
  exact ex_option_shrink hA hκ g f f' D hD0 hD s

/-- LS, Exercise 13.3(c), p. 546: the infinite-horizon call option on the consol struck at
`p_S` satisfies `w(λᵢ) = max{p(λᵢ) − p_S, Σⱼ Aᵢⱼw(λⱼ)}`, `A = βPΛ^{−γ}`; when every row sum of
`A` (the one-period bond price `R₁(λᵢ)⁻¹`) is at most `κ < 1`, this Bellman equation has a
unique solution, the limit of successive approximations. -/
theorem exercise_13_3_c {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) {β γ κ : ℝ} (hβ : 0 ≤ β)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hκ : ∀ i, ∑ j, lt_growthA P lam β (γ + 1) i j ≤ κ)
    (p : Fin n → ℝ) (pS : ℝ) :
    ∃ w, (fun i => max (p i - pS) (∑ j, lt_growthA P lam β (γ + 1) i j * w j)) = w ∧
      (∀ w', (fun i => max (p i - pS) (∑ j, lt_growthA P lam β (γ + 1) i j * w' j)) = w' →
        w' = w) ∧
      ∀ w₀, Tendsto (fun k => (fun f : Fin n → ℝ => fun i => max (p i - pS)
        (∑ j, lt_growthA P lam β (γ + 1) i j * f j))^[k] w₀) atTop (𝓝 w) :=
  ex_option_fixed (fun i j => mul_nonneg hβ (mul_nonneg (hP i j)
    (Real.rpow_pos_of_pos (hlam j) _).le)) hκ0 hκ1 hκ (fun i => p i - pS)

/-- LS, Exercise 13.3(d), p. 547: the infinite-horizon put option on the consol,
`J(λᵢ) = max{p_S − p(λᵢ), Σⱼ AᵢⱼJ(λⱼ)}`, likewise has a unique solution computed by
iteration. -/
theorem exercise_13_3_d {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) {β γ κ : ℝ} (hβ : 0 ≤ β)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hκ : ∀ i, ∑ j, lt_growthA P lam β (γ + 1) i j ≤ κ)
    (p : Fin n → ℝ) (pS : ℝ) :
    ∃ J, (fun i => max (pS - p i) (∑ j, lt_growthA P lam β (γ + 1) i j * J j)) = J ∧
      (∀ J', (fun i => max (pS - p i) (∑ j, lt_growthA P lam β (γ + 1) i j * J' j)) = J' →
        J' = J) ∧
      ∀ J₀, Tendsto (fun k => (fun f : Fin n → ℝ => fun i => max (pS - p i)
        (∑ j, lt_growthA P lam β (γ + 1) i j * f j))^[k] J₀) atTop (𝓝 J) :=
  ex_option_fixed (fun i j => mul_nonneg hβ (mul_nonneg (hP i j)
    (Real.rpow_pos_of_pos (hlam j) _).le)) hκ0 hκ1 hκ (fun i => pS - p i)

/-! ### Exercise 13.4 -/

/-- For `x, y > 0` and `γ ≠ 0`: `x^{−γ} = y ↔ x = y^{−1/γ}`. -/
theorem ex_rpow_neg_iff {x y γ : ℝ} (hx : 0 < x) (hy : 0 < y) (hγ : γ ≠ 0) :
    x ^ (-γ) = y ↔ x = y ^ (-1 / γ) := by
  constructor
  · rintro rfl
    rw [← Real.rpow_mul hx.le]
    field_simp
    simp
  · rintro rfl
    rw [← Real.rpow_mul hy.le]
    field_simp
    simp

/-- LS, Exercise 13.4(a), p. 547: the first-order condition
`βᵗ⁺¹c_{t+1}^{−γ} = Q(t, t+1)βᵗc_t^{−γ}` is equivalent to
`c_{t+1}/c_t = (δX_{t+1}^{−θ}X_t^{θ}/β)^{−1/γ}` (for `Q = δ(X_{t+1}/X_t)^{−θ}`). -/
theorem exercise_13_4_a {β δ θ γ c c' X X' : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hγ : γ ≠ 0)
    (hc : 0 < c) (hc' : 0 < c') (hX : 0 < X) (hX' : 0 < X') :
    β * c' ^ (-γ) = δ * (X' / X) ^ (-θ) * c ^ (-γ) ↔
      c' / c = (δ * X' ^ (-θ) * X ^ θ / β) ^ (-1 / γ) := by
  have hcpos : 0 < c ^ (-γ) := Real.rpow_pos_of_pos hc _
  have hQ : δ * (X' / X) ^ (-θ) = δ * X' ^ (-θ) * X ^ θ := by
    rw [Real.div_rpow hX'.le hX.le, Real.rpow_neg hX.le, div_inv_eq_mul, mul_assoc]
  rw [← ex_rpow_neg_iff (div_pos hc' hc) (div_pos (by positivity) hβ) hγ,
    Real.div_rpow hc'.le hc.le, ← hQ]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    field_simp at h
    linarith

/-- LS, Exercise 13.4(b), p. 547: with `X_t = φᵗX₀`, `Q(t, t+1) = δφ^{−θ}` for every `t`, so the
optimal growth factor `c_{t+1}/c_t = (δφ^{−θ}/β)^{−1/γ}` is constant. -/
theorem exercise_13_4_b {δ θ φ X0 : ℝ} (hφ : 0 < φ) (hX0 : 0 < X0) (t : ℕ) :
    δ * (φ ^ (t + 1) * X0 / (φ ^ t * X0)) ^ (-θ) = δ * φ ^ (-θ) := by
  have : φ ^ (t + 1) * X0 / (φ ^ t * X0) = φ := by
    rw [pow_succ]
    field_simp
  rw [this]

/-- LS, Exercise 13.4(c), p. 548: with `Q = δφ^{−θ} > 0`, growth factor `g > 0` and
`ρ = Qg ∈ [0, 1)` (the condition for the objects to be well defined), the plan
`c_t = (1 − ρ)gᵗ` exhausts the time-0 budget `Σ_t Qᵗc_t = 1`, grows at `g`, and is financed by
holding `b_t = gᵗ` one-period bonds: `c_t + Qb_{t+1} = b_t`, `b₀ = 1`. -/
theorem exercise_13_4_c {Q g : ℝ} (hρ0 : 0 ≤ Q * g) (hρ1 : Q * g < 1) :
    HasSum (fun t : ℕ => Q ^ t * ((1 - Q * g) * g ^ t)) 1 ∧
      (∀ t : ℕ, (1 - Q * g) * g ^ (t + 1) = g * ((1 - Q * g) * g ^ t)) ∧
      (∀ t : ℕ, (1 - Q * g) * g ^ t + Q * g ^ (t + 1) = g ^ t) ∧ g ^ 0 = 1 := by
  refine ⟨?_, fun t => by ring, fun t => by ring, pow_zero g⟩
  have h := (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (1 - Q * g)
  have e : (1 - Q * g) * (1 - Q * g)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  rw [e] at h
  convert h using 1
  funext t
  rw [mul_pow]
  ring

/-- LS, Exercise 13.4(d), p. 548: with `δ = β` and `γ = θ` the growth factor is
`g = (βφ^{−γ}/β)^{−1/γ} = φ`, so `c_t ∝ X_t`, and the bond price equals
`β(c_{t+1}/c_t)^{−γ}`: the prices are those that would support the consumption of a
representative consumer whose consumption is proportional to `X`. -/
theorem exercise_13_4_d {β φ γ : ℝ} (hβ : 0 < β) (hφ : 0 < φ) (hγ : γ ≠ 0) :
    (β * φ ^ (-γ) / β) ^ (-1 / γ) = φ ∧ β * φ ^ (-γ) = β * (φ ^ (1 : ℕ)) ^ (-γ) := by
  refine ⟨?_, by rw [pow_one]⟩
  rw [mul_div_cancel_left₀ _ hβ.ne']
  exact ((ex_rpow_neg_iff hφ (Real.rpow_pos_of_pos hφ _) hγ).1 rfl).symm

/-- LS, Exercise 13.4(d), p. 548: the consumer is not literally a representative consumer of an
economy with endowment `X`: her plan `c_t = (1 − ρ)φᵗ` equals `X_t = φᵗX₀` at every date iff
`X₀ = 1 − ρ`, `ρ = βφ^{1−γ}`. -/
theorem exercise_13_4_d_cannot (φ ρ X0 : ℝ) :
    (∀ t : ℕ, (1 - ρ) * φ ^ t = φ ^ t * X0) ↔ X0 = 1 - ρ := by
  constructor
  · intro h
    have := h 0
    simp at this
    linarith
  · rintro rfl t
    ring

/-! ### Exercise 13.5 -/

/-- LS, Exercise 13.5(a), p. 548: the first-order conditions
`Qᵢⱼu'(cᵢ) = βPᵢⱼu'(cⱼ)` with `Qᵢⱼ = β(xⱼ/xᵢ)^{−γ}Pᵢⱼ`, `Pᵢⱼ > 0` and CRRA `u'(c) = c^{−γ}`
(`γ ≠ 0`) force `cⱼ/cᵢ = xⱼ/xᵢ`: consumption is proportional to `x`. -/
theorem exercise_13_5_a_growth {β γ P ci cj xi xj : ℝ} (hβ : 0 < β) (hγ : γ ≠ 0) (hP : 0 < P)
    (hci : 0 < ci) (hcj : 0 < cj) (hxi : 0 < xi) (hxj : 0 < xj)
    (h : β * (xj / xi) ^ (-γ) * P * ci ^ (-γ) = β * P * cj ^ (-γ)) : cj / ci = xj / xi := by
  have h1 : (cj / ci) ^ (-γ) = (xj / xi) ^ (-γ) := by
    rw [Real.div_rpow hcj.le hci.le]
    have := Real.rpow_pos_of_pos hci (-γ)
    field_simp
    nlinarith [mul_pos hβ hP]
  have h2 := (ex_rpow_neg_iff (div_pos hcj hci) (Real.rpow_pos_of_pos (div_pos hxj hxi) _) hγ).1
    h1
  rw [h2, ← (ex_rpow_neg_iff (div_pos hxj hxi) (Real.rpow_pos_of_pos (div_pos hxj hxi) _)
    hγ).1 rfl]

/-- LS, Exercise 13.5(a), p. 548: the plan `cᵢ = κxᵢ` satisfies the first-order conditions
`Qᵢⱼu'(cᵢ) = βPᵢⱼu'(cⱼ)`. -/
theorem exercise_13_5_a_euler {β γ P κ xi xj : ℝ} (hκ : 0 < κ) (hxi : 0 < xi) (hxj : 0 < xj) :
    β * (xj / xi) ^ (-γ) * P * (κ * xi) ^ (-γ) = β * P * (κ * xj) ^ (-γ) := by
  rw [Real.div_rpow hxj.le hxi.le, Real.mul_rpow hκ.le hxi.le, Real.mul_rpow hκ.le hxj.le]
  have := Real.rpow_pos_of_pos hxi (-γ)
  field_simp

/-- LS, Exercise 13.5(a), p. 548: the cum-dividend value `v = x + Qv` of the claim to `x` exists,
is unique and is positive (for `x > 0`, `P` stochastic, `0 ≤ β < 1`). -/
theorem exercise_13_5_a_value {S : Type*} [Fintype S] {P : S → S → ℝ}
    (hP : ∀ s s', 0 ≤ P s s') (hsum : ∀ s, ∑ s', P s s' = 1) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {x : S → ℝ} (hx : ∀ s, 0 < x s) (γ : ℝ) :
    ∃! v : S → ℝ, (∀ s, v s = x s + ∑ s', β * (x s' / x s) ^ (-γ) * P s s' * v s') ∧
      ∀ s, 0 < v s := by
  classical
  set d : S → ℝ := fun s => x s ^ (-γ)
  have hd : ∀ s, 0 < d s := fun s => Real.rpow_pos_of_pos (hx s) _
  have hQ : ∀ s s', β * (x s' / x s) ^ (-γ) * P s s' = β * d s' / d s * P s s' := fun s s' => by
    simp only [d]
    rw [Real.div_rpow (hx s').le (hx s).le]
    ring
  set Q : Matrix S S ℝ := Matrix.of fun s s' => β * d s' / d s * P s s'
  have hinj : Function.Injective (1 - Q).mulVec := by
    intro a b hab
    have hsub : (1 - Q).mulVec (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hsub
    have := LS.CompleteMarkets.ls_eq_8_9_13_unique hP hsum hβ0 hβ1 (ybar := 0) (A1 := a - b)
      (A2 := 0) hd (fun s => by
        have e := congrFun hsub s
        simp only [Pi.sub_apply, Pi.zero_apply, Q, Matrix.mulVec, dotProduct,
          Matrix.of_apply] at e
        simp only [Pi.sub_apply, Pi.zero_apply, zero_add]
        linarith) (fun s => by simp)
    exact sub_eq_zero.mp this
  have hunit : IsUnit (1 - Q) := (Matrix.mulVec_injective_iff_isUnit).mp hinj
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  set v := (1 - Q)⁻¹.mulVec x
  have hv : (1 - Q).mulVec v = x := by
    simp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hveq : ∀ s, v s = x s + ∑ s', β * (x s' / x s) ^ (-γ) * P s s' * v s' := fun s => by
    have e := congrFun hv s
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at e
    simp only [Pi.sub_apply, Q, Matrix.mulVec, dotProduct, Matrix.of_apply] at e
    simp only [hQ]
    linarith
  have hpos : ∀ s, 0 < v s := by
    have hw := apb_nonneg_of_le_mulVec hP hsum hβ0 hβ1 (x := fun s => d s * v s) (fun s => by
      have e := hveq s
      have h1 : β * ∑ s', P s s' * (d s' * v s') = d s * ∑ s', β * (x s' / x s) ^ (-γ) *
          P s s' * v s' := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [hQ]
        field_simp [(hd s).ne']
      rw [h1]
      have h2 := mul_pos (hd s) (hx s)
      have e2 : d s * v s = d s * x s + d s * ∑ s', β * (x s' / x s) ^ (-γ) * P s s' * v s' := by
        rw [e]
        ring
      linarith)
    intro s
    have h0 := hw s
    have : d s * v s = d s * x s + d s * ∑ s', β * (x s' / x s) ^ (-γ) * P s s' * v s' := by
      rw [← mul_add, ← hveq s]
    have hsum_nonneg : 0 ≤ d s * ∑ s', β * (x s' / x s) ^ (-γ) * P s s' * v s' := by
      have h1 : d s * ∑ s', β * (x s' / x s) ^ (-γ) * P s s' * v s' =
          β * ∑ s', P s s' * (d s' * v s') := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [hQ]
        field_simp [(hd s).ne']
      rw [h1]
      exact mul_nonneg hβ0 (Finset.sum_nonneg fun s' _ => mul_nonneg (hP s s') (hw s'))
    have hdv : 0 < d s * v s := by nlinarith [mul_pos (hd s) (hx s)]
    exact pos_of_mul_pos_right hdv (hd s).le
  refine ⟨v, ⟨hveq, hpos⟩, fun v' ⟨hv', _⟩ => ?_⟩
  exact LS.CompleteMarkets.ls_eq_8_9_13_unique (ybar := x) hP hsum hβ0 hβ1 hd
    (fun s => by rw [hv' s]; simp only [hQ]) (fun s => by rw [hveq s]; simp only [hQ])

/-- LS, Exercise 13.5(a), p. 548: with `κ = 1/v(s₀)`, consumption `cᵢ = κxᵢ` and holdings
`a(i → j) = κv(j)` of the Arrow security paying in state `j`, the budget
`cᵢ + Σⱼ Qᵢⱼa(i → j) = κv(i)` (the wealth carried into state `i`) holds at every node, and the
initial wealth is the one unit of time-0 consumption. -/
theorem exercise_13_5_a_budget {S : Type*} [Fintype S] {Q : S → S → ℝ} {x v : S → ℝ}
    (hv : ∀ s, v s = x s + ∑ s', Q s s' * v s') {s₀ : S} (hv0 : 0 < v s₀) (i : S) :
    (1 / v s₀) * x i + ∑ j, Q i j * ((1 / v s₀) * v j) = (1 / v s₀) * v i ∧
      (1 / v s₀) * v s₀ = 1 := by
  refine ⟨?_, one_div_mul_cancel hv0.ne'⟩
  rw [hv i, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- LS, Exercise 13.5(b), p. 548: the Arrow prices `Qᵢⱼ = β(xⱼ/xᵢ)^{−γ}Pᵢⱼ` are those that
support the plan `c = κx` (any `κ > 0`): `Qᵢⱼ = βPᵢⱼu'(cⱼ)/u'(cᵢ)`; in this sense the consumer
is a representative consumer of an economy whose aggregate endowment is proportional to `x`. -/
theorem exercise_13_5_b {β γ P κ xi xj : ℝ} (hκ : 0 < κ) (hxi : 0 < xi) (hxj : 0 < xj) :
    β * (xj / xi) ^ (-γ) * P = β * P * ((κ * xj) ^ (-γ) / (κ * xi) ^ (-γ)) := by
  rw [Real.div_rpow hxj.le hxi.le, Real.mul_rpow hκ.le hxi.le, Real.mul_rpow hκ.le hxj.le]
  have := Real.rpow_pos_of_pos hxi (-γ)
  have := Real.rpow_pos_of_pos hκ (-γ)
  field_simp

end LS.AssetPricingTheory
