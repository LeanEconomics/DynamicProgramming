/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.Exercises5

/-!
# Exercises 6.13, 6.17, 6.18 and 6.24: assets, two-armed bandits, on-the-job search and human
capital (LS, pp. 212–220)

* Exercise 6.13: the Bellman equations are built from the consumption-savings value
  `C_W(y) = sup_{0 ≤ c ≤ y} {u(c) + v(l) + β∫W(R(y − c)) dH(R)}` (`ex613C`): an employed worker
  at `w` with assets `a` has `max{C_{W_e(·, w)}(a + w) with l = 0, C_{W_u}(a + z) with l = 1}`, a
  previously unemployed worker `∫ max{W_e(a, w), C_{W_u}(a + z)} dF(w)`. The map `W ↦ C_W`
  satisfies Blackwell's conditions: it is monotone (`exercise_6_13_mono`) and discounts,
  `C_{W + k} = C_W + βk` (`exercise_6_13_disc`).
* Exercise 6.17: with last states `(i, I)` on jobs A and B, the value
  `V(i, I) = max{∑ⱼ Aᵢⱼ(w_a(j) + βV(j, I)), ∑_J B_{IJ}(w_b(J) + βV(i, J))}` is the fixed point of
  a `β`-contraction (`ex617_contracting`, `exercise_6_17_a`); for a new worker, `v_a` (never on
  job B) is the fixed point of a `β`-contraction given `V` (`ex617a_contracting`,
  `exercise_6_17_b`); `v_b` is symmetric.
* Exercise 6.18: the continuation value is `V(x′) + π(s)∫(V(μ′) − V(x′))⁺ dF`
  (`exercise_6_18_a`); interior search effort solves `x = βπ′(s)∫(V(μ′) − V(x′))⁺ dF`
  (`exercise_6_18_a_foc`); for increasing `V` an offer `μ′` is accepted iff `μ′ ≥ x′ = G(x, φ)`
  (`exercise_6_18_b`).
* Exercise 6.24: on a finite wage grid with probabilities `f`, the pair (stay values `S(k, i)`,
  values `R(i)` of a period of unemployment) is the fixed point of a `β`-contraction
  (`ex624_contracting`); the employed value is `max{S(k, i), U(i)}` with
  `U(i) = ∑ₖ fₖ max{S(k, i), R(i)}`, the worker quits iff `S(k, i) < U(i)`, and value iteration
  converges from any start with the a-priori error bound (`exercise_6_24`): the algorithm of
  part (c).

Departures. Exercise 6.24 is formalised with a finite set of wage offers (as an algorithm
uses); Exercise 6.13's Bellman equation is formalised through its consumption-savings operator,
with the integrability and boundedness of the continuation values as explicit hypotheses.
-/

namespace LS.SearchUnemployment

open MeasureTheory Set Filter Topology

/-! ## Exercise 6.13 -/

/-- Exercise 6.13: `C_W(y) = sup_{0 ≤ c ≤ y} {u(c) + v_l + β∫W(R(y − c)) dH(R)}`. -/
noncomputable def ex613C (H : Measure ℝ) (u : ℝ → ℝ) (vl β y : ℝ) (W : ℝ → ℝ) : ℝ :=
  ⨆ c : Icc (0 : ℝ) y, u c + vl + β * ∫ R, W (R * (y - c)) ∂H

/-- LS, Exercise 6.13, p. 213: the consumption-savings part of the Bellman operator is monotone
in the continuation value. -/
theorem exercise_6_13_mono {H : Measure ℝ} (u : ℝ → ℝ) (vl : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) {y : ℝ}
    (hy : 0 ≤ y) {W W' : ℝ → ℝ} (hW : ∀ x, W x ≤ W' x)
    (hi : ∀ s, Integrable (fun R => W (R * s)) H) (hi' : ∀ s, Integrable (fun R => W' (R * s)) H)
    (hb : BddAbove (range fun c : Icc (0 : ℝ) y => u c + vl + β * ∫ R, W' (R * (y - c)) ∂H)) :
    ex613C H u vl β y W ≤ ex613C H u vl β y W' := by
  have : Nonempty (Icc (0 : ℝ) y) := ⟨⟨0, le_rfl, hy⟩⟩
  exact ciSup_mono hb fun c => add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (integral_mono (hi _) (hi' _) fun R => hW _) hβ0)

/-- LS, Exercise 6.13, p. 213: discounting, `C_{W + k} = C_W + βk`, for a probability law `H` of
returns. -/
theorem exercise_6_13_disc {H : Measure ℝ} [IsProbabilityMeasure H] (u : ℝ → ℝ) (vl β : ℝ)
    {y : ℝ} (hy : 0 ≤ y) {W : ℝ → ℝ} (hi : ∀ s, Integrable (fun R => W (R * s)) H) (k : ℝ)
    (hb : BddAbove (range fun c : Icc (0 : ℝ) y => u c + vl + β * ∫ R, W (R * (y - c)) ∂H)) :
    ex613C H u vl β y (fun x => W x + k) = ex613C H u vl β y W + β * k := by
  have : Nonempty (Icc (0 : ℝ) y) := ⟨⟨0, le_rfl, hy⟩⟩
  have hterm : ∀ c : Icc (0 : ℝ) y, u c + vl + β * ∫ R, (W (R * (y - c)) + k) ∂H =
      (u c + vl + β * ∫ R, W (R * (y - c)) ∂H) + β * k := fun c => by
    rw [integral_add (hi _) (integrable_const k)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  rw [ex613C, ex613C]
  simp_rw [hterm]
  have hb' : BddAbove (range fun c : Icc (0 : ℝ) y =>
      (u c + vl + β * ∫ R, W (R * (y - c)) ∂H) + β * k) := by
    obtain ⟨M, hM⟩ := hb
    exact ⟨M + β * k, by
      rintro _ ⟨c, rfl⟩
      exact add_le_add (hM ⟨c, rfl⟩) le_rfl⟩
  refine le_antisymm (ciSup_le fun c => add_le_add (le_ciSup hb c) le_rfl) ?_
  have : (⨆ c : Icc (0 : ℝ) y, u c + vl + β * ∫ R, W (R * (y - c)) ∂H) ≤
      (⨆ c : Icc (0 : ℝ) y, (u c + vl + β * ∫ R, W (R * (y - c)) ∂H) + β * k) - β * k :=
    ciSup_le fun c => le_sub_iff_add_le.2 (le_ciSup hb' c)
  linarith

/-! ## Exercise 6.17 -/

/-- A stochastic row averages functions `β`-Lipschitzly. -/
theorem ex617_row {n : ℕ} {p : Fin n → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (r f f' : Fin n → ℝ) {β d : ℝ} (hβ0 : 0 ≤ β) (hd : ∀ j, |f j - f' j| ≤ d) :
    |∑ j, p j * (r j + β * f j) - ∑ j, p j * (r j + β * f' j)| ≤ β * d := by
  rw [← Finset.sum_sub_distrib]
  have e : ∀ j, p j * (r j + β * f j) - p j * (r j + β * f' j) = β * (p j * (f j - f' j)) :=
    fun j => by ring
  simp_rw [e]
  rw [← Finset.mul_sum, abs_mul, abs_of_nonneg hβ0]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hβ0
  calc ∑ j, |p j * (f j - f' j)| ≤ ∑ j, p j * d := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (hp0 j)]
        exact mul_le_mul_of_nonneg_left (hd j) (hp0 j)
    _ = d := by rw [← Finset.sum_mul, hp1, one_mul]

/-- Exercise 6.17: the two-armed bandit Bellman map on last states `(i, I)`. -/
noncomputable def ex617T {n : ℕ} (wa wb : Fin n → ℝ) (A B : Fin n → Fin n → ℝ) (β : ℝ)
    (V : Fin n × Fin n → ℝ) (q : Fin n × Fin n) : ℝ :=
  max (∑ j, A q.1 j * (wa j + β * V (j, q.2))) (∑ J, B q.2 J * (wb J + β * V (q.1, J)))

/-- LS, Exercise 6.17(a), p. 215: for stochastic matrices `A`, `B` the bandit Bellman map is a
`β`-contraction. -/
theorem ex617_contracting {n : ℕ} (wa wb : Fin n → ℝ) {A B : Fin n → Fin n → ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i, ∑ j, A i j = 1) (hB0 : ∀ i j, 0 ≤ B i j)
    (hB1 : ∀ i, ∑ j, B i j = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith ⟨β, hβ0⟩ (ex617T wa wb A B β) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun V V' => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun q => ?_
  rw [Real.dist_eq, ex617T, ex617T]
  have hd : ∀ q', |V q' - V' q'| ≤ dist V V' := fun q' => by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist V V' q'
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le
    (ex617_row (hA0 q.1) (hA1 q.1) wa _ _ hβ0 fun j => hd _)
    (ex617_row (hB0 q.2) (hB1 q.2) wb _ _ hβ0 fun J => hd _))

/-- LS, Exercise 6.17(a), p. 215: the value `V` of a worker who has worked both jobs is the
unique solution of `V(i, I) = max{∑ⱼ Aᵢⱼ(w_a(j) + βV(j, I)), ∑_J B_{IJ}(w_b(J) + βV(i, J))}`. -/
theorem exercise_6_17_a {n : ℕ} (wa wb : Fin n → ℝ) {A B : Fin n → Fin n → ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i, ∑ j, A i j = 1) (hB0 : ∀ i j, 0 ≤ B i j)
    (hB1 : ∀ i, ∑ j, B i j = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let V := ContractingWith.fixedPoint _ (ex617_contracting wa wb hA0 hA1 hB0 hB1 hβ0 hβ1)
    (∀ i I, V (i, I) = max (∑ j, A i j * (wa j + β * V (j, I)))
      (∑ J, B I J * (wb J + β * V (i, J)))) ∧ ∀ V', ex617T wa wb A B β V' = V' → V' = V := by
  intro V
  have h := ContractingWith.fixedPoint_isFixedPt (ex617_contracting wa wb hA0 hA1 hB0 hB1 hβ0 hβ1)
  exact ⟨fun i I => (congrFun h (i, I)).symm, fun V' h' => ContractingWith.fixedPoint_unique _ h'⟩

/-- Exercise 6.17(b): the map for `v_a`, a worker last in state `i` on job A who has never
worked job B. -/
noncomputable def ex617Ta {n : ℕ} (wa wb : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (πb : Fin n → ℝ)
    (β : ℝ) (V : Fin n × Fin n → ℝ) (va : Fin n → ℝ) (i : Fin n) : ℝ :=
  max (∑ j, A i j * (wa j + β * va j)) (∑ J, πb J * (wb J + β * V (i, J)))

/-- LS, Exercise 6.17(b), p. 216: given `V`, the map for `v_a` is a `β`-contraction. -/
theorem ex617a_contracting {n : ℕ} (wa wb : Fin n → ℝ) {A : Fin n → Fin n → ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i, ∑ j, A i j = 1) (πb : Fin n → ℝ)
    (V : Fin n × Fin n → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith ⟨β, hβ0⟩ (ex617Ta wa wb A πb β V) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun v v' => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun i => ?_
  rw [Real.dist_eq, ex617Ta, ex617Ta]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le
    (ex617_row (hA0 i) (hA1 i) wa _ _ hβ0 fun j => ?_) (by simp [mul_nonneg hβ0 dist_nonneg]))
  rw [← Real.dist_eq]
  exact dist_le_pi_dist v v' j

/-- LS, Exercise 6.17(b), p. 216: a new worker's value `v_a` is the unique solution of
`v_a(i) = max{∑ⱼ Aᵢⱼ(w_a(j) + βv_a(j)), ∑_J π_b(J)(w_b(J) + βV(i, J))}`; symmetrically for
`v_b`, and the new worker chooses
`max{∑ᵢ π_a(i)(w_a(i) + βv_a(i)), ∑_I π_b(I)(w_b(I) + βv_b(I))}`. -/
theorem exercise_6_17_b {n : ℕ} (wa wb : Fin n → ℝ) {A : Fin n → Fin n → ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i, ∑ j, A i j = 1) (πb : Fin n → ℝ)
    (V : Fin n × Fin n → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let va := ContractingWith.fixedPoint _ (ex617a_contracting wa wb hA0 hA1 πb V hβ0 hβ1)
    (∀ i, va i = max (∑ j, A i j * (wa j + β * va j)) (∑ J, πb J * (wb J + β * V (i, J)))) ∧
      ∀ v, ex617Ta wa wb A πb β V v = v → v = va := by
  intro va
  have h := ContractingWith.fixedPoint_isFixedPt (ex617a_contracting wa wb hA0 hA1 πb V hβ0 hβ1)
  exact ⟨fun i => (congrFun h i).symm, fun v h' => ContractingWith.fixedPoint_unique _ h'⟩

/-! ## Exercise 6.18 -/

/-- LS, Exercise 6.18(a), p. 216: with `x′ = G(x, φ)` and offer probability `π(s)`, the
continuation value in the Bellman equation
`V(x) = max_{φ, s} {x(1 − φ − s) + β[π(s)∫max{V(μ′), V(x′)} dF + (1 − π(s))V(x′)]}` equals
`V(x′) + π(s)∫(V(μ′) − V(x′))⁺ dF`: the option value of search. -/
theorem exercise_6_18_a {F : Measure ℝ} [IsProbabilityMeasure F] {V : ℝ → ℝ}
    (hV : Integrable V F) (p x' : ℝ) :
    p * ∫ μ', max (V μ') (V x') ∂F + (1 - p) * V x' = V x' + p * ∫ μ', max (V μ' - V x') 0 ∂F := by
  have e : ∀ μ', max (V μ') (V x') = V x' + max (V μ' - V x') 0 := fun μ' => by
    rcases le_total (V μ') (V x') with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
      ring
  simp_rw [e]
  rw [integral_add (f := fun _ => V x') (g := fun μ' => max (V μ' - V x') 0) (integrable_const _)
    ((hV.sub (integrable_const _)).sup (integrable_const 0))]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- LS, Exercise 6.18(a), p. 216: at an interior optimum the search effort `s` (forgone output
`x s`) satisfies `x = βπ′(s) S`, `S = ∫(V(μ′) − V(x′))⁺ dF`. -/
theorem exercise_6_18_a_foc {π' dπ : ℝ → ℝ} (hπ : ∀ s, HasDerivAt π' (dπ s) s) {x β S K s₀ : ℝ}
    (hmax : IsLocalMax (fun s => -(x * s) + K + β * (π' s * S)) s₀) : x = β * (dπ s₀ * S) := by
  have hd : HasDerivAt (fun s => -(x * s) + K + β * (π' s * S)) (-(x * 1) + 0 + β * (dπ s₀ * S))
      s₀ :=
    ((((hasDerivAt_id' s₀).const_mul x).neg.add (hasDerivAt_const s₀ K))).add
      (((hπ s₀).mul_const S).const_mul β)
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- LS, Exercise 6.18(b), p. 216: a new offer `μ′` is accepted iff `V(μ′) ≥ V(x′)`; if `V` is
strictly increasing this is the reservation rule `μ′ ≥ x′ = G(x, φ)`: switch iff the new match
starts with more job-specific capital than the current job will have. -/
theorem exercise_6_18_b {V : ℝ → ℝ} (hV : StrictMono V) (μ' x' : ℝ) : V x' ≤ V μ' ↔ x' ≤ μ' :=
  hV.le_iff_le

/-! ## Exercise 6.24 -/

/-- Exercise 6.24: the value of quitting with human capital `i`,
`U(i) = ∑ₖ fₖ max{S(k, i), R(i)}`. -/
noncomputable def ex624U {m n : ℕ} (f : Fin m → ℝ) (S : Fin m × Fin n → ℝ) (R : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  ∑ k, f k * max (S (k, i)) (R i)

/-- Exercise 6.24: the Bellman map on (stay values `S(k, i)`, values `R(i)` of a period of
unemployment): `S(k, i) = wₖhᵢ + β∑ⱼ Hᵉᵢⱼ max{S(k, j), U(j)}`,
`R(i) = c + β∑ⱼ Hᵘᵢⱼ U(j)`. -/
noncomputable def ex624T {m n : ℕ} (w : Fin m → ℝ) (f : Fin m → ℝ) (hl : Fin n → ℝ)
    (He Hu : Fin n → Fin n → ℝ) (c β : ℝ) (X : (Fin m × Fin n → ℝ) × (Fin n → ℝ)) :
    (Fin m × Fin n → ℝ) × (Fin n → ℝ) :=
  (fun q => w q.1 * hl q.2 + β * ∑ j, He q.2 j * max (X.1 (q.1, j)) (ex624U f X.1 X.2 j),
    fun i => c + β * ∑ j, Hu i j * ex624U f X.1 X.2 j)

theorem ex624U_lip {m n : ℕ} {f : Fin m → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hf1 : ∑ k, f k = 1)
    (X X' : (Fin m × Fin n → ℝ) × (Fin n → ℝ)) (j : Fin n) :
    |ex624U f X.1 X.2 j - ex624U f X'.1 X'.2 j| ≤ dist X X' := by
  have hX : dist X X' = max (dist X.1 X'.1) (dist X.2 X'.2) := Prod.dist_eq
  have h := ex617_row (β := 1) (d := dist X X') hf0 hf1 (fun _ => 0)
    (fun k => max (X.1 (k, j)) (X.2 j)) (fun k => max (X'.1 (k, j)) (X'.2 j)) zero_le_one
    fun k => (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist X.1 X'.1 (k, j)).trans ((le_max_left _ _).trans hX.ge)) (by
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist X.2 X'.2 j).trans ((le_max_right _ _).trans hX.ge)))
  simpa [ex624U] using h

/-- LS, Exercise 6.24(c), p. 220: for stochastic `Hᵉ`, `Hᵘ` and offer probabilities `f`, the
Bellman map is a `β`-contraction. -/
theorem ex624_contracting {m n : ℕ} (w : Fin m → ℝ) {f : Fin m → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hf1 : ∑ k, f k = 1) (hl : Fin n → ℝ) {He Hu : Fin n → Fin n → ℝ}
    (hHe0 : ∀ i j, 0 ≤ He i j) (hHe1 : ∀ i, ∑ j, He i j = 1) (hHu0 : ∀ i j, 0 ≤ Hu i j)
    (hHu1 : ∀ i, ∑ j, Hu i j = 1) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith ⟨β, hβ0⟩ (ex624T w f hl He Hu c β) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun X X' => ?_⟩
  change dist (ex624T w f hl He Hu c β X) (ex624T w f hl He Hu c β X') ≤ β * dist X X'
  rw [Prod.dist_eq]
  refine max_le ((dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun q => ?_)
    ((dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun i => ?_)
  · rw [Real.dist_eq]
    have hrow := ex617_row (d := dist X X') (hHe0 q.2) (hHe1 q.2) (fun _ => 0)
      (fun j => max (X.1 (q.1, j)) (ex624U f X.1 X.2 j))
      (fun j => max (X'.1 (q.1, j)) (ex624U f X'.1 X'.2 j)) hβ0 fun j =>
        (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by
          rw [← Real.dist_eq]
          exact (dist_le_pi_dist X.1 X'.1 (q.1, j)).trans ((le_max_left _ _).trans
            (Prod.dist_eq (x := X) (y := X')).ge)) (ex624U_lip hf0 hf1 X X' j))
    refine le_trans (le_of_eq ?_) hrow
    simp only [ex624T, zero_add]
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [Real.dist_eq]
    have hrow := ex617_row (d := dist X X') (hHu0 i) (hHu1 i) (fun _ => 0)
      (fun j => ex624U f X.1 X.2 j) (fun j => ex624U f X'.1 X'.2 j) hβ0
      fun j => ex624U_lip hf0 hf1 X X' j
    refine le_trans (le_of_eq ?_) hrow
    simp only [ex624T, zero_add]
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- LS, Exercise 6.24, p. 220: with `(S, R)` the fixed point, the employed value
`E(k, i) = max{S(k, i), U(i)}` satisfies `E(k, i) = max{wₖhᵢ + β∑ⱼ Hᵉᵢⱼ E(k, j), U(i)}` and the
quit value `U(i) = ∑ₖ fₖ max{S(k, i), c + β∑ⱼ Hᵘᵢⱼ U(j)}`; an employed worker quits iff
`S(k, i) < U(i)`. Value iteration from any `X₀` converges to the fixed point, with
`dist(Tⁿ X₀, X*) ≤ dist(X₀, T X₀) βⁿ/(1 − β)` (part c). -/
theorem exercise_6_24 {m n : ℕ} (w : Fin m → ℝ) {f : Fin m → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hf1 : ∑ k, f k = 1) (hl : Fin n → ℝ) {He Hu : Fin n → Fin n → ℝ}
    (hHe0 : ∀ i j, 0 ≤ He i j) (hHe1 : ∀ i, ∑ j, He i j = 1) (hHu0 : ∀ i j, 0 ≤ Hu i j)
    (hHu1 : ∀ i, ∑ j, Hu i j = 1) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let hT := ex624_contracting w hf0 hf1 hl hHe0 hHe1 hHu0 hHu1 c hβ0 hβ1
    let X := ContractingWith.fixedPoint _ hT
    let U := ex624U f X.1 X.2
    let E := fun q : Fin m × Fin n => max (X.1 q) (U q.2)
    (∀ k i, E (k, i) = max (w k * hl i + β * ∑ j, He i j * E (k, j)) (U i)) ∧
      (∀ i, U i = ∑ k, f k * max (X.1 (k, i)) (c + β * ∑ j, Hu i j * U j)) ∧
      (∀ X₀, Tendsto (fun N => (ex624T w f hl He Hu c β)^[N] X₀) atTop (𝓝 X)) ∧
      ∀ X₀ N, dist ((ex624T w f hl He Hu c β)^[N] X₀) X ≤
        dist X₀ (ex624T w f hl He Hu c β X₀) * β ^ N / (1 - β) := by
  intro hT X U E
  have hfix : ex624T w f hl He Hu c β X = X := ContractingWith.fixedPoint_isFixedPt hT
  have h1 : ∀ q, X.1 q = w q.1 * hl q.2 + β * ∑ j, He q.2 j * max (X.1 (q.1, j)) (U j) :=
    fun q => by
      conv_lhs => rw [← hfix]
      rfl
  have h2 : ∀ i, X.2 i = c + β * ∑ j, Hu i j * U j := fun i => by
    conv_lhs => rw [← hfix]
    rfl
  refine ⟨fun k i => ?_, fun i => ?_, fun X₀ => hT.tendsto_iterate_fixedPoint X₀,
    fun X₀ N => hT.apriori_dist_iterate_fixedPoint_le X₀ N⟩
  · simp only [E]
    rw [← h1 (k, i)]
  · change ∑ k, f k * max (X.1 (k, i)) (X.2 i) = _
    rw [h2 i]

end LS.SearchUnemployment
