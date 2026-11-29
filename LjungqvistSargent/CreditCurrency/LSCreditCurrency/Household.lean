/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCreditCurrency.Basics

/-!
# The household's saving problem: sufficiency and necessity of the first-order conditions

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §28.4, pp. 1177-1178,
and §§28.6-28.10.

Every household problem of the chapter (fiat money, money with transfers, storage, silver,
inside money) is, in real terms, the problem of choosing `c_t > 0` and asset holdings `a_t`
with a lower bound `a_t ≥ L_t` to maximise `∑ β^t u(c_t)` subject to

`c_0 + a_0 ≤ y_0 + w`,  `c_{t+1} + a_{t+1} ≤ y_{t+1} + R_t a_t`,

where `w` is initial real wealth and `R_t` the gross real return from `t` to `t+1`. For fiat
money with prices `p_t`, `a_t = m_t/p_t` and `R_t = p_t/p_{t+1}` (`nominal_iff_real`).

* `hh_partial_bound`, `hh_optimal_of_euler`: the Lagrangian first-order conditions of §28.4,
  in the form (28.4.2) — `βR_t u'(c_{t+1}) ≤ u'(c_t)`, with equality when `a_t > L_t` — and the
  transversality condition `β^t u'(c_t)(a_t - L_t) → 0` are sufficient for optimality. The proof
  is a telescoping supergradient argument (Ekeland-Scheinkman), using the tangent inequality of
  `Extensions/EulerTransversality`; the reduced-form theorem there does not apply directly
  because the endowment varies with time.
* `hh_perturb`, `hh_euler_le_of_optimal`, `hh_euler_eq_of_optimal`: conversely, an optimal plan
  satisfies (28.4.2), with equality when the asset constraint is slack (one-sided and two-sided
  perturbations of saving between `t` and `t+1`).
* `optimal2_of_optimal`, `optimal_of_optimal2`, `optimal2_of_optimal_le`: two assets with equal
  returns aggregate into one (the two-money model, inside money, fiat money with silver); a
  dominated nonnegative asset (storage at `δ ≤ R`) can be dropped.
-/

open Filter Topology

namespace LS.CreditCurrency

/-- The discounted utility sequence `t ↦ β^t u(c_t)`. -/
noncomputable def disc (U : Utility) (β : ℝ) (c : ℕ → ℝ) (t : ℕ) : ℝ := β ^ t * U.u (c t)

/-- A plan `(c, a)` is feasible for income `y`, returns `R`, lower bounds `L` and initial
wealth `w` (LS, (28.4.1), p. 1177, in real terms). -/
def Feasible (y R L : ℕ → ℝ) (w : ℝ) (c a : ℕ → ℝ) : Prop :=
  (∀ t, 0 < c t) ∧ (∀ t, L t ≤ a t) ∧ c 0 + a 0 ≤ y 0 + w ∧
    ∀ t, c (t + 1) + a (t + 1) ≤ y (t + 1) + R t * a t

/-- A feasible plan with summable utility is optimal if no feasible plan with summable utility
gives a higher discounted sum (LS, §28.4, p. 1177). -/
def Optimal (U : Utility) (β : ℝ) (y R L : ℕ → ℝ) (w : ℝ) (c a : ℕ → ℝ) : Prop :=
  Feasible y R L w c a ∧ Summable (disc U β c) ∧
    ∀ c' a', Feasible y R L w c' a' → Summable (disc U β c') →
      ∑' t, disc U β c' t ≤ ∑' t, disc U β c t

/-- The discounted utility of a period-two allocation. -/
theorem disc_per2 (U : Utility) (β A B : ℝ) :
    disc U β (per2 A B) = fun t => β ^ t * per2 (U.u A) (U.u B) t := by
  funext t
  simp only [disc, per2]
  split_ifs <;> rfl

/-- The value of a period-two allocation: `(u(A) + βu(B))/(1 - β²)`. -/
theorem hasSum_disc_per2 (U : Utility) {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (A B : ℝ) :
    HasSum (disc U β (per2 A B)) ((U.u A + β * U.u B) / (1 - β ^ 2)) := by
  rw [disc_per2]
  exact hasSum_per2 h0 h1 _ _

/-- A transversality condition holds along bounded sequences when `0 ≤ β < 1`. -/
theorem tvc_of_bounded {β K : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) {f : ℕ → ℝ}
    (hf : ∀ t, |f t| ≤ K) : Tendsto (fun t => β ^ t * f t) atTop (𝓝 0) := by
  have hg : Tendsto (fun t : ℕ => β ^ t * K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const K
  refine squeeze_zero_norm (fun t => ?_) hg
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 t)]
  exact mul_le_mul_of_nonneg_left (hf t) (pow_nonneg h0 t)

variable (U : Utility) {β : ℝ} {y R L : ℕ → ℝ} {w : ℝ}

/-- LS, (28.4.2), p. 1177 (sufficiency, finite horizon): if the plan `(c, a)` meets its
budgets with equality and satisfies (28.4.2) with complementary slackness, every feasible plan
`(c', a')` satisfies `∑_{t ≤ T} β^t (u(c'_t) - u(c_t)) ≤ β^T u'(c_T)(a_T - a'_T)`. -/
theorem hh_partial_bound (hβ : 0 ≤ β) {c a : ℕ → ℝ} (hf : Feasible y R L w c a)
    (heq0 : c 0 + a 0 = y 0 + w) (heq : ∀ t, c (t + 1) + a (t + 1) = y (t + 1) + R t * a t)
    (heu : ∀ t, β * R t * U.du (c (t + 1)) ≤ U.du (c t))
    (hcs : ∀ t, L t < a t → β * R t * U.du (c (t + 1)) = U.du (c t))
    {c' a' : ℕ → ℝ} (hf' : Feasible y R L w c' a') (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), (disc U β c' t - disc U β c t) ≤
      β ^ T * U.du (c T) * (a T - a' T) := by
  induction T with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, disc, pow_zero, one_mul]
    have h1 := U.tangent (hf.1 0) (hf'.1 0)
    have h2 := U.du_pos (c 0) (hf.1 0)
    have h3 := hf'.2.2.1
    nlinarith
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hcT := hf.1 (T + 1)
    have h1 := U.tangent hcT (hf'.1 (T + 1))
    have h2 := U.du_pos (c (T + 1)) hcT
    have h3 := hf'.2.2.2 T
    have h4 := heq T
    have hb : 0 ≤ β ^ T := pow_nonneg hβ T
    have key : (a T - a' T) * (U.du (c T) - β * R T * U.du (c (T + 1))) ≤ 0 := by
      rcases (hf.2.1 T).lt_or_eq with h | h
      · rw [hcs T h]
        simp
      · have : a T - a' T ≤ 0 := by linarith [hf'.2.1 T]
        exact mul_nonpos_of_nonpos_of_nonneg this (by linarith [heu T])
    have hdiff : c' (T + 1) - c (T + 1) ≤ R T * (a' T - a T) - (a' (T + 1) - a (T + 1)) := by
      linarith
    have h5 : U.u (c' (T + 1)) - U.u (c (T + 1)) ≤
        U.du (c (T + 1)) * (R T * (a' T - a T) - (a' (T + 1) - a (T + 1))) := by
      have := mul_le_mul_of_nonneg_left hdiff h2.le
      linarith
    have h6 : disc U β c' (T + 1) - disc U β c (T + 1) ≤
        β ^ (T + 1) * (U.du (c (T + 1)) * (R T * (a' T - a T) - (a' (T + 1) - a (T + 1)))) := by
      simp only [disc]
      have := mul_le_mul_of_nonneg_left h5 (pow_nonneg hβ (T + 1))
      linarith
    have h7 := mul_le_mul_of_nonneg_left key hb
    rw [pow_succ] at h6 ⊢
    nlinarith

/-- LS, (28.4.2), p. 1177 (sufficiency): budgets met with equality, the first-order condition
(28.4.2) with complementary slackness, and the transversality condition
`β^t u'(c_t)(a_t - L_t) → 0` imply that the plan is optimal. -/
theorem hh_optimal_of_euler (hβ : 0 ≤ β) {c a : ℕ → ℝ} (hf : Feasible y R L w c a)
    (heq0 : c 0 + a 0 = y 0 + w) (heq : ∀ t, c (t + 1) + a (t + 1) = y (t + 1) + R t * a t)
    (heu : ∀ t, β * R t * U.du (c (t + 1)) ≤ U.du (c t))
    (hcs : ∀ t, L t < a t → β * R t * U.du (c (t + 1)) = U.du (c t))
    (htvc : Tendsto (fun t => β ^ t * (U.du (c t) * (a t - L t))) atTop (𝓝 0))
    (hs : Summable (disc U β c)) : Optimal U β y R L w c a := by
  refine ⟨hf, hs, fun c' a' hf' hs' => ?_⟩
  have hsum := (hs'.sub hs).hasSum
  have hlim : Tendsto (fun T => ∑ t ∈ Finset.range (T + 1), (disc U β c' t - disc U β c t))
      atTop (𝓝 (∑' t, (disc U β c' t - disc U β c t))) :=
    hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hle : ∀ T, ∑ t ∈ Finset.range (T + 1), (disc U β c' t - disc U β c t) ≤
      β ^ T * (U.du (c T) * (a T - L T)) := by
    intro T
    have h1 := hh_partial_bound U hβ hf heq0 heq heu hcs hf' T
    have h2 : U.du (c T) * (a T - a' T) ≤ U.du (c T) * (a T - L T) :=
      mul_le_mul_of_nonneg_left (by linarith [hf'.2.1 T]) (U.du_pos _ (hf.1 T)).le
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hβ T)
    linarith
  have := le_of_tendsto_of_tendsto' hlim htvc hle
  rw [hs'.tsum_sub hs] at this
  linarith

/-- The perturbed plan that saves `ε` more at date `t`. -/
noncomputable def pertC (R : ℕ → ℝ) (c : ℕ → ℝ) (t : ℕ) (ε : ℝ) (s : ℕ) : ℝ :=
  if s = t then c t - ε else if s = t + 1 then c (t + 1) + R t * ε else c s

/-- The asset holdings of the perturbed plan. -/
noncomputable def pertA (a : ℕ → ℝ) (t : ℕ) (ε : ℝ) (s : ℕ) : ℝ :=
  if s = t then a t + ε else a s

omit U in
/-- Saving `ε` more at `t` and consuming the proceeds at `t + 1` keeps the plan feasible
whenever consumption stays positive and the asset bound holds. -/
theorem feasible_pert {c a : ℕ → ℝ} (hf : Feasible y R L w c a) (t : ℕ) {ε : ℝ}
    (h1 : 0 < c t - ε) (h2 : 0 < c (t + 1) + R t * ε) (h3 : L t ≤ a t + ε) :
    Feasible y R L w (pertC R c t ε) (pertA a t ε) := by
  obtain ⟨hc, ha, h0, hs⟩ := hf
  refine ⟨fun s => ?_, fun s => ?_, ?_, fun s => ?_⟩
  · unfold pertC
    split_ifs with e1 e2
    · exact h1
    · exact h2
    · exact hc s
  · unfold pertA
    split_ifs with e1
    · rw [e1]; exact h3
    · exact ha s
  · unfold pertC pertA
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      simp only [ite_true]
      linarith
    · have e1 : (0 : ℕ) ≠ t := by omega
      have e2 : (0 : ℕ) ≠ t + 1 := by omega
      simp only [e1, e2, ite_false]
      exact h0
  · unfold pertC pertA
    by_cases e1 : s + 1 = t
    · have e2 : s ≠ t := by omega
      simp only [e1, e2, ite_true, ite_false]
      have := hs s
      rw [e1] at this
      linarith
    · by_cases e3 : s = t
      · subst e3
        have e4 : s + 1 ≠ s := by omega
        simp only [e4, ite_true, ite_false]
        have := hs s
        linarith
      · have e4 : s + 1 ≠ t + 1 := by omega
        simp only [e1, e3, e4, ite_false]
        exact hs s

/-- The utility gain of the perturbation, concentrated on dates `t` and `t + 1`. -/
theorem hasSum_disc_pert {c : ℕ → ℝ} (hs : Summable (disc U β c)) (t : ℕ)
    (ε : ℝ) : HasSum (disc U β (pertC R c t ε))
      (∑' s, disc U β c s + β ^ t * ((U.u (c t - ε) - U.u (c t)) +
        β * (U.u (c (t + 1) + R t * ε) - U.u (c (t + 1))))) := by
  set d : ℕ → ℝ := fun s => disc U β (pertC R c t ε) s - disc U β c s with hd
  have hd0 : ∀ s ∉ ({t, t + 1} : Finset ℕ), d s = 0 := by
    intro s hs'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs'
    simp only [hd, disc, pertC, hs'.1, hs'.2, ite_false, sub_self]
  have hdsum : HasSum d _ := hasSum_sum_of_ne_finset_zero hd0
  have htt : t ≠ t + 1 := by omega
  have hval : ∑ s ∈ ({t, t + 1} : Finset ℕ), d s = β ^ t * ((U.u (c t - ε) - U.u (c t)) +
      β * (U.u (c (t + 1) + R t * ε) - U.u (c (t + 1)))) := by
    rw [Finset.sum_pair htt]
    simp only [hd, disc, pertC, ite_true, htt.symm, ite_false, pow_succ]
    ring
  rw [hval] at hdsum
  have := hs.hasSum.add hdsum
  convert this using 1
  funext s
  simp only [hd]
  ring

/-- Optimality rules out every feasible perturbation of saving between `t` and `t + 1`. -/
theorem hh_perturb (hβ : 0 < β) {c a : ℕ → ℝ} (ho : Optimal U β y R L w c a) (t : ℕ) {ε : ℝ}
    (h1 : 0 < c t - ε) (h2 : 0 < c (t + 1) + R t * ε) (h3 : L t ≤ a t + ε) :
    U.u (c t - ε) + β * U.u (c (t + 1) + R t * ε) ≤ U.u (c t) + β * U.u (c (t + 1)) := by
  have hp := hasSum_disc_pert U ho.2.1 t ε (R := R)
  have hle := ho.2.2 _ _ (feasible_pert ho.1 t h1 h2 h3) hp.summable
  rw [hp.tsum_eq] at hle
  have hbt : 0 < β ^ t := pow_pos hβ t
  have : β ^ t * ((U.u (c t - ε) - U.u (c t)) +
      β * (U.u (c (t + 1) + R t * ε) - U.u (c (t + 1)))) ≤ 0 := by linarith
  have h4 := (mul_nonpos_iff_pos_imp_nonpos.1 this).1 hbt
  linarith

/-- The derivative of the perturbation at `ε = 0`. -/
theorem hasDerivAt_pert {c : ℕ → ℝ} (hc : ∀ s, 0 < c s) (t : ℕ) :
    HasDerivAt (fun ε => U.u (c t - ε) + β * U.u (c (t + 1) + R t * ε))
      (-U.du (c t) + β * (U.du (c (t + 1)) * R t)) 0 := by
  have hd1 : HasDerivAt U.u (U.du (c t)) (c t - 0) := by
    rw [sub_zero]; exact U.hasDeriv _ (hc t)
  have hd2 : HasDerivAt U.u (U.du (c (t + 1))) (c (t + 1) + R t * 0) := by
    rw [mul_zero, add_zero]; exact U.hasDeriv _ (hc (t + 1))
  have e1 := hd1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub (c t))
  have e2 := hd2.comp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).const_mul (R t)).const_add (c (t + 1)))
  have := e1.add (e2.const_mul β)
  convert this using 1
  · funext ε
    simp [Function.comp_def]
  · simp

/-- LS, (28.4.2), p. 1177 (necessity): an optimal plan satisfies
`βR_t u'(c_{t+1}) ≤ u'(c_t)`. -/
theorem hh_euler_le_of_optimal (hβ : 0 < β) {c a : ℕ → ℝ} (ho : Optimal U β y R L w c a)
    (t : ℕ) : β * R t * U.du (c (t + 1)) ≤ U.du (c t) := by
  have hc := ho.1.1
  set g : ℝ → ℝ := fun ε => U.u (c t - ε) + β * U.u (c (t + 1) + R t * ε) with hg
  have hd := (hasDerivAt_pert U (β := β) (R := R) hc t).tendsto_slope_zero_right
  have hK : (0 : ℝ) < c (t + 1) / (|R t| + 1) := div_pos (hc _) (by positivity)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (min (c t) (c (t + 1) / (|R t| + 1))) :=
    Ioo_mem_nhdsGT (lt_min (hc t) hK)
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε⁻¹ • (g (0 + ε) - g 0) ≤ 0 := by
    filter_upwards [hev] with ε hε
    have hε1 : ε < c t := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε2 : ε < c (t + 1) / (|R t| + 1) := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have h2 : 0 < c (t + 1) + R t * ε := by
      rw [lt_div_iff₀ (by positivity)] at hε2
      have := neg_abs_le (R t)
      nlinarith [hε.1, abs_nonneg (R t)]
    have hp := hh_perturb U hβ ho t (by linarith) h2 (by linarith [ho.1.2.1 t, hε.1])
    simp only [hg, zero_add, sub_zero, mul_zero, add_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hε.1.le) (by linarith)
  have := le_of_tendsto hd hev2
  linarith

/-- LS, (28.4.2), p. 1177 (necessity, slack constraint): if `a_t > L_t`, an optimal plan
satisfies `βR_t u'(c_{t+1}) = u'(c_t)`. -/
theorem hh_euler_eq_of_optimal (hβ : 0 < β) {c a : ℕ → ℝ} (ho : Optimal U β y R L w c a)
    (t : ℕ) (ha : L t < a t) : β * R t * U.du (c (t + 1)) = U.du (c t) := by
  refine le_antisymm (hh_euler_le_of_optimal U hβ ho t) ?_
  have hc := ho.1.1
  set g : ℝ → ℝ := fun ε => U.u (c t - ε) + β * U.u (c (t + 1) + R t * ε) with hg
  have hd := (hasDerivAt_pert U (β := β) (R := R) hc t).tendsto_slope_zero_left
  have hK : (0 : ℝ) < c (t + 1) / (|R t| + 1) := div_pos (hc _) (by positivity)
  have hm : (0 : ℝ) < min (a t - L t) (c (t + 1) / (|R t| + 1)) := lt_min (by linarith) hK
  have hev : ∀ᶠ ε in 𝓝[<] (0 : ℝ),
      ε ∈ Set.Ioo (-min (a t - L t) (c (t + 1) / (|R t| + 1))) 0 :=
    Ioo_mem_nhdsLT (by linarith)
  have hev2 : ∀ᶠ ε in 𝓝[<] (0 : ℝ), 0 ≤ ε⁻¹ • (g (0 + ε) - g 0) := by
    filter_upwards [hev] with ε hε
    have hε1 : -ε < a t - L t := by
      linarith [hε.1, min_le_left (a t - L t) (c (t + 1) / (|R t| + 1))]
    have hε2 : -ε < c (t + 1) / (|R t| + 1) := by
      linarith [hε.1, min_le_right (a t - L t) (c (t + 1) / (|R t| + 1))]
    have h2 : 0 < c (t + 1) + R t * ε := by
      rw [lt_div_iff₀ (by positivity)] at hε2
      have := le_abs_self (R t)
      nlinarith [hε.2, abs_nonneg (R t)]
    have hp := hh_perturb U hβ ho t (by linarith [hc t, hε.2]) h2 (by linarith)
    simp only [hg, zero_add, sub_zero, mul_zero, add_zero, smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 hε.2.le) (by linarith)
  have := ge_of_tendsto hd hev2
  linarith

/-- Feasibility for a household holding fiat money at prices `p_t`, with nominal transfers
`x_t` and a gross nominal factor `ρ` on money carried in (LS, (28.4.1), p. 1177, and its
variants in §28.6 and Exercise 28.4). -/
def NominalFeasible (p y x : ℕ → ℝ) (ρ mi : ℝ) (c m : ℕ → ℝ) : Prop :=
  (∀ t, 0 < c t) ∧ (∀ t, 0 ≤ m t) ∧ p 0 * c 0 + m 0 ≤ p 0 * y 0 + x 0 + ρ * mi ∧
    ∀ t, p (t + 1) * c (t + 1) + m (t + 1) ≤ p (t + 1) * y (t + 1) + x (t + 1) + ρ * m t

/-- Optimality for the nominal money-holding problem (LS, §28.4, p. 1177). -/
def NominalOptimal (U : Utility) (β : ℝ) (p y x : ℕ → ℝ) (ρ mi : ℝ) (c m : ℕ → ℝ) : Prop :=
  NominalFeasible p y x ρ mi c m ∧ Summable (disc U β c) ∧
    ∀ c' m', NominalFeasible p y x ρ mi c' m' → Summable (disc U β c') →
      ∑' t, disc U β c' t ≤ ∑' t, disc U β c t

omit U in
/-- LS, (28.4.1), p. 1177: the nominal budget constraints are the real ones with real balances
`m_t/p_t`, real income `y_t + x_t/p_t`, return `ρp_t/p_{t+1}` and initial wealth `ρm_{-1}/p_0`. -/
theorem nominal_iff_real {p y x : ℕ → ℝ} (hp : ∀ t, 0 < p t) {ρ mi : ℝ} {c m : ℕ → ℝ} :
    NominalFeasible p y x ρ mi c m ↔ Feasible (fun t => y t + x t / p t)
      (fun t => ρ * p t / p (t + 1)) (fun _ => 0) (ρ * mi / p 0) c (fun t => m t / p t) := by
  have hp0 := (hp 0).ne'
  have k0 : c 0 + m 0 / p 0 = (p 0 * c 0 + m 0) / p 0 := by field_simp
  have k1 : y 0 + x 0 / p 0 + ρ * mi / p 0 = (p 0 * y 0 + x 0 + ρ * mi) / p 0 := by field_simp
  have ks : ∀ t, c (t + 1) + m (t + 1) / p (t + 1) =
      (p (t + 1) * c (t + 1) + m (t + 1)) / p (t + 1) := fun t => by
    have := (hp (t + 1)).ne'; field_simp
  have kr : ∀ t, y (t + 1) + x (t + 1) / p (t + 1) + ρ * p t / p (t + 1) * (m t / p t) =
      (p (t + 1) * y (t + 1) + x (t + 1) + ρ * m t) / p (t + 1) := fun t => by
    have := (hp (t + 1)).ne'; have := (hp t).ne'; field_simp
  unfold NominalFeasible Feasible
  rw [k0, k1, div_le_div_iff_of_pos_right (hp 0)]
  simp only [ks, kr, div_le_div_iff_of_pos_right (hp _), div_nonneg_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun t => Or.inl ⟨h2 t, (hp t).le⟩, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun t => ?_, h3, h4⟩
    rcases h2 t with h | h
    · exact h.1
    · exact absurd h.2 (not_le.2 (hp t))

/-- The nominal problem in real terms (LS, §28.4, p. 1177). -/
theorem nominalOptimal_iff {p y x : ℕ → ℝ} (hp : ∀ t, 0 < p t) {ρ mi : ℝ} {c m : ℕ → ℝ} :
    NominalOptimal U β p y x ρ mi c m ↔ Optimal U β (fun t => y t + x t / p t)
      (fun t => ρ * p t / p (t + 1)) (fun _ => 0) (ρ * mi / p 0) c (fun t => m t / p t) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(nominal_iff_real hp).1 h1, h2, fun c' a' hf hs => h3 c' (fun t => p t * a' t) ?_ hs⟩
    rw [nominal_iff_real hp]
    have : (fun t => p t * a' t / p t) = a' := by
      funext t; have := (hp t).ne'; field_simp
    rwa [this]
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(nominal_iff_real hp).2 h1, h2, fun c' m' hf hs =>
      h3 c' _ ((nominal_iff_real hp).1 hf) hs⟩

/-- Feasibility with two assets, returns `R₁, R₂`, bounds `L₁, L₂`. -/
def Feasible2 (y R₁ R₂ L₁ L₂ : ℕ → ℝ) (w : ℝ) (c a₁ a₂ : ℕ → ℝ) : Prop :=
  (∀ t, 0 < c t) ∧ (∀ t, L₁ t ≤ a₁ t) ∧ (∀ t, L₂ t ≤ a₂ t) ∧ c 0 + a₁ 0 + a₂ 0 ≤ y 0 + w ∧
    ∀ t, c (t + 1) + a₁ (t + 1) + a₂ (t + 1) ≤ y (t + 1) + R₁ t * a₁ t + R₂ t * a₂ t

/-- Optimality with two assets. -/
def Optimal2 (U : Utility) (β : ℝ) (y R₁ R₂ L₁ L₂ : ℕ → ℝ) (w : ℝ) (c a₁ a₂ : ℕ → ℝ) :
    Prop :=
  Feasible2 y R₁ R₂ L₁ L₂ w c a₁ a₂ ∧ Summable (disc U β c) ∧
    ∀ c' a₁' a₂', Feasible2 y R₁ R₂ L₁ L₂ w c' a₁' a₂' → Summable (disc U β c') →
      ∑' t, disc U β c' t ≤ ∑' t, disc U β c t

omit U in
/-- With equal returns, a two-asset plan is a one-asset plan in total holdings. -/
theorem feasible_of_feasible2 {R₁ R₂ L₁ L₂ : ℕ → ℝ} (hR : ∀ t, R₂ t = R₁ t) {c a₁ a₂ : ℕ → ℝ}
    (h : Feasible2 y R₁ R₂ L₁ L₂ w c a₁ a₂) :
    Feasible y R₁ (fun t => L₁ t + L₂ t) w c (fun t => a₁ t + a₂ t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, fun t => add_le_add (h2 t) (h3 t), by linarith, fun t => ?_⟩
  have := h5 t
  rw [hR t] at this
  linarith

omit U in
/-- With equal returns, a one-asset plan splits into a two-asset plan holding `L₂` of the
second asset. -/
theorem feasible2_of_feasible {R₁ R₂ L₁ L₂ : ℕ → ℝ} (hR : ∀ t, R₂ t = R₁ t) {c a : ℕ → ℝ}
    (h : Feasible y R₁ (fun t => L₁ t + L₂ t) w c a) :
    Feasible2 y R₁ R₂ L₁ L₂ w c (fun t => a t - L₂ t) L₂ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun t => by linarith [h2 t], fun t => le_rfl, by linarith, fun t => ?_⟩
  have := h4 t
  rw [hR t]
  linarith

/-- With equal returns, an optimal one-asset plan in total holdings is optimal with two assets
(any split of the holdings will do). -/
theorem optimal2_of_optimal {R₁ R₂ L₁ L₂ : ℕ → ℝ} (hR : ∀ t, R₂ t = R₁ t) {c a₁ a₂ : ℕ → ℝ}
    (hf : Feasible2 y R₁ R₂ L₁ L₂ w c a₁ a₂)
    (ho : Optimal U β y R₁ (fun t => L₁ t + L₂ t) w c (fun t => a₁ t + a₂ t)) :
    Optimal2 U β y R₁ R₂ L₁ L₂ w c a₁ a₂ :=
  ⟨hf, ho.2.1, fun c' _ _ hf' hs' => ho.2.2 c' _ (feasible_of_feasible2 hR hf') hs'⟩

/-- With equal returns, an optimal two-asset plan is optimal in total holdings. -/
theorem optimal_of_optimal2 {R₁ R₂ L₁ L₂ : ℕ → ℝ} (hR : ∀ t, R₂ t = R₁ t) {c a₁ a₂ : ℕ → ℝ}
    (ho : Optimal2 U β y R₁ R₂ L₁ L₂ w c a₁ a₂) :
    Optimal U β y R₁ (fun t => L₁ t + L₂ t) w c (fun t => a₁ t + a₂ t) :=
  ⟨feasible_of_feasible2 hR ho.1, ho.2.1, fun c' _ hf' hs' =>
    ho.2.2 c' _ _ (feasible2_of_feasible hR hf') hs'⟩

omit U in
/-- A nonnegative second asset with a lower return can be folded into the first. -/
theorem feasible_of_feasible2_le {R₁ R₂ L₁ L₂ : ℕ → ℝ} (hR : ∀ t, R₂ t ≤ R₁ t)
    (hL : ∀ t, 0 ≤ L₂ t) {c a₁ a₂ : ℕ → ℝ} (h : Feasible2 y R₁ R₂ L₁ L₂ w c a₁ a₂) :
    Feasible y R₁ L₁ w c (fun t => a₁ t + a₂ t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, fun t => by linarith [h2 t, h3 t, hL t], by linarith, fun t => ?_⟩
  have := h5 t
  have : R₂ t * a₂ t ≤ R₁ t * a₂ t :=
    mul_le_mul_of_nonneg_right (hR t) ((hL t).trans (h3 t))
  linarith

/-- A dominated nonnegative asset is not needed: an optimal one-asset plan is optimal when a
second nonnegative asset with a lower return is also available. -/
theorem optimal2_of_optimal_le {R₁ R₂ L₁ L₂ : ℕ → ℝ} (hR : ∀ t, R₂ t ≤ R₁ t)
    (hL : ∀ t, 0 ≤ L₂ t) {c a₁ a₂ : ℕ → ℝ} (hf : Feasible2 y R₁ R₂ L₁ L₂ w c a₁ a₂)
    (ho : Optimal U β y R₁ L₁ w c (fun t => a₁ t + a₂ t)) :
    Optimal2 U β y R₁ R₂ L₁ L₂ w c a₁ a₂ :=
  ⟨hf, ho.2.1, fun c' _ _ hf' hs' => ho.2.2 c' _ (feasible_of_feasible2_le hR hL hf') hs'⟩

end LS.CreditCurrency
