/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Order.FixedPoints
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import LSInternationalTrade.AtkesonModel

/-!
# Atkeson's contract: the largest fixed point, the first-order approach and capital outflows

Ljungqvist and Sargent (LS), §26.2.3–§26.2.4 and Appendix A, pp. 1089–1094, 1117–1118.

* Largest fixed points of monotone operators (`ac_gfp`, `ac_iterate`): a monotone operator on the
  order interval `[L, B]` of functions with `L ≤ T L` and `T B ≤ B` has a largest fixed point,
  which is the largest `V ∈ [L, B]` with `V ≤ T V` (self-generation); iterating from `B` gives a
  decreasing sequence above it whose limit, if a fixed point, is it (Knaster–Tarski; no
  contraction is used).
* The contract operator (26.2.15): states `Q ≥ 0`; an action is an investment `I`, a loan `b`,
  repayments `d(Y')` and continuation values `w(Y')` chosen with `U(Y') ≤ w(Y') ≤ V(Y' − d(Y'))`
  (Atkeson's formulation with `U_d` as a choice, p. 1092); feasibility (26.2.15b), the lender's
  participation (26.2.15c), the borrower's participation (26.2.15d) and incentive compatibility
  (26.2.15e) (`ac_Feas`, `ac_T`). It is monotone and maps `[U, W]` into itself
  (`ac_T_mono`, `ac_T_ge_U`, `ac_T_le_W`).
* `ac_contract`: the optimal contract value `V*` exists, `U ≤ V* ≤ W`, it solves the Bellman
  equation (26.2.15), it is the largest such solution and the largest self-generating function,
  and iterations from `W` stay above it (LS pp. 1088–1090, 1117).
* The first-order approach (p. 1091, footnote 3, and (26.A.1)): for `u, λ` concave,
  incentive compatibility (26.2.15e) is *equivalent* to the first-order condition with
  complementary slackness (`ac_first_order_approach`); when `X = Σ w(g₀ − g₁) < 0`, `I = 0`
  (`ac_X_neg`). (26.2.16) makes repayments increase in investment (`eq_26_2_16`).
* (26.2.17)–(26.2.18): the derivative of the Lagrangian in `U_d(Yᵢ)` and the multiplier condition
  (`eq_26_2_18`); a negative left side forces `μ₃ > 0` and a binding participation constraint
  (`ac_mu3_pos`).
* (26.2.19)–(26.2.20) corrected: `V(Q) ≥ U(Q + b)` (`eq_26_2_20`); the printed version without
  the weight `1 − δ` is false (`ac_eq_26_2_20_printed_false`). Capital outflows under distress:
  where the participation constraint binds, `b' ≤ d(Yᵢ)` (`ac_capital_outflow`).
* Appendix A: the investment rule (26.A.2) corrected (`eq_26_A_2`), the printed one refuted
  (`ac_eq_26_A_2_printed_false`) and identified as the rule for `λ = (I(Yₙ + 2M))^{1/2}`
  (`ac_A_2_printed_lambda`); the first-order condition's inequality reversed
  (`ac_A_foc_printed_false`); `α₁ = α₂` removes the moral hazard (`ac_A_alpha_equal`), while
  `α₀ < α₁` gives the monotone likelihood ratio (`ac_A_alpha_mlrp`).

Departures. Repayments satisfy `d(Y') ≤ Y'` (the state `Q' = Y' − d(Y')` is nonnegative); the
contract's continuation values are chosen subject to `w ≤ V(Y' − d)` as in Atkeson's
formulation (26.2.17), which makes the operator monotone. That `V*` is the supremum over all
history-dependent contracts (the APS factorisation cited from Atkeson 1988, 1991) is not
formalised.
-/

namespace LS.InternationalTrade

open Set Filter Topology

/-! ### Largest fixed points -/

/-- Knaster–Tarski on an order interval of functions: if `T` is monotone on `[L, B]`, maps it into
itself, `L ≤ B`, then `T` has a fixed point `V* ∈ [L, B]` that is the largest `V ∈ [L, B]` with
`V ≤ T V` (in particular the largest fixed point there). -/
theorem ac_gfp {X : Type*} (T : (X → ℝ) → (X → ℝ)) {L B : X → ℝ} (hLB : L ≤ B)
    (hmaps : ∀ V, L ≤ V → V ≤ B → L ≤ T V ∧ T V ≤ B)
    (hmono : ∀ V V', L ≤ V → V ≤ V' → V' ≤ B → T V ≤ T V') :
    ∃ V, L ≤ V ∧ V ≤ B ∧ T V = V ∧ ∀ V', L ≤ V' → V' ≤ B → V' ≤ T V' → V' ≤ V := by
  have hF : Fact (L ≤ B) := ⟨hLB⟩
  let _ : CompleteLattice (Icc L B) := Set.Icc.completeLattice
  let f : Icc L B →o Icc L B :=
    ⟨fun V => ⟨T V.1, hmaps V.1 V.2.1 V.2.2⟩, fun V W h => hmono V.1 W.1 V.2.1 h W.2.2⟩
  refine ⟨(OrderHom.gfp f).1, (OrderHom.gfp f).2.1, (OrderHom.gfp f).2.2, ?_, ?_⟩
  · exact congrArg Subtype.val (OrderHom.map_gfp f)
  · intro V' hL' hB' hself
    have : (⟨V', hL', hB'⟩ : Icc L B) ≤ OrderHom.gfp f := OrderHom.le_gfp f hself
    exact this

/-- Iterating from the upper bound `B` (LS p. 1090: "begin from a large enough initial value
function"): `Tᵏ B` decreases, stays above every self-generating `V ∈ [L, B]` (so above the
largest fixed point), converges pointwise, and if its limit is a fixed point it is the largest
fixed point. -/
theorem ac_iterate {X : Type*} (T : (X → ℝ) → (X → ℝ)) {L B : X → ℝ} (hLB : L ≤ B)
    (hmaps : ∀ V, L ≤ V → V ≤ B → L ≤ T V ∧ T V ≤ B)
    (hmono : ∀ V V', L ≤ V → V ≤ V' → V' ≤ B → T V ≤ T V') {V : X → ℝ} (hVL : L ≤ V)
    (hVB : V ≤ B) (hVfix : T V = V)
    (hVgreat : ∀ V', L ≤ V' → V' ≤ B → V' ≤ T V' → V' ≤ V) :
    Antitone (fun k => T^[k] B) ∧ (∀ k, V ≤ T^[k] B) ∧
      (∀ x, Tendsto (fun k => T^[k] B x) atTop (𝓝 (⨅ k, T^[k] B x))) ∧
      (T (fun x => ⨅ k, T^[k] B x) = (fun x => ⨅ k, T^[k] B x) →
        (fun x => ⨅ k, T^[k] B x) = V) := by
  have hmem : ∀ k, L ≤ T^[k] B ∧ T^[k] B ≤ B := by
    intro k
    induction k with
    | zero => exact ⟨hLB, le_rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hmaps _ ih.1 ih.2
  have hstep : ∀ k, T (T^[k] B) ≤ T^[k] B := by
    intro k
    induction k with
    | zero => exact (hmaps B hLB le_rfl).2
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hmono _ _ (hmaps _ (hmem k).1 (hmem k).2).1 ih (hmem k).2
  have hanti : Antitone (fun k => T^[k] B) := antitone_nat_of_succ_le (fun k => by
    rw [Function.iterate_succ_apply']
    exact hstep k)
  have habove : ∀ k, V ≤ T^[k] B := by
    intro k
    induction k with
    | zero => exact hVB
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← hVfix]
      exact hmono _ _ hVL ih (hmem k).2
  have hbdd : ∀ x, BddBelow (Set.range fun k => T^[k] B x) :=
    fun x => ⟨V x, by rintro _ ⟨k, rfl⟩; exact habove k x⟩
  have htend : ∀ x, Tendsto (fun k => T^[k] B x) atTop (𝓝 (⨅ k, T^[k] B x)) :=
    fun x => tendsto_atTop_ciInf (fun a b hab => hanti hab x) (hbdd x)
  refine ⟨hanti, habove, htend, fun hfix => ?_⟩
  have hge : V ≤ fun x => ⨅ k, T^[k] B x := fun x => le_ciInf (fun k => habove k x)
  have hle : (fun x => ⨅ k, T^[k] B x) ≤ B := fun x => (ciInf_le (hbdd x) 0).trans le_rfl
  exact le_antisymm (hVgreat _ (hVL.trans hge) hle hfix.ge) hge

/-! ### The contract operator -/

variable {n : ℕ}

/-- The state space `Q ≥ 0`. -/
abbrev ac_X : Type := ↥(Ici (0 : ℝ))

/-- The borrower's objective (26.2.15e) with resources `R = Q + b` and continuation values `w`:
`(1 − δ)u(R − I) + δ Σ w(Y') g(Y', I)`. -/
noncomputable def ac_bobj (A : AtkEnv n) (w : Fin n → ℝ) (R I : ℝ) : ℝ :=
  (1 - A.δ) * A.u (R - I) + A.δ * ∑ i, w i * am_g A I i

/-- An admissible contract action at state `Q` given the continuation value function `V`
(26.2.15b–e): `0 ≤ I ≤ Q + b` (so `c = Q + b − I ≥ 0`), `b ≤ M`, `−d ≤ M`,
`b ≤ δ Σ d g(·, I)` (26.2.15c), `U(Y') ≤ w(Y') ≤ V(Y' − d(Y'))` (26.2.15d), `d(Y') ≤ Y'`, and
`I` maximises the borrower's objective (26.2.15e). -/
def ac_Feas (A : AtkEnv n) (V : ac_X → ℝ) (Q : ac_X) (I b : ℝ) (d w : Fin n → ℝ) : Prop :=
  0 ≤ I ∧ I ≤ Q.1 + b ∧ b ≤ A.M ∧ (∀ i, -A.M ≤ d i) ∧ b ≤ A.δ * ∑ i, d i * am_g A I i ∧
    (∀ i, am_U A (A.Y i) ≤ w i) ∧
    (∃ hd : ∀ i, d i ≤ A.Y i, ∀ i, w i ≤ V ⟨A.Y i - d i, sub_nonneg.2 (hd i)⟩) ∧
    ∀ J ∈ Icc 0 (Q.1 + b), ac_bobj A w (Q.1 + b) J ≤ ac_bobj A w (Q.1 + b) I

/-- The values of admissible actions at `Q`. -/
def ac_S (A : AtkEnv n) (V : ac_X → ℝ) (Q : ac_X) : Set ℝ :=
  {x | ∃ I b d w, ac_Feas A V Q I b d w ∧ x = ac_bobj A w (Q.1 + b) I}

/-- The contract operator (26.2.15a): `(TV)(Q) = sup` of the admissible values. -/
noncomputable def ac_T (A : AtkEnv n) (V : ac_X → ℝ) : ac_X → ℝ := fun Q => sSup (ac_S A V Q)

/-- The autarky value on the state space. -/
noncomputable def ac_U (A : AtkEnv n) : ac_X → ℝ := fun Q => am_U A Q.1

/-- The full-insurance value on the state space. -/
noncomputable def ac_W (A : AtkEnv n) : ac_X → ℝ := fun Q => am_W A Q.1

/-- Autarky (`b = 0`, `d = 0`, `w = U(Y')`, autarky investment) is admissible for every
`V ≥ U`, with value `U(Q)`. -/
theorem ac_U_mem_S (A : AtkEnv n) {V : ac_X → ℝ} (hV : ac_U A ≤ V) (Q : ac_X) :
    am_U A Q.1 ∈ ac_S A V Q := by
  obtain ⟨I, hI, hval, hmax⟩ := eq_26_2_5 A Q.2
  refine ⟨I, 0, fun _ => 0, fun i => am_U A (A.Y i), ⟨hI.1, by simpa using hI.2, A.M_pos.le,
    fun i => by linarith [A.M_pos], by simp, fun i => le_rfl, ⟨fun i => A.Y_nonneg i,
    fun i => ?_⟩, fun J hJ => ?_⟩, ?_⟩
  · have := hV ⟨A.Y i - 0, sub_nonneg.2 (A.Y_nonneg i)⟩
    simpa [ac_U] using this
  · simp only [add_zero] at hJ ⊢
    unfold ac_bobj
    rw [← hval]
    exact hmax J hJ
  · unfold ac_bobj
    simp only [add_zero]
    exact hval

/-- Every admissible value under `V ≤ W` is at most `W(Q)` (full insurance relaxes all the
constraints): the full-insurance Bellman inequality `am_W_bellman`. -/
theorem ac_S_le_W (A : AtkEnv n) {V : ac_X → ℝ} (hV : V ≤ ac_W A) (Q : ac_X) :
    ∀ x ∈ ac_S A V Q, x ≤ am_W A Q.1 := by
  rintro x ⟨I, b, d, w, ⟨hI0, hIR, _, _, hlend, _, ⟨hd, hw⟩, _⟩, rfl⟩
  have hb := am_W_bellman A (Q := Q.1) (I := I) (c := Q.1 + b - I) (d := d) hI0
    (by linarith) hd (by
      have : ∑ i, A.δ * am_g A I i * d i = A.δ * ∑ i, d i * am_g A I i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      rw [this]
      linarith)
  unfold ac_bobj
  have hs : ∑ i, w i * am_g A I i ≤ ∑ i, am_W A (A.Y i - d i) * am_g A I i := by
    refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right ?_ (am_g_pos A I i).le)
    exact (hw i).trans (hV _)
  have := mul_le_mul_of_nonneg_left hs A.δ_pos.le
  linarith

/-- `T V ≥ U` for `U ≤ V ≤ W`. -/
theorem ac_T_ge_U (A : AtkEnv n) {V : ac_X → ℝ} (hU : ac_U A ≤ V) (hW : V ≤ ac_W A) :
    ac_U A ≤ ac_T A V :=
  fun Q => le_csSup ⟨am_W A Q.1, ac_S_le_W A hW Q⟩ (ac_U_mem_S A hU Q)

/-- `T V ≤ W` for `U ≤ V ≤ W`. -/
theorem ac_T_le_W (A : AtkEnv n) {V : ac_X → ℝ} (hU : ac_U A ≤ V) (hW : V ≤ ac_W A) :
    ac_T A V ≤ ac_W A :=
  fun Q => csSup_le ⟨_, ac_U_mem_S A hU Q⟩ (ac_S_le_W A hW Q)

/-- The contract operator is monotone on `[U, W]`: a larger continuation value function allows
more continuation values (LS p. 1090). -/
theorem ac_T_mono (A : AtkEnv n) {V V' : ac_X → ℝ} (hU : ac_U A ≤ V) (hVV : V ≤ V')
    (hW : V' ≤ ac_W A) : ac_T A V ≤ ac_T A V' := by
  intro Q
  refine csSup_le_csSup ⟨am_W A Q.1, ac_S_le_W A hW Q⟩ ⟨_, ac_U_mem_S A hU Q⟩ ?_
  rintro x ⟨I, b, d, w, ⟨h1, h2, h3, h4, h5, h6, ⟨hd, hw⟩, h8⟩, rfl⟩
  exact ⟨I, b, d, w, ⟨h1, h2, h3, h4, h5, h6, ⟨hd, fun i => (hw i).trans (hVV _)⟩, h8⟩, rfl⟩

/-- LS, §26.2.3, pp. 1088–1090, and Appendix A, p. 1117: the optimal contract value `V*` exists,
lies between autarky and full insurance (`U ≤ V* ≤ W`), satisfies the Bellman equation
(26.2.15), is the largest solution in `[U, W]` and the largest self-generating `V` there
(`V ≤ TV`), and the iterations `Tᵏ W` from the full-insurance value decrease and stay above it;
their limit, if a fixed point, is `V*`. -/
theorem ac_contract (A : AtkEnv n) [NeZero n] :
    ∃ Vs : ac_X → ℝ, ac_U A ≤ Vs ∧ Vs ≤ ac_W A ∧ ac_T A Vs = Vs ∧
      (∀ V, ac_U A ≤ V → V ≤ ac_W A → V ≤ ac_T A V → V ≤ Vs) ∧
      Antitone (fun k => (ac_T A)^[k] (ac_W A)) ∧ (∀ k, Vs ≤ (ac_T A)^[k] (ac_W A)) ∧
      ((ac_T A (fun x => ⨅ k, (ac_T A)^[k] (ac_W A) x) = fun x => ⨅ k, (ac_T A)^[k] (ac_W A) x) →
        (fun x => ⨅ k, (ac_T A)^[k] (ac_W A) x) = Vs) := by
  have hLB : ac_U A ≤ ac_W A := fun Q => am_U_le_W A Q.2
  have hmaps : ∀ V, ac_U A ≤ V → V ≤ ac_W A → ac_U A ≤ ac_T A V ∧ ac_T A V ≤ ac_W A :=
    fun V h1 h2 => ⟨ac_T_ge_U A h1 h2, ac_T_le_W A h1 h2⟩
  have hmono : ∀ V V', ac_U A ≤ V → V ≤ V' → V' ≤ ac_W A → ac_T A V ≤ ac_T A V' :=
    fun V V' h1 h2 h3 => ac_T_mono A h1 h2 h3
  obtain ⟨Vs, h1, h2, h3, h4⟩ := ac_gfp (ac_T A) hLB hmaps hmono
  obtain ⟨i1, i2, _, i4⟩ := ac_iterate (ac_T A) hLB hmaps hmono h1 h2 h3 h4
  exact ⟨Vs, h1, h2, h3, h4, i1, i2, i4⟩

/-! ### The first-order approach -/

/-- LS, (26.2.16), p. 1091: if `Σ dᵢ[g₀(Yᵢ) − g₁(Yᵢ)] ≥ 0` and `λ' ≥ 0`, the expected repayment
`Σ dᵢ g(Yᵢ, I)` is nondecreasing in investment: its derivative is `λ'(I) Σ dᵢ(g₀ − g₁) ≥ 0`. -/
theorem eq_26_2_16 (A : AtkEnv n) (d : Fin n → ℝ) {I l : ℝ} (hl : HasDerivAt A.lam l I)
    (hl0 : 0 ≤ l) (h16 : 0 ≤ ∑ i, d i * (A.g0 i - A.g1 i)) :
    HasDerivAt (fun J => ∑ i, d i * am_g A J i) (l * ∑ i, d i * (A.g0 i - A.g1 i)) I ∧
      0 ≤ l * ∑ i, d i * (A.g0 i - A.g1 i) :=
  ⟨am_sum_g_hasDerivAt A d hl, mul_nonneg hl0 h16⟩

/-- The derivative of the borrower's objective:
`−(1 − δ)u'(R − I) + δλ'(I) Σ w(g₀ − g₁)`, the left side of the first-order condition on
p. 1091 and in Appendix A. -/
theorem ac_bobj_hasDerivAt (A : AtkEnv n) (w : Fin n → ℝ) {R I u' l : ℝ}
    (hu : HasDerivAt A.u u' (R - I)) (hl : HasDerivAt A.lam l I) :
    HasDerivAt (ac_bobj A w R)
      (-(1 - A.δ) * u' + A.δ * (l * ∑ i, w i * (A.g0 i - A.g1 i))) I := by
  have hc : HasDerivAt (fun J => A.u (R - J)) (u' * (-1)) I :=
    hu.comp I ((hasDerivAt_id' I).const_sub R)
  have := (hc.const_mul (1 - A.δ)).add ((am_sum_g_hasDerivAt A w hl).const_mul A.δ)
  exact this.congr_deriv (by ring)

/-- **The first-order approach** (LS p. 1091 and footnote 3; Appendix A, step 1). With `u` and `λ`
concave (and `λ` nondecreasing, `u' > 0`), the borrower's incentive constraint (26.2.15e) at an
investment `I ∈ [0, R)` (positive consumption) is *equivalent* to the first-order condition
`−(1 − δ)u'(R − I) + δλ'(I)X ≤ 0, = 0 if I > 0`, where `X = Σ w(g₀ − g₁)` as in (26.A.1). For
`X ≥ 0` the objective is concave; for `X < 0` it is nonincreasing and only `I = 0` qualifies. No
separate validity condition (Rogerson 1985b) is needed. -/
theorem ac_first_order_approach (A : AtkEnv n) (w : Fin n → ℝ) {R I u' l : ℝ}
    (hI : I ∈ Ico 0 R) (hu : HasDerivAt A.u u' (R - I)) (hu' : 0 < u')
    (hl : HasDerivAt A.lam l I) (hl0 : 0 ≤ l) :
    (∀ J ∈ Icc 0 R, ac_bobj A w R J ≤ ac_bobj A w R I) ↔
      (-(1 - A.δ) * u' + A.δ * (l * ∑ i, w i * (A.g0 i - A.g1 i)) ≤ 0 ∧
        (0 < I → -(1 - A.δ) * u' + A.δ * (l * ∑ i, w i * (A.g0 i - A.g1 i)) = 0)) := by
  have hd := ac_bobj_hasDerivAt A w hu hl
  set X := ∑ i, w i * (A.g0 i - A.g1 i) with hX
  set D := -(1 - A.δ) * u' + A.δ * (l * X) with hD
  have h1 : 0 < 1 - A.δ := by linarith [A.δ_lt]
  constructor
  · exact fun hmax => am_kkt_of_max hI hd hmax
  · rintro ⟨hD0, hDI⟩ J hJ
    have hsplit : ∀ K, ac_bobj A w R K =
        (1 - A.δ) * A.u (R - K) + A.δ * ∑ i, w i * A.g1 i + A.δ * A.lam K * X := by
      intro K
      unfold ac_bobj
      rw [am_sum_g A w K]
      ring
    rcases le_or_gt 0 X with hX0 | hXn
    · -- concave objective
      have hconc : ConcaveOn ℝ (Icc 0 R) (ac_bobj A w R) := by
        refine ⟨convex_Icc 0 R, fun x hx y hy a b ha hb hab => ?_⟩
        simp only [smul_eq_mul]
        rw [hsplit, hsplit, hsplit]
        have hRx : R - x ∈ Ici (0 : ℝ) := by
          simp only [mem_Ici]
          linarith [hx.2]
        have hRy : R - y ∈ Ici (0 : ℝ) := by
          simp only [mem_Ici]
          linarith [hy.2]
        have hux := A.u_concave.2 hRx hRy ha hb hab
        have hlx := A.lam_concave.2 (show x ∈ Ici (0 : ℝ) from hx.1)
          (show y ∈ Ici (0 : ℝ) from hy.1) ha hb hab
        simp only [smul_eq_mul] at hux hlx
        have hR : a * (R - x) + b * (R - y) = R - (a * x + b * y) := by
          have : b = 1 - a := by linarith
          subst this
          ring
        rw [hR] at hux
        have hb' : b = 1 - a := by linarith
        subst hb'
        nlinarith [mul_le_mul_of_nonneg_left hux h1.le,
          mul_le_mul_of_nonneg_left hlx (mul_nonneg A.δ_pos.le hX0)]
      have ht := am_concave_tangent hconc ⟨hI.1, hI.2.le⟩ hJ hd
      rcases eq_or_lt_of_le hI.1 with h0 | hpos
      · rw [← h0] at ht ⊢
        nlinarith [hJ.1]
      · rw [hDI hpos] at ht
        linarith
    · -- `X < 0`: the objective is nonincreasing, so only `I = 0` satisfies the condition
      have hI0 : I = 0 := by
        rcases eq_or_lt_of_le hI.1 with h0 | hpos
        · exact h0.symm
        · exfalso
          have := hDI hpos
          have : A.δ * (l * X) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos A.δ_pos.le (mul_nonpos_of_nonneg_of_nonpos hl0 hXn.le)
          nlinarith
      rw [hI0, hsplit, hsplit]
      have hRJ : R - J ∈ Ici (0 : ℝ) := by
        simp only [mem_Ici]
        linarith [hJ.2]
      have hR0 : R - 0 ∈ Ici (0 : ℝ) := by
        simp only [mem_Ici]
        linarith [hJ.1, hJ.2]
      have hu1 : A.u (R - J) ≤ A.u (R - 0) :=
        A.u_strictMono.monotoneOn hRJ hR0 (by linarith [hJ.1])
      have hl1 : A.lam 0 ≤ A.lam J := A.lam_mono hJ.1
      have := mul_le_mul_of_nonneg_left hu1 h1.le
      have := mul_le_mul_of_nonpos_right hl1 hXn.le
      nlinarith [A.δ_pos]

/-- LS, Appendix A, p. 1118: "when `X(d) < 0`, `I = 0`": with `X < 0`, `I = 0` maximises the
borrower's objective on `[0, R]`, and is its only maximiser. -/
theorem ac_X_neg (A : AtkEnv n) (w : Fin n → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hX : ∑ i, w i * (A.g0 i - A.g1 i) < 0) :
    (∀ J ∈ Icc 0 R, ac_bobj A w R J ≤ ac_bobj A w R 0) ∧
      ∀ J ∈ Ioc 0 R, ac_bobj A w R J < ac_bobj A w R 0 := by
  have h1 : 0 < 1 - A.δ := by linarith [A.δ_lt]
  have hsplit : ∀ K, ac_bobj A w R K = (1 - A.δ) * A.u (R - K) + A.δ * ∑ i, w i * A.g1 i +
      A.δ * A.lam K * ∑ i, w i * (A.g0 i - A.g1 i) := by
    intro K
    unfold ac_bobj
    rw [am_sum_g A w K]
    ring
  have key : ∀ J ∈ Icc 0 R, A.δ * A.lam J * ∑ i, w i * (A.g0 i - A.g1 i) ≤
      A.δ * A.lam 0 * ∑ i, w i * (A.g0 i - A.g1 i) := by
    intro J hJ
    have hl1 : A.lam 0 ≤ A.lam J := A.lam_mono hJ.1
    have := mul_le_mul_of_nonpos_right hl1 hX.le
    nlinarith [A.δ_pos]
  have hR0 : R - 0 ∈ Ici (0 : ℝ) := by
    simp only [mem_Ici]
    linarith
  refine ⟨fun J hJ => ?_, fun J hJ => ?_⟩
  · rw [hsplit, hsplit]
    have hRJ : R - J ∈ Ici (0 : ℝ) := by
      simp only [mem_Ici]
      linarith [hJ.2]
    have hu1 : A.u (R - J) ≤ A.u (R - 0) :=
      A.u_strictMono.monotoneOn hRJ hR0 (by linarith [hJ.1])
    have := mul_le_mul_of_nonneg_left hu1 h1.le
    linarith [key J hJ]
  · rw [hsplit, hsplit]
    have hRJ : R - J ∈ Ici (0 : ℝ) := by
      simp only [mem_Ici]
      linarith [hJ.2]
    have hu1 : A.u (R - J) < A.u (R - 0) :=
      A.u_strictMono hRJ hR0 (by linarith [hJ.1])
    have := mul_lt_mul_of_pos_left hu1 h1
    linarith [key J ⟨hJ.1.le, hJ.2⟩]

/-- LS, Appendix A, p. 1117 (inequality reversed): the printed first-order condition
`−(1 − δ)u' + δλ'X ≥ 0, = 0 if I > 0` fails at the optimum `I = 0` whenever `X < 0` (with
`u' > 0`, `λ' ≥ 0`): there the left side is negative. The correct sign is `≤ 0`, as in (26.2.6). -/
theorem ac_A_foc_printed_false {δ u' l X : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hu' : 0 < u')
    (hl0 : 0 ≤ l) (hX : X < 0) :
    -(1 - δ) * u' + δ * (l * X) < 0 ∧ ¬ (0 ≤ -(1 - δ) * u' + δ * (l * X)) := by
  have : δ * (l * X) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hδ0.le (mul_nonpos_of_nonneg_of_nonpos hl0 hX.le)
  have h2 : 0 < (1 - δ) * u' := mul_pos (by linarith) hu'
  constructor <;> nlinarith

/-! ### The Lagrangian and binding participation -/

/-- The Lagrangian (26.2.17), LS p. 1092, as a function of the continuation values `U_d`. -/
noncomputable def ac_J (A : AtkEnv n) (c Q b I : ℝ) (d Ud Uaut Vc gI μ3 μ5 : Fin n → ℝ)
    (μ1 μ2 μ4 u'c : ℝ) : ℝ :=
  (1 - A.δ) * A.u c + A.δ * ∑ i, Ud i * am_g A I i + μ1 * (Q + b - c - I) +
    μ2 * (A.δ * ∑ i, d i * am_g A I i - b) +
    A.δ * ∑ i, μ3 i * am_g A I i * (Ud i - Uaut i) +
    μ4 * (-(1 - A.δ) * u'c + A.δ * ∑ i, Ud i * gI i) +
    A.δ * ∑ i, μ5 i * am_g A I i * (Vc i - Ud i)

/-- LS, (26.2.17)–(26.2.18), p. 1092: the derivative of the Lagrangian in `U_d(Yᵢ)` is
`δg + δμ₃g + μ₄δg_I − δμ₅g` (with `g = g(Yᵢ, I)`, `g_I = g_I(Yᵢ, I)`); setting it to zero gives
`1 + μ₄ g_I/g = μ₅(Yᵢ) − μ₃(Yᵢ)`. -/
theorem eq_26_2_18 (A : AtkEnv n) (c Q b I : ℝ) (d Ud Uaut Vc gI μ3 μ5 : Fin n → ℝ)
    (μ1 μ2 μ4 u'c : ℝ) (i : Fin n) :
    HasDerivAt (fun x => ac_J A c Q b I d (Function.update Ud i x) Uaut Vc gI μ3 μ5 μ1 μ2 μ4 u'c)
      (A.δ * am_g A I i + A.δ * μ3 i * am_g A I i + μ4 * A.δ * gI i -
        A.δ * μ5 i * am_g A I i) (Ud i) ∧
      (A.δ * am_g A I i + A.δ * μ3 i * am_g A I i + μ4 * A.δ * gI i -
          A.δ * μ5 i * am_g A I i = 0 ↔ 1 + μ4 * (gI i / am_g A I i) = μ5 i - μ3 i) := by
  classical
  have hsum : ∀ (f : Fin n → ℝ → ℝ) (c : ℝ), HasDerivAt (f i) c (Ud i) →
      HasDerivAt (fun x => ∑ j, f j (Function.update Ud i x j)) c (Ud i) := by
    intro f c hf
    have h : (fun x => ∑ j, f j (Function.update Ud i x j)) =
        fun x => f i x + ∑ j ∈ Finset.univ.erase i, f j (Ud j) := by
      funext x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl
        (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    rw [h]
    exact hf.add_const _
  have hS1 := hsum (fun j y => y * am_g A I j) _ (hasDerivAt_mul_const (am_g A I i))
  have hS3 := hsum (fun j y => μ3 j * am_g A I j * (y - Uaut j)) _
    (((hasDerivAt_id' (Ud i)).sub_const (Uaut i)).const_mul (μ3 i * am_g A I i))
  have hS4 := hsum (fun j y => y * gI j) _ (hasDerivAt_mul_const (gI i))
  have hS5 := hsum (fun j y => μ5 j * am_g A I j * (Vc j - y)) _
    (((hasDerivAt_id' (Ud i)).const_sub (Vc i)).const_mul (μ5 i * am_g A I i))
  have hd := (((((((hasDerivAt_const (Ud i) ((1 - A.δ) * A.u c)).add (hS1.const_mul A.δ)).add
    (hasDerivAt_const (Ud i) (μ1 * (Q + b - c - I)))).add
    (hasDerivAt_const (Ud i) (μ2 * (A.δ * ∑ j, d j * am_g A I j - b)))).add
    (hS3.const_mul A.δ)).add
    (((hasDerivAt_const (Ud i) (-(1 - A.δ) * u'c)).add (hS4.const_mul A.δ)).const_mul μ4)).add
    (hS5.const_mul A.δ))
  have hg := am_g_pos A I i
  refine ⟨?_, ?_⟩
  · unfold ac_J
    exact hd.congr_deriv (by ring)
  · constructor
    · intro h
      field_simp
      nlinarith [A.δ_pos]
    · intro h
      have hdg : A.δ * am_g A I i ≠ 0 := (mul_pos A.δ_pos hg).ne'
      have : A.δ * am_g A I i * (1 + μ4 * (gI i / am_g A I i) - (μ5 i - μ3 i)) = 0 := by
        rw [h]
        ring
      have e : A.δ * am_g A I i + A.δ * μ3 i * am_g A I i + μ4 * A.δ * gI i -
          A.δ * μ5 i * am_g A I i =
          A.δ * am_g A I i * (1 + μ4 * (gI i / am_g A I i) - (μ5 i - μ3 i)) := by
        field_simp
        ring
      rw [e, this]

/-- LS, p. 1093: all multipliers are nonnegative, so when the left side of (26.2.18) is negative,
`μ₃(Yᵢ) > 0`; with complementary slackness `μ₃(Yᵢ)(U_d(Yᵢ) − U(Yᵢ)) = 0` the participation
constraint (26.2.15d) binds, `U_d(Yᵢ) = U(Yᵢ)`. -/
theorem ac_mu3_pos {μ3 μ4 μ5 s Ud Ua : ℝ} (hμ5 : 0 ≤ μ5) (h18 : 1 + μ4 * s = μ5 - μ3)
    (hneg : 1 + μ4 * s < 0) (hcs : μ3 * (Ud - Ua) = 0) : 0 < μ3 ∧ Ud = Ua := by
  have hμ3 : 0 < μ3 := by linarith
  refine ⟨hμ3, ?_⟩
  rcases mul_eq_zero.1 hcs with h | h
  · linarith
  · linarith

/-! ### Capital outflows -/

/-- LS, (26.2.19)–(26.2.20), p. 1093, corrected: for every admissible action at `Q` with loan
`b`, the borrower's value is at least the autarky value of the resources, `U(Q + b)`
(the weight `1 − δ` on `u(Q + b − I)` is needed for this to be `U(Q + b)`). Hence a fixed point
`V = TV` satisfies `V(Q) ≥ U(Q + b)`. -/
theorem eq_26_2_20 (A : AtkEnv n) {V : ac_X → ℝ} (hW : V ≤ ac_W A) (hfix : ac_T A V = V)
    {Q : ac_X} {I b : ℝ} {d w : Fin n → ℝ}
    (hf : ac_Feas A V Q I b d w) :
    am_U A (Q.1 + b) ≤ ac_bobj A w (Q.1 + b) I ∧ am_U A (Q.1 + b) ≤ V Q := by
  obtain ⟨hI0, hIR, _, _, _, hwU, _, hic⟩ := hf
  have hR : 0 ≤ Q.1 + b := le_trans hI0 hIR
  obtain ⟨J, hJ, hval, _⟩ := eq_26_2_5 A hR
  have h1 : am_U A (Q.1 + b) ≤ ac_bobj A w (Q.1 + b) J := by
    rw [hval]
    unfold ac_bobj
    have : ∑ i, am_U A (A.Y i) * am_g A J i ≤ ∑ i, w i * am_g A J i :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hwU i) (am_g_pos A J i).le)
    have := mul_le_mul_of_nonneg_left this A.δ_pos.le
    linarith
  have h2 := h1.trans (hic J hJ)
  refine ⟨h2, ?_⟩
  rw [← hfix]
  exact h2.trans (le_csSup ⟨am_W A Q.1, ac_S_le_W A hW Q⟩
    ⟨I, b, d, w, ⟨hI0, hIR, ‹_›, ‹_›, ‹_›, hwU, ‹_›, hic⟩, rfl⟩)

/-- LS, (26.2.20), p. 1093, as printed (without the weight `1 − δ`) is false: if `u > 0`, then
`max_I {u(R − I) + δ Σ U(Y')g(Y', I)} > U(R)`, so it is not `≡ U(R)`. The environment
`am_toyEnv` (`u = 1 + √·`) satisfies the hypothesis. -/
theorem ac_eq_26_2_20_printed_false (A : AtkEnv n) (hu : ∀ c, 0 ≤ c → 0 < A.u c) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ I ∈ Icc 0 R, am_U A R < A.u (R - I) + A.δ * ∑ i, am_U A (A.Y i) * am_g A I i := by
  obtain ⟨I, hI, hval, _⟩ := eq_26_2_5 A hR
  refine ⟨I, hI, ?_⟩
  rw [hval]
  have := hu (R - I) (by linarith [hI.2])
  nlinarith [A.δ_pos]

/-- `am_toyEnv` has `u > 0`. -/
theorem ac_toy_u_pos : ∀ c, 0 ≤ c → 0 < am_toyEnv.u c := fun c _ => by
  change 0 < 1 + Real.sqrt c
  positivity

/-- **Capital outflows under distress** (LS, pp. 1092–1093). Let `V = TV` be a contract value with
`V ≤ W` (for instance `V*`). If in state `Yᵢ` the participation constraint binds,
`V(Yᵢ − dᵢ) = U(Yᵢ)`, then every admissible action at the new state `Q' = Yᵢ − dᵢ` has a new loan
`b' ≤ dᵢ`: no capital inflow. -/
theorem ac_capital_outflow (A : AtkEnv n) {V : ac_X → ℝ} (hW : V ≤ ac_W A)
    (hfix : ac_T A V = V) {i : Fin n} {di : ℝ} (hdi : di ≤ A.Y i)
    (hbind : V ⟨A.Y i - di, sub_nonneg.2 hdi⟩ = am_U A (A.Y i)) {I b : ℝ} {d w : Fin n → ℝ}
    (hf : ac_Feas A V ⟨A.Y i - di, sub_nonneg.2 hdi⟩ I b d w) : b ≤ di := by
  have h := (eq_26_2_20 A hW hfix hf).2
  rw [hbind] at h
  have hR : 0 ≤ A.Y i - di + b := le_trans hf.1 hf.2.1
  by_contra hc
  have hlt : A.Y i < A.Y i - di + b := by linarith [not_le.1 hc]
  have := am_U_strictMono A (mem_Ici.2 (A.Y_nonneg i)) (mem_Ici.2 hR) hlt
  change am_U A (A.Y i - di + b) ≤ am_U A (A.Y i) at h
  linarith

/-! ### Appendix A -/

/-- `P/√p = Q/√q ⟺ P²q = Q²p` for `p, q > 0`, `P, Q ≥ 0`. -/
theorem ac_div_sqrt_iff {p q P Qv : ℝ} (hp : 0 < p) (hq : 0 < q) (hP : 0 ≤ P) (hQ : 0 ≤ Qv) :
    P / Real.sqrt p = Qv / Real.sqrt q ↔ P ^ 2 * q = Qv ^ 2 * p := by
  have hsp := Real.sqrt_pos.2 hp
  have hsq := Real.sqrt_pos.2 hq
  rw [div_eq_div_iff hsp.ne' hsq.ne', ← pow_left_inj₀ (by positivity) (by positivity) two_ne_zero,
    mul_pow, mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]

/-- LS, (26.A.2), p. 1118, corrected. With `u(c) = 2c^{1/2}` (`u'(c) = c^{−1/2}`),
`λ(I) = (I/K)^{1/2}` with `K = Yₙ + 2M` (`λ'(I) = 1/(2(KI)^{1/2})`) and `X > 0`, the borrower's
first-order condition `−(1 − δ)u'(R − I) + δλ'(I)X = 0` at `I ∈ (0, R)` holds iff
`I = δ²X²R/(4(1 − δ)²K + δ²X²)`. -/
theorem eq_26_A_2 {δ K X R I : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 0 < K) (hX : 0 < X)
    (hI : I ∈ Ioo 0 R) :
    (HasDerivAt (fun c => 2 * Real.sqrt c) (1 / Real.sqrt (R - I)) (R - I) ∧
      HasDerivAt (fun J => Real.sqrt (J / K)) (1 / (2 * Real.sqrt (K * I))) I) ∧
      (-(1 - δ) * (1 / Real.sqrt (R - I)) + δ * (1 / (2 * Real.sqrt (K * I))) * X = 0 ↔
        I = δ ^ 2 * X ^ 2 * R / (4 * (1 - δ) ^ 2 * K + δ ^ 2 * X ^ 2)) := by
  have hc : 0 < R - I := by linarith [hI.2]
  have hKI : 0 < K * I := mul_pos hK hI.1
  have hsc := Real.sqrt_pos.2 hc
  have hsk := Real.sqrt_pos.2 hKI
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := (Real.hasDerivAt_sqrt hc.ne').const_mul 2
    convert this using 1
    field_simp
  · have h1 : HasDerivAt (fun J => J / K) (1 / K) I := by
      simpa using (hasDerivAt_id' I).div_const K
    have := (Real.hasDerivAt_sqrt (div_pos hI.1 hK).ne').comp I h1
    refine this.congr_deriv ?_
    have hsK := Real.sqrt_pos.2 hK
    have hsI := Real.sqrt_pos.2 hI.1
    rw [Real.sqrt_div hI.1.le, Real.sqrt_mul hK.le]
    field_simp
    exact Real.sq_sqrt hK.le
  · have hden : 0 < 4 * (1 - δ) ^ 2 * K + δ ^ 2 * X ^ 2 := by positivity
    rw [show -(1 - δ) * (1 / Real.sqrt (R - I)) + δ * (1 / (2 * Real.sqrt (K * I))) * X =
      δ * X / 2 / Real.sqrt (K * I) - (1 - δ) / Real.sqrt (R - I) by ring, sub_eq_zero,
      ac_div_sqrt_iff hKI hc (by positivity) (by linarith), eq_div_iff hden.ne']
    constructor
    · intro h
      linear_combination (-4) * h
    · intro h
      linear_combination (-1 / 4) * h

/-- LS, (26.A.2), p. 1118, as printed, `I = δ²(Yₙ + 2M)X²(Q + b)/(4(1 − δ)² + δ²(Yₙ + 2M)X²)`,
violates the first-order condition: with the book's `δ = 0.9`, `Yₙ = 200`, `M = 100`
(`K = 400`), and `X = 1`, `R = 100`, the printed `I ∈ (0, R)` is not the solution. -/
theorem ac_eq_26_A_2_printed_false :
    let Ip : ℝ :=
      (9 / 10) ^ 2 * 400 * 1 ^ 2 * 100 / (4 * (1 - 9 / 10) ^ 2 + (9 / 10) ^ 2 * 400 * 1 ^ 2)
    Ip ∈ Ioo 0 100 ∧
      -(1 - 9 / 10) * (1 / Real.sqrt (100 - Ip)) +
        9 / 10 * (1 / (2 * Real.sqrt (400 * Ip))) * 1 ≠ 0 := by
  intro Ip
  have hIp : Ip = 810000 / 8101 := by
    simp only [Ip]
    norm_num
  have hmem : Ip ∈ Ioo 0 100 := by
    rw [hIp]
    constructor <;> norm_num
  refine ⟨hmem, fun h => ?_⟩
  have := ((eq_26_A_2 (δ := 9 / 10) (K := 400) (X := 1) (R := 100) (I := Ip) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hmem).2).1 h
  rw [hIp] at this
  norm_num at this

/-- LS, (26.A.2), p. 1118: the printed rule is the first-order condition for
`λ(I) = (IK)^{1/2}` (`λ'(I) = K^{1/2}/(2I^{1/2})`) instead of `λ(I) = (I/K)^{1/2}`. -/
theorem ac_A_2_printed_lambda {δ K X R I : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 0 < K)
    (hX : 0 < X) (hI : I ∈ Ioo 0 R) :
    -(1 - δ) * (1 / Real.sqrt (R - I)) + δ * (Real.sqrt K / (2 * Real.sqrt I)) * X = 0 ↔
      I = δ ^ 2 * K * X ^ 2 * R / (4 * (1 - δ) ^ 2 + δ ^ 2 * K * X ^ 2) := by
  have hc : 0 < R - I := by linarith [hI.2]
  have hsK := Real.sqrt_pos.2 hK
  have hden : 0 < 4 * (1 - δ) ^ 2 + δ ^ 2 * K * X ^ 2 := by positivity
  rw [show -(1 - δ) * (1 / Real.sqrt (R - I)) + δ * (Real.sqrt K / (2 * Real.sqrt I)) * X =
    δ * X * Real.sqrt K / 2 / Real.sqrt I - (1 - δ) / Real.sqrt (R - I) by ring, sub_eq_zero,
    ac_div_sqrt_iff hI.1 hc (by positivity) (by linarith), eq_div_iff hden.ne']
  have hKsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK.le
  constructor
  · intro h
    linear_combination (-4) * h + δ ^ 2 * X ^ 2 * (R - I) * hKsq
  · intro h
    linear_combination (-1 / 4) * h + 1 / 4 * δ ^ 2 * X ^ 2 * (R - I) * hKsq

/-- The exponential densities of Appendix A: `gₐ(Yⱼ) = exp(−αYⱼ)/Σₖ exp(−αYₖ)`. -/
noncomputable def ac_gexp (Y : Fin n → ℝ) (α : ℝ) (j : Fin n) : ℝ :=
  Real.exp (-α * Y j) / ∑ k, Real.exp (-α * Y k)

/-- LS, Appendix A, p. 1117: with `α₁ = α₂` the two densities coincide, so `g_I = λ'(g₀ − g₁) = 0`
and `Σ Y(g₀ − g₁) = 0`: (26.2.4) fails and investment has no effect on the distribution (no moral
hazard). -/
theorem ac_A_alpha_equal (Y : Fin n → ℝ) (α l : ℝ) :
    (∀ j, l * (ac_gexp Y α j - ac_gexp Y α j) = 0) ∧
      ∑ j, Y j * (ac_gexp Y α j - ac_gexp Y α j) = 0 := by
  constructor <;> simp

/-- LS, Appendix A: for `α₀ < α₁` and increasing outputs the likelihood ratio `g₀/g₁` of the
exponential densities is strictly increasing (so (26.2.4) holds by `eq_26_2_4`). -/
theorem ac_A_alpha_mlrp [NeZero n] (Y : Fin n → ℝ) (hY : StrictMono Y) {α0 α1 : ℝ}
    (hα : α0 < α1) : StrictMono (fun j => ac_gexp Y α0 j / ac_gexp Y α1 j) := by
  intro i j hij
  have hS0 : 0 < ∑ k, Real.exp (-α0 * Y k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
  have hS1 : 0 < ∑ k, Real.exp (-α1 * Y k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
  have hr : ∀ m, ac_gexp Y α0 m / ac_gexp Y α1 m =
      (∑ k, Real.exp (-α1 * Y k)) / (∑ k, Real.exp (-α0 * Y k)) *
        Real.exp ((α1 - α0) * Y m) := by
    intro m
    unfold ac_gexp
    have e : Real.exp ((α1 - α0) * Y m) = Real.exp (-α0 * Y m) / Real.exp (-α1 * Y m) := by
      rw [← Real.exp_sub]
      ring_nf
    rw [e]
    field_simp
  simp only [hr]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) (div_pos hS1 hS0)
  exact mul_lt_mul_of_pos_left (hY hij) (by linarith)

end LS.InternationalTrade
