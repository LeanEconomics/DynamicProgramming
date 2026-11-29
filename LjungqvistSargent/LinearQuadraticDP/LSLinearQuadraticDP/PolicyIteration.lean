/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSLinearQuadraticDP.Regulator

/-!
# The policy improvement algorithm for the linear regulator

Ljungqvist and Sargent (LS), §5.2.3, p. 132, and Exercise 5.2, p. 145.

Starting from `F₀` with `√β(A − BF₀)` stable, the algorithm alternates the policy evaluation
(5.2.10) `P_j = R + F_j'QF_j + β(A − BF_j)'P_j(A − BF_j)` and the improvement (5.2.11)
`F_{j+1} = β(Q + βB'P_jB)⁻¹B'P_jA`.

* Policy evaluation: `pval` is the book's series `∑ βᵏ((A − BF)ᵏ)'(R + F'QF)(A − BF)ᵏ`; when
  `√β(A − BF)` is stable it converges (`pval_hasSum`), solves (5.2.10) uniquely (`eq_5_2_10`),
  and `x₀'P_Fx₀` is the discounted cost of following `u_t = −Fx_t` forever
  (`eq_5_2_10_value`).
* Policy improvement: (5.2.11) solves the two-period problem with continuation value
  `−x*'P_jx*` (`eq_5_2_11`).
* Convergence (beyond the text, decision 5): for `R ≻ 0`, `Q ≻ 0` the iteration is well defined
  (every `√β(A − BF_j)` stays stable), `P_{j+1} ⪯ P_j`, `P ⪯ P_j`, and `P_j → P`, `F_j → F`,
  where `P` is the unique positive semidefinite solution of (5.2.9) (`policy_iteration`). The
  undiscounted core is `pi_converges` (Hewer's argument: the improved policy satisfies a
  Lyapunov inequality, hence is stable, and its cost is lower).
-/

namespace LS.LinearQuadraticDP

open Matrix Filter Topology
open Miao.LinearQuadratic
open scoped MatrixOrder

/-! ### The undiscounted core in Sargent–Stachurski form -/

variable {K U : Type*} [Fintype K] [DecidableEq K] [Fintype U] [DecidableEq U]

omit [DecidableEq K] in
/-- The improvement step: at a fixed point `T_F P = P` of a policy, the greedy policy
`F(P)` satisfies `T_{F(P)} P ⪯ P`. -/
theorem pi_TF_gain_le (L : SS.LQProblem K U) {F : Matrix U K ℝ} {P : Matrix K K ℝ}
    (hP : P.PosSemidef) (hfix : L.TF F P = P) : L.TF (L.gain P) P ≤ P := by
  have h := (L.gain_iff_TF_le hP (L.gain P)).1 rfl F
  rwa [hfix] at h

omit [DecidableEq K] [DecidableEq U] in
/-- A Lyapunov inequality gives stability: if `Q ≻ 0`, `P ⪰ 0` and `T_G P ⪯ P`, then
`A + BG` is stable. -/
theorem pi_stable_of_le [Nonempty K] (L : SS.LQProblem K U) (hQ : L.Q.PosDef)
    {G : Matrix U K ℝ} {P : Matrix K K ℝ} (hP : P.PosSemidef) (hle : L.TF G P ≤ P) :
    L.IsStable G := by
  classical
  rw [SS.LQProblem.IsStable, ← ls_stable_iff_specRad, ls_stable_iff_tendsto]
  intro v
  set x : ℕ → K → ℝ := fun t => (L.closedLoop G ^ t) *ᵥ v
  have hx : ∀ t, x (t + 1) = L.closedLoop G *ᵥ x t := fun t => by
    simp only [x]
    rw [pow_succ', mulVec_mulVec]
  have hPq := (SS.LQProblem.posSemidef_iff_real.1 hP).2
  have hRq := (SS.LQProblem.posSemidef_iff_real.1 L.R_pd.posSemidef).2
  have hQq := (SS.LQProblem.posSemidef_iff_real.1 L.Q_psd).2
  have hdq := (SS.LQProblem.posSemidef_iff_real.1 (le_iff.1 hle)).2
  have hstep : ∀ t, x t ⬝ᵥ (L.costMat G *ᵥ x t) + x (t + 1) ⬝ᵥ (P *ᵥ x (t + 1)) ≤
      x t ⬝ᵥ (P *ᵥ x t) := by
    intro t
    have h := hdq (x t)
    rw [sub_mulVec, dotProduct_sub, SS.LQProblem.TF_eq, add_mulVec, dotProduct_add,
      SS.LQProblem.dotProduct_transpose_mul_mul, ← hx t] at h
    linarith
  have hsum : ∀ n, ∑ t ∈ Finset.range n, x t ⬝ᵥ (L.costMat G *ᵥ x t) ≤
      x 0 ⬝ᵥ (P *ᵥ x 0) - x n ⬝ᵥ (P *ᵥ x n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; linarith [hstep n]
  have hsplit : ∀ t, x t ⬝ᵥ (L.costMat G *ᵥ x t) =
      (G *ᵥ x t) ⬝ᵥ (L.R *ᵥ (G *ᵥ x t)) + x t ⬝ᵥ (L.Q *ᵥ x t) := by
    intro t
    rw [SS.LQProblem.costMat, add_mulVec, dotProduct_add,
      SS.LQProblem.dotProduct_transpose_mul_mul]
  have hnn : ∀ t, 0 ≤ x t ⬝ᵥ (L.costMat G *ᵥ x t) := fun t => by
    rw [hsplit]; exact add_nonneg (hRq _) (hQq _)
  have hs : Summable fun t => x t ⬝ᵥ (L.costMat G *ᵥ x t) :=
    summable_of_sum_range_le hnn fun n => (hsum n).trans (by linarith [hPq (x n)])
  have h0 := hs.tendsto_atTop_zero
  refine ls_tendsto_zero_of_quad_posDef hQ ?_
  refine squeeze_zero (fun t => hQq _) (fun t => ?_) h0
  rw [hsplit]
  linarith [hRq (G *ᵥ x t)]

omit [Fintype K] [DecidableEq K] [DecidableEq U] in
/-- The Loewner order is closed: a limit of matrices `⪯ P` is `⪯ P`. -/
theorem pi_le_of_tendsto {M : ℕ → Matrix K K ℝ} {M₀ P : Matrix K K ℝ}
    (h : Tendsto M atTop (𝓝 M₀)) (hle : ∀ᶠ n in atTop, M n ≤ P) : M₀ ≤ P := by
  rw [le_iff]
  refine posSemidef_is_closed.mem_of_tendsto (tendsto_const_nhds.sub h) ?_
  filter_upwards [hle] with n hn
  exact le_iff.1 hn

omit [Fintype K] [DecidableEq K] [DecidableEq U] in
/-- The Loewner order is closed: a limit of matrices `⪰ P` is `⪰ P`. -/
theorem pi_ge_of_tendsto {M : ℕ → Matrix K K ℝ} {M₀ P : Matrix K K ℝ}
    (h : Tendsto M atTop (𝓝 M₀)) (hle : ∀ᶠ n in atTop, P ≤ M n) : P ≤ M₀ := by
  rw [le_iff]
  refine posSemidef_is_closed.mem_of_tendsto (h.sub tendsto_const_nhds) ?_
  filter_upwards [hle] with n hn
  exact le_iff.1 hn

omit [DecidableEq U] in
/-- The cost of a stable policy `G` with `T_G P ⪯ P` is at most `P`: `P_G ⪯ P`. -/
theorem pi_PF_le [Nonempty K] (L : SS.LQProblem K U) {G : Matrix U K ℝ} (hG : L.IsStable G)
    {P : Matrix K K ℝ} (hle : L.TF G P ≤ P) : L.PF G ≤ P := by
  have hit : ∀ n, (L.TF G)^[n] P ≤ P := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (L.TF_mono G ih).trans hle
  have hlim : Tendsto (fun n => (L.TF G)^[n] P) atTop (𝓝 (L.PF G)) :=
    tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => hG.tendsto_TF_iterate P a b
  exact pi_le_of_tendsto hlim (Eventually.of_forall hit)

/-- The policy iteration sequence (Howard): `F₀` given, `F_{j+1} = F(P_{F_j})`. -/
noncomputable def piSeq (L : SS.LQProblem K U) (F₀ : Matrix U K ℝ) : ℕ → Matrix U K ℝ
  | 0 => F₀
  | j + 1 => L.gain (L.PF (piSeq L F₀ j))

/-- One policy-improvement step (beyond the text): if `Q ≻ 0` and `F` is stable, the improved
policy `F(P_F)` is stable and costs less, `P_{F(P_F)} ⪯ P_F`. -/
theorem pi_step [Nonempty K] (L : SS.LQProblem K U) (hQ : L.Q.PosDef) {F : Matrix U K ℝ}
    (hF : L.IsStable F) :
    L.IsStable (L.gain (L.PF F)) ∧ L.PF (L.gain (L.PF F)) ≤ L.PF F := by
  have hP := hF.PF_posSemidef
  have hle := pi_TF_gain_le L hP hF.TF_PF
  have hst := pi_stable_of_le L hQ hP hle
  exact ⟨hst, pi_PF_le L hst hle⟩

omit [DecidableEq K] [DecidableEq U] in
/-- The policy-iteration matrix `T_F(P)` is continuous jointly in `(F, P)`. -/
theorem pi_tendsto_TF (L : SS.LQProblem K U) {F : ℕ → Matrix U K ℝ} {F₀ : Matrix U K ℝ}
    {P : ℕ → Matrix K K ℝ} {P₀ : Matrix K K ℝ} (hF : Tendsto F atTop (𝓝 F₀))
    (hP : Tendsto P atTop (𝓝 P₀)) :
    Tendsto (fun j => L.TF (F j) (P j)) atTop (𝓝 (L.TF F₀ P₀)) := by
  have hcl : Tendsto (fun j => L.A + L.B * F j) atTop (𝓝 (L.A + L.B * F₀)) :=
    tendsto_const_nhds.add (ls_tendsto_mul tendsto_const_nhds hF)
  have hFT : Tendsto (fun j => (F j)ᵀ) atTop (𝓝 F₀ᵀ) :=
    (continuous_id.matrix_transpose.tendsto _).comp hF
  have hclT : Tendsto (fun j => (L.A + L.B * F j)ᵀ) atTop (𝓝 (L.A + L.B * F₀)ᵀ) :=
    (continuous_id.matrix_transpose.tendsto _).comp hcl
  exact (tendsto_const_nhds.add (ls_tendsto_mul (ls_tendsto_mul hFT tendsto_const_nhds) hF)).add
    (ls_tendsto_mul (ls_tendsto_mul hclT hP) hcl)

/-- **Convergence of policy iteration** (beyond the text, decision 5; Hewer 1971): for an
undiscounted problem with `Q ≻ 0` and a stable initial policy `F₀`, every policy `F_j` of the
iteration is stable, the costs decrease, `P_{F_{j+1}} ⪯ P_{F_j}`, they stay above the unique
positive semidefinite Riccati fixed point `P`, and `P_{F_j} → P`, `F_j → F(P)`. -/
theorem pi_converges [Nonempty K] (L : SS.LQProblem K U) (hQ : L.Q.PosDef)
    {F₀ : Matrix U K ℝ} (hF₀ : L.IsStable F₀) :
    ∃ P : Matrix K K ℝ, P.PosSemidef ∧ L.riccati P = P ∧
      (∀ P' : Matrix K K ℝ, P'.PosSemidef → L.riccati P' = P' → P' = P) ∧
      (∀ j, L.IsStable (piSeq L F₀ j)) ∧
      (∀ j, L.PF (piSeq L F₀ (j + 1)) ≤ L.PF (piSeq L F₀ j)) ∧
      (∀ j, P ≤ L.PF (piSeq L F₀ j)) ∧
      Tendsto (fun j => L.PF (piSeq L F₀ j)) atTop (𝓝 P) ∧
      Tendsto (piSeq L F₀) atTop (𝓝 (L.gain P)) := by
  set Fs := piSeq L F₀
  set Ps := fun j => L.PF (Fs j)
  have hstab : ∀ j, L.IsStable (Fs j) := by
    intro j
    induction j with
    | zero => exact hF₀
    | succ j ih => exact (pi_step L hQ ih).1
  have hmono : ∀ j, Ps (j + 1) ≤ Ps j := fun j => (pi_step L hQ (hstab j)).2
  have hpsd : ∀ j, (Ps j).PosSemidef := fun j => (hstab j).PF_posSemidef
  have hanti : Antitone Ps := antitone_nat_of_succ_le hmono
  have hsym : ∀ j, (Ps j)ᵀ = Ps j := fun j => (SS.LQProblem.posSemidef_iff_real.1 (hpsd j)).1
  have hq : ∀ v : K → ℝ, ∃ c, Tendsto (fun j => v ⬝ᵥ (Ps j *ᵥ v)) atTop (𝓝 c) := by
    intro v
    have hanti' : Antitone fun j => v ⬝ᵥ (Ps j *ᵥ v) := fun i j hij => ls_quad_le (hanti hij) v
    exact ⟨_, tendsto_atTop_ciInf hanti' ⟨0, by
      rintro _ ⟨j, rfl⟩; exact (SS.LQProblem.posSemidef_iff_real.1 (hpsd j)).2 v⟩⟩
  obtain ⟨Pl, -, hlim⟩ := ls_exists_tendsto_of_quad hsym hq
  have hPl : Pl.PosSemidef :=
    posSemidef_is_closed.mem_of_tendsto hlim (Eventually.of_forall hpsd)
  have hFlim : Tendsto (fun j => Fs (j + 1)) atTop (𝓝 (L.gain Pl)) :=
    ls_tendsto_gain L hPl hlim
  have hFlim' : Tendsto Fs atTop (𝓝 (L.gain Pl)) := (tendsto_add_atTop_iff_nat 1).1 hFlim
  have hPlim' : Tendsto (fun j => Ps (j + 1)) atTop (𝓝 Pl) := (tendsto_add_atTop_iff_nat 1).2 hlim
  have hTF : Tendsto (fun j => L.TF (Fs (j + 1)) (Ps (j + 1))) atTop
      (𝓝 (L.TF (L.gain Pl) Pl)) := pi_tendsto_TF L hFlim hPlim'
  have hTFeq : (fun j => L.TF (Fs (j + 1)) (Ps (j + 1))) = fun j => Ps (j + 1) :=
    funext fun j => (hstab (j + 1)).TF_PF
  rw [hTFeq] at hTF
  have hfix : L.riccati Pl = Pl := by
    rw [L.riccati_eq_TF hPl]
    exact tendsto_nhds_unique hTF hPlim'
  obtain ⟨P, -, -, -, -, -, huniq⟩ := ls_riccati_main L (Or.inl ⟨F₀, hF₀⟩)
    fun F => ls_detects_of_posDef L hQ F
  have hPe : Pl = P := huniq Pl hPl hfix
  subst hPe
  refine ⟨Pl, hPl, hfix, huniq, hstab, hmono, fun j => ?_, hlim, hFlim'⟩
  refine pi_le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  exact hanti hn

/-! ### Policy evaluation and improvement in LS notation -/

variable {X : Type*} [Fintype X]

/-- LS, p. 132: the value matrix of following `u_t = −Fx_t` forever, the series
`P_F = ∑ₖ βᵏ((A − BF)ᵏ)'(R + F'QF)(A − BF)ᵏ` (entrywise). -/
noncomputable def pval [DecidableEq X] (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    (R : Matrix X X ℝ) (Q : Matrix U U ℝ) (F : Matrix U X ℝ) : Matrix X X ℝ :=
  Matrix.of fun a b => ∑' k : ℕ,
    (β ^ k • (((A - B * F) ^ k)ᵀ * (R + Fᵀ * Q * F) * (A - B * F) ^ k)) a b

omit [DecidableEq K] [DecidableEq U] in
/-- The Sargent–Stachurski closed loop of `−F` is `√β(A − BF)`. -/
theorem pi_toSS_closedLoop (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) {R : Matrix X X ℝ}
    (hR : R.PosSemidef) {Q : Matrix U U ℝ} (hQ : Q.PosDef) (F : Matrix U X ℝ) :
    ((lqp β A B (0 : Matrix X Unit ℝ) R Q).toSS hR hQ).closedLoop (-F) =
      Real.sqrt β • (A - B * F) :=
  LSProblem.toSS_closedLoop _ hR hQ F

omit [DecidableEq K] [DecidableEq U] in
/-- The Sargent–Stachurski cost matrix of `−F` is `R + F'QF`. -/
theorem pi_toSS_costMat (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) {R : Matrix X X ℝ}
    (hR : R.PosSemidef) {Q : Matrix U U ℝ} (hQ : Q.PosDef) (F : Matrix U X ℝ) :
    ((lqp β A B (0 : Matrix X Unit ℝ) R Q).toSS hR hQ).costMat (-F) = R + Fᵀ * Q * F :=
  LSProblem.toSS_costMat _ hR hQ F

omit [DecidableEq K] in
/-- The Sargent–Stachurski gain is minus the LS gain. -/
theorem pi_toSS_gain (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    {R : Matrix X X ℝ} (hR : R.PosSemidef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    (P : Matrix X X ℝ) :
    ((lqp β A B (0 : Matrix X Unit ℝ) R Q).toSS hR hQ).gain P = -gainF β A B Q P :=
  (LSProblem.toSS_gain _ rfl hβ hR hQ P).trans (by rw [reg_F_eq])

omit [DecidableEq K] [DecidableEq U] in
/-- The undiscounted cost matrix of `pval` is the Sargent–Stachurski `P_{−F}`. -/
theorem pval_eq_PF [DecidableEq X] (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    {R : Matrix X X ℝ} (hR : R.PosSemidef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    (F : Matrix U X ℝ) :
    pval β A B R Q F = ((lqp β A B (0 : Matrix X Unit ℝ) R Q).toSS hR hQ).PF (-F) := by
  ext a b
  simp only [pval, SS.LQProblem.PF, of_apply, SS.LQProblem.discCost,
    pi_toSS_closedLoop β A B hR hQ, pi_toSS_costMat β A B hR hQ, LSProblem.ls_sqrt_sandwich hβ]

omit [DecidableEq K] [DecidableEq U] in
/-- LS, p. 132: if the eigenvalues of `A − BF` are bounded in modulus by `1/√β` (`√β(A − BF)`
stable), the series `∑ βᵏ((A − BF)ᵏ)'(R + F'QF)(A − BF)ᵏ` converges to `P_F`. -/
theorem pval_hasSum [Nonempty X] [DecidableEq X] (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ)
    (B : Matrix X U ℝ) {R : Matrix X X ℝ} (hR : R.PosSemidef) {Q : Matrix U U ℝ}
    (hQ : Q.PosDef) {F : Matrix U X ℝ} (hst : ls_Stable (Real.sqrt β • (A - B * F))) :
    HasSum (fun k : ℕ => β ^ k • (((A - B * F) ^ k)ᵀ * (R + Fᵀ * Q * F) * (A - B * F) ^ k))
      (pval β A B R Q F) := by
  set L := (lqp β A B (0 : Matrix X Unit ℝ) R Q).toSS hR hQ
  have hst' : L.IsStable (-F) := by
    rw [SS.LQProblem.IsStable, pi_toSS_closedLoop β A B hR hQ F]
    exact ls_specRad_lt_of_stable hst
  rw [pval_eq_PF β hβ A B hR hQ]
  refine Pi.hasSum.2 fun a => Pi.hasSum.2 fun b => ?_
  refine (hst'.hasSum_PF a b).congr_fun fun k => ?_
  simp only [L, SS.LQProblem.discCost, pi_toSS_closedLoop β A B hR hQ,
    pi_toSS_costMat β A B hR hQ, LSProblem.ls_sqrt_sandwich hβ]

omit [DecidableEq K] [DecidableEq U] in
/-- LS, (5.2.10), p. 132: for `√β(A − BF)` stable, `P_F` solves the discrete Lyapunov equation
`P = R + F'QF + β(A − BF)'P(A − BF)`, and it is its only solution. -/
theorem eq_5_2_10 [Nonempty X] [DecidableEq X] (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ)
    (B : Matrix X U ℝ) {R : Matrix X X ℝ} (hR : R.PosSemidef) {Q : Matrix U U ℝ}
    (hQ : Q.PosDef) {F : Matrix U X ℝ} (hst : ls_Stable (Real.sqrt β • (A - B * F))) :
    pval β A B R Q F = R + Fᵀ * Q * F + β • ((A - B * F)ᵀ * pval β A B R Q F * (A - B * F)) ∧
      ∀ P' : Matrix X X ℝ, P' = R + Fᵀ * Q * F + β • ((A - B * F)ᵀ * P' * (A - B * F)) →
        P' = pval β A B R Q F := by
  set L := (lqp β A B (0 : Matrix X Unit ℝ) R Q).toSS hR hQ
  have hst' : L.IsStable (-F) := by
    rw [SS.LQProblem.IsStable, pi_toSS_closedLoop β A B hR hQ F]
    exact ls_specRad_lt_of_stable hst
  have hTF : ∀ P, L.TF (-F) P = R + Fᵀ * Q * F + β • ((A - B * F)ᵀ * P * (A - B * F)) := by
    intro P
    rw [SS.LQProblem.TF_eq, pi_toSS_closedLoop β A B hR hQ F, pi_toSS_costMat β A B hR hQ F]
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hβ]
  rw [pval_eq_PF β hβ A B hR hQ]
  refine ⟨by rw [← hTF, hst'.TF_PF], fun P' hP' => hst'.eq_PF (by rw [hTF]; exact hP'.symm)⟩

omit [DecidableEq K] [DecidableEq U] in
/-- LS, p. 132: `x₀'P_Fx₀` is the discounted cost of using `u_t = −Fx_t` forever:
along `x_{t+1} = (A − BF)x_t`, `∑ βᵗ(x_t'Rx_t + u_t'Qu_t) = x₀'P_Fx₀`. -/
theorem eq_5_2_10_value [Nonempty X] [DecidableEq X] (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ)
    (B : Matrix X U ℝ) {R : Matrix X X ℝ} (hR : R.PosSemidef) {Q : Matrix U U ℝ}
    (hQ : Q.PosDef) {F : Matrix U X ℝ} (hst : ls_Stable (Real.sqrt β • (A - B * F)))
    {x : ℕ → X → ℝ} (hx : ∀ t, x (t + 1) = (A - B * F) *ᵥ x t) :
    HasSum (fun t => β ^ t * (x t ⬝ᵥ (R *ᵥ x t) + (-(F *ᵥ x t)) ⬝ᵥ (Q *ᵥ (-(F *ᵥ x t)))))
      (x 0 ⬝ᵥ (pval β A B R Q F *ᵥ x 0)) := by
  have hs := pval_hasSum β hβ A B hR hQ hst
  have hxt : ∀ t, x t = ((A - B * F) ^ t) *ᵥ x 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [hx, ih, mulVec_mulVec, pow_succ']
  have h : HasSum (fun k : ℕ => x 0 ⬝ᵥ ((β ^ k • (((A - B * F) ^ k)ᵀ * (R + Fᵀ * Q * F) *
      (A - B * F) ^ k)) *ᵥ x 0)) (x 0 ⬝ᵥ (pval β A B R Q F *ᵥ x 0)) := by
    have hl : ∀ M : Matrix X X ℝ, x 0 ⬝ᵥ (M *ᵥ x 0) = ∑ a, ∑ b, x 0 a * M a b * x 0 b := by
      intro M
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp only [hl]
    exact hasSum_sum fun a _ => hasSum_sum fun b _ =>
      (((Pi.hasSum.1 ((Pi.hasSum.1 hs) a)) b).mul_left (x 0 a)).mul_right (x 0 b)
  refine h.congr_fun fun t => ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, SS.LQProblem.dotProduct_transpose_mul_mul,
    ← hxt t, add_mulVec, dotProduct_add, SS.LQProblem.dotProduct_transpose_mul_mul]
  simp only [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

omit [DecidableEq K] in
/-- LS, (5.2.11), p. 132: `F_{j+1} = β(Q + βB'P_jB)⁻¹B'P_jA` is the optimal first-period rule of
the two-period problem with second-period value `−x*'P_jx*`: for `Q ≻ 0`, `P_j ⪰ 0`,
`u'Qu + β(Ax + Bu)'P_j(Ax + Bu)` is minimised exactly at `u = −F_{j+1}x`. -/
theorem eq_5_2_11 (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    {Q : Matrix U U ℝ} (hQ : Q.PosDef) {P : Matrix X X ℝ} (hP : P.PosSemidef) (x : X → ℝ) :
    (∀ u : U → ℝ, (-(gainF β A B Q P *ᵥ x)) ⬝ᵥ (Q *ᵥ (-(gainF β A B Q P *ᵥ x))) +
        β * ((A *ᵥ x + B *ᵥ (-(gainF β A B Q P *ᵥ x))) ⬝ᵥ
          (P *ᵥ (A *ᵥ x + B *ᵥ (-(gainF β A B Q P *ᵥ x))))) ≤
        u ⬝ᵥ (Q *ᵥ u) + β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)))) ∧
      ∀ u : U → ℝ, (u ⬝ᵥ (Q *ᵥ u) + β * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) =
        (-(gainF β A B Q P *ᵥ x)) ⬝ᵥ (Q *ᵥ (-(gainF β A B Q P *ᵥ x))) +
          β * ((A *ᵥ x + B *ᵥ (-(gainF β A B Q P *ᵥ x))) ⬝ᵥ
            (P *ᵥ (A *ᵥ x + B *ᵥ (-(gainF β A B Q P *ᵥ x)))))) ↔
        u = -(gainF β A B Q P *ᵥ x) := by
  obtain ⟨⟨hmem, hub⟩, hiff⟩ := eq_5_2_2 β hβ A B (0 : Matrix X X ℝ) hQ hP x
  obtain ⟨u₀, hu₀⟩ := hmem
  have hu₀' := (hiff u₀).1 hu₀
  subst hu₀'
  simp only [zero_mulVec, dotProduct_zero, neg_zero, zero_sub] at hu₀ hub hiff
  refine ⟨fun u => ?_, fun u => ?_⟩
  · have := hub ⟨u, rfl⟩
    linarith
  · rw [← hiff u]
    constructor <;> intro h <;> linarith

/-! ### Policy iteration for the discounted regulator -/

variable [DecidableEq X]

/-- LS, (5.2.10)–(5.2.11), p. 132: the policy iteration sequence `F₀` given,
`F_{j+1} = β(Q + βB'P_jB)⁻¹B'P_jA` with `P_j = P_{F_j}`. -/
noncomputable def piF (β : ℝ) (A : Matrix X X ℝ) (B : Matrix X U ℝ) (R : Matrix X X ℝ)
    (Q : Matrix U U ℝ) (F₀ : Matrix U X ℝ) : ℕ → Matrix U X ℝ
  | 0 => F₀
  | j + 1 => gainF β A B Q (pval β A B R Q (piF β A B R Q F₀ j))

omit [DecidableEq K] in
/-- The LS policy iteration is the Sargent–Stachurski one for `(R, Q, √βA, √βB)` with the sign
of the gains reversed. -/
theorem piF_eq_piSeq (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ) (B : Matrix X U ℝ)
    {R : Matrix X X ℝ} (hR : R.PosSemidef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    (F₀ : Matrix U X ℝ) (j : ℕ) :
    piSeq ((lqp β A B (0 : Matrix X Unit ℝ) R Q).toSS hR hQ) (-F₀) j = -piF β A B R Q F₀ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [piSeq, piF, ih, ← pval_eq_PF β hβ A B hR hQ]
    exact pi_toSS_gain β hβ A B hR hQ _

omit [DecidableEq K] in
/-- **Policy iteration for the discounted regulator** (LS, §5.2.3, p. 132; convergence beyond
the text, decision 5). Let `R ≻ 0`, `Q ≻ 0`, `β ≥ 0` and `√β(A − BF₀)` stable. Then every
`√β(A − BF_j)` is stable (so (5.2.10) is solvable at every step), `P_{j+1} ⪯ P_j`, `P ⪯ P_j`,
`P_j → P` and `F_j → F = β(Q + βB'PB)⁻¹B'PA`, where `P` is the unique positive semidefinite
solution of the discounted Riccati equation (5.2.9). -/
theorem policy_iteration [Nonempty X] (β : ℝ) (hβ : 0 ≤ β) (A : Matrix X X ℝ)
    (B : Matrix X U ℝ) {R : Matrix X X ℝ} (hR : R.PosDef) {Q : Matrix U U ℝ} (hQ : Q.PosDef)
    {F₀ : Matrix U X ℝ} (hF₀ : ls_Stable (Real.sqrt β • (A - B * F₀))) :
    ∃ P : Matrix X X ℝ, P.PosSemidef ∧ ric β A B R Q P = P ∧
      (∀ P' : Matrix X X ℝ, P'.PosSemidef → ric β A B R Q P' = P' → P' = P) ∧
      (∀ j, ls_Stable (Real.sqrt β • (A - B * piF β A B R Q F₀ j))) ∧
      (∀ j, pval β A B R Q (piF β A B R Q F₀ (j + 1)) ≤ pval β A B R Q (piF β A B R Q F₀ j)) ∧
      (∀ j, P ≤ pval β A B R Q (piF β A B R Q F₀ j)) ∧
      Tendsto (fun j => pval β A B R Q (piF β A B R Q F₀ j)) atTop (𝓝 P) ∧
      Tendsto (piF β A B R Q F₀) atTop (𝓝 (gainF β A B Q P)) := by
  set L := (lqp β A B (0 : Matrix X Unit ℝ) R Q).toSS hR.posSemidef hQ
  have hcl : ∀ F, L.closedLoop (-F) = Real.sqrt β • (A - B * F) :=
    pi_toSS_closedLoop β A B hR.posSemidef hQ
  have hF₀' : L.IsStable (-F₀) := by
    rw [SS.LQProblem.IsStable, hcl]
    exact ls_specRad_lt_of_stable hF₀
  obtain ⟨P, hP, hfix, huniq, hst, hmono, hlow, hlim, hFlim⟩ :=
    pi_converges L hR hF₀'
  have hseq : ∀ j, piSeq L (-F₀) j = -piF β A B R Q F₀ j :=
    piF_eq_piSeq β hβ A B hR.posSemidef hQ F₀
  have hpv : ∀ j, L.PF (piSeq L (-F₀) j) = pval β A B R Q (piF β A B R Q F₀ j) := fun j => by
    rw [hseq, pval_eq_PF β hβ A B hR.posSemidef hQ]
  have hric : ∀ P', L.riccati P' = ric β A B R Q P' :=
    reg_toSS_riccati β hβ A B (0 : Matrix X Unit ℝ) hR.posSemidef hQ
  refine ⟨P, hP, by rw [← hric]; exact hfix, fun P' hP' h => huniq P' hP' (by rw [hric]; exact h),
    fun j => ?_, fun j => ?_, fun j => ?_, ?_, ?_⟩
  · have := ls_stable_of_specRad (hst j)
    rwa [hseq, hcl] at this
  · have := hmono j
    rwa [hpv, hpv] at this
  · have := hlow j
    rwa [hpv] at this
  · simpa only [hpv] using hlim
  · have hg : L.gain P = -gainF β A B Q P := pi_toSS_gain β hβ A B hR.posSemidef hQ P
    have h := hFlim.neg
    simp only [hseq, hg, neg_neg] at h
    exact h

end LS.LinearQuadraticDP
