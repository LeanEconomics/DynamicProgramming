/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYRiccatiODE.Global

/-!
# Companion equations, the Riccati reduction of forward–backward systems, and the cost of means

Tool project beyond the text of Bensoussan, Frehse and Yam, *Mean Field Games and Mean Field
Type Control Theory* (2013).

* The affine companion equations of the LQ value function (BFY (6.12)–(6.14), p. 47; (8.72)–
  (8.73), p. 84, deterministic part): `-dr/dt = (A - N P)ᵀ r + P c + q`, `r(T) = q_T`, and
  `-ds/dt = rᵀc - ½ rᵀN r + k`, `s(T) = k_T`, have solutions on `[0, T]` for continuous data
  (`ric_companion_r_exists`, `ric_companion_s_exists`), by the backward linear existence
  theorem `ric_linear_exists_backward` (reusing `fsm_ode_exists_backward`). Together with the
  global Riccati solution this supplies every hypothesis of `ric_verification`
  (`ric_lq_solution`).
* The Riccati reduction of a linear forward–backward system (BFY (6.17)/(6.20)–(6.21), p. 48,
  and (6.34)/(6.36), pp. 50–51): if `Σ` solves `dΣ/dt + Σ A₁ + A₂ᵀ Σ - Σ N Σ + Q' = 0` and
  `dX̄/dt = (A₁ - NΣ) X̄`, then `Ȳ = Σ X̄` satisfies `dX̄/dt = A₁ X̄ - N Ȳ`,
  `-dȲ/dt = A₂ᵀ Ȳ + Q' X̄`, `Ȳ(T) = Σ(T) X̄(T)` (`ric_reduction`, `ric_reduction_exists`). The
  symmetric case (6.36) always has a solution under (6.35) (`ric_mftc_mean_system_exists`).
* The cost of means (the mean-field use of the verification theorem, Ch. 6 §6.3): for a finite
  population with weights summing to one, the mean-tracking cost splits into the cost of the
  deviations plus the cost of the mean, `Σ wₖ (xₖ - S z)ᵀQ̄(xₖ - S z) =
  Σ wₖ (xₖ - z)ᵀQ̄(xₖ - z) + ((I - S) z)ᵀ Q̄ ((I - S) z)` (`ric_mean_cost_split`); the mean of
  linearly controlled agents follows the mean dynamics `ż = (A + Ā) z + B v̄ + c`
  (`ric_mean_dynamics`); and the LQ problem for the means with the matrices of (6.36) has value
  `½ x̄₀ᵀΣ(0)x̄₀`, a lower bound for every mean control and attained by `v̄ = -R⁻¹BᵀΣ z`
  (`ric_mean_problem`).
-/

namespace BFY.RiccatiODE

open Set Matrix MeasureTheory intervalIntegral

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- **Backward linear ODEs.** For continuous `M` and `f` on `[0, T]`, `ẏ = M(t) y + f(t)`,
`y(T) = y_T`, has a solution on `[0, T]`. -/
theorem ric_linear_exists_backward {M : ℝ → Matrix ι ι ℝ} {f : ℝ → ι → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hM : ContinuousOn (fun τ => ric_vec (M τ)) (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (yT : ι → ℝ) :
    ∃ y : ℝ → ι → ℝ, y T = yT ∧
      ∀ τ ∈ Icc 0 T, HasDerivWithinAt y (M τ *ᵥ y τ + f τ) (Icc 0 T) τ := by
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0 ⟨le_rfl, hT⟩)
  set K : ℝ := Fintype.card ι * Mb
  have hK : 0 ≤ K := by positivity
  have hcont : ∀ w, ContinuousOn (fun τ => M τ *ᵥ w + f τ) (Icc 0 T) := fun w =>
    (ric_continuousOn_mulVec hM continuousOn_const).add hf
  have hlip : ∀ s ∈ Icc 0 T, LipschitzWith ⟨K, hK⟩ (fun w => M s *ᵥ w + f s) := fun s hs => by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    rw [dist_eq_norm, dist_eq_norm]
    simp only [add_sub_add_right_eq_sub, ← mulVec_sub]
    refine (ric_norm_mulVec_le _ _).trans ?_
    change _ ≤ (Fintype.card ι : ℝ) * Mb * _
    gcongr
    exact hMb _ hs
  exact BFY.FiniteStateMFG.fsm_ode_exists_backward hT hcont hlip yT

omit [Fintype ι] in
/-- Continuity of the transpose (entrywise). -/
theorem ric_continuousOn_transpose {M : ℝ → Matrix ι ι ℝ} {S : Set ℝ}
    (hM : ContinuousOn (fun τ => ric_vec (M τ)) S) :
    ContinuousOn (fun τ => ric_vec (M τ)ᵀ) S :=
  continuousOn_pi.2 fun p => continuousOn_pi.1 hM p.swap

/-- BFY, (6.12)–(6.13), p. 47, and (8.72), p. 84, deterministic part [level (a)]: **the companion
equation for `r`**. Given a solution `P` of the Riccati equation on `[0, T]` and continuous `c`,
`q`, the linear equation `-dr/dt = (A - N P)ᵀ r + P c + q`, `r(T) = q_T`, has a solution on `[0,
T]`. -/
theorem ric_companion_r_exists {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    {T : ℝ} (hT : 0 ≤ T) {P : ℝ → Matrix ι ι ℝ} (hP : ric_IsSol A A (B * R⁻¹ * Bᵀ) Q 0 T P)
    {c q : ℝ → ι → ℝ} (hc : ContinuousOn c (Icc 0 T)) (hq : ContinuousOn q (Icc 0 T))
    (qT : ι → ℝ) :
    ∃ r : ℝ → ι → ℝ, r T = qT ∧ ∀ τ ∈ Icc 0 T, HasDerivWithinAt r
      (-((A - B * R⁻¹ * Bᵀ * P τ)ᵀ *ᵥ r τ + P τ *ᵥ c τ + q τ)) (Icc 0 T) τ := by
  have hM : ContinuousOn (fun τ => ric_vec (-(A - B * R⁻¹ * Bᵀ * P τ)ᵀ)) (Icc 0 T) := by
    simp only [ric_vec_neg]
    refine (ric_continuousOn_transpose (M := fun τ => A - B * R⁻¹ * Bᵀ * P τ) ?_).neg
    simp only [ric_vec_sub]
    exact continuousOn_const.sub (ric_continuousOn_const_mul _ hP.continuousOn)
  have hf : ContinuousOn (fun τ => -(P τ *ᵥ c τ + q τ)) (Icc 0 T) :=
    ((ric_continuousOn_mulVec hP.continuousOn hc).add hq).neg
  obtain ⟨r, hrT, hr⟩ := ric_linear_exists_backward hT hM hf qT
  refine ⟨r, hrT, fun τ hτ => (hr τ hτ).congr_deriv ?_⟩
  rw [neg_mulVec]
  abel

omit [Fintype ι] in
/-- BFY, (6.14), p. 47, and (8.73), p. 84, deterministic part [level (a)]: **the companion equation
for `s`**. For continuous `g` on `[0, T]`, `-ds/dt = g`, `s(T) = k_T` has a solution on `[0, T]`. -/
theorem ric_companion_s_exists {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T))
    (kT : ℝ) :
    ∃ s : ℝ → ℝ, s T = kT ∧ ∀ τ ∈ Icc 0 T, HasDerivWithinAt s (-g τ) (Icc 0 T) τ := by
  obtain ⟨y, hyT, hy⟩ := ric_linear_exists_backward (ι := Unit) (M := fun _ => 0)
    (f := fun τ _ => -g τ) hT continuousOn_const (continuousOn_pi.2 fun _ => hg.neg) fun _ => kT
  refine ⟨fun τ => y τ (), congrFun hyT (), fun τ hτ => ?_⟩
  have h := hasDerivWithinAt_pi.1 (hy τ hτ) ()
  simpa using h

/-- **All hypotheses of the verification theorem are satisfiable.** For `Q, Q_T ⪰ 0`, `R ≻ 0`
and continuous `c`, `q`, `k`, there are `P`, `r`, `s` on `[0, T]` solving the Riccati and
companion equations with the terminal data `Q_T`, `q_T`, `k_T`. -/
theorem ric_lq_solution {A Q QT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Q.PosSemidef) (hQT : QT.PosSemidef) (hR : R.PosDef) {T : ℝ} (hT : 0 ≤ T)
    {c q : ℝ → ι → ℝ} {k : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 T))
    (hq : ContinuousOn q (Icc 0 T)) (hk : ContinuousOn k (Icc 0 T)) (qT : ι → ℝ) (kT : ℝ) :
    ∃ P : ℝ → Matrix ι ι ℝ, ∃ r : ℝ → ι → ℝ, ∃ s : ℝ → ℝ,
      P T = QT ∧ ric_IsSol A A (B * R⁻¹ * Bᵀ) Q 0 T P ∧ r T = qT ∧
      (∀ τ ∈ Icc 0 T, HasDerivWithinAt r
        (-((A - B * R⁻¹ * Bᵀ * P τ)ᵀ *ᵥ r τ + P τ *ᵥ c τ + q τ)) (Icc 0 T) τ) ∧ s T = kT ∧
      ∀ τ ∈ Icc 0 T, HasDerivWithinAt s
        (-(r τ ⬝ᵥ c τ - (1 / 2 : ℝ) * (r τ ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ r τ)) + k τ)) (Icc 0 T) τ := by
  obtain ⟨P, hPT, hP⟩ := ric_global_exists (A := A) (B := B) hQ hQT hR hT
  obtain ⟨r, hrT, hr⟩ := ric_companion_r_exists hT hP hc hq qT
  have hrc : ContinuousOn r (Icc 0 T) := fun τ hτ => (hr τ hτ).continuousWithinAt
  have hg : ContinuousOn (fun τ => r τ ⬝ᵥ c τ - (1 / 2 : ℝ) * (r τ ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ r τ))
      + k τ) (Icc 0 T) :=
    ((ric_continuousOn_dot hrc hc).sub (continuousOn_const.mul
      (ric_continuousOn_dot hrc (ric_continuousOn_const_mulVec _ hrc)))).add hk
  obtain ⟨s, hsT, hs⟩ := ric_companion_s_exists hT hg kT
  exact ⟨P, r, s, hPT, hP, hrT, hr, hsT, hs⟩

omit [Fintype κ] [DecidableEq κ] in
/-- BFY, (6.20)–(6.22), p. 48, and (6.36), p. 51 [level (a)]: **Riccati reduction of a linear
forward–backward system**. If `Σ` solves `dΣ/dt + Σ A₁ + A₂ᵀ Σ - Σ N Σ + Q' = 0` on `[s, T]` and
`dX̄/dt = (A₁ - N Σ) X̄`, then `Ȳ = Σ X̄` satisfies `dX̄/dt = A₁ X̄ - N Ȳ` and
`-dȲ/dt = A₂ᵀ Ȳ + Q' X̄`. -/
theorem ric_reduction {A₁ A₂ N Q' : Matrix ι ι ℝ} {s T : ℝ} {Sig : ℝ → Matrix ι ι ℝ}
    (hSig : ric_IsSol A₁ A₂ N Q' s T Sig) {X : ℝ → ι → ℝ}
    (hX : ∀ τ ∈ Icc s T, HasDerivWithinAt X ((A₁ - N * Sig τ) *ᵥ X τ) (Icc s T) τ) :
    ∀ τ ∈ Icc s T,
      HasDerivWithinAt X (A₁ *ᵥ X τ - N *ᵥ (Sig τ *ᵥ X τ)) (Icc s T) τ ∧
      HasDerivWithinAt (fun t => Sig t *ᵥ X t) (-(A₂ᵀ *ᵥ (Sig τ *ᵥ X τ) + Q' *ᵥ X τ))
        (Icc s T) τ := by
  intro τ hτ
  refine ⟨(hX τ hτ).congr_deriv (by rw [sub_mulVec, mulVec_mulVec]), ?_⟩
  refine (ric_hasDerivWithinAt_mulVec (hSig τ hτ) (hX τ hτ)).congr_deriv ?_
  have key : ric_field A₁ A₂ N Q' (Sig τ) + Sig τ * (A₁ - N * Sig τ) = -(A₂ᵀ * Sig τ + Q') := by
    unfold ric_field
    noncomm_ring
  rw [mulVec_mulVec, ← add_mulVec, key, neg_mulVec, add_mulVec, mulVec_mulVec]

omit [Fintype κ] [DecidableEq κ] in
/-- **The reduced forward–backward system has a solution** whenever the Riccati equation has
one on `[0, T]`: for every `x̄₀` there are `X̄`, `Ȳ = Σ X̄` with `X̄(0) = x̄₀`,
`dX̄/dt = A₁ X̄ - N Ȳ`, `-dȲ/dt = A₂ᵀ Ȳ + Q' X̄`, `Ȳ(T) = Σ(T) X̄(T)`. -/
theorem ric_reduction_exists {A₁ A₂ N Q' : Matrix ι ι ℝ} {T : ℝ} (hT : 0 ≤ T)
    {Sig : ℝ → Matrix ι ι ℝ} (hSig : ric_IsSol A₁ A₂ N Q' 0 T Sig) (x₀ : ι → ℝ) :
    ∃ X Y : ℝ → ι → ℝ, X 0 = x₀ ∧ Y T = Sig T *ᵥ X T ∧ ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt X (A₁ *ᵥ X τ - N *ᵥ Y τ) (Icc 0 T) τ ∧
      HasDerivWithinAt Y (-(A₂ᵀ *ᵥ Y τ + Q' *ᵥ X τ)) (Icc 0 T) τ := by
  have hM : ContinuousOn (fun τ => ric_vec (A₁ - N * Sig τ)) (Icc 0 T) := by
    simp only [ric_vec_sub]
    exact continuousOn_const.sub (ric_continuousOn_const_mul _ hSig.continuousOn)
  obtain ⟨X, hX0, hX⟩ := ric_linear_exists (f := fun _ => 0) hT hM continuousOn_const x₀
  have hX' : ∀ τ ∈ Icc 0 T, HasDerivWithinAt X ((A₁ - N * Sig τ) *ᵥ X τ) (Icc 0 T) τ :=
    fun τ hτ => by simpa using hX τ hτ
  exact ⟨X, fun t => Sig t *ᵥ X t, hX0, rfl, fun τ hτ => ric_reduction hSig hX' τ hτ⟩

/-- BFY, (6.34)–(6.36), pp. 50–51 [level (a)]: under (6.35) and `R ≻ 0` the mean system of the
mean field type control problem, `dX̄/dt = (A + Ā) X̄ - B R⁻¹ Bᵀ Ȳ`, `X̄(0) = x̄₀`,
`-dȲ/dt = (A + Ā)ᵀ Ȳ + (Q + (I - S)ᵀQ̄(I - S)) X̄`, `Ȳ(T) = (Q_T + (I - S_T)ᵀQ̄_T(I - S_T)) X̄(T)`,
always has a solution, with `Ȳ = Σ X̄`. -/
theorem ric_mftc_mean_system_exists [DecidableEq ι] {A Abar Q Qbar S QT QbarT ST : Matrix ι ι ℝ}
    {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (h635 : (Q + (1 - S)ᵀ * Qbar * (1 - S)).PosSemidef)
    (h635T : (QT + (1 - ST)ᵀ * QbarT * (1 - ST)).PosSemidef) (hR : R.PosDef) {T : ℝ}
    (hT : 0 ≤ T) (x₀ : ι → ℝ) :
    ∃ Sig : ℝ → Matrix ι ι ℝ, ∃ X Y : ℝ → ι → ℝ, X 0 = x₀ ∧
      Y T = (QT + (1 - ST)ᵀ * QbarT * (1 - ST)) *ᵥ X T ∧ (∀ t, Y t = Sig t *ᵥ X t) ∧
      ∀ τ ∈ Icc 0 T,
        HasDerivWithinAt X ((A + Abar) *ᵥ X τ - (B * R⁻¹ * Bᵀ) *ᵥ Y τ) (Icc 0 T) τ ∧
        HasDerivWithinAt Y (-((A + Abar)ᵀ *ᵥ Y τ + (Q + (1 - S)ᵀ * Qbar * (1 - S)) *ᵥ X τ))
          (Icc 0 T) τ := by
  obtain ⟨Sig, hSigT, hSig, -, -⟩ := ric_eq_6_36 (A := A) (Abar := Abar) (B := B) h635 h635T hR hT
  have hM : ContinuousOn (fun τ => ric_vec ((A + Abar) - B * R⁻¹ * Bᵀ * Sig τ)) (Icc 0 T) := by
    simp only [ric_vec_sub]
    exact continuousOn_const.sub (ric_continuousOn_const_mul _ hSig.continuousOn)
  obtain ⟨X, hX0, hX⟩ := ric_linear_exists (f := fun _ => 0) hT hM continuousOn_const x₀
  have hX' : ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt X (((A + Abar) - B * R⁻¹ * Bᵀ * Sig τ) *ᵥ X τ) (Icc 0 T) τ :=
    fun τ hτ => by simpa using hX τ hτ
  refine ⟨Sig, X, fun t => Sig t *ᵥ X t, hX0, by simp only [hSigT], fun _ => rfl,
    fun τ hτ => ric_reduction hSig hX' τ hτ⟩

/-- BFY, §6.3, (6.25)–(6.36), pp. 49–51 [level (a)]: **the cost of means**. For a finite population
with weights `w` summing to one and mean `z = Σ wₖ xₖ`, the mean-tracking cost splits into the cost
of the deviations and the cost of the mean: `Σ wₖ (xₖ - S z)ᵀQ̄(xₖ - S z) = Σ wₖ (xₖ - z)ᵀQ̄(xₖ - z)
+ ((I-S)z)ᵀQ̄((I-S)z)` (written with `z - S z`). -/
theorem ric_mean_cost_split {Ω : Type*} [Fintype Ω] {Qbar S : Matrix ι ι ℝ} (hQ : Qbarᵀ = Qbar)
    (w : Ω → ℝ) (hw : ∑ k, w k = 1) (x : Ω → ι → ℝ) :
    ∑ k, w k * ((x k - S *ᵥ (∑ l, w l • x l)) ⬝ᵥ (Qbar *ᵥ (x k - S *ᵥ (∑ l, w l • x l)))) =
      ∑ k, w k * ((x k - ∑ l, w l • x l) ⬝ᵥ (Qbar *ᵥ (x k - ∑ l, w l • x l))) +
        ((∑ l, w l • x l) - S *ᵥ (∑ l, w l • x l)) ⬝ᵥ
          (Qbar *ᵥ ((∑ l, w l • x l) - S *ᵥ (∑ l, w l • x l))) := by
  set z := ∑ l, w l • x l with hz
  set e := z - S *ᵥ z with he
  have hsplit : ∀ k, x k - S *ᵥ z = (x k - z) + e := fun k => by rw [he]; abel
  have hcross : ∑ k, w k * ((x k - z) ⬝ᵥ (Qbar *ᵥ e)) = 0 := by
    have h1 : ∑ k, w k * ((x k - z) ⬝ᵥ (Qbar *ᵥ e)) = (∑ k, w k • (x k - z)) ⬝ᵥ (Qbar *ᵥ e) := by
      rw [sum_dotProduct]
      simp only [smul_dotProduct, smul_eq_mul]
    have h2 : ∑ k, w k • (x k - z) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul, ← hz,
        sub_self]
    rw [h1, h2, zero_dotProduct]
  have hexp : ∀ k, ((x k - z) + e) ⬝ᵥ (Qbar *ᵥ ((x k - z) + e)) =
      (x k - z) ⬝ᵥ (Qbar *ᵥ (x k - z)) + 2 * ((x k - z) ⬝ᵥ (Qbar *ᵥ e)) + e ⬝ᵥ (Qbar *ᵥ e) :=
    fun k => by
      rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        ric_dot_mulVec_symm hQ e (x k - z), dotProduct_comm (Qbar *ᵥ e)]
      ring
  simp only [hsplit, hexp, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hw, one_mul]
  have h3 : ∑ k, w k * (2 * ((x k - z) ⬝ᵥ (Qbar *ᵥ e))) = 0 := by
    have h4 : ∑ k, w k * (2 * ((x k - z) ⬝ᵥ (Qbar *ᵥ e))) =
        2 * ∑ k, w k * ((x k - z) ⬝ᵥ (Qbar *ᵥ e)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h4, hcross, mul_zero]
  rw [h3, add_zero]

omit [DecidableEq κ] in
/-- BFY, (6.7), p. 46, for a finite population [level (a)]: **the mean follows the mean
dynamics.** If each agent `k` of a finite population with
weights summing to one follows `ẏₖ = A yₖ + Ā z + B vₖ + c` with `z = Σ wₗ yₗ` the mean, then
`ż = (A + Ā) z + B v̄ + c`, `v̄ = Σ wₗ vₗ`. -/
theorem ric_mean_dynamics {Ω : Type*} [Fintype Ω] {A Abar : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (w : Ω → ℝ) (hw : ∑ k, w k = 1) {y : Ω → ℝ → ι → ℝ} {v : Ω → ℝ → κ → ℝ} {c : ℝ → ι → ℝ}
    {S : Set ℝ} {t : ℝ}
    (hy : ∀ k, HasDerivWithinAt (y k) (A *ᵥ y k t + Abar *ᵥ (∑ l, w l • y l t) + B *ᵥ v k t
      + c t) S t) :
    HasDerivWithinAt (fun τ => ∑ l, w l • y l τ)
      ((A + Abar) *ᵥ (∑ l, w l • y l t) + B *ᵥ (∑ l, w l • v l t) + c t) S t := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ => (hy k).const_smul (w k)
  refine h.congr_deriv ?_
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul, add_mulVec,
    mulVec_sum, mulVec_smul]

/-- BFY, §6.3, (6.34)–(6.36), pp. 50–51 [level (a)]: **the LQ problem of the means** (through the
cost of means `ric_mean_cost_split`). Under (6.35) and `R ≻ 0`, let `Σ` solve (6.36). For the mean
dynamics `ż = (A + Ā) z + B v̄`, `z(0) = x̄₀`, and the cost of means with `Q + (I - S)ᵀQ̄(I - S)`,
`Q_T + (I - S_T)ᵀQ̄_T(I - S_T)`, every continuous mean control costs at least `½ x̄₀ᵀΣ(0)x̄₀`, and
the feedback `v̄ = -R⁻¹BᵀΣ z` attains it. -/
theorem ric_mean_problem [DecidableEq ι] {A Abar Q Qbar S QT QbarT ST : Matrix ι ι ℝ}
    {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (h635 : (Q + (1 - S)ᵀ * Qbar * (1 - S)).PosSemidef)
    (h635T : (QT + (1 - ST)ᵀ * QbarT * (1 - ST)).PosSemidef) (hR : R.PosDef) {T : ℝ}
    (hT : 0 ≤ T) (x₀ : ι → ℝ) :
    ∃ Sig : ℝ → Matrix ι ι ℝ, Sig T = QT + (1 - ST)ᵀ * QbarT * (1 - ST) ∧
      ric_IsSol (A + Abar) (A + Abar) (B * R⁻¹ * Bᵀ) (Q + (1 - S)ᵀ * Qbar * (1 - S)) 0 T Sig ∧
      (∀ (z : ℝ → ι → ℝ) (vbar : ℝ → κ → ℝ), z 0 = x₀ →
        (∀ τ ∈ Icc 0 T, HasDerivWithinAt z
          ((A + Abar) *ᵥ z τ + B *ᵥ vbar τ + (fun _ => (0 : ι → ℝ)) τ) (Icc 0 T) τ) →
        ContinuousOn vbar (Icc 0 T) →
        (1 / 2 : ℝ) * (x₀ ⬝ᵥ (Sig 0 *ᵥ x₀)) ≤
          ric_cost (Q + (1 - S)ᵀ * Qbar * (1 - S)) R (QT + (1 - ST)ᵀ * QbarT * (1 - ST))
            (fun _ => 0) (fun _ => 0) 0 0 0 T z vbar) ∧
      ∃ (z : ℝ → ι → ℝ) (vbar : ℝ → κ → ℝ), z 0 = x₀ ∧
        (∀ τ ∈ Icc 0 T, HasDerivWithinAt z
          ((A + Abar) *ᵥ z τ + B *ᵥ vbar τ + (fun _ => (0 : ι → ℝ)) τ) (Icc 0 T) τ) ∧
        ContinuousOn vbar (Icc 0 T) ∧
        ric_cost (Q + (1 - S)ᵀ * Qbar * (1 - S)) R (QT + (1 - ST)ᵀ * QbarT * (1 - ST))
          (fun _ => 0) (fun _ => 0) 0 0 0 T z vbar = (1 / 2 : ℝ) * (x₀ ⬝ᵥ (Sig 0 *ᵥ x₀)) := by
  obtain ⟨Sig, hSigT, hSig, -, -⟩ := ric_eq_6_36 (A := A) (Abar := Abar) (B := B) h635 h635T hR hT
  have hQs := ric_transpose_of_isHermitian h635.isHermitian
  have hQTs := ric_transpose_of_isHermitian h635T.isHermitian
  have hRs := ric_transpose_of_isHermitian hR.isHermitian
  obtain ⟨hr, hs⟩ := ric_companion_zero (A := A + Abar) (B := B) (R := R) (P := Sig) (t₀ := 0)
    (T := T)
  refine ⟨Sig, hSigT, hSig, fun z vbar hz0 hz hv => ?_, ?_⟩
  · have h := ric_value_le_cost hQs hQTs hR hT hSig hSigT hr rfl hs rfl hz hv continuousOn_const
      continuousOn_const
    rw [hz0] at h
    simpa only [dotProduct_zero, add_zero] using h
  · obtain ⟨z, vbar, hz0, hz, hv, hcost⟩ := ric_value_attained hQs hQTs hRs (ric_isUnit_det hR)
      hT hSig hSigT hr rfl hs rfl continuousOn_const continuousOn_const continuousOn_const x₀
    refine ⟨z, vbar, hz0, hz, hv, ?_⟩
    simpa only [dotProduct_zero, add_zero] using hcost

/-- BFY, (6.32), p. 50 [level (a)], corrected: with the drift coefficient of `EX` taken as
`-(Q̄S + SᵀQ̄(I - S))` (the book prints `-(Q̄S - SᵀQ̄(I - S))`), taking expectations gives the
coefficient `Q + (I - S)ᵀQ̄(I - S)` of (6.34)–(6.36): `Q + Q̄ - (Q̄S + SᵀQ̄(I - S)) =
Q + (I - S)ᵀQ̄(I - S)`. The printed sign is refuted by `ric_eq_6_32_printed`. -/
theorem ric_eq_6_32_coeff [DecidableEq ι] (Q Qbar S : Matrix ι ι ℝ) :
    Q + Qbar - (Qbar * S + Sᵀ * Qbar * (1 - S)) = Q + (1 - S)ᵀ * Qbar * (1 - S) := by
  rw [transpose_sub, transpose_one]
  noncomm_ring

end BFY.RiccatiODE
