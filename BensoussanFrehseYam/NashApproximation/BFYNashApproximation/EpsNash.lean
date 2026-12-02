/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYNashApproximation.Rate
import Mathlib.Probability.Independence.Basic

/-!
# The approximate Nash equilibrium (5.27)–(5.41) in discrete time

Bensoussan, Frehse and Yam (2013), Sections 5.4–5.5, pp. 36–43, at level (a) in a discrete-time
setting (departure: the diffusions (5.27), (5.29), (5.33), (5.35), (5.37)–(5.39) on `ℝⁿ` are
replaced by recursions `x_{t+1} = F(x_t, aggregate, control, noise)` on a normed space `E`, with
periods `t = 0, …, T`).

**Model** (`na_DTModel`). Each player `j` owns a random block `Wʲ` (initial state and noise); the
blocks are independent. A policy `c` (from an admissible class `adm`) gives the transition
`step c t w x a` and the running cost `cost c t w x a`, where `w` is the player's own block, `x`
the state and `a` the **aggregate** `(N − 1)⁻¹ Σ_{j ≠ i} K(xʲ)` of the others (the interaction
`g(x, μ) = φ(∫K dμ)` of p. 39). Open-loop local controls (§5.4) and Lipschitz local feedbacks
(§5.5) are both policies (`na_openLoop_step_lip`, `na_feedback_step_lip`).

* the single agent against a deterministic aggregate path `ā` (5.29)–(5.31): `na_traj`,
  `na_Jsingle`; the `N`-player game (5.27)–(5.28): `na_Ytraj`, `na_agg`, `na_JN`;
* hypotheses `na_DTHyp`: transitions Lipschitz in `(x, a)` uniformly over admissible policies,
  costs Lipschitz and bounded, `K` Lipschitz and bounded by `B`, measurability; a proved instance
  `na_dtHyp_example`;
* the replicas (5.33): player `j`'s trajectory against `ā` under his own policy, driven by his own
  block, is independent across players; their aggregate deviates from `ā` by at most
  `r_N = B/√(N − 1) + 2B/(N − 1)` in mean when all but at most one use `ĉ` and `ā` is consistent
  (`ā_t = E K(x̂_t)`, the mean field equilibrium (2.8)) (`na_agg_replicas_le`);
* the discrete Gronwall step: `E‖yⁱ_t − xⁱ_t‖ ≤ β_t` with `β_{t+1} = (L_x + L_a L_K)β_t + L_a r_N`
  (`na_error_le`) — the estimates of pp. 38–41;
* (5.36) and p. 42: `|J^{N,i} − J| ≤ Γ_N` (`eq_5_36`);
* **the ε-Nash theorem** (`na_epsNash`, `na_epsNash_rate`): if `ĉ` is optimal for the single
  agent against a consistent `ā`, then all using `ĉ` is a `2Γ_N`-Nash equilibrium among admissible
  policies, `Γ_N ≤ C · 3B/√(N − 1)` with `C` independent of `N` and of the deviation.

The bound is uniform over deviations because the deviator enters the others' aggregate only
through `K`, bounded by `B` (the book's sketch does not address uniformity).
-/

namespace BFY.NashApproximation

open MeasureTheory ProbabilityTheory

/-- BFY, (5.27)–(5.31), pp. 37–38 [level (a)]: the data of the discrete-time model: initial state
`x₀(w)`, transition `step c t w x a`, running cost `cost c t w x a`, terminal cost `term x a`, and
the interaction kernel `K` (the aggregate is `(N − 1)⁻¹ Σ_{j ≠ i} K(xʲ)`). -/
structure na_DTModel (W E Pol : Type*) where
  /-- initial state as a function of the player's block -/
  x0 : W → E
  /-- transition -/
  step : Pol → ℕ → W → E → ℝ → E
  /-- running cost -/
  cost : Pol → ℕ → W → E → ℝ → ℝ
  /-- terminal cost -/
  term : E → ℝ → ℝ
  /-- interaction kernel -/
  K : E → ℝ

/-- BFY, (5.29)–(5.30), p. 37 [level (a)]: the single agent's trajectory under policy `c`
against the deterministic aggregate path `ā`. -/
def na_traj {W E Pol : Type*} (M : na_DTModel W E Pol) (c : Pol) (abar : ℕ → ℝ) (w : W) :
    ℕ → E
  | 0 => M.x0 w
  | t + 1 => M.step c t w (na_traj M c abar w t) (abar t)

/-- BFY, (5.27), p. 37 [level (a)]: the aggregate of the others, `(N − 1)⁻¹ Σ_{j ≠ i} K(yʲ)`. -/
noncomputable def na_agg {W E Pol : Type*} (M : na_DTModel W E Pol) {N : ℕ} (y : Fin N → E)
    (i : Fin N) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, M.K (y j)

/-- BFY, (5.27), (5.35), (5.38)–(5.39), pp. 37–40 [level (a)]: the `N`-player trajectories under
the policy profile `prof`, given the players' blocks `w`. -/
noncomputable def na_Ytraj {W E Pol : Type*} (M : na_DTModel W E Pol) {N : ℕ}
    (prof : Fin N → Pol) (w : Fin N → W) : ℕ → Fin N → E
  | 0 => fun i => M.x0 (w i)
  | t + 1 => fun i => M.step (prof i) t (w i) (na_Ytraj M prof w t i)
      (na_agg M (na_Ytraj M prof w t) i)

/-- BFY, (5.31), p. 38 [level (a)]: the single agent's realised cost against `ā`. -/
noncomputable def na_Jsingle {W E Pol : Type*} (M : na_DTModel W E Pol) (c : Pol)
    (abar : ℕ → ℝ) (T : ℕ) (w : W) : ℝ :=
  ∑ t ∈ Finset.range T, M.cost c t w (na_traj M c abar w t) (abar t) +
    M.term (na_traj M c abar w T) (abar T)

/-- BFY, (5.28), p. 37 [level (a)]: player `i`'s realised cost in the `N`-player game. -/
noncomputable def na_JN {W E Pol : Type*} (M : na_DTModel W E Pol) {N : ℕ} (prof : Fin N → Pol)
    (T : ℕ) (i : Fin N) (w : Fin N → W) : ℝ :=
  ∑ t ∈ Finset.range T, M.cost (prof i) t (w i) (na_Ytraj M prof w t i)
      (na_agg M (na_Ytraj M prof w t) i) +
    M.term (na_Ytraj M prof w T i) (na_agg M (na_Ytraj M prof w T) i)

/-- BFY, pp. 39–41 [level (a)]: the error bound `β_0 = 0`,
`β_{t+1} = (L_x + L_a L_K) β_t + L_a r` (discrete Gronwall). -/
def na_beta (Lx La LK r : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (Lx + La * LK) * na_beta Lx La LK r t + La * r

/-- BFY, (5.36), p. 40 [level (a)]: the cost error
`Γ = Σ_{t<T} L_f((1 + L_K)β_t + r) + L_h((1 + L_K)β_T + r)`. -/
def na_Gamma (Lx La Lf Lh LK r : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, Lf * ((1 + LK) * na_beta Lx La LK r t + r) +
    Lh * ((1 + LK) * na_beta Lx La LK r T + r)

/-- BFY, p. 39 [level (a)]: the fluctuation size `r_N = B/√(N − 1) + 2B/(N − 1)`. -/
noncomputable def na_rN (B : ℝ) (N : ℕ) : ℝ := B / √((N : ℝ) - 1) + 2 * B / ((N : ℝ) - 1)

variable {W E Pol : Type*} [MeasurableSpace W] [NormedAddCommGroup E] [MeasurableSpace E]

/-- BFY, §5.4, pp. 37–41 [level (a)]: **the standing hypotheses** for the policies in `adm`:
transitions `L_x`-Lipschitz in the state and `L_a`-Lipschitz in the aggregate; running and terminal
costs Lipschitz (`L_f`, `L_h`) and bounded by `Mc`; `K` `L_K`-Lipschitz and bounded by `B`;
measurability. -/
structure na_DTHyp (M : na_DTModel W E Pol) (adm : Set Pol) (Lx La Lf Lh LK B Mc : ℝ) : Prop where
  Lx_nonneg : 0 ≤ Lx
  La_nonneg : 0 ≤ La
  Lf_nonneg : 0 ≤ Lf
  Lh_nonneg : 0 ≤ Lh
  LK_nonneg : 0 ≤ LK
  B_nonneg : 0 ≤ B
  step_lip : ∀ c ∈ adm, ∀ t w x x' a a',
    ‖M.step c t w x a - M.step c t w x' a'‖ ≤ Lx * ‖x - x'‖ + La * |a - a'|
  cost_lip : ∀ c ∈ adm, ∀ t w x x' a a',
    |M.cost c t w x a - M.cost c t w x' a'| ≤ Lf * (‖x - x'‖ + |a - a'|)
  term_lip : ∀ x x' a a', |M.term x a - M.term x' a'| ≤ Lh * (‖x - x'‖ + |a - a'|)
  K_lip : ∀ x x', |M.K x - M.K x'| ≤ LK * ‖x - x'‖
  K_bdd : ∀ x, |M.K x| ≤ B
  cost_bdd : ∀ c ∈ adm, ∀ t w x a, |M.cost c t w x a| ≤ Mc
  term_bdd : ∀ x a, |M.term x a| ≤ Mc
  x0_meas : Measurable M.x0
  step_meas : ∀ c ∈ adm, ∀ t, Measurable fun p : W × E × ℝ => M.step c t p.1 p.2.1 p.2.2
  cost_meas : ∀ c ∈ adm, ∀ t, Measurable fun p : W × E × ℝ => M.cost c t p.1 p.2.1 p.2.2
  term_meas : Measurable fun p : E × ℝ => M.term p.1 p.2
  K_meas : Measurable M.K

omit [MeasurableSpace W] [MeasurableSpace E] in
/-- BFY, §5.4, p. 37 [level (a)]: **open-loop local controls are policies.** If
`F(x, a, v, ξ)` is `L_x`-Lipschitz in `x` and `L_a`-Lipschitz in `a` uniformly in the control `v`
and the noise `ξ`, then the policy "play `v_t(w)`" has an `(L_x, L_a)`-Lipschitz transition. -/
theorem na_openLoop_step_lip {V Ξ : Type*} (F : E → ℝ → V → Ξ → E) (Lx La : ℝ)
    (hF : ∀ x x' a a' v ξ, ‖F x a v ξ - F x' a' v ξ‖ ≤ Lx * ‖x - x'‖ + La * |a - a'|)
    (v : ℕ → W → V) (ξ : ℕ → W → Ξ) (t : ℕ) (w : W) (x x' : E) (a a' : ℝ) :
    ‖F x a (v t w) (ξ t w) - F x' a' (v t w) (ξ t w)‖ ≤ Lx * ‖x - x'‖ + La * |a - a'| :=
  hF x x' a a' _ _

omit [MeasurableSpace W] [MeasurableSpace E] in
/-- BFY, §5.5, pp. 42–43 [level (a)]: **Lipschitz local feedbacks are policies.** If
`F(x, a, v, ξ)` is Lipschitz in `(x, a, v)` with constants `(L_x, L_a, L_v)` and the feedback
`φ_t` is `L_φ`-Lipschitz, then the closed-loop transition `x ↦ F(x, a, φ_t(x), ξ)` is
`(L_x + L_v L_φ, L_a)`-Lipschitz ("`|v̂ⁱ(ŷⁱ) − v̂ⁱ(x̂ⁱ)|` is estimated by `|ŷⁱ − x̂ⁱ|`"). -/
theorem na_feedback_step_lip {V Ξ : Type*} [SeminormedAddCommGroup V] (F : E → ℝ → V → Ξ → E)
    (Lx La Lv Lφ : ℝ) (hLv : 0 ≤ Lv)
    (hF : ∀ x x' a a' v v' ξ,
      ‖F x a v ξ - F x' a' v' ξ‖ ≤ Lx * ‖x - x'‖ + La * |a - a'| + Lv * ‖v - v'‖)
    (φ : ℕ → E → V) (hφ : ∀ t x x', ‖φ t x - φ t x'‖ ≤ Lφ * ‖x - x'‖) (ξ : ℕ → W → Ξ) (t : ℕ)
    (w : W) (x x' : E) (a a' : ℝ) :
    ‖F x a (φ t x) (ξ t w) - F x' a' (φ t x') (ξ t w)‖ ≤
      (Lx + Lv * Lφ) * ‖x - x'‖ + La * |a - a'| := by
  have h1 := hF x x' a a' (φ t x) (φ t x') (ξ t w)
  have h2 := mul_le_mul_of_nonneg_left (hφ t x x') hLv
  nlinarith

omit [MeasurableSpace W] [MeasurableSpace E] in
/-- BFY, p. 39 [level (a)]: the aggregate is Lipschitz in the others' states:
`|agg(y) − agg(y')| ≤ L_K (N − 1)⁻¹ Σ_{j ≠ i} ‖yʲ − y'ʲ‖`. -/
theorem na_agg_sub_le (M : na_DTModel W E Pol) {N : ℕ} (hN : 2 ≤ N) (LK : ℝ)
    (hK : ∀ x x', |M.K x - M.K x'| ≤ LK * ‖x - x'‖) (y y' : Fin N → E) (i : Fin N) :
    |na_agg M y i - na_agg M y' i| ≤
      LK * (((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, ‖y j - y' j‖) := by
  have hN1 : (0 : ℝ) ≤ ((N : ℝ) - 1)⁻¹ := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact inv_nonneg.2 (by linarith)
  rw [na_agg, na_agg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hN1,
    mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hN1
  exact Finset.sum_le_sum fun j _ => hK _ _

omit [MeasurableSpace W] [NormedAddCommGroup E] [MeasurableSpace E] in
/-- BFY, p. 39 [level (a)]: the aggregate is bounded by `B`. -/
theorem na_agg_abs_le (M : na_DTModel W E Pol) {N : ℕ} (hN : 2 ≤ N) (B : ℝ)
    (hK : ∀ x, |M.K x| ≤ B) (y : Fin N → E) (i : Fin N) : |na_agg M y i| ≤ B := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hc : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  rw [na_agg, abs_mul, abs_of_pos (inv_pos.2 hN1)]
  calc ((N : ℝ) - 1)⁻¹ * |∑ j ∈ Finset.univ.erase i, M.K (y j)|
      ≤ ((N : ℝ) - 1)⁻¹ * ∑ _j ∈ Finset.univ.erase i, B :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => hK _)) (inv_nonneg.2 hN1.le)
    _ = B := by
        rw [Finset.sum_const, nsmul_eq_mul, hc, ← mul_assoc, inv_mul_cancel₀ hN1.ne', one_mul]

/-- BFY, pp. 38–41 [level (a)]: **the pathwise error recursion.** With `zʲ` player `j`'s
trajectory against `ā` under his own policy (5.33), (5.37), and `eʲ_t = ‖yʲ_t − zʲ_t‖`:
`eⁱ_{t+1} ≤ L_x eⁱ_t + L_a (L_K (N − 1)⁻¹ Σ_{j ≠ i} eʲ_t + |agg(z_t) − ā_t|)`. -/
theorem na_error_step (M : na_DTModel W E Pol) (adm : Set Pol) {Lx La Lf Lh LK B Mc : ℝ}
    (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ} (hN : 2 ≤ N) (prof : Fin N → Pol)
    (hprof : ∀ j, prof j ∈ adm) (abar : ℕ → ℝ) (w : Fin N → W) (t : ℕ) (i : Fin N) :
    ‖na_Ytraj M prof w (t + 1) i - na_traj M (prof i) abar (w i) (t + 1)‖ ≤
      Lx * ‖na_Ytraj M prof w t i - na_traj M (prof i) abar (w i) t‖ +
        La * (LK * (((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i,
          ‖na_Ytraj M prof w t j - na_traj M (prof j) abar (w j) t‖) +
          |na_agg M (fun j => na_traj M (prof j) abar (w j) t) i - abar t|) := by
  have h1 := H.step_lip (prof i) (hprof i) t (w i) (na_Ytraj M prof w t i)
    (na_traj M (prof i) abar (w i) t) (na_agg M (na_Ytraj M prof w t) i) (abar t)
  have h2 := na_agg_sub_le M hN LK H.K_lip (na_Ytraj M prof w t)
    (fun j => na_traj M (prof j) abar (w j) t) i
  have h3 := abs_sub_le (na_agg M (na_Ytraj M prof w t) i)
    (na_agg M (fun j => na_traj M (prof j) abar (w j) t) i) (abar t)
  calc ‖na_Ytraj M prof w (t + 1) i - na_traj M (prof i) abar (w i) (t + 1)‖
      ≤ Lx * ‖na_Ytraj M prof w t i - na_traj M (prof i) abar (w i) t‖ +
          La * |na_agg M (na_Ytraj M prof w t) i - abar t| := h1
    _ ≤ _ := by
        gcongr
        · exact H.La_nonneg
        · exact h3.trans (add_le_add h2 le_rfl)

variable [BorelSpace E] [SecondCountableTopology E]

omit [BorelSpace E] [SecondCountableTopology E] in
/-- BFY, (5.33), p. 38 [level (a)]: the single agent's trajectory is a measurable function of
his block. -/
theorem na_traj_measurable (M : na_DTModel W E Pol) (adm : Set Pol) {Lx La Lf Lh LK B Mc : ℝ}
    (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {c : Pol} (hc : c ∈ adm) (abar : ℕ → ℝ) (t : ℕ) :
    Measurable fun w => na_traj M c abar w t := by
  induction t with
  | zero => exact H.x0_meas
  | succ t ih =>
    exact (H.step_meas c hc t).comp (measurable_id.prodMk (ih.prodMk measurable_const))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [BorelSpace E] [SecondCountableTopology E] in
/-- BFY, (5.27), p. 37 [level (a)]: the `N`-player states are measurable. -/
theorem na_Ytraj_measurable (M : na_DTModel W E Pol) (adm : Set Pol) {Lx La Lf Lh LK B Mc : ℝ}
    (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ} (prof : Fin N → Pol)
    (hprof : ∀ j, prof j ∈ adm) (Wf : Fin N → Ω → W) (hW : ∀ j, Measurable (Wf j)) (t : ℕ) :
    ∀ i, Measurable fun ω => na_Ytraj M prof (fun j => Wf j ω) t i := by
  induction t with
  | zero => exact fun i => H.x0_meas.comp (hW i)
  | succ t ih =>
    intro i
    have hagg : Measurable fun ω => na_agg M (na_Ytraj M prof (fun j => Wf j ω) t) i :=
      (Finset.measurable_sum _ fun j _ => H.K_meas.comp (ih j)).const_mul _
    exact (H.step_meas (prof i) (hprof i) t).comp ((hW i).prodMk ((ih i).prodMk hagg))

/-- BFY, pp. 38–41 [level (a)]: the errors `eⁱ_t = ‖yⁱ_t − zⁱ_t‖` are measurable and bounded,
hence integrable. -/
theorem na_error_integrable [IsProbabilityMeasure P] (M : na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ} (hN : 2 ≤ N)
    (prof : Fin N → Pol) (hprof : ∀ j, prof j ∈ adm) (abar : ℕ → ℝ) (Wf : Fin N → Ω → W)
    (hW : ∀ j, Measurable (Wf j)) (t : ℕ) (i : Fin N) :
    Integrable (fun ω => ‖na_Ytraj M prof (fun j => Wf j ω) t i -
      na_traj M (prof i) abar (Wf i ω) t‖) P := by
  have hbd : ∀ t, ∃ C, ∀ ω i, ‖na_Ytraj M prof (fun j => Wf j ω) t i -
      na_traj M (prof i) abar (Wf i ω) t‖ ≤ C := by
    intro t
    induction t with
    | zero => exact ⟨0, fun ω i => by simp [na_Ytraj, na_traj]⟩
    | succ t ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨Lx * C + La * (B + |abar t|), fun ω i => ?_⟩
      have h1 := H.step_lip (prof i) (hprof i) t (Wf i ω)
        (na_Ytraj M prof (fun j => Wf j ω) t i) (na_traj M (prof i) abar (Wf i ω) t)
        (na_agg M (na_Ytraj M prof (fun j => Wf j ω) t) i) (abar t)
      have h2 : |na_agg M (na_Ytraj M prof (fun j => Wf j ω) t) i - abar t| ≤ B + |abar t| :=
        (abs_sub _ _).trans (add_le_add (na_agg_abs_le M hN B H.K_bdd _ i) le_rfl)
      calc _ ≤ _ := h1
        _ ≤ Lx * C + La * (B + |abar t|) := add_le_add
            (mul_le_mul_of_nonneg_left (hC ω i) H.Lx_nonneg)
            (mul_le_mul_of_nonneg_left h2 H.La_nonneg)
  obtain ⟨C, hC⟩ := hbd t
  refine Integrable.of_bound ?_ C (ae_of_all _ fun ω => ?_)
  · exact (((na_Ytraj_measurable M adm H prof hprof Wf hW t i).sub
      ((na_traj_measurable M adm H (hprof i) abar t).comp (hW i))).norm).aestronglyMeasurable
  · rw [norm_norm]
    exact hC ω i

omit [BorelSpace E] [SecondCountableTopology E] in
/-- BFY, p. 39 [level (a)]: **the replicas' aggregate is close to `ā`.** If the blocks are
independent, all policies are admissible, every player other than `i₀` uses `ĉ`, and `ā` is
consistent with `ĉ` (`E K(x̂ʲ_t) = ā_t`, the fixed point (2.8)), then
`E|agg(z_t) − ā_t| ≤ r_N = B/√(N − 1) + 2B/(N − 1)` for every player `i`. -/
theorem na_agg_replicas_le [IsProbabilityMeasure P] (M : na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ} (hN : 2 ≤ N)
    (prof : Fin N → Pol) (hprof : ∀ j, prof j ∈ adm) (chat : Pol) (i₀ : Fin N)
    (hdev : ∀ j, j ≠ i₀ → prof j = chat) (abar : ℕ → ℝ) (Wf : Fin N → Ω → W)
    (hW : ∀ j, Measurable (Wf j)) (hind : iIndepFun Wf P)
    (hcons : ∀ j t, ∫ ω, M.K (na_traj M chat abar (Wf j ω) t) ∂P = abar t) (t : ℕ) (i : Fin N) :
    ∫ ω, |na_agg M (fun j => na_traj M (prof j) abar (Wf j ω) t) i - abar t| ∂P ≤ na_rN B N := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hc : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  set Y : Fin N → Ω → ℝ := fun j ω => M.K (na_traj M (prof j) abar (Wf j ω) t) with hY
  have hgm : ∀ j, Measurable fun w => M.K (na_traj M (prof j) abar w t) := fun j =>
    H.K_meas.comp (na_traj_measurable M adm H (hprof j) abar t)
  have hYm : ∀ j, Measurable (Y j) := fun j => (hgm j).comp (hW j)
  have hYind : iIndepFun Y P := hind.comp (fun j w => M.K (na_traj M (prof j) abar w t)) hgm
  have hfl := na_integral_abs_sum_sub_le (P := P) Y (Finset.univ.erase i) (fun j _ => hYm j) B
    H.B_nonneg (fun j _ ω => H.K_bdd _) (fun j _ k _ hjk => hYind.indepFun hjk)
  rw [hc] at hfl
  -- the means: `ā` except possibly for the deviator
  have hmean : ∀ j, |∫ ω, Y j ω ∂P - abar t| ≤ if j = i₀ then 2 * B else 0 := by
    intro j
    by_cases hj : j = i₀
    · simp only [hj, ite_true]
      have hb1 : |∫ ω, Y i₀ ω ∂P| ≤ B := by
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ ω, |Y i₀ ω| ∂P ≤ ∫ _ : Ω, B ∂P :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
                (ae_of_all _ fun ω => H.K_bdd _)
          _ = B := by simp
      have hb2 : |abar t| ≤ B := by
        rw [← hcons i₀ t]
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ ω, |M.K (na_traj M chat abar (Wf i₀ ω) t)| ∂P ≤ ∫ _ : Ω, B ∂P :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
                (ae_of_all _ fun ω => H.K_bdd _)
          _ = B := by simp
      calc |∫ ω, Y i₀ ω ∂P - abar t| ≤ |∫ ω, Y i₀ ω ∂P| + |abar t| := abs_sub _ _
        _ ≤ 2 * B := by linarith
    · simp only [hj, ite_false, abs_nonpos_iff, sub_eq_zero, hY, hdev j hj]
      exact hcons j t
  have hmsum : |∑ j ∈ Finset.univ.erase i, (∫ ω, Y j ω ∂P - abar t)| ≤ 2 * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hmean j).trans ?_
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · linarith [H.B_nonneg]
  have hpt : ∀ ω, |na_agg M (fun j => na_traj M (prof j) abar (Wf j ω) t) i - abar t| ≤
      ((N : ℝ) - 1)⁻¹ * (|∑ j ∈ Finset.univ.erase i, (Y j ω - ∫ ω', Y j ω' ∂P)| + 2 * B) := by
    intro ω
    have e : na_agg M (fun j => na_traj M (prof j) abar (Wf j ω) t) i - abar t =
        ((N : ℝ) - 1)⁻¹ * (∑ j ∈ Finset.univ.erase i, (Y j ω - ∫ ω', Y j ω' ∂P) +
          ∑ j ∈ Finset.univ.erase i, (∫ ω', Y j ω' ∂P - abar t)) := by
      rw [← Finset.sum_add_distrib]
      simp only [sub_add_sub_cancel]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hN1.ne', one_mul, na_agg]
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hN1)]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl hmsum))
      (inv_nonneg.2 hN1.le)
  have hint : Integrable (fun ω => ((N : ℝ) - 1)⁻¹ *
      (|∑ j ∈ Finset.univ.erase i, (Y j ω - ∫ ω', Y j ω' ∂P)| + 2 * B)) P := by
    refine ((Integrable.abs (integrable_finsetSum _ fun j _ => ?_)).add
      (integrable_const _)).const_mul _
    exact (Integrable.of_bound (hYm j).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact H.K_bdd _)).sub (integrable_const _)
  calc ∫ ω, |na_agg M (fun j => na_traj M (prof j) abar (Wf j ω) t) i - abar t| ∂P
      ≤ ∫ ω, ((N : ℝ) - 1)⁻¹ *
          (|∑ j ∈ Finset.univ.erase i, (Y j ω - ∫ ω', Y j ω' ∂P)| + 2 * B) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hint (ae_of_all _ hpt)
    _ = ((N : ℝ) - 1)⁻¹ * (∫ ω, |∑ j ∈ Finset.univ.erase i, (Y j ω - ∫ ω', Y j ω' ∂P)| ∂P +
          2 * B) := by
        rw [integral_const_mul, integral_add _ (integrable_const _), integral_const,
          probReal_univ, one_smul]
        exact Integrable.abs (integrable_finsetSum _ fun j _ =>
          (Integrable.of_bound (hYm j).aestronglyMeasurable B
            (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact H.K_bdd _)).sub
            (integrable_const _))
    _ ≤ ((N : ℝ) - 1)⁻¹ * (B * √((N : ℝ) - 1) + 2 * B) :=
        mul_le_mul_of_nonneg_left (add_le_add hfl le_rfl) (inv_nonneg.2 hN1.le)
    _ = na_rN B N := by
        have hs : √((N : ℝ) - 1) ≠ 0 := Real.sqrt_ne_zero'.2 hN1
        rw [na_rN, show ((N : ℝ) - 1)⁻¹ = (√((N : ℝ) - 1))⁻¹ * (√((N : ℝ) - 1))⁻¹ by
          rw [← mul_inv, Real.mul_self_sqrt hN1.le]]
        field_simp
        linear_combination (-2 * B) * Real.mul_self_sqrt hN1.le

omit [BorelSpace E] [SecondCountableTopology E] in
/-- BFY, pp. 38–41 [level (a)]: the replicas' aggregate deviation `|agg(z_t) − ā_t|` is
integrable. -/
theorem na_aggdev_integrable [IsProbabilityMeasure P] (M : na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ} (hN : 2 ≤ N)
    (prof : Fin N → Pol) (hprof : ∀ j, prof j ∈ adm) (abar : ℕ → ℝ) (Wf : Fin N → Ω → W)
    (hW : ∀ j, Measurable (Wf j)) (t : ℕ) (i : Fin N) :
    Integrable (fun ω => |na_agg M (fun j => na_traj M (prof j) abar (Wf j ω) t) i - abar t|)
      P := by
  have hm : Measurable fun ω => na_agg M (fun j => na_traj M (prof j) abar (Wf j ω) t) i :=
    (Finset.measurable_sum _ fun j _ => H.K_meas.comp
      ((na_traj_measurable M adm H (hprof j) abar t).comp (hW j))).const_mul _
  refine Integrable.of_bound
    (continuous_abs.measurable.comp (hm.sub measurable_const)).aestronglyMeasurable
    (B + |abar t|) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (abs_sub _ _).trans (add_le_add (na_agg_abs_le M hN B H.K_bdd _ i) le_rfl)

/-- BFY, pp. 38–41 [level (a)]: **the discrete Gronwall estimate**: when all but at most one
player use `ĉ` and `ā` is consistent, `E‖yⁱ_t − zⁱ_t‖ ≤ β_t` for every player, with
`β_{t+1} = (L_x + L_a L_K)β_t + L_a r_N` ("`x̂ⁱ(t)` approximates `yⁱ(t)`"). -/
theorem na_error_le [IsProbabilityMeasure P] (M : na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ} (hN : 2 ≤ N)
    (prof : Fin N → Pol) (hprof : ∀ j, prof j ∈ adm) (chat : Pol) (i₀ : Fin N)
    (hdev : ∀ j, j ≠ i₀ → prof j = chat) (abar : ℕ → ℝ) (Wf : Fin N → Ω → W)
    (hW : ∀ j, Measurable (Wf j)) (hind : iIndepFun Wf P)
    (hcons : ∀ j t, ∫ ω, M.K (na_traj M chat abar (Wf j ω) t) ∂P = abar t) (t : ℕ) :
    ∀ i, ∫ ω, ‖na_Ytraj M prof (fun j => Wf j ω) t i - na_traj M (prof i) abar (Wf i ω) t‖ ∂P ≤
      na_beta Lx La LK (na_rN B N) t := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  induction t with
  | zero => intro i; simp [na_Ytraj, na_traj, na_beta]
  | succ t ih =>
    intro i
    have hci : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    set e : Fin N → Ω → ℝ := fun j ω =>
      ‖na_Ytraj M prof (fun j => Wf j ω) t j - na_traj M (prof j) abar (Wf j ω) t‖ with he
    set ρ : Ω → ℝ := fun ω =>
      |na_agg M (fun j => na_traj M (prof j) abar (Wf j ω) t) i - abar t| with hρ
    have hei : ∀ j, Integrable (e j) P := fun j =>
      na_error_integrable M adm H hN prof hprof abar Wf hW t j
    have hρi : Integrable ρ P := na_aggdev_integrable M adm H hN prof hprof abar Wf hW t i
    have hsumi : Integrable (fun ω => ∑ j ∈ Finset.univ.erase i, e j ω) P :=
      integrable_finsetSum _ fun j _ => hei j
    have hA : Integrable (fun ω => LK * (((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, e j ω)) P :=
      (hsumi.const_mul _).const_mul _
    have hrhs : Integrable (fun ω => Lx * e i ω + La * (LK * (((N : ℝ) - 1)⁻¹ *
        ∑ j ∈ Finset.univ.erase i, e j ω) + ρ ω)) P :=
      ((hei i).const_mul _).add ((hA.add hρi).const_mul _)
    have hp : ∀ ω, ‖na_Ytraj M prof (fun j => Wf j ω) (t + 1) i -
        na_traj M (prof i) abar (Wf i ω) (t + 1)‖ ≤ Lx * e i ω + La * (LK * (((N : ℝ) - 1)⁻¹ *
        ∑ j ∈ Finset.univ.erase i, e j ω) + ρ ω) := fun ω =>
      na_error_step M adm H hN prof hprof abar (fun j => Wf j ω) t i
    have hρle := na_agg_replicas_le M adm H hN prof hprof chat i₀ hdev abar Wf hW hind hcons t i
    calc ∫ ω, ‖na_Ytraj M prof (fun j => Wf j ω) (t + 1) i -
          na_traj M (prof i) abar (Wf i ω) (t + 1)‖ ∂P
        ≤ ∫ ω, (Lx * e i ω + La * (LK * (((N : ℝ) - 1)⁻¹ *
            ∑ j ∈ Finset.univ.erase i, e j ω) + ρ ω)) ∂P :=
          integral_mono (na_error_integrable M adm H hN prof hprof abar Wf hW (t + 1) i) hrhs hp
      _ = Lx * ∫ ω, e i ω ∂P + La * (LK * (((N : ℝ) - 1)⁻¹ *
            ∑ j ∈ Finset.univ.erase i, ∫ ω, e j ω ∂P) + ∫ ω, ρ ω ∂P) := by
          have h1 : Integrable (fun ω => Lx * e i ω) P := (hei i).const_mul _
          have h2 : Integrable (fun ω => La * (LK * (((N : ℝ) - 1)⁻¹ *
              ∑ j ∈ Finset.univ.erase i, e j ω) + ρ ω)) P := (hA.add hρi).const_mul _
          rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_add hA hρi,
            integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hei j]
      _ ≤ Lx * na_beta Lx La LK (na_rN B N) t + La * (LK * (((N : ℝ) - 1)⁻¹ *
            ∑ _j ∈ Finset.univ.erase i, na_beta Lx La LK (na_rN B N) t) + na_rN B N) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih i) H.Lx_nonneg)
            (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ih j)
                (inv_nonneg.2 hN1.le)) H.LK_nonneg) hρle) H.La_nonneg)
      _ = na_beta Lx La LK (na_rN B N) (t + 1) := by
          have hk : ((N : ℝ) - 1)⁻¹ * (((N : ℝ) - 1) * na_beta Lx La LK (na_rN B N) t) =
              na_beta Lx La LK (na_rN B N) t := by
            rw [← mul_assoc, inv_mul_cancel₀ hN1.ne', one_mul]
          rw [Finset.sum_const, nsmul_eq_mul, hci, hk, na_beta]
          ring

omit [BorelSpace E] [SecondCountableTopology E] in
/-- BFY, (5.28), p. 37 [level (a)]: the `N`-player cost is measurable and bounded, hence
integrable. -/
theorem na_JN_integrable [IsProbabilityMeasure P] (M : na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ}
    (prof : Fin N → Pol) (hprof : ∀ j, prof j ∈ adm) (Wf : Fin N → Ω → W)
    (hW : ∀ j, Measurable (Wf j)) (T : ℕ) (i : Fin N) :
    Integrable (fun ω => na_JN M prof T i (fun j => Wf j ω)) P := by
  have hY := na_Ytraj_measurable M adm H prof hprof Wf hW
  have hagg : ∀ t, Measurable fun ω => na_agg M (na_Ytraj M prof (fun j => Wf j ω) t) i :=
    fun t => (Finset.measurable_sum _ fun j _ => H.K_meas.comp (hY t j)).const_mul _
  have hm : Measurable fun ω => na_JN M prof T i (fun j => Wf j ω) :=
    (Finset.measurable_sum _ fun t _ => (H.cost_meas (prof i) (hprof i) t).comp
      ((hW i).prodMk ((hY t i).prodMk (hagg t)))).add
      (H.term_meas.comp ((hY T i).prodMk (hagg T)))
  refine Integrable.of_bound hm.aestronglyMeasurable (T * Mc + Mc) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, na_JN]
  refine (abs_add_le _ _).trans (add_le_add ?_ (H.term_bdd _ _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ Finset.range T, |M.cost (prof i) t (Wf i ω) _ _|
      ≤ ∑ _t ∈ Finset.range T, Mc :=
        Finset.sum_le_sum fun t _ => H.cost_bdd (prof i) (hprof i) _ _ _ _
    _ = T * Mc := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

omit [BorelSpace E] [SecondCountableTopology E] in
/-- BFY, (5.31), p. 38 [level (a)]: the single agent's cost is measurable and bounded, hence
integrable. -/
theorem na_Jsingle_integrable [IsProbabilityMeasure P] (M : na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {c : Pol} (hc : c ∈ adm)
    (abar : ℕ → ℝ) (X : Ω → W) (hX : Measurable X) (T : ℕ) :
    Integrable (fun ω => na_Jsingle M c abar T (X ω)) P := by
  have hz := fun t => (na_traj_measurable M adm H hc abar t).comp hX
  have hm : Measurable fun ω => na_Jsingle M c abar T (X ω) :=
    (Finset.measurable_sum _ fun t _ => (H.cost_meas c hc t).comp
      (hX.prodMk ((hz t).prodMk measurable_const))).add
      (H.term_meas.comp ((hz T).prodMk measurable_const))
  refine Integrable.of_bound hm.aestronglyMeasurable (T * Mc + Mc) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, na_Jsingle]
  refine (abs_add_le _ _).trans (add_le_add ?_ (H.term_bdd _ _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ Finset.range T, |M.cost c t (X ω) _ _|
      ≤ ∑ _t ∈ Finset.range T, Mc := Finset.sum_le_sum fun t _ => H.cost_bdd c hc _ _ _ _
    _ = T * Mc := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- BFY, (5.36), p. 40, and the display before it, p. 42 [level (a)]: **the `N`-player cost is
close to the mean field cost**: when all but at most one player use `ĉ` and `ā` is consistent,
`|E J^{N,i} − E J(policy of i)| ≤ Γ_N = Σ_{t<T} L_f((1 + L_K)β_t + r_N) + L_h((1 + L_K)β_T + r_N)`
for every player `i`. -/
theorem eq_5_36 [IsProbabilityMeasure P] (M : na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ} (hN : 2 ≤ N)
    (prof : Fin N → Pol) (hprof : ∀ j, prof j ∈ adm) (chat : Pol) (i₀ : Fin N)
    (hdev : ∀ j, j ≠ i₀ → prof j = chat) (abar : ℕ → ℝ) (Wf : Fin N → Ω → W)
    (hW : ∀ j, Measurable (Wf j)) (hind : iIndepFun Wf P)
    (hcons : ∀ j t, ∫ ω, M.K (na_traj M chat abar (Wf j ω) t) ∂P = abar t) (T : ℕ) (i : Fin N) :
    |∫ ω, na_JN M prof T i (fun j => Wf j ω) ∂P -
        ∫ ω, na_Jsingle M (prof i) abar T (Wf i ω) ∂P| ≤
      na_Gamma Lx La Lf Lh LK (na_rN B N) T := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hci : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  set r := na_rN B N with hr
  set β := na_beta Lx La LK r with hβ
  set e : ℕ → Fin N → Ω → ℝ := fun t j ω =>
    ‖na_Ytraj M prof (fun j => Wf j ω) t j - na_traj M (prof j) abar (Wf j ω) t‖ with he
  set ρ : ℕ → Ω → ℝ := fun t ω =>
    |na_agg M (fun j => na_traj M (prof j) abar (Wf j ω) t) i - abar t| with hρ
  -- the pathwise bound on one period's cost difference
  set D : ℕ → Ω → ℝ := fun t ω =>
    e t i ω + (LK * (((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, e t j ω) + ρ t ω) with hD
  have hagg : ∀ t ω, |na_agg M (na_Ytraj M prof (fun j => Wf j ω) t) i - abar t| ≤
      LK * (((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, e t j ω) + ρ t ω := fun t ω =>
    (abs_sub_le _ (na_agg M (fun j => na_traj M (prof j) abar (Wf j ω) t) i) _).trans
      (add_le_add (na_agg_sub_le M hN LK H.K_lip _ _ i) le_rfl)
  have hDi : ∀ t, Integrable (D t) P := fun t =>
    (na_error_integrable M adm H hN prof hprof abar Wf hW t i).add
      (((integrable_finsetSum _ fun j _ =>
        na_error_integrable M adm H hN prof hprof abar Wf hW t j).const_mul _).const_mul _ |>.add
        (na_aggdev_integrable M adm H hN prof hprof abar Wf hW t i))
  have hDle : ∀ t, ∫ ω, D t ω ∂P ≤ (1 + LK) * β t + r := by
    intro t
    have hE := na_error_le M adm H hN prof hprof chat i₀ hdev abar Wf hW hind hcons t
    have hR := na_agg_replicas_le M adm H hN prof hprof chat i₀ hdev abar Wf hW hind hcons t i
    have hei : ∀ j, Integrable (e t j) P := fun j =>
      na_error_integrable M adm H hN prof hprof abar Wf hW t j
    have hA : Integrable (fun ω => LK * (((N : ℝ) - 1)⁻¹ *
        ∑ j ∈ Finset.univ.erase i, e t j ω)) P :=
      ((integrable_finsetSum _ fun j _ => hei j).const_mul _).const_mul _
    have hρi := na_aggdev_integrable (P := P) M adm H hN prof hprof abar Wf hW t i
    have h2 : Integrable (fun ω => LK * (((N : ℝ) - 1)⁻¹ *
        ∑ j ∈ Finset.univ.erase i, e t j ω) + ρ t ω) P := hA.add hρi
    rw [hD, integral_add (hei i) h2, integral_add hA hρi, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ => hei j]
    calc ∫ ω, e t i ω ∂P + (LK * (((N : ℝ) - 1)⁻¹ *
          ∑ j ∈ Finset.univ.erase i, ∫ ω, e t j ω ∂P) + ∫ ω, ρ t ω ∂P)
        ≤ β t + (LK * (((N : ℝ) - 1)⁻¹ * ∑ _j ∈ Finset.univ.erase i, β t) + r) :=
          add_le_add (hE i) (add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hE j)
              (inv_nonneg.2 hN1.le)) H.LK_nonneg) hR)
      _ = (1 + LK) * β t + r := by
          have hk : ((N : ℝ) - 1)⁻¹ * (((N : ℝ) - 1) * β t) = β t := by
            rw [← mul_assoc, inv_mul_cancel₀ hN1.ne', one_mul]
          rw [Finset.sum_const, nsmul_eq_mul, hci, hk]
          ring
  have hpt : ∀ ω, |na_JN M prof T i (fun j => Wf j ω) - na_Jsingle M (prof i) abar T (Wf i ω)| ≤
      ∑ t ∈ Finset.range T, Lf * D t ω + Lh * D T ω := by
    intro ω
    rw [na_JN, na_Jsingle, add_sub_add_comm, ← Finset.sum_sub_distrib]
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun t _ => ?_)) ?_)
    · refine (H.cost_lip (prof i) (hprof i) t (Wf i ω) _ _ _ _).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hagg t ω)) H.Lf_nonneg
    · refine (H.term_lip _ _ _ _).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hagg T ω)) H.Lh_nonneg
  have hJ1 := na_JN_integrable (P := P) M adm H prof hprof Wf hW T i
  have hJ2 := na_Jsingle_integrable (P := P) M adm H (hprof i) abar (Wf i) (hW i) T
  have hRi : Integrable (fun ω => ∑ t ∈ Finset.range T, Lf * D t ω + Lh * D T ω) P :=
    (integrable_finsetSum _ fun t _ => (hDi t).const_mul _).add ((hDi T).const_mul _)
  rw [← integral_sub hJ1 hJ2]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (hJ1.sub hJ2).abs hRi hpt).trans ?_
  rw [integral_add (integrable_finsetSum _ fun t _ => (hDi t).const_mul _) ((hDi T).const_mul _),
    integral_finsetSum _ fun t _ => (hDi t).const_mul _, integral_const_mul, na_Gamma]
  simp only [integral_const_mul]
  gcongr with t
  · exact H.Lf_nonneg
  · exact hDle t
  · exact H.Lh_nonneg
  · exact hDle T

/-- BFY, (5.37)–(5.39) and p. 42 [level (a)]: **the ε-Nash theorem.** Let the players' blocks
`Wʲ` be independent, `ĉ` admissible, `ā` consistent with `ĉ` (`E K(x̂ʲ_t) = ā_t`), and `ĉ` optimal
for the single agent against `ā` among admissible policies (5.32). Then all players using `ĉ` is a
`2Γ_N`-Nash equilibrium of the `N`-player game (5.28) among admissible policies: for every
player `i` and every admissible deviation `c`, `J^{N,i}(ĉ, …, ĉ) ≤ J^{N,i}(c, ĉ_{−i}) + 2Γ_N`.
The bound does not depend on the deviation. -/
theorem na_epsNash [IsProbabilityMeasure P] (M : na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ} (hN : 2 ≤ N)
    (chat : Pol) (hchat : chat ∈ adm) (abar : ℕ → ℝ) (Wf : Fin N → Ω → W)
    (hW : ∀ j, Measurable (Wf j)) (hind : iIndepFun Wf P)
    (hcons : ∀ j t, ∫ ω, M.K (na_traj M chat abar (Wf j ω) t) ∂P = abar t) (T : ℕ)
    (hopt : ∀ i, ∀ c ∈ adm, ∫ ω, na_Jsingle M chat abar T (Wf i ω) ∂P ≤
      ∫ ω, na_Jsingle M c abar T (Wf i ω) ∂P) :
    na_IsEpsNash (fun prof i => ∫ ω, na_JN M prof T i (fun j => Wf j ω) ∂P) adm
      (2 * na_Gamma Lx La Lf Lh LK (na_rN B N) T) (fun _ => chat) := by
  intro i c hc
  have h0 := eq_5_36 M adm H hN (fun _ => chat) (fun _ => hchat) chat i (fun _ _ => rfl) abar
    Wf hW hind hcons T i
  have hprof1 : ∀ j, Function.update (fun _ : Fin N => chat) i c j ∈ adm := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact hc
    · rw [Function.update_of_ne hj]; exact hchat
  have h1 := eq_5_36 M adm H hN (Function.update (fun _ => chat) i c) hprof1 chat i
    (fun j hj => Function.update_of_ne hj _ _) abar Wf hW hind hcons T i
  rw [Function.update_self] at h1
  have ho := hopt i c hc
  have a0 := (abs_le.1 h0).2
  have a1 := (abs_le.1 h1).1
  simp only at a0 a1 ⊢
  linarith

/-- BFY, p. 42 [level (a)]: the error bound `β` is linear in `r`. -/
theorem na_beta_linear (Lx La LK r : ℝ) (t : ℕ) :
    na_beta Lx La LK r t = r * na_beta Lx La LK 1 t := by
  induction t with
  | zero => simp [na_beta]
  | succ t ih => rw [na_beta, na_beta, ih]; ring

/-- BFY, p. 42 [level (a)]: `Γ` is linear in `r`: `Γ(r) = r Γ(1)`. -/
theorem na_Gamma_linear (Lx La Lf Lh LK r : ℝ) (T : ℕ) :
    na_Gamma Lx La Lf Lh LK r T = r * na_Gamma Lx La Lf Lh LK 1 T := by
  unfold na_Gamma
  rw [mul_add r, Finset.mul_sum]
  simp only [na_beta_linear Lx La LK r]
  congr 1
  · exact Finset.sum_congr rfl fun t _ => by ring
  · ring

/-- BFY, p. 42 [level (a)]: `β(1)` and `Γ(1)` are nonnegative for nonnegative constants. -/
theorem na_Gamma_one_nonneg {Lx La Lf Lh LK : ℝ} (hx : 0 ≤ Lx) (ha : 0 ≤ La) (hf : 0 ≤ Lf)
    (hh : 0 ≤ Lh) (hk : 0 ≤ LK) (T : ℕ) : 0 ≤ na_Gamma Lx La Lf Lh LK 1 T := by
  have hb : ∀ t, 0 ≤ na_beta Lx La LK 1 t := by
    intro t
    induction t with
    | zero => simp [na_beta]
    | succ t ih => rw [na_beta]; positivity
  unfold na_Gamma
  have := hb T
  refine add_nonneg (Finset.sum_nonneg fun t _ => ?_) ?_
  · have := hb t
    positivity
  · positivity

/-- BFY, p. 39 [level (a)]: `r_N ≤ 3B/√(N − 1)` for `N ≥ 2`. -/
theorem na_rN_le {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 2 ≤ N) :
    na_rN B N ≤ 3 * B / √((N : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  have hs : 0 < √((N : ℝ) - 1) := Real.sqrt_pos.2 (by linarith)
  have hsle : √((N : ℝ) - 1) ≤ (N : ℝ) - 1 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h3 : 2 * B / ((N : ℝ) - 1) ≤ 2 * B / √((N : ℝ) - 1) :=
    div_le_div_of_nonneg_left (by linarith) hs hsle
  rw [na_rN]
  calc B / √((N : ℝ) - 1) + 2 * B / ((N : ℝ) - 1) ≤ B / √((N : ℝ) - 1) + 2 * B / √((N : ℝ) - 1) :=
        add_le_add le_rfl h3
    _ = 3 * B / √((N : ℝ) - 1) := by ring

/-- BFY, p. 42 [level (a)]: **the ε-Nash theorem with the rate `C/√(N − 1)`**: under the
hypotheses of `na_epsNash`, all using `ĉ` is an ε-Nash equilibrium among admissible policies with
`ε = 6 B Γ(1)/√(N − 1)`, where `Γ(1)` depends only on `T` and the Lipschitz constants — not on
`N` and not on the deviation. -/
theorem na_epsNash_rate [IsProbabilityMeasure P] (M : na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : na_DTHyp M adm Lx La Lf Lh LK B Mc) {N : ℕ} (hN : 2 ≤ N)
    (chat : Pol) (hchat : chat ∈ adm) (abar : ℕ → ℝ) (Wf : Fin N → Ω → W)
    (hW : ∀ j, Measurable (Wf j)) (hind : iIndepFun Wf P)
    (hcons : ∀ j t, ∫ ω, M.K (na_traj M chat abar (Wf j ω) t) ∂P = abar t) (T : ℕ)
    (hopt : ∀ i, ∀ c ∈ adm, ∫ ω, na_Jsingle M chat abar T (Wf i ω) ∂P ≤
      ∫ ω, na_Jsingle M c abar T (Wf i ω) ∂P) :
    na_IsEpsNash (fun prof i => ∫ ω, na_JN M prof T i (fun j => Wf j ω) ∂P) adm
      (6 * B * na_Gamma Lx La Lf Lh LK 1 T / √((N : ℝ) - 1)) (fun _ => chat) := by
  refine (na_epsNash M adm H hN chat hchat abar Wf hW hind hcons T hopt).mono ?_
  rw [na_Gamma_linear]
  have hg := na_Gamma_one_nonneg H.Lx_nonneg H.La_nonneg H.Lf_nonneg H.Lh_nonneg H.LK_nonneg T
  have hr := na_rN_le H.B_nonneg hN
  calc 2 * (na_rN B N * na_Gamma Lx La Lf Lh LK 1 T)
      ≤ 2 * (3 * B / √((N : ℝ) - 1) * na_Gamma Lx La Lf Lh LK 1 T) := by gcongr
    _ = 6 * B * na_Gamma Lx La Lf Lh LK 1 T / √((N : ℝ) - 1) := by ring

/-- The clamp `K(x) = max(min(x, 1), −1)` used in the example. -/
noncomputable def na_exK (x : ℝ) : ℝ := max (min x 1) (-1)

/-- The example model: `x_{t+1} = x_t/2 + a_t/2 + 1_{c}`, running cost `1_{c}`, no terminal cost,
`K` the clamp; players own no randomness (`W = Unit`). -/
noncomputable def na_exModel : na_DTModel Unit ℝ Bool where
  x0 := fun _ => 0
  step := fun c _ _ x a => x / 2 + a / 2 + if c then 1 else 0
  cost := fun c _ _ _ _ => if c then 1 else 0
  term := fun _ _ => 0
  K := na_exK

/-- BFY, §5.4 [level (a)]: **non-vacuity of `na_DTHyp`**: the example model satisfies the standing
hypotheses with `L_x = L_a = 1/2`, `L_f = L_h = 0`, `L_K = B = Mc = 1`. -/
theorem na_dtHyp_example :
    na_DTHyp na_exModel Set.univ (1 / 2) (1 / 2) 0 0 1 1 1 := by
  have hKlip : ∀ x x' : ℝ, |na_exK x - na_exK x'| ≤ 1 * ‖x - x'‖ := by
    intro x x'
    rw [one_mul, Real.norm_eq_abs, na_exK]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp
  refine ⟨by norm_num, by norm_num, le_rfl, le_rfl, by norm_num, by norm_num, ?_, ?_, ?_, hKlip,
    ?_, ?_, ?_, measurable_const, ?_, ?_, measurable_const, ?_⟩
  · intro c _ t w x x' a a'
    simp only [na_exModel, Real.norm_eq_abs]
    rw [show x / 2 + a / 2 + (if c = true then (1 : ℝ) else 0) -
      (x' / 2 + a' / 2 + if c = true then 1 else 0) = (x - x') / 2 + (a - a') / 2 by ring]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_div, abs_div, abs_two]
    ring
  · intro c _ t w x x' a a'
    simp [na_exModel]
  · intro x x' a a'
    simp [na_exModel]
  · intro x
    simp only [na_exModel, na_exK, abs_le]
    constructor
    · exact le_max_right _ _
    · exact max_le (min_le_right _ _) (by norm_num)
  · intro c _ t w x a
    simp only [na_exModel]
    split_ifs <;> norm_num
  · intro x a
    simp [na_exModel]
  · intro c _ t
    simp only [na_exModel]
    fun_prop
  · intro c _ t
    exact measurable_const
  · exact (Continuous.max (continuous_id.min continuous_const) continuous_const).measurable

/-- BFY, p. 42 [level (a)]: **non-vacuity of the ε-Nash theorem.** In the example model with any
number `N ≥ 2` of players (blocks on the product of point masses), `ā = 0` is consistent with
`ĉ = false`, `ĉ` is optimal, and so all playing `false` is a `6 Γ(1)/√(N − 1)`-Nash
equilibrium. -/
theorem na_epsNash_example {N : ℕ} (hN : 2 ≤ N) (T : ℕ) :
    na_IsEpsNash (fun prof i => ∫ ω, na_JN na_exModel prof T i (fun j => ω j)
        ∂(Measure.pi fun _ : Fin N => Measure.dirac ())) Set.univ
      (6 * 1 * na_Gamma (1 / 2) (1 / 2) 0 0 1 1 T / √((N : ℝ) - 1)) (fun _ => false) := by
  have hz : ∀ w t, na_traj na_exModel false (fun _ => 0) w t = 0 := by
    intro w t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [na_traj, ih]
      simp [na_exModel]
  refine na_epsNash_rate na_exModel Set.univ na_dtHyp_example hN false (Set.mem_univ _)
    (fun _ => 0) (fun j ω => ω j) (fun j => measurable_pi_apply j)
    (iIndepFun_pi (X := fun _ (u : Unit) => u) fun _ => measurable_id.aemeasurable) ?_ T ?_
  · intro j t
    simp only [hz]
    simp [na_exModel, na_exK]
  · intro i c _
    have h0 : ∀ w, na_Jsingle na_exModel false (fun _ => 0) T w = 0 := by
      intro w
      simp [na_Jsingle, na_exModel]
    simp only [h0, integral_zero]
    refine integral_nonneg fun ω => ?_
    simp only [na_Jsingle, na_exModel]
    refine add_nonneg (Finset.sum_nonneg fun t _ => ?_) le_rfl
    split_ifs <;> norm_num

end BFY.NashApproximation
