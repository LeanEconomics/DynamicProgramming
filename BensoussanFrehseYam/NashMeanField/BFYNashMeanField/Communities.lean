/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYNashApproximation.EpsNash

/-!
# Approximate Nash equilibrium for large communities (9.25)–(9.28)

Bensoussan, Frehse and Yam (2013), Section 9.6, pp. 95–97, at level (a) in the discrete-time
setting of Chapter 5's ε-Nash theorem (`BFYNashApproximation.EpsNash`).

**The game** (9.25)–(9.26). `N` communities of `M` agents; agent `(i, j)` has its own random
block `w^{i,j}` (initial state and noise), its state moves by community `i`'s transition, which
takes the vector `v^{·j} = (v^{1,j}, …, v^{N,j})` of the `j`-th agents' policies (the book's
`gⁱ(x^{i,j}, v^{·j}(x^{i,j}))`: the feedbacks `v^{k,j}`, `k ≠ i`, act on the state of `(i, j)`),
and community `i`'s aggregate interaction `(M − 1)⁻¹ Σ_{l ≠ j} Kⁱ(x^{i,l})`
(`nmf_commTraj`, `nmf_commJ`). Each community `i` is a Chapter 5 model `CM i` whose policies are
vectors of policies.

* **Decoupling** (`nmf_commTraj_eq`, `nmf_commJ_eq`): community `i`'s trajectories and costs are
  those of Chapter 5's `M`-player game for `CM i` with policy profile `j ↦ v^{·j}`; the other
  communities enter only through the policies of the same index `j`.
* **The ε-Nash theorem with rate** (`eq_9_28`): if `v̂` is a Nash equilibrium of the `N`-player
  representative game with consistent aggregates `āⁱ` (9.17)–(9.22) — community `i`'s
  representative cannot gain by changing `v̂ⁱ` alone — then all agents of community `i` playing
  `v̂ⁱ` is an ε-Nash equilibrium of the large game with `εᵢ = 6 Bᵢ Γᵢ(1)/√(M − 1)`, uniform over
  deviations. This derives the book's `O(1/√M)` for aggregate interactions `φ(∫K dμ)`, which
  the book asserts after an argument that gives only convergence.
* **The value of the large game** (p. 96, `nmf_comm_value_rate`):
  `|E J^{i,j}(v̂) − E Jⁱ(v̂, āⁱ)| ≤ 3 Bᵢ Γᵢ(1)/√(M − 1)` (the book: `→ 0`).
* **Non-vacuity** (`nmf_commPull`, `nmf_dtHyp_pull`, `nmf_eq_9_28_example`): communities whose
  dynamics use only their own policy, each Chapter 5's example model, satisfy all hypotheses.

For a general weak*-continuous `f₀ⁱ(x, ·)` there is convergence without a rate
(`BFYNashApproximation.eq_5_26`, `na_fN_tendsto`) and the rate fails
(`BFYNashApproximation.na_ce_not_rate`), so the `O(1/√M)` of p. 97 needs the aggregate form.
The `f₀¹` terms of (9.28) are printed with the empirical mean `(M − 1)⁻¹ Σ x̂^{1,l}` for the
empirical measure `(M − 1)⁻¹ Σ δ_{x̂^{1,l}}`; here the argument is the empirical aggregate.
-/

namespace BFY.NashMeanField

open MeasureTheory ProbabilityTheory

variable {N M : ℕ} {W E Pol : Type*}

/-- BFY, (9.25), p. 95 [level (a)]: the trajectories of all agents: agent `(i, j)` moves by
community `i`'s transition with the policy vector `v^{·j}` and community `i`'s aggregate of the
others. -/
noncomputable def nmf_commTraj (CM : Fin N → BFY.NashApproximation.na_DTModel W E (Fin N → Pol))
    (v : Fin N → Fin M → Pol) (w : Fin N → Fin M → W) : ℕ → Fin N → Fin M → E
  | 0 => fun i j => (CM i).x0 (w i j)
  | t + 1 => fun i j => (CM i).step (fun k => v k j) t (w i j) (nmf_commTraj CM v w t i j)
      (BFY.NashApproximation.na_agg (CM i) (nmf_commTraj CM v w t i) j)

/-- BFY, (9.26), p. 95 [level (a)]: the realised cost of agent `(i, j)`. -/
noncomputable def nmf_commJ (CM : Fin N → BFY.NashApproximation.na_DTModel W E (Fin N → Pol))
    (v : Fin N → Fin M → Pol) (T : ℕ) (i : Fin N) (j : Fin M) (w : Fin N → Fin M → W) : ℝ :=
  ∑ t ∈ Finset.range T, (CM i).cost (fun k => v k j) t (w i j) (nmf_commTraj CM v w t i j)
      (BFY.NashApproximation.na_agg (CM i) (nmf_commTraj CM v w t i) j) +
    (CM i).term (nmf_commTraj CM v w T i j)
      (BFY.NashApproximation.na_agg (CM i) (nmf_commTraj CM v w T i) j)

/-- BFY, (9.25), p. 95 [level (a)]: **decoupling**: community `i`'s trajectories are those of
Chapter 5's `M`-player game for `CM i` with the policy profile `j ↦ v^{·j}`. -/
theorem nmf_commTraj_eq (CM : Fin N → BFY.NashApproximation.na_DTModel W E (Fin N → Pol))
    (v : Fin N → Fin M → Pol) (w : Fin N → Fin M → W) (t : ℕ) (i : Fin N) :
    nmf_commTraj CM v w t i = BFY.NashApproximation.na_Ytraj (CM i) (fun j k => v k j) (w i) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext j
    simp only [nmf_commTraj, BFY.NashApproximation.na_Ytraj, ih]

/-- BFY, (9.26), p. 95 [level (a)]: **decoupling of the costs**: agent `(i, j)`'s cost is player
`j`'s cost in Chapter 5's game for `CM i` with the profile `j ↦ v^{·j}`. -/
theorem nmf_commJ_eq (CM : Fin N → BFY.NashApproximation.na_DTModel W E (Fin N → Pol))
    (v : Fin N → Fin M → Pol) (T : ℕ) (i : Fin N) (j : Fin M) (w : Fin N → Fin M → W) :
    nmf_commJ CM v T i j w =
      BFY.NashApproximation.na_JN (CM i) (fun j k => v k j) T j (w i) := by
  simp only [nmf_commJ, BFY.NashApproximation.na_JN, nmf_commTraj_eq]

/-- BFY, p. 96 [level (a)]: an **ε-Nash equilibrium of the community game** among policies in
`adm i` for community `i`: no agent `(i, j)` lowers the cost by more than `εᵢ` by a unilateral
deviation. -/
def nmf_IsCommEpsNash (J : (Fin N → Fin M → Pol) → Fin N → Fin M → ℝ) (adm : Fin N → Set Pol)
    (ε : Fin N → ℝ) (v : Fin N → Fin M → Pol) : Prop :=
  ∀ i j, ∀ c ∈ adm i, J v i j ≤ J (Function.update v i (Function.update (v i) j c)) i j + ε i

/-- The policy vectors open to community `i`'s representative when the others use `v̂`:
`p i ∈ adm i` and `p k = v̂ k` for `k ≠ i`. -/
def nmf_admC (adm : Fin N → Set Pol) (vhat : Fin N → Pol) (i : Fin N) : Set (Fin N → Pol) :=
  {p | p i ∈ adm i ∧ ∀ k, k ≠ i → p k = vhat k}

/-- The profile of policy vectors after agent `(i, j)` deviates to `c` from the replicated `v̂`. -/
theorem nmf_dev_profile (vhat : Fin N → Pol)
    (i : Fin N) (j : Fin M) (c : Pol) :
    (fun j' k => Function.update (fun i' (_ : Fin M) => vhat i') i
        (Function.update (fun _ => vhat i) j c) k j') =
      Function.update (fun _ => vhat) j (Function.update vhat i c) := by
  funext j' k
  by_cases hk : k = i
  · subst hk
    by_cases hj : j' = j
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  · by_cases hj : j' = j
    · subst hj
      simp [Function.update_of_ne hk]
    · simp [Function.update_of_ne hk, Function.update_of_ne hj]

variable [MeasurableSpace W] [NormedAddCommGroup E] [MeasurableSpace E]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- BFY, (9.27)–(9.28), p. 97 [level (a)], corrected: **the approximate Nash equilibrium for
large communities, with rate `O(1/√M)`.** For each community `i`, let the standing hypotheses of
Chapter 5 hold for `CM i` on the policy vectors `nmf_admC adm v̂ i`, the blocks of community `i`
be independent, `āⁱ` be consistent with `v̂` (`E Kⁱ(x̂ⁱ_t) = āⁱ_t`) and `v̂` be a Nash equilibrium
of the representative game (`v̂` is optimal for community `i`'s representative against `āⁱ`
among vectors that change only the `i`-th policy). Then all agents of community `i` using `v̂ⁱ`
is an ε-Nash equilibrium with `εᵢ = 6 Bᵢ Γᵢ(1)/√(M − 1)`. -/
theorem eq_9_28 [IsProbabilityMeasure P] [BorelSpace E] [SecondCountableTopology E]
    (CM : Fin N → BFY.NashApproximation.na_DTModel W E (Fin N → Pol)) (adm : Fin N → Set Pol)
    (vhat : Fin N → Pol) (hvhat : ∀ i, vhat i ∈ adm i) {Lx La Lf Lh LK B Mc : Fin N → ℝ}
    (H : ∀ i, BFY.NashApproximation.na_DTHyp (CM i) (nmf_admC adm vhat i) (Lx i) (La i) (Lf i)
      (Lh i) (LK i) (B i) (Mc i)) (hM : 2 ≤ M) (abar : Fin N → ℕ → ℝ)
    (Wf : Fin N → Fin M → Ω → W) (hW : ∀ i j, Measurable (Wf i j))
    (hind : ∀ i, iIndepFun (Wf i) P)
    (hcons : ∀ i j t, ∫ ω, (CM i).K (BFY.NashApproximation.na_traj (CM i) vhat (abar i)
      (Wf i j ω) t) ∂P = abar i t) (T : ℕ)
    (hopt : ∀ i j, ∀ c ∈ nmf_admC adm vhat i,
      ∫ ω, BFY.NashApproximation.na_Jsingle (CM i) vhat (abar i) T (Wf i j ω) ∂P ≤
        ∫ ω, BFY.NashApproximation.na_Jsingle (CM i) c (abar i) T (Wf i j ω) ∂P) :
    nmf_IsCommEpsNash (fun v i j => ∫ ω, nmf_commJ CM v T i j (fun i j => Wf i j ω) ∂P) adm
      (fun i => 6 * B i * BFY.NashApproximation.na_Gamma (Lx i) (La i) (Lf i) (Lh i) (LK i) 1 T /
        √((M : ℝ) - 1)) (fun i _ => vhat i) := by
  intro i j c hc
  have hmem : vhat ∈ nmf_admC adm vhat i := ⟨hvhat i, fun _ _ => rfl⟩
  have hdev : Function.update vhat i c ∈ nmf_admC adm vhat i := by
    refine ⟨by simpa using hc, fun k hk => ?_⟩
    simp [Function.update_of_ne hk]
  have h := BFY.NashApproximation.na_epsNash_rate (CM i) (nmf_admC adm vhat i) (H i) hM vhat hmem
    (abar i) (Wf i) (hW i) (hind i) (hcons i) T (hopt i) j _ hdev
  simp only [nmf_commJ_eq]
  rw [nmf_dev_profile]
  exact h

/-- BFY, p. 96 [level (a)], with rate: **the value of the large game is close to the
representative value**: `|E J^{i,j}(v̂) − E Jⁱ(v̂, āⁱ)| ≤ 3 Bᵢ Γᵢ(1)/√(M − 1)` (the book shows
only `→ 0`). -/
theorem nmf_comm_value_rate [IsProbabilityMeasure P] [BorelSpace E]
    [SecondCountableTopology E]
    (CM : Fin N → BFY.NashApproximation.na_DTModel W E (Fin N → Pol)) (adm : Fin N → Set Pol)
    (vhat : Fin N → Pol) (hvhat : ∀ i, vhat i ∈ adm i) {Lx La Lf Lh LK B Mc : Fin N → ℝ}
    (H : ∀ i, BFY.NashApproximation.na_DTHyp (CM i) (nmf_admC adm vhat i) (Lx i) (La i) (Lf i)
      (Lh i) (LK i) (B i) (Mc i)) (hM : 2 ≤ M) (abar : Fin N → ℕ → ℝ)
    (Wf : Fin N → Fin M → Ω → W) (hW : ∀ i j, Measurable (Wf i j))
    (hind : ∀ i, iIndepFun (Wf i) P)
    (hcons : ∀ i j t, ∫ ω, (CM i).K (BFY.NashApproximation.na_traj (CM i) vhat (abar i)
      (Wf i j ω) t) ∂P = abar i t) (T : ℕ) (i : Fin N) (j : Fin M) :
    |∫ ω, nmf_commJ CM (fun i _ => vhat i) T i j (fun i j => Wf i j ω) ∂P -
        ∫ ω, BFY.NashApproximation.na_Jsingle (CM i) vhat (abar i) T (Wf i j ω) ∂P| ≤
      3 * B i * BFY.NashApproximation.na_Gamma (Lx i) (La i) (Lf i) (Lh i) (LK i) 1 T /
        √((M : ℝ) - 1) := by
  have hmem : vhat ∈ nmf_admC adm vhat i := ⟨hvhat i, fun _ _ => rfl⟩
  have h := BFY.NashApproximation.eq_5_36 (CM i) (nmf_admC adm vhat i) (H i) hM (fun _ => vhat)
    (fun _ => hmem) vhat j (fun _ _ => rfl) (abar i) (Wf i) (hW i) (hind i) (hcons i) T j
  simp only [nmf_commJ_eq]
  refine h.trans ?_
  rw [BFY.NashApproximation.na_Gamma_linear]
  have hg := BFY.NashApproximation.na_Gamma_one_nonneg (H i).Lx_nonneg (H i).La_nonneg
    (H i).Lf_nonneg (H i).Lh_nonneg (H i).LK_nonneg T
  have hr := BFY.NashApproximation.na_rN_le (H i).B_nonneg hM
  calc BFY.NashApproximation.na_rN (B i) M *
        BFY.NashApproximation.na_Gamma (Lx i) (La i) (Lf i) (Lh i) (LK i) 1 T
      ≤ 3 * B i / √((M : ℝ) - 1) *
        BFY.NashApproximation.na_Gamma (Lx i) (La i) (Lf i) (Lh i) (LK i) 1 T := by gcongr
    _ = 3 * B i * BFY.NashApproximation.na_Gamma (Lx i) (La i) (Lf i) (Lh i) (LK i) 1 T /
        √((M : ℝ) - 1) := by ring

/-- A community model whose dynamics and costs use only its own policy: Chapter 5's model `M₀`
read through the `i`-th component of the policy vector. -/
def nmf_commPull {W E Pol : Type*} (M₀ : BFY.NashApproximation.na_DTModel W E Pol) (i : Fin N) :
    BFY.NashApproximation.na_DTModel W E (Fin N → Pol) where
  x0 := M₀.x0
  step p := M₀.step (p i)
  cost p := M₀.cost (p i)
  term := M₀.term
  K := M₀.K

/-- The standing hypotheses pass to `nmf_commPull` on any set of policy vectors whose `i`-th
components are admissible. -/
theorem nmf_dtHyp_pull (M₀ : BFY.NashApproximation.na_DTModel W E Pol) (adm : Set Pol)
    {Lx La Lf Lh LK B Mc : ℝ} (H : BFY.NashApproximation.na_DTHyp M₀ adm Lx La Lf Lh LK B Mc)
    (i : Fin N) (S : Set (Fin N → Pol)) (hS : ∀ p ∈ S, p i ∈ adm) :
    BFY.NashApproximation.na_DTHyp (nmf_commPull M₀ i) S Lx La Lf Lh LK B Mc :=
  ⟨H.Lx_nonneg, H.La_nonneg, H.Lf_nonneg, H.Lh_nonneg, H.LK_nonneg, H.B_nonneg,
    fun p hp => H.step_lip (p i) (hS p hp), fun p hp => H.cost_lip (p i) (hS p hp), H.term_lip,
    H.K_lip, H.K_bdd, fun p hp => H.cost_bdd (p i) (hS p hp), H.term_bdd, H.x0_meas,
    fun p hp => H.step_meas (p i) (hS p hp), fun p hp => H.cost_meas (p i) (hS p hp),
    H.term_meas, H.K_meas⟩

/-- The single-agent trajectory of `nmf_commPull` is that of `M₀` under the `i`-th policy. -/
theorem nmf_traj_pull {W E Pol : Type*} (M₀ : BFY.NashApproximation.na_DTModel W E Pol)
    (i : Fin N) (p : Fin N → Pol) (abar : ℕ → ℝ) (w : W) (t : ℕ) :
    BFY.NashApproximation.na_traj (nmf_commPull M₀ i) p abar w t =
      BFY.NashApproximation.na_traj M₀ (p i) abar w t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [BFY.NashApproximation.na_traj, ih]; rfl

/-- BFY, (9.28), p. 97 [level (a)]: **non-vacuity of `eq_9_28`**: `N` communities of `M ≥ 2`
agents, each community Chapter 5's example model (`na_exModel`) read through its own policy, all
agents playing `false`, on the product of point masses: an ε-Nash equilibrium with
`ε = 6 Γ(1)/√(M − 1)` in every community. -/
theorem nmf_eq_9_28_example (hM : 2 ≤ M) (T : ℕ) :
    nmf_IsCommEpsNash (fun v i j => ∫ ω, nmf_commJ (fun i => nmf_commPull
        BFY.NashApproximation.na_exModel i) v T i j (fun i j => ω (i, j))
        ∂(Measure.pi fun _ : Fin N × Fin M => Measure.dirac ())) (fun _ => Set.univ)
      (fun _ => 6 * 1 * BFY.NashApproximation.na_Gamma (1 / 2) (1 / 2) 0 0 1 1 T /
        √((M : ℝ) - 1)) (fun _ _ => false) := by
  classical
  have hz : ∀ w t, BFY.NashApproximation.na_traj BFY.NashApproximation.na_exModel false
      (fun _ => 0) w t = 0 := by
    intro w t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [BFY.NashApproximation.na_traj, ih]
      simp [BFY.NashApproximation.na_exModel]
  have hall : iIndepFun (fun (ij : Fin N × Fin M) (ω : Fin N × Fin M → Unit) => ω ij)
      (Measure.pi fun _ : Fin N × Fin M => Measure.dirac ()) :=
    iIndepFun_pi (X := fun _ (u : Unit) => u) fun _ => measurable_id.aemeasurable
  refine eq_9_28 (fun i => nmf_commPull BFY.NashApproximation.na_exModel i) (fun _ => Set.univ)
    (fun _ => false) (fun _ => Set.mem_univ _)
    (fun i => nmf_dtHyp_pull _ _ BFY.NashApproximation.na_dtHyp_example i _
      fun _ _ => Set.mem_univ _) hM (fun _ _ => 0) (fun i j ω => ω (i, j))
    (fun i j => measurable_pi_apply _)
    (fun i => hall.precomp (g := fun j : Fin M => (i, j)) fun a b h => (Prod.ext_iff.1 h).2)
    ?_ T ?_
  · intro i j t
    simp only [nmf_traj_pull, hz]
    simp [nmf_commPull, BFY.NashApproximation.na_exModel, BFY.NashApproximation.na_exK]
  · intro i j c _
    have h0 : ∀ w, BFY.NashApproximation.na_Jsingle (nmf_commPull
        BFY.NashApproximation.na_exModel i) (fun _ => false) (fun _ => 0) T w = 0 := by
      intro w
      simp [BFY.NashApproximation.na_Jsingle, nmf_commPull, BFY.NashApproximation.na_exModel]
    simp only [h0, integral_zero]
    refine integral_nonneg fun ω => ?_
    simp only [BFY.NashApproximation.na_Jsingle, nmf_commPull, BFY.NashApproximation.na_exModel]
    refine add_nonneg (Finset.sum_nonneg fun t _ => ?_) le_rfl
    split_ifs <;> norm_num

end BFY.NashMeanField
