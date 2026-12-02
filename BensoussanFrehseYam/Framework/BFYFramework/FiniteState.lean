/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYFramework.Abstract
import BFYFiniteStateMFG.Examples

/-!
# The finite-state model is an instance of the abstract framework

Bensoussan, Frehse and Yam (2013), Section 2.2, pp. 8–9, at level (a): the finite-state
continuous-time model of the tool project `FiniteStateMFG` (controlled jump rates `Q(x, m, v)`,
running cost `f`, terminal cost `h`; the state law solves the forward equation
`ṗ = p A_v(m̄)`) is an abstract mean field problem (`fw_fsmProblem`):

* `adm v m̄ p`: `p` is the law of the state under the feedback `v` against the frozen flow `m̄`
  (`BFY.FiniteStateMFG.fsm_IsLaw`) and the running cost is integrable on `[0, T]`;
* `J v m̄ p`: the finite-state cost (2.5), `BFY.FiniteStateMFG.fsm_cost`.

The finite-state notions are exactly the abstract ones: `fsm_IsMFG ↔ fw_IsMFG`
(`fw_fsm_isMFG_iff`), `fsm_IsMFTC ↔ fw_IsMFTC` (`fw_fsm_isMFTC_iff`), and the finite-state
best-response-and-law correspondence is the abstract one (`fw_fsm_mfgMap_eq`). Hence the
finite-state comparison `fsm_mftc_le_mfg` and fixed-point characterisation
`fsm_isMFG_iff_mem_mfgMap` (proved in `FiniteStateMFG`, imported, not re-proved) are the
instances of `fw_mftc_le_mfg` and `fw_isMFG_iff_mem_mfgMap` (`fw_fsm_mftc_le_mfg`,
`fw_fsm_isMFG_iff_mem_mfgMap`). The two-state congestion model of `FiniteStateMFG` gives an
abstract MFG equilibrium and an abstract MFTC optimum for every horizon and initial law
(`fw_fsm_twoState_exists`): the abstract definitions are not vacuous.
-/

namespace BFY.Framework

open MeasureTheory
open BFY.FiniteStateMFG SargentStachurski.ContinuousTime

variable {X V : Type*} [Fintype X]

/-- BFY, Section 2.2, pp. 8–9 [level (a)]: the finite-state model with horizon `T` and initial
law `m₀` as an abstract mean field problem: feedbacks `ℝ → X → V`, flows `ℝ → X → ℝ`. -/
noncomputable def fw_fsmProblem (Mo : fsm_Model X V) (T : ℝ) (m₀ : X → ℝ) :
    fw_Problem (ℝ → X → V) (ℝ → X → ℝ) where
  adm v mbar p := fsm_IsLaw Mo T m₀ mbar v p ∧
    IntervalIntegrable (fsm_runCost Mo mbar v p) volume 0 T
  J v mbar p := fsm_cost Mo T mbar v p

/-- BFY, (2.7)–(2.8), p. 8 [level (a)]: the finite-state MFG equilibrium of `FiniteStateMFG`
is the abstract one. -/
theorem fw_fsm_isMFG_iff (Mo : fsm_Model X V) (T : ℝ) (m₀ : X → ℝ) (vhat : ℝ → X → V)
    (mbar : ℝ → X → ℝ) :
    fsm_IsMFG Mo T m₀ vhat mbar ↔ fw_IsMFG (fw_fsmProblem Mo T m₀) vhat mbar :=
  ⟨fun ⟨h0, h1, h2⟩ => ⟨⟨h0, h1⟩, fun v p hp => h2 v p hp.1 hp.2⟩,
    fun ⟨⟨h0, h1⟩, h2⟩ => ⟨h0, h1, fun v p hp hi => h2 v p ⟨hp, hi⟩⟩⟩

/-- BFY, (2.9)–(2.12), pp. 8–9 [level (a)]: the finite-state optimal MFTC of `FiniteStateMFG`
is the abstract one. -/
theorem fw_fsm_isMFTC_iff (Mo : fsm_Model X V) (T : ℝ) (m₀ : X → ℝ) (vhat : ℝ → X → V)
    (mhat : ℝ → X → ℝ) :
    fsm_IsMFTC Mo T m₀ vhat mhat ↔ fw_IsMFTC (fw_fsmProblem Mo T m₀) vhat mhat :=
  ⟨fun ⟨h0, h1, h2⟩ => ⟨⟨h0, h1⟩, fun v p hp => h2 v p hp.1 hp.2⟩,
    fun ⟨⟨h0, h1⟩, h2⟩ => ⟨h0, h1, fun v p hp hi => h2 v p ⟨hp, hi⟩⟩⟩

/-- BFY, Section 2.2, p. 8 [level (a)]: the finite-state best-response-and-law correspondence
of `FiniteStateMFG` is the abstract one. -/
theorem fw_fsm_mfgMap_eq (Mo : fsm_Model X V) (T : ℝ) (m₀ : X → ℝ) (mbar : ℝ → X → ℝ) :
    fsm_mfgMap Mo T m₀ mbar = fw_mfgMap (fw_fsmProblem Mo T m₀) mbar := by
  ext p
  exact ⟨fun ⟨v, h0, h1, h2⟩ => ⟨v, ⟨h0, h1⟩, fun v' p' hp => h2 v' p' hp.1 hp.2⟩,
    fun ⟨v, ⟨h0, h1⟩, h2⟩ => ⟨v, h0, h1, fun v' p' hp hi => h2 v' p' ⟨hp, hi⟩⟩⟩

/-- BFY, (2.8) vs (2.12), p. 9 [level (a)]: the finite-state comparison
`BFY.FiniteStateMFG.fsm_mftc_le_mfg` obtained as an instance of `fw_mftc_le_mfg`. -/
theorem fw_fsm_mftc_le_mfg (Mo : fsm_Model X V) {T : ℝ} {m₀ : X → ℝ} {w vhat : ℝ → X → V}
    {mw mbar : ℝ → X → ℝ} (hw : fsm_IsMFTC Mo T m₀ w mw) (hv : fsm_IsMFG Mo T m₀ vhat mbar) :
    fsm_cost Mo T mw w mw ≤ fsm_cost Mo T mbar vhat mbar :=
  fw_mftc_le_mfg (fw_fsmProblem Mo T m₀) ((fw_fsm_isMFTC_iff Mo T m₀ w mw).1 hw)
    ((fw_fsm_isMFG_iff Mo T m₀ vhat mbar).1 hv)

/-- BFY, Section 2.2, p. 8 [level (a)]: the finite-state fixed-point characterisation
`BFY.FiniteStateMFG.fsm_isMFG_iff_mem_mfgMap` obtained as an instance of
`fw_isMFG_iff_mem_mfgMap`. -/
theorem fw_fsm_isMFG_iff_mem_mfgMap (Mo : fsm_Model X V) (T : ℝ) (m₀ : X → ℝ)
    (mbar : ℝ → X → ℝ) :
    (∃ vhat, fsm_IsMFG Mo T m₀ vhat mbar) ↔ mbar ∈ fsm_mfgMap Mo T m₀ mbar := by
  rw [fw_fsm_mfgMap_eq, ← fw_isMFG_iff_mem_mfgMap]
  exact exists_congr fun vhat => fw_fsm_isMFG_iff Mo T m₀ vhat mbar

/-- BFY, Section 2.2, pp. 8–9 [level (a)] (non-vacuity): in the two-state congestion model of
`FiniteStateMFG`, for every horizon `T ≥ 0` and initial law `m₀`, there are an abstract MFG
equilibrium and an abstract optimal MFTC, and the MFTC cost is at most the MFG cost. -/
theorem fw_fsm_twoState_exists {T : ℝ} (hT : 0 ≤ T) {m₀ : Fin 2 → ℝ} (hm₀ : IsDistribution m₀) :
    ∃ vhat mbar w mw, fw_IsMFG (fw_fsmProblem fsm_twoState T m₀) vhat mbar ∧
      fw_IsMFTC (fw_fsmProblem fsm_twoState T m₀) w mw ∧
      (fw_fsmProblem fsm_twoState T m₀).J w mw mw ≤
        (fw_fsmProblem fsm_twoState T m₀).J vhat mbar mbar := by
  obtain ⟨vhat, mbar, hv⟩ := fsm_twoState_mfg_exists hT hm₀
  obtain ⟨mw, hw⟩ := fsm_twoState_mftc hT hm₀
  have hv' := (fw_fsm_isMFG_iff _ T m₀ vhat mbar).1 hv
  have hw' := (fw_fsm_isMFTC_iff _ T m₀ _ mw).1 hw
  exact ⟨vhat, mbar, _, mw, hv', hw', fw_mftc_le_mfg _ hw' hv'⟩

end BFY.Framework
