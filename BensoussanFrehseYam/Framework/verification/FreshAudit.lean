import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import BFYFiniteStateMFG.Examples
import Monetarism.TidyR12SDEGBM
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Mean field games and mean field type control: the abstract definitions

Bensoussan, Frehse and Yam (2013), Chapter 1, pp. 1–6, and Section 2.2, pp. 8–9, with the
stochastic differential equation abstracted away.

A **mean field problem** (`fw_Problem V M`) has a set `V` of feedback controls, a set `M` of
flows (`t ↦ m(t)`, the "mean field term"), and

* a relation `adm v m p`: "`p` is the flow of laws of the state controlled by the feedback `v`
  when the mean field term is frozen at the flow `m`, and the resulting cost is well defined"
  (the SDE (2.3) solved with `m(·)` as a parameter, and the integrability that (2.6) secures);
* a cost `J v m p`: the objective (2.5) of `v` against the frozen flow `m` when the state has
  the laws `p`.

The two problems of Section 2.2:

* **mean field game** (2.7)–(2.8) (`fw_IsMFG v̂ m`): `m` is the law of the state under `v̂`
  against `m` itself, and `v̂` is optimal against the frozen `m`;
* **mean field type control** (2.9)–(2.12) (`fw_IsMFTC v̂ m̂`): `m̂` is a McKean–Vlasov law of
  `v̂` (the law of the state under `v̂` against itself), and `v̂` minimises the cost over all
  feedbacks `v`, each evaluated at its own McKean–Vlasov laws.

Results:

* the comparison after (2.12): **the optimal MFTC cost is at most the cost at any MFG
  equilibrium** (`fw_mftc_le_mfg`), the formal content of Chapter 1's "a control problem versus
  an equilibrium"; without a mean field interaction the two notions coincide
  (`fw_isMFG_iff_isMFTC_of_indep`);
* **MFG as a fixed point**: `m` is an equilibrium flow iff `m ∈ Φ(m)`, `Φ` the laws of the best
  responses to `m` (`fw_isMFG_iff_mem_mfgMap`, `fw_isMFG_iff_bestResponse`);
* **the book's functional form** (`fw_ofLaw`: a law map `law v m` and a cost `J(v, m)`), in
  which `fw_IsMFG` is literally (2.8) (`eq_2_8`), `fw_IsMFTC` is (2.12) (`eq_2_12`), and, when
  every feedback has exactly one McKean–Vlasov law `m_v`, (2.11) (`eq_2_11`);
* **a strict gap** (`fw_toy_*`): a congestion example where the unique MFG equilibrium costs `1`
  and the MFTC optimum costs `1/2`, so neither notion implies the other.

Departure: the book assumes (2.9)–(2.10) has a unique solution `m_v` for every `v`; the
relational form `adm` does not, and `eq_2_11` recovers the book's statement under uniqueness.
-/

namespace BFY.Framework

/-- BFY, Section 2.1–2.2, pp. 7–9 [level (a)]: an abstract mean field problem. `adm v m p`: `p`
is the law flow of the state under the feedback `v` against the frozen flow `m` (and the cost is
well defined); `J v m p`: the cost (2.5) of `v` against `m` when the state has the laws `p`. -/
structure fw_Problem (V M : Type*) where
  /-- The law relation: `p` is the law of the state under `v` against the frozen flow `m`. -/
  adm : V → M → M → Prop
  /-- The cost of `v` against the frozen flow `m` when the state has the laws `p`. -/
  J : V → M → M → ℝ

variable {V M : Type*}

/-- BFY, (2.7)–(2.8), p. 8 [level (a)]: `(v̂, m)` is a mean field game equilibrium: `m` is the
law of the state under `v̂` against `m`, and `v̂` is optimal against the frozen flow `m`. -/
def fw_IsMFG (Pb : fw_Problem V M) (vhat : V) (m : M) : Prop :=
  Pb.adm vhat m m ∧ ∀ v p, Pb.adm v m p → Pb.J vhat m m ≤ Pb.J v m p

/-- BFY, (2.9)–(2.12), pp. 8–9 [level (a)]: `v̂` with the McKean–Vlasov law `m̂` is an optimal
mean field type control: `m̂` is the law of the state under `v̂` against `m̂` itself, and every
feedback `v`, evaluated at any of its own McKean–Vlasov laws `p`, costs at least as much. -/
def fw_IsMFTC (Pb : fw_Problem V M) (vhat : V) (mhat : M) : Prop :=
  Pb.adm vhat mhat mhat ∧ ∀ v p, Pb.adm v p p → Pb.J vhat mhat mhat ≤ Pb.J v p p

/-- The best responses to the frozen flow `m`: feedbacks with a law against `m` that are
optimal against `m`. -/
def fw_bestResponse (Pb : fw_Problem V M) (m : M) : Set V :=
  {v | ∃ p, Pb.adm v m p ∧ ∀ v' p', Pb.adm v' m p' → Pb.J v m p ≤ Pb.J v' m p'}

/-- The best-response-and-law correspondence `Φ(m)`: the laws, against `m`, of the feedbacks
that are optimal against `m`. -/
def fw_mfgMap (Pb : fw_Problem V M) (m : M) : Set M :=
  {p | ∃ v, Pb.adm v m p ∧ ∀ v' p', Pb.adm v' m p' → Pb.J v m p ≤ Pb.J v' m p'}

/-- BFY, (2.8) vs (2.12), p. 9 [level (a)]: **the optimal MFTC cost is at most the cost at any
MFG equilibrium**: an equilibrium flow is a McKean–Vlasov law of its feedback, so the
equilibrium is one of the competitors in (2.12). -/
theorem fw_mftc_le_mfg (Pb : fw_Problem V M) {w vhat : V} {mw m : M}
    (hw : fw_IsMFTC Pb w mw) (hv : fw_IsMFG Pb vhat m) : Pb.J w mw mw ≤ Pb.J vhat m m :=
  hw.2 vhat m hv.1

/-- BFY, (2.8), (2.12), p. 9 [level (a)]: both problems require the first condition of (2.8)
and (2.12): the flow is the law of the state under the chosen feedback against itself. -/
theorem fw_adm_of_isMFG_or_isMFTC (Pb : fw_Problem V M) {vhat : V} {m : M}
    (h : fw_IsMFG Pb vhat m ∨ fw_IsMFTC Pb vhat m) : Pb.adm vhat m m :=
  h.elim (fun h => h.1) fun h => h.1

/-- BFY, p. 9 [level (a)]: "the difference takes place in the right-hand side": when neither the
law relation nor the cost depends on the frozen flow (no mean field interaction), a mean field
game equilibrium and an optimal mean field type control are the same thing. -/
theorem fw_isMFG_iff_isMFTC_of_indep (Pb : fw_Problem V M)
    (hadm : ∀ v m m' p, Pb.adm v m p ↔ Pb.adm v m' p) (hJ : ∀ v m m' p, Pb.J v m p = Pb.J v m' p)
    (vhat : V) (m : M) : fw_IsMFG Pb vhat m ↔ fw_IsMFTC Pb vhat m := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun v p hp => ?_⟩
    rw [hJ v p m p]
    exact h1 v p ((hadm v p m p).1 hp)
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun v p hp => ?_⟩
    rw [← hJ v p m p]
    exact h1 v p ((hadm v m p p).1 hp)

/-- BFY, Section 2.2, p. 8 [level (a)]: **an MFG equilibrium is a fixed point of best response
composed with the law**: `m` is an equilibrium flow iff `m ∈ Φ(m)`. -/
theorem fw_isMFG_iff_mem_mfgMap (Pb : fw_Problem V M) (m : M) :
    (∃ vhat, fw_IsMFG Pb vhat m) ↔ m ∈ fw_mfgMap Pb m :=
  ⟨fun ⟨vhat, h⟩ => ⟨vhat, h⟩, fun ⟨vhat, h⟩ => ⟨vhat, h⟩⟩

/-- BFY, Section 2.2, p. 8 [level (a)]: when the law against a frozen flow is unique, `(v̂, m)`
is an MFG equilibrium iff `v̂` is a best response to `m` whose law against `m` is `m`. -/
theorem fw_isMFG_iff_bestResponse (Pb : fw_Problem V M)
    (huniq : ∀ v m p p', Pb.adm v m p → Pb.adm v m p' → p = p') (vhat : V) (m : M) :
    fw_IsMFG Pb vhat m ↔ vhat ∈ fw_bestResponse Pb m ∧ Pb.adm vhat m m := by
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨⟨m, h0, h1⟩, h0⟩
  · rintro ⟨⟨p, hp, h1⟩, h0⟩
    obtain rfl := huniq vhat m p m hp h0
    exact ⟨h0, h1⟩

/-! ## The book's functional form: a law map and a cost `J(v, m)` -/

/-- BFY, (2.3), (2.5), pp. 7–8 [level (a)]: the problem of a law map `law v m` (the law flow of
the state under `v` against the frozen flow `m`) and a cost `J(v, m)`, as in the book, where
the SDE has a unique solution and the cost depends on `(v, m)` only. -/
def fw_ofLaw (law : V → M → M) (cost : V → M → ℝ) : fw_Problem V M where
  adm v m p := p = law v m
  J v m _ := cost v m

/-- BFY, (2.7)–(2.8), p. 8 [level (a)]: in the functional form, `(v̂, m)` is an MFG
equilibrium iff `m = law(v̂, m)` and `J(v̂, m) ≤ J(v, m)` for every `v`, which is (2.8). -/
theorem eq_2_8 (law : V → M → M) (cost : V → M → ℝ) (vhat : V) (m : M) :
    fw_IsMFG (fw_ofLaw law cost) vhat m ↔ m = law vhat m ∧ ∀ v, cost vhat m ≤ cost v m := by
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0, fun v => h1 v (law v m) rfl⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0, fun v _ _ => h1 v⟩

/-- BFY, (2.12), p. 9 [level (a)]: in the functional form, `v̂` with the McKean–Vlasov law `m`
is an optimal MFTC iff `m = law(v̂, m)` and `J(v̂, m) ≤ J(v, p)` for every `v` and every
McKean–Vlasov law `p = law(v, p)` of `v`, which is (2.12). -/
theorem eq_2_12 (law : V → M → M) (cost : V → M → ℝ) (vhat : V) (m : M) :
    fw_IsMFTC (fw_ofLaw law cost) vhat m ↔
      m = law vhat m ∧ ∀ v p, p = law v p → cost vhat m ≤ cost v p :=
  Iff.rfl

/-- BFY, (2.9)–(2.11), pp. 8–9 [level (a)]: when every feedback `v` has exactly one
McKean–Vlasov law `m_v` (the fixed points of `law v` are `{m_v}`, as the book assumes for
(2.9)–(2.10)), `v̂` is an optimal MFTC iff `J(v̂, m_v̂) ≤ J(v, m_v)` for every `v`, which is
(2.11). -/
theorem eq_2_11 (law : V → M → M) (cost : V → M → ℝ) (mv : V → M)
    (hmv : ∀ v p, p = law v p ↔ p = mv v) (vhat : V) :
    fw_IsMFTC (fw_ofLaw law cost) vhat (mv vhat) ↔ ∀ v, cost vhat (mv vhat) ≤ cost v (mv v) := by
  rw [eq_2_12]
  constructor
  · rintro ⟨-, h1⟩ v
    exact h1 v (mv v) ((hmv v (mv v)).2 rfl)
  · intro h
    refine ⟨(hmv vhat (mv vhat)).2 rfl, fun v p hp => ?_⟩
    rw [(hmv v p).1 hp]
    exact h v

/-! ## A strict gap: congestion -/

/-- The congestion example: controls and flows are real numbers, the state law equals the
control, `law(v, m) = v`, and the cost is `J(v, m) = (v − 1)² + m²` (a private target `1` and a
congestion cost of the population). -/
def fw_toy : fw_Problem ℝ ℝ := fw_ofLaw (fun v _ => v) fun v m => (v - 1) ^ 2 + m ^ 2

/-- In the congestion example `(1, 1)` is a mean field game equilibrium, with cost `1`. -/
theorem fw_toy_isMFG : fw_IsMFG fw_toy 1 1 ∧ fw_toy.J 1 1 1 = 1 := by
  refine ⟨(eq_2_8 _ _ 1 1).2 ⟨rfl, fun v => ?_⟩, by norm_num [fw_toy, fw_ofLaw]⟩
  nlinarith [sq_nonneg (v - 1)]

/-- In the congestion example the MFG equilibrium is unique. -/
theorem fw_toy_isMFG_unique {vhat m : ℝ} (h : fw_IsMFG fw_toy vhat m) : vhat = 1 ∧ m = 1 := by
  obtain ⟨h0, h1⟩ := (eq_2_8 _ _ vhat m).1 h
  have h2 := h1 1
  have hv : vhat = 1 := by nlinarith [sq_nonneg (vhat - 1)]
  exact ⟨hv, h0.trans hv⟩

/-- In the congestion example `v̂ = 1/2` with its McKean–Vlasov law `1/2` is the optimal mean
field type control, with cost `1/2`. -/
theorem fw_toy_isMFTC :
    fw_IsMFTC fw_toy (1 / 2) (1 / 2) ∧ fw_toy.J (1 / 2) (1 / 2) (1 / 2) = 1 / 2 := by
  refine ⟨⟨rfl, fun v p hp => ?_⟩, by norm_num [fw_toy, fw_ofLaw]⟩
  have hp' : p = v := hp
  subst hp'
  simp only [fw_toy, fw_ofLaw]
  nlinarith [sq_nonneg (p - 1 / 2)]

/-- BFY, (2.8) vs (2.12), p. 9 [level (a)]: **the two notions differ**: in the congestion
example the MFTC optimum costs strictly less than the MFG equilibrium (`1/2 < 1`), the
equilibrium is not an optimal MFTC, and the MFTC optimum is not an equilibrium. -/
theorem fw_toy_gap : fw_toy.J (1 / 2) (1 / 2) (1 / 2) < fw_toy.J 1 1 1 ∧
    ¬ fw_IsMFTC fw_toy 1 1 ∧ ¬ fw_IsMFG fw_toy (1 / 2) (1 / 2) := by
  refine ⟨by rw [fw_toy_isMFTC.2, fw_toy_isMFG.2]; norm_num, fun h => ?_, fun h => ?_⟩
  · have h2 := h.2 (1 / 2) (1 / 2) rfl
    simp only [fw_toy, fw_ofLaw] at h2
    norm_num at h2
  · have := (fw_toy_isMFG_unique h).1
    norm_num at this

end BFY.Framework

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The diffusion model (2.1)–(2.6) in dimension one

Bensoussan, Frehse and Yam (2013), Section 2.1, pp. 7–8, and Section 2.2, pp. 8–9, at
level (b), for a scalar state (`n = 1`) and a scalar control (`d = 1`), with the scalar SDE theory
of the `Monetarism` library (`Cochrane.Monetarism.TidyR12SDEExist.sde_existsUnique`: Picard
iteration in mean square for one Brownian motion).

* The data (2.1): `fw_ScalarModel Mf`: drift `g(x, m, v)`, volatility `σ(x)`, running cost
  `f(x, m, v)`, terminal cost `h(x, m)`, with the mean field argument `m` in an arbitrary type
  `Mf` (densities, measures, moments, ...).
* The coefficient conditions (2.2), (2.4), (2.6) (`fw_CoeffAssumptions`): `g` Lipschitz in
  `(x, v)` uniformly in `m` and of linear growth, `σ` Lipschitz, bounded, with bounded inverse;
  the feedback (`fw_FeedbackAssumptions`): Lipschitz in `x`, bounded at `x = 0`, and the drift
  along the frozen flow `t ↦ g(x, m(t), v(t, x))` continuous in `t` (in the form the scalar SDE
  theory needs).
* **(2.3) is well posed** (`eq_2_3`): for a Brownian motion with an admissible filtration and a
  square-integrable `𝓕₀`-measurable initial state `ξ` (hence independent of the Wiener
  increments), there is a mean-square continuous solution, unique a.s. at every `t ∈ [0, T]`.
  Hence the **law flow** `p(t) = law(x(t))` of the state under `v` against the frozen flow `m`
  exists and is unique on `[0, T]` (`fw_lawFlow_existsUnique`), with `p(0) = law(ξ)`, the `m₀` of
  the book (`fw_lawFlow_zero`).
* **The cost (2.5) is well defined under (2.6)** (`eq_2_5`): with `f, h` measurable of quadratic
  growth, the second moments `E[x(t)²]` are bounded on `[0, T]`
  (`Cochrane.Monetarism.TidyR12SDETools.exists_bound_integral_sq_ms`), so for every `t ∈ [0, T]`
  the running cost `x ↦ f(x, m(t), v(t, x))` is integrable for the law `p(t)` with
  `|E f| ≤ C` uniformly, the terminal cost is integrable, and `|J| ≤ CT + C`. Written in law form,
  `J = ∫₀ᵀ ∫ f(x, m(t), v(t, x)) p(t)(dx) dt + ∫ h(x, m(T)) p(T)(dx)` (`fw_cost`); the running
  cost is interval integrable as soon as it is measurable in `t`
  (`fw_runCost_intervalIntegrable`).
* **The diffusion problem as an abstract problem** (`fw_diffProblem`): flows of laws
  `ℝ → Measure ℝ`, `m(t)` entering `g, f, h` as a measure; `fw_IsMFG` is then (2.7)–(2.8) and
  `fw_IsMFTC` is (2.9)–(2.12) for `n = 1`, and the comparison `fw_mftc_le_mfg` applies
  (`fw_diff_mftc_le_mfg`).
* **Correction** (the "differentiable" of (2.4)): differentiability with linear growth does not
  give the Lipschitz condition of the existence theorem the text invokes: `x ↦ x sin x` is
  differentiable, `|x sin x| ≤ |x|`, and is not Lipschitz, so it is not an admissible
  coefficient (`fw_xsin_not_lipschitz`, `fw_xsin_not_sdeCoeff`). We assume Lipschitz.

Departures: the running cost is written `∫₀ᵀ E[f] dt` (the Fubini form of `E ∫₀ᵀ f dt`), since a
mean-square continuous solution carries no joint measurability in `(t, ω)`; the feedback and
the frozen flow enter the drift continuously in `t` (the book only asks measurability in `t`),
because the scalar SDE theory used requires time continuity.
-/

namespace BFY.Framework

open MeasureTheory ProbabilityTheory
open Cochrane.Monetarism.TidyR7ItoIntegral Cochrane.Monetarism.TidyR7ItoProducts
  Cochrane.Monetarism.TidyR7ItoUnbounded Cochrane.Monetarism.TidyR7BrownianQV
  Cochrane.Monetarism.TidyR12SDEPicard Cochrane.Monetarism.TidyR12SDEExist
  Cochrane.Monetarism.TidyR12SDETools
open scoped NNReal ENNReal

/-- BFY, (2.1), p. 7 [level (b)]: the data of the diffusion model with a scalar state and a
scalar control: drift `g(x, m, v)`, volatility `σ(x)` (`sig`), running cost `f(x, m, v)` and
terminal cost `h(x, m)`; the mean field argument `m` lives in a type `Mf`. -/
structure fw_ScalarModel (Mf : Type*) where
  /-- The drift `g(x, m, v)`. -/
  g : ℝ → Mf → ℝ → ℝ
  /-- The volatility `σ(x)`. -/
  sig : ℝ → ℝ
  /-- The running cost `f(x, m, v)`. -/
  f : ℝ → Mf → ℝ → ℝ
  /-- The terminal cost `h(x, m)`. -/
  h : ℝ → Mf → ℝ

variable {Mf : Type*}

/-- BFY, (2.2), (2.4), (2.6), pp. 7–8 [level (b)]: the coefficient conditions, with the
"differentiable" of (2.4) replaced by Lipschitz: `g` is `L`-Lipschitz in `(x, v)` uniformly in
`m` and has linear growth; `σ` is `L`-Lipschitz, bounded by `K`, with `|σ⁻¹| ≤ K`. -/
structure fw_CoeffAssumptions (Mo : fw_ScalarModel Mf) (L K : ℝ) : Prop where
  /-- The Lipschitz constant is nonnegative. -/
  L_nonneg : 0 ≤ L
  /-- `g` is Lipschitz in `(x, v)`, uniformly in `m` ((2.4), corrected). -/
  g_lip : ∀ x x' μ w w', |Mo.g x μ w - Mo.g x' μ w'| ≤ L * (|x - x'| + |w - w'|)
  /-- `g` has linear growth in `(x, v)` ((2.6)). -/
  g_growth : ∀ x μ w, |Mo.g x μ w| ≤ K * (1 + |x| + |w|)
  /-- `σ` is Lipschitz ((2.4), corrected). -/
  sig_lip : ∀ x y, |Mo.sig x - Mo.sig y| ≤ L * |x - y|
  /-- `σ` is bounded ((2.2)). -/
  sig_bdd : ∀ x, |Mo.sig x| ≤ K
  /-- `σ⁻¹` is bounded ((2.2)). -/
  sig_inv_bdd : ∀ x, 1 ≤ K * |Mo.sig x|

variable (Mo : fw_ScalarModel Mf) (m : ℝ → Mf) (v : ℝ → ℝ → ℝ) (T Lv Kv : ℝ) in
/-- BFY, (2.3)–(2.4), pp. 7–8 [level (b)]: the conditions on a feedback `v(t, x)` against the
frozen flow `m(·)` on `[0, T]`: `v(t, ·)` is `Lv`-Lipschitz, `|v(t, 0)| ≤ Kv`, and the drift
`t ↦ g(x, m(t), v(t, x))` is uniformly continuous in `t` with modulus growing like `1 + |x|`. -/
structure fw_FeedbackAssumptions : Prop where
  /-- The feedback is Lipschitz in the state. -/
  lip : ∀ t ∈ Set.Icc 0 T, ∀ x x', |v t x - v t x'| ≤ Lv * |x - x'|
  /-- The feedback is bounded at the origin. -/
  bound0 : ∀ t ∈ Set.Icc 0 T, |v t 0| ≤ Kv
  /-- The drift along the frozen flow is continuous in time. -/
  time : ∀ ε > 0, ∃ δ > 0, ∀ u ∈ Set.Icc 0 T, ∀ u' ∈ Set.Icc 0 T, |u - u'| ≤ δ → ∀ x,
    |Mo.g x (m u) (v u x) - Mo.g x (m u') (v u' x)| ≤ ε * (1 + |x|)

/-- The drift of (2.3) along the frozen flow `m` under the feedback `v`:
`(t, x) ↦ g(x, m(t), v(t, x))`. -/
def fw_drift (Mo : fw_ScalarModel Mf) (m : ℝ → Mf) (v : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t x => Mo.g x (m t) (v t x)

/-- The volatility of (2.3), `(t, x) ↦ σ(x)`. -/
def fw_vol (Mo : fw_ScalarModel Mf) : ℝ → ℝ → ℝ := fun _ x => Mo.sig x

/-- BFY, (2.3)–(2.4), p. 8 [level (b)]: under the coefficient and feedback conditions the drift
of (2.3) is an admissible SDE coefficient on `[0, T]` (Lipschitz with constant `L(1 + Lv)`,
`|b(t, 0)| ≤ K(1 + Kv)`, continuous in `t`). -/
theorem fw_drift_sdeCoeff {Mo : fw_ScalarModel Mf} {m : ℝ → Mf} {v : ℝ → ℝ → ℝ}
    {T L K Lv Kv : ℝ} (hA : fw_CoeffAssumptions Mo L K)
    (hv : fw_FeedbackAssumptions Mo m v T Lv Kv) :
    SDECoeff (fw_drift Mo m v) 0 T (L * (1 + Lv)) (K * (1 + Kv)) where
  lip u hu x y := by
    have h1 := hA.g_lip x y (m u) (v u x) (v u y)
    have h2 := hv.lip u hu x y
    have h3 : L * (|x - y| + |v u x - v u y|) ≤ L * (|x - y| + Lv * |x - y|) :=
      mul_le_mul_of_nonneg_left (by linarith) hA.L_nonneg
    have h4 : L * (|x - y| + Lv * |x - y|) = L * (1 + Lv) * |x - y| := by ring
    simp only [fw_drift]
    linarith
  bound0 u hu := by
    have hK : 0 ≤ K := (abs_nonneg _).trans (hA.sig_bdd 0)
    have h1 := hA.g_growth 0 (m u) (v u 0)
    have h2 := hv.bound0 u hu
    rw [abs_zero, add_zero] at h1
    simp only [fw_drift]
    calc _ ≤ K * (1 + |v u 0|) := h1
      _ ≤ K * (1 + Kv) := mul_le_mul_of_nonneg_left (by linarith) hK
  time := hv.time

/-- BFY, (2.2), (2.4), pp. 7–8 [level (b)]: the volatility of (2.3) is an admissible SDE
coefficient (`L`-Lipschitz, `|σ(0)| ≤ K`, constant in time). -/
theorem fw_vol_sdeCoeff {Mo : fw_ScalarModel Mf} {L K : ℝ} (hA : fw_CoeffAssumptions Mo L K)
    (T : ℝ) : SDECoeff (fw_vol Mo) 0 T L K where
  lip _ _ x y := hA.sig_lip x y
  bound0 _ _ := hA.sig_bdd 0
  time ε hε := ⟨1, one_pos, fun _ _ _ _ _ x => by
    simp only [fw_vol, sub_self, abs_zero]
    exact mul_nonneg hε.le (by positivity)⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- BFY, (2.3), p. 7 [level (b)]: `X` is a mean-square continuous solution on `[0, T]` of
`dx = g(x, m(t), v(t, x)) dt + σ(x) dw`, `x(0) = ξ`. -/
def fw_IsSolution (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) (W : ℝ≥0 → Ω → ℝ)
    (Mo : fw_ScalarModel Mf) (m : ℝ → Mf) (v : ℝ → ℝ → ℝ) (ξ : Ω → ℝ) (T : ℝ)
    (X : ℝ → Ω → ℝ) : Prop :=
  MSIntegrand P 𝓕 X 0 T ∧ X 0 =ᵐ[P] ξ ∧
    ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω => ξ ω
      + dtInt P 𝓕 (fun u ω => fw_drift Mo m v u (X u ω)) 0 t ω
      + itoInt P 𝓕 W (fun u ω => fw_vol Mo u (X u ω)) 0 t ω

variable {P : Measure Ω} {𝓕 : Filtration ℝ mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- BFY, (2.3)–(2.4), pp. 7–8 [level (b)]: **the state equation is well posed** for `n = 1`:
with the mean field term frozen at the flow `m(·)` and a Lipschitz feedback, (2.3) has a
mean-square continuous solution on `[0, T]`, and every mean-square continuous solution agrees
with it a.s. at every `t ∈ [0, T]` (`Cochrane.Monetarism.TidyR12SDEExist.sde_existsUnique`). -/
theorem eq_2_3 (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {Mo : fw_ScalarModel Mf} {m : ℝ → Mf} {v : ℝ → ℝ → ℝ}
    {T L K Lv Kv : ℝ} (hT : 0 ≤ T) (hA : fw_CoeffAssumptions Mo L K)
    (hv : fw_FeedbackAssumptions Mo m v T Lv Kv) {ξ : Ω → ℝ} (hξ2 : MemLp ξ 2 P)
    (hξ : StronglyMeasurable[𝓕 0] ξ) :
    ∃ X, fw_IsSolution P 𝓕 W Mo m v ξ T X ∧
      ∀ Y, fw_IsSolution P 𝓕 W Mo m v ξ T Y → ∀ t ∈ Set.Icc 0 T, Y t =ᵐ[P] X t := by
  obtain ⟨X, h1, h2, h3, h4⟩ := sde_existsUnique hB hW h𝓕 le_rfl hT
    (Cochrane.Monetarism.TidyR12SDEGBM.SDECoeff.mono_lip (fw_drift_sdeCoeff hA hv)
      (le_max_left _ L))
    (Cochrane.Monetarism.TidyR12SDEGBM.SDECoeff.mono_lip (fw_vol_sdeCoeff hA T)
      (le_max_right (L * (1 + Lv)) _)) hξ2 hξ
  exact ⟨X, ⟨h1, h2, h3⟩, fun Y hY => h4 Y hY.1 hY.2.2⟩

/-- BFY, (2.3), p. 7, and (2.8), p. 8 [level (b)]: `p` is the law flow of the state under the
feedback `v` against the frozen flow `m`: `p(t) = law(x(t))` on `[0, T]` for a solution `x`
of (2.3). -/
def fw_IsLawFlow (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) (W : ℝ≥0 → Ω → ℝ)
    (Mo : fw_ScalarModel Mf) (T : ℝ) (ξ : Ω → ℝ) (m : ℝ → Mf) (v : ℝ → ℝ → ℝ)
    (p : ℝ → Measure ℝ) : Prop :=
  ∃ X, fw_IsSolution P 𝓕 W Mo m v ξ T X ∧ ∀ t ∈ Set.Icc 0 T, p t = P.map (X t)

/-- BFY, (2.3)–(2.4), p. 8 [level (b)]: under the conditions of `eq_2_3` the law flow of the
state against the frozen flow exists and is unique on `[0, T]`. -/
theorem fw_lawFlow_existsUnique (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) {Mo : fw_ScalarModel Mf} {m : ℝ → Mf} {v : ℝ → ℝ → ℝ}
    {T L K Lv Kv : ℝ} (hT : 0 ≤ T) (hA : fw_CoeffAssumptions Mo L K)
    (hv : fw_FeedbackAssumptions Mo m v T Lv Kv) {ξ : Ω → ℝ} (hξ2 : MemLp ξ 2 P)
    (hξ : StronglyMeasurable[𝓕 0] ξ) :
    (∃ p, fw_IsLawFlow P 𝓕 W Mo T ξ m v p) ∧ ∀ p p', fw_IsLawFlow P 𝓕 W Mo T ξ m v p →
      fw_IsLawFlow P 𝓕 W Mo T ξ m v p' → ∀ t ∈ Set.Icc 0 T, p t = p' t := by
  obtain ⟨X, hX, hu⟩ := eq_2_3 hB hW h𝓕 hT hA hv hξ2 hξ
  refine ⟨⟨fun t => P.map (X t), X, hX, fun _ _ => rfl⟩, ?_⟩
  rintro p p' ⟨Y, hY, hp⟩ ⟨Y', hY', hp'⟩ t ht
  rw [hp t ht, hp' t ht, Measure.map_congr (hu Y hY t ht), Measure.map_congr (hu Y' hY' t ht)]

/-- BFY, p. 8 [level (b)]: the law flow starts at the law of the initial state,
`p(0) = law(x₀) = m₀`. -/
theorem fw_lawFlow_zero {Mo : fw_ScalarModel Mf} {m : ℝ → Mf} {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) {ξ : Ω → ℝ} {p : ℝ → Measure ℝ} (hp : fw_IsLawFlow P 𝓕 W Mo T ξ m v p) :
    p 0 = P.map ξ := by
  obtain ⟨X, hX, hpX⟩ := hp
  rw [hpX 0 ⟨le_rfl, hT⟩, Measure.map_congr hX.2.1]

/-- BFY, (2.6), p. 8 [level (b)]: the cost conditions: `f` and `h` are measurable in the state
(and control) and have quadratic growth with constant `K`. -/
structure fw_CostAssumptions (Mo : fw_ScalarModel Mf) (K : ℝ) : Prop where
  /-- `f(·, m, ·)` is measurable. -/
  f_meas : ∀ μ, Measurable fun q : ℝ × ℝ => Mo.f q.1 μ q.2
  /-- `h(·, m)` is measurable. -/
  h_meas : ∀ μ, Measurable fun x => Mo.h x μ
  /-- `f` has quadratic growth in `(x, v)`. -/
  f_growth : ∀ x μ w, |Mo.f x μ w| ≤ K * (1 + x ^ 2 + w ^ 2)
  /-- `h` has quadratic growth in `x`. -/
  h_growth : ∀ x μ, |Mo.h x μ| ≤ K * (1 + x ^ 2)

/-- The running cost at time `t` in law form, `∫ f(x, m(t), v(t, x)) p(t)(dx)`. -/
noncomputable def fw_runCost (Mo : fw_ScalarModel Mf) (m : ℝ → Mf) (v : ℝ → ℝ → ℝ)
    (p : ℝ → Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x, Mo.f x (m t) (v t x) ∂(p t)

/-- BFY, (2.5), p. 8 [level (b)]: the cost of the feedback `v` against the frozen flow `m` when
the state has the law flow `p`:
`J = ∫₀ᵀ ∫ f(x, m(t), v(t, x)) p(t)(dx) dt + ∫ h(x, m(T)) p(T)(dx)`. -/
noncomputable def fw_cost (Mo : fw_ScalarModel Mf) (T : ℝ) (m : ℝ → Mf) (v : ℝ → ℝ → ℝ)
    (p : ℝ → Measure ℝ) : ℝ :=
  (∫ t in (0)..T, fw_runCost Mo m v p t) + ∫ x, Mo.h x (m T) ∂(p T)

/-- The squared feedback is controlled by the state: `v(t, x)² ≤ 2Kv² + 2Lv²x²`. -/
theorem fw_feedback_sq_le {Mo : fw_ScalarModel Mf} {m : ℝ → Mf} {v : ℝ → ℝ → ℝ}
    {T Lv Kv : ℝ} (hv : fw_FeedbackAssumptions Mo m v T Lv Kv) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (x : ℝ) : v t x ^ 2 ≤ 2 * Kv ^ 2 + 2 * Lv ^ 2 * x ^ 2 := by
  have h1 := hv.lip t ht x 0
  have h2 := hv.bound0 t ht
  rw [sub_zero] at h1
  have h3 : |v t x| ≤ Kv + Lv * |x| := by
    have := abs_sub_abs_le_abs_sub (v t x) (v t 0)
    linarith
  have h4 : |v t x| ^ 2 ≤ (Kv + Lv * |x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [sq_abs] at h4
  have h5 : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith [sq_nonneg (Kv - Lv * |x|)]

/-- BFY, (2.5)–(2.6), p. 8 [level (b)]: **the cost is well defined under the growth condition
(2.6)**. Along a law flow of (2.3) against the frozen flow `m`, there is a `C` such that, for
every `t ∈ [0, T]`, the running cost `x ↦ f(x, m(t), v(t, x))` is `p(t)`-integrable with
`|∫ f dp(t)| ≤ C`; the terminal cost is `p(T)`-integrable with `|∫ h dp(T)| ≤ C`; and
`|J| ≤ CT + C`. The proof bounds `f` by `K(1 + 2Kv²) + K(1 + 2Lv²)x²` and uses the bound on the
second moments `E[x(t)²]` on `[0, T]`. -/
theorem eq_2_5 [IsProbabilityMeasure P] {Mo : fw_ScalarModel Mf} {m : ℝ → Mf}
    {v : ℝ → ℝ → ℝ} {T Lv Kv Kc : ℝ} (hT : 0 ≤ T) (hv : fw_FeedbackAssumptions Mo m v T Lv Kv)
    (hC : fw_CostAssumptions Mo Kc) {ξ : Ω → ℝ} {p : ℝ → Measure ℝ}
    (hp : fw_IsLawFlow P 𝓕 W Mo T ξ m v p) :
    ∃ C, (∀ t ∈ Set.Icc 0 T, Integrable (fun x => Mo.f x (m t) (v t x)) (p t) ∧
      |fw_runCost Mo m v p t| ≤ C) ∧ Integrable (fun x => Mo.h x (m T)) (p T) ∧
      |∫ x, Mo.h x (m T) ∂(p T)| ≤ C ∧ |fw_cost Mo T m v p| ≤ C * T + C := by
  obtain ⟨X, hX, hpX⟩ := hp
  obtain ⟨Cm, hCm0, hCm⟩ := exists_bound_integral_sq_ms hX.1
  have hKc : 0 ≤ Kc := by
    have := hC.h_growth 0 (m 0)
    nlinarith [abs_nonneg (Mo.h 0 (m 0))]
  set C := Kc * (1 + 2 * Kv ^ 2) + Kc * (1 + 2 * Lv ^ 2) * Cm with hCdef
  have hrun : ∀ t ∈ Set.Icc 0 T, Integrable (fun x => Mo.f x (m t) (v t x)) (p t) ∧
      |fw_runCost Mo m v p t| ≤ C := by
    intro t ht
    have hY2 : MemLp (X t) 2 P := hX.1.memLp t ht
    have hYm : Measurable (X t) := hX.1.measurable ht
    have hvc : Continuous (v t) := by
      refine (LipschitzWith.of_dist_le_mul (K := Lv.toNNReal) fun x y => ?_).continuous
      rw [Real.dist_eq, Real.dist_eq]
      exact (hv.lip t ht x y).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal Lv) (abs_nonneg _))
    have hFm : Measurable fun x => Mo.f x (m t) (v t x) :=
      (hC.f_meas (m t)).comp (measurable_id.prodMk hvc.measurable)
    set gb : Ω → ℝ := fun ω => Kc * (1 + 2 * Kv ^ 2) + Kc * (1 + 2 * Lv ^ 2) * X t ω ^ 2
      with hgb
    have hgi : Integrable gb P := (integrable_const _).add (hY2.integrable_sq.const_mul _)
    have hpt : ∀ ω, |Mo.f (X t ω) (m t) (v t (X t ω))| ≤ gb ω := by
      intro ω
      have h1 := hC.f_growth (X t ω) (m t) (v t (X t ω))
      have h2 := fw_feedback_sq_le hv ht (X t ω)
      have h3 : Kc * (1 + X t ω ^ 2 + v t (X t ω) ^ 2) ≤
          Kc * (1 + X t ω ^ 2 + (2 * Kv ^ 2 + 2 * Lv ^ 2 * X t ω ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hKc
      simp only [hgb]
      linarith
    have hcomp : Integrable (fun ω => Mo.f (X t ω) (m t) (v t (X t ω))) P :=
      hgi.mono' (hFm.comp hYm).aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hpt ω)
    have hint : Integrable (fun x => Mo.f x (m t) (v t x)) (P.map (X t)) :=
      (integrable_map_measure hFm.aestronglyMeasurable hYm.aemeasurable).2 hcomp
    refine ⟨by rw [hpX t ht]; exact hint, ?_⟩
    have heq : fw_runCost Mo m v p t = ∫ ω, Mo.f (X t ω) (m t) (v t (X t ω)) ∂P := by
      simp only [fw_runCost]
      rw [hpX t ht, integral_map hYm.aemeasurable hFm.aestronglyMeasurable]
    have hgint : ∫ ω, gb ω ∂P = Kc * (1 + 2 * Kv ^ 2) + Kc * (1 + 2 * Lv ^ 2) *
        ∫ ω, X t ω ^ 2 ∂P := by
      simp only [hgb]
      rw [integral_add (integrable_const _) (hY2.integrable_sq.const_mul _), integral_const,
        integral_const_mul]
      simp
    have hcoef : 0 ≤ Kc * (1 + 2 * Lv ^ 2) := by positivity
    rw [heq]
    calc |∫ ω, Mo.f (X t ω) (m t) (v t (X t ω)) ∂P|
        ≤ ∫ ω, |Mo.f (X t ω) (m t) (v t (X t ω))| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, gb ω ∂P := integral_mono hcomp.abs hgi hpt
      _ ≤ C := by
          rw [hgint, hCdef]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hCm t ht) hcoef)
  have hTm : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have hterm : Integrable (fun x => Mo.h x (m T)) (p T) ∧ |∫ x, Mo.h x (m T) ∂(p T)| ≤ C := by
    have hY2 : MemLp (X T) 2 P := hX.1.memLp T hTm
    have hYm : Measurable (X T) := hX.1.measurable hTm
    have hHm : Measurable fun x => Mo.h x (m T) := hC.h_meas (m T)
    have hgi : Integrable (fun ω => Kc + Kc * X T ω ^ 2) P :=
      (integrable_const _).add (hY2.integrable_sq.const_mul _)
    have hpt : ∀ ω, |Mo.h (X T ω) (m T)| ≤ Kc + Kc * X T ω ^ 2 := by
      intro ω
      have := hC.h_growth (X T ω) (m T)
      linarith
    have hcomp : Integrable (fun ω => Mo.h (X T ω) (m T)) P :=
      hgi.mono' (hHm.comp hYm).aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hpt ω)
    have hint : Integrable (fun x => Mo.h x (m T)) (P.map (X T)) :=
      (integrable_map_measure hHm.aestronglyMeasurable hYm.aemeasurable).2 hcomp
    refine ⟨by rw [hpX T hTm]; exact hint, ?_⟩
    rw [hpX T hTm, integral_map hYm.aemeasurable hHm.aestronglyMeasurable]
    have hgint : ∫ ω, (Kc + Kc * X T ω ^ 2) ∂P = Kc + Kc * ∫ ω, X T ω ^ 2 ∂P := by
      rw [integral_add (integrable_const _) (hY2.integrable_sq.const_mul _), integral_const,
        integral_const_mul]
      simp
    have hb : Kc + Kc * Cm ≤ C := by
      rw [hCdef]
      have : 0 ≤ Kc * (2 * Kv ^ 2) := by positivity
      have : 0 ≤ Kc * (2 * Lv ^ 2) * Cm := by positivity
      nlinarith
    calc |∫ ω, Mo.h (X T ω) (m T) ∂P| ≤ ∫ ω, |Mo.h (X T ω) (m T)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (Kc + Kc * X T ω ^ 2) ∂P := integral_mono hcomp.abs hgi hpt
      _ ≤ Kc + Kc * Cm := by
          rw [hgint]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hCm T hTm) hKc)
      _ ≤ C := hb
  refine ⟨C, hrun, hterm.1, hterm.2, ?_⟩
  have hI : ‖∫ t in (0)..T, fw_runCost Mo m v p t‖ ≤ C * |T - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [Set.uIoc_of_le hT] at ht
      rw [Real.norm_eq_abs]
      exact (hrun t ⟨ht.1.le, ht.2⟩).2
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT] at hI
  simp only [fw_cost]
  calc |(∫ t in (0)..T, fw_runCost Mo m v p t) + ∫ x, Mo.h x (m T) ∂(p T)|
      ≤ |∫ t in (0)..T, fw_runCost Mo m v p t| + |∫ x, Mo.h x (m T) ∂(p T)| := abs_add_le _ _
    _ ≤ C * T + C := add_le_add hI hterm.2

/-- BFY, (2.5)–(2.6), p. 8 [level (b)]: the running cost of a law flow of (2.3) is interval
integrable on `[0, T]` as soon as it is measurable in `t` (it is bounded by `eq_2_5`). -/
theorem fw_runCost_intervalIntegrable [IsProbabilityMeasure P] {Mo : fw_ScalarModel Mf}
    {m : ℝ → Mf} {v : ℝ → ℝ → ℝ} {T Lv Kv Kc : ℝ} (hT : 0 ≤ T)
    (hv : fw_FeedbackAssumptions Mo m v T Lv Kv) (hC : fw_CostAssumptions Mo Kc) {ξ : Ω → ℝ}
    {p : ℝ → Measure ℝ} (hp : fw_IsLawFlow P 𝓕 W Mo T ξ m v p)
    (hmeas : AEStronglyMeasurable (fw_runCost Mo m v p) (volume.restrict (Set.uIoc 0 T))) :
    IntervalIntegrable (fw_runCost Mo m v p) volume 0 T := by
  obtain ⟨C, hrun, -⟩ := eq_2_5 hT hv hC hp
  rw [intervalIntegrable_iff]
  refine ⟨hmeas, HasFiniteIntegral.restrict_of_bounded C ?_ ?_⟩
  · rw [Set.uIoc_of_le hT]
    exact measure_Ioc_lt_top
  · rw [ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le hT] at ht
    rw [Real.norm_eq_abs]
    exact (hrun t ⟨ht.1.le, ht.2⟩).2

/-- BFY, (2.7)–(2.12), pp. 8–9 [level (b)]: the diffusion model with a scalar state as an
abstract mean field problem: feedbacks `v(t, x)`, flows of laws `t ↦ m(t)` on `ℝ`;
`adm v m p`: `p` is the law flow of (2.3) under `v` against the frozen flow `m`, with an
integrable running cost and an integrable terminal cost; the cost is (2.5) (`fw_cost`). -/
noncomputable def fw_diffProblem (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) (W : ℝ≥0 → Ω → ℝ)
    (Mo : fw_ScalarModel (Measure ℝ)) (T : ℝ) (ξ : Ω → ℝ) :
    fw_Problem (ℝ → ℝ → ℝ) (ℝ → Measure ℝ) where
  adm v m p := fw_IsLawFlow P 𝓕 W Mo T ξ m v p ∧
    IntervalIntegrable (fw_runCost Mo m v p) volume 0 T ∧ Integrable (fun x => Mo.h x (m T)) (p T)
  J v m p := fw_cost Mo T m v p

/-- BFY, (2.8) vs (2.12), p. 9 [level (b)]: in the scalar diffusion model, the cost of an
optimal mean field type control is at most the cost at any mean field game equilibrium
(`fw_mftc_le_mfg` applied to `fw_diffProblem`). -/
theorem fw_diff_mftc_le_mfg {Mo : fw_ScalarModel (Measure ℝ)} {T : ℝ} {ξ : Ω → ℝ}
    {w vhat : ℝ → ℝ → ℝ} {mw m : ℝ → Measure ℝ}
    (hw : fw_IsMFTC (fw_diffProblem P 𝓕 W Mo T ξ) w mw)
    (hv : fw_IsMFG (fw_diffProblem P 𝓕 W Mo T ξ) vhat m) :
    fw_cost Mo T mw w mw ≤ fw_cost Mo T m vhat m :=
  fw_mftc_le_mfg _ hw hv

/-! ## Correction: "differentiable" in (2.4) does not give the Lipschitz condition -/

/-- BFY, (2.4), (2.6), p. 8 [level (b)], correction: `g(x) = x sin x` is differentiable and of
linear growth, `|x sin x| ≤ |x|`, but is not Lipschitz: its derivative `sin x + x cos x` equals
`2πn` at `x = 2πn`. -/
theorem fw_xsin_not_lipschitz : (Differentiable ℝ fun x : ℝ => x * Real.sin x) ∧
    (∀ x : ℝ, |x * Real.sin x| ≤ |x|) ∧
      ∀ C : ℝ≥0, ¬ LipschitzWith C fun x : ℝ => x * Real.sin x := by
  refine ⟨differentiable_id.mul Real.differentiable_sin, fun x => ?_, fun C hC => ?_⟩
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one x)
  · obtain ⟨n, hn⟩ := exists_nat_gt ((C : ℝ) / (2 * Real.pi))
    set x : ℝ := n * (2 * Real.pi) with hx
    have hd : HasDerivAt (fun x : ℝ => x * Real.sin x) (1 * Real.sin x + x * Real.cos x) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_sin x)
    have hb := norm_deriv_le_of_lipschitz (x₀ := x) hC
    have hs : Real.sin (n * (2 * Real.pi)) = 0 := by
      simpa using Real.sin_nat_mul_two_pi_sub 0 n
    rw [hd.deriv, hx, hs, Real.cos_nat_mul_two_pi] at hb
    have hpi : 0 < 2 * Real.pi := by positivity
    have hn' : (C : ℝ) < n * (2 * Real.pi) := by rwa [div_lt_iff₀ hpi] at hn
    have hx0 : 0 ≤ (n : ℝ) * (2 * Real.pi) := by positivity
    simp only [mul_zero, zero_add, mul_one, Real.norm_eq_abs, abs_of_nonneg hx0] at hb
    linarith

/-- BFY, (2.4), (2.6), p. 8 [level (b)], correction: the differentiable, linearly growing drift
`b(t, x) = x sin x` is not an admissible coefficient of the existence theorem on any interval
`[0, T]`: the Lipschitz condition fails for every constant. -/
theorem fw_xsin_not_sdeCoeff (T L K : ℝ) (hT : 0 ≤ T) :
    ¬ SDECoeff (fun _ x => x * Real.sin x) 0 T L K := by
  intro hb
  refine fw_xsin_not_lipschitz.2.2 L.toNNReal (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [Real.dist_eq, Real.dist_eq]
  exact (hb.lip 0 ⟨le_rfl, hT⟩ x y).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))

end BFY.Framework

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Ornstein–Uhlenbeck / scalar linear–quadratic instance

Bensoussan, Frehse and Yam (2013), Sections 2.1–2.2, pp. 7–9, at level (b): the hypothesis
structures of `BFYFramework.Diffusion` have a proved instance, and the abstract MFG and MFTC
notions are realised in the diffusion setting.

The model `fw_ouModel a s q r`: drift `g(x, m, v) = ax + v`, volatility `σ = s ≠ 0`, running cost
`f(x, m, v) = qx² + rv²`, no terminal cost.

* It satisfies the coefficient conditions (2.2), (2.4) (Lipschitz form), (2.6)
  (`fw_ou_coeff`), every linear feedback `v = kx` satisfies the feedback conditions against
  every flow (`fw_ou_feedback`), and the cost satisfies (2.6) (`fw_ou_cost`).
* The closed loop `dx = (a + k)x dt + s dw` (an Ornstein–Uhlenbeck process) has a law flow,
  whose running cost `(q + rk²)E[x(t)²]` is continuous on `[0, T]`, so the pair is admissible
  in the diffusion problem (`fw_ou_adm`); on the constructed Brownian motion of `Monetarism`
  with its natural filtration and a deterministic initial state (`fw_ou_adm_bmPath`).
* With `q = 0` and `r ≥ 0` (pure effort cost), the zero feedback with its law flow is both an MFG
  equilibrium (2.7)–(2.8) and an optimal MFTC (2.9)–(2.12) (`fw_ou_mfg_mftc`,
  `fw_ou_mfg_mftc_bmPath`).
-/

namespace BFY.Framework

open MeasureTheory ProbabilityTheory
open Cochrane.Monetarism.TidyR7ItoUnbounded Cochrane.Monetarism.TidyR7BrownianQV
  Cochrane.Monetarism.TidyR10DoobFubini
open scoped NNReal

/-- The Ornstein–Uhlenbeck / scalar LQ model: `g(x, m, v) = ax + v`, `σ = s`,
`f(x, m, v) = qx² + rv²`, `h = 0`; the mean field argument is a law on `ℝ` (unused). -/
noncomputable def fw_ouModel (a s q r : ℝ) : fw_ScalarModel (Measure ℝ) where
  g x _ w := a * x + w
  sig _ := s
  f x _ w := q * x ^ 2 + r * w ^ 2
  h _ _ := 0

/-- BFY, (2.2), (2.4), (2.6), pp. 7–8 [level (b)] (non-vacuity): the OU model satisfies the
coefficient conditions with `L = |a| + 1` and `K = |a| + 1 + |s| + |s|⁻¹`. -/
theorem fw_ou_coeff (a q r : ℝ) {s : ℝ} (hs : s ≠ 0) :
    fw_CoeffAssumptions (fw_ouModel a s q r) (|a| + 1) (|a| + 1 + |s| + |s|⁻¹) where
  L_nonneg := by positivity
  g_lip x x' _ w w' := by
    simp only [fw_ouModel]
    have h1 : a * x + w - (a * x' + w') = a * (x - x') + (w - w') := by ring
    rw [h1]
    have h2 := abs_add_le (a * (x - x')) (w - w')
    rw [abs_mul] at h2
    nlinarith [abs_nonneg a, abs_nonneg (x - x'), abs_nonneg (w - w')]
  g_growth x _ w := by
    simp only [fw_ouModel]
    have h2 := abs_add_le (a * x) w
    rw [abs_mul] at h2
    have hsi := inv_nonneg.2 (abs_nonneg s)
    nlinarith [abs_nonneg a, abs_nonneg x, abs_nonneg w, abs_nonneg s,
      mul_nonneg (abs_nonneg s) (abs_nonneg x), mul_nonneg (abs_nonneg s) (abs_nonneg w),
      mul_nonneg hsi (abs_nonneg x), mul_nonneg hsi (abs_nonneg w),
      mul_nonneg (abs_nonneg a) (abs_nonneg w)]
  sig_lip x y := by
    simp only [fw_ouModel, sub_self, abs_zero]
    positivity
  sig_bdd _ := by
    simp only [fw_ouModel]
    have := inv_nonneg.2 (abs_nonneg s)
    linarith [abs_nonneg a]
  sig_inv_bdd _ := by
    simp only [fw_ouModel]
    have hs' : 0 < |s| := abs_pos.2 hs
    have h1 : |s|⁻¹ * |s| = 1 := inv_mul_cancel₀ hs'.ne'
    nlinarith [abs_nonneg a, mul_nonneg (abs_nonneg a) hs'.le]

/-- BFY, (2.3)–(2.4), pp. 7–8 [level (b)] (non-vacuity): a linear feedback `v(t, x) = kx`
satisfies the feedback conditions in the OU model against every flow, with `Lv = |k|`,
`Kv = 0`. -/
theorem fw_ou_feedback (a s q r k T : ℝ) (m : ℝ → Measure ℝ) :
    fw_FeedbackAssumptions (fw_ouModel a s q r) m (fun _ x => k * x) T |k| 0 where
  lip _ _ x x' := by rw [← mul_sub, abs_mul]
  bound0 _ _ := by simp
  time ε hε := ⟨1, one_pos, fun _ _ _ _ _ x => by
    simp only [fw_ouModel, sub_self, abs_zero]
    exact mul_nonneg hε.le (by positivity)⟩

/-- BFY, (2.6), p. 8 [level (b)] (non-vacuity): the quadratic costs of the OU model satisfy the
cost conditions with `K = |q| + |r|`. -/
theorem fw_ou_cost (a s q r : ℝ) : fw_CostAssumptions (fw_ouModel a s q r) (|q| + |r|) where
  f_meas _ := by
    simp only [fw_ouModel]
    fun_prop
  h_meas _ := measurable_const
  f_growth x _ w := by
    simp only [fw_ouModel]
    have h1 := abs_add_le (q * x ^ 2) (r * w ^ 2)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg (sq_nonneg w)] at h1
    nlinarith [abs_nonneg q, abs_nonneg r, sq_nonneg x, sq_nonneg w,
      mul_nonneg (abs_nonneg q) (sq_nonneg w), mul_nonneg (abs_nonneg r) (sq_nonneg x)]
  h_growth _ _ := by
    simp only [fw_ouModel, abs_zero]
    positivity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- BFY, (2.3)–(2.6), pp. 7–8 [level (b)]: in the OU model, for every flow `m` and linear
feedback `v = kx`, the closed loop `dx = (a + k)x dt + s dw`, `x(0) = ξ`, has a law flow `p`
whose running cost `(q + rk²)E[x(t)²]` is continuous on `[0, T]`: the pair is admissible in the
diffusion problem. -/
theorem fw_ou_adm (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (a q r k : ℝ) {s : ℝ} (hs : s ≠ 0) {T : ℝ} (hT : 0 ≤ T)
    (m : ℝ → Measure ℝ) {ξ : Ω → ℝ} (hξ2 : MemLp ξ 2 P) (hξ : StronglyMeasurable[𝓕 0] ξ) :
    ∃ p, (fw_diffProblem P 𝓕 W (fw_ouModel a s q r) T ξ).adm (fun _ x => k * x) m p := by
  obtain ⟨⟨p, hp⟩, -⟩ := fw_lawFlow_existsUnique hB hW h𝓕 hT (fw_ou_coeff a q r hs)
    (fw_ou_feedback a s q r k T m) hξ2 hξ
  refine ⟨p, hp, ?_, ?_⟩
  · obtain ⟨X, hX, hpX⟩ := id hp
    have heq : Set.EqOn (fw_runCost (fw_ouModel a s q r) m (fun _ x => k * x) p)
        (fun t => (q + r * k ^ 2) * ∫ ω, X t ω ^ 2 ∂P) (Set.Icc 0 T) := by
      intro t ht
      have hFm : Measurable fun x : ℝ => q * x ^ 2 + r * (k * x) ^ 2 := by fun_prop
      have h1 : (fun ω => q * X t ω ^ 2 + r * (k * X t ω) ^ 2) =
          fun ω => (q + r * k ^ 2) * X t ω ^ 2 := by
        funext ω
        ring
      simp only [fw_runCost, fw_ouModel]
      rw [hpX t ht, integral_map (hX.1.measurable ht).aemeasurable hFm.aestronglyMeasurable,
        h1, integral_const_mul]
    exact ((continuousOn_const.mul (continuousOn_integral_sq_ms hX.1)).congr
      heq).intervalIntegrable_of_Icc hT
  · exact integrable_zero _ _ _

/-- BFY, (2.3)–(2.6), pp. 7–8 [level (b)] (non-vacuity on a constructed probability space): on
the Brownian motion `bmPath` of `Monetarism` with its natural filtration, the OU closed loop
started from a deterministic state `x₀` is admissible. -/
theorem fw_ou_adm_bmPath (a q r k : ℝ) {s : ℝ} (hs : s ≠ 0) {T : ℝ} (hT : 0 ≤ T)
    (m : ℝ → Measure ℝ) (x₀ : ℝ) :
    ∃ p, (fw_diffProblem Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
      (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
        Cochrane.Monetarism.TidyR7BrownianExist.bmPath
        Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
      Cochrane.Monetarism.TidyR7BrownianExist.bmPath (fw_ouModel a s q r) T
      fun _ => x₀).adm (fun _ x => k * x) m p := by
  have hB := Cochrane.Monetarism.TidyR7BrownianExist.isPreBrownianReal_bmPath
  have : IsProbabilityMeasure Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq :=
    hB.isGaussianProcess.isProbabilityMeasure
  exact fw_ou_adm hB Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath
    (bmFiltrationReal_isBM hB Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
    a q r k hs hT m (memLp_const x₀) stronglyMeasurable_const

/-- With no state cost and `r ≥ 0`, every cost in the OU model is nonnegative. -/
theorem fw_ou_cost_nonneg (a s : ℝ) {r : ℝ} (hr : 0 ≤ r) {T : ℝ} (hT : 0 ≤ T)
    (m : ℝ → Measure ℝ) (v : ℝ → ℝ → ℝ) (p : ℝ → Measure ℝ) :
    0 ≤ fw_cost (fw_ouModel a s 0 r) T m v p := by
  simp only [fw_cost, fw_runCost, fw_ouModel, zero_mul, zero_add, integral_zero, add_zero]
  exact intervalIntegral.integral_nonneg hT fun t _ =>
    integral_nonneg fun x => mul_nonneg hr (sq_nonneg _)

/-- With no state cost, the zero feedback costs nothing in the OU model. -/
theorem fw_ou_cost_zero (a s r T : ℝ) (m : ℝ → Measure ℝ) (p : ℝ → Measure ℝ) :
    fw_cost (fw_ouModel a s 0 r) T m (fun _ _ => 0) p = 0 := by
  simp [fw_cost, fw_runCost, fw_ouModel]

/-- BFY, (2.7)–(2.12), pp. 8–9 [level (b)] (non-vacuity): in the OU model with a pure effort
cost (`q = 0`, `r ≥ 0`), the zero feedback with the law flow of `dx = ax dt + s dw` is a mean
field game equilibrium (2.8) and an optimal mean field type control (2.12). -/
theorem fw_ou_mfg_mftc (hB : IsPreBrownianReal W P) (hW : ∀ t, Measurable (W t))
    (h𝓕 : BMFiltration P W 𝓕) (a : ℝ) {s r : ℝ} (hs : s ≠ 0) (hr : 0 ≤ r) {T : ℝ}
    (hT : 0 ≤ T) {ξ : Ω → ℝ} (hξ2 : MemLp ξ 2 P) (hξ : StronglyMeasurable[𝓕 0] ξ) :
    ∃ p, fw_IsMFG (fw_diffProblem P 𝓕 W (fw_ouModel a s 0 r) T ξ) (fun _ _ => 0) p ∧
      fw_IsMFTC (fw_diffProblem P 𝓕 W (fw_ouModel a s 0 r) T ξ) (fun _ _ => 0) p := by
  obtain ⟨p, hp⟩ := fw_ou_adm hB hW h𝓕 a 0 r 0 hs hT (fun _ => 0) hξ2 hξ
  have hv : (fun (_ : ℝ) (x : ℝ) => (0 : ℝ) * x) = fun _ _ => 0 := by
    funext _ x
    exact zero_mul x
  rw [hv] at hp
  have hadm : (fw_diffProblem P 𝓕 W (fw_ouModel a s 0 r) T ξ).adm (fun _ _ => 0) p p := hp
  refine ⟨p, ⟨hadm, fun v p' _ => ?_⟩, ⟨hadm, fun v p' _ => ?_⟩⟩
  · change fw_cost _ T p (fun _ _ => 0) p ≤ fw_cost _ T p v p'
    rw [fw_ou_cost_zero]
    exact fw_ou_cost_nonneg a s hr hT p v p'
  · change fw_cost _ T p (fun _ _ => 0) p ≤ fw_cost _ T p' v p'
    rw [fw_ou_cost_zero]
    exact fw_ou_cost_nonneg a s hr hT p' v p'

/-- BFY, (2.7)–(2.12), pp. 8–9 [level (b)] (non-vacuity on a constructed probability space): on
the Brownian motion `bmPath` with its natural filtration and a deterministic initial state, the
OU model with a pure effort cost has an MFG equilibrium that is also an optimal MFTC. -/
theorem fw_ou_mfg_mftc_bmPath (a : ℝ) {s r : ℝ} (hs : s ≠ 0) (hr : 0 ≤ r) {T : ℝ}
    (hT : 0 ≤ T) (x₀ : ℝ) :
    ∃ p, fw_IsMFG (fw_diffProblem Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
        (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
          Cochrane.Monetarism.TidyR7BrownianExist.bmPath
          Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
        Cochrane.Monetarism.TidyR7BrownianExist.bmPath (fw_ouModel a s 0 r) T fun _ => x₀)
        (fun _ _ => 0) p ∧
      fw_IsMFTC (fw_diffProblem Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq
        (Cochrane.Monetarism.TidyR7BrownianTools.bmFiltrationReal
          Cochrane.Monetarism.TidyR7BrownianExist.bmPath
          Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
        Cochrane.Monetarism.TidyR7BrownianExist.bmPath (fw_ouModel a s 0 r) T fun _ => x₀)
        (fun _ _ => 0) p := by
  have hB := Cochrane.Monetarism.TidyR7BrownianExist.isPreBrownianReal_bmPath
  have : IsProbabilityMeasure Cochrane.Monetarism.TidyR7BrownianSchauder.gaussSeq :=
    hB.isGaussianProcess.isProbabilityMeasure
  exact fw_ou_mfg_mftc hB Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath
    (bmFiltrationReal_isBM hB Cochrane.Monetarism.TidyR7BrownianExist.measurable_bmPath)
    a hs hr hT (memLp_const x₀) stronglyMeasurable_const

end BFY.Framework

set_option linter.style.longLine false
#print axioms BFY.Framework.fw_Problem
#print axioms BFY.Framework.fw_Problem.mk
#print axioms BFY.Framework.fw_Problem.adm
#print axioms BFY.Framework.fw_Problem.J
#print axioms BFY.Framework.fw_IsMFG
#print axioms BFY.Framework.fw_IsMFTC
#print axioms BFY.Framework.fw_bestResponse
#print axioms BFY.Framework.fw_mfgMap
#print axioms BFY.Framework.fw_mftc_le_mfg
#print axioms BFY.Framework.fw_adm_of_isMFG_or_isMFTC
#print axioms BFY.Framework.fw_isMFG_iff_isMFTC_of_indep
#print axioms BFY.Framework.fw_isMFG_iff_mem_mfgMap
#print axioms BFY.Framework.fw_isMFG_iff_bestResponse
#print axioms BFY.Framework.fw_ofLaw
#print axioms BFY.Framework.eq_2_8
#print axioms BFY.Framework.eq_2_12
#print axioms BFY.Framework.eq_2_11
#print axioms BFY.Framework.fw_toy
#print axioms BFY.Framework.fw_toy_isMFG
#print axioms BFY.Framework.fw_toy_isMFG_unique
#print axioms BFY.Framework.fw_toy_isMFTC
#print axioms BFY.Framework.fw_toy_gap
#print axioms BFY.Framework.fw_fsmProblem
#print axioms BFY.Framework.fw_fsm_isMFG_iff
#print axioms BFY.Framework.fw_fsm_isMFTC_iff
#print axioms BFY.Framework.fw_fsm_mfgMap_eq
#print axioms BFY.Framework.fw_fsm_mftc_le_mfg
#print axioms BFY.Framework.fw_fsm_isMFG_iff_mem_mfgMap
#print axioms BFY.Framework.fw_fsm_twoState_exists
#print axioms BFY.Framework.fw_ScalarModel
#print axioms BFY.Framework.fw_ScalarModel.mk
#print axioms BFY.Framework.fw_ScalarModel.g
#print axioms BFY.Framework.fw_ScalarModel.sig
#print axioms BFY.Framework.fw_ScalarModel.f
#print axioms BFY.Framework.fw_ScalarModel.h
#print axioms BFY.Framework.fw_CoeffAssumptions
#print axioms BFY.Framework.fw_CoeffAssumptions.mk
#print axioms BFY.Framework.fw_CoeffAssumptions.L_nonneg
#print axioms BFY.Framework.fw_CoeffAssumptions.g_lip
#print axioms BFY.Framework.fw_CoeffAssumptions.g_growth
#print axioms BFY.Framework.fw_CoeffAssumptions.sig_lip
#print axioms BFY.Framework.fw_CoeffAssumptions.sig_bdd
#print axioms BFY.Framework.fw_CoeffAssumptions.sig_inv_bdd
#print axioms BFY.Framework.fw_FeedbackAssumptions
#print axioms BFY.Framework.fw_FeedbackAssumptions.mk
#print axioms BFY.Framework.fw_FeedbackAssumptions.lip
#print axioms BFY.Framework.fw_FeedbackAssumptions.bound0
#print axioms BFY.Framework.fw_FeedbackAssumptions.time
#print axioms BFY.Framework.fw_drift
#print axioms BFY.Framework.fw_vol
#print axioms BFY.Framework.fw_drift_sdeCoeff
#print axioms BFY.Framework.fw_vol_sdeCoeff
#print axioms BFY.Framework.fw_IsSolution
#print axioms BFY.Framework.eq_2_3
#print axioms BFY.Framework.fw_IsLawFlow
#print axioms BFY.Framework.fw_lawFlow_existsUnique
#print axioms BFY.Framework.fw_lawFlow_zero
#print axioms BFY.Framework.fw_CostAssumptions
#print axioms BFY.Framework.fw_CostAssumptions.mk
#print axioms BFY.Framework.fw_CostAssumptions.f_meas
#print axioms BFY.Framework.fw_CostAssumptions.h_meas
#print axioms BFY.Framework.fw_CostAssumptions.f_growth
#print axioms BFY.Framework.fw_CostAssumptions.h_growth
#print axioms BFY.Framework.fw_runCost
#print axioms BFY.Framework.fw_cost
#print axioms BFY.Framework.fw_feedback_sq_le
#print axioms BFY.Framework.eq_2_5
#print axioms BFY.Framework.fw_runCost_intervalIntegrable
#print axioms BFY.Framework.fw_diffProblem
#print axioms BFY.Framework.fw_diff_mftc_le_mfg
#print axioms BFY.Framework.fw_xsin_not_lipschitz
#print axioms BFY.Framework.fw_xsin_not_sdeCoeff
#print axioms BFY.Framework.fw_ouModel
#print axioms BFY.Framework.fw_ou_coeff
#print axioms BFY.Framework.fw_ou_feedback
#print axioms BFY.Framework.fw_ou_cost
#print axioms BFY.Framework.fw_ou_adm
#print axioms BFY.Framework.fw_ou_adm_bmPath
#print axioms BFY.Framework.fw_ou_cost_nonneg
#print axioms BFY.Framework.fw_ou_cost_zero
#print axioms BFY.Framework.fw_ou_mfg_mftc
#print axioms BFY.Framework.fw_ou_mfg_mftc_bmPath
