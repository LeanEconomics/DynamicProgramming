/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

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
