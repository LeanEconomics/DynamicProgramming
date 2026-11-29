/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOverlappingGenerations.TimeZero

/-!
# A gift-giving equilibrium

LS, §9.9, pp. 364–365 (Kandori 1992, Smith 1992). Endowment `(1 − ε, ε)`, `0 < ε < ½`; the young
person at `i` gives `sᵢ ≥ 0` to the old, so generation `i` gets `u(1 − ε − sᵢ) + u(ε + s_{i+1})`
(9.9.1). The state `vᵢ ∈ {v̄, v̲}` (`true`, `false`) summarises history: the expected gift is
`½ − ε` in state `v̄` and `0` otherwise (9.9.2a); the next state is `v̄` iff the state is `v̄` and
the expected gift was made (9.9.2b).

Each young person moves once and their payoff depends only on their own gift and the next gift,
which (all later generations conforming) depends only on the current state and own gift; so a
system of expectations is a subgame-perfect equilibrium iff conforming is optimal in every state
(the one-shot deviation property). We prove exactly that (`ls_gift_subgame_perfect`), with the
strict incentive in state `v̄` (`ls_gift_strict`), the promised utilities `v̄ = 2u(½)`,
`v̲ = u(1 − ε) + u(ε)` (`ls_gift_values`), and that conformity keeps the state constant
(`ls_gift_transition`): `v₁ ≠ v̄` gives the autarky equilibrium, `v₁ = v̄` the gift equilibrium
with the allocation of equilibrium H.
-/

namespace LS.OverlappingGenerations

/-- LS, (9.9.2a), p. 364: the expected gift in state `v` (`true` = `v̄`). -/
noncomputable def lsGift (ε : ℝ) (v : Bool) : ℝ := if v then 1 / 2 - ε else 0

/-- LS, (9.9.2b), p. 365: the next state is `v̄` iff the state is `v̄` and the gift was `½ − ε`. -/
noncomputable def lsGiftNext (ε : ℝ) (v : Bool) (s : ℝ) : Bool :=
  if v = true ∧ s = 1 / 2 - ε then true else false

/-- LS, (9.9.1), p. 364: the payoff of a young person in state `v` who gives `s`, when the next
generation conforms to (9.9.2). -/
noncomputable def lsGiftPayoff (u : ℝ → ℝ) (ε : ℝ) (v : Bool) (s : ℝ) : ℝ :=
  u (1 - ε - s) + u (ε + lsGift ε (lsGiftNext ε v s))

/-- LS, p. 365: conforming keeps the state: `v_{i+1} = vᵢ`. -/
theorem ls_gift_transition {ε : ℝ} (v : Bool) :
    lsGiftNext ε v (lsGift ε v) = v := by
  cases v
  · simp [lsGiftNext, lsGift]
  · simp [lsGiftNext, lsGift]

/-- **The promised utilities** (LS, p. 365). Conforming in state `v̄` yields `v̄ = 2u(½)`; in
state `v̲`, `v̲ = u(1 − ε) + u(ε)`. -/
theorem ls_gift_values {u : ℝ → ℝ} {ε : ℝ} :
    lsGiftPayoff u ε true (lsGift ε true) = u (1 / 2) + u (1 / 2) ∧
      lsGiftPayoff u ε false (lsGift ε false) = u (1 - ε) + u ε := by
  have h1 := ls_gift_transition (ε := ε) true
  have h2 := ls_gift_transition (ε := ε) false
  unfold lsGiftPayoff
  rw [h1, h2]
  simp only [lsGift, ↓reduceIte]
  constructor
  · congr 1 <;> congr 1 <;> ring
  · simp

/-- **Both systems of expectations are subgame perfect** (LS, p. 365). With `u` strictly concave
and strictly increasing on `(0, ∞)`: in either state, no gift `s ∈ [0, 1 − ε)` does better than
conforming. -/
theorem ls_gift_subgame_perfect {u : ℝ → ℝ} {ε : ℝ} (hc : StrictConcaveOn ℝ (Set.Ioi 0) u)
    (hu : StrictMonoOn u (Set.Ioi 0)) (hε : 0 < ε) (hε2 : ε < 1 / 2) (v : Bool) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s < 1 - ε) :
    lsGiftPayoff u ε v s ≤ lsGiftPayoff u ε v (lsGift ε v) := by
  have hmono : u (1 - ε - s) ≤ u (1 - ε) :=
    hu.monotoneOn (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith)) (by linarith)
  have hHL := (ls_H_dominates_L hc hε hε2).1
  obtain ⟨hv1, hv2⟩ := ls_gift_values (u := u) (ε := ε)
  cases v
  · rw [hv2]
    unfold lsGiftPayoff
    simp only [lsGiftNext, Bool.false_eq_true, false_and, ↓reduceIte, lsGift, add_zero]
    linarith
  · rw [hv1]
    unfold lsGiftPayoff
    by_cases hs : s = 1 / 2 - ε
    · rw [hs, ← hv1]; rfl
    · simp only [lsGiftNext, hs, and_false, ↓reduceIte, lsGift, Bool.false_eq_true, add_zero]
      linarith

/-- LS, p. 365: in state `v̄` every deviation is strictly worse: `s ≠ ½ − ε` gives less than
`v̄`, because the next generation then gives nothing. -/
theorem ls_gift_strict {u : ℝ → ℝ} {ε : ℝ} (hc : StrictConcaveOn ℝ (Set.Ioi 0) u)
    (hu : StrictMonoOn u (Set.Ioi 0)) (hε : 0 < ε) (hε2 : ε < 1 / 2) (s : ℝ) (hs0 : 0 ≤ s)
    (hs1 : s < 1 - ε) (hs : s ≠ 1 / 2 - ε) :
    lsGiftPayoff u ε true s < lsGiftPayoff u ε true (lsGift ε true) := by
  have hmono : u (1 - ε - s) ≤ u (1 - ε) :=
    hu.monotoneOn (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith)) (by linarith)
  have hHL := (ls_H_dominates_L hc hε hε2).1
  rw [(ls_gift_values (u := u) (ε := ε)).1]
  unfold lsGiftPayoff
  simp only [lsGiftNext, hs, and_false, ↓reduceIte, lsGift, Bool.false_eq_true, add_zero]
  linarith

end LS.OverlappingGenerations
