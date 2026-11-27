/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Basic

/-!
# Spear–Srivastava and Phelan–Townsend (LS Appendix 21.A)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., Appendix 21.A, pp. 922–925.

With finite sets of actions `A`, outputs `Q`, consumption levels `C` and continuation values `W`:
* Spear and Srivastava's constraints (21.A.1)–(21.A.2) and objective (21.A.3) for a deterministic
  contract (finite-output version);
* Phelan and Townsend's lotteries `Π(a, q, c, w')`: the constraints (21.A.4)–(21.A.6) and the
  objective of (21.A.7). The incentive constraint (21.A.6) follows from the conditional form by
  the likelihood-ratio rewriting and multiplication by `P(a)` (`eq_21_A_6`);
* one step on the Bellman equation (21.A.7) is a linear program: the objective and every
  constraint are linear in `Π` (`pt_linear`), so the constraint set is a convex polyhedron
  (`pt_feasible_convex`).

Two printed slips: the intermediate display before (21.A.6) has `Π(c, w', q|â)` on the right,
which must be `Π(c, w', q|a)` (the deviating agent faces the lottery of the recommended action);
and (21.A.7) omits the summation over `A × Q × C × W`.
-/

namespace LS.IncentivesInsurance

open Finset

variable {A Q C W : Type*} [Fintype A] [Fintype Q] [Fintype C] [Fintype W]

/-- LS, (21.A.1), p. 923, finite outputs: promise keeping
`w = Σ_q P(q|a) [u(c(q), a) + β w̃(q)]`. -/
def pt_SS_PK (P : Q → A → ℝ) (u : ℝ → A → ℝ) (β w : ℝ) (a : A) (c wt : Q → ℝ) : Prop :=
  w = ∑ q, P q a * (u (c q) a + β * wt q)

/-- LS, (21.A.2), p. 923: the agent prefers the recommended action `a` to every `â`. -/
def pt_SS_IC (P : Q → A → ℝ) (u : ℝ → A → ℝ) (β : ℝ) (a : A) (c wt : Q → ℝ) : Prop :=
  ∀ ah, ∑ q, P q ah * (u (c q) ah + β * wt q) ≤ ∑ q, P q a * (u (c q) a + β * wt q)

/-- LS, (21.A.3), p. 923: the principal's objective `Σ_q P(q|a) [q − c(q) + β v(w̃(q))]`. -/
def pt_SS_obj (P : Q → A → ℝ) (qv : Q → ℝ) (v : ℝ → ℝ) (β : ℝ) (a : A) (c wt : Q → ℝ) : ℝ :=
  ∑ q, P q a * (qv q - c q + β * v (wt q))

/-- LS, (21.A.4a), p. 924: `Σ_{C×W} Π(ā, q̄, c, w') = P(q̄|ā) Σ_{Q×C×W} Π(ā, q, c, w')`. -/
def pt_A4a (P : Q → A → ℝ) (Pi : A → Q → C → W → ℝ) : Prop :=
  ∀ a q, ∑ c, ∑ w, Pi a q c w = P q a * ∑ q', ∑ c, ∑ w, Pi a q' c w

/-- LS, (21.A.4b)–(21.A.4c), p. 924: probabilities are probabilities. -/
def pt_A4bc (Pi : A → Q → C → W → ℝ) : Prop :=
  (∀ a q c w, 0 ≤ Pi a q c w) ∧ ∑ a, ∑ q, ∑ c, ∑ w, Pi a q c w = 1

/-- LS, (21.A.5), p. 924: promise keeping `w = Σ {u(c, a) + βw'} Π(a, q, c, w')`. -/
def pt_A5 (u : C → A → ℝ) (wv : W → ℝ) (β w0 : ℝ) (Pi : A → Q → C → W → ℝ) : Prop :=
  w0 = ∑ a, ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * Pi a q c w

/-- LS, (21.A.6), p. 925: for all `a, â`,
`Σ {u(c, a) + βw'} Π(a, q, c, w') ≥ Σ {u(c, â) + βw'} P(q|â)/P(q|a) Π(a, q, c, w')`. -/
def pt_A6 (P : Q → A → ℝ) (u : C → A → ℝ) (wv : W → ℝ) (β : ℝ) (Pi : A → Q → C → W → ℝ) :
    Prop :=
  ∀ a ah, ∑ q, ∑ c, ∑ w, (u c ah + β * wv w) * (P q ah / P q a) * Pi a q c w ≤
    ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * Pi a q c w

/-- The constraint set of one step on (21.A.7). -/
def pt_feasible (P : Q → A → ℝ) (u : C → A → ℝ) (wv : W → ℝ) (β w0 : ℝ)
    (Pi : A → Q → C → W → ℝ) : Prop :=
  pt_A4a P Pi ∧ pt_A4bc Pi ∧ pt_A5 u wv β w0 Pi ∧ pt_A6 P u wv β Pi

/-- LS, (21.A.7), p. 925: the objective `Σ {(q − c) + βv(w')} Π(a, q, c, w')`. -/
def pt_obj (qv : Q → ℝ) (cv : C → ℝ) (v : W → ℝ) (β : ℝ) (Pi : A → Q → C → W → ℝ) : ℝ :=
  ∑ a, ∑ q, ∑ c, ∑ w, ((qv q - cv c) + β * v w) * Pi a q c w

omit [Fintype A] in
/-- LS, p. 925, derivation of (21.A.6): if `Π(a, q, c, w') = Π(c, w'|q, a) P(q|a) P(a)` with
`P(q|a) > 0` and `P(a) ≥ 0`, the conditional incentive constraint
`Σ {u(c, â) + βw'} Π(c, w'|q, a) P(q|â) ≤ Σ {u(c, a) + βw'} Π(c, w'|q, a) P(q|a)`
implies (21.A.6) at `(a, â)`, using `Π(c, w'|q, a) P(q|â) = Π(c, w', q|a) P(q|â)/P(q|a)`. -/
theorem eq_21_A_6 {P : Q → A → ℝ} {u : C → A → ℝ} {wv : W → ℝ} {β : ℝ}
    {Pc : Q → A → C → W → ℝ} {Pa : A → ℝ} {a ah : A} (hPa : 0 ≤ Pa a)
    (hPq : ∀ q, 0 < P q a)
    (hcond : ∑ q, ∑ c, ∑ w, (u c ah + β * wv w) * Pc q a c w * P q ah ≤
      ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * Pc q a c w * P q a) :
    ∑ q, ∑ c, ∑ w, (u c ah + β * wv w) * (P q ah / P q a) * (Pc q a c w * P q a * Pa a) ≤
      ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * (Pc q a c w * P q a * Pa a) := by
  have e1 : ∀ q c w, (u c ah + β * wv w) * (P q ah / P q a) * (Pc q a c w * P q a * Pa a) =
      Pa a * ((u c ah + β * wv w) * Pc q a c w * P q ah) := fun q c w => by
    field_simp [(hPq q).ne']
  have e2 : ∀ q c w, (u c a + β * wv w) * (Pc q a c w * P q a * Pa a) =
      Pa a * ((u c a + β * wv w) * Pc q a c w * P q a) := fun q c w => by ring
  simp only [e1, e2, ← mul_sum]
  exact mul_le_mul_of_nonneg_left hcond hPa

/-- LS, p. 925: "the problem on the right side of (21.A.7) is a linear programming problem":
the objective and the left and right sides of (21.A.4a), (21.A.5) and (21.A.6) are linear in
`Π`: their value at `xΠ₁ + yΠ₂` is `x` times the value at `Π₁` plus `y` times that at `Π₂`. -/
theorem pt_linear (P : Q → A → ℝ) (u : C → A → ℝ) (qv : Q → ℝ) (cv : C → ℝ) (wv v : W → ℝ)
    (β : ℝ) (Pi₁ Pi₂ : A → Q → C → W → ℝ) (x y : ℝ) :
    let Pi := fun a q c w => x * Pi₁ a q c w + y * Pi₂ a q c w
    pt_obj qv cv v β Pi = x * pt_obj qv cv v β Pi₁ + y * pt_obj qv cv v β Pi₂ ∧
      (∑ a, ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * Pi a q c w =
        x * ∑ a, ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * Pi₁ a q c w +
          y * ∑ a, ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * Pi₂ a q c w) ∧
      (∀ a ah, ∑ q, ∑ c, ∑ w, (u c ah + β * wv w) * (P q ah / P q a) * Pi a q c w =
        x * ∑ q, ∑ c, ∑ w, (u c ah + β * wv w) * (P q ah / P q a) * Pi₁ a q c w +
          y * ∑ q, ∑ c, ∑ w, (u c ah + β * wv w) * (P q ah / P q a) * Pi₂ a q c w) ∧
      (∀ a q, ∑ c, ∑ w, Pi a q c w = x * ∑ c, ∑ w, Pi₁ a q c w + y * ∑ c, ∑ w, Pi₂ a q c w) := by
  intro Pi
  refine ⟨?_, ?_, fun a ah => ?_, fun a q => ?_⟩
  all_goals try simp only [Pi, pt_obj, mul_sum, ← sum_add_distrib]
  all_goals refine sum_congr rfl fun _ _ => ?_
  all_goals try refine sum_congr rfl fun _ _ => ?_
  all_goals try refine sum_congr rfl fun _ _ => ?_
  all_goals try refine sum_congr rfl fun _ _ => ?_
  all_goals ring

/-- LS, p. 925: the constraint set (21.A.4)–(21.A.6) of one Bellman step is convex (an
intersection of half-spaces and hyperplanes in the probabilities `Π`). -/
theorem pt_feasible_convex (P : Q → A → ℝ) (u : C → A → ℝ) (wv : W → ℝ) (β w0 : ℝ) :
    Convex ℝ {Pi : A → Q → C → W → ℝ | pt_feasible P u wv β w0 Pi} := by
  intro Pi₁ h₁ Pi₂ h₂ x y hx hy hxy
  obtain ⟨a1, ⟨b1, s1⟩, c1, d1⟩ := h₁
  obtain ⟨a2, ⟨b2, s2⟩, c2, d2⟩ := h₂
  have hlin := pt_linear P u (fun _ => 0) (fun _ => 0) wv (fun _ => 0) β Pi₁ Pi₂ x y
  have hfun : x • Pi₁ + y • Pi₂ = fun a q c w => x * Pi₁ a q c w + y * Pi₂ a q c w := by
    funext a q c w; simp
  simp only [Set.mem_ofPred_eq, hfun]
  obtain ⟨_, h5, h6, h4⟩ := hlin
  refine ⟨fun a q => ?_, ⟨fun a q c w => ?_, ?_⟩, ?_, fun a ah => ?_⟩
  · rw [h4 a q, a1 a q, a2 a q]
    simp only [mul_add, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · exact add_nonneg (mul_nonneg hx (b1 a q c w)) (mul_nonneg hy (b2 a q c w))
  · simp only [sum_add_distrib, ← mul_sum, s1, s2, hxy, mul_one]
  · unfold pt_A5 at c1 c2 ⊢
    rw [h5, ← c1, ← c2, ← add_mul, hxy, one_mul]
  · rw [h6 a ah]
    have := d1 a ah
    have := d2 a ah
    have e : ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * (x * Pi₁ a q c w + y * Pi₂ a q c w) =
        x * ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * Pi₁ a q c w +
          y * ∑ q, ∑ c, ∑ w, (u c a + β * wv w) * Pi₂ a q c w := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [e]
    nlinarith

end LS.IncentivesInsurance
