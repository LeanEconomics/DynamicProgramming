/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRecursiveEquilibriumI.REE

/-!
# Recursive competitive equilibrium in general

Ljungqvist and Sargent (LS), §7.3, pp. 231–232, equations (7.3.1)–(7.3.6), following Prescott
and Mehra (1980).

A representative agent with individual state `x`, facing the market state `X` (the same
variables chosen by "the market", so of the same type) and nature's state `Z`, chooses `u` to
solve the Bellman equation (7.3.1) subject to `x' = g(x, X, Z, u)` (7.3.2), the perceived
aggregate law `X' = G(X, Z)` (7.3.3) and `Z' = ζ(Z)` (7.3.4); its decision rule is
`u = h(x, X, Z)` (7.3.5). Imposing `x = X` after optimisation gives the actual law
`G_A(X, Z) = g(X, X, Z, h(X, X, Z))` (7.3.6).

* `RCEModel`, `RCEModel.SolvesBellman` (7.3.1)–(7.3.5), `RCEModel.actualLaw` (7.3.6) and the
  definition of a recursive competitive equilibrium, `RCEModel.IsRCE`: `h` solves the agent's
  problem given `G`, and `G_A = G`.
* The equilibrium makes `G` an outcome: `G` is determined by `h` (`rce_G_outcome`).
* The adjustment-cost industry of §7.2 is an instance (`firmModel`): for a fixed point of `M`
  (with `n = 1`) the firm's policy is an RCE in the general sense (`firmModel_isRCE`), and one
  exists (`firmModel_rce_exists`).
-/

namespace LS.RecursiveEquilibriumI

/-- The environment of LS §7.3: return `R(x, X, Z, u)`, individual law `g(x, X, Z, u)`, nature's
law `ζ`, discount factor `β`. The individual and market states share the type `S`. -/
structure RCEModel (S Z U : Type*) where
  /-- the one-period return `R(x, X, Z, u)` -/
  R : S → S → Z → U → ℝ
  /-- the individual law `x' = g(x, X, Z, u)` (7.3.2) -/
  g : S → S → Z → U → S
  /-- nature's law `Z' = ζ(Z)` (7.3.4) -/
  ζ : Z → Z
  /-- the discount factor -/
  β : ℝ

variable {S Z U : Type*}

/-- LS, (7.3.1)–(7.3.5), p. 231: given the perceived law `G` (7.3.3), `v` satisfies the
Bellman equation `v(x, X, Z) = max_u {R(x, X, Z, u) + βv(g(x, X, Z, u), G(X, Z), ζ(Z))}` and the
decision rule `h` attains the maximum. -/
def RCEModel.SolvesBellman (M : RCEModel S Z U) (G : S → Z → S) (v : S → S → Z → ℝ)
    (h : S → S → Z → U) : Prop :=
  ∀ x X z, IsGreatest (Set.range fun u => M.R x X z u + M.β * v (M.g x X z u) (G X z) (M.ζ z))
      (v x X z) ∧
    v x X z = M.R x X z (h x X z) + M.β * v (M.g x X z (h x X z)) (G X z) (M.ζ z)

/-- LS, (7.3.6), p. 231: the actual law `G_A(X, Z) = g(X, X, Z, h(X, X, Z))`. -/
def RCEModel.actualLaw (M : RCEModel S Z U) (h : S → S → Z → U) : S → Z → S :=
  fun X z => M.g X X z (h X X z)

/-- LS, p. 231: a recursive competitive equilibrium is a policy `h`, an actual law `G_A` and a
perceived law `G` such that (a) given `G`, `h` solves the agent's problem, and (b) `G_A = G`. -/
def RCEModel.IsRCE (M : RCEModel S Z U) (G : S → Z → S) (h : S → S → Z → U) : Prop :=
  (∃ v, M.SolvesBellman G v h) ∧ M.actualLaw h = G

/-- LS, p. 232: "the equilibrium concept makes `G` an outcome": in an RCE the perceived law is
the actual law implied by the policy, so it contributes no free parameters. -/
theorem rce_G_outcome {M : RCEModel S Z U} {G G' : S → Z → S} {h : S → S → Z → U}
    (hG : M.IsRCE G h) (hG' : M.IsRCE G' h) : G = G' :=
  hG.2.symm.trans hG'.2

/-- The adjustment-cost industry of §7.2 as an RCE model: `x = y`, `X = Y`, no exogenous state,
`u = y'`, `R = A₀y − A₁yY − .5d(y' − y)²`, `g(x, X, Z, u) = u`. -/
noncomputable def firmModel (β d A0 A1 : ℝ) : RCEModel ℝ Unit ℝ where
  R := fun x X _ u => firmReturn d A0 A1 x X u
  g := fun _ _ _ u => u
  ζ := fun _ => ()
  β := β

/-- LS, pp. 228 and 231: the §7.2 equilibrium is a recursive competitive equilibrium in the sense
of §7.3: with `(H₀, H₁)` a fixed point of `M` (`n = 1`, `|H₁| ≤ 1`), the perceived law
`G(X) = H₀ + H₁X` and the firm's policy form an RCE. -/
theorem firmModel_isRCE {β d A0 A1 H0 H1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hH : |H1| ≤ 1) (hfix : mapM 1 β d A0 A1 (H0, H1) = (H0, H1)) :
    (firmModel β d A0 A1).IsRCE (fun X _ => lawH H0 H1 X)
      (fun x X _ => firmH β d A0 A1 H0 H1 x X) := by
  refine ⟨⟨fun x X _ => firmV β d A0 A1 H0 H1 x X, fun x X _ => ?_⟩, ?_⟩
  · exact eq_7_2_5 hβ0 hβ1 hd hH x X
  · funext X z
    have h := eq_7_2_10 one_ne_zero β d A0 A1 H0 H1 X
    rw [hfix, div_one, one_mul] at h
    exact h

/-- An RCE of the §7.2 model exists in the sense of §7.3. -/
theorem firmModel_rce_exists {β d A0 A1 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hd : 0 < d)
    (hA1 : 0 < A1) : ∃ G h, (firmModel β d A0 A1).IsRCE G h := by
  obtain ⟨⟨H0, H1⟩, ⟨hH, hfix, -⟩, -⟩ := ree_exists_unique (A0 := A0) one_pos hβ0 hβ1 hd hA1
  exact ⟨_, _, firmModel_isRCE hβ0 hβ1 hd hH hfix⟩

end LS.RecursiveEquilibriumI
