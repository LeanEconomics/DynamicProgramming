/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRecursiveEquilibriumII.Recursive
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A closed-form recursive competitive equilibrium

Ljungqvist and Sargent (LS), §12.7–§12.9, pp. 488–496: a concrete instance of the recursive
planning problem and of the recursive competitive equilibrium with Arrow securities.

Brock and Mirman's economy with labour (the model of footnote 1, p. 472): `u(c, ℓ) = log c +
θ log ℓ`, `F(k, n) = k^α n^{1−α}`, full depreciation `δ = 1`, a finite Markov chain for `s` with
positive values `s`. The planner's policies are
`N = (1 − α)/((1 − α) + θ(1 − αβ))`, `C = (1 − αβ)AsF(K, N)`, `K' = αβAsF(K, N)`, and they
satisfy (12.7.2a) and (12.7.5) at every state with `K, A > 0` (`bm_planner`). By
`theorem_12_9_2` they, with the prices of (12.9.6), form a recursive competitive equilibrium
(`bm_isRCE`); this shows the hypotheses of the verification theorem are satisfiable. The
partial derivatives used are the true ones (`bm_Fk_deriv`, `bm_Fn_deriv`).
-/

namespace LS.RecursiveEquilibriumII

variable {S : Type*}

/-- The Brock–Mirman economy with labour: `u_c = 1/c`, `u_ℓ = θ/ℓ`, `F = k^α n^{1−α}`, `δ = 1`. -/
noncomputable def bmEconomy (β α θ : ℝ) (sv : S → ℝ) (P : S → S → ℝ) : RecEconomy S where
  β := β
  δ := 1
  sv := sv
  P := P
  uc := fun c _ => 1 / c
  ul := fun _ ℓ => θ / ℓ
  F := fun k n => k ^ α * n ^ (1 - α)
  Fk := fun k n => α * k ^ (α - 1) * n ^ (1 - α)
  Fn := fun k n => (1 - α) * k ^ α * n ^ (-α)

/-- The planner's labour supply `N = (1 − α)/((1 − α) + θ(1 − αβ))`. -/
noncomputable def bmN (β α θ : ℝ) : ℝ := (1 - α) / ((1 - α) + θ * (1 - α * β))

/-- The planner's consumption `C = (1 − αβ)AsF(K, N)`. -/
noncomputable def bmC (β α θ : ℝ) (sv : S → ℝ) (X : ℝ × ℝ × S) : ℝ :=
  (1 - α * β) * (X.2.1 * sv X.2.2) * (X.1 ^ α * bmN β α θ ^ (1 - α))

/-- The planner's capital choice `K' = αβAsF(K, N)`. -/
noncomputable def bmK (β α θ : ℝ) (sv : S → ℝ) (X : ℝ × ℝ × S) : ℝ :=
  α * β * (X.2.1 * sv X.2.2) * (X.1 ^ α * bmN β α θ ^ (1 - α))

/-- `F_k = αk^{α−1}n^{1−α}` is the partial derivative of `k^α n^{1−α}` in `k`. -/
theorem bm_Fk_deriv {α k n : ℝ} (hk : 0 < k) :
    HasDerivAt (fun x => x ^ α * n ^ (1 - α)) (α * k ^ (α - 1) * n ^ (1 - α)) k :=
  (Real.hasDerivAt_rpow_const (p := α) (Or.inl hk.ne')).mul_const _

/-- `F_n = (1 − α)k^α n^{−α}` is the partial derivative of `k^α n^{1−α}` in `n`. -/
theorem bm_Fn_deriv {α k n : ℝ} (hn : 0 < n) :
    HasDerivAt (fun y => k ^ α * y ^ (1 - α)) ((1 - α) * k ^ α * n ^ (-α)) n := by
  have h := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hn.ne')).const_mul (k ^ α)
  refine h.congr_deriv ?_
  rw [show (1 : ℝ) - α - 1 = -α by ring]
  ring

/-- `αk^{α−1}n^{1−α} = αF(k, n)/k`. -/
theorem bm_Fk_eq {α k n : ℝ} (hk : 0 < k) :
    α * k ^ (α - 1) * n ^ (1 - α) = α * (k ^ α * n ^ (1 - α)) / k := by
  rw [Real.rpow_sub_one hk.ne']
  field_simp

/-- `(1 − α)k^α n^{−α} = (1 − α)F(k, n)/n`. -/
theorem bm_Fn_eq {α k n : ℝ} (hn : 0 < n) :
    (1 - α) * k ^ α * n ^ (-α) = (1 - α) * (k ^ α * n ^ (1 - α)) / n := by
  rw [show -α = (1 - α) - 1 by ring, Real.rpow_sub_one hn.ne']
  field_simp

/-- Euler's theorem for `k^α n^{1−α}`. -/
theorem bm_euler {α k n : ℝ} (hk : 0 < k) (hn : 0 < n) :
    k ^ α * n ^ (1 - α) =
      α * k ^ (α - 1) * n ^ (1 - α) * k + (1 - α) * k ^ α * n ^ (-α) * n := by
  rw [bm_Fk_eq hk, bm_Fn_eq hn]
  field_simp
  ring

theorem bmN_pos {β α θ : ℝ} (hα1 : α < 1) (hθ : 0 < θ) (hαβ : α * β < 1) :
    0 < bmN β α θ := by
  unfold bmN
  have : 0 < 1 - α := by linarith
  have : 0 < 1 - α * β := by linarith
  positivity

/-- LS, (12.7.2a), (12.7.5a, b), pp. 488–489: the Brock–Mirman policies satisfy the planner's
feasibility and first-order conditions at every state with `K > 0`, `A > 0`, when `0 < α < 1`,
`0 < β`, `αβ < 1`, `θ > 0`, every event value is positive and `P` has unit row sums. -/
theorem bm_planner [Fintype S] {β α θ : ℝ} {sv : S → ℝ} {P : S → S → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hαβ : α * β < 1) (hθ : 0 < θ) (hsv : ∀ s, 0 < sv s)
    (hP : ∀ s, ∑ s', P s s' = 1) :
    (bmEconomy β α θ sv P).PlannerRec {X | 0 < X.1 ∧ 0 < X.2.1} (bmC β α θ sv)
      (fun _ => bmN β α θ) (bmK β α θ sv) := by
  set M := bmEconomy β α θ sv P with hM
  have hN := bmN_pos hα1 hθ hαβ
  have h1αβ : 0 < 1 - α * β := by linarith
  have hY : ∀ X : ℝ × ℝ × S, 0 < X.1 → 0 < X.2.1 →
      0 < X.2.1 * sv X.2.2 * (X.1 ^ α * bmN β α θ ^ (1 - α)) := fun X hK hA => by
    have := hsv X.2.2
    have := Real.rpow_pos_of_pos hK α
    have := Real.rpow_pos_of_pos hN (1 - α)
    positivity
  refine ⟨fun X _ => ?_, fun X hX => ?_, fun X hX => ?_⟩
  · simp only [M, bmEconomy, RecEconomy.tfp, bmC, bmK]
    ring
  · have hYX := hY X hX.1 hX.2
    simp only [M, bmEconomy, RecEconomy.tfp, RecEconomy.PUl, RecEconomy.PUc, bmC]
    rw [bm_Fn_eq hN]
    have hD : 0 < (1 - α) + θ * (1 - α * β) := by
      have : 0 < 1 - α := by linarith
      positivity
    have h1N : 1 - bmN β α θ = θ * (1 - α * β) / ((1 - α) + θ * (1 - α * β)) := by
      unfold bmN
      field_simp
      ring
    rw [h1N]
    have hNe : bmN β α θ = (1 - α) / ((1 - α) + θ * (1 - α * β)) := rfl
    have hYX' : X.2.1 * sv X.2.2 * (X.1 ^ α * bmN β α θ ^ (1 - α)) ≠ 0 := hYX.ne'
    have h1a : (1 - α) ≠ 0 := by linarith
    have hA0 : X.2.1 ≠ 0 := hX.2.ne'
    have hs0 : sv X.2.2 ≠ 0 := (hsv _).ne'
    have hKa : X.1 ^ α ≠ 0 := (Real.rpow_pos_of_pos hX.1 α).ne'
    have hNa : bmN β α θ ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hN (1 - α)).ne'
    field_simp
    rw [hNe]
    field_simp
  · have hYX := hY X hX.1 hX.2
    set Y := X.2.1 * sv X.2.2 * (X.1 ^ α * bmN β α θ ^ (1 - α)) with hYdef
    have hK' : 0 < bmK β α θ sv X := by
      unfold bmK
      rw [show α * β * (X.2.1 * sv X.2.2) * (X.1 ^ α * bmN β α θ ^ (1 - α)) =
        α * β * Y by rw [hYdef]; ring]
      positivity
    have hterm : ∀ s', M.P X.2.2 s' *
        (M.PUc (bmC β α θ sv) (fun _ => bmN β α θ) (M.next X (bmK β α θ sv X) s') /
          M.PUc (bmC β α θ sv) (fun _ => bmN β α θ) X) *
        (M.tfp (M.next X (bmK β α θ sv X) s') *
          M.Fk (bmK β α θ sv X) ((fun _ => bmN β α θ) (M.next X (bmK β α θ sv X) s')) +
          (1 - M.δ)) = P X.2.2 s' / β := by
      intro s'
      have hA' : 0 < X.2.1 * sv X.2.2 := mul_pos hX.2 (hsv _)
      have hY' := hY (M.next X (bmK β α θ sv X) s') hK' hA'
      simp only [M, bmEconomy, RecEconomy.next, RecEconomy.PUc, RecEconomy.tfp, bmC] at hY' ⊢
      rw [bm_Fk_eq hK']
      set Y' := X.2.1 * sv X.2.2 * sv s' *
        (bmK β α θ sv X ^ α * bmN β α θ ^ (1 - α)) with hY'def
      have hKY : bmK β α θ sv X = α * β * Y := by
        simp only [bmK, hYdef]
        ring
      have hY'0 : Y' ≠ 0 := hY'.ne'
      have hC : (1 - α * β) * (X.2.1 * sv X.2.2 * sv s') *
          (bmK β α θ sv X ^ α * bmN β α θ ^ (1 - α)) = (1 - α * β) * Y' := by
        rw [hY'def]
        ring
      have hC0 : (1 - α * β) * (X.2.1 * sv X.2.2) * (X.1 ^ α * bmN β α θ ^ (1 - α)) =
          (1 - α * β) * Y := by
        rw [hYdef]
        ring
      rw [hC, hC0]
      have hF' : X.2.1 * sv X.2.2 * sv s' *
          (α * (bmK β α θ sv X ^ α * bmN β α θ ^ (1 - α)) / bmK β α θ sv X) =
          α * Y' / bmK β α θ sv X := by
        rw [hY'def]
        ring
      rw [hF', hKY]
      have hY0 : Y ≠ 0 := hYX.ne'
      have hα0' : α ≠ 0 := hα0.ne'
      have hβ0 : β ≠ 0 := hβ.ne'
      have h1 : (1 - α * β) ≠ 0 := h1αβ.ne'
      field_simp
      ring
    rw [Finset.sum_congr rfl fun s' _ => hterm s', ← Finset.sum_div, hP, mul_one_div]
    exact (div_self hβ.ne').symm

/-- LS, §12.9.2, pp. 495–496: in the Brock–Mirman economy the planner's policies and the prices
(12.9.6) form a recursive competitive equilibrium with Arrow securities on the states with
`K, A > 0`, with the household's rules (12.9.7) `σ^c = Ω^C`, `σ^n = Ω^N`. -/
theorem bm_isRCE [Fintype S] {β α θ : ℝ} {sv : S → ℝ} {P : S → S → ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hαβ : α * β < 1) (hθ : 0 < θ) (hsv : ∀ s, 0 < sv s)
    (hP : ∀ s, ∑ s', P s s' = 1) :
    ∃ (r w : ℝ × ℝ × S → ℝ) (Q : ℝ × ℝ × S → S → ℝ) (σa : ℝ → ℝ × ℝ × S → S → ℝ),
      (bmEconomy β α θ sv P).IsRCE {X | 0 < X.1 ∧ 0 < X.2.1} r w Q (bmK β α θ sv)
        (fun _ X => bmC β α θ sv X) (fun _ _ => bmN β α θ) σa := by
  have hN := bmN_pos hα1 hθ hαβ
  exact ⟨_, _, _, _, (bmEconomy β α θ sv P).theorem_12_9_2
    (bm_planner hα0 hα1 hβ hαβ hθ hsv hP) (fun X hX => bm_euler hX.1 hN)⟩

end LS.RecursiveEquilibriumII
