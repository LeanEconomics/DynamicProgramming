/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCredibleGovernmentI.Repeated

/-!
# The finitely repeated economy

LS, §24.4, p. 1020, and footnote 8: "In a finite horizon economy with a unique Nash equilibrium,
we won't be able to sustain anything better than a Nash equilibrium outcome in any earlier
period."

The one-period economy is repeated `T` times. Profiles are those of the infinite economy
(`CGProfile`), used only after histories of length `< T`; the value of `n` remaining periods is
`(1 − δ) ∑_{s < n} δˢ r_s` (`fin_U`, the truncation of (24.5.1), computed recursively), and an SPE
of the `T`-fold repetition (`fin_IsSPE`) is Definition 6 after every history of length `< T`.

* `fin_U_succ`, `fin_U_const`: the recursion and the value of a constant profile.
* `fin_unique_nash`: if the one-period economy has a unique Nash equilibrium `(x^N, y^N)`, every
  SPE of the `T`-fold repetition prescribes `(x^N, y^N)` after every history (backward
  induction).
-/

namespace LS.CredibleGovernmentI

open Miao.DynamicGames

variable {X Y : Type*}

/-- The value `(1 − δ) ∑_{s < n} δˢ r(x_s, y_s)` of the first `n` periods of a profile. -/
noncomputable def fin_U (δ : ℝ) (r : X → Y → ℝ) : ℕ → CGProfile X Y → ℝ
  | 0, _ => 0
  | n + 1, σ => (1 - δ) * r (σ []).1 (σ []).2 + δ * fin_U δ r n (cg_cont σ [σ []])

/-- Definition 6 for the `T`-fold repetition (LS, §24.4): after every history `h` of length
`< T`, the prescribed pair is competitive and no one-period deviation `η` pays, with the
remaining `T − |h| − 1` periods valued by `fin_U`. -/
def fin_IsSPE (δ : ℝ) (r : X → Y → ℝ) (C : Set (X × Y)) (T : ℕ) (σ : CGProfile X Y) : Prop :=
  ∀ h : List (X × Y), h.length < T → σ h ∈ C ∧ ∀ η,
    (1 - δ) * r (σ h).1 η + δ * fin_U δ r (T - h.length - 1) (cg_cont σ (h ++ [((σ h).1, η)])) ≤
      (1 - δ) * r (σ h).1 (σ h).2 + δ * fin_U δ r (T - h.length - 1) (cg_cont σ (h ++ [σ h]))

/-- The recursion `fin_U (n + 1) σ = (1 − δ) r(σ₁) + δ fin_U n (σ|_{σ₁})`. -/
theorem fin_U_succ (δ : ℝ) (r : X → Y → ℝ) (n : ℕ) (σ : CGProfile X Y) :
    fin_U δ r (n + 1) σ = (1 - δ) * r (σ []).1 (σ []).2 + δ * fin_U δ r n (cg_cont σ [σ []]) :=
  rfl

/-- The value of `n` periods of a constant profile is `(1 − δⁿ) r(q)`. -/
theorem fin_U_const (δ : ℝ) (r : X → Y → ℝ) (q : X × Y) (n : ℕ) :
    fin_U δ r n (fun _ => q) = (1 - δ ^ n) * r q.1 q.2 := by
  induction n with
  | zero => simp [fin_U]
  | succ n ih =>
    rw [fin_U_succ]
    have e : cg_cont (fun _ : List (X × Y) => q) [q] = fun _ => q := rfl
    rw [e, ih]
    ring

/-- **LS, §24.4, p. 1020.** If `(x^N, y^N)` is the unique Nash equilibrium of the one-period
economy and `0 ≤ δ < 1`, then every SPE of the `T`-fold repetition prescribes `(x^N, y^N)`
after every history: nothing better than the Nash outcome can be sustained in any period. -/
theorem fin_unique_nash {δ : ℝ} {r : X → Y → ℝ} {C : Set (X × Y)} (hδ1 : δ < 1) {xN : X}
    {yN : Y} (huniq : ∀ x y, (x, y) ∈ C → (∀ η, r x η ≤ r x y) → x = xN ∧ y = yN) {T : ℕ}
    {σ : CGProfile X Y} (hσ : fin_IsSPE δ r C T σ) :
    ∀ h : List (X × Y), h.length < T → σ h = (xN, yN) := by
  have h1 : 0 < 1 - δ := by linarith
  have key : ∀ k, ∀ h : List (X × Y), h.length + k = T →
      fin_U δ r k (cg_cont σ h) = fin_U δ r k (fun _ => (xN, yN)) ∧
        (0 < k → σ h = (xN, yN)) := by
    intro k
    induction k with
    | zero => exact fun h _ => ⟨rfl, fun h0 => absurd h0 (lt_irrefl 0)⟩
    | succ k ih =>
      intro h hlen
      have hlt : h.length < T := by omega
      have hk : T - h.length - 1 = k := by omega
      have hch : ∀ q, fin_U δ r k (cg_cont σ (h ++ [q])) = fin_U δ r k (fun _ => (xN, yN)) :=
        fun q => (ih (h ++ [q]) (by simp; omega)).1
      obtain ⟨hC, hdev⟩ := hσ h hlt
      rw [hk] at hdev
      have hN : σ h = (xN, yN) := by
        have hbr : ∀ η, r (σ h).1 η ≤ r (σ h).1 (σ h).2 := by
          intro η
          have := hdev η
          rw [hch, hch] at this
          have : (1 - δ) * r (σ h).1 η ≤ (1 - δ) * r (σ h).1 (σ h).2 := by linarith
          exact le_of_mul_le_mul_left this h1
        obtain ⟨e1, e2⟩ := huniq _ _ hC hbr
        exact Prod.ext e1 e2
      refine ⟨?_, fun _ => hN⟩
      have e0 : cg_cont σ h [] = σ h := by simp [cg_cont]
      rw [fin_U_succ, fin_U_succ, e0, cg_cont_cont, hch, hN]
      rfl
  intro h hlen
  exact (key (T - h.length) h (by omega)).2 (by omega)

end LS.CredibleGovernmentI
