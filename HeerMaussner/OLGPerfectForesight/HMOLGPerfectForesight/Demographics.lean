/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Demographics

Heer and Maußner (HM), §10.3, pp. 561–563, and §10.5, pp. 590–602.

* (10.18), p. 563: with constant survival `φ^s` and population growth `n`, the age shares
  `μ^s = N^s/N` satisfy `μ^s = φ^{s−1}μ^{s−1}/(1 + n)` (`eq_10_18`); the book's normalisation
  `μ^s = w^s/Σ w`, `w¹ = 1`, `w^{s+1} = φ^s w^s/(1 + n)` gives shares summing to one that satisfy
  (10.18) (`ageShare_sum`, `ageShare_recursion`), with closed form
  `w^{s+1} = Π_{i ≤ s} φ^i/(1 + n)^s` (`ageWeight_closed_form`), and (10.17) `N = Σ N μ^s`
  (`eq_10_17`).
* Footnote 22, p. 562, for every lifetime `T` (the book proves `T = 2` and says the general case is
  "straightforward"): if newborns grow at `n` and survival is constant, every cohort and the total
  population grow at `n` (`fn22_cohort_growth`, `fn22_population_growth`).
* (10.54), p. 599: with time-varying fertility and survival, once `n_t = n` and `φ_t = φ` from
  `t₀` on, the population grows at `n` exactly from `t₀ + T − 1` on, one lifetime later
  (`eq_10_54_growth_after_lifetime`); the two-generation example of pp. 600–602:
  `g₀ = g₁ = n`, `1 + g₂ = (2 + 2n)/(2 + n)`, `g₃ = 0` (`demog_two_generation_example`).
* Item 9 of the equilibrium of §10.5.1, p. 596, corrected: the distribution law
  `F_{t+1}(s + 1, j, ·) = φ^s (N_t/N_{t+1}) (a′_s)_# F_t(s, j, ·)` for `s = 1, …, T − 1` (not
  `74`), with newborns `F_{t+1}(1, j, 0) = Γ(ε_j)N¹_{t+1}/N_{t+1}`, keeps total mass one
  (`item9_mass_one`); when the policy is invertible it is the printed inverse form
  (`item9_inverse_form`).
* p. 602: a long-run old-age dependency ratio of 44% means `1/0.44 ∈ (2.27, 2.28)`, about 2.3
  workers per retiree (`demog_workers_per_retiree`).
-/

namespace HM.OLGPerfectForesight

open Finset

/-- HM, (10.18), p. 563: if `N^s_t = φ^{s−1}N^{s−1}_{t−1}` and `N_t = (1 + n)N_{t−1}`, the age
shares `μ^s_t = N^s_t/N_t` satisfy `μ^s_t = φ^{s−1}μ^{s−1}_{t−1}/(1 + n)`. -/
theorem eq_10_18 {Ns Ns1 N N1 φ n : ℝ} (hN1 : N1 ≠ 0) (hn : 1 + n ≠ 0)
    (hcoh : Ns = φ * Ns1) (hpop : N = (1 + n) * N1) : Ns / N = φ * (Ns1 / N1) / (1 + n) := by
  rw [hcoh, hpop]
  field_simp

/-- HM, p. 563: the unnormalised age weights `w¹ = 1`, `w^{s+1} = φ^s w^s/(1 + n)`. -/
noncomputable def ageWeight (φ : ℕ → ℝ) (n : ℝ) : ℕ → ℝ
  | 0 => 1
  | s + 1 => φ (s + 1) * ageWeight φ n s / (1 + n)

/-- HM, p. 563: the age shares `μ^{s+1} = w^{s+1}/Σ_{i<T} w^{i+1}` (age `s + 1`, `s < T`). -/
noncomputable def ageShare (φ : ℕ → ℝ) (n : ℝ) (T : ℕ) (s : ℕ) : ℝ :=
  ageWeight φ n s / ∑ i ∈ range T, ageWeight φ n i

/-- The age weights in closed form: `w^{s+1} = Π_{i=1}^{s} φ^i/(1 + n)^s`. -/
theorem ageWeight_closed_form (φ : ℕ → ℝ) {n : ℝ} (hn : 1 + n ≠ 0) (s : ℕ) :
    ageWeight φ n s = (∏ i ∈ range s, φ (i + 1)) / (1 + n) ^ s := by
  induction s with
  | zero => simp [ageWeight]
  | succ s ih =>
    simp only [ageWeight, ih, Finset.prod_range_succ, pow_succ]
    field_simp

/-- The age weights are positive when survival probabilities are positive and `n > −1`. -/
theorem ageWeight_pos {φ : ℕ → ℝ} {n : ℝ} (hφ : ∀ s, 0 < φ s) (hn : 0 < 1 + n) (s : ℕ) :
    0 < ageWeight φ n s := by
  induction s with
  | zero => simp [ageWeight]
  | succ s ih => simp only [ageWeight]; exact div_pos (mul_pos (hφ _) ih) hn

/-- HM, p. 563: the normalised shares sum to one. -/
theorem ageShare_sum {φ : ℕ → ℝ} {n : ℝ} {T : ℕ} (hφ : ∀ s, 0 < φ s) (hn : 0 < 1 + n)
    (hT : 0 < T) : ∑ s ∈ range T, ageShare φ n T s = 1 := by
  have hpos : 0 < ∑ i ∈ range T, ageWeight φ n i :=
    Finset.sum_pos (fun i _ => ageWeight_pos hφ hn i) (Finset.nonempty_range_iff.2 hT.ne')
  unfold ageShare
  rw [← Finset.sum_div, div_self hpos.ne']

/-- HM, (10.18), p. 563: the normalised shares satisfy `μ^{s+1} = φ^s μ^s/(1 + n)`. -/
theorem ageShare_recursion (φ : ℕ → ℝ) (n : ℝ) (T s : ℕ) :
    ageShare φ n T (s + 1) = φ (s + 1) * ageShare φ n T s / (1 + n) := by
  unfold ageShare
  simp only [ageWeight]
  ring

/-- HM, (10.17), p. 562: with shares summing to one, `N_t = Σ_s N_t μ^s = Σ_s N^s_t`. -/
theorem eq_10_17 {T : ℕ} {N : ℝ} {μ : ℕ → ℝ} (hμ : ∑ s ∈ range T, μ s = 1) :
    N = ∑ s ∈ range T, N * μ s := by
  rw [← Finset.mul_sum, hμ, mul_one]

/-- HM, footnote 22, p. 562, for any lifetime: if newborns grow at `n`,
`N¹_{t+1} = (1 + n)N¹_t`, and `N^{s+1}_{t+1} = φ^s N^s_t` for all `t ∈ ℤ`, then every cohort
grows at `n`. -/
theorem fn22_cohort_growth {N : ℕ → ℤ → ℝ} {φ : ℕ → ℝ} {n : ℝ}
    (hbirth : ∀ t, N 1 (t + 1) = (1 + n) * N 1 t)
    (hsurv : ∀ s t, N (s + 1) (t + 1) = φ s * N s t) :
    ∀ s, 1 ≤ s → ∀ t, N s (t + 1) = (1 + n) * N s t := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    intro t
    rcases Nat.lt_or_ge s 1 with h | h
    · rw [show s = 0 by omega]; exact hbirth t
    · have e1 : N (s + 1) t = φ s * N s (t - 1) := by
        have := hsurv s (t - 1); rwa [sub_add_cancel] at this
      have e2 : N s t = (1 + n) * N s (t - 1) := by
        have := ih h (t - 1); rwa [sub_add_cancel] at this
      rw [hsurv, e1, e2]
      ring

/-- HM, footnote 22, p. 562 ("straightforward to generalize … to a longer lifetime"): the total
population `N_t = Σ_{s=1}^T N^s_t` grows at `n`. -/
theorem fn22_population_growth {N : ℕ → ℤ → ℝ} {φ : ℕ → ℝ} {n : ℝ} (T : ℕ)
    (hbirth : ∀ t, N 1 (t + 1) = (1 + n) * N 1 t)
    (hsurv : ∀ s t, N (s + 1) (t + 1) = φ s * N s t) (t : ℤ) :
    ∑ s ∈ range T, N (s + 1) (t + 1) = (1 + n) * ∑ s ∈ range T, N (s + 1) t := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ =>
    fn22_cohort_growth hbirth hsurv (s + 1) (by omega) t

/-- HM, (10.54), p. 599: with `N¹_t = (1 + n_t)N¹_{t−1}` and `N^{s+1}_t = φ^s_{t−1}N^s_{t−1}`,
if `n_t = n` for `t > t₀` and `φ^s_t = φ^s` for `t ≥ t₀`, then cohort `s` grows at `n` from
`t₀ + s − 1` on. -/
theorem eq_10_54_cohort {N : ℕ → ℤ → ℝ} {φt : ℕ → ℤ → ℝ} {nt : ℤ → ℝ} {φ : ℕ → ℝ} {n : ℝ}
    {t0 : ℤ} (hbirth : ∀ t, N 1 t = (1 + nt t) * N 1 (t - 1))
    (hsurv : ∀ s t, N (s + 1) t = φt s (t - 1) * N s (t - 1))
    (hn : ∀ t, t0 < t → nt t = n) (hφ : ∀ s t, t0 ≤ t → φt s t = φ s) :
    ∀ s : ℕ, 1 ≤ s → ∀ t : ℤ, t0 + (s : ℤ) - 1 ≤ t → N s (t + 1) = (1 + n) * N s t := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    intro t ht
    push_cast at ht
    rcases Nat.lt_or_ge s 1 with h | h
    · have hs0 : s = 0 := by omega
      subst hs0
      have e := hbirth (t + 1)
      rw [add_sub_cancel_right, hn (t + 1) (by push_cast at ht; omega)] at e
      exact e
    · have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast h
      have e1 : N (s + 1) (t + 1) = φ s * N s t := by
        have := hsurv s (t + 1)
        rwa [add_sub_cancel_right, hφ s t (by omega)] at this
      have e2 : N (s + 1) t = φ s * N s (t - 1) := by
        rw [hsurv s t, hφ s (t - 1) (by omega)]
      have e3 : N s t = (1 + n) * N s (t - 1) := by
        have := ih h (t - 1) (by omega)
        rwa [sub_add_cancel] at this
      rw [e1, e2, e3]
      ring

/-- HM, (10.54) and pp. 600–602: after fertility and survival become constant at `t₀`, the
population growth rate equals `n` exactly from `t₀ + T − 1` on (one lifetime later); before,
`g^N_t` and `n_t` differ for a non-stationary population. -/
theorem eq_10_54_growth_after_lifetime {N : ℕ → ℤ → ℝ} {φt : ℕ → ℤ → ℝ} {nt : ℤ → ℝ}
    {φ : ℕ → ℝ} {n : ℝ} {t0 : ℤ} (T : ℕ) (hbirth : ∀ t, N 1 t = (1 + nt t) * N 1 (t - 1))
    (hsurv : ∀ s t, N (s + 1) t = φt s (t - 1) * N s (t - 1))
    (hn : ∀ t, t0 < t → nt t = n) (hφ : ∀ s t, t0 ≤ t → φt s t = φ s) {t : ℤ}
    (ht : t0 + T - 1 ≤ t) :
    ∑ s ∈ range T, N (s + 1) (t + 1) = (1 + n) * ∑ s ∈ range T, N (s + 1) t := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsT : s < T := Finset.mem_range.1 hs
  have : (s : ℤ) + 1 ≤ T := by exact_mod_cast hsT
  exact eq_10_54_cohort hbirth hsurv hn hφ (s + 1) (by omega) t (by push_cast; omega)

/-- HM, pp. 600–602 (two generations, survival one): newborns grow at `n` up to period 1 and not
after (`N¹_t = (1 + n)N¹_{t−1}` for `t ≤ 1`, `N¹_t = N¹_{t−1}` for `t ≥ 2`), and
`N_t = N¹_t + N¹_{t−1}`. Then `1 + g₀ = 1 + g₁ = 1 + n`, `1 + g₂ = (2 + 2n)/(2 + n)`, `g₃ = 0`. -/
theorem demog_two_generation_example {N1 : ℤ → ℝ} {n : ℝ} (hn : 0 < 1 + n)
    (hpos : 0 < N1 (-2)) (hgrow : ∀ t, t ≤ 1 → N1 t = (1 + n) * N1 (t - 1))
    (hstop : ∀ t, 2 ≤ t → N1 t = N1 (t - 1)) :
    let N : ℤ → ℝ := fun t => N1 t + N1 (t - 1)
    N 0 / N (-1) = 1 + n ∧ N 1 / N 0 = 1 + n ∧ N 2 / N 1 = (2 + 2 * n) / (2 + n) ∧
      N 3 / N 2 = 1 := by
  intro N
  have e1 : N1 (-1) = (1 + n) * N1 (-2) := hgrow (-1) (by norm_num)
  have e0 : N1 0 = (1 + n) * N1 (-1) := hgrow 0 (by norm_num)
  have e11 : N1 1 = (1 + n) * N1 0 := hgrow 1 (by norm_num)
  have e2 : N1 2 = N1 1 := hstop 2 (by norm_num)
  have e3 : N1 3 = N1 2 := hstop 3 (by norm_num)
  have h2n : 0 < 2 + n := by linarith
  simp only [N]
  norm_num
  rw [e3, e2, e11, e0, e1]
  set a := N1 (-2)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  ring

/-- HM, §10.5.1, item 9, p. 596 (corrected): the law of motion of the distribution over age
`s ∈ {1, …, T}`, type `j` and a finite asset grid `A`: for `s = 1, …, T − 1`,
`F_{t+1}(s + 1, j, a′) = φ^s (N_t/N_{t+1}) Σ_{a : a′_s(j, a) = a′} F_t(s, j, a)`, and newborns
`F_{t+1}(1, j, a) = Γ_j N¹_{t+1}/N_{t+1}` at `a = a₀` (zero wealth). -/
noncomputable def item9Next {J A : Type*} [Fintype A] [DecidableEq A] (T : ℕ) (φ : ℕ → ℝ)
    (Nt Nt1 Nb : ℝ) (Γ : J → ℝ) (a0 : A) (pol : ℕ → J → A → A) (F : ℕ → J → A → ℝ) :
    ℕ → J → A → ℝ := fun s j a' =>
  if s = 1 then (if a' = a0 then Γ j * Nb / Nt1 else 0)
  else if s ≤ T then φ (s - 1) * (Nt / Nt1) *
    ∑ a ∈ Finset.univ.filter (fun a => pol (s - 1) j a = a'), F (s - 1) j a
  else 0

/-- HM, §10.5.1, item 9, p. 596 (corrected): the law of motion keeps total mass one. With
`m_s = Σ_{j,a} F_t(s, j, a)` the age-`s` mass, the cohort law (10.54) in shares,
`N_{t+1} = N¹_{t+1} + N_t Σ_{s=1}^{T−1} φ^s m_s`, and `Σ_j Γ_j = 1`, the next distribution has
mass `Σ_{s=1}^T Σ_{j,a} F_{t+1}(s, j, a) = 1`. -/
theorem item9_mass_one {J A : Type*} [Fintype J] [Fintype A] [DecidableEq A] {T : ℕ} (hT : 1 ≤ T)
    (φ : ℕ → ℝ) {Nt Nt1 Nb : ℝ} (hN : Nt1 ≠ 0) (Γ : J → ℝ) (hΓ : ∑ j, Γ j = 1) (a0 : A)
    (pol : ℕ → J → A → A) (F : ℕ → J → A → ℝ)
    (hcoh : Nt1 = Nb + Nt * ∑ s ∈ range (T - 1), φ (s + 1) * ∑ j, ∑ a, F (s + 1) j a) :
    ∑ s ∈ range T, ∑ j, ∑ a, item9Next T φ Nt Nt1 Nb Γ a0 pol F (s + 1) j a = 1 := by
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have hbirth : ∑ j, ∑ a, item9Next (T' + 1) φ Nt Nt1 Nb Γ a0 pol F (0 + 1) j a = Nb / Nt1 := by
    simp only [item9Next, zero_add, ite_true]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_div, ← Finset.sum_mul, hΓ, one_mul]
  have hrest : ∀ s ∈ range T', ∑ j, ∑ a, item9Next (T' + 1) φ Nt Nt1 Nb Γ a0 pol F (s + 1 + 1) j a
      = φ (s + 1) * (Nt / Nt1) * ∑ j, ∑ a, F (s + 1) j a := by
    intro s hs
    have hsT : s < T' := Finset.mem_range.1 hs
    have h1 : s + 1 + 1 ≠ 1 := by omega
    have h2 : s + 1 + 1 ≤ T' + 1 := by omega
    simp only [item9Next, h1, h2, ite_false, ite_true, Nat.add_sub_cancel]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact Finset.sum_fiberwise (Finset.univ) (pol (s + 1) j) (F (s + 1) j)
  rw [Finset.sum_congr rfl hrest, hbirth]
  simp only [Nat.add_sub_cancel] at hcoh
  have : ∑ s ∈ range T', φ (s + 1) * (Nt / Nt1) * ∑ j, ∑ a, F (s + 1) j a
      = Nt / Nt1 * ∑ s ∈ range T', φ (s + 1) * ∑ j, ∑ a, F (s + 1) j a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [this, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hN]
  linarith

/-- HM, §10.5.1, item 9, p. 596: when the policy `a′_s(j, ·)` is a bijection of the grid (the book
assumes invertibility, footnote 40), the law is the printed one,
`F_{t+1}(s + 1, j, a′) = φ^s(N_t/N_{t+1})F_t(s, j, a′^{−1}(a′))`. -/
theorem item9_inverse_form {J A : Type*} [Fintype A] [DecidableEq A] {T : ℕ} (φ : ℕ → ℝ)
    (Nt Nt1 Nb : ℝ) (Γ : J → ℝ) (a0 : A) (pol : ℕ → J → A → A) (F : ℕ → J → A → ℝ)
    (e : ℕ → J → A ≃ A) (he : ∀ s j a, pol s j a = e s j a) {s : ℕ} (hs1 : 1 ≤ s) (hsT : s < T)
    (j : J) (a' : A) :
    item9Next T φ Nt Nt1 Nb Γ a0 pol F (s + 1) j a'
      = φ s * (Nt / Nt1) * F s j ((e s j).symm a') := by
  have h1 : s + 1 ≠ 1 := by omega
  have h2 : s + 1 ≤ T := by omega
  simp only [item9Next, h1, h2, ite_false, ite_true, Nat.add_sub_cancel]
  congr 1
  have : Finset.univ.filter (fun a => pol s j a = a') = {(e s j).symm a'} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, he]
    exact ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
  rw [this, Finset.sum_singleton]

/-- HM, p. 602: a dependency ratio of 44% means `1/0.44 ∈ (2.27, 2.28)`, i.e. about 2.3 workers
per retiree. -/
theorem demog_workers_per_retiree : (2.27 : ℝ) < 1 / 0.44 ∧ (1 : ℝ) / 0.44 < 2.28 := by
  norm_num

end HM.OLGPerfectForesight
