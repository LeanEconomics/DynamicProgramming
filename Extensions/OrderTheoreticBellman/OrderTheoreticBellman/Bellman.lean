/-
Copyright (c) 2026 Antonio Mele. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Mele
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import OrderTheoreticBellman.ExtendedReals

/-!
# The order-theoretic Bellman theorem

Kamihigashi, T. (2014), "Elementary results on solutions to the Bellman equation of dynamic
programming: existence, uniqueness, and convergence", *Economic Theory* 56(2): 251–273,
DOI `10.1007/s00199-013-0789-4`.

Numbering from RIEB DP2013-35, revised 2 Dec 2013, Thm 2.1 on p. 5, not checked against
the Springer print.

Theorem 2.1 concerns the liminf value. The discount satisfies `β ≥ 0`, including zero, under
Mathlib's `EReal` rules `0 * ⊥ = 0` and `⊥ + ⊤ = ⊥`.
-/

noncomputable section

open Filter Finset Function Topology
open StokeyLucasPrescott.DeterministicDP

namespace Kamihigashi.OrderTheoreticBellman

variable {X : Type*} (Γ : X → Set X)

/-- Feasible paths: `x (t + 1) ∈ Γ (x t)` for every date. -/
def Paths (Γ : X → Set X) : Set (ℕ → X) :=
  {x | ∀ t, x (t + 1) ∈ Γ (x t)}

/-- Feasible paths that start at `x0`. -/
def PathsFrom (Γ : X → Set X) (x0 : X) : Set (ℕ → X) :=
  {x | x ∈ Paths Γ ∧ x 0 = x0}

/-- The tail of a path. -/
def tailPlan (x : ℕ → X) : ℕ → X :=
  fun t => x (t + 1)

/-- The path that starts at `x0` and then follows `t`. -/
def consPlan (x0 : X) (t : ℕ → X) : ℕ → X
  | 0 => x0
  | n + 1 => t n

lemma tail_mem {Γ : X → Set X} {x : ℕ → X} (hx : x ∈ Paths Γ) :
    tailPlan x ∈ Paths Γ := by
  intro t
  simpa [tailPlan] using hx (t + 1)

lemma cons_mem {Γ : X → Set X} {x0 : X} {t : ℕ → X}
    (ht : t ∈ Paths Γ) (h0 : t 0 ∈ Γ x0) : consPlan x0 t ∈ Paths Γ := by
  intro k
  cases k with
  | zero => simpa [consPlan] using h0
  | succ k => simpa [consPlan] using ht k

lemma cons_tail (x : ℕ → X) : consPlan (x 0) (tailPlan x) = x := by
  funext n
  cases n <;> rfl

/-- A feasible path starting at `x0`, using that `Γ` is nonempty. -/
def arbitraryPath (hΓ : ∀ x, (Γ x).Nonempty) (x0 : X) : ℕ → X
  | 0 => x0
  | n + 1 => Classical.choose (hΓ (arbitraryPath hΓ x0 n))

lemma arbitraryPath_zero (hΓ : ∀ x, (Γ x).Nonempty) (x0 : X) :
    arbitraryPath Γ hΓ x0 0 = x0 := rfl

lemma arbitraryPath_succ (hΓ : ∀ x, (Γ x).Nonempty) (x0 : X) (n : ℕ) :
    arbitraryPath Γ hΓ x0 (n + 1) =
      Classical.choose (hΓ (arbitraryPath Γ hΓ x0 n)) := rfl

lemma arbitraryPath_mem (hΓ : ∀ x, (Γ x).Nonempty) (x0 : X) :
    arbitraryPath Γ hΓ x0 ∈ Paths Γ := by
  intro t
  rw [arbitraryPath_succ]
  exact Classical.choose_spec (hΓ (arbitraryPath Γ hΓ x0 t))

lemma PathsFrom_nonempty (hΓ : ∀ x, (Γ x).Nonempty) (x0 : X) :
    (PathsFrom Γ x0).Nonempty :=
  ⟨arbitraryPath Γ hΓ x0, arbitraryPath_mem Γ hΓ x0, arbitraryPath_zero Γ hΓ x0⟩

variable (u : X → X → EReal) (β : ℝ)

/-- Partial sum `Σ_{t < T} βᵗ u(xₜ, xₜ₊₁)`. -/
def psum (x : ℕ → X) (T : ℕ) : EReal :=
  ∑ t ∈ Finset.range T, ((β ^ t : ℝ) : EReal) * u (x t) (x (t + 1))

/-- Liminf present value of a path. -/
def Sinf (x : ℕ → X) : EReal :=
  liminf (psum u β x) atTop

/-- Paths whose liminf present value is not `⊥`. -/
def Paths0 : Set (ℕ → X) :=
  {x | x ∈ Paths Γ ∧ ⊥ < Sinf u β x}

/-- The value `v⋆(x₀) = ⨆ {Sinf x | x ∈ Paths Γ, x 0 = x₀}`. -/
def vstar (x0 : X) : EReal :=
  ⨆ x ∈ PathsFrom Γ x0, Sinf u β x

/-- The Bellman operator `Bv(x) = ⨆_{y ∈ Γ x} u(x, y) + β v(y)`. -/
def B (v : X → EReal) (x : X) : EReal :=
  ⨆ y ∈ Γ x, u x y + (β : EReal) * v y

/-- Finite-horizon return plus the discounted terminal value. -/
def horizon (v : X → EReal) (T : ℕ) (x : ℕ → X) : EReal :=
  psum u β x T + ((β ^ T : ℝ) : EReal) * v (x T)

lemma psum_succ (x : ℕ → X) (T : ℕ) :
    psum u β x (T + 1) =
      psum u β x T + ((β ^ T : ℝ) : EReal) * u (x T) (x (T + 1)) := by
  simp [psum, Finset.sum_range_succ]

lemma coe_pow_succ_mul (z : EReal) (n : ℕ) :
    (β : EReal) * (((β ^ n : ℝ) : EReal) * z) =
      ((β ^ (n + 1) : ℝ) : EReal) * z := by
  rw [← mul_assoc, ← EReal.coe_mul, ← pow_succ']

lemma mul_psum (hβ : 0 ≤ β) (x : ℕ → X) (T : ℕ) :
    (β : EReal) * psum u β x T =
      ∑ t ∈ Finset.range T,
        ((β ^ (t + 1) : ℝ) : EReal) * u (x t) (x (t + 1)) := by
  induction T with
  | zero => simp [psum]
  | succ T ih =>
    rw [psum_succ, EReal.left_distrib_of_nonneg_of_ne_top
        (EReal.coe_nonneg.mpr hβ) (EReal.coe_ne_top β), ih, Finset.sum_range_succ,
      coe_pow_succ_mul]

lemma psum_cons (hβ : 0 ≤ β) (x0 : X) (t : ℕ → X) (n : ℕ) :
    psum u β (consPlan x0 t) (n + 1) =
      u x0 (t 0) + (β : EReal) * psum u β t n := by
  induction n with
  | zero => simp [psum, consPlan, pow_zero, one_mul]
  | succ n ih =>
    rw [psum_succ, ih, consPlan, consPlan, psum_succ,
      EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hβ) (EReal.coe_ne_top β),
      coe_pow_succ_mul, add_assoc]

lemma horizon_succ_cons (hβ : 0 ≤ β) (v : X → EReal) (n : ℕ) (x0 : X) (t : ℕ → X) :
    horizon u β v (n + 1) (consPlan x0 t) =
      u x0 (t 0) + (β : EReal) * horizon u β v n t := by
  rw [horizon, horizon, psum_cons u β hβ x0 t n, consPlan]
  rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hβ) (EReal.coe_ne_top β),
    ← add_assoc, coe_pow_succ_mul]

lemma mul_biSup {ι : Type*} (hβ : 0 ≤ β) {s : Set ι} (hs : s.Nonempty) (g : ι → EReal) :
    (β : EReal) * ⨆ i ∈ s, g i = ⨆ i ∈ s, (β : EReal) * g i := by
  rcases hβ.eq_or_lt with rfl | hpos
  · simp only [EReal.coe_zero, zero_mul]
    exact (biSup_const hs).symm
  · exact map_iSup₂ (mulIso β hpos) fun i _ => g i

lemma add_biSup {ι : Type*} (c : EReal) (hc : c ≠ ⊤) {s : Set ι} (hs : s.Nonempty)
    (g : ι → EReal) : c + ⨆ i ∈ s, g i = ⨆ i ∈ s, c + g i := by
  cases c with
  | top => exact (hc rfl).elim
  | bot =>
    simp only [EReal.bot_add]
    exact (biSup_const hs).symm
  | coe a => exact map_iSup₂ (addIso a) fun i _ => g i

lemma add_mul_biSup_ereal {ι : Type*} (c : EReal) (hβ : 0 ≤ β) (hc : c ≠ ⊤) {s : Set ι}
    (hs : s.Nonempty) (g : ι → EReal) :
    c + (β : EReal) * ⨆ i ∈ s, g i = ⨆ i ∈ s, c + (β : EReal) * g i := by
  rw [mul_biSup β hβ hs, add_biSup c hc hs]

lemma B_mono (Γ : X → Set X) (hβ : 0 ≤ β) {v w : X → EReal} (hvw : v ≤ w) :
    B Γ u β v ≤ B Γ u β w := by
  intro x
  refine iSup₂_mono fun y _ => ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hvw y) (EReal.coe_nonneg.mpr hβ)) _

/-- `ε / 2ᵗ⁺¹ / (1 + β)ᵗ`, so that `βᵗ εₜ ≤ ε / 2ᵗ⁺¹` whenever `β ≥ 0`. -/
def epsNat (ε : ℝ) (t : ℕ) : ℝ :=
  ε / (2 : ℝ) ^ (t + 1) / (1 + β) ^ t

lemma epsNat_pos {ε : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β) (t : ℕ) : 0 < epsNat β ε t := by
  unfold epsNat
  exact div_pos (div_pos hε (pow_pos (by norm_num : (0 : ℝ) < 2) _))
    (pow_pos (by linarith : (0 : ℝ) < 1 + β) _)

lemma beta_pow_mul_eps {ε : ℝ} (hβ : 0 ≤ β) (hε : 0 ≤ ε) (t : ℕ) :
    β ^ t * epsNat β ε t ≤ ε / (2 : ℝ) ^ (t + 1) := by
  have hle : β ^ t ≤ (1 + β) ^ t :=
    pow_le_pow_left₀ hβ (by linarith : β ≤ 1 + β) t
  have hden : (0 : ℝ) < 2 ^ (t + 1) * (1 + β) ^ t :=
    mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _)
      (pow_pos (by linarith : (0 : ℝ) < 1 + β) _)
  unfold epsNat
  rw [div_div, ← mul_div_assoc, div_le_iff₀ hden]
  have hd : (2 : ℝ) ^ (t + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hrhs : (ε / (2 : ℝ) ^ (t + 1)) * (2 ^ (t + 1) * (1 + β) ^ t) =
      ε * (1 + β) ^ t := by
    rw [← mul_assoc, div_mul_cancel₀ ε hd]
  calc
    β ^ t * ε ≤ (1 + β) ^ t * ε := mul_le_mul_of_nonneg_right hle hε
    _ = ε * (1 + β) ^ t := mul_comm _ _
    _ = (ε / (2 : ℝ) ^ (t + 1)) * (2 ^ (t + 1) * (1 + β) ^ t) := hrhs.symm

lemma sum_half_le (T : ℕ) : ∑ t ∈ Finset.range T, (1 : ℝ) / 2 ^ (t + 1) ≤ 1 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ']
    have hscale : ∑ t ∈ Finset.range T, (1 : ℝ) / 2 ^ ((t + 1) + 1) =
        (1 / 2) * ∑ t ∈ Finset.range T, (1 : ℝ) / 2 ^ (t + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [pow_succ]
      field_simp
    rw [hscale]
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hc : (1 : ℝ) / 2 ^ (0 + 1) = 1 / 2 := by norm_num
    rw [hc]
    calc
      (1 / 2) * ∑ t ∈ Finset.range T, (1 : ℝ) / 2 ^ (t + 1) + 1 / 2
        ≤ (1 / 2) * 1 + 1 / 2 :=
          add_le_add_left (mul_le_mul_of_nonneg_left ih hhalf) _
      _ = 1 := by ring

lemma sum_eps_le {ε : ℝ} (hε : 0 ≤ ε) (T : ℕ) :
    ∑ t ∈ Finset.range T, ε / (2 : ℝ) ^ (t + 1) ≤ ε := by
  have hsum : ∑ t ∈ Finset.range T, ε / (2 : ℝ) ^ (t + 1) =
      ε * ∑ t ∈ Finset.range T, (1 : ℝ) / 2 ^ (t + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    exact (mul_one_div ε _).symm
  rw [hsum]
  exact mul_le_of_le_one_right hε (sum_half_le T)

/-- The accumulated one-step errors up to date `T`. -/
def errorSum (ε : ℝ) (T : ℕ) : EReal :=
  ∑ t ∈ Finset.range T, ((β ^ t * epsNat β ε t : ℝ) : EReal)

lemma sum_coe (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, ((f t : ℝ) : EReal) = (∑ t ∈ Finset.range T, f t : ℝ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, EReal.coe_add]

lemma errorSum_succ (ε : ℝ) (T : ℕ) :
    errorSum β ε (T + 1) = errorSum β ε T + ((β ^ T * epsNat β ε T : ℝ) : EReal) := by
  simp [errorSum, Finset.sum_range_succ]

lemma errorSum_le {ε : ℝ} (hε : 0 ≤ ε) (hβ : 0 ≤ β) (T : ℕ) :
    errorSum β ε T ≤ (ε : EReal) := by
  rw [show errorSum β ε T = (∑ t ∈ Finset.range T, β ^ t * epsNat β ε t : ℝ) from ?_,
    EReal.coe_le_coe_iff]
  · exact (Finset.sum_le_sum fun t _ => beta_pow_mul_eps β hβ hε t).trans (sum_eps_le hε T)
  · rw [errorSum]; exact sum_coe (fun t => β ^ t * epsNat β ε t) T

lemma coe_mul_ne_top {b : ℝ} (hb : 0 ≤ b) {z : EReal} (hz : z ≠ ⊤) :
    (b : EReal) * z ≠ ⊤ := by
  cases z with
  | top => exact absurd rfl hz
  | bot =>
    rcases hb.eq_or_lt with rfl | hb
    · simp
    · rw [EReal.coe_mul_bot_of_pos hb]
      exact bot_ne_top
  | coe z => simpa [EReal.coe_mul] using EReal.coe_ne_top (b * z)

lemma reward_ne_top {v : X → EReal} (hu : ∀ x y, u x y ≠ ⊤) (hne : ∀ x, v x ≠ ⊤)
    (hβ : 0 ≤ β) (x y : X) :
    u x y + (β : EReal) * v y ≠ ⊤ :=
  EReal.add_ne_top (hu x y) (coe_mul_ne_top hβ (hne y))

lemma eq_coe_of_ne_bot_of_ne_top {z : EReal} (hbot : z ≠ ⊥) (htop : z ≠ ⊤) :
    ∃ a : ℝ, z = a := by
  cases z with
  | bot => exact (hbot rfl).elim
  | top => exact (htop rfl).elim
  | coe a => exact ⟨a, rfl⟩

lemma coe_le_of_sub_lt {a ε : ℝ} {z : EReal} (hz : z ≠ ⊤)
    (h : ((a - ε : ℝ) : EReal) < z) : (a : EReal) ≤ z + (ε : EReal) := by
  cases z with
  | top => exact (hz rfl).elim
  | bot => exact (not_lt_bot h).elim
  | coe _ =>
    have h1 := EReal.add_lt_add_right_coe h ε
    rw [← EReal.coe_add, sub_add_cancel] at h1
    exact h1.le

lemma exists_one_step (Γ : X → Set X) (hΓ : ∀ x, (Γ x).Nonempty)
    (hu : ∀ x y, u x y ≠ ⊤) (hβ : 0 ≤ β) {v : X → EReal} (hv : B Γ u β v = v)
    (hne : ∀ x, v x ≠ ⊤) {ε : ℝ} (hε : 0 < ε) (t : ℕ) (x : X) :
    ∃ y, y ∈ Γ x ∧
      v x ≤ u x y + (β : EReal) * v y + (epsNat β ε t : EReal) := by
  have hεt : 0 < epsNat β ε t := epsNat_pos β hε hβ t
  by_cases hx : v x = ⊥
  · obtain ⟨y, hy⟩ := hΓ x
    exact ⟨y, hy, by simp [hx]⟩
  · obtain ⟨a, ha⟩ := eq_coe_of_ne_bot_of_ne_top hx (hne x)
    have hlt : ((a - epsNat β ε t : ℝ) : EReal) < B Γ u β v x := by
      rw [hv, ha]
      exact EReal.coe_lt_coe_iff.mpr (sub_lt_self a hεt)
    obtain ⟨y, hy, hyl⟩ := lt_biSup_iff.mp hlt
    exact ⟨y, hy, ha.symm ▸ coe_le_of_sub_lt (reward_ne_top u β hu hne hβ x y) hyl⟩

/-- The path that always takes the `ε`-optimal successor. -/
def stepPath (pick : ℕ → X → X) (x0 : X) : ℕ → X
  | 0 => x0
  | n + 1 => pick n (stepPath pick x0 n)

lemma le_trans_add {a r q e : EReal} (h : a ≤ r + e) (hr : r ≤ q) : a ≤ q + e :=
  h.trans (add_le_add_left hr e)

lemma le_of_le_three {a p r q e : EReal} (h : a ≤ p + r + e) (hr : r ≤ q) :
    a ≤ p + q + e :=
  le_trans_add h (add_le_add_right hr p)

lemma finite_unfold (Γ : X → Set X) (hΓ : ∀ x, (Γ x).Nonempty)
    (hu : ∀ x y, u x y ≠ ⊤) (hβ : 0 ≤ β) {v : X → EReal} (hv : B Γ u β v = v)
    (hne : ∀ x, v x ≠ ⊤) {ε : ℝ} (hε : 0 < ε) {a : ℝ} {x0 : X} (ha : v x0 = a) :
    ∃ x : ℕ → X, x ∈ Paths Γ ∧ x 0 = x0 ∧ ∀ T,
      (a : EReal) ≤ psum u β x T + ((β ^ T : ℝ) : EReal) * v (x T) + errorSum β ε T := by
  let pick : ℕ → X → X := fun t y =>
    Classical.choose (exists_one_step u β Γ hΓ hu hβ hv hne hε t y)
  have hspec : ∀ t y, pick t y ∈ Γ y ∧ v y ≤
      u y (pick t y) + (β : EReal) * v (pick t y) + (epsNat β ε t : EReal) :=
    fun t y => Classical.choose_spec (exists_one_step u β Γ hΓ hu hβ hv hne hε t y)
  let x : ℕ → X := stepPath pick x0
  have hx0 : x 0 = x0 := rfl
  have hfeas : x ∈ Paths Γ := by
    intro t
    have hstep : x (t + 1) = pick t (x t) := rfl
    rw [hstep]
    exact (hspec t (x t)).1
  refine ⟨x, hfeas, hx0, ?_⟩
  intro T
  induction T with
  | zero => simp [psum, errorSum, hx0, ha, pow_zero, one_mul]
  | succ T ih =>
    have hpick := (hspec T (x T)).2
    let c : EReal := ((β ^ T : ℝ) : EReal)
    have hc0 : 0 ≤ c := EReal.coe_nonneg.mpr (pow_nonneg hβ T)
    have hct : c ≠ ⊤ := EReal.coe_ne_top _
    have hmul := mul_le_mul_of_nonneg_left hpick hc0
    rw [EReal.left_distrib_of_nonneg_of_ne_top hc0 hct,
      EReal.left_distrib_of_nonneg_of_ne_top hc0 hct] at hmul
    have hnext : c * ((β : EReal) * v (pick T (x T))) =
        ((β ^ (T + 1) : ℝ) : EReal) * v (pick T (x T)) := by
      unfold c
      rw [← mul_assoc, ← EReal.coe_mul, mul_comm (β ^ T), ← pow_succ']
    have hidx : x (T + 1) = pick T (x T) := rfl
    rw [hnext] at hmul
    have hcerr : c * (epsNat β ε T : EReal) = ((β ^ T * epsNat β ε T : ℝ) : EReal) := by
      rw [← EReal.coe_mul]
    rw [hcerr] at hmul
    have hmid := le_of_le_three ih hmul
    have hreg :
        psum u β x T + (c * u (x T) (pick T (x T)) +
            ((β ^ (T + 1) : ℝ) : EReal) * v (pick T (x T)) +
            ((β ^ T * epsNat β ε T : ℝ) : EReal)) + errorSum β ε T =
          psum u β x (T + 1) + ((β ^ (T + 1) : ℝ) : EReal) * v (x (T + 1)) +
            errorSum β ε (T + 1) := by
      rw [psum_succ, errorSum_succ, hidx]
      unfold c
      ac_rfl
    exact hreg ▸ hmid

lemma le_ne_top {a b : EReal} (h : a ≤ b) (hb : b ≠ ⊤) : a ≠ ⊤ :=
  fun ha => hb (top_le_iff.mp (ha ▸ h))

lemma le_of_forall_pos_add {a : ℝ} {z : EReal}
    (h : ∀ ε : ℝ, 0 < ε → (a : EReal) ≤ z + ε) : (a : EReal) ≤ z := by
  by_contra hlt
  have hlt' : z < (a : EReal) := not_le.mp hlt
  cases z with
  | top => exact not_top_lt hlt'
  | bot =>
    obtain ⟨p, _, hpa⟩ := EReal.lt_iff_exists_real_btwn.mp hlt'
    have hε : 0 < a - p := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hpa)
    have hle := h (a - p) hε
    rw [EReal.bot_add] at hle
    exact not_le_of_gt (EReal.bot_lt_coe a) hle
  | coe _ =>
    obtain ⟨p, hrp, hpa⟩ := EReal.lt_iff_exists_real_btwn.mp hlt'
    have hε : 0 < a - p := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hpa)
    have hle := h (a - p) hε
    have hstrict := EReal.add_lt_add_right_coe hrp (a - p)
    have hcancel : (p : EReal) + (a - p : ℝ) = (a : EReal) := by
      rw [← EReal.coe_add, add_comm, sub_add_cancel]
    rw [hcancel] at hstrict
    exact not_le_of_gt hstrict hle

/-- Lemma A.1: a fixed point lying under `vhi` is at most `v⋆`. -/
lemma fixedPoint_le_vstar (Γ : X → Set X) (hΓ : ∀ x, (Γ x).Nonempty)
    (hu : ∀ x y, u x y ≠ ⊤) (hβ : 0 ≤ β) {v vhi : X → EReal} (hv : B Γ u β v = v)
    (hvhi : v ≤ vhi) (hhi : ∀ x, vhi x ≠ ⊤)
    (h17 : ∀ x ∈ Paths Γ, Filter.atTop.limsup
      (fun t => ((β ^ t : ℝ) : EReal) * vhi (x t)) ≤ 0) (x0 : X) :
    v x0 ≤ vstar Γ u β x0 := by
  by_cases hx : v x0 = ⊥
  · simp [hx]
  · obtain ⟨a, ha⟩ := eq_coe_of_ne_bot_of_ne_top hx (le_ne_top (hvhi x0) (hhi x0))
    have hforall : ∀ ε : ℝ, 0 < ε → (a : EReal) ≤ vstar Γ u β x0 + ε := by
      intro ε hε
      obtain ⟨x, hxP, hx0, hfin⟩ :=
        finite_unfold u β Γ hΓ hu hβ hv (fun y => le_ne_top (hvhi y) (hhi y)) hε ha
      let rem : ℕ → EReal := fun T => ((β ^ T : ℝ) : EReal) * v (x T)
      have hle : ∀ T, (a : EReal) ≤ psum u β x T + rem T + ε := by
        intro T
        exact (hfin T).trans
          (add_le_add_right (errorSum_le β (le_of_lt hε) hβ T) (psum u β x T + rem T))
      have hsub : ∀ T, (a : EReal) - ε - rem T ≤ psum u β x T := by
        intro T
        have h1 : (a : EReal) - ε ≤ psum u β x T + rem T := EReal.sub_le_of_le_add (hle T)
        exact EReal.sub_le_of_le_add' (add_comm (psum u β x T) (rem T) ▸ h1)
      have hlow : liminf (fun T => (a : EReal) - ε - rem T) atTop ≤ Sinf u β x :=
        liminf_le_liminf (Eventually.of_forall hsub)
      have hadd := EReal.le_liminf_add (u := fun _ : ℕ => (a : EReal) - ε) (v := -rem)
        (f := atTop)
      have hfun : (fun _ : ℕ => (a : EReal) - ε) + (-rem) =
          fun T => (a : EReal) - ε - rem T := by
        funext T
        simp [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
      rw [hfun, liminf_const, EReal.liminf_neg] at hadd
      have hrem : ∀ t, rem t ≤ ((β ^ t : ℝ) : EReal) * vhi (x t) := by
        intro t
        exact mul_le_mul_of_nonneg_left (hvhi (x t)) (EReal.coe_nonneg.mpr (pow_nonneg hβ t))
      have hsup : limsup rem atTop ≤ 0 :=
        (limsup_le_limsup (Eventually.of_forall hrem)).trans (h17 x hxP)
      have hnonneg : 0 ≤ -limsup rem atTop := EReal.neg_nonneg.mpr hsup
      have hbase : (a : EReal) - ε ≤ Sinf u β x := by
        calc
          (a : EReal) - ε ≤ (a : EReal) - ε + (-limsup rem atTop) :=
            le_add_of_nonneg_right hnonneg
          _ ≤ liminf (fun T => (a : EReal) - ε - rem T) atTop := hadd
          _ ≤ Sinf u β x := hlow
      have hpath : x ∈ PathsFrom Γ x0 := ⟨hxP, hx0⟩
      have hS : Sinf u β x ≤ vstar Γ u β x0 := le_biSup (fun y => Sinf u β y) hpath
      exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot ε))
        (.inl (EReal.coe_ne_top ε))).mp (hbase.trans hS)
    rw [ha]
    exact le_of_forall_pos_add hforall

lemma iterate_le_fixed (Γ : X → Set X) (hβ : 0 ≤ β) {v w : X → EReal} (hvw : v ≤ w)
    (hw : B Γ u β w = w) : ∀ n, (B Γ u β)^[n] v ≤ w := by
  intro n
  induction n with
  | zero =>
    simp only [iterate_zero, id_eq]
    exact hvw
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (B_mono u β Γ hβ ih).trans hw.le

lemma iterate_le_succ (Γ : X → Set X) (hβ : 0 ≤ β) {vlo : X → EReal}
    (h14 : vlo ≤ B Γ u β vlo) : ∀ n, (B Γ u β)^[n] vlo ≤ (B Γ u β)^[n + 1] vlo := by
  intro n
  induction n with
  | zero =>
    simp only [iterate_zero, id_eq, zero_add, iterate_one]
    exact h14
  | succ n ih =>
    rw [iterate_succ_apply' (B Γ u β) n, iterate_succ_apply' (B Γ u β) (n + 1)]
    exact B_mono u β Γ hβ ih

lemma iterate_mono_at (Γ : X → Set X) (hβ : 0 ≤ β) {vlo : X → EReal}
    (h14 : vlo ≤ B Γ u β vlo) (x : X) : Monotone fun n => (B Γ u β)^[n] vlo x :=
  monotone_nat_of_le_succ fun n => iterate_le_succ u β Γ hβ h14 n x

lemma cons_from {Γ : X → Set X} {x0 y : X} {t : ℕ → X} (hy : y ∈ Γ x0)
    (ht : t ∈ PathsFrom Γ y) : consPlan x0 t ∈ PathsFrom Γ x0 :=
  ⟨cons_mem ht.1 (ht.2 ▸ hy), rfl⟩

lemma iSup_horizon_succ (Γ : X → Set X) (v : X → EReal) (n : ℕ) (x0 : X) :
    (⨆ y ∈ Γ x0, ⨆ t ∈ PathsFrom Γ y, horizon u β v (n + 1) (consPlan x0 t)) =
      ⨆ p ∈ PathsFrom Γ x0, horizon u β v (n + 1) p := by
  apply le_antisymm
  · refine iSup₂_le fun y hy => iSup₂_le fun t ht => ?_
    exact le_biSup (fun p => horizon u β v (n + 1) p) (cons_from hy ht)
  · refine iSup₂_le fun p hp => ?_
    have hy : p 1 ∈ Γ x0 := by simpa [hp.2] using hp.1 0
    have ht : tailPlan p ∈ PathsFrom Γ (p 1) := ⟨tail_mem hp.1, rfl⟩
    have hcons : consPlan x0 (tailPlan p) = p := by simpa [hp.2] using cons_tail p
    calc
      horizon u β v (n + 1) p = horizon u β v (n + 1) (consPlan x0 (tailPlan p)) := by
        rw [hcons]
      _ ≤ ⨆ t ∈ PathsFrom Γ (p 1), horizon u β v (n + 1) (consPlan x0 t) :=
        le_biSup (fun t => horizon u β v (n + 1) (consPlan x0 t)) ht
      _ ≤ ⨆ y ∈ Γ x0, ⨆ t ∈ PathsFrom Γ y, horizon u β v (n + 1) (consPlan x0 t) :=
        le_biSup (fun y => ⨆ t ∈ PathsFrom Γ y,
          horizon u β v (n + 1) (consPlan x0 t)) hy

/-- Lemma A.2: the `n`-th iterate is the supremum of the `n`-horizon returns. -/
lemma horizon_iterate (Γ : X → Set X) (hΓ : ∀ x, (Γ x).Nonempty)
    (hu : ∀ x y, u x y ≠ ⊤) (hβ : 0 ≤ β) (v : X → EReal) :
    ∀ n x0, (B Γ u β)^[n] v x0 = ⨆ x ∈ PathsFrom Γ x0, horizon u β v n x := by
  intro n
  induction n with
  | zero =>
    intro x0
    have hs := PathsFrom_nonempty Γ hΓ x0
    apply le_antisymm
    · obtain ⟨x, hx⟩ := hs
      have hconst : horizon u β v 0 x = v x0 := by
        simp only [horizon, psum, hx.2, pow_zero, Finset.sum_range_zero, EReal.coe_one,
          one_mul, zero_add]
      simp only [iterate_zero, id_eq]
      rw [← hconst]
      exact le_biSup (fun y => horizon u β v 0 y) hx
    · refine iSup₂_le fun x hx => ?_
      simp only [horizon, psum, hx.2, pow_zero, iterate_zero, id_eq, Finset.sum_range_zero,
        EReal.coe_one, one_mul, zero_add]
      exact le_rfl
  | succ n ih =>
    intro x0
    rw [iterate_succ_apply']
    calc
      B Γ u β ((B Γ u β)^[n] v) x0 =
          ⨆ y ∈ Γ x0, u x0 y + (β : EReal) * (B Γ u β)^[n] v y := by
        rfl
      _ = ⨆ y ∈ Γ x0, u x0 y + (β : EReal) *
            ⨆ t ∈ PathsFrom Γ y, horizon u β v n t := by
        refine biSup_congr fun y _ => ?_
        rw [ih y]
      _ = ⨆ y ∈ Γ x0, ⨆ t ∈ PathsFrom Γ y,
            u x0 y + (β : EReal) * horizon u β v n t := by
        refine biSup_congr fun y _ => ?_
        exact add_mul_biSup_ereal β (u x0 y) hβ (hu x0 y) (PathsFrom_nonempty Γ hΓ y) _
      _ = ⨆ y ∈ Γ x0, ⨆ t ∈ PathsFrom Γ y,
            horizon u β v (n + 1) (consPlan x0 t) := by
        refine biSup_congr fun y hy => biSup_congr fun t ht => ?_
        have ht0 : t 0 = y := ht.2
        rw [← ht0]
        exact (horizon_succ_cons u β hβ v n x0 t).symm
      _ = ⨆ p ∈ PathsFrom Γ x0, horizon u β v (n + 1) p :=
        iSup_horizon_succ u β Γ v n x0

lemma iSup_horizon_comm (Γ : X → Set X) (v : X → EReal) (x0 : X) :
    (⨆ n : ℕ, ⨆ x ∈ PathsFrom Γ x0, horizon u β v n x) =
      ⨆ x ∈ PathsFrom Γ x0, ⨆ n : ℕ, horizon u β v n x := by
  apply le_antisymm
  · refine iSup_le fun n => iSup₂_le fun x hx => ?_
    calc
      horizon u β v n x ≤ ⨆ k, horizon u β v k x :=
        le_iSup (fun k => horizon u β v k x) n
      _ ≤ ⨆ y ∈ PathsFrom Γ x0, ⨆ k, horizon u β v k y :=
        le_biSup (fun y => ⨆ k, horizon u β v k y) hx
  · refine iSup₂_le fun x hx => iSup_le fun n => ?_
    exact le_iSup_of_le n (le_biSup (fun y => horizon u β v n y) hx)

lemma Sinf_le_iSup_horizon {vlo : X → EReal} {x : ℕ → X}
    (h16 : 0 ≤ Filter.atTop.liminf fun t => ((β ^ t : ℝ) : EReal) * vlo (x t)) :
    Sinf u β x ≤ ⨆ T, horizon u β vlo T x := by
  let rem : ℕ → EReal := fun T => ((β ^ T : ℝ) : EReal) * vlo (x T)
  have hadd := EReal.le_liminf_add (u := psum u β x) (v := rem) (f := atTop)
  have hlim : liminf (fun T => psum u β x T + rem T) atTop ≤ ⨆ T, psum u β x T + rem T :=
    (liminf_le_limsup (u := fun T => psum u β x T + rem T)).trans limsup_le_iSup
  have hmono : Sinf u β x ≤ Sinf u β x + liminf rem atTop := le_add_of_nonneg_right h16
  have hS : Sinf u β x ≤ liminf (fun T => psum u β x T + rem T) atTop :=
    hmono.trans hadd
  simpa [horizon, rem, Sinf] using hS.trans hlim

/-- Lemma A.3: `v⋆` is at most the supremum of the iterates of `vlo`. -/
lemma vstar_le_iSup_iterate (Γ : X → Set X) (hΓ : ∀ x, (Γ x).Nonempty)
    (hu : ∀ x y, u x y ≠ ⊤) (hβ : 0 ≤ β) {vlo : X → EReal}
    (h16 : ∀ x ∈ Paths0 Γ u β, 0 ≤ Filter.atTop.liminf fun t =>
      ((β ^ t : ℝ) : EReal) * vlo (x t)) (x0 : X) :
    vstar Γ u β x0 ≤ ⨆ n, (B Γ u β)^[n] vlo x0 := by
  have hrepr : ∀ n, (B Γ u β)^[n] vlo x0 =
      ⨆ x ∈ PathsFrom Γ x0, horizon u β vlo n x :=
    fun n => horizon_iterate u β Γ hΓ hu hβ vlo n x0
  rw [show (⨆ n, (B Γ u β)^[n] vlo x0) =
      ⨆ n, ⨆ x ∈ PathsFrom Γ x0, horizon u β vlo n x from by simp only [hrepr]]
  rw [iSup_horizon_comm u β Γ vlo x0]
  refine iSup₂_le fun x hx => ?_
  by_cases h0 : ⊥ < Sinf u β x
  · exact (Sinf_le_iSup_horizon u β (h16 x ⟨hx.1, h0⟩)).trans
      (le_biSup (fun y => ⨆ n, horizon u β vlo n y) hx)
  · have hbot : Sinf u β x = ⊥ := le_bot_iff.mp (not_lt.mp h0)
    rw [hbot]
    exact bot_le

lemma vlo_le_B (Γ : X → Set X) (hβ : 0 ≤ β) {vlo v : X → EReal} (h14 : vlo ≤ B Γ u β vlo)
    (hv : vlo ≤ v) : vlo ≤ B Γ u β v :=
  h14.trans (B_mono u β Γ hβ hv)

lemma B_le_vhi (Γ : X → Set X) (hβ : 0 ≤ β) {v vhi : X → EReal} (h15 : B Γ u β vhi ≤ vhi)
    (hv : v ≤ vhi) : B Γ u β v ≤ vhi :=
  (B_mono u β Γ hβ hv).trans h15

lemma exists_fixed_in_Icc (Γ : X → Set X) (hβ : 0 ≤ β) {vlo vhi : X → EReal}
    (hfact : Fact (vlo ≤ vhi)) (h14 : vlo ≤ B Γ u β vlo) (h15 : B Γ u β vhi ≤ vhi) :
    ∃ v, vlo ≤ v ∧ v ≤ vhi ∧ B Γ u β v = v := by
  let φ : Set.Icc vlo vhi →o Set.Icc vlo vhi :=
    { toFun := fun w => ⟨B Γ u β w.1, vlo_le_B u β Γ hβ h14 w.2.1, B_le_vhi u β Γ hβ h15 w.2.2⟩
      monotone' := fun _ _ hw => B_mono u β Γ hβ hw }
  refine ⟨φ.lfp.1, φ.lfp.2.1, φ.lfp.2.2, ?_⟩
  exact congrArg Subtype.val φ.map_lfp

/-- Kamihigashi (DP2013-35), Theorem 2.1, for the liminf value.

`β = 0` is included. Every hypothesis of the statement is used, and none is added. -/
theorem theorem_2_1 (hΓ : ∀ x, (Γ x).Nonempty)
    (hu : ∀ x y, u x y ≠ ⊤) (hβ : 0 ≤ β) {vlo vhi : X → EReal} (hhi : ∀ x, vhi x ≠ ⊤)
    (h13 : vlo ≤ vhi) (h14 : vlo ≤ B Γ u β vlo) (h15 : B Γ u β vhi ≤ vhi)
    (h16 : ∀ x ∈ Paths0 Γ u β, 0 ≤ Filter.atTop.liminf fun t =>
      ((β ^ t : ℝ) : EReal) * vlo (x t))
    (h17 : ∀ x ∈ Paths Γ, Filter.atTop.limsup
      (fun t => ((β ^ t : ℝ) : EReal) * vhi (x t)) ≤ 0) :
    (∃! v, v ∈ Set.Icc vlo vhi ∧ B Γ u β v = v) ∧
      vstar Γ u β ∈ Set.Icc vlo vhi ∧ B Γ u β (vstar Γ u β) = vstar Γ u β ∧
        ∀ x, Filter.Tendsto (fun n => (B Γ u β)^[n] vlo x) Filter.atTop
          (𝓝 (vstar Γ u β x)) := by
  obtain ⟨v, hvlo, hvhi, hvB⟩ :=
    exists_fixed_in_Icc u β Γ hβ ⟨h13⟩ h14 h15
  have hA1 : v ≤ vstar Γ u β := by
    intro x0
    exact fixedPoint_le_vstar u β Γ hΓ hu hβ hvB hvhi hhi h17 x0
  have hIterLe : ∀ n, (B Γ u β)^[n] vlo ≤ v :=
    iterate_le_fixed u β Γ hβ hvlo hvB
  have hSupLe : (fun x => ⨆ n, (B Γ u β)^[n] vlo x) ≤ v := by
    intro x
    exact iSup_le fun n => hIterLe n x
  have hA3 : vstar Γ u β ≤ fun x => ⨆ n, (B Γ u β)^[n] vlo x := by
    intro x0
    exact vstar_le_iSup_iterate u β Γ hΓ hu hβ h16 x0
  have hEq : v = vstar Γ u β := le_antisymm hA1 (hA3.trans hSupLe)
  have hSupEq : (fun x => ⨆ n, (B Γ u β)^[n] vlo x) = vstar Γ u β :=
    le_antisymm (hEq ▸ hSupLe) hA3
  have hvstar_lo : vlo ≤ vstar Γ u β := hEq ▸ hvlo
  have hvstar_hi : vstar Γ u β ≤ vhi := hEq ▸ hvhi
  have hvstar_fix : B Γ u β (vstar Γ u β) = vstar Γ u β := by
    rw [← hEq, hvB]
  refine ⟨?_, ⟨hvstar_lo, hvstar_hi⟩, hvstar_fix, ?_⟩
  · refine ExistsUnique.intro (vstar Γ u β) ⟨⟨hvstar_lo, hvstar_hi⟩, hvstar_fix⟩ ?_
    intro w hw
    have hwB : B Γ u β w = w := hw.2
    have hwI : vlo ≤ w ∧ w ≤ vhi := hw.1
    have hwle : w ≤ vstar Γ u β := by
      intro x0
      exact fixedPoint_le_vstar u β Γ hΓ hu hβ hwB hwI.2 hhi h17 x0
    have hge : vstar Γ u β ≤ w := by
      have hiter : ∀ n, (B Γ u β)^[n] vlo ≤ w := iterate_le_fixed u β Γ hβ hwI.1 hwB
      have hsup : (fun x => ⨆ n, (B Γ u β)^[n] vlo x) ≤ w :=
        fun x => iSup_le fun n => hiter n x
      exact (hSupEq.symm ▸ hsup)
    exact le_antisymm hwle hge
  · intro x
    have hmono : Monotone fun n => (B Γ u β)^[n] vlo x :=
      iterate_mono_at u β Γ hβ h14 x
    have hlim := tendsto_atTop_iSup hmono
    have hsupx : ⨆ n, (B Γ u β)^[n] vlo x = vstar Γ u β x := by
      exact congrFun hSupEq x
    simpa [hsupx] using hlim

end Kamihigashi.OrderTheoreticBellman
