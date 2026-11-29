/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.Real
import LSOptimalTaxation.Stochastic

/-!
# A stochastic economy without capital (LS §16.12, pp. 689–696)

Ljungqvist and Sargent (LS), §16.12, the Lucas–Stokey (1983) economy: technology
`c_t + g_t = n_t` (16.12.1), wage one, the implementability condition (16.12.2). Histories are
those of §16.8 (`stNodeSum`, Miao's `POProb`); `luW β P h = βᵗπ_t(sᵗ)` is the discounted
probability of a node, and `luB0 b₀` is the initial debt `b₀` at the root and zero elsewhere, so
that the date-0 conditions (16.12.3c,d) are the date-`t` conditions (16.12.3a,b) with `c`
replaced by `c − b₀`.

* Eliminating the multiplier `θ_t` gives (16.12.4) and (16.12.5) (`eq_16_12_4`, `eq_16_12_5`).
  History independence: the allocation at `t ≥ 1` is a function of `g` alone, provided (16.12.4)
  has one root in `c` for each `g`, which the book takes for granted (`lu_history_independent`;
  an instance, `lu_log_unique`).
* (16.12.6) (`eq_16_12_6`), (16.12.7a,b) (`eq_16_12_7a`, `eq_16_12_7b`), footnote 8: the
  quadratic form is negative under strict concavity (`lu_fn8_square`, `lu_fn8`, `lu_fn8_le`).
* **(16.12.8)** on the event tree (`eq_16_12_8`); with `Φ = 0`, `u_c = u_ℓ = θ` (16.12.9), the
  labour tax is zero and the present value of `g` is `−b₀` (`eq_16_12_9`, `lu_phi_zero_tax`,
  `lu_phi_zero_pv`); with `b₀ = 0` and some `g > 0`, `Φ > 0` (`lu_phi_pos`).
* (16.12.10a) (`eq_16_12_10a`), the budget (16.12.11) (`eq_16_12_11`), and the finite Markov
  case: `I − βΠ` is invertible for a stochastic matrix `Π` and `β ∈ [0, 1)`, and (16.12.13) has
  the unique solution (16.12.14) (`lu_fixed_zero`, `lu_isUnit`, `eq_16_12_14`).
-/

namespace LS.OptimalTaxation

open Miao.CompleteMarkets

variable {S : Type*} [Fintype S]

/-- The discounted probability `βᵗπ_t(sᵗ)` of a node `sᵗ` (`t` is the length of the history). -/
noncomputable def luW (β : ℝ) (P : POProb S) (h : List S) : ℝ := β ^ h.length * P.pr h

/-- The initial debt seen at a node: `b₀` at the root `s⁰`, zero at every later node. -/
def luB0 (b0 : ℝ) : List S → ℝ
  | [] => b0
  | _ :: _ => 0

/-- **(16.12.4)** (LS, p. 690): eliminating `θ_t` from (16.12.3a,b), with `n = c + g` and
`ℓ = 1 − c − g` (`ucl` is the cross partial `u_{cℓ} = u_{ℓc}`). -/
theorem eq_16_12_4 {Φ θ uc ul ucc ucl ull c g : ℝ}
    (ha : (1 + Φ) * uc + Φ * (ucc * c - ucl * (c + g)) - θ = 0)
    (hb : -(1 + Φ) * ul - Φ * (ucl * c - ull * (c + g)) + θ = 0) :
    (1 + Φ) * uc + Φ * (c * ucc - (c + g) * ucl) =
      (1 + Φ) * ul + Φ * (c * ucl - (c + g) * ull) := by
  linear_combination ha + hb

/-- **(16.12.5)** (LS, p. 691): eliminating `θ₀` from (16.12.3c,d). -/
theorem eq_16_12_5 {Φ θ uc ul ucc ucl ull c0 g0 b0 : ℝ}
    (hc : (1 + Φ) * uc + Φ * (ucc * c0 - ucl * (c0 + g0)) - θ - Φ * ucc * b0 = 0)
    (hd : -(1 + Φ) * ul - Φ * (ucl * c0 - ull * (c0 + g0)) + θ + Φ * ucl * b0 = 0) :
    (1 + Φ) * uc + Φ * (c0 * ucc - (c0 + g0) * ucl) - Φ * ucc * b0 =
      (1 + Φ) * ul + Φ * (c0 * ucl - (c0 + g0) * ull) - Φ * ucl * b0 := by
  linear_combination hc + hd

omit [Fintype S] in
/-- LS, p. 690: history independence. If the residual `D(c, g)` of (16.12.4) has at most one
root in `c` for each `g`, then two nodes after `t ≥ 1` with the same government purchases have
the same consumption and the same leisure `1 − c − g` (the book assumes the uniqueness). -/
theorem lu_history_independent {D : ℝ → ℝ → ℝ} (huniq : ∀ g c c', D c g = 0 → D c' g = 0 → c = c')
    {c g : List S → ℝ} (hD : ∀ s h, D (c (s :: h)) (g (s :: h)) = 0) {s s' : S} {h h' : List S}
    (hg : g (s :: h) = g (s' :: h')) :
    c (s :: h) = c (s' :: h') ∧ 1 - c (s :: h) - g (s :: h) = 1 - c (s' :: h') - g (s' :: h') := by
  have hc : c (s :: h) = c (s' :: h') := huniq _ _ _ (hD s h) (hg ▸ hD s' h')
  exact ⟨hc, by rw [hc, hg]⟩

/-- LS, p. 699: for `u = log c + κℓ` the residual of (16.12.4) is `1/c − (1 + Φ)κ` (see
`eq_16_13_1a`); it has at most one root in `c` (`c = 1/((1 + Φ)κ)`), so the uniqueness
hypothesis of `lu_history_independent` holds. -/
theorem lu_log_unique (Φ κ : ℝ) :
    ∀ g c c' : ℝ, (fun (c _ : ℝ) => 1 / c - (1 + Φ) * κ) c g = 0 →
      (fun (c _ : ℝ) => 1 / c - (1 + Φ) * κ) c' g = 0 → c = c' := by
  intro g c c' hc hc'
  have e1 : 1 / c = (1 + Φ) * κ := by simp only at hc; linarith
  have e2 : 1 / c' = (1 + Φ) * κ := by simp only at hc'; linarith
  have : c⁻¹ = c'⁻¹ := by rw [← one_div, ← one_div, e1, e2]
  simpa using this

/-- **(16.12.6)** (LS, p. 691): with (16.12.1) and (16.8.5a) at wage one,
`u_c c − u_ℓ n = u_c(τⁿn − g)`, node by node; summing gives (16.12.6) from (16.12.2). -/
theorem eq_16_12_6 {uc ul c n g τ : ℝ} (hf : c + g = n) (h5a : ul = uc * (1 - τ)) :
    uc * c - ul * n = uc * (τ * n - g) := by
  subst hf h5a
  ring

/-- **(16.12.7a)** (LS, p. 691): multiplying (16.12.3a) by `c` and (16.12.3b) by `n` and
adding. -/
theorem eq_16_12_7a {Φ θ uc ul ucc ucl ull c n : ℝ}
    (ha : (1 + Φ) * uc + Φ * (ucc * c - ucl * n) - θ = 0)
    (hb : -(1 + Φ) * ul - Φ * (ucl * c - ull * n) + θ = 0) :
    (1 + Φ) * (c * uc - n * ul) + Φ * (c ^ 2 * ucc - 2 * n * c * ucl + n ^ 2 * ull) -
      θ * (c - n) = 0 := by
  linear_combination c * ha + n * hb

/-- **(16.12.7b)** (LS, p. 691): multiplying (16.12.3c) by `c₀ − b₀` and (16.12.3d) by `n₀` and
adding. -/
theorem eq_16_12_7b {Φ θ uc ul ucc ucl ull c0 n0 b0 : ℝ}
    (hc : (1 + Φ) * uc + Φ * (ucc * c0 - ucl * n0) - θ - Φ * ucc * b0 = 0)
    (hd : -(1 + Φ) * ul - Φ * (ucl * c0 - ull * n0) + θ + Φ * ucl * b0 = 0) :
    (1 + Φ) * ((c0 - b0) * uc - n0 * ul) +
      Φ * ((c0 - b0) ^ 2 * ucc - 2 * n0 * (c0 - b0) * ucl + n0 ^ 2 * ull) -
      θ * (c0 - b0 - n0) = 0 := by
  linear_combination (c0 - b0) * hc + n0 * hd

/-- LS, footnote 8, p. 692: completing the square in the quadratic form of (16.12.7). -/
theorem lu_fn8_square {ucc ucl ull c n : ℝ} (h : ucc ≠ 0) :
    c ^ 2 * ucc - 2 * n * c * ucl + n ^ 2 * ull =
      ucc * (c - ucl / ucc * n) ^ 2 + (ucc * ull - ucl ^ 2) / ucc * n ^ 2 := by
  field_simp
  ring

/-- LS, footnote 8, p. 692: for strictly concave `u` (`u_cc < 0`, `u_cc u_ℓℓ − u_cℓ² > 0`) the
quadratic form of (16.12.7) is nonpositive. -/
theorem lu_fn8_le {ucc ucl ull c n : ℝ} (hcc : ucc < 0) (hdet : 0 < ucc * ull - ucl ^ 2) :
    c ^ 2 * ucc - 2 * n * c * ucl + n ^ 2 * ull ≤ 0 := by
  rw [lu_fn8_square hcc.ne]
  have h1 : ucc * (c - ucl / ucc * n) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (c - ucl / ucc * n)]
  have h2 : (ucc * ull - ucl ^ 2) / ucc * n ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_neg_of_pos_of_neg hdet hcc).le (sq_nonneg n)
  linarith

/-- LS, footnote 8, p. 692: under strict concavity the quadratic form of (16.12.7) is negative
at every `(c, n) ≠ 0`. -/
theorem lu_fn8 {ucc ucl ull c n : ℝ} (hcc : ucc < 0) (hdet : 0 < ucc * ull - ucl ^ 2)
    (hcn : c ≠ 0 ∨ n ≠ 0) : c ^ 2 * ucc - 2 * n * c * ucl + n ^ 2 * ull < 0 := by
  rcases eq_or_ne n 0 with hn | hn
  · subst hn
    have hc : c ≠ 0 := by tauto
    have : 0 < c ^ 2 := by positivity
    nlinarith
  · rw [lu_fn8_square hcc.ne]
    have h1 : ucc * (c - ucl / ucc * n) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (c - ucl / ucc * n)]
    have h2 : (ucc * ull - ucl ^ 2) / ucc * n ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hdet hcc) (by positivity)
    linarith

/-- Node sums are monotone in the summand. -/
theorem lu_nodeSum_mono {G K : List S → ℝ} (hGK : ∀ h, G h ≤ K h) (t : ℕ) (h : List S) :
    stNodeSum G h t ≤ stNodeSum K h t := by
  induction t generalizing h with
  | zero => exact hGK h
  | succ t ih => exact Finset.sum_le_sum fun s _ => ih (s :: h)

/-- The node sum of the zero function vanishes. -/
theorem lu_nodeSum_zero (t : ℕ) (h : List S) : stNodeSum (fun _ => (0 : ℝ)) h t = 0 :=
  st_nodeSum_eq_zero fun _ _ => rfl

/-- A nonnegative summand's node sum dominates its value at any date-`t` descendant. -/
theorem lu_le_nodeSum {G : List S → ℝ} (hG : ∀ h, 0 ≤ G h) (l : List S) :
    ∀ h, G (l ++ h) ≤ stNodeSum G h l.length := by
  induction l using List.reverseRecOn with
  | nil => intro h; simp [stNodeSum]
  | append_singleton l s ih =>
    intro h
    have hnn : ∀ s', 0 ≤ stNodeSum G (s' :: h) l.length := fun s' => by
      simpa [lu_nodeSum_zero] using lu_nodeSum_mono hG l.length (s' :: h)
    rw [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
    calc G (l ++ s :: h) ≤ stNodeSum G (s :: h) l.length := ih (s :: h)
      _ ≤ ∑ s', stNodeSum G (s' :: h) l.length :=
        Finset.single_le_sum (fun s' _ => hnn s') (Finset.mem_univ s)

/-- **(16.12.8)** (LS, p. 692): on the event tree, if the first-order conditions (16.12.3) hold
at every node (at the root with `c₀ − b₀`), the allocation is feasible (16.12.1) and satisfies
the implementability condition (16.12.2), then `ΦQ + ∑ βᵗπ_tθ_t g_t + θ₀b₀ = 0`, where `Q` is the
discounted sum of the quadratic forms of (16.12.7). -/
theorem eq_16_12_8 {β Φ b0 Q G : ℝ} {P : POProb S} {c n g θ uc ul ucc ucl ull : List S → ℝ}
    (hfeas : ∀ h, c h + g h = n h)
    (ha : ∀ h, (1 + Φ) * uc h + Φ * (ucc h * (c h - luB0 b0 h) - ucl h * n h) - θ h = 0)
    (hb : ∀ h, -(1 + Φ) * ul h - Φ * (ucl h * (c h - luB0 b0 h) - ull h * n h) + θ h = 0)
    (hImpl : HasSum (fun t => stNodeSum (fun h => luW β P h * (uc h * c h - ul h * n h)) [] t)
      (uc [] * b0))
    (hQ : HasSum (fun t => stNodeSum (fun h => luW β P h * ((c h - luB0 b0 h) ^ 2 * ucc h -
      2 * n h * (c h - luB0 b0 h) * ucl h + n h ^ 2 * ull h)) [] t) Q)
    (hG : HasSum (fun t => stNodeSum (fun h => luW β P h * θ h * g h) [] t) G) :
    Φ * Q + G + θ [] * b0 = 0 := by
  have node : ∀ h, (1 + Φ) * (luW β P h * (uc h * c h - ul h * n h)) +
      Φ * (luW β P h * ((c h - luB0 b0 h) ^ 2 * ucc h -
        2 * n h * (c h - luB0 b0 h) * ucl h + n h ^ 2 * ull h)) + luW β P h * θ h * g h =
      luW β P h * ((1 + Φ) * uc h - θ h) * luB0 b0 h := by
    intro h
    have e := eq_16_12_7a (ha h) (hb h)
    linear_combination (luW β P h) * e + luW β P h * θ h * hfeas h
  have hseq : ∀ t, (1 + Φ) * stNodeSum (fun h => luW β P h * (uc h * c h - ul h * n h)) [] t +
      Φ * stNodeSum (fun h => luW β P h * ((c h - luB0 b0 h) ^ 2 * ucc h -
        2 * n h * (c h - luB0 b0 h) * ucl h + n h ^ 2 * ull h)) [] t +
      stNodeSum (fun h => luW β P h * θ h * g h) [] t =
      stNodeSum (fun h => luW β P h * ((1 + Φ) * uc h - θ h) * luB0 b0 h) [] t := by
    intro t
    rw [← st_nodeSum_congr node, st_nodeSum_add, st_nodeSum_add, st_nodeSum_const_mul,
      st_nodeSum_const_mul]
  have hR : HasSum (fun t => stNodeSum (fun h => luW β P h * ((1 + Φ) * uc h - θ h) *
      luB0 b0 h) [] t) (((1 + Φ) * uc [] - θ []) * b0) := by
    have h0 : stNodeSum (fun h => luW β P h * ((1 + Φ) * uc h - θ h) * luB0 b0 h) [] 0 =
        ((1 + Φ) * uc [] - θ []) * b0 := by
      simp [stNodeSum, luW, luB0, P.root]
    rw [← h0]
    refine hasSum_single 0 fun t ht => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    refine st_nodeSum_eq_zero fun l hl => ?_
    cases l with
    | nil => simp at hl
    | cons a l => simp [luB0]
  have hsum := ((hImpl.mul_left (1 + Φ)).add (hQ.mul_left Φ)).add hG
  have hfun : (fun t => (1 + Φ) * stNodeSum (fun h => luW β P h * (uc h * c h - ul h * n h))
      [] t + Φ * stNodeSum (fun h => luW β P h * ((c h - luB0 b0 h) ^ 2 * ucc h -
        2 * n h * (c h - luB0 b0 h) * ucl h + n h ^ 2 * ull h)) [] t +
      stNodeSum (fun h => luW β P h * θ h * g h) [] t) =
      fun t => stNodeSum (fun h => luW β P h * ((1 + Φ) * uc h - θ h) * luB0 b0 h) [] t :=
    funext hseq
  rw [hfun] at hsum
  have := hsum.unique hR
  linear_combination this

/-- **(16.12.9)** (LS, p. 692): with `Φ = 0`, the first-order conditions (16.12.3) give
`u_c = u_ℓ = θ` at every node. -/
theorem eq_16_12_9 {Φ θ uc ul ucc ucl ull x n : ℝ} (hΦ : Φ = 0)
    (ha : (1 + Φ) * uc + Φ * (ucc * x - ucl * n) - θ = 0)
    (hb : -(1 + Φ) * ul - Φ * (ucl * x - ull * n) + θ = 0) : uc = θ ∧ ul = θ := by
  subst hΦ
  constructor <;> linarith

/-- LS, p. 693: when `u_c = u_ℓ ≠ 0`, (16.8.5a) at wage one gives `τⁿ = 0`. -/
theorem lu_phi_zero_tax {uc ul τ : ℝ} (huc : uc ≠ 0) (h5a : ul = uc * (1 - τ)) (he : uc = ul) :
    τ = 0 := by
  have : uc * τ = 0 := by linear_combination he + h5a
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h huc
  · exact h

/-- LS, p. 693: with `Φ = 0`, the present value of government purchases equals the government's
initial claims, `∑ q_t⁰ g_t = −b₀` with `q_t⁰ = βᵗπ_t u_c/u_c(s⁰)` (16.8.8). -/
theorem lu_phi_zero_pv {β b0 : ℝ} {P : POProb S} {c n g θ uc ul : List S → ℝ}
    (hfeas : ∀ h, c h + g h = n h) (hu : ∀ h, uc h = θ h ∧ ul h = θ h) (huc : uc [] ≠ 0)
    (hImpl : HasSum (fun t => stNodeSum (fun h => luW β P h * (uc h * c h - ul h * n h)) [] t)
      (uc [] * b0)) :
    HasSum (fun t => stNodeSum (fun h => luW β P h * uc h / uc [] * g h) [] t) (-b0) := by
  have node : ∀ h, luW β P h * uc h / uc [] * g h =
      (-1 / uc []) * (luW β P h * (uc h * c h - ul h * n h)) := by
    intro h
    rw [← hfeas h, (hu h).1, (hu h).2]
    field_simp
    ring
  have hfun : (fun t => stNodeSum (fun h => luW β P h * uc h / uc [] * g h) [] t) =
      fun t => (-1 / uc []) * stNodeSum (fun h => luW β P h * (uc h * c h - ul h * n h)) [] t :=
    funext fun t => by rw [st_nodeSum_congr node, st_nodeSum_const_mul]
  rw [hfun]
  convert hImpl.mul_left (-1 / uc []) using 1
  field_simp

/-- LS, p. 693: with `b₀ = 0`, positive multipliers `θ`, nonnegative purchases that are positive
at some node of positive probability, and strictly concave `u`, (16.12.8) forces `Φ > 0`. -/
theorem lu_phi_pos {β Φ Q G : ℝ} {P : POProb S} {c n g θ uc ul ucc ucl ull : List S → ℝ}
    (hβ : 0 < β) (hθ : ∀ h, 0 < θ h) (hg : ∀ h, 0 ≤ g h) {h0 : List S} (hg0 : 0 < g h0)
    (hp0 : 0 < P.pr h0) (hconc : ∀ h, ucc h < 0 ∧ 0 < ucc h * ull h - ucl h ^ 2)
    (hfeas : ∀ h, c h + g h = n h)
    (ha : ∀ h, (1 + Φ) * uc h + Φ * (ucc h * (c h - luB0 0 h) - ucl h * n h) - θ h = 0)
    (hb : ∀ h, -(1 + Φ) * ul h - Φ * (ucl h * (c h - luB0 0 h) - ull h * n h) + θ h = 0)
    (hImpl : HasSum (fun t => stNodeSum (fun h => luW β P h * (uc h * c h - ul h * n h)) [] t)
      (uc [] * 0))
    (hQ : HasSum (fun t => stNodeSum (fun h => luW β P h * ((c h - luB0 0 h) ^ 2 * ucc h -
      2 * n h * (c h - luB0 0 h) * ucl h + n h ^ 2 * ull h)) [] t) Q)
    (hG : HasSum (fun t => stNodeSum (fun h => luW β P h * θ h * g h) [] t) G) : 0 < Φ := by
  have h8 := eq_16_12_8 hfeas ha hb hImpl hQ hG
  have hw : ∀ h, 0 ≤ luW β P h := fun h => mul_nonneg (pow_nonneg hβ.le _) (P.nonneg h)
  have hQle : Q ≤ 0 := by
    refine hQ.nonpos fun t => ?_
    have := lu_nodeSum_mono (G := fun h => luW β P h * ((c h - luB0 0 h) ^ 2 * ucc h -
      2 * n h * (c h - luB0 0 h) * ucl h + n h ^ 2 * ull h)) (K := fun _ => 0)
      (fun h => mul_nonpos_of_nonneg_of_nonpos (hw h) (lu_fn8_le (hconc h).1 (hconc h).2)) t []
    rwa [lu_nodeSum_zero] at this
  have hGnn : ∀ h, 0 ≤ luW β P h * θ h * g h := fun h =>
    mul_nonneg (mul_nonneg (hw h) (hθ h).le) (hg h)
  have hGpos : 0 < G := by
    have h1 := lu_le_nodeSum hGnn h0 []
    rw [List.append_nil] at h1
    have h2 := le_hasSum hG h0.length fun t _ => by
      simpa [lu_nodeSum_zero] using lu_nodeSum_mono hGnn t []
    have h3 : 0 < luW β P h0 * θ h0 * g h0 :=
      mul_pos (mul_pos (mul_pos (pow_pos hβ _) hp0) (hθ h0)) hg0
    linarith
  rcases le_or_gt Φ 0 with hc | hc
  · nlinarith [mul_nonneg (neg_nonneg.2 hc) (neg_nonneg.2 hQle)]
  · exact hc

/-- **(16.12.10a)** (LS, p. 694): the labour tax recovered from the allocation,
`1 − τⁿ = u_ℓ/u_c`. -/
theorem eq_16_12_10a {uc ul τ : ℝ} (huc : uc ≠ 0) (h5a : ul = uc * (1 - τ)) :
    1 - τ = ul / uc := by
  rw [h5a]
  field_simp

/-- **(16.12.11)** (LS, p. 694): the household budget at a node, `c + ∑ p b' = (1 − τⁿ)n + b`,
with the prices (16.12.10b) `p(s) = βπ(s|sᵗ)u_c(s)/u_c`, `c = n − g` and (16.8.5a), becomes
`u_c(n − g) + β∑ π u_c' b' − u_ℓ n = u_c b`. -/
theorem eq_16_12_11 {β uc ul c n g τ b : ℝ} {pc ucs bs p : S → ℝ} (huc : uc ≠ 0)
    (hbud : c + ∑ s, p s * bs s = (1 - τ) * n + b) (hfeas : c + g = n)
    (hp : ∀ s, p s = β * pc s * ucs s / uc) (h5a : ul = uc * (1 - τ)) :
    uc * (n - g) + β * ∑ s, pc s * (ucs s * bs s) - ul * n = uc * b := by
  have e : uc * ∑ s, p s * bs s = β * ∑ s, pc s * (ucs s * bs s) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hp]
    field_simp
  linear_combination uc * hbud - e - uc * hfeas - n * h5a

/-- LS, p. 695, footnote 10: for a stochastic matrix `Π` and `0 ≤ β < 1`, the only solution of
`y = βΠy` is `y = 0` (the sup-norm argument). -/
theorem lu_fixed_zero {β : ℝ} {Pm : Matrix S S ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hP0 : ∀ i j, 0 ≤ Pm i j) (hP1 : ∀ i, ∑ j, Pm i j = 1) {y : S → ℝ}
    (hy : (β • Pm).mulVec y = y) : y = 0 := by
  funext i
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun j => |y j|)
    ⟨i, Finset.mem_univ i⟩
  have e : y i0 = β * ∑ j, Pm i0 j * y j := by
    rw [← congrFun hy i0]
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hb : |∑ j, Pm i0 j * y j| ≤ |y i0| := by
    calc |∑ j, Pm i0 j * y j| ≤ ∑ j, |Pm i0 j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, Pm i0 j * |y j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (hP0 i0 j)]
      _ ≤ ∑ j, Pm i0 j * |y i0| :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi0 j (Finset.mem_univ j))
          (hP0 i0 j)
      _ = |y i0| := by rw [← Finset.sum_mul, hP1, one_mul]
  have h1 : |y i0| ≤ β * |y i0| := by
    calc |y i0| = β * |∑ j, Pm i0 j * y j| := by rw [e, abs_mul, abs_of_nonneg hβ0]
      _ ≤ β * |y i0| := mul_le_mul_of_nonneg_left hb hβ0
  have h2 : |y i0| ≤ 0 := by nlinarith [abs_nonneg (y i0)]
  have h3 : |y i| ≤ 0 := (hi0 i (Finset.mem_univ i)).trans h2
  simpa using abs_nonpos_iff.1 h3

variable [DecidableEq S]

/-- LS, p. 695, footnote 10: `I − βΠ` is invertible (the resolvent exists). -/
theorem lu_isUnit {β : ℝ} {Pm : Matrix S S ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hP0 : ∀ i j, 0 ≤ Pm i j) (hP1 : ∀ i, ∑ j, Pm i j = 1) : IsUnit (1 - β • Pm) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have h : (β • Pm).mulVec (x - y) = x - y := by
    have : (1 - β • Pm).mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
    exact this.symm
  exact sub_eq_zero.1 (lu_fixed_zero hβ0 hβ1 hP0 hP1 h)

/-- **(16.12.13)–(16.12.14)** (LS, p. 695): with `v = u_c(n − g) − u_ℓn`, the linear system
(16.12.13) `v + βΠx = x` holds iff `x = (I − βΠ)⁻¹v`; debt is then `b = x/u_c` (16.12.15). -/
theorem eq_16_12_14 {β : ℝ} {Pm : Matrix S S ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hP0 : ∀ i j, 0 ≤ Pm i j) (hP1 : ∀ i, ∑ j, Pm i j = 1) (v x : S → ℝ) :
    v + (β • Pm).mulVec x = x ↔ x = (1 - β • Pm)⁻¹.mulVec v := by
  have hdet : IsUnit (1 - β • Pm).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (lu_isUnit hβ0 hβ1 hP0 hP1)
  constructor
  · intro h
    have hA : (1 - β • Pm).mulVec x = v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      exact sub_eq_of_eq_add h.symm
    rw [← hA, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · intro h
    have hA : (1 - β • Pm).mulVec ((1 - β • Pm)⁻¹.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hA
    rw [h]
    calc v + (β • Pm).mulVec ((1 - β • Pm)⁻¹.mulVec v) =
        ((1 - β • Pm)⁻¹.mulVec v - (β • Pm).mulVec ((1 - β • Pm)⁻¹.mulVec v)) +
          (β • Pm).mulVec ((1 - β • Pm)⁻¹.mulVec v) := by rw [hA]
      _ = (1 - β • Pm)⁻¹.mulVec v := sub_add_cancel _ _

end LS.OptimalTaxation
