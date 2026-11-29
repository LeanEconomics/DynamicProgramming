/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The finite-horizon Ramsey model behind the extended path method

HM, §6.2.1, pp. 312–316. The farmer chooses `K_1, …, K_N` to maximise
`Σ_{s=0}^{N} βˢ u(f_s(K_s) − K_{s+1})` with `K_0` given and a FIXED terminal stock `K_{N+1}`.
The book's model (6.1)–(6.3) is the case `K_{T+1} = 0` with `u` CRRA (6.2a) and
`f(K) = (1 − δ)K + K^α` (6.2b); the infinite-horizon trick (p. 315) and the stochastic system
(6.7) replace the terminal value by the stationary stock `K̄` (6.4) and `f` by a time-varying
technology.

* `fh_euler_optimal`, `fh_euler_unique`: if `u` is strictly concave (tangent inequality) with
  positive marginal utility, every `f_s` is concave, and a path with positive consumption and
  positive capital satisfies the Euler equations `u'(C_s) = β u'(C_{s+1}) f_{s+1}'(K_{s+1})`,
  then it maximises the objective among all paths with positive consumption, and it is the only
  such maximiser; hence the Euler system has at most one solution. The proof is the
  tangent-plane/telescoping argument; it needs no Lagrange multipliers.
* `fh_crra_tangent_strict`, `fh_cd_tangent`: the instance (6.2) satisfies the hypotheses, for
  every `η > 0`, `η ≠ 1` (Bernoulli's inequality), and every `α ∈ (0, 1)`, `Z ≥ 0`, `δ ≤ 1`.
* `eq_6_3_unique`, `eq_6_7_unique`: the system (6.3) (terminal value `0`) and the extended
  path system (6.7) (terminal value `K̄`) each characterise the unique optimum.
* `eq_6_1b_iff`: the marginal-rate form (6.1b) of the Euler equation is (6.3).
* `eq_6_4`: the stationary stock (6.4) solves `1 = β f'(K̄)` and is its only positive solution.
* The starting vector `K_t = φR₀` (p. 313): `fh_initial_C0`, `fh_initial_CT` give `C_0, C_T > 0`
  but, for `1 ≤ t < T`, `C_t > 0` iff `δ(φR₀)^{1−α} < 1` (`fh_initial_Ct_iff`); the book's
  unconditional claim is false (`fh_initial_counterexample`).
* `fh_small_K0_C0_neg`, `fh_small_K0_CT_neg` (p. 315): for small `K₀` the starting values
  `K_t = K̄` give `C_0 < 0`, and `K_t = φR₀` with terminal `K̄` give `C_T < 0`.

The book does not claim existence of a solution of (6.3); neither do we. The turnpike property
(solutions with terminal value `K̄` approach the infinite-horizon saddle path as `T → ∞`) is
beyond the text and deferred.
-/

namespace HM.SimulationMethods

open Finset

/-! ### The finite-horizon problem with a fixed terminal stock -/

/-- Consumption along a capital path, `C_s = f_s(K_s) − K_{s+1}` (the resource constraint
(6.1a) with equality). -/
def fhCons (f : ℕ → ℝ → ℝ) (K : ℕ → ℝ) (s : ℕ) : ℝ := f s (K s) - K (s + 1)

/-- The objective `Σ_{s=0}^{N} βˢ u(C_s)` of (6.2a) (up to the additive constant). -/
noncomputable def fhObj (β : ℝ) (u : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (N : ℕ) (K : ℕ → ℝ) : ℝ :=
  ∑ s ∈ range (N + 1), β ^ s * u (fhCons f K s)

/-- Telescoping step of the sufficiency argument: under the Euler equations and the tangent
inequalities for `f`, the first-order change of the objective is nonpositive. -/
theorem fh_first_order_le {β : ℝ} (hβ : 0 < β) {u' : ℝ → ℝ} {f f' : ℕ → ℝ → ℝ} {N : ℕ}
    {K Ks : ℕ → ℝ} (hu'0 : ∀ s ≤ N, 0 < u' (fhCons f Ks s))
    (hf : ∀ s, 1 ≤ s → s ≤ N → f s (K s) ≤ f s (Ks s) + f' s (Ks s) * (K s - Ks s))
    (h0 : K 0 = Ks 0) (hN : K (N + 1) = Ks (N + 1))
    (heul : ∀ s < N, u' (fhCons f Ks s) =
      β * u' (fhCons f Ks (s + 1)) * f' (s + 1) (Ks (s + 1))) :
    ∑ s ∈ range (N + 1), β ^ s * u' (fhCons f Ks s) * (fhCons f K s - fhCons f Ks s) ≤ 0 := by
  set d : ℕ → ℝ := fun s => K s - Ks s with hd
  set g : ℕ → ℝ := fun s => β ^ s * u' (fhCons f Ks s) with hg
  have hgpos : ∀ s ≤ N, 0 < g s := fun s hs => mul_pos (pow_pos hβ s) (hu'0 s hs)
  have hterm : ∀ s ∈ range (N + 1), g s * (fhCons f K s - fhCons f Ks s) ≤
      g s * (f' s (Ks s) * d s) - g s * d (s + 1) := by
    intro s hs
    have hsN : s ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have hle : f s (K s) - f s (Ks s) ≤ f' s (Ks s) * d s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · subst h; simp [hd, h0]
      · have := hf s h hsN; simp only [hd]; linarith
    have := mul_le_mul_of_nonneg_left hle (hgpos s hsN).le
    simp only [fhCons, hd] at this ⊢
    nlinarith [this]
  calc ∑ s ∈ range (N + 1), β ^ s * u' (fhCons f Ks s) * (fhCons f K s - fhCons f Ks s)
      = ∑ s ∈ range (N + 1), g s * (fhCons f K s - fhCons f Ks s) := by
        refine sum_congr rfl fun s _ => ?_; simp only [hg]
    _ ≤ ∑ s ∈ range (N + 1), (g s * (f' s (Ks s) * d s) - g s * d (s + 1)) := sum_le_sum hterm
    _ = 0 := by
      rw [sum_sub_distrib, sum_range_succ', sum_range_succ]
      have hd0 : d 0 = 0 := by simp [hd, h0]
      have hdN : d (N + 1) = 0 := by simp [hd, hN]
      rw [hd0, hdN, mul_zero, mul_zero, mul_zero, add_zero, add_zero, ← sum_sub_distrib]
      refine sum_eq_zero fun s hs => ?_
      have hs' := mem_range.mp hs
      simp only [hg]
      rw [heul s hs', pow_succ]
      ring

/-- **Sufficiency of the Euler equations** (HM, §6.2.1, pp. 312–313; the concavity argument
behind "(6.3) determines the optimal path"). Let `u` satisfy the tangent inequality
`u(y) ≤ u(x) + u'(x)(y − x)` (`x, y > 0`) with `u' > 0`, and every `f_s` the tangent inequality
on `[0, ∞)`. If `K*` has positive consumption, positive capital `K*_s` (`1 ≤ s ≤ N`), the given
`K*_0` and terminal `K*_{N+1}`, and satisfies the Euler equations
`u'(C*_s) = β u'(C*_{s+1}) f'_{s+1}(K*_{s+1})`, `s < N`, then every path `K` with the same end
points, nonnegative capital and positive consumption has `W(K) ≤ W(K*)`. -/
theorem fh_euler_optimal {β : ℝ} (hβ : 0 < β) {u u' : ℝ → ℝ} {f f' : ℕ → ℝ → ℝ} {N : ℕ}
    (hu : ∀ x y, 0 < x → 0 < y → u y ≤ u x + u' x * (y - x)) (hu'0 : ∀ x, 0 < x → 0 < u' x)
    (hf : ∀ s x y, 0 < x → 0 ≤ y → f s y ≤ f s x + f' s x * (y - x))
    {Ks : ℕ → ℝ} (hCs : ∀ s ≤ N, 0 < fhCons f Ks s) (hKs : ∀ s, 1 ≤ s → s ≤ N → 0 < Ks s)
    (heul : ∀ s < N, u' (fhCons f Ks s) =
      β * u' (fhCons f Ks (s + 1)) * f' (s + 1) (Ks (s + 1)))
    {K : ℕ → ℝ} (h0 : K 0 = Ks 0) (hN : K (N + 1) = Ks (N + 1))
    (hC : ∀ s ≤ N, 0 < fhCons f K s) (hK : ∀ s, 1 ≤ s → s ≤ N → 0 ≤ K s) :
    fhObj β u f N K ≤ fhObj β u f N Ks := by
  have h1 := fh_first_order_le hβ (fun s hs => hu'0 _ (hCs s hs))
    (fun s h1 h2 => hf s _ _ (hKs s h1 h2) (hK s h1 h2)) h0 hN heul
  have h2 : ∑ s ∈ range (N + 1), β ^ s * u (fhCons f K s) ≤
      ∑ s ∈ range (N + 1), (β ^ s * u (fhCons f Ks s) +
        β ^ s * u' (fhCons f Ks s) * (fhCons f K s - fhCons f Ks s)) := by
    refine sum_le_sum fun s hs => ?_
    have hsN := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have := mul_le_mul_of_nonneg_left (hu _ _ (hCs s hsN) (hC s hsN)) (pow_pos hβ s).le
    linarith
  rw [sum_add_distrib] at h2
  unfold fhObj
  linarith

/-- **Uniqueness of the optimal path** (HM, §6.2.1, pp. 312–313). Under the hypotheses of
`fh_euler_optimal`, with the STRICT tangent inequality for `u`, any path with the same end
points, nonnegative capital, positive consumption and `W(K) = W(K*)` coincides with `K*` on
`0, …, N + 1`. -/
theorem fh_euler_unique {β : ℝ} (hβ : 0 < β) {u u' : ℝ → ℝ} {f f' : ℕ → ℝ → ℝ} {N : ℕ}
    (hus : ∀ x y, 0 < x → 0 < y → y ≠ x → u y < u x + u' x * (y - x))
    (hu'0 : ∀ x, 0 < x → 0 < u' x)
    (hf : ∀ s x y, 0 < x → 0 ≤ y → f s y ≤ f s x + f' s x * (y - x))
    {Ks : ℕ → ℝ} (hCs : ∀ s ≤ N, 0 < fhCons f Ks s) (hKs : ∀ s, 1 ≤ s → s ≤ N → 0 < Ks s)
    (heul : ∀ s < N, u' (fhCons f Ks s) =
      β * u' (fhCons f Ks (s + 1)) * f' (s + 1) (Ks (s + 1)))
    {K : ℕ → ℝ} (h0 : K 0 = Ks 0) (hN : K (N + 1) = Ks (N + 1))
    (hC : ∀ s ≤ N, 0 < fhCons f K s) (hK : ∀ s, 1 ≤ s → s ≤ N → 0 ≤ K s)
    (heq : fhObj β u f N K = fhObj β u f N Ks) : ∀ s ≤ N + 1, K s = Ks s := by
  have h1 := fh_first_order_le hβ (fun s hs => hu'0 _ (hCs s hs))
    (fun s h1 h2 => hf s _ _ (hKs s h1 h2) (hK s h1 h2)) h0 hN heul
  set a : ℕ → ℝ := fun s => β ^ s * u' (fhCons f Ks s) * (fhCons f K s - fhCons f Ks s) -
    (β ^ s * u (fhCons f K s) - β ^ s * u (fhCons f Ks s)) with ha
  have hu : ∀ x y, 0 < x → 0 < y → u y ≤ u x + u' x * (y - x) := fun x y hx hy => by
    rcases eq_or_ne y x with h | h
    · subst h; simp
    · exact (hus x y hx hy h).le
  have ha0 : ∀ s ∈ range (N + 1), 0 ≤ a s := fun s hs => by
    have hsN := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have := mul_le_mul_of_nonneg_left (hu _ _ (hCs s hsN) (hC s hsN)) (pow_pos hβ s).le
    simp only [ha]; nlinarith [this]
  have hsum : ∑ s ∈ range (N + 1), a s ≤ 0 := by
    simp only [ha, sum_sub_distrib]
    unfold fhObj at heq
    linarith
  have hall : ∀ s ∈ range (N + 1), a s = 0 :=
    (sum_eq_zero_iff_of_nonneg ha0).mp (le_antisymm hsum (sum_nonneg ha0))
  have hc : ∀ s ≤ N, fhCons f K s = fhCons f Ks s := fun s hs => by
    by_contra hne
    have hlt := mul_lt_mul_of_pos_left (hus _ _ (hCs s hs) (hC s hs) hne) (pow_pos hβ s)
    have := hall s (mem_range.mpr (Nat.lt_succ_of_le hs))
    simp only [ha] at this
    nlinarith [this]
  intro s hs
  induction s with
  | zero => exact h0
  | succ n ih =>
    have hn : n ≤ N := Nat.le_of_succ_le_succ hs
    have := hc n hn
    simp only [fhCons, ih (Nat.le_succ_of_le hn)] at this
    linarith

/-! ### The instance (6.2): CRRA utility and Cobb–Douglas technology -/

/-- HM, (6.2a), p. 313: the CRRA period utility `u(C) = (C^{1−η} − 1)/(1 − η)`. -/
noncomputable def crraU (η C : ℝ) : ℝ := (C ^ (1 - η) - 1) / (1 - η)

/-- Marginal utility of (6.2a): `u'(C) = C^{−η}`. -/
noncomputable def crraU' (η C : ℝ) : ℝ := C ^ (-η)

/-- HM, (6.2b), p. 313, with a TFP level `Z` (the stochastic version (6.5), (6.7a)):
`f(K) = (1 − δ)K + Z K^α`. -/
noncomputable def cdF (α δ Z K : ℝ) : ℝ := (1 - δ) * K + Z * K ^ α

/-- The derivative `f'(K) = 1 − δ + αZK^{α−1}` of (6.2b). -/
noncomputable def cdF' (α δ Z K : ℝ) : ℝ := 1 - δ + α * Z * K ^ (α - 1)

/-- The derivative of the CRRA utility (6.2a) is `C^{−η}` (for `η ≠ 1`, `C > 0`). -/
theorem fh_crra_hasDerivAt {η C : ℝ} (hη1 : η ≠ 1) (hC : 0 < C) :
    HasDerivAt (crraU η) (crraU' η C) C := by
  have h1 : (1 - η) ≠ 0 := sub_ne_zero.mpr (Ne.symm hη1)
  have h := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hC.ne')).sub_const 1).div_const
    (1 - η)
  convert h using 1
  · funext x; rfl
  · unfold crraU'
    rw [show (1 - η - 1) = -η by ring]
    field_simp

/-- The derivative of the technology (6.2b) is `1 − δ + αZK^{α−1}` (for `K > 0`). -/
theorem fh_cd_hasDerivAt {α δ Z K : ℝ} (hK : 0 < K) :
    HasDerivAt (cdF α δ Z) (cdF' α δ Z K) K := by
  have h := ((hasDerivAt_id K).const_mul (1 - δ)).add
    ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).const_mul Z)
  convert h using 1
  · funext x; simp [cdF]
  · simp only [cdF', mul_one]; ring

/-- Bernoulli-type inequality used for (6.2a): for `t > 0`, `t ≠ 1`, `p < 1`, `p ≠ 0`,
`(t^p − 1)/p < t − 1`. -/
theorem fh_bernoulli {p t : ℝ} (hp0 : p ≠ 0) (hp1 : p < 1) (ht : 0 < t) (ht1 : t ≠ 1) :
    (t ^ p - 1) / p < t - 1 := by
  rcases lt_or_gt_of_ne hp0 with hneg | hpos
  · -- `p < 0`: Bernoulli with exponent `q = 1 − p > 1` at `1/t`
    have hs : (-1 : ℝ) ≤ t⁻¹ - 1 := by have := inv_pos.mpr ht; linarith
    have hs' : t⁻¹ - 1 ≠ 0 := by
      intro h; apply ht1; have : t⁻¹ = 1 := by linarith
      exact inv_eq_one.mp this
    have hb := one_add_mul_self_lt_rpow_one_add hs hs' (p := 1 - p) (by linarith)
    rw [add_sub_cancel, Real.inv_rpow ht.le] at hb
    have hq : t ^ (1 - p) * t ^ p = t := by
      rw [← Real.rpow_add ht, sub_add_cancel, Real.rpow_one]
    have htq : 0 < t ^ (1 - p) := Real.rpow_pos_of_pos ht _
    have hkey : 1 + p * (t - 1) < t ^ p := by
      have h4 : (1 + (1 - p) * (t⁻¹ - 1)) * t < (t ^ (1 - p))⁻¹ * t :=
        mul_lt_mul_of_pos_right hb ht
      have e1 : (1 + (1 - p) * (t⁻¹ - 1)) * t = 1 + p * (t - 1) := by field_simp; ring
      have e2 : (t ^ (1 - p))⁻¹ * t = t ^ p := by
        rw [eq_comm, eq_inv_mul_iff_mul_eq₀ htq.ne', hq]
      rwa [e1, e2] at h4
    rw [div_lt_iff_of_neg hneg]
    linarith
  · have hs : (-1 : ℝ) ≤ t - 1 := by linarith
    have hs' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
    have hb := rpow_one_add_lt_one_add_mul_self hs hs' hpos hp1
    rw [add_sub_cancel] at hb
    rw [div_lt_iff₀ hpos]
    linarith

/-- **The CRRA utility (6.2a) is strictly concave** (HM, p. 313, `η > 0`): the strict tangent
inequality `u(y) < u(x) + x^{−η}(y − x)` for `x, y > 0`, `y ≠ x`, `η ≠ 1`. -/
theorem fh_crra_tangent_strict {η x y : ℝ} (hη0 : 0 < η) (hη1 : η ≠ 1) (hx : 0 < x)
    (hy : 0 < y) (hxy : y ≠ x) : crraU η y < crraU η x + crraU' η x * (y - x) := by
  set p := 1 - η with hp
  have hp0 : p ≠ 0 := sub_ne_zero.mpr (Ne.symm hη1)
  have hp1 : p < 1 := by linarith
  have ht : 0 < y / x := div_pos hy hx
  have ht1 : y / x ≠ 1 := by
    intro h; apply hxy; field_simp at h; linarith
  have hb := fh_bernoulli hp0 hp1 ht ht1
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have hyp : y ^ p = x ^ p * (y / x) ^ p := by
    rw [Real.div_rpow hy.le hx.le]; field_simp
  have hxe : x ^ (-η) = x ^ p / x := by
    rw [hp, Real.rpow_sub hx, Real.rpow_one, Real.rpow_neg hx.le]
    field_simp
  unfold crraU crraU'
  rw [hxe, ← hp]
  have key : (y ^ p - x ^ p) / p < x ^ p / x * (y - x) := by
    have e1 : (y ^ p - x ^ p) / p = x ^ p * (((y / x) ^ p - 1) / p) := by
      rw [hyp]; field_simp
    have e2 : x ^ p / x * (y - x) = x ^ p * (y / x - 1) := by field_simp
    rw [e1, e2]
    exact mul_lt_mul_of_pos_left hb hxp
  have e3 : (y ^ p - 1) / p = (x ^ p - 1) / p + (y ^ p - x ^ p) / p := by
    field_simp; ring
  rw [e3]
  linarith

/-- The CRRA marginal utility is positive. -/
theorem fh_crra_u'_pos {η x : ℝ} (hx : 0 < x) : 0 < crraU' η x := Real.rpow_pos_of_pos hx _

/-- **The technology (6.2b) is concave** (HM, p. 313, `α ∈ (0,1)`): the tangent inequality
`f(y) ≤ f(x) + f'(x)(y − x)` for `x > 0`, `y ≥ 0` (any `Z ≥ 0`, `δ`). -/
theorem fh_cd_tangent {α δ Z x y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hZ : 0 ≤ Z) (hx : 0 < x)
    (hy : 0 ≤ y) : cdF α δ Z y ≤ cdF α δ Z x + cdF' α δ Z x * (y - x) := by
  unfold cdF cdF'
  have hxa : x ^ (α - 1) = x ^ α / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  have hkey : y ^ α ≤ x ^ α + α * (x ^ α / x) * (y - x) := by
    rcases hy.lt_or_eq with hy' | hy'
    · have hs : (-1 : ℝ) ≤ y / x - 1 := by have := div_pos hy' hx; linarith
      have hb := rpow_one_add_le_one_add_mul_self hs hα0.le hα1.le
      rw [add_sub_cancel, Real.div_rpow hy'.le hx.le] at hb
      have hxp : 0 < x ^ α := Real.rpow_pos_of_pos hx α
      have := mul_le_mul_of_nonneg_left hb hxp.le
      have e1 : x ^ α * (y ^ α / x ^ α) = y ^ α := by field_simp
      have e2 : x ^ α * (1 + α * (y / x - 1)) = x ^ α + α * (x ^ α / x) * (y - x) := by
        field_simp
      linarith
    · subst hy'
      rw [Real.zero_rpow hα0.ne']
      have hxp : 0 < x ^ α := Real.rpow_pos_of_pos hx α
      have e : x ^ α + α * (x ^ α / x) * (0 - x) = (1 - α) * x ^ α := by field_simp; ring
      rw [e]; exact mul_nonneg (by linarith) hxp.le
  rw [hxa]
  nlinarith [mul_le_mul_of_nonneg_left hkey hZ]

/-- HM, (6.1b), p. 312: for `U = Σ βᵗ u(Cₜ)` the marginal-rate condition
`(∂U/∂Cₜ)/(∂U/∂C_{t+1}) = f'(K_{t+1})`, i.e. `βᵗ u'(Cₜ)/(β^{t+1} u'(C_{t+1})) = f'(K_{t+1})`, is
the Euler equation `u'(Cₜ) = β u'(C_{t+1}) f'(K_{t+1})` of (6.3). -/
theorem eq_6_1b_iff {β m m' fk : ℝ} (hβ : 0 < β) (hm' : 0 < m') (t : ℕ) :
    β ^ t * m / (β ^ (t + 1) * m') = fk ↔ m = β * m' * fk := by
  have hb : 0 < β ^ t := pow_pos hβ t
  rw [div_eq_iff (by positivity), pow_succ]
  constructor
  · intro h
    have : β ^ t * (m - β * m' * fk) = 0 := by linarith [h]
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hb.ne'
    · linarith
  · intro h; rw [h]; ring

/-- **(6.3) characterises the unique optimum** (HM, (6.3), p. 313). In the model (6.1)–(6.2)
(`β ∈ (0,1)`, `η > 0`, `η ≠ 1`, `α ∈ (0,1)`, `δ ≤ 1`) let `K*` with `K*_0 = K₀`, `K*_{T+1} = 0`,
`K*_t > 0` (`1 ≤ t ≤ T`) and positive consumption solve
`0 = C_t^{−η} − β C_{t+1}^{−η}(1 − δ + αK_{t+1}^{α−1})`, `t = 0, …, T − 1`. Then `K*` maximises
`Σ_{t=0}^{T} βᵗ u(C_t)` among paths from `K₀` with `K_{T+1} = 0`, nonnegative capital and positive
consumption, and every other maximiser equals `K*`. -/
theorem eq_6_3_unique {α β δ η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hη0 : 0 < η)
    (hη1 : η ≠ 1) {T : ℕ} {Ks : ℕ → ℝ} (hT : Ks (T + 1) = 0)
    (hCs : ∀ t ≤ T, 0 < fhCons (fun _ => cdF α δ 1) Ks t) (hKs : ∀ t, 1 ≤ t → t ≤ T → 0 < Ks t)
    (h63 : ∀ t < T, 0 = (cdF α δ 1 (Ks t) - Ks (t + 1)) ^ (-η) -
      β * (cdF α δ 1 (Ks (t + 1)) - Ks (t + 2)) ^ (-η) * cdF' α δ 1 (Ks (t + 1)))
    {K : ℕ → ℝ} (h0 : K 0 = Ks 0) (hKT : K (T + 1) = 0)
    (hC : ∀ t ≤ T, 0 < fhCons (fun _ => cdF α δ 1) K t) (hK : ∀ t, 1 ≤ t → t ≤ T → 0 ≤ K t) :
    fhObj β (crraU η) (fun _ => cdF α δ 1) T K ≤ fhObj β (crraU η) (fun _ => cdF α δ 1) T Ks ∧
    (fhObj β (crraU η) (fun _ => cdF α δ 1) T K =
      fhObj β (crraU η) (fun _ => cdF α δ 1) T Ks → ∀ t ≤ T + 1, K t = Ks t) := by
  have hus : ∀ x y, 0 < x → 0 < y → y ≠ x → crraU η y < crraU η x + crraU' η x * (y - x) :=
    fun x y hx hy h => fh_crra_tangent_strict hη0 hη1 hx hy h
  have hu : ∀ x y, 0 < x → 0 < y → crraU η y ≤ crraU η x + crraU' η x * (y - x) :=
    fun x y hx hy => by
      rcases eq_or_ne y x with h | h
      · subst h; simp
      · exact (hus x y hx hy h).le
  have hf : ∀ (s : ℕ) x y, 0 < x → 0 ≤ y →
      (fun _ => cdF α δ 1) s y ≤ (fun _ => cdF α δ 1) s x + (fun _ => cdF' α δ 1) s x * (y - x) :=
    fun _ x y hx hy => fh_cd_tangent hα0 hα1 zero_le_one hx hy
  have heul : ∀ s < T, crraU' η (fhCons (fun _ => cdF α δ 1) Ks s) =
      β * crraU' η (fhCons (fun _ => cdF α δ 1) Ks (s + 1)) *
        (fun _ => cdF' α δ 1) (s + 1) (Ks (s + 1)) := fun s hs => by
    have := h63 s hs
    simp only [crraU', fhCons]
    linarith
  have hN : K (T + 1) = Ks (T + 1) := by rw [hT, hKT]
  exact ⟨fh_euler_optimal hβ hu (fun x hx => fh_crra_u'_pos hx) hf hCs hKs heul h0 hN hC hK,
    fun he => fh_euler_unique hβ hus (fun x hx => fh_crra_u'_pos hx) hf hCs hKs heul h0 hN hC
      hK he⟩

/-- **The extended path system (6.7) characterises the unique optimum** (HM, (6.7a)–(6.7b),
p. 317, corrected; the deterministic case is p. 315). With TFP path `Z_s = e^{ρˢz_t}` (any
positive `Z_s`), terminal condition `K_{t+T} = K̄` (6.7b), and the Euler equations (6.7a) for
`s = 0, …, T − 2` (the `T − 1` equations which, with (6.7b), form the `T` equations in
`K_{t+1}, …, K_{t+T}`), a solution with positive consumption and capital is the unique maximiser
of `Σ_{s=0}^{T−1} βˢ u(C_{t+s})` given `K_t` and `K_{t+T} = K̄`. Here `T = N + 1`. -/
theorem eq_6_7_unique {α β δ η Kbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hη0 : 0 < η) (hη1 : η ≠ 1) {Z : ℕ → ℝ} (hZ : ∀ s, 0 ≤ Z s) {N : ℕ} {Ks : ℕ → ℝ}
    (h67b : Ks (N + 1) = Kbar)
    (hCs : ∀ s ≤ N, 0 < fhCons (fun s => cdF α δ (Z s)) Ks s)
    (hKs : ∀ s, 1 ≤ s → s ≤ N → 0 < Ks s)
    (h67a : ∀ s < N, 0 = (cdF α δ (Z s) (Ks s) - Ks (s + 1)) ^ (-η) -
      β * (cdF α δ (Z (s + 1)) (Ks (s + 1)) - Ks (s + 2)) ^ (-η) *
        cdF' α δ (Z (s + 1)) (Ks (s + 1)))
    {K : ℕ → ℝ} (h0 : K 0 = Ks 0) (hKN : K (N + 1) = Kbar)
    (hC : ∀ s ≤ N, 0 < fhCons (fun s => cdF α δ (Z s)) K s)
    (hK : ∀ s, 1 ≤ s → s ≤ N → 0 ≤ K s) :
    fhObj β (crraU η) (fun s => cdF α δ (Z s)) N K ≤
      fhObj β (crraU η) (fun s => cdF α δ (Z s)) N Ks ∧
    (fhObj β (crraU η) (fun s => cdF α δ (Z s)) N K =
      fhObj β (crraU η) (fun s => cdF α δ (Z s)) N Ks → ∀ s ≤ N + 1, K s = Ks s) := by
  have hus : ∀ x y, 0 < x → 0 < y → y ≠ x → crraU η y < crraU η x + crraU' η x * (y - x) :=
    fun x y hx hy h => fh_crra_tangent_strict hη0 hη1 hx hy h
  have hu : ∀ x y, 0 < x → 0 < y → crraU η y ≤ crraU η x + crraU' η x * (y - x) :=
    fun x y hx hy => by
      rcases eq_or_ne y x with h | h
      · subst h; simp
      · exact (hus x y hx hy h).le
  have hf : ∀ (s : ℕ) x y, 0 < x → 0 ≤ y → (fun s => cdF α δ (Z s)) s y ≤
      (fun s => cdF α δ (Z s)) s x + (fun s => cdF' α δ (Z s)) s x * (y - x) :=
    fun s x y hx hy => fh_cd_tangent hα0 hα1 (hZ s) hx hy
  have heul : ∀ s < N, crraU' η (fhCons (fun s => cdF α δ (Z s)) Ks s) =
      β * crraU' η (fhCons (fun s => cdF α δ (Z s)) Ks (s + 1)) *
        (fun s => cdF' α δ (Z s)) (s + 1) (Ks (s + 1)) := fun s hs => by
    have := h67a s hs
    simp only [crraU', fhCons]
    linarith
  have hN : K (N + 1) = Ks (N + 1) := by rw [h67b, hKN]
  exact ⟨fh_euler_optimal hβ hu (fun x hx => fh_crra_u'_pos hx) hf hCs hKs heul h0 hN hC hK,
    fun he => fh_euler_unique hβ hus (fun x hx => fh_crra_u'_pos hx) hf hCs hKs heul h0 hN hC
      hK he⟩

/-! ### The stationary capital stock (6.4) -/

/-- HM, (6.4), p. 315: the stationary capital stock `K̄ = ((1 − β(1 − δ))/(αβ))^{1/(α−1)}`. -/
noncomputable def kBar (α β δ : ℝ) : ℝ := ((1 - β * (1 - δ)) / (α * β)) ^ (1 / (α - 1))

/-- **HM, (6.4)**, p. 315: (6.1b) at constant consumption and capital, `1 = βf'(K̄)`, holds at
`K̄`, and `K̄` is its only positive solution (`α ∈ (0,1)`, `β ∈ (0,1)`, `δ ≥ 0`). -/
theorem eq_6_4 {α β δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hδ0 : 0 ≤ δ) :
    0 < kBar α β δ ∧ β * cdF' α δ 1 (kBar α β δ) = 1 ∧
      ∀ K, 0 < K → β * cdF' α δ 1 K = 1 → K = kBar α β δ := by
  have hc : 0 < (1 - β * (1 - δ)) / (α * β) := by
    apply div_pos _ (mul_pos hα0 hβ0); nlinarith
  have hpos : 0 < kBar α β δ := Real.rpow_pos_of_pos hc _
  have hne : α - 1 ≠ 0 := by linarith
  have hpow : kBar α β δ ^ (α - 1) = (1 - β * (1 - δ)) / (α * β) := by
    unfold kBar
    rw [← Real.rpow_mul hc.le, one_div, inv_mul_cancel₀ hne, Real.rpow_one]
  refine ⟨hpos, ?_, fun K hK h => ?_⟩
  · unfold cdF'; rw [hpow]; field_simp; ring
  · unfold cdF' at h
    have hK' : K ^ (α - 1) = (1 - β * (1 - δ)) / (α * β) := by
      field_simp; linarith
    unfold kBar
    rw [← hK', ← Real.rpow_mul hK.le, one_div, mul_inv_cancel₀ hne, Real.rpow_one]

/-! ### Starting values (pp. 313, 315) -/

/-- HM, p. 313: with `R₀ = K₀^α + (1 − δ)K₀` and `K_t = φR₀` (`1 ≤ t ≤ T`), `C_0 = (1 − φ)R₀`,
which is positive for `φ < 1`, `R₀ > 0`. -/
theorem fh_initial_C0 {α δ φ R0 K0 : ℝ} (hR : R0 = cdF α δ 1 K0) (hφ : φ < 1) (hR0 : 0 < R0) :
    cdF α δ 1 K0 - φ * R0 = (1 - φ) * R0 ∧ 0 < cdF α δ 1 K0 - φ * R0 := by
  rw [← hR]; exact ⟨by ring, by nlinarith⟩

/-- HM, p. 313: at the starting vector, `C_T = f(φR₀) − K_{T+1} = f(φR₀) > 0` (`φR₀ > 0`,
`δ ≤ 1`). -/
theorem fh_initial_CT {α δ x : ℝ} (hδ : δ ≤ 1) (hx : 0 < x) : 0 < cdF α δ 1 x - 0 := by
  unfold cdF
  have := Real.rpow_pos_of_pos hx α
  nlinarith

/-- **Corrected claim, HM p. 313**: at the starting vector `K_t = K_{t+1} = x = φR₀ > 0`,
consumption `C_t = f(x) − x = x^α − δx` (`1 ≤ t < T`) is positive iff `δx^{1−α} < 1`. -/
theorem fh_initial_Ct_iff {α δ x : ℝ} (hx : 0 < x) :
    0 < cdF α δ 1 x - x ↔ δ * x ^ (1 - α) < 1 := by
  unfold cdF
  have hxa : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hx1 : x ^ (1 - α) * x ^ α = x := by
    rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  constructor
  · intro h
    have e : δ * x ^ (1 - α) * x ^ α = δ * x := by rw [mul_assoc, hx1]
    have h2 : δ * x ^ (1 - α) * x ^ α < 1 * x ^ α := by rw [e]; linarith
    exact lt_of_mul_lt_mul_right h2 hxa.le
  · intro h
    have := mul_lt_mul_of_pos_right h hxa
    rw [mul_assoc, hx1, one_mul] at this
    linarith

/-- **The printed claim on p. 313 is false**: "To ensure positive consumption at the initial
vector, we choose … `K_t = φ(K₀^α + (1 − δ)K₀)`". With `α = 1/2`, `δ = 1`, `K₀ = 16`,
`φ = 1/2` (so `R₀ = 4`, `K_t = 2`), every `C_t`, `1 ≤ t < T`, equals `√2 − 2 < 0`. -/
theorem fh_initial_counterexample :
    cdF (1 / 2) 1 1 16 = 4 ∧ cdF (1 / 2) 1 1 ((1 / 2) * 4) - (1 / 2) * 4 < 0 := by
  have h16 : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
    rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) < 2 := by
    rw [← Real.sqrt_eq_rpow]
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold cdF
  refine ⟨by rw [h16]; ring, ?_⟩
  norm_num
  linarith

/-- HM, p. 315: "if we set all initial values equal to `K̄`, and `K₀` is small, we obtain
`C₀ < 0`": for every `K̄ > 0` there is `ε > 0` such that `f(K₀) − K̄ < 0` whenever
`0 ≤ K₀ < ε` (`α > 0`). -/
theorem fh_small_K0_C0_neg {α δ Kbar : ℝ} (hα0 : 0 < α) (hK : 0 < Kbar) :
    ∃ ε > 0, ∀ K0, 0 ≤ K0 → K0 < ε → cdF α δ 1 K0 - Kbar < 0 := by
  have hcont : ContinuousAt (cdF α δ 1) 0 := by
    unfold cdF
    exact (continuousAt_const.mul continuousAt_id).add
      (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hα0.le)))
  have h0 : cdF α δ 1 0 = 0 := by simp [cdF, Real.zero_rpow hα0.ne']
  obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.mp hcont Kbar hK
  refine ⟨ε, hε, fun K0 hK0 hlt => ?_⟩
  have := h (show dist K0 0 < ε by rw [Real.dist_eq, sub_zero, abs_of_nonneg hK0]; exact hlt)
  rw [h0, Real.dist_eq, sub_zero] at this
  linarith [le_abs_self (cdF α δ 1 K0)]

/-- HM, p. 315: "the strategy that was successful in the latter model does not work if `K₀` is
small relative to `K̄` because it implies `C_T < 0`": with terminal value `K̄`, the starting vector
`K_t = φf(K₀)` gives `C_T = f(φf(K₀)) − K̄ < 0` for all small `K₀ ≥ 0` (`φ ∈ [0,1]`, `δ ≤ 1`). -/
theorem fh_small_K0_CT_neg {α δ φ Kbar : ℝ} (hα0 : 0 < α) (hδ : δ ≤ 1) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ 1) (hK : 0 < Kbar) :
    ∃ ε > 0, ∀ K0, 0 ≤ K0 → K0 < ε → cdF α δ 1 (φ * cdF α δ 1 K0) - Kbar < 0 := by
  obtain ⟨ε₁, hε₁, h₁⟩ := fh_small_K0_C0_neg (δ := δ) hα0 hK
  have hmono : ∀ x y, 0 ≤ x → x ≤ y → cdF α δ 1 x ≤ cdF α δ 1 y := fun x y hx hxy => by
    unfold cdF
    have := Real.rpow_le_rpow hx hxy hα0.le
    nlinarith
  have hnn : ∀ x, 0 ≤ x → 0 ≤ cdF α δ 1 x := fun x hx => by
    have := hmono 0 x le_rfl hx
    simpa [cdF, Real.zero_rpow hα0.ne'] using this
  obtain ⟨ε₂, hε₂, h₂⟩ := fh_small_K0_C0_neg (δ := δ) hα0 hε₁
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun K0 hK0 hlt => ?_⟩
  have hf0 := hnn K0 hK0
  have hsmall : cdF α δ 1 K0 < ε₁ := by
    have := h₂ K0 hK0 (lt_of_lt_of_le hlt (min_le_right _ _)); linarith
  have hx : φ * cdF α δ 1 K0 < ε₁ := by nlinarith
  exact h₁ _ (mul_nonneg hφ0 hf0) hx

end HM.SimulationMethods
