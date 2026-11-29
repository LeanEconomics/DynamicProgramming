/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMFunctionApproximation.ChebyshevRegression
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Polynomial approximations

LS, §4.7, pp. 124–128: iterating on the Hopenhayn–Nicolini Bellman equation (4.7.1) with a
Chebyshev-polynomial approximation of the cost function. Proved:

* (4.7.2): consumption `c = u⁻¹[max(0, V + a − β{p(a)Vᵉ + [1 − p(a)]Vᵘ})]` delivers the promised
  value `V` whenever the bracket is nonnegative, and at least `V` otherwise (`eq_4_7_2`);
* (4.7.3) with the corrected `p(a) = 1 − exp(−ra)`: `p(a) ∈ [0, 1)`, `p′(a) = re^{−ra}`
  (`pn_p_mem`, `pn_p_hasDerivAt`); effort `a = max{0, log[rβ(Vᵉ − Vᵘ)]/r}` maximises
  `−a + β{p(a)Vᵉ + [1 − p(a)]Vᵘ}` over `a ≥ 0` (`eq_4_7_3`), satisfies the first-order condition
  `βp′(a)(Vᵉ − Vᵘ) = 1` when interior (`pn_effort_foc`), and is positive iff
  `Vᵘ < Vᵉ − 1/(βp′(0))`, the bound of step 1 (`pn_effort_pos_iff`); with the printed
  `p(a) = 1 − exp(ra)`, `p(a) < 0` for every `a > 0` (`pn_printed_p_neg`);
* (4.7.4): `Tₙ(x) = cos(n cos⁻¹x)` on `[−1, 1]` (`eq_4_7_4`), but not on all of `ℝ` as printed
  (`pn_eq_4_7_4_counterexample`);
* (4.7.6): the nodes `x_k = cos((2k − 1)π/(2m))`, `k = 1, …, m`, are exactly the zeros of `T_m`
  (`eq_4_7_6`) and lie in `[−1, 1]`, so the change of scale of step 4 maps them into
  `[V̲ᵘ, V̄ᵘ]` (`pn_step4`); `x_k` is not in general a zero of the `k`th polynomial `T_k`
  (`pn_node_not_kth_zero`);
* (4.7.7): with `m ≥ n + 1` nodes the coefficients `cⱼ = ∑ₖ f(x_k)Tⱼ(x_k)/∑ₖ Tⱼ(x_k)²` are the
  least-squares coefficients (`eq_4_7_7`), by discrete orthogonality (`pn_ls_orth`).

Departures. The book prints `p(a) = 1 − exp(ra)`; it must be `1 − exp(−ra)`. It states (4.7.4) for
`x ∈ ℝ`; it holds on `[−1, 1]`. It calls `x_k` "the zero of the `k`th Chebyshev polynomial"; the
`x_k` are the `m` zeros of `T_m`. Typographical slips in the algorithm of §4.7.3 (`V_rmaut`,
`cⱼ = 0, …, n`, the minimisation node in step 7, `C_{j+1}` in step 8) are recorded in the
corrections; the algorithm itself makes no convergence claim and is not formalised.
-/

namespace LS.PracticalDP

open Finset Polynomial.Chebyshev

/-! ### The Hopenhayn–Nicolini model (§4.7) -/

/-- **LS, (4.7.2)**, p. 124: with a right inverse `u⁻¹` of `u` on `[0, ∞)`, consumption
`c = u⁻¹[max(0, K)]`, `K = V + a − β{pVᵉ + (1 − p)Vᵘ}`, delivers at least the promised value,
`u(c) − a + β{pVᵉ + (1 − p)Vᵘ} ≥ V`, with equality when `K ≥ 0`. -/
theorem eq_4_7_2 (u uinv : ℝ → ℝ) (hu : ∀ y, 0 ≤ y → u (uinv y) = y)
    (V a pa Ve Vu β : ℝ) :
    V ≤ u (uinv (max 0 (V + a - β * (pa * Ve + (1 - pa) * Vu)))) - a +
        β * (pa * Ve + (1 - pa) * Vu) ∧
      (0 ≤ V + a - β * (pa * Ve + (1 - pa) * Vu) →
        u (uinv (max 0 (V + a - β * (pa * Ve + (1 - pa) * Vu)))) - a +
          β * (pa * Ve + (1 - pa) * Vu) = V) := by
  rw [hu _ (le_max_left _ _)]
  refine ⟨?_, fun hK => ?_⟩
  · linarith [le_max_right 0 (V + a - β * (pa * Ve + (1 - pa) * Vu))]
  · rw [max_eq_right hK]
    ring

/-- LS, p. 125, corrected: the job-finding probability `p(a) = 1 − exp(−ra)`. -/
noncomputable def pnP (r a : ℝ) : ℝ := 1 - Real.exp (-(r * a))

/-- LS, p. 125: for `r, a ≥ 0`, `p(a) ∈ [0, 1)`. -/
theorem pn_p_mem {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) : 0 ≤ pnP r a ∧ pnP r a < 1 := by
  unfold pnP
  refine ⟨?_, by linarith [Real.exp_pos (-(r * a))]⟩
  have : Real.exp (-(r * a)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  linarith

/-- LS, p. 125: `p′(a) = re^{−ra}`; in particular `p′(0) = r`. -/
theorem pn_p_hasDerivAt (r a : ℝ) : HasDerivAt (pnP r) (r * Real.exp (-(r * a))) a := by
  have h1 : HasDerivAt (fun a : ℝ => -(r * a)) (-r) a := by
    simpa [neg_mul] using (hasDerivAt_id a).const_mul (-r)
  have h2 := (h1.exp).const_sub 1
  have hp : pnP r = fun x => 1 - Real.exp (-(r * x)) := rfl
  rw [hp]
  convert h2 using 1
  ring

/-- LS, p. 125, the printed `p(a) = 1 − exp(ra)` with `r > 0` is negative for every `a > 0`, so
it is not a probability. -/
theorem pn_printed_p_neg {r a : ℝ} (hr : 0 < r) (ha : 0 < a) : 1 - Real.exp (r * a) < 0 := by
  have : 1 < Real.exp (r * a) := Real.one_lt_exp_iff.2 (mul_pos hr ha)
  linarith

/-- LS, (4.7.3), p. 125: the effort `a = max{0, log[rβ(Vᵉ − Vᵘ)]/r}`. -/
noncomputable def pnEffort (r β Ve Vu : ℝ) : ℝ := max 0 (Real.log (r * β * (Ve - Vu)) / r)

/-- **LS, (4.7.3)**, p. 125: with `p(a) = 1 − e^{−ra}`, `r, β > 0` and `Vᵉ > Vᵘ`, the effort
`a* = max{0, log[rβ(Vᵉ − Vᵘ)]/r}` maximises the worker's objective
`−a + β{p(a)Vᵉ + [1 − p(a)]Vᵘ}` over `a ≥ 0`. -/
theorem eq_4_7_3 {r β Ve Vu : ℝ} (hr : 0 < r) (hβ : 0 < β) (hV : Vu < Ve) {a : ℝ}
    (ha : 0 ≤ a) :
    0 ≤ pnEffort r β Ve Vu ∧
      -a + β * (pnP r a * Ve + (1 - pnP r a) * Vu) ≤
        -pnEffort r β Ve Vu + β * (pnP r (pnEffort r β Ve Vu) * Ve +
          (1 - pnP r (pnEffort r β Ve Vu)) * Vu) := by
  refine ⟨le_max_left _ _, ?_⟩
  set Δ := Ve - Vu with hΔ
  have hΔ0 : 0 < Δ := by linarith
  have hx : 0 < r * β * Δ := by positivity
  have hobj : ∀ b, -b + β * (pnP r b * Ve + (1 - pnP r b) * Vu) =
      β * Vu + β * Δ - β * Δ * Real.exp (-(r * b)) - b := by
    intro b
    simp only [pnP, hΔ]
    ring
  rw [hobj, hobj]
  rcases le_or_gt 1 (r * β * Δ) with h1 | h1
  · have hlog : 0 ≤ Real.log (r * β * Δ) := Real.log_nonneg h1
    have hE : pnEffort r β Ve Vu = Real.log (r * β * Δ) / r :=
      max_eq_right (div_nonneg hlog hr.le)
    rw [hE]
    set e := Real.log (r * β * Δ) / r with he
    have hexp : Real.exp (-(r * e)) = (r * β * Δ)⁻¹ := by
      rw [he, mul_div_cancel₀ _ hr.ne', Real.exp_neg, Real.exp_log hx]
    have hkey : β * Δ * Real.exp (-(r * a)) =
        r⁻¹ * Real.exp (r * (e - a)) := by
      have : Real.exp (-(r * a)) = Real.exp (-(r * e)) * Real.exp (r * (e - a)) := by
        rw [← Real.exp_add]
        ring_nf
      rw [this, hexp]
      field_simp
    have hlin := Real.add_one_le_exp (r * (e - a))
    have hb : β * Δ * Real.exp (-(r * e)) = r⁻¹ := by
      rw [hexp]
      field_simp
    have hmul : r⁻¹ * (r * (e - a) + 1) ≤ r⁻¹ * Real.exp (r * (e - a)) :=
      mul_le_mul_of_nonneg_left hlin (inv_nonneg.2 hr.le)
    have hsimp : r⁻¹ * (r * (e - a) + 1) = e - a + r⁻¹ := by
      field_simp
    rw [hb]
    linarith
  · have hlog : Real.log (r * β * Δ) < 0 := Real.log_neg hx h1
    have hE : pnEffort r β Ve Vu = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg hlog.le hr.le)
    rw [hE]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    have hlin := Real.add_one_le_exp (-(r * a))
    have hbd : 0 ≤ β * Δ := by positivity
    have h2 : β * Δ * (-(r * a) + 1) ≤ β * Δ * Real.exp (-(r * a)) :=
      mul_le_mul_of_nonneg_left hlin hbd
    have h3 : r * β * Δ * a ≤ a := by nlinarith
    nlinarith

/-- LS, p. 125: at an interior effort the first-order condition `βp′(a)(Vᵉ − Vᵘ) = 1` holds. -/
theorem pn_effort_foc {r β Ve Vu : ℝ} (hr : 0 < r) (hβ : 0 < β) (h1 : 1 < r * β * (Ve - Vu)) :
    0 < pnEffort r β Ve Vu ∧
      β * (r * Real.exp (-(r * pnEffort r β Ve Vu))) * (Ve - Vu) = 1 := by
  have hx : 0 < r * β * (Ve - Vu) := by linarith
  have hlog : 0 < Real.log (r * β * (Ve - Vu)) := Real.log_pos h1
  have hE : pnEffort r β Ve Vu = Real.log (r * β * (Ve - Vu)) / r :=
    max_eq_right (div_nonneg hlog.le hr.le)
  refine ⟨by rw [hE]; exact div_pos hlog hr, ?_⟩
  rw [hE, mul_div_cancel₀ _ hr.ne', Real.exp_neg, Real.exp_log hx]
  have : r * β * (Ve - Vu) ≠ 0 := hx.ne'
  have hd : Ve - Vu ≠ 0 := by
    intro h
    rw [h, mul_zero] at hx
    exact lt_irrefl _ hx
  field_simp

/-- LS, p. 127, step 1: effort is positive iff `Vᵘ < V̄ᵘ = Vᵉ − 1/(βp′(0))`, with `p′(0) = r`. -/
theorem pn_effort_pos_iff {r β Ve Vu : ℝ} (hr : 0 < r) (hβ : 0 < β) (hV : Vu < Ve) :
    0 < pnEffort r β Ve Vu ↔ Vu < Ve - 1 / (β * r) := by
  have hx : 0 < r * β * (Ve - Vu) := mul_pos (mul_pos hr hβ) (by linarith)
  have hbr : 0 < β * r := mul_pos hβ hr
  unfold pnEffort
  rw [lt_max_iff, lt_div_iff₀ hr, zero_mul, Real.log_pos_iff hx.le]
  simp only [lt_self_iff_false, false_or]
  rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hbr]
  constructor <;> intro h <;> nlinarith

/-! ### Chebyshev polynomials (§4.7.2) -/

/-- **LS, (4.7.4)**, p. 126: `Tₙ(x) = cos(n cos⁻¹x)` for `x ∈ [−1, 1]`. -/
theorem eq_4_7_4 (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (T ℝ n).eval x = Real.cos (n * Real.arccos x) :=
  HM.FunctionApproximation.eq_13_25 n hx

/-- LS, p. 126: (4.7.4) fails off `[−1, 1]`, although the book states it for `x ∈ ℝ`:
`T₁(2) = 2` but `cos(1 · cos⁻¹2) = 1`. -/
theorem pn_eq_4_7_4_counterexample :
    (T ℝ 1).eval 2 ≠ Real.cos (((1 : ℕ) : ℝ) * Real.arccos 2) := by
  rw [Real.arccos_eq_zero.2 (by norm_num), mul_zero, Real.cos_zero, T_one, Polynomial.eval_X]
  norm_num

/-- **LS, (4.7.6)**, p. 126: the points `x_k = cos((2k − 1)π/(2m))`, `k = 1, …, m`, are exactly
the zeros of `T_m`. -/
theorem eq_4_7_6 (m : ℕ) (x : ℝ) :
    (T ℝ m).eval x = 0 ↔ ∃ k ∈ Finset.Icc 1 m, x = Real.cos ((2 * k - 1) * Real.pi / (2 * m)) :=
  HM.FunctionApproximation.eq_13_29 m x

/-- LS, p. 126: contrary to the text, `x_k` is not in general a zero of the `k`th Chebyshev
polynomial: for `m = 2`, `x₁ = cos(π/4)` but `T₁(x₁) = √2/2 ≠ 0`. -/
theorem pn_node_not_kth_zero :
    (T ℝ 1).eval (Real.cos ((2 * 1 - 1) * Real.pi / (2 * 2))) ≠ 0 := by
  rw [T_one, Polynomial.eval_X, show (2 * 1 - 1) * Real.pi / (2 * 2) = Real.pi / 4 by ring,
    Real.cos_pi_div_four]
  positivity

/-- LS, p. 127, steps 3–4: the `m` nodes lie in `[−1, 1]` and the change of scale
`ξ(z) = V̲ + (1 + z)(V̄ − V̲)/2` maps them into `[V̲ᵘ, V̄ᵘ]`. -/
theorem pn_step4 {lo hi : ℝ} (hlh : lo < hi) (m : ℕ) (k : Fin m) :
    HM.FunctionApproximation.chebZ m k ∈ Set.Icc (-1 : ℝ) 1 ∧
      HM.FunctionApproximation.chebXi lo hi (HM.FunctionApproximation.chebZ m k) ∈
        Set.Icc lo hi := by
  have hz : HM.FunctionApproximation.chebZ m k ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  exact ⟨hz, (HM.FunctionApproximation.eq_13_28 hlh).1 hz⟩

/-- Least squares with an orthogonal basis on finitely many nodes: if `∑ₖ φᵢ(k)φⱼ(k) = 0` for
`i ≠ j` and `∑ₖ φⱼ(k)² ≠ 0`, then `cⱼ = ∑ₖ yₖφⱼ(k)/∑ₖ φⱼ(k)²` minimise
`∑ₖ (yₖ − ∑ⱼ cⱼφⱼ(k))²`. -/
theorem pn_ls_orth {m N : ℕ} (φ : Fin N → Fin m → ℝ)
    (horth : ∀ i j, i ≠ j → ∑ k, φ i k * φ j k = 0) (hnorm : ∀ j, ∑ k, φ j k ^ 2 ≠ 0)
    (y : Fin m → ℝ) (c : Fin N → ℝ) :
    ∑ k, (y k - ∑ j, (∑ l, y l * φ j l) / (∑ l, φ j l ^ 2) * φ j k) ^ 2 ≤
      ∑ k, (y k - ∑ j, c j * φ j k) ^ 2 := by
  set cs : Fin N → ℝ := fun j => (∑ l, y l * φ j l) / (∑ l, φ j l ^ 2) with hcs
  set e : Fin m → ℝ := fun k => y k - ∑ j, cs j * φ j k with he
  have hsplit : ∀ i j, ∑ k, cs j * φ j k * φ i k = cs j * ∑ k, φ j k * φ i k := by
    intro i j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have horthe : ∀ i, ∑ k, e k * φ i k = 0 := by
    intro i
    simp only [he, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun k j => cs j * φ j k * φ i k)]
    rw [Finset.sum_eq_single i (fun j _ hji => by rw [hsplit, horth j i hji, mul_zero])
      (fun h => absurd (mem_univ i) h), hsplit]
    have hsq : ∑ k, φ i k * φ i k = ∑ k, φ i k ^ 2 :=
      Finset.sum_congr rfl fun k _ => (sq (φ i k)).symm
    rw [hsq, hcs]
    simp only
    rw [div_mul_cancel₀ _ (hnorm i), sub_self]
  set g : Fin m → ℝ := fun k => ∑ j, (cs j - c j) * φ j k with hg
  have hdec : ∀ k, y k - ∑ j, c j * φ j k = e k + g k := by
    intro k
    simp only [he, hg, sub_mul, Finset.sum_sub_distrib]
    ring
  have hcross : ∑ k, e k * g k = 0 := by
    simp only [hg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ∑ k, e k * ((cs j - c j) * φ j k) = (cs j - c j) * ∑ k, e k * φ j k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, horthe, mul_zero]
  have hexp : ∑ k, (y k - ∑ j, c j * φ j k) ^ 2 =
      ∑ k, e k ^ 2 + 2 * ∑ k, e k * g k + ∑ k, g k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hdec]; ring
  rw [hexp, hcross]
  have : 0 ≤ ∑ k, g k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  change ∑ k, e k ^ 2 ≤ _
  linarith

/-- **LS, (4.7.7)**, p. 126: given `f` at the `m ≥ n + 1` zeros `x_k` of `T_m`
(`chebZ m k = x_{k+1}`), the coefficients `cⱼ = ∑ₖ f(x_k)Tⱼ(x_k)/∑ₖ Tⱼ(x_k)²`, `j = 0, …, n`,
are the least-squares coefficients of the approximator (4.7.5): they minimise
`∑ₖ (f(x_k) − ∑ⱼ cⱼTⱼ(x_k))²`. -/
theorem eq_4_7_7 {n m : ℕ} (hnm : n + 1 ≤ m) (f : ℝ → ℝ) (c : Fin (n + 1) → ℝ) :
    ∑ k : Fin m, (f (HM.FunctionApproximation.chebZ m k) -
        ∑ j : Fin (n + 1), (∑ l : Fin m, f (HM.FunctionApproximation.chebZ m l) *
          (T ℝ (j : ℕ)).eval (HM.FunctionApproximation.chebZ m l)) /
          (∑ l : Fin m, (T ℝ (j : ℕ)).eval (HM.FunctionApproximation.chebZ m l) ^ 2) *
          (T ℝ (j : ℕ)).eval (HM.FunctionApproximation.chebZ m k)) ^ 2 ≤
      ∑ k : Fin m, (f (HM.FunctionApproximation.chebZ m k) -
        ∑ j : Fin (n + 1), c j * (T ℝ (j : ℕ)).eval (HM.FunctionApproximation.chebZ m k)) ^ 2 := by
  refine pn_ls_orth (fun (j : Fin (n + 1)) k => (T ℝ (j : ℕ)).eval
    (HM.FunctionApproximation.chebZ m k)) (fun i j hij => ?_) (fun j => ?_)
    (fun k => f (HM.FunctionApproximation.chebZ m k)) c
  · rw [HM.FunctionApproximation.cheb_orth_fin (by omega) (by omega)]
    simp [Fin.val_ne_of_ne hij]
  · have hsq : ∑ k : Fin m, (T ℝ (j : ℕ)).eval (HM.FunctionApproximation.chebZ m k) ^ 2 =
        ∑ k : Fin m, (T ℝ (j : ℕ)).eval (HM.FunctionApproximation.chebZ m k) *
          (T ℝ (j : ℕ)).eval (HM.FunctionApproximation.chebZ m k) :=
      Finset.sum_congr rfl fun k _ => sq _
    rw [hsq, HM.FunctionApproximation.cheb_orth_fin (by omega) (by omega)]
    have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    split_ifs
    · exact absurd rfl ‹_›
    · exact hm.ne'
    · exact (half_pos hm).ne'

end LS.PracticalDP
