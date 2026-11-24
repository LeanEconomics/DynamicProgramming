/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import IncompleteMarkets.BWKrusellSmith
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The perceived law of motion and its accuracy (HM §9.3.1, §9.4.2)

Heer and Maußner (HM), §9.3.1, pp. 490–500, and §9.4.2, pp. 508–513. The perceived law (9.12)
`ln K′ = γ₀ + γ₁ ln K` (and its two-regime form (9.26)) is Miao's `bw_ksLaw`; the outer loop of
Algorithms 9.3.1 and 9.4.1 (Steps 5–7) is Miao's `bw_ksUpdate`: for a FIXED simulated shock path
`zs`, the coefficients are mapped to the OLS coefficients of the capital path they generate, and
an equilibrium of the algorithm is a fixed point (`bw_ksConsistent`).

* (9.12): the fixed point of the law is `K̄ = exp(γ₀/(1 − γ₁))` (`eq_9_12_fixed_point`),
  equivalently `γ₀ = (1 − γ₁) ln K̄` (`fn11_intercept`, footnote 11); along the law,
  `ln K_n − ln K̄ = γ₁ⁿ(ln K₀ − ln K̄)` (`eq_9_12_iterate`), so `K_n → K̄` from `K₀ ≠ K̄` iff
  `|γ₁| < 1` (`eq_9_12_converges_iff`). Footnote 11 calls `γ₁ < 1` "the stability condition";
  `γ₁ = −2 < 1` does not converge (`fn11_stability_printed`).
* p. 499: `K̄` is very sensitive to `γ₀, γ₁` when `γ₁` is near one: `∂K̄/∂γ₀ = K̄/(1 − γ₁)`,
  `∂K̄/∂γ₁ = K̄γ₀/(1 − γ₁)²` (`p499_sensitivity`).
* Steps 6–7: an exact law is a fixed point with `R² = 1` (`alg_9_3_1_consistent_of_exact`,
  `alg_9_4_1_consistent_of_exact`); an instance where the hypotheses hold
  (`alg_9_3_1_fixed_point_instance`); a fixed point need not be an exact law
  (`ks_fixed_point_not_exact`), which is why Step 8 tests the fit.
* Den Haan's test (9.27): the corrected recursion `dh_tilde`, `ln K̃_{t′+n} = γ₀(Z_{t′+n−1}) +
  γ₁(Z_{t′+n−1}) ln K̃_{t′+n−1}` (`eq_9_27a`, `eq_9_27b`), whose first step is the one-step
  forecast `K̂_{t′+1} = H(K_{t′}, Z_{t′})` (`eq_9_27_one_step`). The printed (9.27b) indexes the
  regime by `Z_{t′+n}` (`dh_printed`), which disagrees with `K̂_{t′+1}`
  (`eq_9_27b_printed_index`), and has `K̃` instead of `ln K̃` on the left, which never reproduces
  an exact law since `ln K < K` (`eq_9_27b_printed_lhs`).
* Error accumulation, p. 515: if one-step errors are at most `ε` and `|γ₁| ≤ g`, the `n`-step
  error is at most `ε Σ_{j<n} gʲ` (`dh_error_bound`), at most `ε/(1 − g)` for `g < 1`
  (`dh_error_le`), and grows by at most `εgᵐ/(1 − g)` after horizon `m`
  (`dh_bound_saturates`): errors accumulate but level off, as Figure 9.8 shows.
-/

namespace HM.DistributionDynamics

open Real Filter Topology Finset Miao.IncompleteMarkets

/-- HM, (9.12), p. 492, and footnote 11, p. 494: for `K > 0` and `γ₁ ≠ 1`, `K` is a fixed point
of the law `K′ = exp(γ₀ + γ₁ ln K)` iff `K = exp(γ₀/(1 − γ₁))`. -/
theorem eq_9_12_fixed_point {Z : Type*} (b0 b1 : Z → ℝ) (z : Z) {K : ℝ} (hK : 0 < K)
    (h1 : b1 z ≠ 1) : bw_ksLaw b0 b1 z K = K ↔ K = exp (b0 z / (1 - b1 z)) := by
  have hne : 1 - b1 z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  unfold bw_ksLaw
  constructor
  · intro h
    have hl : b0 z + b1 z * log K = log K := by
      have := congrArg log h; rwa [log_exp] at this
    rw [← exp_log hK]
    congr 1
    field_simp
    linarith
  · intro h
    have hl : log K = b0 z / (1 - b1 z) := by rw [h, log_exp]
    conv_rhs => rw [← exp_log hK]
    congr 1
    rw [hl]
    field_simp
    ring

/-- HM, footnote 11, p. 494: in the steady state of (9.12), `γ₀ = (1 − γ₁) ln K̄`. -/
theorem fn11_intercept {γ0 γ1 Kbar : ℝ} (hK : 0 < Kbar) (h1 : γ1 ≠ 1) :
    Kbar = exp (γ0 / (1 - γ1)) ↔ γ0 = (1 - γ1) * log Kbar := by
  have hne : 1 - γ1 ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  constructor
  · intro h; rw [h, log_exp]; field_simp
  · intro h; rw [h, mul_div_cancel_left₀ _ hne, exp_log hK]

/-- HM, (9.12): along the law `x_{n+1} = γ₀ + γ₁xₙ` (`x = ln K`), with `x̄ = γ₀/(1 − γ₁)`,
`xₙ − x̄ = γ₁ⁿ(x₀ − x̄)`; in particular `xₙ = γ₀(1 − γ₁ⁿ)/(1 − γ₁) + γ₁ⁿx₀`. -/
theorem eq_9_12_iterate {γ0 γ1 : ℝ} (h1 : γ1 ≠ 1) {x : ℕ → ℝ}
    (hx : ∀ n, x (n + 1) = γ0 + γ1 * x n) (n : ℕ) :
    x n - γ0 / (1 - γ1) = γ1 ^ n * (x 0 - γ0 / (1 - γ1)) ∧
      x n = γ0 * (1 - γ1 ^ n) / (1 - γ1) + γ1 ^ n * x 0 := by
  have hne : 1 - γ1 ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hfix : γ0 + γ1 * (γ0 / (1 - γ1)) = γ0 / (1 - γ1) := by field_simp; ring
  have h : x n - γ0 / (1 - γ1) = γ1 ^ n * (x 0 - γ0 / (1 - γ1)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [hx, pow_succ]; linear_combination γ1 * ih + hfix
  refine ⟨h, ?_⟩
  have e : x n = γ0 / (1 - γ1) + γ1 ^ n * (x 0 - γ0 / (1 - γ1)) := by linarith
  rw [e]; field_simp; ring

/-- HM, (9.12) and footnote 11: from `ln K₀ ≠ ln K̄` the log-linear law converges to its
steady state iff `|γ₁| < 1`. -/
theorem eq_9_12_converges_iff {γ0 γ1 : ℝ} (h1 : γ1 ≠ 1) {x : ℕ → ℝ}
    (hx : ∀ n, x (n + 1) = γ0 + γ1 * x n) (h0 : x 0 ≠ γ0 / (1 - γ1)) :
    Tendsto x atTop (𝓝 (γ0 / (1 - γ1))) ↔ |γ1| < 1 := by
  set c := x 0 - γ0 / (1 - γ1) with hc
  have hc0 : c ≠ 0 := sub_ne_zero.2 h0
  have hform : ∀ n, x n = γ0 / (1 - γ1) + γ1 ^ n * c := fun n => by
    have := (eq_9_12_iterate h1 hx n).1; linarith
  rw [← tendsto_pow_atTop_nhds_zero_iff]
  constructor
  · intro h
    have h2 : Tendsto (fun n => (x n - γ0 / (1 - γ1)) / c) atTop (𝓝 0) := by
      have := (h.sub_const (γ0 / (1 - γ1))).div_const c
      simpa using this
    refine h2.congr fun n => ?_
    rw [hform n]; field_simp; ring
  · intro h
    have h2 := (h.mul_const c).const_add (γ0 / (1 - γ1))
    simp only [zero_mul, add_zero] at h2
    exact h2.congr fun n => (hform n).symm

/-- HM, footnote 11, p. 494, printed: "`γ₁ < 1`" is not sufficient for stability: with
`γ₁ = −2 < 1` the law diverges from any `ln K₀ ≠ ln K̄`. -/
theorem fn11_stability_printed {γ0 : ℝ} {x : ℕ → ℝ} (hx : ∀ n, x (n + 1) = γ0 + (-2) * x n)
    (h0 : x 0 ≠ γ0 / (1 - (-2))) : (-2 : ℝ) < 1 ∧ ¬ Tendsto x atTop (𝓝 (γ0 / (1 - (-2)))) := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := (eq_9_12_converges_iff (by norm_num) hx h0).1 h
  norm_num at this

/-- HM, p. 499: the steady state `K̄ = exp(γ₀/(1 − γ₁))` reacts to the coefficients with
`∂K̄/∂γ₀ = K̄/(1 − γ₁)` and `∂K̄/∂γ₁ = K̄γ₀/(1 − γ₁)²`, both large when `γ₁` is close to one:
"small errors in the estimation of `γᵢ` imply large errors in the computation of `K̄`". -/
theorem p499_sensitivity {γ0 γ1 : ℝ} (h1 : γ1 ≠ 1) :
    HasDerivAt (fun c => exp (c / (1 - γ1))) (exp (γ0 / (1 - γ1)) / (1 - γ1)) γ0 ∧
      HasDerivAt (fun g => exp (γ0 / (1 - g)))
        (exp (γ0 / (1 - γ1)) * (γ0 / (1 - γ1) ^ 2)) γ1 := by
  have hne : 1 - γ1 ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  constructor
  · have := ((hasDerivAt_id' γ0).div_const (1 - γ1)).exp
    convert this using 1
    ring
  · have hd : HasDerivAt (fun g => 1 - g) (-1) γ1 := by
      simpa using (hasDerivAt_id γ1).const_sub 1
    have hq := (HasDerivAt.div (hasDerivAt_const γ1 γ0) hd hne).exp
    convert hq using 1
    simp only [Pi.div_apply]; ring

/-- HM, Algorithm 9.3.1, Steps 6–7, p. 492 (one regime, `Z = Unit`): if the capital path
simulated under the perceived law (9.12) obeys it exactly on the sample `[T₀, T)` and `ln K`
varies there, the coefficients are a fixed point of the OLS update and `R² = 1`. -/
theorem alg_9_3_1_consistent_of_exact {sim : (Unit → ℝ) → (Unit → ℝ) → ℕ → ℝ} {T0 T : ℕ}
    {b0 b1 : Unit → ℝ}
    (hlaw : ∀ t, T0 ≤ t → t < T → sim b0 b1 (t + 1) = bw_ksLaw b0 b1 () (sim b0 b1 t))
    (hvar : ∑ t ∈ bw_ksSample (fun _ => ()) T0 T (),
      (log (sim b0 b1 t) - bw_mean (bw_ksSample (fun _ => ()) T0 T ())
        (fun t => log (sim b0 b1 t))) ^ 2 ≠ 0) :
    bw_ksConsistent sim (fun _ => ()) T0 T b0 b1 ∧
      bw_rsq (bw_ksSample (fun _ => ()) T0 T ()) (fun t => log (sim b0 b1 t))
        (fun t => log (sim b0 b1 (t + 1))) = 1 := by
  refine ⟨bw_ks_fixed_point_of_exact hlaw fun _ => hvar, ?_⟩
  refine bw_rsq_exact (b0 := b0 ()) (b1 := b1 ()) (fun t ht => ?_) hvar
  simp only [bw_ksSample, Finset.mem_filter, Finset.mem_Ico] at ht
  rw [hlaw t ht.1.1 ht.1.2, (eq_17_12 b0 b1 _ _).1]

/-- HM, Algorithm 9.4.1, Steps 6–7, p. 512, with the two-regime law (9.26) (`Z = Bool`,
`true` = good times): for a fixed simulated shock path `zs`, an exactly obeyed law is a fixed
point of the regime-by-regime OLS update and each regression has `R² = 1`. -/
theorem alg_9_4_1_consistent_of_exact {sim : (Bool → ℝ) → (Bool → ℝ) → ℕ → ℝ} {zs : ℕ → Bool}
    {T0 T : ℕ} {b0 b1 : Bool → ℝ}
    (hlaw : ∀ t, T0 ≤ t → t < T → sim b0 b1 (t + 1) = bw_ksLaw b0 b1 (zs t) (sim b0 b1 t))
    (hvar : ∀ z, ∑ t ∈ bw_ksSample zs T0 T z,
      (log (sim b0 b1 t) - bw_mean (bw_ksSample zs T0 T z) (fun t => log (sim b0 b1 t))) ^ 2
        ≠ 0) :
    bw_ksConsistent sim zs T0 T b0 b1 ∧ ∀ z,
      bw_rsq (bw_ksSample zs T0 T z) (fun t => log (sim b0 b1 t))
        (fun t => log (sim b0 b1 (t + 1))) = 1 := by
  refine ⟨bw_ks_fixed_point_of_exact hlaw hvar, fun z => ?_⟩
  refine bw_rsq_exact (b0 := b0 z) (b1 := b1 z) (fun t ht => ?_) (hvar z)
  simp only [bw_ksSample, Finset.mem_filter, Finset.mem_Ico] at ht
  rw [hlaw t ht.1.1 ht.1.2, (eq_17_12 b0 b1 _ _).1, ht.2]

/-- HM, Algorithm 9.3.1: the hypotheses of `alg_9_3_1_consistent_of_exact` hold for the
simulator in which capital follows the perceived law itself (exact aggregation, as for the
representative agent): with `γ₀ = 0`, `γ₁ = 1/2`, `K₀ = e` and the sample `{0, 1}`, the
coefficients `(0, 1/2)` are a fixed point of the update. -/
theorem alg_9_3_1_fixed_point_instance :
    bw_ksConsistent (fun b0 b1 t => (fun K => bw_ksLaw b0 b1 () K)^[t] (exp 1)) (fun _ => ())
      0 2 (fun _ => 0) (fun _ => 1 / 2) := by
  refine (alg_9_3_1_consistent_of_exact (fun t _ _ => ?_) ?_).1
  · simp only [Function.iterate_succ_apply']
  · have hs : bw_ksSample (fun _ => ()) 0 2 () = {0, 1} := by decide
    rw [hs]
    simp [bw_mean, bw_ksLaw]
    norm_num

/-- HM, Algorithm 9.3.1, Step 8, p. 493: a fixed point of the update need not be an exact
law. If the simulated path does not depend on the coefficients and `ln K_t = t²`
(`t = 0, 1, 2, 3`), the OLS coefficients are a fixed point, but they do not reproduce the path
on the sample: hence the goodness-of-fit test of Step 8. -/
theorem ks_fixed_point_not_exact :
    ∃ (sim : (Unit → ℝ) → (Unit → ℝ) → ℕ → ℝ) (b0 b1 : Unit → ℝ),
      bw_ksConsistent sim (fun _ => ()) 0 3 b0 b1 ∧
      ∃ t ∈ bw_ksSample (fun _ => ()) 0 3 (),
        log (sim b0 b1 (t + 1)) ≠ b0 () + b1 () * log (sim b0 b1 t) := by
  set sim : (Unit → ℝ) → (Unit → ℝ) → ℕ → ℝ := fun _ _ t => exp ((t : ℝ) ^ 2)
  set c := bw_ksUpdate sim (fun _ => ()) 0 3 (fun _ => 0) (fun _ => 0)
  refine ⟨sim, c.1, c.2, rfl, ?_⟩
  by_contra! hall
  have hs : ∀ t, t < 3 → t ∈ bw_ksSample (fun _ => ()) 0 3 () := fun t ht => by
    simp [bw_ksSample, ht]
  have e0 := hall 0 (hs 0 (by norm_num))
  have e1 := hall 1 (hs 1 (by norm_num))
  have e2 := hall 2 (hs 2 (by norm_num))
  simp only [sim, log_exp] at e0 e1 e2
  norm_num at e0 e1 e2
  linarith

/-- HM, (9.27), p. 513, corrected: Den Haan's `n`-period forecast `ln K̃_{t′+n}`, started at the
actual `ln K_{t′}` (`x = ln K`) and iterated on the perceived law with the regime of the period
being forecast from, `ln K̃_{t′+n} = γ₀(Z_{t′+n−1}) + γ₁(Z_{t′+n−1}) ln K̃_{t′+n−1}`. -/
noncomputable def dh_tilde {Z : Type*} (γ0 γ1 : Z → ℝ) (zs : ℕ → Z) (x : ℕ → ℝ) (t0 : ℕ) :
    ℕ → ℝ
  | 0 => x t0
  | n + 1 => γ0 (zs (t0 + n)) + γ1 (zs (t0 + n)) * dh_tilde γ0 γ1 zs x t0 n

/-- HM, (9.27b) as printed: the regime index is `Z_{t′+n}`. -/
noncomputable def dh_printed {Z : Type*} (γ0 γ1 : Z → ℝ) (zs : ℕ → Z) (x : ℕ → ℝ) (t0 : ℕ) :
    ℕ → ℝ
  | 0 => x t0
  | n + 1 => γ0 (zs (t0 + n + 1)) + γ1 (zs (t0 + n + 1)) * dh_printed γ0 γ1 zs x t0 n

/-- HM, (9.27a), p. 513: `K̃_{t′} = K_{t′}`. -/
theorem eq_9_27a {Z : Type*} (γ0 γ1 : Z → ℝ) (zs : ℕ → Z) (x : ℕ → ℝ) (t0 : ℕ) :
    dh_tilde γ0 γ1 zs x t0 0 = x t0 := rfl

/-- HM, (9.27b), p. 513, corrected: `ln K̃_{t′+n+1} = γ₀(Z_{t′+n}) + γ₁(Z_{t′+n}) ln K̃_{t′+n}`. -/
theorem eq_9_27b {Z : Type*} (γ0 γ1 : Z → ℝ) (zs : ℕ → Z) (x : ℕ → ℝ) (t0 n : ℕ) :
    dh_tilde γ0 γ1 zs x t0 (n + 1) =
      γ0 (zs (t0 + n)) + γ1 (zs (t0 + n)) * dh_tilde γ0 γ1 zs x t0 n := rfl

/-- HM, p. 512: the first step of the corrected (9.27) is the one-step forecast
`ln K̂_{t′+1} = γ₀(Z_{t′}) + γ₁(Z_{t′}) ln K_{t′}`. -/
theorem eq_9_27_one_step {Z : Type*} (γ0 γ1 : Z → ℝ) (zs : ℕ → Z) (x : ℕ → ℝ) (t0 : ℕ) :
    dh_tilde γ0 γ1 zs x t0 1 = γ0 (zs t0) + γ1 (zs t0) * x t0 := by
  simp [dh_tilde]

/-- HM, (9.27b), p. 513, printed regime index: with the regime switching from good to bad
between `t′` and `t′ + 1`, the printed recursion's first step differs from the one-step
forecast `K̂_{t′+1} = H(K_{t′}, Z_{t′})` of p. 512. -/
theorem eq_9_27b_printed_index :
    let γ0 : Bool → ℝ := fun z => if z then 1 else 0
    let zs : ℕ → Bool := fun t => t = 0
    dh_printed γ0 (fun _ => 0) zs (fun _ => 0) 0 1 ≠
      γ0 (zs 0) + (fun _ => (0 : ℝ)) (zs 0) * 0 := by
  intro γ0 zs
  simp [dh_printed, γ0, zs]

/-- HM, (9.27b), p. 513, printed left-hand side: read literally, `K̃ = γ₀ + γ₁ ln K̃` gives
`K̃_{t′+1} = ln K_{t′+1}` even when the law is exact, and `ln K < K` for every `K > 0`, so the
printed recursion never reproduces the capital path; the left-hand side should be `ln K̃`. -/
theorem eq_9_27b_printed_lhs {K : ℝ} (hK : 0 < K) : log K < K := by
  have := log_le_sub_one_of_pos hK
  linarith

/-- HM, p. 515: if the one-step errors are at most `ε`,
`|ln K_{t+1} − γ₀(Z_t) − γ₁(Z_t) ln K_t| ≤ ε`, and `|γ₁(Z)| ≤ g`, the `n`-period forecast
error is at most `ε Σ_{j<n} gʲ`: errors accumulate with the horizon. -/
theorem dh_error_bound {Z : Type*} {γ0 γ1 : Z → ℝ} {zs : ℕ → Z} {x : ℕ → ℝ} {ε g : ℝ}
    (hε : ∀ t, |x (t + 1) - (γ0 (zs t) + γ1 (zs t) * x t)| ≤ ε) (hg0 : 0 ≤ g)
    (hg : ∀ z, |γ1 z| ≤ g) (t0 n : ℕ) :
    |dh_tilde γ0 γ1 zs x t0 n - x (t0 + n)| ≤ ε * ∑ j ∈ range n, g ^ j := by
  induction n with
  | zero => simp [dh_tilde]
  | succ n ih =>
    have e : dh_tilde γ0 γ1 zs x t0 (n + 1) - x (t0 + (n + 1)) =
        γ1 (zs (t0 + n)) * (dh_tilde γ0 γ1 zs x t0 n - x (t0 + n)) -
          (x (t0 + n + 1) - (γ0 (zs (t0 + n)) + γ1 (zs (t0 + n)) * x (t0 + n))) := by
      rw [eq_9_27b, ← add_assoc]; ring
    have hs : ∑ j ∈ range (n + 1), g ^ j = 1 + g * ∑ j ∈ range n, g ^ j := by
      rw [sum_range_succ', mul_sum]; simp only [pow_succ, pow_zero]
      rw [add_comm]; congr 1; exact sum_congr rfl fun j _ => by ring
    rw [e, hs]
    calc _ ≤ |γ1 (zs (t0 + n)) * (dh_tilde γ0 γ1 zs x t0 n - x (t0 + n))| +
          |x (t0 + n + 1) - (γ0 (zs (t0 + n)) + γ1 (zs (t0 + n)) * x (t0 + n))| := abs_sub _ _
      _ ≤ g * (ε * ∑ j ∈ range n, g ^ j) + ε := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul (hg _) ih (abs_nonneg _) hg0) (hε _)
      _ = ε * (1 + g * ∑ j ∈ range n, g ^ j) := by ring

/-- HM, p. 515: with `0 ≤ g < 1` and `ε ≥ 0`, the accumulated error bound never exceeds
`ε/(1 − g)`. -/
theorem dh_error_le {ε g : ℝ} (hε : 0 ≤ ε) (hg0 : 0 ≤ g) (hg1 : g < 1) (n : ℕ) :
    ε * ∑ j ∈ range n, g ^ j ≤ ε / (1 - g) := by
  have hpos : 0 < 1 - g := by linarith
  have hs : ∑ j ∈ range n, g ^ j ≤ 1 / (1 - g) := by
    rw [le_div_iff₀ hpos, mul_comm, mul_neg_geom_sum]
    linarith [pow_nonneg hg0 n]
  calc ε * ∑ j ∈ range n, g ^ j ≤ ε * (1 / (1 - g)) := mul_le_mul_of_nonneg_left hs hε
    _ = ε / (1 - g) := by ring

/-- HM, p. 515 ("the errors do not increase significantly beyond `n = 25`"): beyond horizon `m`
the error bound grows by at most `εgᵐ/(1 − g)`. -/
theorem dh_bound_saturates {ε g : ℝ} (hε : 0 ≤ ε) (hg0 : 0 ≤ g) (hg1 : g < 1) (m k : ℕ) :
    ε * ∑ j ∈ range (m + k), g ^ j - ε * ∑ j ∈ range m, g ^ j ≤ ε * g ^ m / (1 - g) := by
  rw [sum_range_add, mul_add, add_sub_cancel_left]
  have e : ∑ j ∈ range k, g ^ (m + j) = g ^ m * ∑ j ∈ range k, g ^ j := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => pow_add _ _ _
  rw [e, ← mul_assoc, mul_comm ε, mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (dh_error_le hε hg0 hg1 k) (pow_nonneg hg0 m)

end HM.DistributionDynamics
