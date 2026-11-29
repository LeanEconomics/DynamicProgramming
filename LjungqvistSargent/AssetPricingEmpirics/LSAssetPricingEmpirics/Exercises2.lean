/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.Tallarini
import Mathlib.Algebra.Ring.GeomSum

/-!
# Exercises 14.4–14.5: the term structure under AR(1) consumption; multiplier preferences

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercises 14.4–14.5,
pp. 613–615.

* Exercise 14.4: `C' = C*C^ϕε'` with `ε'` lognormal with mean `1` and variance `σ²`, i.e.
  `log ε' = −v/2 + v^{1/2}ξ'`, `ξ' ∼ N(0, 1)`, `v = log(1 + σ²)` (`ex144_shock_mean`,
  `ex144_shock_variance`). In logs `c_{t+1} = c* + ϕc_t + log ε_{t+1}`, solved by
  `ex144_path_closed`. The `j`-period bond price
  `β^j E_t(C_{t+j}/C_t)^{−γ}` is exponential affine in `c_t` (`exercise_14_4_b`), so the yield is
  `R̃_j = −log β + b_jc_t + a_j` with `b_j = γ(ϕ^j − 1)/j` (`exercise_14_4_b_yield`).
  `b_j < 0`: rates are low exactly when consumption is high (`exercise_14_4_e`); `|b_j|` falls
  strictly with maturity (`ex144_b_sq_strictAnti`), so short rates are the more responsive
  (`exercise_14_4_d`) and the more variable (`exercise_14_4_c`), contrary to Economist A; as
  `ϕ → 1`, `b_j → 0` (`exercise_14_4_f`).
* Exercise 14.5: (a) the guess `U = k₀ + k₁c` solves (14.7.6) iff
  `k₁ = 1/(1 − β)`, `k₀ = β/(1 − β)²(µ − σ_c²/(2θ(1 − β)))` (`exercise_14_5_a`, from `eq_14_7_9`
  and `tallarini_linear_unique`); (b) the variance form (3) (`exercise_14_5_b`, from
  `eq_14_7_10`); (c) `∂U_t/∂C_t = k₁/C_t` (`exercise_14_5_c_now`) and, on a finite state space,
  `∂U_t/∂C_{t+1,j} = βP_j exp(−U_{t+1,j}/θ)/(E_t exp(−U_{t+1}/θ)) · k₁/C_{t+1,j}`
  (`exercise_14_5_c_next`; the printed formula is this derivative per unit of probability,
  `exercise_14_5_c_density`); (d) the likelihood ratio is `exp(wε − w²/2)` with
  `w = −σ_c/(θ(1 − β)) = σ_c(1 − γ)` (`exercise_14_5_d`, from `eq_14_7_14`, `eq_14_7_16`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, Exercise 14.4, p. 613: `ε'` lognormal with mean one: `E exp(−v/2 + v^{1/2}ξ') = 1`. -/
theorem ex144_shock_mean {ξ : Ω → ℝ} (hξ : HasLaw ξ (gaussianReal 0 1) P) {v : ℝ} (hv : 0 ≤ v) :
    ∫ ω, Real.exp (-v / 2 + Real.sqrt v * ξ ω) ∂P = 1 := by
  rw [lognormal_integral_exp_affine hξ, Real.sq_sqrt hv, show -v / 2 + v / 2 = 0 by ring,
    Real.exp_zero]

/-- LS, Exercise 14.4, p. 613: with `v = log(1 + σ²)`, `ε' = exp(−v/2 + v^{1/2}ξ')` has variance
`σ²`. -/
theorem ex144_shock_variance [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : HasLaw ξ (gaussianReal 0 1) P) (σ : ℝ) :
    Var[fun ω => Real.exp (-Real.log (1 + σ ^ 2) / 2 + Real.sqrt (Real.log (1 + σ ^ 2)) * ξ ω);
      P] = σ ^ 2 := by
  have hv : 0 ≤ Real.log (1 + σ ^ 2) := Real.log_nonneg (by nlinarith)
  have hY := lognormal_hasLaw_affine hξ (-Real.log (1 + σ ^ 2) / 2)
    (Real.sqrt (Real.log (1 + σ ^ 2)))
  rw [lognormal_variance hY, ex144_shock_mean hξ hv, Real.coe_toNNReal _ (sq_nonneg _),
    Real.sq_sqrt hv, Real.exp_log (by positivity)]
  ring

/-- LS, Exercise 14.4: log consumption `c_{t+1} = c* + ϕc_t + log ε_{t+1}` with
`log ε_{t+1} = −v/2 + v^{1/2}x_t`, from `c₀ = c`. -/
noncomputable def ex144_path (cs φ v c : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => c
  | n + 1 => cs + φ * ex144_path cs φ v c x n + (-v / 2 + Real.sqrt v * x n)

/-- LS, Exercise 14.4: `c_n = ϕ^nc + ∑_{i<n} ϕ^{n−1−i}(c* − v/2 + v^{1/2}x_i)`. -/
theorem ex144_path_closed (cs φ v c : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    ex144_path cs φ v c x n = φ ^ n * c +
      ∑ i ∈ Finset.range n, φ ^ (n - 1 - i) * (cs - v / 2 + Real.sqrt v * x i) := by
  induction n with
  | zero => simp [ex144_path]
  | succ n ih =>
    rw [ex144_path, ih, Finset.sum_range_succ]
    have e : ∀ i ∈ Finset.range n, φ ^ (n + 1 - 1 - i) * (cs - v / 2 + Real.sqrt v * x i) =
        φ * (φ ^ (n - 1 - i) * (cs - v / 2 + Real.sqrt v * x i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, pow_succ]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, show n + 1 - 1 - n = 0 by omega]
    ring

/-- LS, Exercise 14.4(b), p. 613: the `j`-period bond price
`β^jE_t(C_{t+j}/C_t)^{−γ} = β^j exp(−γ(ϕ^j − 1)c − γ(c* − v/2)S₁ + γ²vS₂/2)` with
`S₁ = ∑_{i<j}ϕ^{j−1−i}`, `S₂ = ∑_{i<j}ϕ^{2(j−1−i)}`. -/
theorem exercise_14_4_b {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) {v : ℝ} (hv : 0 ≤ v) (β γ cs φ c : ℝ)
    (j : ℕ) :
    β ^ j * ∫ ω, Real.exp (-γ * (ex144_path cs φ v c (fun i => ξ i ω) j - c)) ∂P =
      β ^ j * Real.exp (-γ * (φ ^ j - 1) * c -
        γ * (cs - v / 2) * ∑ i ∈ Finset.range j, φ ^ (j - 1 - i) +
        γ ^ 2 * v * (∑ i ∈ Finset.range j, (φ ^ (j - 1 - i)) ^ 2) / 2) := by
  congr 1
  have hind' : iIndepFun (fun i : Fin j => ξ i) P := hind.precomp Fin.val_injective
  have h := lognormal_integral_exp_shocks hind' (fun i => hlaw i)
    (-γ * (φ ^ j - 1) * c - γ * (cs - v / 2) * ∑ i ∈ Finset.range j, φ ^ (j - 1 - i))
    (fun i : Fin j => -γ * Real.sqrt v * φ ^ (j - 1 - (i : ℕ)))
  have e : ∀ ω, -γ * (ex144_path cs φ v c (fun i => ξ i ω) j - c) =
      (-γ * (φ ^ j - 1) * c - γ * (cs - v / 2) * ∑ i ∈ Finset.range j, φ ^ (j - 1 - i)) +
        ∑ i : Fin j, -γ * Real.sqrt v * φ ^ (j - 1 - (i : ℕ)) * ξ i ω := by
    intro ω
    rw [ex144_path_closed, ← Fin.sum_univ_eq_sum_range (fun i => φ ^ (j - 1 - i) *
      (cs - v / 2 + Real.sqrt v * ξ i ω)), ← Fin.sum_univ_eq_sum_range (fun i => φ ^ (j - 1 - i))]
    have h1 : ∑ i : Fin j, φ ^ (j - 1 - (i : ℕ)) * (cs - v / 2 + Real.sqrt v * ξ i ω) =
        (cs - v / 2) * ∑ i : Fin j, φ ^ (j - 1 - (i : ℕ)) +
          ∑ i : Fin j, φ ^ (j - 1 - (i : ℕ)) * Real.sqrt v * ξ i ω := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i : Fin j, -γ * Real.sqrt v * φ ^ (j - 1 - (i : ℕ)) * ξ i ω =
        -γ * ∑ i : Fin j, φ ^ (j - 1 - (i : ℕ)) * Real.sqrt v * ξ i ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2]
    ring
  simp only [e]
  rw [h]
  congr 1
  have e2 : ∑ i : Fin j, (-γ * Real.sqrt v * φ ^ (j - 1 - (i : ℕ))) ^ 2 =
      γ ^ 2 * v * ∑ i ∈ Finset.range j, (φ ^ (j - 1 - i)) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (φ ^ (j - 1 - i)) ^ 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hv]
    ring
  rw [e2]

/-- LS, Exercise 14.4: the yield loading on log consumption, `b_j = γ(ϕ^j − 1)/j`. -/
noncomputable def ex144_b (γ φ : ℝ) (j : ℕ) : ℝ := γ * (φ ^ j - 1) / j

/-- LS, Exercise 14.4(b): the yield `R̃_j = −(1/j) log p_j` is affine in `c_t`:
`R̃_j = −log β + b_jc_t + (γ(c* − v/2)S₁ − γ²vS₂/2)/j`. -/
theorem exercise_14_4_b_yield {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) {v β : ℝ} (hv : 0 ≤ v) (hβ : 0 < β)
    (γ cs φ c : ℝ) {j : ℕ} (hj : 0 < j) :
    -Real.log (β ^ j * ∫ ω, Real.exp (-γ * (ex144_path cs φ v c (fun i => ξ i ω) j - c)) ∂P)
        / j =
      -Real.log β + ex144_b γ φ j * c +
        (γ * (cs - v / 2) * ∑ i ∈ Finset.range j, φ ^ (j - 1 - i) -
          γ ^ 2 * v * (∑ i ∈ Finset.range j, (φ ^ (j - 1 - i)) ^ 2) / 2) / j := by
  rw [exercise_14_4_b hind hlaw hv, Real.log_mul (pow_pos hβ j).ne' (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp, ex144_b]
  have : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  field_simp
  ring

/-- `b_j = −γ(1 − ϕ) · (1/j)∑_{i<j}ϕ^i`. -/
theorem ex144_b_eq (γ φ : ℝ) (j : ℕ) :
    ex144_b γ φ j = -γ * (1 - φ) * ((∑ i ∈ Finset.range j, φ ^ i) / j) := by
  rw [ex144_b, ← geom_sum_mul]
  ring

/-- The average `(1/j)∑_{i<j}ϕ^i` falls strictly with `j ≥ 1` for `0 < ϕ < 1`. -/
theorem ex144_avg_strictAnti {φ : ℝ} (h0 : 0 < φ) (h1 : φ < 1) {j : ℕ} (hj : 0 < j) :
    (∑ i ∈ Finset.range (j + 1), φ ^ i) / (j + 1 : ℕ) < (∑ i ∈ Finset.range j, φ ^ i) / j := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hlt : (j : ℝ) * φ ^ j < ∑ i ∈ Finset.range j, φ ^ i := by
    have : ∑ _i ∈ Finset.range j, φ ^ j < ∑ i ∈ Finset.range j, φ ^ i := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hj.ne') fun i hi => ?_
      exact pow_lt_pow_right_of_lt_one₀ h0 h1 (Finset.mem_range.1 hi)
    simpa using this
  rw [Finset.sum_range_succ, div_lt_div_iff₀ (by positivity) hjr]
  push_cast
  nlinarith

/-- LS, Exercise 14.4(c)–(d): `b_j²` falls strictly with maturity `j ≥ 1` (`γ ≠ 0`,
`0 < ϕ < 1`). -/
theorem ex144_b_sq_strictAnti {γ φ : ℝ} (hγ : γ ≠ 0) (h0 : 0 < φ) (h1 : φ < 1) {j : ℕ}
    (hj : 0 < j) : ex144_b γ φ (j + 1) ^ 2 < ex144_b γ φ j ^ 2 := by
  rw [ex144_b_eq, ex144_b_eq]
  have ha := ex144_avg_strictAnti h0 h1 hj
  have hpos : 0 < (∑ i ∈ Finset.range (j + 1), φ ^ i) / (j + 1 : ℕ) := by
    apply div_pos _ (by positivity)
    exact Finset.sum_pos (fun i _ => pow_pos h0 i) (Finset.nonempty_range_iff.2 (by omega))
  have hc : 0 < (γ * (1 - φ)) ^ 2 := by
    have : γ * (1 - φ) ≠ 0 := mul_ne_zero hγ (by linarith)
    positivity
  have := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ha hpos.le two_ne_zero) hc
  calc (-γ * (1 - φ) * ((∑ i ∈ Finset.range (j + 1), φ ^ i) / (j + 1 : ℕ))) ^ 2
      = (γ * (1 - φ)) ^ 2 * ((∑ i ∈ Finset.range (j + 1), φ ^ i) / (j + 1 : ℕ)) ^ 2 := by ring
    _ < (γ * (1 - φ)) ^ 2 * ((∑ i ∈ Finset.range j, φ ^ i) / j) ^ 2 := this
    _ = _ := by ring

/-- LS, Exercise 14.4(c), p. 613: Economist A is wrong. For any random state `c_t` (with the same
distribution at all maturities), `Var(R̃_j) = b_j² Var(c_t)`, so the short yield is at least as
variable as every longer one, strictly when `Var c_t > 0`. -/
theorem exercise_14_4_c [IsProbabilityMeasure P] {γ φ : ℝ} (hγ : γ ≠ 0) (h0 : 0 < φ) (h1 : φ < 1)
    {c : Ω → ℝ} (hc : AEStronglyMeasurable c P) (hvar : 0 < Var[c; P]) (A : ℕ → ℝ) {j : ℕ}
    (hj : 1 < j) :
    Var[fun ω => A j + ex144_b γ φ j * c ω; P] = ex144_b γ φ j ^ 2 * Var[c; P] ∧
      Var[fun ω => A j + ex144_b γ φ j * c ω; P] < Var[fun ω => A 1 + ex144_b γ φ 1 * c ω; P] := by
  have hV : ∀ k, Var[fun ω => A k + ex144_b γ φ k * c ω; P] = ex144_b γ φ k ^ 2 * Var[c; P] :=
    fun k => by
      rw [variance_const_add (hc.const_mul _), variance_const_mul]
  refine ⟨hV j, ?_⟩
  rw [hV, hV]
  refine mul_lt_mul_of_pos_right ?_ hvar
  induction j with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge 1 n with h | h
    · exact (ex144_b_sq_strictAnti hγ h0 h1 (by omega)).trans (ih h)
    · have hn : n = 1 := by omega
      subst hn
      exact ex144_b_sq_strictAnti hγ h0 h1 one_pos

/-- LS, Exercise 14.4(d), p. 613: Economist B is right: the short yield responds more to `C_t`
than any longer yield, `|b_j| < |b_1|` for `j > 1`. -/
theorem exercise_14_4_d {γ φ : ℝ} (hγ : γ ≠ 0) (h0 : 0 < φ) (h1 : φ < 1) {j : ℕ} (hj : 1 < j) :
    |ex144_b γ φ j| < |ex144_b γ φ 1| := by
  rw [← sq_lt_sq]
  induction j with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge 1 n with h | h
    · exact (ex144_b_sq_strictAnti hγ h0 h1 (by omega)).trans (ih h)
    · have hn : n = 1 := by omega
      subst hn
      exact ex144_b_sq_strictAnti hγ h0 h1 one_pos

/-- LS, Exercise 14.4(e), p. 614: yields fall with consumption, `b_j < 0` (`γ > 0`,
`0 < ϕ < 1`, `j ≥ 1`): low rates and high consumption go together, because high `C_t` means low
expected growth; the correlation is no ground for a policy of lowering rates. -/
theorem exercise_14_4_e {γ φ : ℝ} (hγ : 0 < γ) (h0 : 0 < φ) (h1 : φ < 1) {j : ℕ} (hj : 0 < j) :
    ex144_b γ φ j < 0 := by
  rw [ex144_b]
  apply div_neg_of_neg_of_pos _ (by exact_mod_cast hj)
  exact mul_neg_of_pos_of_neg hγ (by linarith [pow_lt_one₀ h0.le h1 hj.ne'])

/-- LS, Exercise 14.4(f), p. 614: Economist D is right in the limit: as `ϕ → 1` the loading of
every yield on consumption vanishes, `b_j → 0`. -/
theorem exercise_14_4_f (γ : ℝ) (j : ℕ) : Tendsto (fun φ => ex144_b γ φ j) (𝓝 1) (𝓝 0) := by
  have hc : Continuous (fun φ : ℝ => ex144_b γ φ j) := by
    unfold ex144_b; fun_prop
  simpa [ex144_b] using hc.tendsto 1

/-- LS, Exercise 14.5(a), p. 614: the guess `U = k₀ + k₁c` verifies recursion (1) for every `c`
iff `k₁ = 1/(1 − β)` and `k₀ = β/(1 − β)²(µ − σ_c²/(2θ(1 − β)))`. -/
theorem exercise_14_5_a {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) {β θ : ℝ} (hβ : β ≠ 1)
    (hθ : θ ≠ 0) (μ σ k₀ k₁ : ℝ) :
    (∀ c, k₀ + k₁ * c =
      c - β * θ * Real.log (∫ ω, Real.exp (-(k₀ + k₁ * (μ + c + σ * ε ω)) / θ) ∂P)) ↔
      k₁ = 1 / (1 - β) ∧ k₀ = β / (1 - β) ^ 2 * (μ - σ ^ 2 / (2 * θ * (1 - β))) := by
  constructor
  · exact tallarini_linear_unique hε hβ hθ μ σ k₀ k₁
  · rintro ⟨rfl, rfl⟩ c
    exact eq_14_7_9 hε hβ hθ μ σ c

/-- LS, Exercise 14.5(b), p. 614: at the solution of (a), recursion (1) is
`U_t = c_t + βE_tU_{t+1} − (β/(2θ))var_t(U_{t+1})` (3). -/
theorem exercise_14_5_b [IsProbabilityMeasure P] {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P)
    {β θ : ℝ} (hβ : β ≠ 1) (hθ : θ ≠ 0) (μ σ c : ℝ) :
    let k₀ := β / (1 - β) ^ 2 * (μ - σ ^ 2 / (2 * θ * (1 - β)))
    let k₁ := 1 / (1 - β)
    k₀ + k₁ * c = c + β * (∫ ω, k₀ + k₁ * (μ + c) + k₁ * σ * ε ω ∂P) -
      β / (2 * θ) * Var[fun ω => k₀ + k₁ * (μ + c) + k₁ * σ * ε ω; P] := by
  intro k₀ k₁
  rw [← eq_14_7_10 hε hθ]
  have h : k₀ + k₁ * c =
      c - β * θ * Real.log (∫ ω, Real.exp (-(k₀ + k₁ * (μ + c + σ * ε ω)) / θ) ∂P) :=
    eq_14_7_9 hε hβ hθ μ σ c
  have e : (fun ω => Real.exp (-(k₀ + k₁ * (μ + c + σ * ε ω)) / θ)) =
      fun ω => Real.exp (-(k₀ + k₁ * (μ + c) + k₁ * σ * ε ω) / θ) := by
    funext ω; congr 2; ring
  rw [h, tallarini_rs, e]
  ring

/-- LS, Exercise 14.5(c), p. 614: `∂U_t/∂C_t = k₁/C_t` for `U_t = k₀ + k₁ log C_t`. -/
theorem exercise_14_5_c_now {C : ℝ} (hC : 0 < C) (k₀ k₁ : ℝ) :
    HasDerivAt (fun x => k₀ + k₁ * Real.log x) (k₁ / C) C := by
  have := ((Real.hasDerivAt_log hC.ne').const_mul k₁).const_add k₀
  simpa [div_eq_mul_inv] using this

/-- LS, Exercise 14.5(c), p. 614, on a finite state space with probabilities `P_k`: for
`U_t = log C_t − βθ log ∑_k P_k exp(−U_{t+1,k}/θ)` with `U_{t+1,k} = k₀ + k₁ log C_{t+1,k}`,
`∂U_t/∂C_{t+1,j} = β(exp(−U_{t+1,j}/θ)P_j/∑_kP_k exp(−U_{t+1,k}/θ)) · k₁/C_{t+1,j}`. -/
theorem exercise_14_5_c_next {X : Type*} [Fintype X] [DecidableEq X] {c' : X → ℝ} (j : X)
    (hc : 0 < c' j) {θ : ℝ} (hθ : θ ≠ 0) (C₀ β k₀ k₁ : ℝ) {p : X → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hpj : 0 < p j) :
    HasDerivAt (fun x => Real.log C₀ - β * θ * Real.log (∑ k, p k *
        Real.exp (-(k₀ + k₁ * Real.log (Function.update c' j x k)) / θ)))
      (β * (Real.exp (-(k₀ + k₁ * Real.log (c' j)) / θ) * p j /
        (∑ k, p k * Real.exp (-(k₀ + k₁ * Real.log (c' k)) / θ))) * (k₁ / c' j)) (c' j) := by
  set S := ∑ k, p k * Real.exp (-(k₀ + k₁ * Real.log (c' k)) / θ)
  have hS : 0 < S := by
    refine lt_of_lt_of_le (mul_pos hpj (Real.exp_pos (-(k₀ + k₁ * Real.log (c' j)) / θ))) ?_
    exact Finset.single_le_sum (f := fun k => p k * Real.exp (-(k₀ + k₁ * Real.log (c' k)) / θ))
      (fun k _ => mul_nonneg (hp k) (Real.exp_pos _).le) (Finset.mem_univ j)
  have hval : (∑ k, p k * Real.exp (-(k₀ + k₁ * Real.log (Function.update c' j (c' j) k)) / θ))
      = S := by simp [S]
  have hsum : HasDerivAt (fun x => ∑ k, p k *
      Real.exp (-(k₀ + k₁ * Real.log (Function.update c' j x k)) / θ))
      (∑ k, if k = j then p j * (Real.exp (-(k₀ + k₁ * Real.log (c' j)) / θ) *
        (-(k₁ * (1 / c' j)) / θ)) else 0) (c' j) := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    by_cases hk : k = j
    · subst hk
      simp only [Function.update_self, ↓reduceIte]
      have h1 : HasDerivAt (fun x => -(k₀ + k₁ * Real.log x) / θ) (-(k₁ * (1 / c' k)) / θ)
          (c' k) := by
        have := ((((Real.hasDerivAt_log hc.ne').const_mul k₁).const_add k₀).neg).div_const θ
        simpa [one_div] using this
      exact (h1.exp).const_mul (p k)
    · simp only [Function.update_of_ne hk, hk, ↓reduceIte]
      exact hasDerivAt_const _ _
  rw [Finset.sum_ite_eq' Finset.univ j] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  have hlog := hsum.log (by rw [hval]; exact hS.ne')
  rw [hval] at hlog
  have := (hlog.const_mul (β * θ)).const_sub (Real.log C₀)
  convert this using 1
  field_simp

/-- LS, Exercise 14.5(c): dividing the derivative of `exercise_14_5_c_next` by the probability
`P_j` gives the printed density form
`β(exp(−θ^{−1}U_{t+1})/E_t exp(−θ^{−1}U_{t+1})) · k₁/C_{t+1}`. -/
theorem exercise_14_5_c_density {β e S p k₁ c : ℝ} (hp : 0 < p) :
    β * (e * p / S) * (k₁ / c) / p = β * (e / S) * (k₁ / c) := by
  field_simp

/-- LS, Exercise 14.5(d), p. 615: with `k₁ = 1/(1 − β)` and `θ` tied to `γ` by (14.7.5), the
likelihood ratio `g(ε) = exp((1 − β)(1 − γ)U_{t+1})/E_t exp((1 − β)(1 − γ)U_{t+1})` is
`exp(wε − w²/2)` with `w = −σ_c/(θ(1 − β))`. -/
theorem exercise_14_5_d {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) {β γ : ℝ} (hβ : β ≠ 1)
    (hγ : γ ≠ 1) (μ σ c k₀ x : ℝ) :
    Real.exp ((1 - β) * (1 - γ) * (k₀ + 1 / (1 - β) * (μ + c + σ * x))) /
        ∫ ω, Real.exp ((1 - β) * (1 - γ) * (k₀ + 1 / (1 - β) * (μ + c + σ * ε ω))) ∂P =
      lognormal_lr (-σ / (tallarini_theta β γ * (1 - β))) x := by
  rw [eq_14_7_16 hβ hγ]
  exact eq_14_7_14 hε hβ γ μ σ c k₀ x

end LS.AssetPricingEmpirics
