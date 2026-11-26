/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.Recursive
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The j-step pricing kernel and the term structure of yields

Ljungqvist and Sargent (LS), §8.10, pp. 280–282, and §8.11, pp. 283–284.

The one-step kernel of a Markov economy is a matrix `Q : Matrix S S ℝ`, `Q s s' = Q(s'|s)`.

* (8.10.3)/(8.10.6b): the `j`-step kernels are the matrix powers, `Q_j = Q^j`, and satisfy
  `Q_j(s''|s) = Σ_{s'} Q₁(s'|s) Q_{j−1}(s''|s')` (`eq_8_10_3`); with `Q = β u'(c̄(s'))/u'(c̄(s))
  π(s'|s)` (8.9.12), `Q^j(s''|s) = β^j u'(c̄(s''))/u'(c̄(s)) π^j(s''|s)` (`eq_8_10_2`).
* (8.10.4)–(8.10.5): with finitely many horizons, substituting the wealth (8.10.4b) into the
  budget (8.10.4a) is the identity (8.10.5) (`eq_8_10_5`); unbounded profits unless the braces
  vanish, i.e. the arbitrage-free formulas (8.10.6a,b) (`eq_8_10_6`).
* §8.11: risk-free prices `p_τ(s) = Σ_{s'} Q^τ(s'|s)` (`ls_riskfreePrice`), the recursion
  `p_τ = Q p_{τ−1}` (`ls_riskfreePrice_succ`), yields (8.11.1) (`eq_8_11_1`); footnote 15, the
  gross return (`ls_fn15_gross`, `ls_fn15_printed`).
* §8.11.1: unbundling bond prices `V = D P`: `P = D⁻¹ V` (`ls_unbundle_square`), the least-squares
  formula (8.11.2) recovers `P` (`eq_8_11_2`), and (8.11.3) gives prices consistent with `V` of
  least norm (`eq_8_11_3`, `eq_8_11_3_min_norm`).

Corrections. Footnote 15 calls `(p_{τ−1}(s_{t+1}) − p_τ(s_t))/p_τ(s_t)` the gross return; it is
the net return, the gross return is `p_{τ−1}(s_{t+1})/p_τ(s_t)`. In §8.11 the yield is of a sure
claim to time `t + τ` consumption (printed `t + j`), and the stacked equation `V_t = D_t P_t` has
the last column `d_{i,t+T}` and the last price `p_T(s_t)` (printed `d_{i,t+τ}`, `p_I`).
-/

namespace LS.CompleteMarkets

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- LS, (8.10.3) and (8.10.6b), pp. 281–282: the `j`-step kernels are the powers of the one-step
kernel, `Q_{j+1}(s''|s) = Σ_{s'} Q₁(s'|s) Q_j(s''|s')`. -/
theorem eq_8_10_3 (Q : Matrix S S ℝ) (j : ℕ) (s s'' : S) :
    (Q ^ (j + 1)) s s'' = ∑ s', Q s s' * (Q ^ j) s' s'' := by
  rw [pow_succ', Matrix.mul_apply]

/-- LS, (8.10.2), p. 280: with the one-step kernel `Q(s'|s) = β d(s')/d(s) π(s'|s)` of (8.9.12)
(`d = u'(c̄)`), the `j`-step kernel is `Q_j(s''|s) = β^j d(s'')/d(s) π^j(s''|s)`. -/
theorem eq_8_10_2 {β : ℝ} {d : S → ℝ} (hd : ∀ s, d s ≠ 0) (π0 : Matrix S S ℝ) (j : ℕ)
    (s s'' : S) :
    ((Matrix.of fun s s' => β * d s' / d s * π0 s s') ^ j) s s'' =
      β ^ j * d s'' / d s * (π0 ^ j) s s'' := by
  induction j generalizing s with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, one_mul]
    split_ifs with h
    · subst h; rw [div_self (hd s), one_mul]
    · simp
  | succ j ih =>
    rw [eq_8_10_3, eq_8_10_3 π0]
    simp only [ih, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    have := hd s
    have := hd s'
    field_simp
    ring

omit [DecidableEq S] in
/-- LS, (8.10.4)–(8.10.5), pp. 281–282, with claims of horizons `j ≤ J`: substituting the wealth
(8.10.4b) `a(s') = z₁(s') + [p(s') + d(s')] N + Σ_{j≥2} Σ_{s''} Q_{j−1}(s''|s') z_j(s'')` into the
budget (8.10.4a) gives (8.10.5): the cost of the portfolio is
`(p − Σ Q₁ (p' + d')) N + Σ_{j≥2} Σ_{s''} (Q_j − Σ_{s'} Q_{j−1} Q₁) z_j + Σ_{s'} Q₁ a(s')`. -/
theorem eq_8_10_5 (J : ℕ) (Qk : ℕ → S → ℝ) (Qstep : ℕ → S → S → ℝ) (Q1 p' d' z1 : S → ℝ)
    (z : ℕ → S → ℝ) (p N : ℝ) (a : S → ℝ)
    (ha : ∀ s', a s' = z1 s' + (p' s' + d' s') * N +
      ∑ j ∈ Finset.range J, ∑ s'', Qstep j s' s'' * z j s'') :
    ∑ s', Q1 s' * z1 s' + ∑ j ∈ Finset.range J, ∑ s'', Qk j s'' * z j s'' + p * N =
      (p - ∑ s', Q1 s' * (p' s' + d' s')) * N +
        ∑ j ∈ Finset.range J, ∑ s'', (Qk j s'' - ∑ s', Qstep j s' s'' * Q1 s') * z j s'' +
        ∑ s', Q1 s' * a s' := by
  simp only [ha, mul_add, Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range J)]
  have : ∀ j ∈ Finset.range J, ∑ s', ∑ s'', Q1 s' * (Qstep j s' s'' * z j s'') =
      ∑ s'', ∑ s', Qstep j s' s'' * Q1 s' * z j s'' := by
    intro j _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_congr rfl this]
  have e : ∀ s', Q1 s' * ((p' s' + d' s') * N) = Q1 s' * (p' s' + d' s') * N := fun _ => by ring
  simp only [e]
  have e2 : ∑ x, Q1 x * (p' x + d' x) * N = (∑ x, Q1 x * p' x + ∑ x, Q1 x * d' x) * N := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e2]
  ring

omit [Fintype S] [DecidableEq S] in
/-- LS, (8.10.6), p. 282 ("If the two terms in braces are not zero, the consumer can attain
unbounded consumption … Therefore, so long as the utility function has no satiation point, in any
equilibrium, the terms in the braces must be zero"): if the consumption `w − k N` attainable by
holding `N` units of a redundant asset is bounded above over all positions `N`, the price
discrepancy `k` is zero. Applied to the stock it gives (8.10.6a),
`p(s) = Σ Q₁(s'|s)[p(s') + d(s')]`; applied to each `j`-step claim, (8.10.6b). -/
theorem eq_8_10_6 {w k : ℝ} (hb : BddAbove (Set.range fun N : ℝ => w - k * N)) : k = 0 := by
  obtain ⟨B, hB⟩ := hb
  by_contra hk
  have h := hB ⟨(w - B - 1) / k, rfl⟩
  simp only at h
  rw [mul_div_cancel₀ _ hk] at h
  linarith

/-- LS, §8.11, p. 283: the price at state `s` of a risk-free claim to one unit of consumption
`τ` periods ahead, `p_τ(s) = Σ_{s'} Q_τ(s'|s)`. -/
noncomputable def ls_riskfreePrice (Q : Matrix S S ℝ) (τ : ℕ) (s : S) : ℝ :=
  ∑ s', (Q ^ τ) s s'

/-- LS, §8.11 and (8.10.3): `p_{τ+1}(s) = Σ_{s'} Q(s'|s) p_τ(s')`, `p₀ = 1`. -/
theorem ls_riskfreePrice_succ (Q : Matrix S S ℝ) (τ : ℕ) (s : S) :
    ls_riskfreePrice Q (τ + 1) s = ∑ s', Q s s' * ls_riskfreePrice Q τ s' ∧
      ls_riskfreePrice Q 0 s = 1 := by
  refine ⟨?_, ?_⟩
  · unfold ls_riskfreePrice
    simp only [eq_8_10_3, Finset.mul_sum]
    exact Finset.sum_comm
  · simp [ls_riskfreePrice, Matrix.one_apply]

omit [Fintype S] [DecidableEq S] in
/-- LS, (8.11.1), p. 283: the yield `ρ_τ = −log p_τ / τ` is the scalar with
`p_τ = exp(−τ ρ_τ)`, for `p_τ > 0` and `τ ≥ 1`. -/
theorem eq_8_11_1 {p : ℝ} (hp : 0 < p) {τ : ℕ} (hτ : τ ≠ 0) (ρ : ℝ) :
    p = Real.exp (-(τ : ℝ) * ρ) ↔ ρ = -Real.log p / τ := by
  have hτ' : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ
  constructor
  · intro h
    rw [h, Real.log_exp]
    field_simp
  · intro h
    rw [h]
    have : -(τ : ℝ) * (-Real.log p / τ) = Real.log p := by field_simp
    rw [this, Real.exp_log hp]

/-- LS, footnote 15, p. 283, corrected: the gross one-period return on the risk-free claim to
time-`t + τ` consumption is `R = p_{τ−1}(s_{t+1})/p_τ(s_t)`, and it satisfies (8.7.8),
`Σ_{s'} Q(s'|s) R(s') = 1`. -/
theorem ls_fn15_gross (Q : Matrix S S ℝ) (τ : ℕ) (s : S) (hp : ls_riskfreePrice Q (τ + 1) s ≠ 0) :
    ∑ s', Q s s' * (ls_riskfreePrice Q τ s' / ls_riskfreePrice Q (τ + 1) s) = 1 := by
  have h := (ls_riskfreePrice_succ Q τ s).1
  have e : ∑ s', Q s s' * (ls_riskfreePrice Q τ s' / ls_riskfreePrice Q (τ + 1) s) =
      (∑ s', Q s s' * ls_riskfreePrice Q τ s') / ls_riskfreePrice Q (τ + 1) s := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, ← h, div_self hp]

/-- LS, footnote 15, p. 283: the printed return `(p_{τ−1}(s_{t+1}) − p_τ(s_t))/p_τ(s_t)` is the net
return: it is the gross return minus one, and `Σ_{s'} Q(s'|s) R(s') = 1 − p₁(s) ≠ 1` whenever
`p₁(s) ≠ 0`, so it does not satisfy (8.7.8). -/
theorem ls_fn15_printed (Q : Matrix S S ℝ) (τ : ℕ) (s : S)
    (hp : ls_riskfreePrice Q (τ + 1) s ≠ 0) :
    (∀ s', (ls_riskfreePrice Q τ s' - ls_riskfreePrice Q (τ + 1) s) /
        ls_riskfreePrice Q (τ + 1) s =
        ls_riskfreePrice Q τ s' / ls_riskfreePrice Q (τ + 1) s - 1) ∧
      ∑ s', Q s s' * ((ls_riskfreePrice Q τ s' - ls_riskfreePrice Q (τ + 1) s) /
        ls_riskfreePrice Q (τ + 1) s) = 1 - ls_riskfreePrice Q 1 s := by
  have hfix : ∀ s', (ls_riskfreePrice Q τ s' - ls_riskfreePrice Q (τ + 1) s) /
      ls_riskfreePrice Q (τ + 1) s =
      ls_riskfreePrice Q τ s' / ls_riskfreePrice Q (τ + 1) s - 1 := fun s' => by
    field_simp
  refine ⟨hfix, ?_⟩
  simp only [hfix, mul_sub, mul_one, Finset.sum_sub_distrib, ls_fn15_gross Q τ s hp]
  congr 1
  have := (ls_riskfreePrice_succ Q 0 s)
  rw [this.1]
  simp [(ls_riskfreePrice_succ Q 0 _).2]

omit [Fintype S] [DecidableEq S] in
/-- LS, §8.11.1, p. 284: with `I = T` bonds and `D_t` of full rank, `V_t = D_t P_t` gives
`P_t = D_t⁻¹ V_t`. -/
theorem ls_unbundle_square {T : Type*} [Fintype T] [DecidableEq T] {D : Matrix T T ℝ}
    (hD : IsUnit D.det) {P V : T → ℝ} (hV : V = D.mulVec P) : P = D⁻¹.mulVec V := by
  rw [hV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hD, Matrix.one_mulVec]

omit [Fintype S] [DecidableEq S] in
/-- LS, (8.11.2), p. 284: with more bonds than horizons and `D_t' D_t` invertible, the
least-squares formula `P̂_t = (D_t' D_t)⁻¹ D_t' V_t` recovers the prices when `V_t = D_t P_t`. -/
theorem eq_8_11_2 {I T : Type*} [Fintype I] [Fintype T] [DecidableEq T] {D : Matrix I T ℝ}
    (hD : IsUnit (D.transpose * D).det) {P : T → ℝ} {V : I → ℝ} (hV : V = D.mulVec P) :
    (D.transpose * D)⁻¹.mulVec (D.transpose.mulVec V) = P := by
  rw [hV, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hD, Matrix.one_mulVec]

omit [Fintype S] [DecidableEq S] in
/-- LS, (8.11.3), p. 284: with fewer bonds than horizons and `D_t D_t'` invertible, the formula
`P̂_t = D_t' (D_t D_t')⁻¹ V_t` gives prices consistent with the observed bond prices,
`D_t P̂_t = V_t`. -/
theorem eq_8_11_3 {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I] {D : Matrix I T ℝ}
    (hD : IsUnit (D * D.transpose).det) (V : I → ℝ) :
    D.mulVec (D.transpose.mulVec ((D * D.transpose)⁻¹.mulVec V)) = V := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hD,
    Matrix.one_mulVec]

omit [Fintype S] [DecidableEq S] in
/-- LS, (8.11.3), p. 284: among all price vectors consistent with the observed bond prices,
`D_t P = V_t`, the formula (8.11.3) has the least Euclidean norm. -/
theorem eq_8_11_3_min_norm {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I]
    {D : Matrix I T ℝ} (hD : IsUnit (D * D.transpose).det) {P : T → ℝ} {V : I → ℝ}
    (hV : D.mulVec P = V) :
    D.transpose.mulVec ((D * D.transpose)⁻¹.mulVec V) ⬝ᵥ
        D.transpose.mulVec ((D * D.transpose)⁻¹.mulVec V) ≤ P ⬝ᵥ P := by
  set w := (D * D.transpose)⁻¹.mulVec V
  set Ph := D.transpose.mulVec w
  have hPh : D.mulVec Ph = V := eq_8_11_3 hD V
  have horth : Ph ⬝ᵥ (P - Ph) = 0 := by
    have : D.mulVec (P - Ph) = 0 := by rw [Matrix.mulVec_sub, hV, hPh, sub_self]
    simp only [Ph]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, this,
      zero_dotProduct]
  have hexp : P ⬝ᵥ P = Ph ⬝ᵥ Ph + (P - Ph) ⬝ᵥ (P - Ph) := by
    have e : P = Ph + (P - Ph) := by abel
    conv_lhs => rw [e]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, horth, dotProduct_comm (P - Ph) Ph,
      horth]
    ring
  rw [hexp]
  have : 0 ≤ (P - Ph) ⬝ᵥ (P - Ph) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

end LS.CompleteMarkets
