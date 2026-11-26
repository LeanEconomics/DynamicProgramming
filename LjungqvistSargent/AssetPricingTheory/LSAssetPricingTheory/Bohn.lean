/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingTheory.Ricardian
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# No Ponzi schemes: Bohn's example

Ljungqvist and Sargent, §13.10.2, pp. 531–535 (with fns. 20–21 and Fig. 13.10.1).

Histories `h : List S` carry conditional probabilities `π(h, s)`; the conditional expectation
`Eₜ[F_{t+k}]` is `ric_PV π k F` (the present-value recursion with the probabilities in place of
prices). Consumption is `c = c̄ · y`, the state prices are (13.10.18),
`q̃(h, s) = βu'(c(s :: h))/u'(c(h)) π(h, s)`, and the government keeps the debt-income ratio
constant, `b(h) = R₁(h) b̄ y(h)`.

* (13.10.17) (`eq_13_10_17_identity`, `eq_13_10_17`): the value of the debt maturing `j + 1`
  periods ahead equals `b̄/(c̄u'(cₜ)) βʲEₜ[u'(c_{t+j})c_{t+j}]`, so the government's
  transversality condition follows from (13.10.16).
* Fn. 20 (`fn20_concave`, `fn20_counterexample`, `fn20_crra_identity`, `fn20_log`): the bound
  `u(c) ≥ u'(c)c` used to justify (13.10.16) needs `u(0) ≥ 0` (for concave `u`,
  `u(c) − u(0) ≥ u'(c)c`); it fails for the CRRA utility `(c^{1−γ} − 1)/(1 − γ)` with
  `γ ≥ 1` used right after. For that utility (13.10.16) holds anyway: `u'(c)c = (1 − γ)u(c) + 1`
  (`γ ≠ 1`) and `u'(c)c = 1` for `ln`.
* i.i.d. growth (`bohn_PV_iid`, `bohn_Rinv_pow`, `bohn_E_growth`): with i.i.d. growth
  `ỹ`, `R_j⁻¹ = (R₁⁻¹)ʲ` and `Eₜy_{t+j} = (Eỹ)ʲyₜ`.
* (13.10.19) (`eq_13_10_19_identity`, `eq_13_10_19`): `Eₜ[b_{t+j}/R_{j+1}] = b̄yₜ(Eỹ/R₁)ʲ`,
  which tends to `0`, `b̄yₜ` or `∞` as `R₁ >, =, < Eỹ`.
* (13.10.20) (`eq_13_10_20`, `eq_13_10_20_sign`): `Eₜ(τ_{t+j} − g_{t+j}) =
  [R₁ − E(ỹ)]b̄[E(ỹ)]^{j−1}yₜ`, with the sign of `R₁ − Eỹ`; `bohn_cov_sum_pos`: for `R₁ ≤ Eỹ` the
  covariance terms of (13.10.15) sum to at least `b_{t−1} − (τₜ − gₜ) = b̄yₜ > 0`.
* Fig. 13.10.1 (`fig_13_10_1_neutral`, `fig_13_10_1_certain`, `fig_13_10_1_below`): with two
  equally likely growth rates `1.01 ± σ` and `β = 0.98`, `R₁ = 1/β` at `γ = 0`, `R₁` rises with
  `γ` when `σ = 0`, and `R₁ < E(ỹ)` at `γ = 5`, `σ = 0.1`.
-/

namespace LS.AssetPricingTheory

open Filter Topology

variable {S : Type*} [Fintype S]

/-- Under probabilities, `Eₜ[1] = 1`. -/
theorem bohn_E_one {pr : List S → S → ℝ} (hpr : ∀ h, ∑ s, pr h s = 1) (k : ℕ) (h : List S) :
    ric_PV pr k (fun _ => 1) h = 1 := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih => simp [ric_PV, ih, hpr]

/-- `Eₜ[aF] = aEₜ[F]`. -/
theorem bohn_PV_smul (Q : List S → S → ℝ) (a : ℝ) (k : ℕ) (F : List S → ℝ) (h : List S) :
    ric_PV Q k (fun h => a * F h) h = a * ric_PV Q k F h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    simp only [ric_PV, ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring

/-- Pricing with the stochastic discount factor: with `Q(h, s) = βm(s :: h)/m(h) π(h, s)`
(`m = u'(c) > 0`), `PVₖF(h) = βᵏ/m(h) Eₜ[m F]`. -/
theorem bohn_PV_sdf {pr : List S → S → ℝ} {m : List S → ℝ} (hm : ∀ h, 0 < m h) (β : ℝ) (k : ℕ)
    (F : List S → ℝ) (h : List S) :
    ric_PV (fun h s => β * (m (s :: h) / m h) * pr h s) k F h =
      β ^ k / m h * ric_PV pr k (fun h => m h * F h) h := by
  induction k generalizing h with
  | zero =>
    simp only [ric_PV, pow_zero]
    field_simp [(hm h).ne']
  | succ k ih =>
    simp only [ric_PV, ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := (hm (s :: h)).ne'
    have := (hm h).ne'
    field_simp
    ring

/-- LS, (13.10.17)–(13.10.18), p. 532, the identity: with `Q` as in (13.10.18),
`R₁(h)⁻¹ = Σ_s Q(h, s)`, the debt policy `b(h) = R₁(h) b̄ y(h)` (`b(h)R₁(h)⁻¹ = b̄y(h)`) and
`c = c̄y` (`c̄ ≠ 0`), the value of the debt `b_{t+j}` maturing at `t + j + 1` is
`Σ q̃^t_{t+j+1} b_{t+j} = b̄/(c̄u'(cₜ)) βʲEₜ[u'(c_{t+j})c_{t+j}]`. -/
theorem eq_13_10_17_identity {pr : List S → S → ℝ} {m : List S → ℝ} (hm : ∀ h, 0 < m h)
    {β bbar cbar : ℝ} (hc : cbar ≠ 0) {y b : List S → ℝ}
    (hb : ∀ h, b h * ∑ s, β * (m (s :: h) / m h) * pr h s = bbar * y h) (j : ℕ) (h : List S) :
    ric_PV (fun h s => β * (m (s :: h) / m h) * pr h s) j
        (fun h' => ∑ s, β * (m (s :: h') / m h') * pr h' s * b h') h =
      bbar / (cbar * m h) * (β ^ j * ric_PV pr j (fun h' => m h' * (cbar * y h')) h) := by
  have e : (fun h' => ∑ s, β * (m (s :: h') / m h') * pr h' s * b h') =
      fun h' => (bbar / cbar) * (cbar * y h') := by
    funext h'
    rw [← Finset.sum_mul, mul_comm, hb h']
    field_simp
  rw [e, bohn_PV_sdf hm, show (fun h' => m h' * (bbar / cbar * (cbar * y h'))) =
    fun h' => bbar / cbar * (m h' * (cbar * y h')) from funext fun h' => by ring, bohn_PV_smul]
  field_simp

/-- LS, (13.10.17), p. 531: Bohn's debt policy satisfies the government's transversality
condition when (13.10.16) holds, `βʲEₜ[u'(c_{t+j})c_{t+j}] → 0`. -/
theorem eq_13_10_17 {pr : List S → S → ℝ} {m : List S → ℝ} (hm : ∀ h, 0 < m h)
    {β bbar cbar : ℝ} (hc : cbar ≠ 0) {y b : List S → ℝ}
    (hb : ∀ h, b h * ∑ s, β * (m (s :: h) / m h) * pr h s = bbar * y h) {h : List S}
    (h16 : Tendsto (fun j => β ^ j * ric_PV pr j (fun h' => m h' * (cbar * y h')) h) atTop
      (𝓝 0)) :
    Tendsto (fun j => ric_PV (fun h s => β * (m (s :: h) / m h) * pr h s) j
        (fun h' => ∑ s, β * (m (s :: h') / m h') * pr h' s * b h') h) atTop (𝓝 0) := by
  simp only [eq_13_10_17_identity hm hc hb]
  simpa using h16.const_mul (bbar / (cbar * m h))

/-- LS, fn. 20, p. 531, the corrected bound: for `u` concave on `[0, ∞)` with `u'(c)` at
`c > 0`, `u(c) − u(0) ≥ u'(c)c`; so `u(c) ≥ u'(c)c` needs `u(0) ≥ 0`. -/
theorem fn20_concave {u : ℝ → ℝ} (hu : ConcaveOn ℝ (Set.Ici 0) u) {c du : ℝ} (hc : 0 < c)
    (hd : HasDerivAt u du c) : du * c ≤ u c - u 0 := by
  have := hu.le_slope_of_hasDerivAt (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hc.le) hc hd
  rw [slope_def_field, sub_zero, le_div_iff₀ hc] at this
  exact this

/-- LS, fn. 20, p. 531, as printed, fails for the utilities used next: with `u = ln` and with
the CRRA `u(c) = (c^{1−γ} − 1)/(1 − γ)` at `γ = 2` (i.e. `1 − 1/c`), `u(1) = 0 < 1 = u'(1)·1`,
so the termwise inequality `u(c) ≥ u'(c)c` behind (13.10.16) is false. -/
theorem fn20_counterexample :
    Real.log 1 < (1 / 1) * 1 ∧ ((1 : ℝ) ^ (1 - (2 : ℝ)) - 1) / (1 - 2) < (1 : ℝ) ^ (-(2 : ℝ)) * 1 :=
  by norm_num

/-- LS, fn. 20, p. 531: for the CRRA utility `u(c) = (c^{1−γ} − 1)/(1 − γ)`, `γ ≠ 1`, the
identity `u'(c)c = c^{−γ}c = (1 − γ)u(c) + 1` holds, so (13.10.16) follows from
`βʲEu(c_{t+j}) → 0` (bounded utility) and `βʲ → 0`. -/
theorem fn20_crra_identity {γ c : ℝ} (hγ : γ ≠ 1) (hc : 0 < c) :
    c ^ (-γ) * c = (1 - γ) * ((c ^ (1 - γ) - 1) / (1 - γ)) + 1 := by
  have h1 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  rw [mul_div_assoc', mul_div_cancel_left₀ _ h1, sub_add_cancel, sub_eq_add_neg,
    Real.rpow_add hc, Real.rpow_one, mul_comm]

/-- LS, (13.10.16) for CRRA via `fn20_crra_identity`: if `βʲEₜ[u(c_{t+j})] → 0`, `0 ≤ β < 1`
and `π` are probabilities, then `βʲEₜ[u'(c_{t+j})c_{t+j}] → 0`. -/
theorem fn20_crra {pr : List S → S → ℝ} (hpr : ∀ h, ∑ s, pr h s = 1) {β γ : ℝ} (hγ : γ ≠ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {c : List S → ℝ} (hc : ∀ h, 0 < c h) {h : List S}
    (hU : Tendsto (fun j => β ^ j * ric_PV pr j (fun h => (c h ^ (1 - γ) - 1) / (1 - γ)) h)
      atTop (𝓝 0)) :
    Tendsto (fun j => β ^ j * ric_PV pr j (fun h => c h ^ (-γ) * c h) h) atTop (𝓝 0) := by
  have e : ∀ j, β ^ j * ric_PV pr j (fun h => c h ^ (-γ) * c h) h =
      (1 - γ) * (β ^ j * ric_PV pr j (fun h => (c h ^ (1 - γ) - 1) / (1 - γ)) h) + β ^ j :=
    fun j => by
      have : (fun h => c h ^ (-γ) * c h) =
          fun h => (1 - γ) * ((c h ^ (1 - γ) - 1) / (1 - γ)) + 1 :=
        funext fun h => fn20_crra_identity hγ (hc h)
      rw [this, ric_PV_add, bohn_PV_smul, bohn_E_one hpr]
      ring
  simp only [e]
  simpa using (hU.const_mul (1 - γ)).add (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1)

/-- LS, (13.10.16) for `u = ln`: `u'(c)c = 1`, so `βʲEₜ[u'(c)c] = βʲ → 0`. -/
theorem fn20_log {pr : List S → S → ℝ} (hpr : ∀ h, ∑ s, pr h s = 1) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {c : List S → ℝ} (hc : ∀ h, 0 < c h) (h : List S) :
    Tendsto (fun j => β ^ j * ric_PV pr j (fun h => 1 / c h * c h) h) atTop (𝓝 0) := by
  have : (fun h => 1 / c h * c h) = fun _ => (1 : ℝ) :=
    funext fun h => one_div_mul_cancel (hc h).ne'
  simp only [this, bohn_E_one hpr, mul_one]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1

/-- With i.i.d. one-period prices `Q(h, s) = q(s)`, `PVⱼ1 = (Σ_s q(s))ʲ`. -/
theorem bohn_PV_iid (q : S → ℝ) (j : ℕ) (h : List S) :
    ric_PV (fun _ s => q s) j (fun _ => 1) h = (∑ s, q s) ^ j := by
  induction j generalizing h with
  | zero => rfl
  | succ j ih => simp [ric_PV, ih, ← Finset.sum_mul, pow_succ, mul_comm]

/-- LS, p. 532: with CRRA utility and i.i.d. growth `ỹ` (probabilities `ψ`),
`R_j⁻¹ = Eₜβʲ∏ỹ_{t+i}^{−γ} = (Eβỹ^{−γ})ʲ = R₁^{−j}`: the term structure is flat. -/
theorem bohn_Rinv_pow {ψ g : S → ℝ} {β γ : ℝ} (j : ℕ) (h : List S) :
    ric_PV (fun _ s => β * g s ^ (-γ) * ψ s) j (fun _ => 1) h =
      (∑ s, β * g s ^ (-γ) * ψ s) ^ j :=
  bohn_PV_iid _ j h

/-- LS, p. 533: with i.i.d. growth, `y(s :: h) = g(s)y(h)`, `Eₜy_{t+j} = (Eỹ)ʲyₜ`. -/
theorem bohn_E_growth {ψ g : S → ℝ} {y : List S → ℝ} (hy : ∀ h s, y (s :: h) = g s * y h)
    (j : ℕ) (h : List S) :
    ric_PV (fun _ s => ψ s) j y h = (∑ s, ψ s * g s) ^ j * y h := by
  induction j generalizing h with
  | zero => simp [ric_PV]
  | succ j ih =>
    simp only [ric_PV, ih, hy]
    set E := ∑ s, ψ s * g s
    have : ∀ s, ψ s * (E ^ j * (g s * y h)) = E ^ j * y h * (ψ s * g s) := fun s => by ring
    simp only [this, ← Finset.mul_sum]
    ring

/-- LS, (13.10.19), p. 533, the identity: with `b_{t+j} = R₁b̄y_{t+j}`, `R_{j+1} = R₁^{j+1}`
and `Eₜy_{t+j} = (Eỹ)ʲyₜ`, `Eₜ[b_{t+j}/R_{j+1}] = b̄yₜ(Eỹ/R₁)ʲ`. -/
theorem eq_13_10_19_identity {ψ g : S → ℝ} {y : List S → ℝ}
    (hy : ∀ h s, y (s :: h) = g s * y h) {R1 bbar : ℝ} (hR : 0 < R1) (j : ℕ) (h : List S) :
    ric_PV (fun _ s => ψ s) j (fun h => R1 * bbar * y h) h / R1 ^ (j + 1) =
      bbar * y h * ((∑ s, ψ s * g s) / R1) ^ j := by
  rw [bohn_PV_smul, bohn_E_growth hy, div_pow, pow_succ]
  field_simp

/-- LS, (13.10.19), p. 533: the discounted expected debt `b̄yₜ(Eỹ/R₁)ʲ` tends to `0` if
`R₁ > E(ỹ)`, to `b̄yₜ` if `R₁ = E(ỹ)`, and to `∞` if `R₁ < E(ỹ)` (for `b̄yₜ > 0`). -/
theorem eq_13_10_19 {R1 Eg K : ℝ} (hR : 0 < R1) (hE : 0 ≤ Eg) (hK : 0 < K) :
    (Eg < R1 → Tendsto (fun j : ℕ => K * (Eg / R1) ^ j) atTop (𝓝 0)) ∧
      (Eg = R1 → Tendsto (fun j : ℕ => K * (Eg / R1) ^ j) atTop (𝓝 K)) ∧
      (R1 < Eg → Tendsto (fun j : ℕ => K * (Eg / R1) ^ j) atTop atTop) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 : Eg / R1 < 1 := (div_lt_one hR).2 h
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hE hR.le) h1).const_mul K
  · rw [h, div_self hR.ne']
    simp
  · have h1 : 1 < Eg / R1 := (one_lt_div hR).2 h
    exact (tendsto_pow_atTop_atTop_of_one_lt h1).const_mul_atTop hK

/-- LS, (13.10.20), p. 534, first equality: by the budget (13.10.6), with `b = R₁b̄y`, the
surplus at the successor `s` of `h` is `b(h) − b(s :: h)/R₁ = (R₁ − ỹ(s))b̄y(h)`. -/
theorem eq_13_10_20_budget {R1 bbar yh gs : ℝ} (hR : R1 ≠ 0) :
    R1 * bbar * yh - R1 * bbar * (gs * yh) / R1 = (R1 - gs) * bbar * yh := by
  field_simp

/-- LS, (13.10.20), p. 534: if the surplus at `s :: h` is `(R₁ − ỹ(s))b̄y(h)` and growth is
i.i.d., then `E_t(τ_{t+j+1} − g_{t+j+1}) = [R₁ − E(ỹ)]b̄[E(ỹ)]ʲyₜ`. -/
theorem eq_13_10_20 {ψ g : S → ℝ} (hψ : ∑ s, ψ s = 1) {y F : List S → ℝ}
    (hy : ∀ h s, y (s :: h) = g s * y h) {R1 bbar : ℝ}
    (hF : ∀ h s, F (s :: h) = (R1 - g s) * bbar * y h) (j : ℕ) (h : List S) :
    ric_PV (fun _ s => ψ s) (j + 1) F h = (R1 - ∑ s, ψ s * g s) * bbar *
      ((∑ s, ψ s * g s) ^ j * y h) := by
  rw [ric_PV_succ]
  have e : ric_PV (fun _ s => ψ s) 1 F = fun h' => (R1 - ∑ s, ψ s * g s) * bbar * y h' := by
    funext h'
    simp only [ric_PV, hF]
    have : ∀ s, ψ s * ((R1 - g s) * bbar * y h') = bbar * y h' * (R1 * ψ s - ψ s * g s) :=
      fun s => by ring
    simp only [this, ← Finset.mul_sum, Finset.sum_sub_distrib, hψ]
    ring
  rw [e, show (fun h' => (R1 - ∑ s, ψ s * g s) * bbar * y h') =
    fun h' => ((R1 - ∑ s, ψ s * g s) * bbar) * y h' from rfl, bohn_PV_smul, bohn_E_growth hy]

/-- LS, (13.10.20), p. 534: the expected surplus `[R₁ − E(ỹ)]b̄[E(ỹ)]^{j}yₜ` is positive, zero or
negative as `R₁ >, =, < E(ỹ)` (for `b̄ > 0`, `Eỹ > 0`, `yₜ > 0`). -/
theorem eq_13_10_20_sign {R1 Eg bbar y : ℝ} (j : ℕ) (hb : 0 < bbar) (hE : 0 < Eg) (hy : 0 < y) :
    (Eg < R1 → 0 < (R1 - Eg) * bbar * (Eg ^ j * y)) ∧
      (Eg = R1 → (R1 - Eg) * bbar * (Eg ^ j * y) = 0) ∧
      (R1 < Eg → (R1 - Eg) * bbar * (Eg ^ j * y) < 0) := by
  have hp : 0 < bbar * (Eg ^ j * y) := mul_pos hb (mul_pos (pow_pos hE j) hy)
  refine ⟨fun h => ?_, fun h => by rw [h, sub_self, zero_mul, zero_mul], fun h => ?_⟩
  · rw [mul_assoc]
    exact mul_pos (by linarith) hp
  · rw [mul_assoc]
    exact mul_neg_of_neg_of_pos (by linarith) hp

/-- LS, p. 534: in (13.10.15), `b_{t−1} − (τₜ − gₜ) = Σ_j (Aⱼ + Cⱼ)` with `Aⱼ = Rⱼ⁻¹Eₜ(τ − g)`
and `Cⱼ` the covariance terms. If every `Aⱼ ≤ 0` (as for `R₁ ≤ E(ỹ)` by (13.10.20)) and the
covariance terms sum to `T_C`, then `T_C ≥ b_{t−1} − (τₜ − gₜ)`; here
`b_{t−1} − (τₜ − gₜ) = R₁b̄y_{t−1} − (R₁ − ỹₜ)b̄y_{t−1} = b̄yₜ > 0`. -/
theorem bohn_cov_sum_pos {A C : ℕ → ℝ} {B TC : ℝ}
    (hsum : Tendsto (fun k => ∑ j ∈ Finset.range k, (A j + C j)) atTop (𝓝 B))
    (hA : ∀ j, A j ≤ 0) (hC : Tendsto (fun k => ∑ j ∈ Finset.range k, C j) atTop (𝓝 TC)) :
    B ≤ TC := by
  refine le_of_tendsto_of_tendsto' hsum hC fun k => ?_
  rw [Finset.sum_add_distrib]
  linarith [Finset.sum_nonpos fun j (_ : j ∈ Finset.range k) => hA j]

/-- LS, p. 534: `b_{t−1} − (τₜ − gₜ) = b̄yₜ` under Bohn's policy (`yₜ = ỹₜy_{t−1}`). -/
theorem bohn_initial {R1 bbar ytm1 gt : ℝ} :
    R1 * bbar * ytm1 - (R1 - gt) * bbar * ytm1 = bbar * (gt * ytm1) := by ring

/-- LS, Fig. 13.10.1, p. 534: the risk-free rate `R₁ = [βE ỹ^{−γ}]⁻¹` with two equally likely
growth rates `1 + μ ± σ`. -/
noncomputable def fig_R1 (β μ σ γ : ℝ) : ℝ :=
  (β * ((1 / 2) * (1 + μ - σ) ^ (-γ) + (1 / 2) * (1 + μ + σ) ^ (-γ)))⁻¹

/-- LS, p. 533: for `γ = 0` (risk neutrality) `R₁ = β⁻¹` regardless of the uncertainty. -/
theorem fig_13_10_1_neutral (β μ σ : ℝ) : fig_R1 β μ σ 0 = β⁻¹ := by
  simp only [fig_R1, neg_zero, Real.rpow_zero]
  norm_num

/-- LS, p. 533: with no uncertainty (`σ = 0`) and growth `μ > 0`, `R₁ = (1 + μ)^γ/β` rises
strictly with `γ`. -/
theorem fig_13_10_1_certain {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) :
    StrictMono fun γ => fig_R1 β μ 0 γ := by
  have e : ∀ γ, fig_R1 β μ 0 γ = (1 + μ) ^ γ / β := fun γ => by
    simp only [fig_R1, sub_zero, add_zero]
    rw [Real.rpow_neg (by linarith)]
    have : (0 : ℝ) < (1 + μ) ^ γ := Real.rpow_pos_of_pos (by linarith) _
    field_simp
    ring
  intro γ γ' hγ
  simp only [e]
  exact div_lt_div_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt (by linarith) hγ) hβ

/-- LS, p. 533 and Fig. 13.10.1: at `β = 0.98`, `E(ỹ) = 1.01`, the risk-free rate falls below
the expected growth rate when risk aversion and the dispersion of growth are large:
`R₁ < 1.01` at `γ = 5`, `σ = 0.1`. -/
theorem fig_13_10_1_below : fig_R1 (98 / 100) (1 / 100) (1 / 10) 5 < 1 + 1 / 100 := by
  unfold fig_R1
  rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
    show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  norm_num

end LS.AssetPricingTheory
