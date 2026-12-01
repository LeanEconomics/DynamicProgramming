/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISBalancedGrowth.SolowSign

/-!
# §3.4: endogenous capital with Ramsey consumers, (3.38)–(3.41)

Pissarides, pp. 81–82. A representative household with isoelastic utility
`(C^{1−γ} − γ)/(1 − γ)` and time preference `ρ` (written `rho`) chooses `Ċ/C = (r − ρ)/γ`
(3.38).

* `eq_3_38_39`: on a balanced path `Ċ = gC`, (3.38) gives `r = γg + ρ` (3.39), uniquely;
  `ramsey_dr_dg`: `∂r/∂g = γ`.
* `eq_3_40`: `f′(k) = γg + ρ + δ` has a unique solution `k > 0` (Solow1956), and `k` falls with
  `g` for `γ > 0`.
* `ramsey_existsUnique`: (3.30) then has a unique `θ > 0`.
* `ramsey_gamma_ge_one`: "a sufficient condition for a negative effect of growth on
  unemployment is `γ ≥ 1`", proved globally (`θ` falls with `g`).
* `eq_3_41`: differentiating (3.30) given (3.40) gives the corrected (3.41),
  `∂θ/∂g = −[(1 − β)kγ + (γ − 1)c/q(θ)]/[βc/(1 − ζ) + (r + λ − g)cη/(θq(θ))]`;
  `ramsey_instance` (satisfiable hypotheses, `f(k) = k − k²/2`, `q(θ) = 1/θ`) and
  `eq_3_41_printed_false`: the printed (3.41), with `(γ − 1)/q(θ)` and `ζβc/(1 − ζ)`, gives
  `−365/2816` where the derivative is `−435/7744`.
* `ramsey_gamma_threshold`: `∂θ/∂g < 0` iff `γ > γ* = (c/q)/((1 − β)k + c/q)`, and
  `0 < γ* < 1`: "even values of `γ` below 1 imply a negative effect", and "small values of `γ`
  ... can give a positive capitalization effect".
-/

namespace Pissarides.BalancedGrowth

open Filter Topology Pissarides.LaborMarket Solow1956.Neoclassical

/-- Pissarides, (3.38)–(3.39), p. 81: "In the steady state, with output per head growing at the
exogenous rate `g`, consumption also has to grow at rate `g`": if `C > 0`, `Ċ = gC` and
`Ċ/C = (r − ρ)/γ` (3.38) with `γ > 0`, then `r = γg + ρ` (3.39). -/
theorem eq_3_38_39 {C Cd g r rho γ : ℝ} (hC : 0 < C) (hγ : 0 < γ) (hg : Cd = g * C)
    (h338 : Cd / C = (r - rho) / γ) : r = γ * g + rho := by
  rw [hg, mul_div_assoc, div_self hC.ne', mul_one, eq_div_iff hγ.ne'] at h338
  linarith

/-- Pissarides, p. 81: "from (3.39) we immediately get `∂r/∂g = γ`". -/
theorem ramsey_dr_dg (γ rho g : ℝ) : HasDerivAt (fun x => γ * x + rho) γ g := by
  simpa using ((hasDerivAt_id g).const_mul γ).add_const rho

/-- Pissarides, (3.40), p. 81: "(3.25) then gives the steady-state capital stock
`f′(k) = γg + ρ + δ`": for a neoclassical `f` and `γg + ρ + δ > 0` there is exactly one `k > 0`;
and for `γ > 0` a higher `g` gives a lower `k` (Ch. 1, `eq_1_29`). -/
theorem eq_3_40 {f : ℝ → ℝ} (h : Technology f) {γ rho δ g : ℝ} (hpos : 0 < γ * g + rho + δ) :
    (∃! k : ℝ, 0 < k ∧ deriv f k = γ * g + rho + δ) ∧
      ∀ {g₁ g₂ k₁ k₂ : ℝ}, 0 < γ → g₁ < g₂ → 0 < k₁ → 0 < k₂ →
        deriv f k₁ = γ * g₁ + rho + δ → deriv f k₂ = γ * g₂ + rho + δ → k₂ < k₁ := by
  refine ⟨existsUnique_marginal_root h hpos, ?_⟩
  intro g₁ g₂ k₁ k₂ hγ hg hk₁ hk₂ h₁ h₂
  have h₁' : deriv f k₁ = (γ * g₁ + rho) + δ := h₁
  have h₂' : deriv f k₂ = (γ * g₂ + rho) + δ := h₂
  exact (eq_1_29 h.marginal_strictAnti hk₁ hk₂ h₁' h₂').2 (by nlinarith)

/-- Pissarides, p. 81: "As before, (3.30) gives `θ`": with `r = γg + ρ`, `r + λ − g > 0` and
the hypotheses of `capitalization_existsUnique`, exactly one `θ > 0` solves (3.30). -/
theorem ramsey_existsUnique {q : ℝ → ℝ} {γ rho lam g β ζ c y : ℝ}
    (hρ : 0 < γ * g + rho + lam - g) (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hζ1 : ζ < 1)
    (hy : 0 < y) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃! θ : ℝ, 0 < θ ∧ income_jc q (γ * g + rho + lam - g) β ζ c y θ = 0 :=
  capitalization_existsUnique hρ hβ hβ1 hc hζ1 hy hq hanti hcont hinada

/-- Pissarides, p. 81: "from the job creation condition (3.30), it follows that a sufficient
condition for a negative effect of growth on unemployment is `γ ≥ 1`": for a neoclassical `f`,
if `(kᵢ, θᵢ)` solve (3.40) and (3.30) at `g₁ < g₂` (with `γ ≥ 1`), then `θ₂ < θ₁` and
unemployment is higher at `g₂`. -/
theorem ramsey_gamma_ge_one {f q : ℝ → ℝ} (h : Technology f)
    {γ rho δ lam β ζ c g₁ g₂ k₁ k₂ θ₁ θ₂ : ℝ} (hγ : 1 ≤ γ) (hg : g₁ < g₂) (hlam : 0 < lam)
    (hβ : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hζ1 : ζ < 1) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hρ₂ : 0 < γ * g₂ + rho + lam - g₂)
    (h₁ : deriv f k₁ = γ * g₁ + rho + δ) (h₂ : deriv f k₂ = γ * g₂ + rho + δ)
    (hJC₁ : income_jc q (γ * g₁ + rho + lam - g₁) β ζ c (f k₁ - k₁ * deriv f k₁) θ₁ = 0)
    (hJC₂ : income_jc q (γ * g₂ + rho + lam - g₂) β ζ c (f k₂ - k₂ * deriv f k₂) θ₂ = 0) :
    θ₂ < θ₁ ∧ matching_ssUnemp q lam θ₁ < matching_ssUnemp q lam θ₂ := by
  have hkk : k₂ < k₁ := (eq_3_40 (g := g₁) h (rho := rho) (δ := δ)
    (by rw [← h₁]; exact h.marginal_positive k₁ hk₁)).2 (by linarith) hg hk₁ hk₂ h₁ h₂
  have hy : f k₂ - k₂ * deriv f k₂ < f k₁ - k₁ * deriv f k₁ := solow_mpl_strictMono h hk₂ hk₁ hkk
  have hlt : θ₂ < θ₁ := by
    by_contra hc'
    have hle : θ₁ ≤ θ₂ := not_lt.mp hc'
    have h3 : income_jc q (γ * g₂ + rho + lam - g₂) β ζ c (f k₂ - k₂ * deriv f k₂) θ₂ ≤
        income_jc q (γ * g₂ + rho + lam - g₂) β ζ c (f k₂ - k₂ * deriv f k₂) θ₁ :=
      (income_jc_strictAnti hρ₂ hβ hc hζ1 hq hanti).antitoneOn hθ₁ hθ₂ hle
    have h4 : income_jc q (γ * g₂ + rho + lam - g₂) β ζ c (f k₂ - k₂ * deriv f k₂) θ₁ <
        income_jc q (γ * g₁ + rho + lam - g₁) β ζ c (f k₁ - k₁ * deriv f k₁) θ₁ := by
      simp only [income_jc]
      have hm := mul_nonneg (mul_nonneg (sub_nonneg.2 hγ) (sub_nonneg.2 hg.le)) hc.le
      have : (γ * g₁ + rho + lam - g₁) * c / q θ₁ ≤ (γ * g₂ + rho + lam - g₂) * c / q θ₁ :=
        div_le_div_of_nonneg_right (by nlinarith [hm]) (hq θ₁ hθ₁).le
      have h1β : 0 < 1 - β := by linarith
      nlinarith
    linarith
  exact ⟨hlt, statics_u_anti hlam hq hmono hθ₂ hlt⟩

/-- Pissarides, (3.41), p. 81, corrected: let `k(g)`, `θ(g)` be differentiable at `g` and solve
(3.40), `f′(k) = γg + ρ + δ`, and (3.30) with `r = γg + ρ` for all growth rates near `g`, with
`f′` differentiable at `k(g)` (second derivative `f″`), `q` differentiable at `θ(g)`,
`q(θ), θ ≠ 0` and `η = −θq′/q`. Then `f″k′ = γ` and
`θ′[βc/(1 − ζ) + (r + λ − g)cη/(θq(θ))] = −[(1 − β)kγ + (γ − 1)c/q(θ)]`. -/
theorem eq_3_41 {f fd q k θ : ℝ → ℝ} {γ rho δ lam β ζ c g k' θ' f2 q' η : ℝ}
    (hk : HasDerivAt k k' g) (hθ : HasDerivAt θ θ' g) (hf : HasDerivAt f (fd (k g)) (k g))
    (hfd : HasDerivAt fd f2 (k g)) (hq : HasDerivAt q q' (θ g)) (hq0 : q (θ g) ≠ 0)
    (hθ0 : θ g ≠ 0) (hη : η = -(θ g) * q' / q (θ g))
    (h340 : ∀ᶠ x in 𝓝 g, fd (k x) = γ * x + rho + δ)
    (h330 : ∀ᶠ x in 𝓝 g,
      income_jc q (γ * x + rho + lam - x) β ζ c (f (k x) - k x * fd (k x)) (θ x) = 0) :
    f2 * k' = γ ∧
      θ' * (β * c / (1 - ζ) + (γ * g + rho + lam - g) * c * η / (θ g * q (θ g))) =
        -((1 - β) * k g * γ + (γ - 1) * c / q (θ g)) := by
  have hfdk : HasDerivAt (fun x => fd (k x)) (f2 * k') g := hfd.comp g hk
  have hγ : f2 * k' = γ := by
    have h1 : HasDerivAt (fun x => fd (k x)) γ g := by
      have := ((hasDerivAt_id g).const_mul γ).add_const (rho + δ)
      refine (this.congr_deriv (by simp)).congr_of_eventuallyEq ?_
      exact h340.mono fun x hx => by simp only [id]; rw [hx]; ring
    exact hfdk.unique h1
  refine ⟨hγ, ?_⟩
  have hy : HasDerivAt (fun x => f (k x) - k x * fd (k x))
      (fd (k g) * k' - (k' * fd (k g) + k g * (f2 * k'))) g :=
    (hf.comp g hk).sub (hk.mul hfdk)
  have hqθ : HasDerivAt (fun x => q (θ x)) (q' * θ') g := hq.comp g hθ
  have hinv : HasDerivAt (fun x => (q (θ x))⁻¹) (-(q' * θ') / q (θ g) ^ 2) g := hqθ.inv hq0
  have hρ : HasDerivAt (fun x => (γ * x + rho + lam - x) * c) ((γ * 1 - 1) * c) g :=
    (((((hasDerivAt_id g).const_mul γ).add_const rho).add_const lam).sub
      (hasDerivAt_id g)).mul_const c
  have hD : HasDerivAt (fun x => (1 - β) * (f (k x) - k x * fd (k x)) - β * c * θ x / (1 - ζ) -
        (γ * x + rho + lam - x) * c * (q (θ x))⁻¹)
      ((1 - β) * (fd (k g) * k' - (k' * fd (k g) + k g * (f2 * k'))) - β * c * θ' / (1 - ζ) -
        ((γ * 1 - 1) * c * (q (θ g))⁻¹ +
          (γ * g + rho + lam - g) * c * (-(q' * θ') / q (θ g) ^ 2))) g :=
    ((hy.const_mul (1 - β)).sub ((hθ.const_mul (β * c)).div_const (1 - ζ))).sub (hρ.mul hinv)
  have h0 : HasDerivAt (fun x => (1 - β) * (f (k x) - k x * fd (k x)) - β * c * θ x / (1 - ζ) -
      (γ * x + rho + lam - x) * c * (q (θ x))⁻¹) 0 g :=
    (hasDerivAt_const g (0 : ℝ)).congr_of_eventuallyEq
      (h330.mono fun x hx => by rw [← hx, income_jc]; ring)
  have key := hD.unique h0
  rw [hγ] at key
  have hη' : (γ * g + rho + lam - g) * c * η / (θ g * q (θ g)) =
      -((γ * g + rho + lam - g) * c * q' / q (θ g) ^ 2) := by
    rw [hη]
    field_simp
  rw [hη']
  linear_combination (-1 : ℝ) * key

/-- Pissarides, (3.41), p. 81 (the hypotheses of `eq_3_41` are satisfiable): with
`f(k) = k − k²/2` (`f′ = 1 − k`, `f″ = −1`), `q(θ) = 1/θ` (so `η = 1`), `γ = 1/2`,
`ρ = 1/20`, `δ = 1/5`, `λ = 1/20`, `β = ζ = 1/2`, `c = 2`, the path `k(g) = 3/4 − g/2`,
`θ(g) = k(g)²/(8(11/10 − g/2))` solves (3.40) and (3.30) near `g = 0`. -/
theorem ramsey_instance :
    let k : ℝ → ℝ := fun g => 3 / 4 - g / 2
    let θ : ℝ → ℝ := fun g => (3 / 4 - g / 2) ^ 2 / (8 * (11 / 10 - g / 2))
    let f : ℝ → ℝ := fun x => x - x * x / 2
    let fd : ℝ → ℝ := fun x => 1 - x
    let q : ℝ → ℝ := fun x => x⁻¹
    HasDerivAt k (-1 / 2) 0 ∧ DifferentiableAt ℝ θ 0 ∧ HasDerivAt f (fd (k 0)) (k 0) ∧
      HasDerivAt fd (-1) (k 0) ∧ HasDerivAt q (-(θ 0 ^ 2)⁻¹) (θ 0) ∧ q (θ 0) ≠ 0 ∧
      θ 0 ≠ 0 ∧ (1 : ℝ) = -(θ 0) * (-(θ 0 ^ 2)⁻¹) / q (θ 0) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), fd (k x) = 1 / 2 * x + 1 / 20 + 1 / 5) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), income_jc q (1 / 2 * x + 1 / 20 + 1 / 20 - x) (1 / 2) (1 / 2) 2
        (f (k x) - k x * fd (k x)) (θ x) = 0) := by
  intro k θ f fd q
  have hθ0 : θ 0 = 45 / 704 := by simp only [θ]; norm_num
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), x < 1 := gt_mem_nhds (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [k]
    exact (((hasDerivAt_id (0 : ℝ)).div_const 2).const_sub (3 / 4 : ℝ)).congr_deriv (by norm_num)
  · simp only [θ]; fun_prop (disch := norm_num)
  · simp only [f, fd]
    exact ((hasDerivAt_id' (k 0)).sub (((hasDerivAt_id' (k 0)).mul
      (hasDerivAt_id' (k 0))).div_const 2)).congr_deriv (by ring)
  · simp only [fd]
    simpa using (hasDerivAt_id (k 0)).const_sub (1 : ℝ)
  · simp only [q]
    rw [hθ0]
    exact hasDerivAt_inv (by norm_num)
  · simp only [q]; rw [hθ0]; norm_num
  · rw [hθ0]; norm_num
  · simp only [q]; rw [hθ0]; norm_num
  · exact Eventually.of_forall fun x => by simp only [fd, k]; ring
  · filter_upwards [hev] with x hx
    have h3 : (8 * (11 / 10 - x / 2) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < 8 * (11 / 10 - x / 2) := by linarith
      exact this.ne'
    have hθD : θ x * (8 * (11 / 10 - x / 2)) = (3 / 4 - x / 2) ^ 2 := div_mul_cancel₀ _ h3
    simp only [income_jc, q, f, fd, k, div_inv_eq_mul]
    linear_combination (-1 / 4 : ℝ) * hθD

/-- Pissarides, (3.41), p. 81, as printed,
`∂θ/∂g = −[(1 − β)kγ + (γ − 1)/q(θ)]/[ζβc/(1 − ζ) + (r + λ − g)cη/(θq(θ))]`, is false: on the
path of `ramsey_instance` the derivative at `g = 0` is `−435/7744` (as the corrected `eq_3_41`
gives), while the printed formula gives `−365/2816`. -/
theorem eq_3_41_printed_false :
    let k : ℝ → ℝ := fun g => 3 / 4 - g / 2
    let θ : ℝ → ℝ := fun g => (3 / 4 - g / 2) ^ 2 / (8 * (11 / 10 - g / 2))
    let q : ℝ → ℝ := fun x => x⁻¹
    ∃ θ' : ℝ, HasDerivAt θ θ' 0 ∧ θ' = -435 / 7744 ∧
      -((1 - 1 / 2) * k 0 * (1 / 2) + (1 / 2 - 1) / q (θ 0)) /
        (1 / 2 * (1 / 2) * 2 / (1 - 1 / 2) +
          (1 / 2 * 0 + 1 / 20 + 1 / 20 - 0) * 2 * 1 / (θ 0 * q (θ 0))) = -365 / 2816 ∧
      θ' ≠ -365 / 2816 := by
  intro k θ q
  obtain ⟨hk, hθd, hf, hfd, hq, hq0, hθ0, hη, h340, h330⟩ := ramsey_instance
  have h41 := (eq_3_41 (γ := 1 / 2) (rho := 1 / 20) (δ := 1 / 5) (lam := 1 / 20) (β := 1 / 2)
    (ζ := 1 / 2) (c := 2) (g := 0) (k' := -1 / 2) hk hθd.hasDerivAt hf hfd hq hq0 hθ0 hη
    h340 h330).2
  have hd : deriv θ 0 = -435 / 7744 := by
    simp only [θ] at h41 ⊢
    norm_num at h41 ⊢
    linarith
  refine ⟨deriv θ 0, hθd.hasDerivAt, hd, ?_, by rw [hd]; norm_num⟩
  simp only [k, θ, q]
  norm_num

/-- Pissarides, p. 82: "It is clear from (3.41) that even values of `γ` below 1 imply a negative
effect of growth on job creation ... Small values of `γ`, however, can give a positive
capitalization effect": if `θ′·Den = −[(1 − β)kγ + (γ − 1)X]` with `Den > 0`, `k, X > 0`
(`X = c/q(θ)`) and `β < 1`, then with `γ* = X/((1 − β)k + X) ∈ (0, 1)`, `θ′ < 0` iff `γ > γ*`
and `θ′ > 0` iff `γ < γ*`. -/
theorem ramsey_gamma_threshold {θ' Den k X β γ : ℝ} (hDen : 0 < Den) (hk : 0 < k)
    (hX : 0 < X) (hβ1 : β < 1) (h : θ' * Den = -((1 - β) * k * γ + (γ - 1) * X)) :
    0 < X / ((1 - β) * k + X) ∧ X / ((1 - β) * k + X) < 1 ∧
      (θ' < 0 ↔ X / ((1 - β) * k + X) < γ) ∧ (0 < θ' ↔ γ < X / ((1 - β) * k + X)) := by
  have hA : 0 < (1 - β) * k + X := by
    have : 0 < 1 - β := by linarith
    positivity
  have e : θ' * Den = -(((1 - β) * k + X) * (γ - X / ((1 - β) * k + X))) := by
    rw [h]; field_simp; ring
  refine ⟨div_pos hX hA, (div_lt_one hA).2 (by nlinarith), ?_, ?_⟩
  · constructor
    · intro h1
      by_contra h2
      have : 0 ≤ -(((1 - β) * k + X) * (γ - X / ((1 - β) * k + X))) :=
        neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith [not_lt.mp h2]))
      nlinarith
    · intro h1
      have : -(((1 - β) * k + X) * (γ - X / ((1 - β) * k + X))) < 0 :=
        neg_neg_of_pos (mul_pos hA (by linarith))
      by_contra h2
      nlinarith [not_lt.mp h2]
  · constructor
    · intro h1
      by_contra h2
      have : -(((1 - β) * k + X) * (γ - X / ((1 - β) * k + X))) ≤ 0 :=
        neg_nonpos.2 (mul_nonneg hA.le (by linarith [not_lt.mp h2]))
      nlinarith
    · intro h1
      have : 0 < -(((1 - β) * k + X) * (γ - X / ((1 - β) * k + X))) :=
        neg_pos.2 (mul_neg_of_pos_of_neg hA (by linarith))
      by_contra h2
      nlinarith [not_lt.mp h2]

end Pissarides.BalancedGrowth
