/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSMatchingMechanics.OLGMarket

/-!
# Overlapping generations in one matching function: welfare and the optimal policy

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §30.4.4-30.4.5,
pp. 1298-1302.

The planner (equal Pareto weights, `β = 1`) chooses `θ`, the `R_i` and the `u_i`. Write
`a_i = u_{i−1}`, `X_i = ∫_{R_i}^1 ε dG`, `G_i = G(R_i)` and `λ_i` for the multipliers.

* The derivatives of the Lagrangian in `θ`, `R_i` and `u_i` are the printed first-order
  conditions (`olgp_foc_theta`, `olgp_foc_R`, `olgp_foc_u`, `olgp_foc_uT`), and they rearrange to
  (30.4.19)-(30.4.21) (`eq_30_4_19`, `eq_30_4_20`, `eq_30_4_21`).
* With `λ_i = R_i` and footnote 16 they become (30.4.22)-(30.4.23) (`eq_30_4_22`,
  `eq_30_4_23a`); the planner's `R_i` is increasing in age and `R_T = z − cθ < z`
  (`olgp_res`). (30.4.24)-(30.4.26) (`eq_30_4_24_26`).
* §30.4.5: with subsidies `δ_i`, (30.4.27)-(30.4.33) (`eq_30_4_27`, `eq_30_4_29`, `eq_30_4_30`,
  `eq_30_4_33`, `olgp_subsidy_consistent`). Under Hosios `φ = α` and `β = 1`, the subsidies
  `δ_T = cθ`, `δ_i = cθ(1 − κ̂_{i+1})` make the market reservation productivities equal the
  planner's at the planner's `θ`, and the free-entry condition (30.4.31) is then the planner's
  (30.4.22) (`olgp_implements`). Signs: `δ_T > 0`, `δ_i < 0` iff `κ̂_{i+1} > 1`, `δ` increasing in
  age (`olgp_subsidy_signs`); the `κ̂` average to one with weights summing to `1 − u_T/u < 1`, so
  `κ̂₂ > 1` (`olgp_kappa_weights`, `olgp_kappa_young`).
-/

namespace LS.MatchingMechanics

open Filter Topology MeasureTheory intervalIntegral

/-- LS, p. 1298: the derivative in `θ` of the planner's Lagrangian
`∑ᵢ[(aᵢθq(θ) + 1 − aᵢ)Xᵢ + zuᵢ] − cθu + ∑ᵢ λᵢ[aᵢ(1 − θq(θ)(1 − Gᵢ)) + (1 − aᵢ)Gᵢ − uᵢ]` is the
printed `θ` first-order condition
`∑ aᵢ[q + θq′]Xᵢ − cu − ∑ λᵢ[q + θq′](1 − Gᵢ)aᵢ`. -/
theorem olgp_foc_theta {q : ℝ → ℝ} {q' θ z c utot : ℝ} {T : ℕ} {a X Gi lam uu : ℕ → ℝ}
    (hq : HasDerivAt q q' θ) :
    HasDerivAt (fun t ↦ ∑ i ∈ Finset.Icc 2 T, ((a i * (t * q t) + 1 - a i) * X i + z * uu i)
        - c * t * utot
        + ∑ i ∈ Finset.Icc 2 T, lam i * (a i * (1 - t * q t * (1 - Gi i)) + (1 - a i) * Gi i
          - uu i))
      (∑ i ∈ Finset.Icc 2 T, a i * (q θ + θ * q') * X i - c * utot
        - ∑ i ∈ Finset.Icc 2 T, lam i * (q θ + θ * q') * (1 - Gi i) * a i) θ := by
  have hf : HasDerivAt (fun t ↦ t * q t) (q θ + θ * q') θ := by
    have := (hasDerivAt_id' θ).mul hq
    exact this.congr_deriv (by ring)
  have h1 : HasDerivAt (fun t ↦ ∑ i ∈ Finset.Icc 2 T, ((a i * (t * q t) + 1 - a i) * X i
      + z * uu i)) (∑ i ∈ Finset.Icc 2 T, a i * (q θ + θ * q') * X i) θ := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have := ((((hf.const_mul (a i)).add_const 1).sub_const (a i)).mul_const (X i)).add_const
      (z * uu i)
    exact this.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t ↦ ∑ i ∈ Finset.Icc 2 T, lam i * (a i * (1 - t * q t * (1 - Gi i))
      + (1 - a i) * Gi i - uu i))
      (∑ i ∈ Finset.Icc 2 T, -(lam i * (q θ + θ * q') * (1 - Gi i) * a i)) θ := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have := (((((hf.mul_const (1 - Gi i)).const_sub 1).const_mul (a i)).add_const
      ((1 - a i) * Gi i)).sub_const (uu i)).const_mul (lam i)
    exact this.congr_deriv (by ring)
  have h3 : HasDerivAt (fun t ↦ c * t * utot) (c * utot) θ := by
    exact (((hasDerivAt_id' θ).const_mul c).mul_const utot).congr_deriv (by ring)
  convert (h1.sub h3).add h2 using 1
  rw [Finset.sum_neg_distrib]; ring

/-- LS, (30.4.19), p. 1299: with `q + θq′ = (1 − α)q` (constant elasticity), the `θ` condition
is `cu = q(θ)(1 − α)∑ aᵢ[Xᵢ − λᵢ(1 − Gᵢ)]`. -/
theorem eq_30_4_19 {qθ q' θ α c utot : ℝ} {T : ℕ} {a X Gi lam : ℕ → ℝ}
    (hel : qθ + θ * q' = (1 - α) * qθ)
    (hfoc : ∑ i ∈ Finset.Icc 2 T, a i * (qθ + θ * q') * X i - c * utot
        - ∑ i ∈ Finset.Icc 2 T, lam i * (qθ + θ * q') * (1 - Gi i) * a i = 0) :
    c * utot = qθ * (1 - α) * ∑ i ∈ Finset.Icc 2 T, a i * (X i - lam i * (1 - Gi i)) := by
  rw [hel] at hfoc
  have e : qθ * (1 - α) * ∑ i ∈ Finset.Icc 2 T, a i * (X i - lam i * (1 - Gi i)) =
      ∑ i ∈ Finset.Icc 2 T, a i * ((1 - α) * qθ) * X i
        - ∑ i ∈ Finset.Icc 2 T, lam i * ((1 - α) * qθ) * (1 - Gi i) * a i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e]; linarith

/-- LS, p. 1298: the derivative in `R_i` of the terms of the Lagrangian involving `R_i`,
`(aᵢθq + 1 − aᵢ)∫_{R}^1 εg(ε)dε + λᵢ[aᵢ(1 − θq(1 − G(R))) + (1 − aᵢ)G(R)]`, is the printed
`(aᵢθq + 1 − aᵢ)(−Rg(R)) + λᵢ[aᵢθqg(R) + (1 − aᵢ)g(R)]` (for a continuous density `g` of
`G`). -/
theorem olgp_foc_R {G g : ℝ → ℝ} {f ai lam R : ℝ} (hG : HasDerivAt G (g R) R)
    (hg : Continuous g) :
    HasDerivAt (fun x ↦ (ai * f + 1 - ai) * (∫ e in x..1, e * g e)
        + lam * (ai * (1 - f * (1 - G x)) + (1 - ai) * G x))
      ((ai * f + 1 - ai) * (-(R * g R)) + lam * (ai * f * g R + (1 - ai) * g R)) R := by
  have hc : Continuous (fun e ↦ e * g e) := continuous_id.mul hg
  have hI : HasDerivAt (fun x ↦ ∫ e in x..1, e * g e) (-(R * g R)) R := by
    have h := (hc.integral_hasStrictDerivAt 1 R).hasDerivAt.neg
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    change ∫ e in x..1, e * g e = -∫ y in (1 : ℝ)..x, y * g y
    exact integral_symm 1 x
  have hA := hI.const_mul (ai * f + 1 - ai)
  have hB := ((((hG.const_sub 1).const_mul f).const_sub 1).const_mul ai).add (hG.const_mul (1 - ai))
  have hC := hB.const_mul lam
  exact (hA.add hC).congr_deriv (by ring)

/-- LS, (30.4.20), p. 1299: when the density and the employment weight are nonzero, the `R_i`
condition gives `λᵢ = Rᵢ`. -/
theorem eq_30_4_20 {f ai lam R gR : ℝ} (hw : ai * f + 1 - ai ≠ 0) (hg : gR ≠ 0)
    (hfoc : (ai * f + 1 - ai) * (-(R * gR)) + lam * (ai * f * gR + (1 - ai) * gR) = 0) :
    lam = R := by
  have : (ai * f + 1 - ai) * gR * (lam - R) = 0 := by linear_combination hfoc
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero hw hg)
  · linarith

/-- LS, p. 1298: the derivative in `u_i` (`i < T`) of the terms of the Lagrangian involving `u_i`
is the printed `z − cθ − λᵢ + [θq − 1]X_{i+1} + λ_{i+1}{1 − θq[1 − G_{i+1}] − G_{i+1}}`. -/
theorem olgp_foc_u {z c θ f lam lam' X' G' : ℝ} (x : ℝ) :
    HasDerivAt (fun u ↦ z * u - c * θ * u + (u * f + 1 - u) * X' - lam * u
        + lam' * (u * (1 - f * (1 - G')) + (1 - u) * G'))
      (z - c * θ - lam + (f - 1) * X' + lam' * (1 - f * (1 - G') - G')) x := by
  have h := (hasDerivAt_id x)
  have := ((((h.const_mul z).sub (h.const_mul (c * θ))).add
    (((h.mul_const f).add_const 1).sub h |>.mul_const X')).sub (h.const_mul lam)).add
    (((h.mul_const (1 - f * (1 - G'))).add ((h.const_sub 1).mul_const G')).const_mul lam')
  convert this using 1
  · funext u; simp
  · ring

/-- LS, (30.4.21), p. 1299: the `u_i` condition rearranges to
`λᵢ = z − cθ − [1 − θq]{X_{i+1} − λ_{i+1}[1 − G_{i+1}]}`. -/
theorem eq_30_4_21 {z c θ f lam lam' X' G' : ℝ}
    (hfoc : z - c * θ - lam + (f - 1) * X' + lam' * (1 - f * (1 - G') - G') = 0) :
    lam = z - c * θ - (1 - f) * (X' - lam' * (1 - G')) := by
  linear_combination (-1 : ℝ) * hfoc

/-- LS, p. 1298: in the last period the terms involving `u_T` are `zu_T − cθu_T − λ_Tu_T`, with
derivative `z − cθ − λ_T`, so `λ_T = z − cθ`. -/
theorem olgp_foc_uT {z c θ lam : ℝ} (x : ℝ) :
    HasDerivAt (fun u ↦ z * u - c * θ * u - lam * u) (z - c * θ - lam) x ∧
    (z - c * θ - lam = 0 → lam = z - c * θ) := by
  refine ⟨?_, fun h ↦ by linarith⟩
  have h := hasDerivAt_id x
  convert ((h.const_mul z).sub (h.const_mul (c * θ))).sub (h.const_mul lam) using 1
  · funext u; simp
  · ring

/-- LS, (30.4.22), p. 1299: substituting `λᵢ = Rᵢ` into (30.4.19) and footnote 16,
`Xᵢ = Rᵢ(1 − Gᵢ) + Φ(Rᵢ)`, gives `q(θ) = c/((1 − α)∑ (aᵢ/u)Φ(Rᵢ))`. -/
theorem eq_30_4_22 {qθ α c utot : ℝ} {T : ℕ} {a X Gi R Φ : ℕ → ℝ} (hα : α < 1)
    (hu : 0 < utot) (hW : 0 < ∑ i ∈ Finset.Icc 2 T, a i / utot * Φ i)
    (hX : ∀ i, X i = R i * (1 - Gi i) + Φ i)
    (h19 : c * utot = qθ * (1 - α) * ∑ i ∈ Finset.Icc 2 T, a i * (X i - R i * (1 - Gi i))) :
    qθ = c / ((1 - α) * ∑ i ∈ Finset.Icc 2 T, a i / utot * Φ i) := by
  have e : ∑ i ∈ Finset.Icc 2 T, a i * (X i - R i * (1 - Gi i)) =
      utot * ∑ i ∈ Finset.Icc 2 T, a i / utot * Φ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hX]; field_simp; ring
  rw [e] at h19
  have h1 : 0 < 1 - α := by linarith
  rw [eq_div_iff (by positivity)]
  have : utot * (c - qθ * ((1 - α) * ∑ i ∈ Finset.Icc 2 T, a i / utot * Φ i)) = 0 := by
    linear_combination h19
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

/-- LS, (30.4.23), p. 1299: with `λᵢ = Rᵢ`, `λ_{i+1} = R_{i+1}` and footnote 16, (30.4.21)
is `Rᵢ = z − cθ − [1 − θq]Φ(R_{i+1})` (30.4.23a); the last period gives `R_T = z − cθ`
(30.4.23b). -/
theorem eq_30_4_23a {z c θ f R R' G' Φ' X' : ℝ} (hX : X' = R' * (1 - G') + Φ')
    (h21 : R = z - c * θ - (1 - f) * (X' - R' * (1 - G'))) :
    R = z - c * θ - (1 - f) * Φ' := by
  rw [h21, hX]; ring

/-- LS, p. 1299: given `θ`, the planner's reservation productivity (30.4.23) is strictly
increasing in age (when `0 ≤ θq < 1`, `z − cθ < 1`), and in the last period it is
`z − cθ < z`, below the market's `R_T = z` (30.4.14b). -/
theorem olgp_res {G : ℝ → ℝ} {z c θ f : ℝ} (hGc : Continuous G) (hG1 : ∀ x < 1, G x < 1)
    (hf : f < 1) (hb : z - c * θ < 1) (hc : 0 < c) (hθ : 0 < θ) :
    StrictAnti (olgRes (z - c * θ) (1 - f) (olgPhi G)) ∧
    olgRes (z - c * θ) (1 - f) (olgPhi G) 0 < olgRes z (1 - f) (olgPhi G) 0 := by
  obtain ⟨hp, ha, -⟩ := olg_phi_props hGc hG1
  refine ⟨(olg_res_strictAnti (by linarith) hb hp ha).1, ?_⟩
  change z - c * θ < z
  have : 0 < c * θ := mul_pos hc hθ
  linarith

/-- LS, (30.4.24)-(30.4.26), p. 1300: substituting (30.4.22), `q = c/((1 − α)W)`, into
(30.4.23a), with `κ̂_{i+1} = Φ(R_{i+1})/W`,
`Rᵢ + Φ(R_{i+1}) = z − cθ + θcκ̂_{i+1}/(1 − α) = z − cθ(1 − κ̂_{i+1}) + αθcκ̂_{i+1}/(1 − α)`. -/
theorem eq_30_4_24_26 {z c θ q α R Φ' W : ℝ} (hα : α < 1) (hW : 0 < W)
    (h22 : q = c / ((1 - α) * W)) (h23 : R = z - c * θ - (1 - θ * q) * Φ') :
    R + Φ' = z - c * θ + θ * c / (1 - α) * (Φ' / W) ∧
    R + Φ' = z - c * θ * (1 - Φ' / W) + α / (1 - α) * θ * c * (Φ' / W) := by
  have h1 : (1 - α) ≠ 0 := by linarith
  have key : R + Φ' = z - c * θ + θ * c / (1 - α) * (Φ' / W) := by
    rw [h23, h22]; field_simp; ring
  refine ⟨key, ?_⟩
  rw [key]; field_simp; ring

/-- LS, (30.4.27), p. 1300: with an employment subsidy `δᵢ`, the surplus is
`max{ε + δᵢ − z + β[1 − θqφ]I, 0} = max{ε − Rᵢ, 0}` with `Rᵢ = z − δᵢ − β[1 − θqφ]I`. -/
theorem eq_30_4_27 {ε δ z k I R : ℝ} (h : R = z - δ - k * I) :
    max (ε + δ - z + k * I) 0 = max (ε - R) 0 := by
  rw [h]; ring_nf

/-- LS, (30.4.28)-(30.4.29), pp. 1300-1301: with the subsidy in the firm's value (30.4.28), the
same steps as for (30.4.18) give `wᵢ(ε) = z + φ[ε + δᵢ − z + θcκ_{i+1}]`. -/
theorem eq_30_4_29 {ε δ w z β φ θ c κ' JI EI GR U' U J E : ℝ} (hφ1 : φ < 1)
    (hJ : J = ε + δ - w + β * (JI + GR * 0)) (hE : E = w + β * (EI + GR * U'))
    (hN : E - U = φ * (J + E - U)) (hNI : EI - φ * (JI + EI) = (1 - φ) * ((1 - GR) * U'))
    (h15 : U = z + β * U' + φ / (1 - φ) * θ * c * κ') :
    w = z + φ * (ε + δ - z + θ * c * κ') :=
  (eq_30_4_18 (ε := ε + δ) hφ1 (by rw [hJ]) hE hN hNI h15).2

/-- LS, (30.4.30), p. 1301: the reservation productivity makes the firm's value zero,
`J(R) = 0`; with `J′ = (1 − φ)S′` and (30.4.13), `0 = R + δ − w(R) + β(1 − φ)Φ(R′)`. -/
theorem eq_30_4_30 {R δ w β φ SI Φ' : ℝ} (hJ : (0 : ℝ) = R + δ - w + β * ((1 - φ) * SI))
    (h13 : SI = Φ') : 0 = R + δ - w + β * (1 - φ) * Φ' := by
  rw [hJ, h13]; ring

/-- LS, (30.4.33), p. 1301: substituting the wage (30.4.29) at `ε = R` into (30.4.30), with
`κ_{i+1} = κ̂_{i+1}` (30.4.32), gives `R + βΦ(R′) = z − δ + φθcκ̂_{i+1}/(1 − φ)`. -/
theorem eq_30_4_33 {R δ z β φ θ c κ Φ' : ℝ} (hφ1 : φ < 1)
    (h30 : 0 = R + δ - (z + φ * (R + δ - z + θ * c * κ)) + β * (1 - φ) * Φ') :
    R + β * Φ' = z - δ + φ / (1 - φ) * θ * c * κ := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  field_simp
  linear_combination (-1 : ℝ) * h30

/-- LS, (30.4.27), (30.4.31) and (30.4.33), p. 1301: given the free-entry condition
`q = c/(β(1 − φ)W)` (30.4.31) and `κ̂ = Φ(R′)/W`, the reservation productivity from (30.4.27),
`R = z − δ − β[1 − θqφ]Φ(R′)`, satisfies (30.4.33), and conversely. -/
theorem olgp_subsidy_consistent {R δ z β φ θ c q W Φ' : ℝ} (hβ : 0 < β) (hφ1 : φ < 1)
    (hW : 0 < W) (h31 : q = c / (β * (1 - φ) * W)) :
    R = z - δ - β * (1 - θ * q * φ) * Φ' ↔
      R + β * Φ' = z - δ + φ / (1 - φ) * θ * c * (Φ' / W) := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  rw [h31]
  constructor <;> intro h
  · rw [h]; field_simp; ring
  · field_simp at h ⊢; linear_combination h

/-- LS, pp. 1301-1302: **the optimal policy.** Under Hosios `φ = α` and `β = 1`, let the
planner's `(θ, R^p)` satisfy (30.4.22)-(30.4.23), `q = c/((1 − α)W)`. With the subsidies
`δ_T = cθ`, `δ_{i} = cθ(1 − κ̂_{i+1})`, `κ̂_{i+1} = Φ(R^p_{i+1})/W`, every market reservation
productivity solving (30.4.33) (and `R_T = z − δ_T`) equals the planner's; and the market's
free-entry condition (30.4.31) at `β = 1`, `φ = α` is the planner's (30.4.22). Indices are times
to retirement. -/
theorem olgp_implements {Φ : ℝ → ℝ} {z c θ q α W : ℝ} {Rm δ : ℕ → ℝ} (hα : α < 1) (hW : 0 < W)
    (h22 : q = c / ((1 - α) * W))
    (hδ0 : δ 0 = c * θ)
    (hδ : ∀ n, δ (n + 1) = c * θ * (1 - Φ (olgRes (z - c * θ) (1 - θ * q) Φ n) / W))
    (hm0 : Rm 0 = z - δ 0)
    (hm : ∀ n, Rm (n + 1) + 1 * Φ (Rm n) = z - δ (n + 1) + α / (1 - α) * θ * c * (Φ (Rm n) / W)) :
    (∀ n, Rm n = olgRes (z - c * θ) (1 - θ * q) Φ n) ∧
    (q = c / (1 * (1 - α) * W) ↔ q = c / ((1 - α) * W)) := by
  refine ⟨fun n ↦ ?_, by rw [one_mul]⟩
  induction n with
  | zero => rw [hm0, hδ0]; rfl
  | succ n ih =>
    have hp := (eq_30_4_24_26 (R := olgRes (z - c * θ) (1 - θ * q) Φ (n + 1))
      (Φ' := Φ (olgRes (z - c * θ) (1 - θ * q) Φ n)) hα hW h22 rfl).2
    have := hm n
    rw [ih, hδ n] at this
    linarith

/-- LS, pp. 1301-1302: the subsidy in the last period is `δ_T = cθ > 0`; at earlier ages
`δᵢ = cθ(1 − κ̂_{i+1}) < 0` (a tax) iff `κ̂_{i+1} > 1`; and since `κ̂` decreases with age, the
subsidy increases with age. -/
theorem olgp_subsidy_signs {c θ κ κ' : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    0 < c * θ ∧ (c * θ * (1 - κ) < 0 ↔ 1 < κ) ∧
    (κ' < κ → c * θ * (1 - κ) < c * θ * (1 - κ')) := by
  have h : 0 < c * θ := mul_pos hc hθ
  refine ⟨h, ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩, fun h1 ↦ ?_⟩
  · by_contra hk; nlinarith [not_lt.1 hk]
  · nlinarith
  · nlinarith

/-- LS, p. 1302: with weights `uᵢ/u` (`i = 1, …, T − 1`) and `W = ∑ (uᵢ/u)Φ(R_{i+1})`, the
`κ̂_{i+1} = Φ(R_{i+1})/W` average to one, `∑ (uᵢ/u)κ̂_{i+1} = 1`, while the weights sum to
`1 − u_T/u`, which is less than one when `u_T > 0`. (The missing weight is that of the oldest
cohort, `u_T`.) -/
theorem olgp_kappa_weights {T : ℕ} {u Φ : ℕ → ℝ} {utot W : ℝ} (hu : 0 < utot) (hW : 0 < W)
    (hWdef : W = ∑ i ∈ Finset.range T, u i / utot * Φ i)
    (htot : utot = ∑ i ∈ Finset.range T, u i + u T) :
    ∑ i ∈ Finset.range T, u i / utot * (Φ i / W) = 1 ∧
    ∑ i ∈ Finset.range T, u i / utot = 1 - u T / utot := by
  refine ⟨?_, ?_⟩
  · have : ∑ i ∈ Finset.range T, u i / utot * (Φ i / W) =
        (∑ i ∈ Finset.range T, u i / utot * Φ i) / W := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this, ← hWdef, div_self hW.ne']
  · rw [← Finset.sum_div, eq_sub_iff_add_eq, ← add_div, ← htot, div_self hu.ne']

/-- LS, p. 1302: if nonnegative weights summing to less than one give the values `v` (the `κ̂`,
indexed by age from the youngest) the weighted sum one, and `v` decreases with age, then the
youngest value exceeds one: `κ̂₂ > 1`. -/
theorem olgp_kappa_young {T : ℕ} {w v : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i ∈ Finset.range T, w i < 1) (hone : ∑ i ∈ Finset.range T, w i * v i = 1)
    (hv : Antitone v) : 1 < v 0 := by
  by_contra h'
  have h := not_lt.1 h'
  have : ∑ i ∈ Finset.range T, w i * v i ≤ ∑ i ∈ Finset.range T, w i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := (hv (Nat.zero_le i)).trans h
    nlinarith [hw i]
  linarith

end LS.MatchingMechanics
