/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Generalized expected utility (Epstein–Zin) with disaster risk

HM, §5.7.3, pp. 285–291. The recursive utility (5.47)
`Ũ_t = [(1 − βa^{1−η})(C_t(1 − L_t)^θ)^{1−η} + β(E_tŨ_{t+1}^{1−γ})^{(1−η)/(1−γ)}]^{1/(1−η)}`.

Proved:
* (5.51): `χ := 1 − (1 − γ)/(1 − η) = (γ − η)/(1 − η)`; `χ = 0` iff `η = γ` (the time-additive
  case, p. 285); `χ = −3` at `(η, γ) = (2, 5)` (footnote 21) and `χ = 21` at `η = 0.8` (p. 304)
  (`eq_5_51`, `ez_chi_zero_iff`, `ez_chi_values`);
* (5.50): with `U = Ũ^{1−η}`, `Ũ'^{1−γ} = U'^{1−χ}` and (5.47) becomes
  `U = (1 − βa^{1−η})(C(1 − L)^θ)^{1−η} + β(E U'^{1−χ})^{1/(1−χ)}` (`ez_power_identity`,
  `eq_5_50`);
* (5.53): with `u = UA_{t−1}^{η−1}`, `v = E u'^{1−χ}` (5.52) and `A_t = a_tA_{t−1}`, the scaled
  recursion `u = (1 − βa^{1−η})c^{1−η}(1 − L)^{θ(1−η)} + βa_t^{1−η}v^{1/(1−χ)}` (`eq_5_53`);
* (5.49) ⇒ (5.54): the factor `[Ũ'^{1−γ}/EŨ'^{1−γ}]^{(η−γ)/(1−γ)}` equals
  `(U'/(EU'^{1−χ})^{1/(1−χ)})^{−χ}`, is invariant to the scaling, and is `1` when `η = γ`
  (`eq_5_54_factor`, `ez_factor_scale`, `ez_factor_additive`);
* (5.55): the stationary utility is `u = c^{1−η}(1 − L)^{θ(1−η)}` (`eq_5_55`);
* (5.48a): the derivative of the current bundle `C(L)(1 − L)^θ`, `C(L) = C₀ + WL`, is
  `(1 − L)^θ(W − θC/(1 − L))`, so the labour first-order condition is `W = θC/(1 − L)` as in the
  benchmark model (`eq_5_48a`);
* p. 289 and (5.60): the one-dimensional Gauss–Hermite weights `νⱼ` sum to `√π`, so the
  expectation weights are `νⱼ/√π`; the printed `νⱼ/π` sum to `1/√π ≠ 1` (`ez_weights_printed`).

Not formalised: the coefficient of relative risk aversion `γ − θ(1 − γ)` is quoted from Swanson
(2018) without derivation.
-/

namespace HM.WeightedResiduals

open Real

/-- The parameter `χ` of (5.51). -/
noncomputable def ezChi (η γ : ℝ) : ℝ := 1 - (1 - γ) / (1 - η)

/-- **HM, (5.51)**, p. 287: `χ = 1 − (1 − γ)/(1 − η) = (γ − η)/(1 − η)` for `η ≠ 1`. -/
theorem eq_5_51 {η γ : ℝ} (hη : η ≠ 1) : ezChi η γ = (γ - η) / (1 - η) := by
  have h : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  rw [ezChi]
  field_simp
  ring

/-- HM, p. 285: (5.47) reduces to the time-additive utility function iff `η = γ`, i.e. iff
`χ = 0`, when the certainty equivalent `(E U'^{1−χ})^{1/(1−χ)}` is the expectation. -/
theorem ez_chi_zero_iff {η γ : ℝ} (hη : η ≠ 1) : ezChi η γ = 0 ↔ η = γ := by
  have h : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  rw [eq_5_51 hη, div_eq_zero_iff]
  constructor
  · rintro (h1 | h1)
    · linarith
    · exact absurd h1 h
  · intro h1
    left
    linarith

/-- HM, footnote 21 (p. 290) and p. 304: `χ = −3` at `η = 2`, `γ = 5`, and `χ = 21` at
`η = 0.8`, `γ = 5`. -/
theorem ez_chi_values : ezChi 2 5 = -3 ∧ ezChi 0.8 5 = 21 := by
  constructor <;> norm_num [ezChi]

/-- HM, (5.50), p. 287: for `Ũ' > 0`, `η, γ ≠ 1`: `Ũ'^{1−γ} = (Ũ'^{1−η})^{1−χ}` and
`(1 − η)/(1 − γ) = 1/(1 − χ)`. -/
theorem ez_power_identity {η γ x : ℝ} (hη : η ≠ 1) (hγ : γ ≠ 1) (hx : 0 < x) :
    x ^ (1 - γ) = (x ^ (1 - η)) ^ (1 - ezChi η γ) ∧
      (1 - η) / (1 - γ) = 1 / (1 - ezChi η γ) := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have h2 : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  have hc : 1 - ezChi η γ = (1 - γ) / (1 - η) := by rw [ezChi]; ring
  refine ⟨?_, ?_⟩
  · rw [← Real.rpow_mul hx.le, hc]
    congr 1
    field_simp
  · rw [hc]
    field_simp

/-- **HM, (5.50)**, p. 287: if `Ũ = W^{1/(1−η)}` with
`W = X + β(∑ₛ qₛŨ'ₛ^{1−γ})^{(1−η)/(1−γ)} > 0` (the recursion (5.47) with a finite-state
expectation), then `U = Ũ^{1−η}` and `U'ₛ = Ũ'ₛ^{1−η}` satisfy
`U = X + β(∑ₛ qₛU'ₛ^{1−χ})^{1/(1−χ)}`. -/
theorem eq_5_50 {n : ℕ} {η γ β X : ℝ} (hη : η ≠ 1) (hγ : γ ≠ 1) (q Ut' : Fin n → ℝ)
    (hU' : ∀ s, 0 < Ut' s)
    (hW : 0 < X + β * (∑ s, q s * Ut' s ^ (1 - γ)) ^ ((1 - η) / (1 - γ))) :
    ((X + β * (∑ s, q s * Ut' s ^ (1 - γ)) ^ ((1 - η) / (1 - γ))) ^ (1 / (1 - η))) ^ (1 - η) =
      X + β * (∑ s, q s * (Ut' s ^ (1 - η)) ^ (1 - ezChi η γ)) ^ (1 / (1 - ezChi η γ)) := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  rw [← Real.rpow_mul hW.le, one_div_mul_cancel h1, Real.rpow_one]
  have hs : ∀ s, (Ut' s ^ (1 - η)) ^ (1 - ezChi η γ) = Ut' s ^ (1 - γ) :=
    fun s => ((ez_power_identity hη hγ (hU' s)).1).symm
  rw [(ez_power_identity hη hγ one_pos).2]
  simp only [hs]

/-- **HM, (5.53)**, p. 287: with `C = cA_{t−1}`, `A_t = a_tA_{t−1}`, `U'ₛ = u'ₛA_t^{1−η}` and the
recursion (5.50), the scaled utility `u = UA_{t−1}^{η−1}` satisfies
`u = (1 − βa^{1−η})c^{1−η}(1 − L)^{θ(1−η)} + βa_t^{1−η}v^{1/(1−χ)}` with
`v = ∑ₛ qₛu'ₛ^{1−χ}` (5.52) (`κ := 1 − βa^{1−η}` and `ℓ := (1 − L)^{θ(1−η)}` are constants). -/
theorem eq_5_53 {n : ℕ} {η χ β κ ℓ c A at_ : ℝ} (hχ : χ ≠ 1) (hA : 0 < A) (hat : 0 < at_)
    (hc : 0 < c) (q u' : Fin n → ℝ) (hq : ∀ s, 0 ≤ q s) (hu' : ∀ s, 0 < u' s) :
    (κ * (c * A) ^ (1 - η) * ℓ +
        β * (∑ s, q s * (u' s * (at_ * A) ^ (1 - η)) ^ (1 - χ)) ^ (1 / (1 - χ))) *
        A ^ (η - 1) =
      κ * c ^ (1 - η) * ℓ + β * at_ ^ (1 - η) * (∑ s, q s * u' s ^ (1 - χ)) ^ (1 / (1 - χ)) := by
  have h1 : 1 - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm hχ)
  have hB : 0 < (at_ * A) ^ (1 - η) := Real.rpow_pos_of_pos (mul_pos hat hA) _
  have hsum : ∑ s, q s * (u' s * (at_ * A) ^ (1 - η)) ^ (1 - χ) =
      ((at_ * A) ^ (1 - η)) ^ (1 - χ) * ∑ s, q s * u' s ^ (1 - χ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Real.mul_rpow (hu' s).le hB.le]
    ring
  have hv : 0 ≤ ∑ s, q s * u' s ^ (1 - χ) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hq s) (Real.rpow_nonneg (hu' s).le _)
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg hB.le _) hv, ← Real.rpow_mul hB.le,
    mul_one_div_cancel h1, Real.rpow_one]
  have hAA : A ^ (1 - η) * A ^ (η - 1) = 1 := by
    rw [← Real.rpow_add hA]
    simp
  have e1 : (c * A) ^ (1 - η) = c ^ (1 - η) * A ^ (1 - η) := Real.mul_rpow hc.le hA.le
  have e2 : (at_ * A) ^ (1 - η) = at_ ^ (1 - η) * A ^ (1 - η) := Real.mul_rpow hat.le hA.le
  rw [e1, e2]
  linear_combination (κ * c ^ (1 - η) * ℓ +
    β * at_ ^ (1 - η) * (∑ s, q s * u' s ^ (1 - χ)) ^ (1 / (1 - χ))) * hAA

/-- **HM, (5.49) ⇒ (5.54)**, p. 287: for `U' > 0` and `E > 0` (`E = E U'^{1−χ}`, `η, γ ≠ 1`),
`[U'^{1−χ}/E]^{(η−γ)/(1−γ)} = (U'/E^{1/(1−χ)})^{−χ}`, because `(1 − χ)(η − γ)/(1 − γ) = −χ`;
with `Ũ'^{1−γ} = U'^{1−χ}` this turns the bracket of (5.49) into the factor of (5.54). -/
theorem eq_5_54_factor {η γ x E : ℝ} (hη : η ≠ 1) (hγ : γ ≠ 1) (hx : 0 < x) (hE : 0 < E) :
    (x ^ (1 - ezChi η γ) / E) ^ ((η - γ) / (1 - γ)) =
      (x / E ^ (1 / (1 - ezChi η γ))) ^ (-ezChi η γ) := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have h2 : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  have hc : 1 - ezChi η γ = (1 - γ) / (1 - η) := by rw [ezChi]; ring
  have hc0 : 1 - ezChi η γ ≠ 0 := by rw [hc]; exact div_ne_zero h2 h1
  have hexp : -ezChi η γ = (1 - ezChi η γ) * ((η - γ) / (1 - γ)) := by
    rw [hc, ezChi]
    field_simp
    ring
  have hE' : 0 < E ^ (1 / (1 - ezChi η γ)) := Real.rpow_pos_of_pos hE _
  rw [hexp, Real.rpow_mul (div_pos hx hE').le, Real.div_rpow hx.le hE'.le,
    ← Real.rpow_mul hE.le, one_div_mul_cancel hc0, Real.rpow_one]

/-- HM, p. 287: the factor of (5.54) is invariant to the scaling `U' = u'B`,
`E U'^{1−χ} = B^{1−χ} v` (`B > 0`): `U'/(EU'^{1−χ})^{1/(1−χ)} = u'/v^{1/(1−χ)}`. -/
theorem ez_factor_scale {χ u B v : ℝ} (hχ : χ ≠ 1) (hB : 0 < B) (hv : 0 < v) :
    u * B / (B ^ (1 - χ) * v) ^ (1 / (1 - χ)) = u / v ^ (1 / (1 - χ)) := by
  have h1 : 1 - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm hχ)
  rw [Real.mul_rpow (Real.rpow_nonneg hB.le _) hv.le, ← Real.rpow_mul hB.le,
    mul_one_div_cancel h1, Real.rpow_one]
  have : 0 < v ^ (1 / (1 - χ)) := Real.rpow_pos_of_pos hv _
  field_simp

/-- HM, p. 287: for `η = γ` the bracket of (5.49) drops out (its exponent is `0`) and the Euler
equation is that of the benchmark model. -/
theorem ez_factor_additive {γ y : ℝ} : y ^ ((γ - γ) / (1 - γ)) = 1 := by
  simp

/-- **HM, (5.55)**, p. 287: in the deterministic stationary solution `v = u^{1−χ}` (5.52), and
(5.53) `u = (1 − βa^{1−η})X + βa^{1−η}v^{1/(1−χ)}` with `βa^{1−η} ≠ 1` gives `u = X`, where
`X = c^{1−η}(1 − L)^{θ(1−η)}`. -/
theorem eq_5_55 {χ b X u : ℝ} (hχ : χ ≠ 1) (hb : b ≠ 1) (hu : 0 < u)
    (h : u = (1 - b) * X + b * (u ^ (1 - χ)) ^ (1 / (1 - χ))) : u = X := by
  have h1 : 1 - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm hχ)
  rw [← Real.rpow_mul hu.le, mul_one_div_cancel h1, Real.rpow_one] at h
  have h2 : (1 - b) * (u - X) = 0 := by linarith
  have h3 : 1 - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  have := (mul_eq_zero.mp h2).resolve_left h3
  linarith

/-- **HM, (5.48a)**, p. 286: with `C(L) = C₀ + WL` (the budget with given capital) the bundle
`C(L)(1 − L)^θ` has derivative `(1 − L)^θ(W − θC/(1 − L))` at `L < 1`; since (5.47) is strictly
increasing in the bundle, the labour first-order condition is `W = θC/(1 − L)`, as in the
benchmark model. -/
theorem eq_5_48a {C₀ W θ L : ℝ} (hL : L < 1) :
    HasDerivAt (fun l => (C₀ + W * l) * (1 - l) ^ θ)
      ((1 - L) ^ θ * (W - θ * (C₀ + W * L) / (1 - L))) L := by
  have h1L : 0 < 1 - L := by linarith
  have hC : HasDerivAt (fun l => C₀ + W * l) W L := by
    simpa using ((hasDerivAt_id L).const_mul W).const_add C₀
  have hP : HasDerivAt (fun l => (1 - l) ^ θ) (-1 * θ * (1 - L) ^ (θ - 1)) L := by
    have h := ((hasDerivAt_id L).const_sub 1).rpow_const (p := θ) (Or.inl h1L.ne')
    simpa using h
  convert hC.mul hP using 1
  rw [Real.rpow_sub h1L, Real.rpow_one]
  field_simp
  ring

/-- Correction to HM, p. 289 and (5.60): if the one-dimensional Gauss–Hermite weights satisfy
`∑ νⱼ = √π` (exactness for constants), the expectation weights `νⱼ/√π` sum to one, while the
printed weights `νⱼ/π` of (5.60) sum to `1/√π ≠ 1`. -/
theorem ez_weights_printed {n : ℕ} (ν : Fin n → ℝ) (hν : ∑ j, ν j = √π) :
    ∑ j, ν j / √π = 1 ∧ ∑ j, ν j / π ≠ 1 := by
  have hs : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  refine ⟨by rw [← Finset.sum_div, hν, div_self hs.ne'], ?_⟩
  rw [← Finset.sum_div, hν]
  intro h
  have hpi : π = √π * √π := (Real.mul_self_sqrt Real.pi_pos.le).symm
  have : √π = π := by
    rw [div_eq_one_iff_eq Real.pi_pos.ne'] at h
    exact h
  rw [this] at hpi
  have hpi1 : π = 1 := by
    have h' : π * 1 = π * π := by linarith
    exact (mul_left_cancel₀ Real.pi_pos.ne' h').symm
  linarith [Real.pi_gt_three]

end HM.WeightedResiduals
