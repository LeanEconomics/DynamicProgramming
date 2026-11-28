/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchMatchingLotteries.Matching

/-!
# Matching with heterogeneous jobs (Davis), separate markets, and wage posting (Moen)

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.4, pp. 1220-1227.

Job types `i ∈ ι` (a finite type) produce `yᵢ`; vacancies of type `i` cost `Cᵢ(vᵢ)`, supplied
competitively at the price `Cᵢ′(vᵢ)` (written `Cp i`). One matching function `q(θ)`,
`θ = ∑vⱼ/u`, serves all types, and `ηⱼ = vⱼ/∑ₕvₕ`.

* §29.4.1: (29.4.5) as (29.3.6) with `c = Cᵢ′`; the annuity value of unemployment
  `rU/(1 + r) = z + φθ/(1 − φ)∑ηⱼCⱼ′` and the wage (29.4.6) (`het_annuity`, `eq_29_4_6`); the
  equilibrium conditions (29.4.7)-(29.4.9).
* §29.4.2: the derivatives of the planner's Lagrangian (29.4.11)-(29.4.12) (by the derivative of
  a sum along one coordinate, `het_update_deriv`), the relative condition (29.4.13)-(29.4.14) and
  the aggregate condition (29.4.15)-(29.4.16). The **mix is efficient iff `φ = 0`**
  (`het_mix_iff`, made precise by footnote 1, `footnote_29_1`), and with `φ > 0` the equilibrium
  compresses the marginal-cost differences by the factor `1 − φ` (`het_mix_compressed`). The
  **total is efficient iff `φ = α`** (`het_total_iff`, footnote 2, `footnote_29_2`), so with
  `α > 0` and `yᵢ ≠ yⱼ` no `φ` gives both (`het_tension`).
* §29.4.3: separate markets (29.4.17)-(29.4.21), with the planner's first-order conditions in
  `(vᵢ, uᵢ, nᵢ)` (`eq_29_4_21`) and `φ = α` iff efficient (`het_separate_hosios`).
* §29.4.4: Moen's wage posting (29.4.22), the present value of a vacancy, its first-order
  condition and (29.4.23); with Cobb–Douglas matching `θ̃ = θᵢ` is its only solution
  (`moen_unique`).
-/


namespace LS.SearchMatchingLotteries

open Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The derivative of `x ↦ ∑ⱼ fⱼ((v with vᵢ := x)ⱼ)` at `x = vᵢ` is `fᵢ′(vᵢ)`. -/
theorem het_update_deriv (f : ι → ℝ → ℝ) (v : ι → ℝ) (i : ι) {d : ℝ}
    (hf : HasDerivAt (f i) d (v i)) :
    HasDerivAt (fun x ↦ ∑ j, f j (Function.update v i x j)) d (v i) := by
  have h : ∀ j ∈ (Finset.univ : Finset ι), HasDerivAt (fun x ↦ f j (Function.update v i x j))
      (if j = i then d else 0) (v i) := by
    intro j _
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, ↓reduceIte]
      exact hf
    · simp only [Function.update_of_ne hj, hj, ↓reduceIte]
      exact hasDerivAt_const _ _
  have := HasDerivAt.fun_sum h
  simpa [Finset.sum_ite_eq'] using this

/-- LS, (29.4.5), p. 1221: zero profits for type-`i` vacancies give
`wᵢ = yᵢ − (r + s)Cᵢ′(vᵢ)/q(θ)` ((29.3.6) with `c = Cᵢ′(vᵢ)`). -/
theorem eq_29_4_5 {r s y w Cp q J : ℝ} (hr : 0 < 1 + r) (hq : 0 < q)
    (h1 : J = y - w + 1 / (1 + r) * (s * 0 + (1 - s) * J))
    (h2 : (0 : ℝ) = -Cp + 1 / (1 + r) * (q * J + (1 - q) * 0)) :
    w = y - (r + s) / q * Cp :=
  eq_29_3_6 hr hq h1 (eq_29_3_5 (by positivity) hq h2)

omit [DecidableEq ι] in
/-- LS, p. 1221: from (29.4.4), the splits `Eⱼ − U = φSⱼ`, `Jⱼ = (1 − φ)Sⱼ` and zero profits
`Jⱼ = Cⱼ′/(βq)`, the annuity value of unemployment is `rU/(1 + r) = z + φθ/(1 − φ)∑ⱼηⱼCⱼ′`. -/
theorem het_annuity {r φ z θ q U : ℝ} {η E J S Cp : ι → ℝ} (hr : 0 < 1 + r) (hφ1 : φ < 1)
    (hq : 0 < q) (hη : ∑ j, η j = 1)
    (h4 : U = z + 1 / (1 + r) * (θ * q * ∑ j, η j * E j + (1 - θ * q) * U))
    (h10a : ∀ j, E j - U = φ * S j) (h10b : ∀ j, J j = (1 - φ) * S j)
    (h5 : ∀ j, J j = Cp j / (1 / (1 + r) * q)) :
    r / (1 + r) * U = z + φ * θ / (1 - φ) * ∑ j, η j * Cp j := by
  have h1φ : (1 - φ) ≠ 0 := by linarith
  have hr' := hr.ne'
  have hEU : ∀ j, E j - U = φ / (1 - φ) * (Cp j * (1 + r) / q) := by
    intro j
    rw [h10a j, show S j = J j / (1 - φ) by rw [h10b j]; field_simp, h5 j]
    field_simp
  have hsumE : ∑ j, η j * E j = U + φ / (1 - φ) * (1 + r) / q * ∑ j, η j * Cp j := by
    have : ∀ j, η j * E j = η j * U + φ / (1 - φ) * (1 + r) / q * (η j * Cp j) := by
      intro j
      have := hEU j
      have hE : E j = U + φ / (1 - φ) * (Cp j * (1 + r) / q) := by linarith
      rw [hE]; ring
    rw [Finset.sum_congr rfl fun j _ ↦ this j, Finset.sum_add_distrib, ← Finset.sum_mul, hη,
      one_mul, ← Finset.mul_sum]
  rw [hsumE] at h4
  have key : r * U = (1 + r) * (z + φ * θ / (1 - φ) * ∑ j, η j * Cp j) := by
    field_simp at h4
    have k' : r * U * (1 - φ) = (1 + r) * (z * (1 - φ) + φ * θ * ∑ j, η j * Cp j) := by
      linear_combination h4
    field_simp
    linear_combination k'
  rw [div_mul_eq_mul_div, key]
  field_simp

/-- LS, (29.4.6), p. 1221: with `wᵢ = rU/(1 + r) + φ(yᵢ − rU/(1 + r))` ((29.3.11) for type `i`)
and the annuity value `het_annuity`, `wᵢ = z + φ[yᵢ − z + θ∑ⱼηⱼCⱼ′]`. -/
theorem eq_29_4_6 {φ y z θ w a X : ℝ} (hφ1 : φ < 1) (h11 : w = a + φ * (y - a))
    (ha : a = z + φ * θ / (1 - φ) * X) : w = z + φ * (y - z + θ * X) := by
  have : (1 - φ) ≠ 0 := by linarith
  rw [h11, ha]
  field_simp
  ring

/-- LS, (29.4.7), p. 1221: equating (29.4.5) and (29.4.6),
`yᵢ − z = [r + s + φθq(θ)∑ⱼηⱼCⱼ′/Cᵢ′]Cᵢ′/((1 − φ)q(θ))`. -/
theorem eq_29_4_7 {r s φ y z θ q w Cp X : ℝ} (hφ1 : φ < 1) (hq : 0 < q) (hC : 0 < Cp)
    (h5 : w = y - (r + s) / q * Cp) (h6 : w = z + φ * (y - z + θ * X)) :
    y - z = (r + s + φ * θ * q * (X / Cp)) * Cp / ((1 - φ) * q) := by
  have : 0 < 1 - φ := by linarith
  rw [eq_div_iff (by positivity)]
  rw [h6] at h5
  field_simp at h5 ⊢
  linarith

/-- LS, (29.4.8), p. 1221: subtracting (29.4.7) for job `j` from job `i`,
`yᵢ − yⱼ = (r + s)/((1 − φ)q) [Cᵢ′ − Cⱼ′]`. -/
theorem eq_29_4_8 {r s φ z θ q X yi yj Ci Cj : ℝ} (hφ1 : φ < 1) (hq : 0 < q) (hCi : 0 < Ci)
    (hCj : 0 < Cj) (hi : yi - z = (r + s + φ * θ * q * (X / Ci)) * Ci / ((1 - φ) * q))
    (hj : yj - z = (r + s + φ * θ * q * (X / Cj)) * Cj / ((1 - φ) * q)) :
    yi - yj = (r + s) / ((1 - φ) * q) * (Ci - Cj) := by
  have : 0 < 1 - φ := by linarith
  have : yi - yj = (yi - z) - (yj - z) := by ring
  rw [this, hi, hj]
  field_simp
  ring

omit [DecidableEq ι] in
/-- LS, (29.4.9), p. 1221: multiplying (29.4.7) by `vᵢ` and summing, with `ηⱼ = vⱼ/∑ₕvₕ`,
`∑ᵢvᵢ(yᵢ − z) = (r + s + φθq)/((1 − φ)q) ∑ᵢvᵢCᵢ′`. -/
theorem eq_29_4_9 {r s φ z θ q : ℝ} {v y Cp : ι → ℝ} (hφ1 : φ < 1) (hq : 0 < q)
    (hC : ∀ i, 0 < Cp i) (hv : 0 < ∑ h, v h)
    (h7 : ∀ i, y i - z = (r + s + φ * θ * q * ((∑ j, v j / (∑ h, v h) * Cp j) / Cp i)) * Cp i /
      ((1 - φ) * q)) :
    ∑ i, v i * (y i - z) = (r + s + φ * θ * q) / ((1 - φ) * q) * ∑ i, v i * Cp i := by
  have h1φ : 0 < 1 - φ := by linarith
  have hX : ∑ j, v j / (∑ h, v h) * Cp j = (∑ j, v j * Cp j) / ∑ h, v h := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm : ∀ i, v i * (y i - z) = (r + s) / ((1 - φ) * q) * (v i * Cp i) +
      φ * θ / (1 - φ) * (v i / ∑ h, v h) * ∑ j, v j * Cp j := by
    intro i
    rw [h7 i, hX]
    have := (hC i).ne'
    field_simp
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum]
  have : ∑ i, φ * θ / (1 - φ) * (v i / ∑ h, v h) * ∑ j, v j * Cp j =
      φ * θ / (1 - φ) * ∑ j, v j * Cp j := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div, div_self hv.ne', mul_one]
  rw [this]
  field_simp

/-- LS, (29.4.10b)-(29.4.11), p. 1222: the derivative with respect to `vᵢ` of the period-`t`
Lagrangian terms `−βᵗ∑ⱼCⱼ(vⱼ) + ∑ⱼλⱼ[(1 − s)nⱼ + q(∑ₖvₖ/(1 − ∑ₖnₖ))vⱼ − nⱼ′]` is
`−βᵗCᵢ′(vᵢ) + λᵢq(θ) + q′(θ)/(1 − ∑ₖnₖ) ∑ⱼλⱼvⱼ`, `θ = ∑ₖvₖ/(1 − ∑ₖnₖ)`. -/
theorem eq_29_4_11 {C : ι → ℝ → ℝ} {Cp : ι → ℝ} {q : ℝ → ℝ} {q' β s : ℝ} (t : ℕ)
    (lam n n' v : ι → ℝ) (i : ι) (hC : HasDerivAt (C i) (Cp i) (v i))
    (hq : HasDerivAt q q' ((∑ k, v k) / (1 - ∑ k, n k))) :
    HasDerivAt (fun x ↦ -β ^ t * ∑ j, C j (Function.update v i x j) +
        ∑ j, lam j * ((1 - s) * n j +
          q ((∑ k, Function.update v i x k) / (1 - ∑ k, n k)) * Function.update v i x j - n' j))
      (-β ^ t * Cp i + lam i * q ((∑ k, v k) / (1 - ∑ k, n k)) +
        q' / (1 - ∑ k, n k) * ∑ j, lam j * v j) (v i) := by
  set N := ∑ k, n k
  have hfun : (fun x ↦ -β ^ t * ∑ j, C j (Function.update v i x j) +
        ∑ j, lam j * ((1 - s) * n j +
          q ((∑ k, Function.update v i x k) / (1 - N)) * Function.update v i x j - n' j)) =
      fun x ↦ -β ^ t * ∑ j, C j (Function.update v i x j) +
        (∑ j, lam j * ((1 - s) * n j - n' j) +
          q ((∑ k, Function.update v i x k) / (1 - N)) *
            ∑ j, (fun j y ↦ lam j * y) j (Function.update v i x j)) := by
    funext x
    have e : ∑ j, lam j * ((1 - s) * n j +
          q ((∑ k, Function.update v i x k) / (1 - N)) * Function.update v i x j - n' j) =
        ∑ j, lam j * ((1 - s) * n j - n' j) +
          q ((∑ k, Function.update v i x k) / (1 - N)) * ∑ j, lam j * Function.update v i x j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e]
  rw [hfun]
  have hS := het_update_deriv (fun _ y ↦ y) v i (hasDerivAt_id' (v i))
  have hL := het_update_deriv (fun j y ↦ lam j * y) v i ((hasDerivAt_id' (v i)).const_mul
    (lam i))
  have hC' := (het_update_deriv C v i hC).const_mul (-β ^ t)
  have hθ := hS.div_const (1 - N)
  have hqc : HasDerivAt (fun x ↦ q ((∑ k, Function.update v i x k) / (1 - N)))
      (q' * (1 / (1 - N))) (v i) := by
    have hq' : HasDerivAt q q' ((∑ k, Function.update v i (v i) k) / (1 - N)) := by
      rwa [Function.update_eq_self]
    exact hq'.comp (v i) hθ
  have := hC'.add ((hqc.mul hL).const_add (∑ j, lam j * ((1 - s) * n j - n' j)))
  refine this.congr_deriv ?_
  simp only [Function.update_eq_self]
  ring

/-- LS, (29.4.12), p. 1222: the derivative with respect to `nᵢ` (at `t + 1`) of the Lagrangian
terms containing it, `−λᵢnᵢ + βᵗ⁺¹[∑ⱼyⱼnⱼ + z(1 − ∑ⱼnⱼ) − ∑ⱼCⱼ(vⱼ′)] + ∑ⱼλⱼ′[(1 − s)nⱼ +
q(∑ₖvₖ′/(1 − ∑ₖnₖ))vⱼ′ − nⱼ″]`, is `−λᵢ + βᵗ⁺¹(yᵢ − z) + λᵢ′(1 − s) +
q′(θ′)θ′/(1 − ∑ₖnₖ) ∑ⱼλⱼ′vⱼ′`. -/
theorem eq_29_4_12 {Cv : ℝ} {q : ℝ → ℝ} {q' β s z : ℝ} (t : ℕ) (y lam lam' n v' n'' : ι → ℝ)
    (i : ι) (hn : ∑ k, n k ≠ 1)
    (hq : HasDerivAt q q' ((∑ k, v' k) / (1 - ∑ k, n k))) :
    HasDerivAt (fun x ↦ -lam i * x + β ^ (t + 1) * (∑ j, y j * Function.update n i x j +
        z * (1 - ∑ j, Function.update n i x j) - Cv) +
        ∑ j, lam' j * ((1 - s) * Function.update n i x j +
          q ((∑ k, v' k) / (1 - ∑ k, Function.update n i x k)) * v' j - n'' j))
      (-lam i + β ^ (t + 1) * (y i - z) + lam' i * (1 - s) +
        q' * ((∑ k, v' k) / (1 - ∑ k, n k)) / (1 - ∑ k, n k) * ∑ j, lam' j * v' j) (n i) := by
  set N := ∑ k, n k
  set V := ∑ k, v' k
  have h1N : (1 - N) ≠ 0 := sub_ne_zero.2 (Ne.symm hn)
  have hfun : (fun x ↦ -lam i * x + β ^ (t + 1) * (∑ j, y j * Function.update n i x j +
        z * (1 - ∑ j, Function.update n i x j) - Cv) +
        ∑ j, lam' j * ((1 - s) * Function.update n i x j +
          q (V / (1 - ∑ k, Function.update n i x k)) * v' j - n'' j)) =
      fun x ↦ -lam i * x + β ^ (t + 1) * (∑ j, (fun j y' ↦ y j * y') j (Function.update n i x j) +
        z * (1 - ∑ j, (fun _ y' ↦ y') j (Function.update n i x j)) - Cv) +
        (∑ j, (fun j y' ↦ lam' j * (1 - s) * y') j (Function.update n i x j) +
          q (V / (1 - ∑ j, (fun _ y' ↦ y') j (Function.update n i x j))) *
            ∑ j, lam' j * v' j - ∑ j, lam' j * n'' j) := by
    funext x
    have e : ∑ j, lam' j * ((1 - s) * Function.update n i x j +
          q (V / (1 - ∑ k, Function.update n i x k)) * v' j - n'' j) =
        ∑ j, lam' j * (1 - s) * Function.update n i x j +
          q (V / (1 - ∑ k, Function.update n i x k)) * ∑ j, lam' j * v' j -
            ∑ j, lam' j * n'' j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e]
  rw [hfun]
  have hY := het_update_deriv (fun j y' ↦ y j * y') n i ((hasDerivAt_id' (n i)).const_mul (y i))
  have hS := het_update_deriv (fun _ y' ↦ y') n i (hasDerivAt_id' (n i))
  have hL := het_update_deriv (fun j y' ↦ lam' j * (1 - s) * y') n i
    ((hasDerivAt_id' (n i)).const_mul (lam' i * (1 - s)))
  have hden : HasDerivAt (fun x ↦ V / (1 - ∑ j, (fun _ y' ↦ y') j (Function.update n i x j)))
      (V * (1 / (1 - N) ^ 2)) (n i) := by
    have h0 := (hS.const_sub 1).inv (by simpa [Function.update_eq_self] using h1N)
    have h1 := h0.const_mul V
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    · simp only [Function.update_eq_self, neg_neg]; rfl
    · simp [div_eq_mul_inv]
  have hq' : HasDerivAt q q' (V / (1 - ∑ j, (fun _ y' ↦ y') j (Function.update n i (n i) j))) := by
    simpa [Function.update_eq_self] using hq
  have hqc := (hq'.comp (n i) hden).mul_const (∑ j, lam' j * v' j)
  have h1 := (hasDerivAt_id' (n i)).const_mul (-lam i)
  have h2 := ((hY.add ((hS.const_sub 1).const_mul z)).sub_const Cv).const_mul (β ^ (t + 1))
  have h3 := (hL.add hqc).sub_const (∑ j, lam' j * n'' j)
  refine ((h1.add h2).add h3).congr_deriv ?_
  field_simp
  ring

/-- LS, (29.4.13), p. 1222: subtracting (29.4.11) for `j` from (29.4.11) for `i`,
`λᵢ − λⱼ = βᵗ[Cᵢ′ − Cⱼ′]/q(θ)`. Footnote 1's extra multipliers enter both conditions equally as
the common term `κ` and drop out. -/
theorem eq_29_4_13 {β q κ Ci Cj li lj : ℝ} (t : ℕ) (hq : 0 < q)
    (hi : -β ^ t * Ci + li * q + κ = 0) (hj : -β ^ t * Cj + lj * q + κ = 0) :
    li - lj = β ^ t * (Ci - Cj) / q := by
  rw [eq_div_iff hq.ne']
  linear_combination hi - hj

/-- LS, (29.4.14), p. 1222: at a stationary solution (`λₜ = βᵗλ`), subtracting (29.4.12) for `j`
from (29.4.12) for `i` and using (29.4.13): `yᵢ − yⱼ = (r + s)/q [Cᵢ′ − Cⱼ′]`, `β = 1/(1 + r)`.
Common terms `κ` (the aggregate term of (29.4.12), or footnote 1's multipliers) drop out. -/
theorem eq_29_4_14 {r s z q κ yi yj Ci Cj li lj : ℝ} (hr : 0 < 1 + r) (hq : 0 < q)
    (h13 : li - lj = (Ci - Cj) / q)
    (hi : -li + 1 / (1 + r) * (yi - z) + 1 / (1 + r) * li * (1 - s) + κ = 0)
    (hj : -lj + 1 / (1 + r) * (yj - z) + 1 / (1 + r) * lj * (1 - s) + κ = 0) :
    yi - yj = (r + s) / q * (Ci - Cj) := by
  have hd : (li - lj) * (r + s) = yi - yj := by
    have := hr.ne'
    have h := sub_eq_zero.2 (hi.trans hj.symm)
    field_simp at h
    linear_combination (-1 : ℝ) * h
  rw [← hd, h13]
  field_simp

/-- LS, p. 1222: the equilibrium relative condition (29.4.8) and the efficient one (29.4.14),
for the same `θ` and marginal costs, agree for job types with `yᵢ ≠ yⱼ` **iff `φ = 0`**. -/
theorem het_mix_iff {r s φ q yi yj Ci Cj : ℝ} (hrs : 0 < r + s) (hq : 0 < q) (hφ1 : φ < 1)
    (hy : yi ≠ yj) (h8 : yi - yj = (r + s) / ((1 - φ) * q) * (Ci - Cj)) :
    yi - yj = (r + s) / q * (Ci - Cj) ↔ φ = 0 := by
  have h1φ : 0 < 1 - φ := by linarith
  have hC : Ci - Cj ≠ 0 := by
    intro h; rw [h, mul_zero, sub_eq_zero] at h8; exact hy h8
  constructor
  · intro h14
    rw [h8] at h14
    have : (r + s) / ((1 - φ) * q) = (r + s) / q := mul_right_cancel₀ hC h14
    rw [div_eq_div_iff (by positivity) hq.ne'] at this
    have : (r + s) * q * φ = 0 := by linear_combination this
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  · rintro rfl
    rw [h8, sub_zero, one_mul]

/-- LS, p. 1222: with `φ > 0` the decentralised economy compresses marginal-cost differences:
for given output differences, `Cᵢ′ − Cⱼ′` in equilibrium (29.4.8) is `(1 − φ)` times its efficient
value (29.4.14), hence strictly smaller in absolute value when `yᵢ ≠ yⱼ`. -/
theorem het_mix_compressed {r s φ q yi yj Ce Cp : ℝ} (hrs : 0 < r + s) (hq : 0 < q)
    (hφ0 : 0 < φ) (hφ1 : φ < 1) (hy : yi ≠ yj)
    (h8 : yi - yj = (r + s) / ((1 - φ) * q) * Ce) (h14 : yi - yj = (r + s) / q * Cp) :
    Ce = (1 - φ) * Cp ∧ |Ce| < |Cp| := by
  have h1φ : 0 < 1 - φ := by linarith
  have hCe : Ce = (1 - φ) * Cp := by
    have := h8.symm.trans h14
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) hq.ne'] at this
    have h' : (r + s) * q * Ce = (r + s) * q * ((1 - φ) * Cp) := by linear_combination this
    exact mul_left_cancel₀ (by positivity) h'
  refine ⟨hCe, ?_⟩
  have hCp : Cp ≠ 0 := by
    intro h; rw [h, mul_zero, sub_eq_zero] at h14; exact hy h14
  rw [hCe, abs_mul, abs_of_pos h1φ]
  have := abs_pos.2 hCp
  nlinarith

omit [DecidableEq ι] in
/-- LS, (29.4.15), p. 1223: multiplying (29.4.11) by `vᵢ` and summing,
`∑ᵢλᵢvᵢ = βᵗ∑ᵢvᵢCᵢ′/(q(θ) + q′(θ)θ)`, `θ = ∑vᵢ/(1 − ∑nᵢ)`. -/
theorem eq_29_4_15 {β q q' θ N : ℝ} (t : ℕ) {v lam Cp : ι → ℝ} (hN : N ≠ 1)
    (hθ : θ = (∑ i, v i) / (1 - N)) (hden : q + q' * θ ≠ 0)
    (h11 : ∀ i, -β ^ t * Cp i + lam i * q + q' / (1 - N) * ∑ j, lam j * v j = 0) :
    ∑ i, lam i * v i = β ^ t * (∑ i, v i * Cp i) / (q + q' * θ) := by
  have h1N : (1 - N) ≠ 0 := sub_ne_zero.2 (Ne.symm hN)
  have hsum : ∑ i, v i * (-β ^ t * Cp i + lam i * q + q' / (1 - N) * ∑ j, lam j * v j) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [h11 i, mul_zero]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have e1 : ∑ i, v i * (-β ^ t * Cp i) = -β ^ t * ∑ i, v i * Cp i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have e2 : ∑ i, v i * (lam i * q) = q * ∑ i, lam i * v i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e1, e2] at hsum
  rw [eq_div_iff hden, hθ]
  linear_combination hsum

/-- LS, (29.4.16), p. 1223: at a stationary solution, multiplying (29.4.12) by `vᵢ`, summing and
using (29.4.15), with `q′θ = −αq`: `∑ᵢvᵢ(yᵢ − z) = (r + s + αθq)/((1 − α)q) ∑ᵢvᵢCᵢ′`. -/
theorem eq_29_4_16 {r s α z θ q q' L Y X : ℝ} (hr : 0 < 1 + r) (hα1 : α < 1) (hq : 0 < q)
    (hel : q' * θ = -α * q) (h15 : L = X / (q + q' * θ))
    (h12 : -L + 1 / (1 + r) * (Y - z * 0) + 1 / (1 + r) * L * (1 - s) +
      1 / (1 + r) * q' * θ * θ * L = 0) :
    Y = (r + s + α * θ * q) / ((1 - α) * q) * X := by
  have h1α : 0 < 1 - α := by linarith
  rw [hel] at h15
  have hL : L = X / ((1 - α) * q) := by rw [h15]; ring_nf
  have := hr.ne'
  have h12' : (1 + r) * L = Y + L * (1 - s) + q' * θ * θ * L := by
    field_simp at h12; linear_combination (-1 : ℝ) * h12
  rw [hel] at h12'
  have hY : Y = L * (r + s + α * θ * q) := by linarith
  rw [hY, hL]
  field_simp

/-- LS, p. 1223: the equilibrium aggregate condition (29.4.9) and the efficient one (29.4.16)
hold together (for the same `θ`, `∑vᵢCᵢ′ > 0`) **iff `φ = α`**. -/
theorem het_total_iff {r s φ α θ q X Y : ℝ} (hrs : 0 < r + s) (hθ : 0 < θ) (hq : 0 < q)
    (hX : 0 < X) (hφ1 : φ < 1) (hα1 : α < 1)
    (h9 : Y = (r + s + φ * θ * q) / ((1 - φ) * q) * X) :
    Y = (r + s + α * θ * q) / ((1 - α) * q) * X ↔ φ = α := by
  constructor
  · intro h16
    refine mp_hosios (y := Y) (z := 0) hrs hX hθ hq hφ1 hα1 ?_ ?_
    · rw [sub_zero, h9]; ring
    · rw [sub_zero, h16]; ring
  · rintro rfl; exact h9

/-- LS, p. 1224, **Davis's tension**: with `α > 0` and two job types with `yᵢ ≠ yⱼ`, no bargaining
weight makes both the mix ((29.4.8) = (29.4.14)) and the total ((29.4.9) = (29.4.16))
efficient: the first needs `φ = 0`, the second `φ = α`. -/
theorem het_tension {φ α : ℝ} (hα : 0 < α) (hmix : φ = 0) (htot : φ = α) : False := by
  rw [hmix] at htot; exact hα.ne htot

omit [Fintype ι] [DecidableEq ι] in
/-- LS, footnote 1, p. 1223: with total vacancies and employment held at sustainable values
`(v, n)`, `sn = q(v/(1 − n))v`, the constrained planner's first-order conditions differ from
(29.4.11)-(29.4.12) only by multipliers common to all `i`, so differences of them give (29.4.13)
and (29.4.14) again; hence when the decentralised `(v, n)` is taken as given, equilibrium
condition (29.4.8) satisfies efficiency condition (29.4.14) exactly when `φ = 0`. -/
theorem footnote_29_1 {r s z q φ : ℝ} {β κ₁ κ₂ : ℝ} (t : ℕ) (hr : 0 < 1 + r) (hq : 0 < q)
    (hβ : β = 1 / (1 + r)) {y Cp lam : ι → ℝ}
    (h11 : ∀ i, -β ^ t * Cp i + β ^ t * lam i * q + β ^ t * κ₁ = 0)
    (h12 : ∀ i, -lam i + β * (y i - z) + β * lam i * (1 - s) + β * κ₂ = 0) (i j : ι) :
    y i - y j = (r + s) / q * (Cp i - Cp j) ∧
      (y i - y j = (r + s) / ((1 - φ) * q) * (Cp i - Cp j) → y i ≠ y j → φ < 1 →
        (r + s ≠ 0) → φ = 0) := by
  have hb : 0 < β ^ t := by rw [hβ]; positivity
  have h13 : lam i - lam j = (Cp i - Cp j) / q := by
    rw [eq_div_iff hq.ne']
    have := h11 i
    have := h11 j
    have : β ^ t * ((lam i - lam j) * q - (Cp i - Cp j)) = 0 := by
      linear_combination h11 i - h11 j
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hb.ne')
  have h14 := eq_29_4_14 (yi := y i) (yj := y j) (z := z) (s := s) (li := lam i) (lj := lam j)
    (κ := κ₂ * β) hr hq h13 (by rw [← hβ]; linear_combination h12 i)
    (by rw [← hβ]; linear_combination h12 j)
  refine ⟨h14, fun h8 hy hφ1 hrs ↦ ?_⟩
  have h1φ : 0 < 1 - φ := by linarith
  have hC : Cp i - Cp j ≠ 0 := by
    intro h; rw [h, mul_zero, sub_eq_zero] at h14; exact hy h14
  have := h8.symm.trans h14
  have h' : (r + s) / ((1 - φ) * q) = (r + s) / q := mul_right_cancel₀ hC this
  rw [div_eq_div_iff (by positivity) hq.ne'] at h'
  have : (r + s) * q * φ = 0 := by linear_combination h'
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hrs hq.ne')

omit [DecidableEq ι] in
/-- LS, footnote 2, p. 1223: with the mix forever fixed, `vᵢ = γᵢv`, `nᵢ = γᵢn` (`∑γᵢ = 1`), the
constraints (29.4.10b) add up to the one-type constraint `n′ = (1 − s)n + q(v/(1 − n))v`, the
vacancy cost `∑ᵢCᵢ(γᵢv)` has derivative `∑ᵢγᵢCᵢ′(γᵢv)`, and the stationary condition
`∑ⱼyⱼγⱼ − z = (r + s + αθq)/((1 − α)q) ∑ⱼγⱼCⱼ′(γⱼv)` multiplied by `v` is (29.4.16) for
`vᵢ = γᵢv`. -/
theorem footnote_29_2 {s z θ q v n n' r α : ℝ} {γ y : ι → ℝ} {C : ι → ℝ → ℝ} {Cp : ι → ℝ}
    (hγ : ∑ i, γ i = 1) (hC : ∀ i, HasDerivAt (C i) (Cp i) (γ i * v)) :
    (∀ ni : ι → ℝ, (∀ i, ni i = γ i * n') → (∀ i, ni i = (1 - s) * (γ i * n) +
        q * (γ i * v)) → n' = (1 - s) * n + q * v) ∧
      HasDerivAt (fun x ↦ ∑ i, C i (γ i * x)) (∑ i, γ i * Cp i) v ∧
      (∑ j, y j * γ j - z = (r + s + α * θ * q) / ((1 - α) * q) * ∑ j, γ j * Cp j →
        ∑ i, γ i * v * (y i - z) = (r + s + α * θ * q) / ((1 - α) * q) *
          ∑ i, γ i * v * Cp i) := by
  refine ⟨fun ni hni hcon ↦ ?_, ?_, fun h ↦ ?_⟩
  · have := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ (hni i).symm.trans (hcon i)
    simp only [← Finset.sum_mul, hγ, one_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at this
    exact this
  · have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hC i).comp v ((hasDerivAt_id' v).const_mul (γ i))
    refine this.congr_deriv (Finset.sum_congr rfl fun i _ ↦ by ring)
  · have e1 : ∑ i, γ i * v * (y i - z) = v * ∑ j, y j * γ j - v * z * ∑ i, γ i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have e2 : ∑ i, γ i * v * Cp i = v * ∑ j, γ j * Cp j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e1, e2, hγ]
    linear_combination v * h

end LS.SearchMatchingLotteries
