/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSIncentivesInsurance.Profits
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# `P(v)` is strictly concave and continuously differentiable (LS §21.3.5)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., §21.3.5, pp. 889–890.

On the piece `v₀ ∈ [w_m, w_{m+1})` (the book's `[w_{k−1}, w_k)` with `m = k − 1`) the `m` lowest
record states receive `c̃(v₀) = u⁻¹(Φ(v₀))` (21.3.32)–(21.3.33), and the moneylender's profit is
`P(v₀) = [Aₘ − F m c̃(v₀) + Σ_{j > m} Πⱼ (yⱼ − cⱼ + βP(wⱼ))]/(1 − βF m)` (`cv_P`). With
`g = u⁻¹` strictly convex and differentiable (`u` strictly concave and increasing):
* (21.3.34): `c̃` has derivative `(1 − βF m)/F m · g'(Φ(v₀)) > 0` and is strictly convex;
* (21.3.35): `P` has derivative `−g'(Φ(v₀)) < 0` and is strictly concave on the piece;
* the piece formula solves the profit equation of (21.3.4) at the contract (`cv_P_spec`);
* (21.3.36) at the kinks: `c̃` is continuous, `P` is continuous (both piece formulas equal
  `P(w_k)` of (21.3.28)), and the one-sided derivatives agree, `−g'(u(c_k))`: `P` is `C¹`.

The book's statement that `c̃''` and `P''` have the signs (21.3.34b), (21.3.35b) is replaced by
strict convexity of `c̃` and strict concavity of `P` (no second derivative of `u⁻¹` is assumed).
-/

namespace LS.IncentivesInsurance

open Finset

/-- LS, (21.3.33), p. 889: `c̃(v₀) = u⁻¹[Φ(v₀)]`, with `g = u⁻¹`. -/
noncomputable def cv_ct (β : ℝ) (p Y : ℕ → ℝ) (vaut : ℝ) (S m : ℕ) (g : ℝ → ℝ) (v : ℝ) : ℝ :=
  g (os_Phi β p Y vaut S m v)

/-- LS, p. 889: the profit on the piece where the `m` lowest states receive `c̃(v₀)`:
`P(v₀) = [Aₘ − F m c̃(v₀) + Σ_{j > m} Πⱼ (yⱼ − cⱼ + βP(wⱼ))]/(1 − βF m)`. -/
noncomputable def cv_P (β : ℝ) (p y c : ℕ → ℝ) (Y : ℕ → ℝ) (vaut : ℝ) (S m : ℕ) (g : ℝ → ℝ)
    (v : ℝ) : ℝ :=
  (pr_A p y m - os_cum p m * cv_ct β p Y vaut S m g v +
    ∑ j ∈ Ioc m S, p j * (y j - c j + β * pr_P β p y c S j)) / (1 - β * os_cum p m)

/-- `Φ` is affine with slope `(1 − βF m)/F m`. -/
theorem cv_Phi_hasDerivAt (β : ℝ) (p Y : ℕ → ℝ) (vaut : ℝ) (S m : ℕ) (v : ℝ) :
    HasDerivAt (os_Phi β p Y vaut S m) ((1 - β * os_cum p m) / os_cum p m) v := by
  unfold os_Phi
  have := (((hasDerivAt_id v).const_mul (1 - β * os_cum p m)).sub_const
    (∑ j ∈ Ioc m S, p j * (Y j + β * vaut))).div_const (os_cum p m)
  exact this.congr_deriv (by simp)

/-- `Φ(a x + b y) = a Φ(x) + b Φ(y)` for `a + b = 1`. -/
theorem cv_Phi_affine (β : ℝ) (p Y : ℕ → ℝ) (vaut : ℝ) (S m : ℕ) {a b : ℝ} (hab : a + b = 1)
    (x z : ℝ) :
    os_Phi β p Y vaut S m (a * x + b * z) =
      a * os_Phi β p Y vaut S m x + b * os_Phi β p Y vaut S m z := by
  unfold os_Phi
  rw [show b = 1 - a by linarith]
  ring

/-- LS, (21.3.33), p. 889: `u(c̃(v₀)) = Φ(v₀)` when `g` is a right inverse of `u`. -/
theorem eq_21_3_33 {β : ℝ} {p Y : ℕ → ℝ} {vaut : ℝ} {S m : ℕ} {u g : ℝ → ℝ}
    (hug : ∀ x, u (g x) = x) (v : ℝ) :
    u (cv_ct β p Y vaut S m g v) = os_Phi β p Y vaut S m v := hug _

/-- LS, (21.3.34a), p. 889: `c̃'(v₀) = (1 − βF m)/F m · (u⁻¹)'(Φ(v₀)) > 0`. -/
theorem eq_21_3_34a {β : ℝ} {p Y : ℕ → ℝ} {vaut : ℝ} {S m : ℕ} {g dg : ℝ → ℝ} {v : ℝ}
    (hg : HasDerivAt g (dg (os_Phi β p Y vaut S m v)) (os_Phi β p Y vaut S m v))
    (hF : 0 < os_cum p m) (hd : 0 < 1 - β * os_cum p m) (hdg : 0 < dg (os_Phi β p Y vaut S m v)) :
    HasDerivAt (cv_ct β p Y vaut S m g)
        ((1 - β * os_cum p m) / os_cum p m * dg (os_Phi β p Y vaut S m v)) v ∧
      0 < (1 - β * os_cum p m) / os_cum p m * dg (os_Phi β p Y vaut S m v) := by
  refine ⟨?_, mul_pos (div_pos hd hF) hdg⟩
  have := hg.comp v (cv_Phi_hasDerivAt β p Y vaut S m v)
  exact this.congr_deriv (by ring)

/-- LS, (21.3.34b), p. 889: `c̃` is strictly convex in `v₀` (on any set `I` of promised values
that `Φ` maps into a set `E` on which `u⁻¹` is strictly convex). -/
theorem eq_21_3_34b {β : ℝ} {p Y : ℕ → ℝ} {vaut : ℝ} {S m : ℕ} {g : ℝ → ℝ} {I E : Set ℝ}
    (hI : Convex ℝ I) (hg : StrictConvexOn ℝ E g)
    (hmaps : ∀ v ∈ I, os_Phi β p Y vaut S m v ∈ E) (hF : 0 < os_cum p m)
    (hd : 0 < 1 - β * os_cum p m) : StrictConvexOn ℝ I (cv_ct β p Y vaut S m g) := by
  refine ⟨hI, fun x hx z hz hxz a b ha hb hab => ?_⟩
  have hne : os_Phi β p Y vaut S m x ≠ os_Phi β p Y vaut S m z := by
    intro h
    unfold os_Phi at h
    rw [div_left_inj' hF.ne'] at h
    exact hxz (mul_left_cancel₀ hd.ne' (by linarith))
  have := hg.2 (hmaps x hx) (hmaps z hz) hne ha hb hab
  simp only [smul_eq_mul] at this ⊢
  unfold cv_ct
  rw [cv_Phi_affine β p Y vaut S m hab]
  exact this

/-- LS, (21.3.35a), p. 889: `P'(v₀) = −F m/(1 − βF m) · c̃'(v₀) = −(u⁻¹)'(Φ(v₀)) < 0`. -/
theorem eq_21_3_35a {β : ℝ} {p y c Y : ℕ → ℝ} {vaut : ℝ} {S m : ℕ} {g dg : ℝ → ℝ} {v : ℝ}
    (hg : HasDerivAt g (dg (os_Phi β p Y vaut S m v)) (os_Phi β p Y vaut S m v))
    (hF : 0 < os_cum p m) (hd : 0 < 1 - β * os_cum p m) (hdg : 0 < dg (os_Phi β p Y vaut S m v)) :
    HasDerivAt (cv_P β p y c Y vaut S m g) (-dg (os_Phi β p Y vaut S m v)) v ∧
      -dg (os_Phi β p Y vaut S m v) < 0 := by
  refine ⟨?_, by linarith⟩
  have hc := (eq_21_3_34a hg hF hd hdg).1
  have := (((hc.const_mul (os_cum p m)).const_sub (pr_A p y m)).add_const
    (∑ j ∈ Ioc m S, p j * (y j - c j + β * pr_P β p y c S j))).div_const (1 - β * os_cum p m)
  have hd' : 1 - os_cum p m * β ≠ 0 := by
    have : os_cum p m * β = β * os_cum p m := mul_comm _ _
    intro h; linarith
  refine this.congr_deriv ?_
  field_simp

/-- LS, (21.3.35b), p. 890: `P` is strictly concave on the piece. -/
theorem eq_21_3_35b {β : ℝ} {p y c Y : ℕ → ℝ} {vaut : ℝ} {S m : ℕ} {g : ℝ → ℝ} {I E : Set ℝ}
    (hI : Convex ℝ I) (hg : StrictConvexOn ℝ E g)
    (hmaps : ∀ v ∈ I, os_Phi β p Y vaut S m v ∈ E) (hF : 0 < os_cum p m)
    (hd : 0 < 1 - β * os_cum p m) : StrictConcaveOn ℝ I (cv_P β p y c Y vaut S m g) := by
  have hc := eq_21_3_34b (p := p) (Y := Y) (vaut := vaut) (S := S) hI hg hmaps hF hd
  refine ⟨hI, fun x hx z hz hxz a b ha hb hab => ?_⟩
  have h := hc.2 hx hz hxz ha hb hab
  simp only [smul_eq_mul] at h ⊢
  unfold cv_P
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  apply div_lt_div_of_pos_right _ hd
  have hFc := mul_lt_mul_of_pos_left h hF
  rw [show b = 1 - a by linarith] at hFc ⊢
  nlinarith [hFc]

/-- LS, p. 889: the piece formula is the profit (21.3.4) of the contract that awards
`(c̃(v₀), v₀)` to the `m` lowest states and `(cⱼ, wⱼ)` to the others:
`P(v₀) = Σ_{j ≤ m} Πⱼ (yⱼ − c̃(v₀) + βP(v₀)) + Σ_{j > m} Πⱼ (yⱼ − cⱼ + βP(wⱼ))`. -/
theorem cv_P_spec {β : ℝ} {p y c Y : ℕ → ℝ} {vaut : ℝ} {S m : ℕ} {g : ℝ → ℝ}
    (hd : 0 < 1 - β * os_cum p m) (v : ℝ) :
    cv_P β p y c Y vaut S m g v = ∑ j ∈ Ioc 0 m, p j * (y j - cv_ct β p Y vaut S m g v +
      β * cv_P β p y c Y vaut S m g v) +
        ∑ j ∈ Ioc m S, p j * (y j - c j + β * pr_P β p y c S j) := by
  have hs : ∑ j ∈ Ioc 0 m, p j * (y j - cv_ct β p Y vaut S m g v +
      β * cv_P β p y c Y vaut S m g v) = pr_A p y m - os_cum p m * cv_ct β p Y vaut S m g v +
        os_cum p m * β * cv_P β p y c Y vaut S m g v := by
    simp only [pr_A, os_cum, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul]
    ring
  rw [hs]
  have : cv_P β p y c Y vaut S m g v * (1 - β * os_cum p m) =
      pr_A p y m - os_cum p m * cv_ct β p Y vaut S m g v +
        ∑ j ∈ Ioc m S, p j * (y j - c j + β * pr_P β p y c S j) := by
    unfold cv_P; rw [div_mul_cancel₀ _ hd.ne']
  linear_combination this

/-- LS, (21.3.36), p. 890: at the kink `w_k` (`2 ≤ k ≤ S`), `c̃` is continuous —
`c̃` of both adjacent pieces equals `c_k` — and so is `P`: both piece formulas equal the profit
`P(w_k)` of (21.3.28). The consumption numbers satisfy `c_k = u⁻¹(u(c_k))`. -/
theorem eq_21_3_36_value {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p y c : ℕ → ℝ} {u g : ℝ → ℝ}
    {S k : ℕ} (hp : ∀ j ∈ Ioc 0 S, 0 < p j) (hsum : ∑ j ∈ Ioc 0 S, p j = 1) (hk : 2 ≤ k)
    (hkS : k ≤ S) (hck : g (os_uc β p (fun j => u (y j)) k) = c k) :
    let Y := fun j => u (y j)
    let vaut := os_vaut β p y u S
    cv_ct β p Y vaut S (k - 1) g (os_w p Y vaut k) = c k ∧
      cv_ct β p Y vaut S k g (os_w p Y vaut k) = c k ∧
      cv_P β p y c Y vaut S (k - 1) g (os_w p Y vaut k) = pr_P β p y c S k ∧
      cv_P β p y c Y vaut S k g (os_w p Y vaut k) = pr_P β p y c S k := by
  intro Y vaut
  have hp0 : ∀ j ∈ Ioc 0 S, 0 ≤ p j := fun j hj => (hp j hj).le
  have hF0 : 0 < os_cum p (k - 1) := os_cum_pos hp (by omega) (by omega)
  have hF1 : 0 < os_cum p k := os_cum_pos hp (by omega) hkS
  obtain ⟨h36a, h36b⟩ := eq_21_3_36 (β := β) (Y := Y) (vaut := vaut) hsum
    (os_vaut_spec hβ1 p y u S) (by omega) hkS hF0 hF1
  have hc0 : cv_ct β p Y vaut S (k - 1) g (os_w p Y vaut k) = c k := by
    unfold cv_ct; rw [h36a]; exact hck
  have hc1 : cv_ct β p Y vaut S k g (os_w p Y vaut k) = c k := by
    unfold cv_ct; rw [h36b]; exact hck
  have hd0 := pr_denom_pos hβ0 hβ1 hp0 hsum (show k - 1 ≤ S by omega)
  have hd1 := pr_denom_pos hβ0 hβ1 hp0 hsum hkS
  have ht := pr_tail_eq (y := y) (c := c) hβ0 hβ1 hp0 hsum k hkS
  have hP1 : cv_P β p y c Y vaut S k g (os_w p Y vaut k) = pr_P β p y c S k := by
    unfold cv_P
    rw [hc1, ht]
    unfold pr_P
    rw [add_div, mul_div_cancel_left₀ _ hd1.ne']
  refine ⟨hc0, hc1, ?_, hP1⟩
  have hk' : k - 1 + 1 = k := by omega
  have hsplit := pr_sum_Ioc_bot (fun j => p j * (y j - c j + β * pr_P β p y c S j))
    (show k - 1 < S by omega)
  rw [hk'] at hsplit
  have hA : pr_A p y k = pr_A p y (k - 1) + p k * y k := by
    have := sum_Ioc_succ_top (Nat.zero_le (k - 1)) (fun j => p j * y j)
    rw [hk'] at this
    exact this
  have hFk : os_cum p k = os_cum p (k - 1) + p k := by
    have := pr_cum_succ p (k - 1)
    rw [hk'] at this
    exact this
  have hPk : pr_P β p y c S k * (1 - β * os_cum p k) = pr_A p y k - os_cum p k * c k +
      (1 - β * os_cum p k) * pr_K β p y c S k := by
    unfold pr_P; rw [add_mul, div_mul_cancel₀ _ hd1.ne']; ring
  unfold cv_P
  rw [hc0, hsplit, ht, div_eq_iff hd0.ne', hFk]
  rw [hA, hFk] at hPk
  linear_combination -hPk

/-- LS, p. 890: at the kink `w_k`, the derivatives of the two adjacent piece formulas agree:
both equal `−(u⁻¹)'(u(c_k))`. Hence `P` is continuously differentiable. -/
theorem eq_21_3_36_deriv {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {p y c : ℕ → ℝ} {u g dg : ℝ → ℝ}
    {S k : ℕ} (hp : ∀ j ∈ Ioc 0 S, 0 < p j) (hsum : ∑ j ∈ Ioc 0 S, p j = 1) (hk : 2 ≤ k)
    (hkS : k ≤ S) (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : ∀ x, 0 < dg x) :
    let Y := fun j => u (y j)
    let vaut := os_vaut β p y u S
    HasDerivAt (cv_P β p y c Y vaut S (k - 1) g) (-dg (os_uc β p Y k)) (os_w p Y vaut k) ∧
      HasDerivAt (cv_P β p y c Y vaut S k g) (-dg (os_uc β p Y k)) (os_w p Y vaut k) := by
  intro Y vaut
  have hp0 : ∀ j ∈ Ioc 0 S, 0 ≤ p j := fun j hj => (hp j hj).le
  have hF0 : 0 < os_cum p (k - 1) := os_cum_pos hp (by omega) (by omega)
  have hF1 : 0 < os_cum p k := os_cum_pos hp (by omega) hkS
  obtain ⟨h36a, h36b⟩ := eq_21_3_36 (β := β) (Y := Y) (vaut := vaut) hsum
    (os_vaut_spec hβ1 p y u S) (by omega) hkS hF0 hF1
  have hd0 := pr_denom_pos hβ0 hβ1 hp0 hsum (show k - 1 ≤ S by omega)
  have hd1 := pr_denom_pos hβ0 hβ1 hp0 hsum hkS
  have e0 := (eq_21_3_35a (y := y) (c := c) (Y := Y) (vaut := vaut) (S := S)
    (v := os_w p Y vaut k) (hg _) hF0 hd0 (hdg _)).1
  have e1 := (eq_21_3_35a (y := y) (c := c) (Y := Y) (vaut := vaut) (S := S)
    (v := os_w p Y vaut k) (hg _) hF1 hd1 (hdg _)).1
  rw [h36a] at e0
  rw [h36b] at e1
  exact ⟨e0, e1⟩

end LS.IncentivesInsurance
