/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NumericalMethods.NQQuadrature
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Sort

/-!
# Gaussian quadrature: existence, positivity and exactness

HM, §14.3.2, p. 799 and §14.4.2, pp. 804–806: "the resulting Gaussian quadrature formulas have
twice the order of the Newton–Cotes formulas"; Gauss–Hermite integration "derives its weights and
nodes from the zeros of the Hermite polynomials". The book cites these facts; following the
proposal (decision 5) we prove them for a general weight.

Setting: a measure `μ` on `ℝ` and a weight `ω` with all moments `∫ yᵏ ω dμ` finite, and the
moment functional positive on nonnegative polynomials (`gqPositive`): `∫ g ω dμ > 0` whenever
`g ≠ 0` and `g ≥ 0` on `ℝ`. Let `φ` be a polynomial of degree `m` orthogonal to all polynomials of
lower degree (`gqOrth`).

* `gq_roots`: `φ` has `m` distinct real zeros (the classical sign-change argument);
* `gq_exact_of_roots`: with nodes the zeros `x₁, …, x_m` of `φ` and weights
  `wᵢ = ∫ ℓᵢ ω dμ` (`gqWeight`, `ℓᵢ` the Lagrange basis), the rule is exact for every polynomial
  of degree `≤ 2m − 1`;
* `gq_weight_pos`: the weights are positive (`wᵢ = ∫ ℓᵢ² ω dμ`);
* `gq_exists`: the `m`-point Gaussian rule exists, with increasing nodes, the zeros of `φ`,
  positive weights, and it is a Gaussian rule in the sense of Miao's `nqIsGaussRule`;
* `gq_not_exact`: no `m`-point rule is exact for all polynomials of degree `2m`;
* `gq_positive_of_Ioo`: the positivity hypothesis holds whenever `ω ≥ 0`, `ω > 0` on an open
  interval charged by `μ` like Lebesgue measure (used for Gauss–Hermite and Gauss–Chebyshev).
-/

namespace HM.DifferentiationIntegration

open Polynomial MeasureTheory Finset

/-- The moment functional is positive: `∫ g ω dμ > 0` for every nonzero polynomial `g ≥ 0`. -/
def gqPositive (μ : Measure ℝ) (ω : ℝ → ℝ) : Prop :=
  ∀ g : ℝ[X], g ≠ 0 → (∀ y, 0 ≤ g.eval y) → 0 < ∫ y, g.eval y * ω y ∂μ

/-- `φ` is orthogonal (for `ω dμ`) to every polynomial of lower degree. -/
def gqOrth (μ : Measure ℝ) (ω : ℝ → ℝ) (φ : ℝ[X]) : Prop :=
  ∀ q : ℝ[X], q.natDegree < φ.natDegree → ∫ y, φ.eval y * q.eval y * ω y ∂μ = 0

/-- The Gaussian weights `wᵢ = ∫ ℓᵢ ω dμ`, `ℓᵢ` the Lagrange basis on the nodes `x`. -/
noncomputable def gqWeight {m : ℕ} (μ : Measure ℝ) (ω : ℝ → ℝ) (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∫ y, (Lagrange.basis univ x i).eval y * ω y ∂μ

variable {μ : Measure ℝ} {ω : ℝ → ℝ}

/-- With all moments finite, `p ω` is integrable for every polynomial `p`. -/
theorem gq_integrable (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ) (p : ℝ[X]) :
    Integrable (fun y => p.eval y * ω y) μ := by
  have e : (fun y => p.eval y * ω y) =
      fun y => ∑ k ∈ range (p.natDegree + 1), p.coeff k * (y ^ k * ω y) := by
    funext y
    rw [eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun k _ => (hI k).const_mul _

/-- A polynomial without real roots has constant sign. -/
theorem gq_const_sign {g : ℝ[X]} (hg : ∀ y, g.eval y ≠ 0) (y : ℝ) : 0 < g.eval y * g.eval 0 := by
  by_contra hle
  push Not at hle
  have h0 : (0 : ℝ) ∈ Set.uIcc (g.eval y) (g.eval 0) := by
    rcases mul_nonpos_iff.mp hle with h | h
    · exact Set.mem_uIcc.mpr (Or.inr ⟨h.2, h.1⟩)
    · exact Set.mem_uIcc.mpr (Or.inl ⟨h.1, h.2⟩)
  obtain ⟨z, -, hz⟩ := intermediate_value_uIcc (g.continuous.continuousOn) h0
  exact hg z hz

/-- `∏_{r} (y − r)^{c_r} · ∏_{r, c_r odd} (y − r) ≥ 0`: every exponent becomes even. -/
theorem gq_even_prod_nonneg (T : Finset ℝ) (c : ℝ → ℕ) (y : ℝ) :
    0 ≤ (∏ r ∈ T, (y - r) ^ c r) * ∏ r ∈ T.filter (fun r => Odd (c r)), (y - r) := by
  rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_nonneg fun r _ => ?_
  split_ifs with h
  · rw [← pow_succ]; exact (h.add_one).pow_nonneg _
  · rw [mul_one]; exact (Nat.not_odd_iff_even.mp h).pow_nonneg _

/-- HM, p. 804 (cited): a polynomial `φ ≠ 0` orthogonal to all polynomials of lower degree, for a
positive moment functional, has `deg φ` distinct real zeros: its roots are simple and there are
`deg φ` of them. -/
theorem gq_roots (hpos : gqPositive μ ω) {φ : ℝ[X]} (hφ : φ ≠ 0) (horth : gqOrth μ ω φ) :
    φ.roots.Nodup ∧ Multiset.card φ.roots = φ.natDegree := by
  classical
  obtain ⟨g, hfac, -, hg0⟩ := exists_prod_multiset_X_sub_C_mul φ
  have hgnz : g ≠ 0 := by rintro rfl; rw [mul_zero] at hfac; exact hφ hfac.symm
  have hgne : ∀ y, g.eval y ≠ 0 := by
    intro y hy
    have : y ∈ g.roots := (mem_roots hgnz).mpr hy
    rw [hg0] at this
    simp at this
  set c := g.eval 0 with hc
  have hc0 : c ≠ 0 := hgne 0
  set T := φ.roots.toFinset with hT
  set S := T.filter (fun r => Odd (φ.roots.count r)) with hS
  set s : ℝ[X] := ∏ r ∈ S, (X - C r) with hs
  have hsdeg : s.natDegree = S.card := natDegree_finsetProd_X_sub_C_eq_card S id
  have hsne : s ≠ 0 := (monic_prod_of_monic _ _ fun r _ => monic_X_sub_C r).ne_zero
  have hprod : ∀ y, (φ.roots.map fun a => X - C a).prod.eval y =
      ∏ r ∈ T, (y - r) ^ φ.roots.count r := by
    intro y
    rw [eval_multiset_prod, Multiset.map_map, Finset.prod_multiset_map_count]
    simp [hT]
  have hnonneg : ∀ y, 0 ≤ (φ * (s * C c)).eval y := by
    intro y
    rw [← hfac]
    simp only [eval_mul, eval_C, hs, eval_prod, eval_sub, eval_X]
    rw [hprod y]
    have h1 := gq_even_prod_nonneg T (fun r => φ.roots.count r) y
    have h2 := gq_const_sign hgne y
    rw [← hc] at h2
    have : (∏ r ∈ T, (y - r) ^ φ.roots.count r) * g.eval y * ((∏ r ∈ S, (y - r)) * c) =
        ((∏ r ∈ T, (y - r) ^ φ.roots.count r) * ∏ r ∈ S, (y - r)) * (g.eval y * c) := by ring
    rw [this]
    exact mul_nonneg h1 h2.le
  have hne : φ * (s * C c) ≠ 0 := mul_ne_zero hφ (mul_ne_zero hsne (C_ne_zero.mpr hc0))
  have hcard : φ.natDegree ≤ S.card := by
    by_contra hlt
    push Not at hlt
    have hdeg : (s * C c).natDegree < φ.natDegree := by
      rw [natDegree_mul_C hc0, hsdeg]; exact hlt
    have h0 := horth (s * C c) hdeg
    have hp := hpos _ hne hnonneg
    simp only [eval_mul, eval_C] at hp
    have e : ∀ y, φ.eval y * ((s * C c).eval y) * ω y = φ.eval y * (s.eval y * c) * ω y := by
      intro y; simp
    simp_rw [e] at h0
    linarith
  have h1 : S.card ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
  have h2 : T.card ≤ Multiset.card φ.roots := Multiset.toFinset_card_le _
  have h3 : Multiset.card φ.roots ≤ φ.natDegree := card_roots' φ
  refine ⟨Multiset.toFinset_card_eq_card_iff_nodup.mp (by rw [← hT]; omega), by omega⟩

/-- HM, p. 799 (Gaussian quadrature is exact to degree `2m − 1`): if `φ` has degree `m`, is
orthogonal to lower degrees, and `x₁, …, x_m` are distinct zeros of `φ`, then
`∫ p ω dμ = ∑ᵢ wᵢ p(xᵢ)` with `wᵢ = ∫ ℓᵢ ω dμ`, for every polynomial `p` of degree `< 2m`. -/
theorem gq_exact_of_roots (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ) {m : ℕ}
    {φ : ℝ[X]} (hdeg : φ.natDegree = m) (horth : gqOrth μ ω φ) {x : Fin m → ℝ}
    (hx : Function.Injective x) (hroot : ∀ i, φ.eval (x i) = 0) {p : ℝ[X]}
    (hp : p.natDegree < 2 * m) :
    ∫ y, p.eval y * ω y ∂μ = ∑ i, gqWeight μ ω x i * p.eval (x i) := by
  classical
  have hm : 0 < m := by omega
  have hφ : φ ≠ 0 := by rintro rfl; simp at hdeg; omega
  have hlc : φ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hφ
  set g : ℝ[X] := φ * C φ.leadingCoeff⁻¹ with hg
  have hgm : g.Monic := monic_mul_leadingCoeff_inv hφ
  have hgdeg : g.natDegree = m := by rw [hg, natDegree_mul_C (inv_ne_zero hlc), hdeg]
  set r := p %ₘ g with hr
  set d := p /ₘ g with hd
  have hpd : p = r + g * d := (modByMonic_add_div p g).symm
  have hddeg : d.natDegree < φ.natDegree := by
    rw [hd, natDegree_divByMonic p hgm, hgdeg, hdeg]; omega
  have hrdeg : r.degree < #(univ : Finset (Fin m)) := by
    rw [card_univ, Fintype.card_fin]
    have := degree_modByMonic_lt p hgm
    rwa [degree_eq_natDegree hgm.ne_zero, hgdeg] at this
  have hinj : Set.InjOn x (univ : Finset (Fin m)) := hx.injOn
  have hint := Lagrange.eq_interpolate hinj hrdeg
  have hrsum : ∀ y, r.eval y = ∑ i, r.eval (x i) * (Lagrange.basis univ x i).eval y := by
    intro y
    conv_lhs => rw [hint]
    rw [Lagrange.interpolate_apply, eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_mul, eval_C]
  have hgd : ∫ y, (g * d).eval y * ω y ∂μ = 0 := by
    have e : ∀ y, (g * d).eval y * ω y = φ.leadingCoeff⁻¹ * (φ.eval y * d.eval y * ω y) := by
      intro y; simp only [hg, eval_mul, eval_C]; ring
    simp_rw [e]
    rw [integral_const_mul, horth d hddeg, mul_zero]
  have hrI : ∫ y, r.eval y * ω y ∂μ = ∑ i, gqWeight μ ω x i * r.eval (x i) := by
    have e : ∀ y, r.eval y * ω y =
        ∑ i, r.eval (x i) * ((Lagrange.basis univ x i).eval y * ω y) := by
      intro y; rw [hrsum y, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => (gq_integrable hI _).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, gqWeight, mul_comm]
  have hval : ∀ i, p.eval (x i) = r.eval (x i) := by
    intro i
    rw [hpd, eval_add, eval_mul, hg, eval_mul, hroot i]
    ring
  have e : ∀ y, p.eval y * ω y = r.eval y * ω y + (g * d).eval y * ω y := by
    intro y; rw [hpd, eval_add]; ring_nf
  simp_rw [e]
  rw [integral_add (gq_integrable hI r) (gq_integrable hI _), hgd, add_zero, hrI]
  exact Finset.sum_congr rfl fun i _ => by rw [hval]

/-- HM, p. 799 (positive weights): under positivity, the Gaussian weights are positive; indeed
`wᵢ = ∫ ℓᵢ² ω dμ`. -/
theorem gq_weight_pos (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ) (hpos : gqPositive μ ω)
    {m : ℕ} {φ : ℝ[X]} (hdeg : φ.natDegree = m) (horth : gqOrth μ ω φ) {x : Fin m → ℝ}
    (hx : Function.Injective x) (hroot : ∀ i, φ.eval (x i) = 0) (i : Fin m) :
    0 < gqWeight μ ω x i := by
  classical
  have hinj : Set.InjOn x (univ : Finset (Fin m)) := hx.injOn
  set ℓ := Lagrange.basis univ x i with hℓ
  have hℓdeg : ℓ.natDegree = m - 1 := by
    rw [hℓ, Lagrange.natDegree_basis hinj (mem_univ i), card_univ, Fintype.card_fin]
  have hsq : (ℓ ^ 2).natDegree < 2 * m := by
    have : 0 < m := Fin.pos i
    rw [natDegree_pow, hℓdeg]; omega
  have hex := gq_exact_of_roots hI hdeg horth hx hroot hsq
  have hsum : ∑ j, gqWeight μ ω x j * (ℓ ^ 2).eval (x j) = gqWeight μ ω x i := by
    rw [Finset.sum_eq_single i]
    · rw [eval_pow, hℓ, Lagrange.eval_basis_self hinj (mem_univ i)]; ring
    · intro j _ hji
      rw [eval_pow, hℓ, Lagrange.eval_basis_of_ne hji.symm (mem_univ j)]; ring
    · intro h; exact absurd (mem_univ i) h
  rw [← hsum, ← hex]
  refine hpos _ (pow_ne_zero 2 (Lagrange.basis_ne_zero hinj (mem_univ i))) fun y => ?_
  rw [eval_pow]; positivity

/-- HM, p. 799 and p. 804 (existence of the `m`-point Gaussian rule): for a positive moment
functional and `φ` of degree `m` orthogonal to lower degrees, there are increasing nodes
`x₁ < ⋯ < x_m`, the zeros of `φ`, with positive weights, forming a Gaussian rule (exact for
degree `≤ 2m − 1`). -/
theorem gq_exists (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ) (hpos : gqPositive μ ω)
    {m : ℕ} {φ : ℝ[X]} (hφ : φ ≠ 0) (hdeg : φ.natDegree = m) (horth : gqOrth μ ω φ) :
    ∃ x : Fin m → ℝ, StrictMono x ∧ (∀ i, φ.eval (x i) = 0) ∧ (∀ i, 0 < gqWeight μ ω x i) ∧
      Miao.NumericalMethods.nqIsGaussRule μ ω (gqWeight μ ω x) x := by
  classical
  obtain ⟨hnd, hcard⟩ := gq_roots hpos hφ horth
  have hT : φ.roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup hnd, hcard, hdeg]
  set x : Fin m → ℝ := fun i => φ.roots.toFinset.orderEmbOfFin hT i with hxdef
  have hmono : StrictMono x := (φ.roots.toFinset.orderEmbOfFin hT).strictMono
  have hroot : ∀ i, φ.eval (x i) = 0 := by
    intro i
    have hm := Finset.orderEmbOfFin_mem φ.roots.toFinset hT i
    rw [Multiset.mem_toFinset, mem_roots hφ] at hm
    exact hm
  refine ⟨x, hmono, hroot, gq_weight_pos hI hpos hdeg horth hmono.injective hroot, ?_⟩
  intro k hk
  refine ⟨hI k, ?_⟩
  have h := gq_exact_of_roots hI hdeg horth hmono.injective hroot (p := X ^ k)
    (by rw [natDegree_X_pow]; exact hk)
  simp only [eval_pow, eval_X] at h
  rw [h, Miao.NumericalMethods.nqQuad]

/-- HM, p. 799 (the degree `2m − 1` cannot be raised): for a positive moment functional, no
`m`-point rule is exact for all polynomials of degree `2m`; the witness is `∏ᵢ (X − xᵢ)²`. -/
theorem gq_not_exact (hpos : gqPositive μ ω) {m : ℕ} (w x : Fin m → ℝ) :
    ∃ p : ℝ[X], p.natDegree = 2 * m ∧ ∫ y, p.eval y * ω y ∂μ ≠ ∑ i, w i * p.eval (x i) := by
  set q : ℝ[X] := ∏ i, (X - C (x i)) with hq
  have hqm : q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)
  refine ⟨q ^ 2, ?_, ?_⟩
  · rw [natDegree_pow, hq, natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin]
  · have hz : ∑ i, w i * (q ^ 2).eval (x i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [eval_pow, hq, eval_prod, Finset.prod_eq_zero (mem_univ i) (by simp)]
      ring
    rw [hz]
    refine (hpos _ (pow_ne_zero 2 hqm.ne_zero) fun y => ?_).ne'
    rw [eval_pow]; positivity

/-- The positivity hypothesis holds when `ω ≥ 0`, `ω > 0` on an open interval `(c, d)`, all
moments are finite, and `μ` charges `(c, d)` at least like Lebesgue measure. -/
theorem gq_positive_of_Ioo (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ)
    (hω : ∀ y, 0 ≤ ω y) {c d : ℝ} (hcd : c < d) (hωpos : ∀ y ∈ Set.Ioo c d, 0 < ω y)
    (hμ : ∀ A : Set ℝ, volume (A ∩ Set.Ioo c d) ≤ μ A) : gqPositive μ ω := by
  intro g hg hg0
  have hF : 0 ≤ fun y => g.eval y * ω y := fun y => mul_nonneg (hg0 y) (hω y)
  rw [integral_pos_iff_support_of_nonneg hF (gq_integrable hI g)]
  set Z : Set ℝ := {y | IsRoot g y} with hZ
  have hZf : Z.Finite := finite_setOfPred_isRoot hg
  have hsub : Set.Ioo c d \ Z ⊆ Function.support (fun y => g.eval y * ω y) ∩ Set.Ioo c d := by
    intro y hy
    refine ⟨?_, hy.1⟩
    rw [Function.mem_support]
    exact mul_ne_zero (fun h => hy.2 h) (hωpos y hy.1).ne'
  have hvol : volume (Set.Ioo c d \ Z) = volume (Set.Ioo c d) :=
    measure_sdiff_null (hZf.measure_zero volume)
  have hpos' : 0 < volume (Set.Ioo c d \ Z) := by
    rw [hvol, Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  exact hpos'.trans_le ((measure_mono hsub).trans (hμ _))

end HM.DifferentiationIntegration
