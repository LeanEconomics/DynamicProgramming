/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.Slope
import NumericalMethods.NISplines
import NumericalMethods.NICubicSpline

/-!
# Spline interpolation

HM, §13.6, pp. 758–762. Nodes `x₀ < x₁ < ⋯ < xₙ`, data `yᵢ`, steps `hᵢ = xᵢ₊₁ − xᵢ`, slopes
`sᵢ = (yᵢ₊₁ − yᵢ)/hᵢ`.

* **Linear splines** (§13.6.1): with `pᵢ(x) = aᵢ + bᵢ(x − xᵢ)`, interpolation at both ends of
  every piece holds exactly when `aᵢ = yᵢ` and `bᵢ = sᵢ` (`spline_linear_coeffs`); the spline is
  continuous and interpolates (`spline_linear_interp`); it preserves monotonicity
  (`spline_linear_monotone`) and convexity (`spline_linear_convex`), and the data of a convex `f`
  have nondecreasing slopes (`spline_slopes_of_convex`).
* **Quadratic splines**: the `3n − 1` conditions on `3n` coefficients (`spline_quadratic_count`)
  leave exactly one free parameter: for every initial slope `b₀ = β` there is exactly one
  quadratic spline (`spline_quadratic_iff`); a slope prescribed at `xₙ` instead also fixes it
  (`spline_quadratic_end_slope`), but slopes at both ends are in general inconsistent
  (`spline_quadratic_both_ends`).
* **Cubic splines** (§13.6.2): `4n − 2` conditions on `4n` coefficients
  (`spline_cubic_count`); in the local form the conditions reduce to the tridiagonal system in
  the `cᵢ` (`spline_cubic_tridiagonal`); existence and uniqueness of the clamped, secant Hermite,
  natural and not-a-knot splines (`spline_cubic_clamped`, `spline_cubic_secant_hermite`,
  `spline_cubic_natural`, `spline_cubic_notAKnot`), the last needing `n ≥ 3`
  (`spline_cubic_notAKnot_two`). The cubic results reuse Miao's `NumericalMethods` (pieces
  written in powers of `x` rather than `x − xᵢ`, which spans the same functions).

Corrections. (1) §13.6.1 states the linear-spline conditions as interpolation at `xᵢ`,
`i = 0, …, n − 1`, and agreement at the `n − 1` interior nodes: `2n − 1` conditions on `2n`
coefficients, which leave the last slope `b_{n−1}` free (`spline_linear_printed_counterexample`).
The missing condition is `p_{n−1}(xₙ) = yₙ`; with it the coefficients are the printed ones. The
coefficient formulas are stated "for `i = 0, 1, …, n`"; they hold for `i = 0, …, n − 1`.
(2) §13.6.2 indexes the pieces `p₀, …, p_{n−1}` but writes the end conditions with `p₁` and
`pₙ` (pieces counted from one).
-/

namespace HM.FunctionApproximation

open Finset Miao.NumericalMethods

/-- HM, §13.6.1, p. 759, the linear-spline conditions as printed: `pᵢ(xᵢ) = yᵢ` for
`i = 0, …, n − 1` and `pᵢ(xᵢ₊₁) = pᵢ₊₁(xᵢ₊₁)` at the `n − 1` interior nodes. -/
def splineLinPrinted (n : ℕ) (x y a b : ℕ → ℝ) : Prop :=
  (∀ i < n, a i = y i) ∧ ∀ i, i + 1 < n → a i + b i * (x (i + 1) - x i) = a (i + 1)

/-- HM, §13.6.1, p. 759, the conditions with the missing one, `p_{n−1}(xₙ) = yₙ`. -/
def splineLinCorrected (n : ℕ) (x y a b : ℕ → ℝ) : Prop :=
  splineLinPrinted n x y a b ∧ (0 < n → a (n - 1) + b (n - 1) * (x n - x (n - 1)) = y n)

/-- **HM, p. 759** (corrected): the conditions determine the linear spline:
`aᵢ = yᵢ` and `bᵢ = (yᵢ₊₁ − yᵢ)/(xᵢ₊₁ − xᵢ)` for `i = 0, …, n − 1`. -/
theorem spline_linear_coeffs {n : ℕ} {x : ℕ → ℝ} (hx : StrictMono x) (y a b : ℕ → ℝ) :
    splineLinCorrected n x y a b ↔ ∀ i < n, a i = y i ∧ b i = ni_slope x y i := by
  have hh : ∀ i, x (i + 1) - x i ≠ 0 := fun i => (sub_pos.mpr (hx (Nat.lt_succ_self i))).ne'
  have key : ∀ i, a i = y i → (a i + b i * (x (i + 1) - x i) = y (i + 1) ↔
      b i = ni_slope x y i) := by
    intro i hai
    rw [ni_slope, eq_div_iff (hh i), hai]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨⟨ha, hc⟩, hend⟩ i hi
    refine ⟨ha i hi, (key i (ha i hi)).mp ?_⟩
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h | h
    · rw [hc i h, ha (i + 1) h]
    · have hi' : i = n - 1 := by omega
      subst hi'
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      exact hend (by omega)
  · intro h
    refine ⟨⟨fun i hi => (h i hi).1, fun i hi => ?_⟩, fun hn => ?_⟩
    · rw [(key i (h i (by omega)).1).mpr (h i (by omega)).2, (h (i + 1) hi).1]
    · have := (key (n - 1) (h (n - 1) (by omega)).1).mpr (h (n - 1) (by omega)).2
      rwa [Nat.sub_add_cancel hn] at this

/-- **HM, p. 759** (correction): the printed conditions do not determine the linear spline. With
one piece on `[0, 1]` and zero data, `p₀ = 0` and `p₀(x) = x` both satisfy them. -/
theorem spline_linear_printed_counterexample :
    splineLinPrinted 1 (fun i => i) (fun _ => 0) (fun _ => 0) (fun _ => 0) ∧
      splineLinPrinted 1 (fun i => i) (fun _ => 0) (fun _ => 0) (fun _ => 1) ∧
      (fun _ : ℕ => (0 : ℝ)) ≠ fun _ => 1 := by
  refine ⟨⟨fun _ _ => rfl, fun i hi => by omega⟩, ⟨fun _ _ => rfl, fun i hi => by omega⟩, ?_⟩
  intro h
  have := congrFun h 0
  norm_num at this

/-- HM, p. 759–760: the linear spline is continuous, interpolates, and on `[xᵢ, xᵢ₊₁]` equals
`aᵢ + bᵢ(x − xᵢ)` with `aᵢ = yᵢ`, `bᵢ = sᵢ`. -/
theorem spline_linear_interp {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} (hx : StrictMono x) (y : ℕ → ℝ) :
    Continuous (ni_linSpline n x y) ∧ (∀ i ≤ n, ni_linSpline n x y (x i) = y i) ∧
      ∀ i < n, ∀ t ∈ Set.Icc (x i) (x (i + 1)),
        ni_linSpline n x y t = y i + ni_slope x y i * (t - x i) := by
  refine ⟨by unfold ni_linSpline; fun_prop, (ni_linear_spline_exists hn hx y).2,
    fun i hi t ht => ni_linSpline_piece hx y hi ht⟩

/-- **HM, p. 760**: linear splines preserve monotonicity: increasing data give an increasing
spline. -/
theorem spline_linear_monotone {n : ℕ} {x : ℕ → ℝ} (hx : StrictMono x) {y : ℕ → ℝ}
    (hy : ∀ i < n, y i ≤ y (i + 1)) : Monotone (ni_linSpline n x y) := by
  intro u v huv
  unfold ni_linSpline
  gcongr with i hi
  · have hi' := Finset.mem_range.mp hi
    exact div_nonneg (by linarith [hy i hi']) (by linarith [hx (Nat.lt_succ_self i)])

/-- The clamp `max(xᵢ, min(t, xᵢ₊₁)) − xᵢ` is `(t − xᵢ)⁺ − (t − xᵢ₊₁)⁺`. -/
theorem spline_clamp_eq {u v t : ℝ} (huv : u ≤ v) :
    max u (min t v) - u = max (t - u) 0 - max (t - v) 0 := by
  rcases le_total t u with h | h <;> rcases le_total t v with h' | h' <;>
    simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- Abel summation for the clamps:
`∑ᵢ sᵢ (Pᵢ − Pᵢ₊₁) = s₀P₀ + ∑_{1 ≤ i < n} (sᵢ − sᵢ₋₁)Pᵢ − s_{n−1}Pₙ`. -/
theorem spline_abel (s P : ℕ → ℝ) : ∀ n, 0 < n →
    ∑ i ∈ range n, s i * (P i - P (i + 1)) =
      s 0 * P 0 + (∑ i ∈ Ico 1 n, (s i - s (i - 1)) * P i) - s (n - 1) * P n := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [mul_sub]
    rw [sum_range_succ, ih hpos, sum_Ico_succ_top (by omega : 1 ≤ n)]
    simp only [Nat.add_sub_cancel]
    ring

/-- A finite sum of convex functions on `ℝ` is convex. -/
theorem spline_convexOn_sum (s : Finset ℕ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ i ∈ s, ConvexOn ℝ Set.univ (g i)) :
    ConvexOn ℝ Set.univ (fun t => ∑ i ∈ s, g i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert j s hj ih =>
    have h1 := hg j (mem_insert_self j s)
    have h2 := ih (fun i hi => hg i (mem_insert_of_mem hi))
    have := h1.add h2
    refine this.congr (fun t _ => ?_)
    simp [sum_insert hj]

/-- Affine functions are convex. -/
theorem spline_convexOn_affine (c d : ℝ) : ConvexOn ℝ Set.univ (fun t => c * t + d) := by
  refine ⟨convex_univ, fun u _ v _ a b _ _ hab => le_of_eq ?_⟩
  simp only [smul_eq_mul]
  have : b = 1 - a := by linarith
  subst this
  ring

/-- **HM, p. 760**: linear splines preserve convexity: if the slopes `sᵢ` are nondecreasing
(convex data), the spline is convex on `[x₀, xₙ]`. -/
theorem spline_linear_convex {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} (hx : StrictMono x) {y : ℕ → ℝ}
    (hs : ∀ i, i + 1 < n → ni_slope x y i ≤ ni_slope x y (i + 1)) :
    ConvexOn ℝ (Set.Icc (x 0) (x n)) (ni_linSpline n x y) := by
  set s := ni_slope x y
  set G : ℝ → ℝ := fun t => (s 0 * t + (y 0 - s 0 * x 0)) +
    ∑ i ∈ Ico 1 n, (s i - s (i - 1)) * max (t - x i) 0 with hG
  have hGc : ConvexOn ℝ Set.univ G := by
    refine (spline_convexOn_affine _ _).add (spline_convexOn_sum _ _ (fun i hi => ?_))
    have hi := Finset.mem_Ico.mp hi
    have hnn : 0 ≤ s i - s (i - 1) := by
      have := hs (i - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      linarith
    have hm : ConvexOn ℝ Set.univ (fun t => max (t - x i) 0) := by
      have := (spline_convexOn_affine 1 (-x i)).sup (convexOn_const (0 : ℝ) convex_univ)
      refine this.congr (fun t _ => ?_)
      simp only [Pi.sup_apply]
      change max (1 * t + -x i) 0 = max (t - x i) 0
      rw [one_mul, ← sub_eq_add_neg]
    exact hm.smul hnn
  refine (hGc.subset (Set.subset_univ _) (convex_Icc _ _)).congr (fun t ht => ?_)
  simp only [hG, ni_linSpline]
  have hclamp : ∀ i ∈ range n, s i * (max (x i) (min t (x (i + 1))) - x i) =
      s i * (max (t - x i) 0 - max (t - x (i + 1)) 0) :=
    fun i _ => by rw [spline_clamp_eq (hx (Nat.lt_succ_self i)).le]
  rw [sum_congr rfl hclamp, spline_abel s (fun i => max (t - x i) 0) n hn]
  have h0 : max (t - x 0) 0 = t - x 0 := max_eq_left (by linarith [ht.1])
  have hN : max (t - x n) 0 = 0 := max_eq_right (by linarith [ht.2])
  simp only [h0, hN]
  ring

/-- HM, p. 760: the data `yᵢ = f(xᵢ)` of a function `f` convex on `[x₀, xₙ]` have nondecreasing
slopes, so its linear spline is convex (`spline_linear_convex`). -/
theorem spline_slopes_of_convex {n : ℕ} {x : ℕ → ℝ} (hx : StrictMono x) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc (x 0) (x n)) f) (i : ℕ) (hi : i + 1 < n) :
    ni_slope x (fun j => f (x j)) i ≤ ni_slope x (fun j => f (x j)) (i + 1) := by
  have hmem : ∀ j ≤ n, x j ∈ Set.Icc (x 0) (x n) :=
    fun j hj => ⟨hx.monotone (Nat.zero_le j), hx.monotone hj⟩
  unfold ni_slope
  exact hf.slope_mono_adjacent (hmem i (by omega)) (hmem (i + 2) (by omega))
    (hx (Nat.lt_succ_self i)) (hx (Nat.lt_succ_self (i + 1)))

/-- HM, p. 760, quadratic splines: the `n + n` interpolation conditions and the `n − 1` derivative
conditions are `3n − 1` conditions on the `3n` coefficients `aᵢ, bᵢ, cᵢ`. -/
theorem spline_quadratic_count (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card ((Fin n ⊕ Fin n) ⊕ Fin (n - 1)) = 3 * n - 1 ∧
      Fintype.card (Fin n × Fin 3) = 3 * n := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- HM, p. 760, the quadratic-spline conditions on `pᵢ(x) = aᵢ + bᵢ(x − xᵢ) + cᵢ(x − xᵢ)²`:
`pᵢ(xᵢ) = yᵢ`, `pᵢ(xᵢ₊₁) = yᵢ₊₁` (`i < n`) and `bᵢ + 2cᵢ(xᵢ₊₁ − xᵢ) = bᵢ₊₁` (`i + 1 < n`). -/
def splineQuad (n : ℕ) (x y a b c : ℕ → ℝ) : Prop :=
  (∀ i < n, a i = y i ∧
    a i + b i * (x (i + 1) - x i) + c i * (x (i + 1) - x i) ^ 2 = y (i + 1)) ∧
  ∀ i, i + 1 < n → b i + 2 * c i * (x (i + 1) - x i) = b (i + 1)

/-- The slope sequence of the quadratic spline with initial slope `β`: `b₀ = β`,
`bᵢ₊₁ = 2sᵢ − bᵢ`. -/
noncomputable def splineQuadSlope (x y : ℕ → ℝ) (β : ℝ) : ℕ → ℝ
  | 0 => β
  | i + 1 => 2 * ni_slope x y i - splineQuadSlope x y β i

/-- **HM, p. 760**: the quadratic spline has exactly one free parameter. Its coefficients satisfy
the conditions with `b₀ = β` exactly when `aᵢ = yᵢ`, `bᵢ = βᵢ` and `cᵢ = (sᵢ − βᵢ)/hᵢ`, where
`β₀ = β`, `βᵢ₊₁ = 2sᵢ − βᵢ`. -/
theorem spline_quadratic_iff {n : ℕ} {x : ℕ → ℝ} (hx : StrictMono x) (y a b c : ℕ → ℝ) (β : ℝ)
    (hn : 0 < n) :
    (splineQuad n x y a b c ∧ b 0 = β) ↔ ∀ i < n, a i = y i ∧ b i = splineQuadSlope x y β i ∧
      c i = (ni_slope x y i - splineQuadSlope x y β i) / (x (i + 1) - x i) := by
  have hh : ∀ i, x (i + 1) - x i ≠ 0 := fun i => (sub_pos.mpr (hx (Nat.lt_succ_self i))).ne'
  have hc : ∀ i, a i = y i → (a i + b i * (x (i + 1) - x i) + c i * (x (i + 1) - x i) ^ 2 =
      y (i + 1) ↔ c i = (ni_slope x y i - b i) / (x (i + 1) - x i)) := by
    intro i hai
    rw [ni_slope, eq_div_iff (hh i), hai, eq_sub_iff_add_eq, eq_div_iff (hh i)]
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  constructor
  · rintro ⟨⟨hI, hD⟩, hb0⟩
    have hb : ∀ i < n, b i = splineQuadSlope x y β i := by
      intro i hi
      induction i with
      | zero => exact hb0
      | succ i ih =>
        rw [← hD i hi, (hc i (hI i (by omega)).1).mp (hI i (by omega)).2, ih (by omega),
          splineQuadSlope]
        field_simp [hh i]
        ring
    intro i hi
    refine ⟨(hI i hi).1, hb i hi, ?_⟩
    rw [(hc i (hI i hi).1).mp (hI i hi).2, hb i hi]
  · intro h
    refine ⟨⟨fun i hi => ⟨(h i hi).1, (hc i (h i hi).1).mpr (by rw [(h i hi).2.2, (h i hi).2.1])⟩,
      fun i hi => ?_⟩, by rw [(h 0 hn).2.1]; rfl⟩
    rw [(h i (by omega)).2.2, (h i (by omega)).2.1, (h (i + 1) hi).2.1, splineQuadSlope]
    field_simp [hh i]
    ring

/-- HM, p. 760: a derivative prescribed at `xₙ` instead of `x₀` also fixes the quadratic spline:
the end slope `p_{n−1}′(xₙ) = β_n` is `±β` plus a constant, so `β ↦ βₙ` is a bijection. -/
theorem spline_quadratic_end_slope (x y : ℕ → ℝ) (n : ℕ) :
    ∃ κ : ℝ, ∀ β, splineQuadSlope x y β n = (-1) ^ n * β + κ := by
  induction n with
  | zero => exact ⟨0, fun β => by simp [splineQuadSlope]⟩
  | succ n ih =>
    obtain ⟨κ, hκ⟩ := ih
    exact ⟨2 * ni_slope x y n - κ, fun β => by rw [splineQuadSlope, hκ, pow_succ]; ring⟩

/-- **HM, p. 760**: "one can supply a condition for the derivative at `x₀` or at `xₙ` but not for
both": with one piece on `[0, 1]` and data `0, 1`, no quadratic spline has `p′(0) = 0` and
`p′(1) = 0`. -/
theorem spline_quadratic_both_ends :
    ¬ ∃ a b c : ℕ → ℝ, splineQuad 1 (fun i => i) (fun i => i) a b c ∧ b 0 = 0 ∧
      b 0 + 2 * c 0 * ((1 : ℝ) - 0) = 0 := by
  rintro ⟨a, b, c, ⟨hI, -⟩, hb0, hb1⟩
  obtain ⟨ha, hp⟩ := hI 0 (by omega)
  simp only [Nat.cast_zero, Nat.cast_one, zero_add] at ha hp
  rw [hb0] at hb1 hp
  nlinarith

/-- HM, p. 761, cubic splines: the conditions 1)–3) are `(n + 1) + 3(n − 1) = 4n − 2` linear
equations in the `4n` coefficients. -/
theorem spline_cubic_count (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (Fin (n + 1) ⊕ Fin (n - 1) × Fin 3) = 4 * n - 2 ∧
      Fintype.card (Fin n × Fin 4) = 4 * n :=
  ni_cubic_condition_count n hn

/-- **HM, p. 761**, the tridiagonal system. With pieces `aⱼ + bⱼ(x − xⱼ) + cⱼ(x − xⱼ)² +
dⱼ(x − xⱼ)³`, the continuity conditions at `xᵢ` and `xᵢ₊₁`, the first-derivative condition at
`xᵢ` and the second-derivative conditions `c_{j+1} = cⱼ + 3dⱼhⱼ` at `xᵢ` and `xᵢ₊₁` imply
`h_{i−1}c_{i−1} + 2(h_{i−1} + hᵢ)cᵢ + hᵢcᵢ₊₁ = 3((aᵢ₊₁ − aᵢ)/hᵢ − (aᵢ − aᵢ₋₁)/h_{i−1})`. -/
theorem spline_cubic_tridiagonal {a₀ a₁ a₂ b₀ b₁ c₀ c₁ c₂ d₀ d₁ H h : ℝ} (hH : H ≠ 0)
    (hh : h ≠ 0) (e1 : a₀ + b₀ * H + c₀ * H ^ 2 + d₀ * H ^ 3 = a₁)
    (e2 : a₁ + b₁ * h + c₁ * h ^ 2 + d₁ * h ^ 3 = a₂)
    (e3 : b₁ = b₀ + 2 * c₀ * H + 3 * d₀ * H ^ 2) (e4 : c₁ = c₀ + 3 * d₀ * H)
    (e5 : c₂ = c₁ + 3 * d₁ * h) :
    H * c₀ + 2 * (H + h) * c₁ + h * c₂ = 3 * ((a₂ - a₁) / h - (a₁ - a₀) / H) := by
  field_simp
  linear_combination (3 * H) * e2 + (-3 * h) * e1 + (-3 * H * h) * e3 +
    (H * h ^ 2) * e5 + (2 * H ^ 2 * h) * e4

/-- HM, p. 761 (clamped spline): given `f′(x₀)` and `f′(xₙ)`, exactly one cubic spline
interpolates and has these end slopes. -/
theorem spline_cubic_clamped {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ} (hx : StrictMono x) (y : ℕ → ℝ)
    (s₀ sₙ : ℝ) :
    ∃! q : Fin n → Fin 4 → ℝ, ni_CubicInterp x y q ∧ ni_CubicSmooth x q ∧
      ni_cub1 (ni_piece q 0) (x 0) = s₀ ∧ ni_cub1 (ni_piece q (n - 1)) (x n) = sₙ :=
  ni_clamped_spline_existsUnique hn hx y s₀ sₙ

/-- HM, p. 761 (secant Hermite spline): with the end slopes replaced by the secants
`(y₁ − y₀)/(x₁ − x₀)` and `(yₙ − y_{n−1})/(xₙ − x_{n−1})`, exactly one cubic spline
interpolates. -/
theorem spline_cubic_secant_hermite {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ} (hx : StrictMono x)
    (y : ℕ → ℝ) :
    ∃! q : Fin n → Fin 4 → ℝ, ni_CubicInterp x y q ∧ ni_CubicSmooth x q ∧
      ni_cub1 (ni_piece q 0) (x 0) = (y 1 - y 0) / (x 1 - x 0) ∧
      ni_cub1 (ni_piece q (n - 1)) (x n) = (y n - y (n - 1)) / (x n - x (n - 1)) :=
  ni_clamped_spline_existsUnique hn hx y _ _

/-- HM, p. 761 (natural spline): exactly one cubic spline interpolates and has zero second
derivative at both ends. -/
theorem spline_cubic_natural {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ} (hx : StrictMono x) (y : ℕ → ℝ) :
    ∃! q : Fin n → Fin 4 → ℝ, ni_CubicInterp x y q ∧ ni_CubicSmooth x q ∧
      ni_cub2 (ni_piece q 0) (x 0) = 0 ∧ ni_cub2 (ni_piece q (n - 1)) (x n) = 0 :=
  ni_natural_spline_existsUnique hn hx y

/-- HM, p. 761 (not-a-knot spline): for `n ≥ 3` exactly one cubic spline interpolates and has a
continuous third derivative at `x₁` and `x_{n−1}`. -/
theorem spline_cubic_notAKnot {n : ℕ} (hn : 3 ≤ n) {x : ℕ → ℝ} (hx : StrictMono x)
    (y : ℕ → ℝ) :
    ∃! q : Fin n → Fin 4 → ℝ, ni_CubicInterp x y q ∧ ni_CubicSmooth x q ∧
      ni_cub3 (ni_piece q 0) = ni_cub3 (ni_piece q 1) ∧
        ni_cub3 (ni_piece q (n - 2)) = ni_cub3 (ni_piece q (n - 1)) :=
  ni_notAKnot_spline_existsUnique hn hx y

/-- HM, p. 761 (precision): with two pieces the not-a-knot conditions do not determine the
spline, so the not-a-knot spline needs `n ≥ 3`. -/
theorem spline_cubic_notAKnot_two :
    ¬ ∃! q : Fin 2 → Fin 4 → ℝ, ni_CubicInterp (fun i => (i : ℝ)) (fun _ => 0) q ∧
      ni_CubicSmooth (fun i => (i : ℝ)) q ∧
      ni_cub3 (ni_piece q 0) = ni_cub3 (ni_piece q 1) ∧
        ni_cub3 (ni_piece q (2 - 2)) = ni_cub3 (ni_piece q (2 - 1)) :=
  ni_notAKnot_not_unique_two

end HM.FunctionApproximation
