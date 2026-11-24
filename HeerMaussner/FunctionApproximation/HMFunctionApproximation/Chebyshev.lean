/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NumericalMethods.NIChebyshev

/-!
# Chebyshev polynomials

HM, §13.8.1–13.8.3, pp. 766–771. The Chebyshev polynomials of the first kind are Mathlib's
`Polynomial.Chebyshev.T ℝ n`.

* (13.25)–(13.27): `Tₙ(z) = cos(n arccos z)` on `[−1, 1]` (`eq_13_25`), `T₀ = 1`, `T₁ = z`,
  `Tₙ₊₁ = 2zTₙ − Tₙ₋₁` (`eq_13_26`), and the book's derivation of the recurrence from the
  addition formulas (`eq_13_27`); `|Tₙ| ≤ 1` on `[−1, 1]` and `T₂` has its vertex at `(0, −1)`
  (`cheb_bounded`, `cheb_T2_vertex`).
* (13.28): `ξ(z) = a + (1 + z)(b − a)/2` and `ξ⁻¹(x) = 2(x − a)/(b − a) − 1` are mutually inverse
  bijections between `[−1, 1]` and `[a, b]` (`eq_13_28`).
* (13.29)–(13.30): the zeros `z⁰ₖ = cos((2k − 1)π/(2n))`, `k = 1, …, n` (`eq_13_29`); the extrema
  `z̄ₖ = cos(kπ/n)`, `k = 0, …, n`, with `Tₙ(z̄ₖ) = (−1)ᵏ` (`eq_13_30`, `eq_13_30_extrema`).
* (13.31)–(13.33): continuous orthogonality for the weight `(1 − z²)^{−1/2}` (`eq_13_31`);
  discrete orthogonality on the zeros (`eq_13_32`); discrete orthogonality on the extrema
  (Gauss–Lobatto points) with the weights `1/cₖ` (`eq_13_33`), proved here from the sum
  `∑ₖ cos(kmπ/n)/cₖ = 0` for `0 < m < 2n` (`cheb_lobatto_cos_sum`).

Corrections. (13.33) defines `cₖ = 1` "for `k = 2, …, n − 1`"; it is `k = 1, …, n − 1`
(`cₖ` is otherwise undefined at `k = 1`). (13.32) is stated for `i, j < n − 1`; it holds for
`i, j < n` (`eq_13_32`), so the printed hypothesis is needlessly strong.
-/

namespace HM.FunctionApproximation

open Polynomial Polynomial.Chebyshev Real Finset

/-- **HM, (13.25)**, p. 766: `Tₙ(z) = cos(n θ(z))`, `θ(z) = cos⁻¹ z`, for `z ∈ [−1, 1]`. -/
theorem eq_13_25 (n : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    (T ℝ n).eval z = cos (n * arccos z) :=
  Miao.NumericalMethods.ni_cheb_arccos n hz

/-- **HM, (13.26a–c)**, p. 767: `T₀ = 1`, `T₁(z) = z` and `Tₙ₊₁ = 2zTₙ − Tₙ₋₁`. -/
theorem eq_13_26 :
    T ℝ 0 = 1 ∧ T ℝ 1 = X ∧
      ∀ n : ℕ, T ℝ ((n + 2 : ℕ) : ℤ) = 2 * X * T ℝ ((n + 1 : ℕ) : ℤ) - T ℝ (n : ℤ) := by
  obtain ⟨h0, h1, -, h3⟩ := Miao.NumericalMethods.ni_cheb_recursion
  exact ⟨h0, h1, h3⟩

/-- **HM, (13.27a,b)**, p. 768: adding `cos((n + 1)θ) = cos nθ cos θ − sin nθ sin θ` and
`cos((n − 1)θ) = cos nθ cos θ + sin nθ sin θ` gives `Tₙ₊₁(z) + Tₙ₋₁(z) = 2zTₙ(z)` on
`[−1, 1]`. -/
theorem eq_13_27 (n : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    (T ℝ ((n + 2 : ℕ) : ℤ)).eval z + (T ℝ (n : ℤ)).eval z =
      2 * z * (T ℝ ((n + 1 : ℕ) : ℤ)).eval z := by
  have h2 := eq_13_25 (n + 2) hz
  have h0 := eq_13_25 n hz
  have h1 := eq_13_25 (n + 1) hz
  rw [h0, h1, h2]
  set θ := arccos z
  have hzθ : z = cos θ := (cos_arccos hz.1 hz.2).symm
  have ea : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
  have eb : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
  rw [ea, eb, cos_add, cos_sub, hzθ]
  ring

/-- HM, p. 769: the Chebyshev polynomials oscillate between `−1` and `1` on `[−1, 1]`. -/
theorem cheb_bounded (n : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) : |(T ℝ n).eval z| ≤ 1 :=
  abs_eval_T_real_le_one n (abs_le.mpr hz)

/-- HM, p. 769: `T₂` is a parabola with vertex `(0, −1)`: `T₂(z) = 2z² − 1 ≥ −1 = T₂(0)`. -/
theorem cheb_T2_vertex (z : ℝ) : (T ℝ 2).eval z = 2 * z ^ 2 - 1 ∧ -1 ≤ (T ℝ 2).eval z ∧
    (T ℝ 2).eval 0 = -1 := by
  have h : ∀ w : ℝ, (T ℝ 2).eval w = 2 * w ^ 2 - 1 := fun w => by simp [T_two]
  refine ⟨h z, by rw [h]; nlinarith [sq_nonneg z], by rw [h]; norm_num⟩

/-- HM, (13.28a), p. 769: `ξ(z) = a + (1 + z)(b − a)/2`. -/
noncomputable def chebXi (a b z : ℝ) : ℝ := a + (1 + z) * (b - a) / 2

/-- HM, (13.28b), p. 769: `ξ⁻¹(x) = 2(x − a)/(b − a) − 1`. -/
noncomputable def chebXiInv (a b x : ℝ) : ℝ := 2 * (x - a) / (b - a) - 1

/-- **HM, (13.28)**, p. 769: for `a < b`, `ξ` maps `[−1, 1]` onto `[a, b]`, `ξ⁻¹` maps `[a, b]`
onto `[−1, 1]`, and they are mutually inverse. -/
theorem eq_13_28 {a b : ℝ} (hab : a < b) :
    Set.MapsTo (chebXi a b) (Set.Icc (-1) 1) (Set.Icc a b) ∧
      Set.MapsTo (chebXiInv a b) (Set.Icc a b) (Set.Icc (-1) 1) ∧
      (∀ z, chebXiInv a b (chebXi a b z) = z) ∧ (∀ x, chebXi a b (chebXiInv a b x) = x) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hpos : 0 < b - a := sub_pos.mpr hab
  refine ⟨fun z hz => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩, fun z => ?_, fun x => ?_⟩
  · unfold chebXi; nlinarith [hz.1]
  · unfold chebXi; nlinarith [hz.2]
  · unfold chebXiInv
    have : 0 ≤ 2 * (x - a) / (b - a) := div_nonneg (by linarith [hx.1]) hpos.le
    linarith
  · unfold chebXiInv
    have : 2 * (x - a) / (b - a) ≤ 2 := by
      rw [div_le_iff₀ hpos]; linarith [hx.2]
    linarith
  · unfold chebXi chebXiInv; field_simp; ring
  · unfold chebXi chebXiInv; field_simp; ring

/-- **HM, (13.29)**, p. 769: the zeros of `Tₙ` are `z⁰ₖ = cos((2k − 1)π/(2n))`, `k = 1, …, n`. -/
theorem eq_13_29 (n : ℕ) (z : ℝ) :
    (T ℝ n).eval z = 0 ↔ ∃ k ∈ Finset.Icc 1 n, z = cos ((2 * k - 1) * π / (2 * n)) := by
  rw [Miao.NumericalMethods.ni_cheb_roots]
  simp only [Miao.NumericalMethods.ni_chebNode]
  refine exists_congr (fun k => and_congr_right (fun _ => ?_))
  rw [show π * (2 * k - 1) / (2 * n) = (2 * k - 1) * π / (2 * n) by ring]

/-- **HM, (13.30)**, p. 769: `Tₙ(z̄ₖ) = (−1)ᵏ` at `z̄ₖ = cos(kπ/n)`. -/
theorem eq_13_30 {n : ℕ} (hn : n ≠ 0) (k : ℕ) : (T ℝ n).eval (cos (k * π / n)) = (-1) ^ k := by
  rw [show (k : ℝ) * π / n = π * k / n by ring]
  exact Miao.NumericalMethods.ni_cheb_extrema_value hn k

/-- HM, (13.30), p. 769: on `[−1, 1]` the extrema of `Tₙ` (`n ≥ 1`) are exactly the `n + 1`
points `z̄ₖ = cos(kπ/n)`, `k = 0, …, n`. -/
theorem eq_13_30_extrema {n : ℕ} (hn : n ≠ 0) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    IsLocalExtrOn (T ℝ n).eval (Set.Icc (-1) 1) z ↔ ∃ k ≤ n, z = cos (k * π / n) := by
  rw [Miao.NumericalMethods.ni_cheb_isLocalExtrOn_iff hn hz]
  refine exists_congr (fun k => and_congr_right (fun _ => ?_))
  rw [show π * k / n = (k : ℝ) * π / n by ring]

/-- **HM, (13.31)**, p. 770: `∫₋₁¹ Tᵢ(z)Tⱼ(z)/√(1 − z²) dz` is `π` for `i = j = 0`, `π/2` for
`i = j ≥ 1` and `0` for `i ≠ j`. -/
theorem eq_13_31 (i j : ℕ) :
    ∫ z in (-1 : ℝ)..1, (T ℝ i).eval z * (T ℝ j).eval z / √(1 - z ^ 2) =
      if i ≠ j then 0 else if i = 0 then π else π / 2 := by
  have h := integral_measureT (fun z => (T ℝ i).eval z * (T ℝ j).eval z)
  simp only [Real.sqrt_inv, div_eq_mul_inv] at h ⊢
  rw [← h]
  split_ifs with h1 h2
  · exact integral_eval_T_real_mul_eval_T_real_measureT_of_ne h1
  · push Not at h1; subst h1 h2
    exact integral_eval_T_real_mul_self_measureT_zero
  · push Not at h1; subst h1
    exact integral_T_real_mul_self_measureT_of_ne_zero h2

/-- **HM, (13.32)**, p. 770: for the `n` zeros `z⁰ₖ` of `Tₙ` and `i, j < n`,
`∑ₖ Tᵢ(z⁰ₖ)Tⱼ(z⁰ₖ)` is `n` for `i = j = 0`, `n/2` for `i = j ≥ 1` and `0` for `i ≠ j`. -/
theorem eq_13_32 {n i j : ℕ} (hi : i < n) (hj : j < n) :
    ∑ k ∈ Finset.Icc 1 n, (T ℝ i).eval (cos ((2 * k - 1) * π / (2 * n))) *
        (T ℝ j).eval (cos ((2 * k - 1) * π / (2 * n))) =
      if i ≠ j then 0 else if i = 0 then (n : ℝ) else n / 2 := by
  rw [← Miao.NumericalMethods.ni_cheb_discrete_orthogonality hi hj]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Miao.NumericalMethods.ni_chebNode]
  rw [show π * (2 * k - 1) / (2 * n) = (2 * k - 1) * π / (2 * n) by ring]

/-- The weights `cₖ` of HM (13.33): `2` at `k = 0, n` and `1` otherwise. -/
noncomputable def chebLobC (n k : ℕ) : ℝ := if k = 0 ∨ k = n then 2 else 1

/-- The weighted sum `∑_{k=0}^{N+1} aₖ/cₖ` is the trapezoid sum `½ ∑_{k ≤ N} (aₖ + aₖ₊₁)`. -/
theorem cheb_lobatto_trapezoid (N : ℕ) (a : ℕ → ℝ) :
    ∑ k ∈ range (N + 2), a k / chebLobC (N + 1) k =
      (∑ k ∈ range (N + 1), (a k + a (k + 1))) / 2 := by
  rw [sum_range_succ, sum_range_succ', sum_add_distrib, sum_range_succ', sum_range_succ]
  have hmid : ∑ k ∈ range N, a (k + 1) / chebLobC (N + 1) (k + 1) = ∑ k ∈ range N, a (k + 1) :=
    sum_congr rfl (fun k hk => by
      simp only [mem_range] at hk
      simp only [chebLobC, show ¬ (k + 1 = 0 ∨ k + 1 = N + 1) by omega, ↓reduceIte, div_one])
  rw [hmid]
  simp only [chebLobC, true_or, or_true, ↓reduceIte]
  ring

/-- The telescoping step: `(cos kx + cos (k + 1)x) sin(x/2) = cos(x/2)(sin (k + 1)x − sin kx)`. -/
theorem cheb_cos_telescope (k x : ℝ) :
    (cos (k * x) + cos ((k + 1) * x)) * sin (x / 2) =
      cos (x / 2) * (sin ((k + 1) * x) - sin (k * x)) := by
  have e1 : k * x = (k + 1 / 2) * x - x / 2 := by ring
  have e2 : (k + 1) * x = (k + 1 / 2) * x + x / 2 := by ring
  rw [e1, e2, cos_sub, cos_add, sin_add, sin_sub]
  ring

/-- The cosine sum behind (13.33): for `0 < m < 2n`, `∑_{k=0}^{n} cos(m kπ/n)/cₖ = 0`. -/
theorem cheb_lobatto_cos_sum {n m : ℕ} (hm : 0 < m) (hmn : m < 2 * n) :
    ∑ k ∈ range (n + 1), cos ((m : ℝ) * (k * π / n)) / chebLobC n k = 0 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  set x : ℝ := m * π / (N + 1 : ℕ) with hx
  have hterm : ∀ k : ℕ, cos ((m : ℝ) * (k * π / (N + 1 : ℕ))) = cos (k * x) := fun k => by
    rw [hx]; congr 1; ring
  simp only [hterm]
  rw [cheb_lobatto_trapezoid]
  have hsin : 0 < sin (x / 2) := by
    apply sin_pos_of_pos_of_lt_pi
    · rw [hx]; positivity
    · rw [hx, div_div, div_lt_iff₀ (by positivity)]
      have : (m : ℝ) < 2 * ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hmn
      nlinarith [pi_pos]
  have htel : (∑ k ∈ range (N + 1), (cos (k * x) + cos ((k + 1 : ℕ) * x))) * sin (x / 2) =
      cos (x / 2) * sin ((N + 1 : ℕ) * x) := by
    rw [sum_mul]
    have := sum_range_sub (fun k : ℕ => cos (x / 2) * sin (k * x)) (N + 1)
    simp only [Nat.cast_zero, zero_mul, sin_zero, mul_zero, sub_zero] at this
    rw [← this]
    refine sum_congr rfl (fun k _ => ?_)
    push_cast
    rw [cheb_cos_telescope]
    ring
  have hsn : sin ((N + 1 : ℕ) * x) = 0 := by
    rw [hx, show ((N + 1 : ℕ) : ℝ) * (m * π / (N + 1 : ℕ)) = m * π by field_simp]
    exact sin_nat_mul_pi m
  rw [hsn, mul_zero] at htel
  have hz : ∑ k ∈ range (N + 1), (cos (k * x) + cos ((k + 1 : ℕ) * x)) = 0 := by
    rcases mul_eq_zero.mp htel with h | h
    · exact h
    · exact absurd h hsin.ne'
  have hz' : ∑ k ∈ range (N + 1), (cos ((k : ℕ) * x) + cos (((k + 1 : ℕ) : ℝ) * x)) = 0 := hz
  rw [hz', zero_div]

/-- The weighted count `∑_{k=0}^{n} 1/cₖ = n` and `∑_{k=0}^{n} cos(2nkπ/n)/cₖ = n`. -/
theorem cheb_lobatto_cos_sum_zero {n : ℕ} (hn : 0 < n) (m : ℕ) (hm : m = 0 ∨ m = 2 * n) :
    ∑ k ∈ range (n + 1), cos ((m : ℝ) * (k * π / n)) / chebLobC n k = n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hone : ∀ k : ℕ, cos ((m : ℝ) * (k * π / (N + 1 : ℕ))) = 1 := by
    intro k
    rcases hm with rfl | rfl
    · simp
    · rw [show ((2 * (N + 1) : ℕ) : ℝ) * (k * π / (N + 1 : ℕ)) = (k : ℕ) * (2 * π) by
        push_cast; field_simp]
      exact cos_nat_mul_two_pi k
  simp only [hone]
  rw [cheb_lobatto_trapezoid]
  simp

/-- **HM, (13.33)**, p. 771 (corrected weights): for the `n + 1` extrema `z̄ₖ = cos(kπ/n)` of `Tₙ`
(`n ≥ 1`) and `i, j ≤ n`, `∑_{k=0}^{n} Tᵢ(z̄ₖ)Tⱼ(z̄ₖ)/cₖ` is `n` for `i = j ∈ {0, n}`, `n/2` for
`i = j ∈ {1, …, n − 1}` and `0` for `i ≠ j`, where `cₖ = 2` for `k ∈ {0, n}` and `1` otherwise. -/
theorem eq_13_33 {n i j : ℕ} (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n) :
    ∑ k ∈ range (n + 1), (T ℝ i).eval (cos (k * π / n)) * (T ℝ j).eval (cos (k * π / n)) /
        chebLobC n k =
      if i ≠ j then 0 else if i = 0 ∨ i = n then (n : ℝ) else n / 2 := by
  set S : ℝ → ℝ := fun m => ∑ k ∈ range (n + 1), cos (m * (k * π / n)) / chebLobC n k with hS
  have hprod : ∀ k : ℕ, (T ℝ i).eval (cos (k * π / n)) * (T ℝ j).eval (cos (k * π / n)) /
      chebLobC n k = (cos (((i + j : ℕ) : ℝ) * (k * π / n)) / chebLobC n k +
        cos (((i : ℝ) - j) * (k * π / n)) / chebLobC n k) / 2 := by
    intro k
    rw [Miao.NumericalMethods.ni_cheb_cos, Miao.NumericalMethods.ni_cheb_cos]
    push_cast
    rw [add_mul, sub_mul, cos_add, cos_sub]
    ring
  simp only [hprod]
  rw [← sum_div, sum_add_distrib]
  change (S ((i + j : ℕ) : ℝ) + S ((i : ℝ) - j)) / 2 = _
  have hneg : ∀ m, S (-m) = S m := fun m => by
    simp only [hS, neg_mul, cos_neg]
  have hdiff : ∀ a b : ℕ, a ≤ n → b ≤ n → a ≠ b → S ((a : ℝ) - b) = 0 := by
    intro a b ha hb hab
    rcases lt_or_gt_of_ne hab with h | h
    · rw [show (a : ℝ) - b = -((b - a : ℕ) : ℝ) by push_cast [h.le]; ring, hneg]
      exact cheb_lobatto_cos_sum (by omega) (by omega)
    · rw [show (a : ℝ) - b = ((a - b : ℕ) : ℝ) by push_cast [h.le]; ring]
      exact cheb_lobatto_cos_sum (by omega) (by omega)
  have hS0 : S 0 = n := by
    have := cheb_lobatto_cos_sum_zero hn 0 (Or.inl rfl)
    simp only [Nat.cast_zero] at this
    exact this
  have hSm : ∀ m : ℕ, 0 < m → m < 2 * n → S m = 0 := fun m h1 h2 => cheb_lobatto_cos_sum h1 h2
  have hS2n : S ((2 * n : ℕ) : ℝ) = n := cheb_lobatto_cos_sum_zero hn _ (Or.inr rfl)
  split_ifs with h1 h2
  · rw [hdiff i j hi hj h1, hSm (i + j) (by omega) (by omega)]
    ring
  · push Not at h1; subst h1
    rw [sub_self, hS0]
    rcases h2 with h | h
    · rw [h, show ((0 + 0 : ℕ) : ℝ) = 0 by simp, hS0]; ring
    · rw [show i + i = 2 * n by omega, hS2n]; ring
  · push Not at h1 h2; subst h1
    rw [sub_self, hS0, hSm (i + i) (by omega) (by omega)]
    ring

end HM.FunctionApproximation
