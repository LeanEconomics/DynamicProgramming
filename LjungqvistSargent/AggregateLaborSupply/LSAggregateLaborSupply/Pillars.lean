/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAggregateLaborSupply.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# No pillars at the intensive margin

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.10-31.11,
pp. 1364-1368 (Rogerson and Wallenius 2013, "RW").

* (31.11.1)-(31.11.2): `v^RW` has IES for labour `γ(1 − n)/n` and `v^P(n) = n^{1+1/φ}` has
  IES `φ` (`eq_31_11_1`, `eq_31_11_2`), computed from first and second derivatives.
* **(31.11.3) as a time-averaging choice**: with no discounting and log utility, an hours option
  `n` at wage `w_n` is worth `log(w_n n/v(n)) − 1` at its optimal career length `T = 1/v(n)`
  (`pil_option_value`), so full time is preferred iff (31.11.3) (`eq_31_11_3`).
* For `v^P`, (31.11.3) is `φ ≥ log ε_n/log ε_w` (`eq_31_11_3_P`); at RW's `ε_n = 1/2`,
  `ε_w = 3/4` the bound lies in `(2.4, 2.5)` (`pil_rw_bound`).
* For `v^RW` with `γ = 1/2`, `v(n) = n/(1 − n)` and (31.11.3) holds at `n_f = 0.385`
  (`pil_rw_half`); the RW threshold `γ* ≈ 0.476` (IES `≈ 0.76`, printed `0.77`) is a numerical
  root and is not formalised.
* **Fragility (31.11.4)**, footnotes 16-17: the blend `v^LS = μ₁v₀ + μ₂v^P(n − n_p)` meets the
  normalisations `v^LS(n_p) = ε_nε_w`, `v^LS(n_f) = 1` (`pil_normalise`), its derivatives at
  `n_f` (`pil_vP_shift_deriv`), and its IES at `n_f` is below any `η > 0` for small `φ`
  (`pil_fragility`). The condition `μ₁v₀(n_f) < 1` of footnote 16 holds for `v₀ = v^RW`,
  `γ = 1/2` at RW's numbers (`pil_fn16_instance`).
-/

namespace LS.AggregateLaborSupply

open Set Filter Topology

/-- RW's disutility (31.11.1), `v^RW(n) = [1 − (1 − n)^{1−1/γ}]/(1 − 1/γ)`. -/
noncomputable def vRW (γ n : ℝ) : ℝ := (1 - (1 - n) ^ (1 - 1 / γ)) / (1 - 1 / γ)

/-- The Prescott et al. disutility (31.11.2), `v^P(n) = n^{1+1/φ}`. -/
noncomputable def vP (φ n : ℝ) : ℝ := n ^ (1 + 1 / φ)

/-- **(31.11.1)**, LS p. 1365: for `γ > 0`, `γ ≠ 1`, `n ∈ (0, 1)`:
`v^RW′(n) = (1 − n)^{−1/γ}`, `v^RW″(n) = (1/γ)(1 − n)^{−1/γ−1}`, and the IES for labour
`v′/(nv″)` is `γ(1 − n)/n`. -/
theorem eq_31_11_1 {γ n : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1) (hn0 : 0 < n) (hn1 : n < 1) :
    HasDerivAt (vRW γ) ((1 - n) ^ (-(1 / γ))) n ∧
      HasDerivAt (fun m => (1 - m) ^ (-(1 / γ))) (1 / γ * (1 - n) ^ (-(1 / γ) - 1)) n ∧
      (1 - n) ^ (-(1 / γ)) / (n * (1 / γ * (1 - n) ^ (-(1 / γ) - 1))) = γ * (1 - n) / n := by
  have h1n : 0 < 1 - n := by linarith
  have hp : 1 - 1 / γ ≠ 0 := by
    intro h; apply hγ1; field_simp at h; linarith
  have hsub : HasDerivAt (fun m : ℝ => 1 - m) (-1) n := by
    simpa using (hasDerivAt_id n).const_sub 1
  refine ⟨?_, ?_, ?_⟩
  · have h := ((hsub.rpow_const (p := 1 - 1 / γ) (Or.inl h1n.ne')).const_sub 1).div_const
      (1 - 1 / γ)
    refine h.congr_deriv ?_
    rw [show 1 - 1 / γ - 1 = -(1 / γ) by ring]
    field_simp
  · have h := hsub.rpow_const (p := -(1 / γ)) (Or.inl h1n.ne')
    refine h.congr_deriv ?_
    ring
  · have e : (1 - n) ^ (-(1 / γ)) = (1 - n) ^ (-(1 / γ) - 1) * (1 - n) := by
      rw [← Real.rpow_add_one h1n.ne']; ring_nf
    rw [e]
    have := Real.rpow_pos_of_pos h1n (-(1 / γ) - 1)
    field_simp

/-- **(31.11.2)**, LS p. 1365: `v^P′(n) = (1 + 1/φ)n^{1/φ}`, `v^P″(n) = (1 + 1/φ)(1/φ)n^{1/φ−1}`,
and the IES for labour is the constant `φ` (`n > 0`, `φ > 0`). -/
theorem eq_31_11_2 {φ n : ℝ} (hφ : 0 < φ) (hn : 0 < n) :
    HasDerivAt (vP φ) ((1 + 1 / φ) * n ^ (1 / φ)) n ∧
      HasDerivAt (fun m => (1 + 1 / φ) * m ^ (1 / φ)) ((1 + 1 / φ) * (1 / φ * n ^ (1 / φ - 1))) n ∧
      (1 + 1 / φ) * n ^ (1 / φ) / (n * ((1 + 1 / φ) * (1 / φ * n ^ (1 / φ - 1)))) = φ := by
  refine ⟨?_, ?_, ?_⟩
  · have h := Real.hasDerivAt_rpow_const (x := n) (p := 1 + 1 / φ) (Or.inl hn.ne')
    refine h.congr_deriv ?_
    ring_nf
  · exact (Real.hasDerivAt_rpow_const (x := n) (p := 1 / φ) (Or.inl hn.ne')).const_mul _
  · have e : n ^ (1 / φ) = n ^ (1 / φ - 1) * n := by
      rw [← Real.rpow_add_one hn.ne']; ring_nf
    rw [e]
    have := Real.rpow_pos_of_pos hn (1 / φ - 1)
    field_simp

/-- **The value of an hours option** (LS p. 1366): with no discounting and log utility, working
`n > 0` hours at wage `w_n > 0` per hour with disutility `v(n) > 0` for a career `T > 0` is worth
`log(w_n nT) − Tv(n) ≤ log(w_n n/v(n)) − 1`, with equality at `T = 1/v(n)`. -/
theorem pil_option_value {wn n vn T : ℝ} (hw : 0 < wn) (hn : 0 < n) (hv : 0 < vn) (hT : 0 < T) :
    Real.log (wn * n * T) - T * vn ≤ Real.log (wn * n / vn) - 1 ∧
      Real.log (wn * n * (1 / vn)) - 1 / vn * vn = Real.log (wn * n / vn) - 1 := by
  have h := basic_logAffine_max (K := 1) (a := 0) (b := wn * n) (B := vn) (Rh := 1 / vn)
    zero_le_one (by positivity) (by field_simp; ring) (R := T) (by positivity)
  unfold logAffine at h
  simp only [zero_add, one_mul] at h
  have e : 1 / vn * vn = 1 := by field_simp
  have e' : vn * (1 / vn) = 1 := by field_simp
  have e2 : wn * n * (1 / vn) = wn * n / vn := by ring
  refine ⟨?_, by rw [e, e2]⟩
  rw [e', e2] at h
  linarith [mul_comm T vn]

/-- **(31.11.3)**, LS p. 1366: full time `n_f` (wage `w_f`) beats part time `n_p = ε_nn_f`
(wage `ε_ww_f`) iff `v(ε_nn_f)/(ε_nn_f) ≥ (ε_ww_f/w_f) v(n_f)/n_f`. -/
theorem eq_31_11_3 {v : ℝ → ℝ} {nf wf en ew : ℝ} (hnf : 0 < nf) (hwf : 0 < wf) (hen : 0 < en)
    (hew : 0 < ew) (hvf : 0 < v nf) (hvp : 0 < v (en * nf)) :
    Real.log (ew * wf * (en * nf) / v (en * nf)) - 1 ≤ Real.log (wf * nf / v nf) - 1 ↔
      ew * wf / wf * (v nf / nf) ≤ v (en * nf) / (en * nf) := by
  rw [sub_le_sub_iff_right, Real.log_le_log_iff (by positivity) (by positivity),
    div_le_div_iff₀ hvp hvf]
  have e : ew * wf / wf * (v nf / nf) = ew * v nf / nf := by field_simp
  rw [e, div_le_div_iff₀ hnf (mul_pos hen hnf)]
  have hwn := mul_pos hwf hnf
  constructor
  · intro h
    have : ew * en * v nf ≤ v (en * nf) := by nlinarith
    nlinarith
  · intro h
    have : ew * en * v nf ≤ v (en * nf) := by nlinarith
    nlinarith

/-- **(31.11.3) for `v^P`**, LS p. 1366: with `ε_n, ε_w ∈ (0, 1)`, full time is preferred iff
`φ ≥ log ε_n/log ε_w`. -/
theorem eq_31_11_3_P {φ nf en ew : ℝ} (hφ : 0 < φ) (hnf : 0 < nf) (hen0 : 0 < en)
    (hew0 : 0 < ew) (hew1 : ew < 1) :
    ew * (vP φ nf / nf) ≤ vP φ (en * nf) / (en * nf) ↔ Real.log en / Real.log ew ≤ φ := by
  have hlog : Real.log ew < 0 := Real.log_neg hew0 hew1
  have e1 : vP φ nf / nf = nf ^ (1 / φ) := by
    unfold vP; rw [Real.rpow_add hnf, Real.rpow_one]; field_simp
  have e2 : vP φ (en * nf) / (en * nf) = en ^ (1 / φ) * nf ^ (1 / φ) := by
    unfold vP
    have hp := mul_pos hen0 hnf
    rw [Real.rpow_add hp, Real.rpow_one, Real.mul_rpow hen0.le hnf.le]
    field_simp
  rw [e1, e2, mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hnf _),
    ← Real.log_le_log_iff hew0 (Real.rpow_pos_of_pos hen0 _), Real.log_rpow hen0,
    div_le_iff_of_neg hlog]
  constructor
  · intro h
    have : Real.log ew * φ ≤ Real.log en := by
      have := mul_le_mul_of_nonneg_left h hφ.le
      field_simp at this; linarith
    linarith
  · intro h
    have : Real.log ew ≤ 1 / φ * Real.log en := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hφ]; linarith
    exact this

/-- **The `v^P` bound at RW's numbers**, LS p. 1366: `2.4 < log(1/2)/log(3/4) < 2.5`
("greater than 2.4"). -/
theorem pil_rw_bound :
    (2.4 : ℝ) < Real.log (1 / 2) / Real.log (3 / 4) ∧
      Real.log (1 / 2) / Real.log (3 / 4) < 2.5 := by
  have h34 : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have e1 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have e2 : Real.log (3 / 4) = -Real.log (4 / 3) := by
    rw [show (3 : ℝ) / 4 = (4 / 3)⁻¹ by norm_num, Real.log_inv]
  -- `12 log(4/3) < 5 log 2` and `2 log 2 < 5 log(4/3)`
  have p1 : Real.log ((4 / 3 : ℝ) ^ 12) = 12 * Real.log (4 / 3) := by
    rw [Real.log_pow]; norm_num
  have p2 : Real.log ((2 : ℝ) ^ 5) = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have p3 : Real.log ((2 : ℝ) ^ 2) = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have p4 : Real.log ((4 / 3 : ℝ) ^ 5) = 5 * Real.log (4 / 3) := by
    rw [Real.log_pow]; norm_num
  have h1 : 12 * Real.log (4 / 3) < 5 * Real.log 2 := by
    rw [← p1, ← p2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : 2 * Real.log 2 < 5 * Real.log (4 / 3) := by
    rw [← p3, ← p4]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hpos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  rw [e1, e2, neg_div_neg_eq]
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

/-- **`v^RW` with `γ = 1/2`**: `v(n) = n/(1 − n)`, and (31.11.3) holds at RW's
`n_f = 0.385`, `ε_n = 1/2`, `ε_w = 3/4`, with IES for labour `γ(1 − n_f)/n_f = 123/154 ≈ 0.80`
at `n_f`. -/
theorem pil_rw_half {n : ℝ} (hn : n < 1) :
    vRW (1 / 2) n = n / (1 - n) ∧
      3 / 4 * (vRW (1 / 2) 0.385 / 0.385) ≤ vRW (1 / 2) (1 / 2 * 0.385) / (1 / 2 * 0.385) ∧
      (1 / 2 : ℝ) * (1 - 0.385) / 0.385 = 123 / 154 := by
  have hv : ∀ m : ℝ, m < 1 → vRW (1 / 2) m = m / (1 - m) := by
    intro m hm
    unfold vRW
    rw [show (1 : ℝ) - 1 / (1 / 2) = -1 by norm_num, Real.rpow_neg_one]
    have : 1 - m ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨hv n hn, ?_, by norm_num⟩
  rw [hv _ (by norm_num), hv _ (by norm_num)]
  norm_num

/-- The blended disutility (31.11.4), `v^LS(n) = μ₁v₀(n) + μ₂v^P(max{0, n − n_p})`. -/
noncomputable def vLS (v0 : ℝ → ℝ) (μ1 μ2 φ np n : ℝ) : ℝ := μ1 * v0 n + μ2 * vP φ (max 0 (n - np))

/-- **Footnote 16**, LS p. 1368: with `μ₁ = ε_nε_w/v₀(n_p)` and
`μ₂ = (1 − μ₁v₀(n_f))/v^P(n_f − n_p)`, `v^LS(n_p) = ε_nε_w` and `v^LS(n_f) = 1`. -/
theorem pil_normalise {v0 : ℝ → ℝ} {φ np nf κ : ℝ} (hφ : 0 < φ) (hnp : np < nf)
    (hv0 : 0 < v0 np) :
    vLS v0 (κ / v0 np) ((1 - κ / v0 np * v0 nf) / vP φ (nf - np)) φ np np = κ ∧
      vLS v0 (κ / v0 np) ((1 - κ / v0 np * v0 nf) / vP φ (nf - np)) φ np nf = 1 := by
  have hx : 0 < nf - np := by linarith
  have hvP : 0 < vP φ (nf - np) := Real.rpow_pos_of_pos hx _
  unfold vLS
  constructor
  · rw [sub_self, max_self]
    unfold vP
    rw [Real.zero_rpow (by positivity)]
    field_simp
    ring
  · rw [max_eq_right hx.le]
    field_simp
    ring

/-- The derivatives of the Prescott component at `n_f > n_p`:
`d/dn (n − n_p)^{1+1/φ} = (1 + 1/φ)(n − n_p)^{1/φ}` and
`d/dn (1 + 1/φ)(n − n_p)^{1/φ} = (1 + 1/φ)(1/φ)(n − n_p)^{1/φ−1}`. -/
theorem pil_vP_shift_deriv {φ np nf : ℝ} (hnp : np < nf) :
    HasDerivAt (fun n => (n - np) ^ (1 + 1 / φ)) ((1 + 1 / φ) * (nf - np) ^ (1 / φ)) nf ∧
      HasDerivAt (fun n => (1 + 1 / φ) * (n - np) ^ (1 / φ))
        ((1 + 1 / φ) * (1 / φ * (nf - np) ^ (1 / φ - 1))) nf := by
  have hx : 0 < nf - np := by linarith
  have hs : HasDerivAt (fun n : ℝ => n - np) 1 nf := by simpa using (hasDerivAt_id nf).sub_const np
  constructor
  · have h := hs.rpow_const (p := 1 + 1 / φ) (Or.inl hx.ne')
    refine h.congr_deriv ?_
    ring_nf
  · have h := (hs.rpow_const (p := 1 / φ) (Or.inl hx.ne')).const_mul (1 + 1 / φ)
    refine h.congr_deriv ?_
    ring

/-- The IES at `n_f` of the blend, from its derivatives: with `x = n_f − n_p`,
`D = 1 − μ₁v₀(n_f)`, `μ₂x^{1+1/φ} = D`, `v′ = μ₁d₁ + D(1 + 1/φ)/x` and
`v″ = μ₁d₂ + D(1 + 1/φ)/(φx²)`. -/
noncomputable def pilIES (μ1 d1 d2 D x φ nf : ℝ) : ℝ :=
  (μ1 * d1 + D * (1 + 1 / φ) / x) / (nf * (μ1 * d2 + D * (1 + 1 / φ) / (φ * x ^ 2)))

/-- The derivatives of `μ₂(n − n_p)^{1+1/φ}` at `n_f` with `μ₂ = D/x^{1+1/φ}` are
`D(1 + 1/φ)/x` and `D(1 + 1/φ)/(φx²)`. -/
theorem pil_blend_derivs {φ D x : ℝ} (hx : 0 < x) :
    D / x ^ (1 + 1 / φ) * ((1 + 1 / φ) * x ^ (1 / φ)) = D * (1 + 1 / φ) / x ∧
      D / x ^ (1 + 1 / φ) * ((1 + 1 / φ) * (1 / φ * x ^ (1 / φ - 1))) =
        D * (1 + 1 / φ) / (φ * x ^ 2) := by
  have h1 : x ^ (1 + 1 / φ) = x ^ (1 / φ) * x := by
    rw [add_comm, Real.rpow_add_one hx.ne']
  have h2 : x ^ (1 / φ) = x ^ (1 / φ - 1) * x := by
    rw [← Real.rpow_add_one hx.ne']; ring_nf
  have hp : 0 < x ^ (1 / φ - 1) := Real.rpow_pos_of_pos hx _
  rw [h1, h2]
  constructor
  · field_simp
  · field_simp

/-- **Fragility** (LS pp. 1367-1368, footnotes 16-17): if `μ₁, d₁, d₂ ≥ 0` (the base `v₀` is
increasing and convex), `D = 1 − μ₁v₀(n_f) > 0`, `x = n_f − n_p > 0` and `n_f > 0`, then for
every `η > 0` some `φ > 0` makes the IES of `v^LS` at `n_f` smaller than `η`. -/
theorem pil_fragility {μ1 d1 d2 D x nf : ℝ} (hμ : 0 ≤ μ1) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hD : 0 < D) (hx : 0 < x) (hnf : 0 < nf) {η : ℝ} (hη : 0 < η) :
    ∃ φ > 0, pilIES μ1 d1 d2 D x φ nf < η := by
  set K := x ^ 2 * μ1 * d1 / (nf * D) + x / nf + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨η / K, div_pos hη hK0, ?_⟩
  set φ := η / K with hφ
  have hφ0 : 0 < φ := div_pos hη hK0
  have ha : 0 < 1 + 1 / φ := by positivity
  unfold pilIES
  have hden : 0 < nf * (μ1 * d2 + D * (1 + 1 / φ) / (φ * x ^ 2)) := by positivity
  rw [div_lt_iff₀ hden]
  -- the IES is at most `φ(x²μ₁d₁/(n_f D) + x/n_f) < φK = η`
  have hlow : nf * (D * (1 + 1 / φ) / (φ * x ^ 2)) ≤
      nf * (μ1 * d2 + D * (1 + 1 / φ) / (φ * x ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ hnf.le
    linarith [mul_nonneg hμ hd2]
  have hφK : φ * K = η := by rw [hφ]; field_simp
  have key : μ1 * d1 + D * (1 + 1 / φ) / x <
      η * (nf * (D * (1 + 1 / φ) / (φ * x ^ 2))) := by
    rw [← hφK, hK]
    have e : φ * (x ^ 2 * μ1 * d1 / (nf * D) + x / nf + 1) *
        (nf * (D * (1 + 1 / φ) / (φ * x ^ 2))) =
        (1 + 1 / φ) * (μ1 * d1) + D * (1 + 1 / φ) / x + D * (1 + 1 / φ) * nf / x ^ 2 := by
      field_simp
    rw [e]
    have h1 : μ1 * d1 ≤ (1 + 1 / φ) * (μ1 * d1) := by
      have : 0 ≤ 1 / φ * (μ1 * d1) := by positivity
      linarith
    have h2 : 0 < D * (1 + 1 / φ) * nf / x ^ 2 := by positivity
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hlow hη.le]

/-- **Footnote 16's condition for `v₀ = v^RW`, `γ = 1/2`** at RW's numbers: with
`ε_nε_w = 3/8`, `n_f = 0.385`, `n_p = n_f/2`, `μ₁ = (3/8)/v^RW(n_p)` gives `μ₁v^RW(n_f) < 1`,
leaving room for the Prescott component. -/
theorem pil_fn16_instance :
    3 / 8 / vRW (1 / 2) (1 / 2 * 0.385) * vRW (1 / 2) 0.385 < 1 := by
  have hv : ∀ m : ℝ, m < 1 → vRW (1 / 2) m = m / (1 - m) := fun m hm => (pil_rw_half hm).1
  rw [hv _ (by norm_num), hv _ (by norm_num)]
  norm_num

end LS.AggregateLaborSupply
