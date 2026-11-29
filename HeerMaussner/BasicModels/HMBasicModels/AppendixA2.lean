/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMBasicModels.Growth
import AKMMLaborSupply.BalancedGrowth

/-!
# Appendix A.2: restrictions on technology and preferences

HM, Appendix A.2, pp. 70–74, and §1.5.2, pp. 33, 36.

**Technology.**
* (A.2.1a)–(A.2.1b): with constant returns, `Y = BK·F(1, X)`, `X = (A/B)(L/K)`, so
  `g_Y = b g_K g_F` and `g_X = a g_L/(b g_K)` (`eq_A_2_1`).
* A constant elasticity `f′(X)X/f(X) = κ` on `(0, ∞)` forces `f(X) = f(1)X^κ`
  (`a2_power_of_elasticity`); so `F(BK, AL) = Z(BK)^α(AL)^{1−α}`, which can be rewritten as purely
  labour-augmenting, `ZK^α(ÃL)^{1−α}` with `Ã = AB^{α/(1−α)}` (`a2_labour_augmenting`).
* **Correction.** The book argues that because `f(X₀c^{t+1})/f(X₀c^t)` is constant for every
  `X₀`, the elasticity of `f` must be constant. This does not follow: for any `c > 0`, `c ≠ 1`,
  `f(X) = X^κ(2 + sin(2π ln X/ln c))` has `f(cX) = c^κf(X)` for all `X > 0`, but its elasticity
  is `κ + π/ln c` at `X = 1` and `κ` at `X = c^{1/4}` (`a2_printed_false`). The ratio condition
  only makes the elasticity log-periodic. What does force a power function is that the ratio
  `f(cX)/f(X)` be independent of `X` for **every** `c > 0`: then `f(cX)f(1) = f(c)f(X)`, and
  differentiating at `c = 1` gives a constant elasticity (`a2_elasticity_of_cauchy`).

**Preferences** (from AKMM Chapter 12, Appendix 12.A, whose argument is the same as HM's).
* (A.2.2): if the marginal rate of substitution is homogeneous of degree one in `C`, it is
  `C p(1 − L)` (`eq_A_2_2`).
* (A.2.3)–(A.2.7): if for each leisure level the Euler ratio `u₁(aC, ·)/u₁(C, ·)` does not depend
  on `C`, then `Cu₁₁/u₁ = −η`, `u₁ = C^{−η}v₁` (A.2.6) and `u` is
  `C^{1−η}v₁/(1 − η) + v₂` or `v₁ ln C + v₂` (A.2.7) (`eq_A_2_7`).
* (1.39), "only if": within that class, homogeneity of degree one of the marginal rate of
  substitution forces `η` and `v₂` to be constant (`eq_1_39_only_if`); "if": KPR utility has
  `u₁` homogeneous of degree `−η` and the MRS of degree one in `C` (`eq_1_39_if`).
-/

namespace HM.BasicModels

open Filter Topology

/-- HM, (A.2.1a)–(A.2.1b), p. 70: with constant returns and `B_t, K_t > 0`,
`Y_t = F(B_tK_t, A_tL_t) = B_tK_t F(1, X_t)` with `X_t = (A_t/B_t)(L_t/K_t)`; hence with
`B_{t+1} = bB_t`, `A_{t+1} = aA_t`, the growth factor of output is `g_Y = b g_K g_F`, and
`g_X = a g_L/(b g_K)`. -/
theorem eq_A_2_1 {F : ℝ → ℝ → ℝ} (hF : ∀ l x y : ℝ, 0 < l → F (l * x) (l * y) = l * F x y)
    {a b A B K L K' L' : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B) (hK : 0 < K)
    (hK' : 0 < K') (hL : 0 < L) :
    F (B * K) (A * L) = B * K * F 1 ((A / B) * (L / K)) ∧
      F (b * B * K') (a * A * L') / F (B * K) (A * L) =
        b * (K' / K) * (F 1 ((a * A / (b * B)) * (L' / K')) / F 1 ((A / B) * (L / K))) ∧
      (a * A / (b * B)) * (L' / K') / ((A / B) * (L / K)) = a * (L' / L) / (b * (K' / K)) := by
  have hfac : ∀ B K A L : ℝ, 0 < B → 0 < K → F (B * K) (A * L) = B * K * F 1 (A / B * (L / K)) :=
    fun B K A L hB hK => by
      have := hF (B * K) 1 (A / B * (L / K)) (mul_pos hB hK)
      rw [mul_one] at this
      rw [← this]; congr 1; field_simp
  have h1 := hfac B K A L hB hK
  have h2 := hfac (b * B) K' (a * A) L' (mul_pos hb hB) hK'
  refine ⟨h1, ?_, ?_⟩
  · rw [show b * B * K' = (b * B) * K' by ring, show a * A * L' = (a * A) * L' by ring, h2, h1]
    have : B * K ≠ 0 := (mul_pos hB hK).ne'
    field_simp
  · field_simp

/-- HM, Appendix A.2, p. 71: **a constant elasticity gives a power function.** If `f` is
differentiable on `(0, ∞)` with `f′(X)X = κf(X)`, then `f(X) = f(1)X^κ` for all `X > 0`
(with `κ = 1 − α`: `f(X) = ZX^{1−α}`). -/
theorem a2_power_of_elasticity {f f' : ℝ → ℝ} {κ : ℝ} (hf : ∀ X, 0 < X → HasDerivAt f (f' X) X)
    (hel : ∀ X, 0 < X → f' X * X = κ * f X) : ∀ X, 0 < X → f X = f 1 * X ^ κ := by
  set g : ℝ → ℝ := fun X => f X * X ^ (-κ) with hg
  have hgd : ∀ X, 0 < X → HasDerivAt g 0 X := fun X hX => by
    have h := (hf X hX).mul (Real.hasDerivAt_rpow_const (p := -κ) (Or.inl hX.ne'))
    convert h using 1
    rw [Real.rpow_sub_one hX.ne']
    have := hel X hX
    field_simp
    linear_combination (-(X ^ (-κ))) * this
  have hconst : ∀ X, 0 < X → g X = g 1 := fun X hX =>
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun y hy => (hgd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hgd y hy).deriv]; rfl) hX (Set.mem_Ioi.2 one_pos)
  intro X hX
  have h := hconst X hX
  simp only [hg, Real.one_rpow, mul_one] at h
  have hp : X ^ (-κ) * X ^ κ = 1 := by
    rw [← Real.rpow_add hX, neg_add_cancel, Real.rpow_zero]
  calc f X = f X * X ^ (-κ) * X ^ κ := by rw [mul_assoc, hp, mul_one]
    _ = f 1 * X ^ κ := by rw [h]

/-- HM, Appendix A.2, p. 71, **corrected**: if `f > 0` is differentiable on `(0, ∞)` and the
ratio `f(cX)/f(X)` does not depend on `X` for **every** `c > 0` (equivalently
`f(cX)f(1) = f(c)f(X)`), then the elasticity of `f` is the constant `f′(1)/f(1)`, so `f` is a
power function. -/
theorem a2_elasticity_of_cauchy {f f' : ℝ → ℝ} (hf : ∀ X, 0 < X → HasDerivAt f (f' X) X)
    (h1 : f 1 ≠ 0) (hcauchy : ∀ c X, 0 < c → 0 < X → f (c * X) * f 1 = f c * f X) :
    (∀ X, 0 < X → f' X * X = f' 1 / f 1 * f X) ∧ ∀ X, 0 < X → f X = f 1 * X ^ (f' 1 / f 1) := by
  have hel : ∀ X, 0 < X → f' X * X = f' 1 / f 1 * f X := fun X hX => by
    have hL : HasDerivAt (fun c => f (c * X) * f 1) (f' (1 * X) * X * f 1) 1 :=
      ((hf (1 * X) (by simpa using hX)).comp 1 ((hasDerivAt_id (1 : ℝ)).mul_const X)).mul_const
        (f 1) |>.congr_deriv (by simp)
    have hR : HasDerivAt (fun c => f c * f X) (f' 1 * f X) 1 := (hf 1 one_pos).mul_const _
    have heq : (fun c => f (c * X) * f 1) =ᶠ[𝓝 1] fun c => f c * f X := by
      filter_upwards [lt_mem_nhds one_pos] with c hc using hcauchy c X hc hX
    have := hL.unique (hR.congr_of_eventuallyEq heq)
    rw [one_mul] at this
    field_simp
    linarith
  exact ⟨hel, a2_power_of_elasticity hf hel⟩

/-- HM, Appendix A.2, p. 71: **the book's inference is invalid.** For any `c > 0`, `c ≠ 1`, and
`κ`, the function `f(X) = X^κ(2 + sin(2π ln X/ln c))` satisfies `f(cX) = c^κf(X)` for every
`X > 0` (so `f(X₀c^{t+1})/f(X₀c^t)` is constant for every `X₀`), yet its elasticity
`f′(X)X/f(X)` is `κ + π/ln c` at `X = 1` and `κ` at `X = c^{1/4}`. -/
theorem a2_printed_false {c κ : ℝ} (hc : 0 < c) (hc1 : c ≠ 1) :
    let f : ℝ → ℝ := fun X => X ^ κ * (2 + Real.sin (2 * Real.pi * Real.log X / Real.log c))
    (∀ X, 0 < X → f (c * X) = c ^ κ * f X) ∧
      ∃ d₁ d₂ X₂, 0 < X₂ ∧ HasDerivAt f d₁ 1 ∧ HasDerivAt f d₂ X₂ ∧
        d₁ * 1 / f 1 = κ + Real.pi / Real.log c ∧ d₂ * X₂ / f X₂ = κ ∧
        κ + Real.pi / Real.log c ≠ κ := by
  intro f
  have hlc : Real.log c ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.1 h with h | h | h
    · exact hc.ne' h
    · exact hc1 h
    · linarith
  have hd : ∀ X, 0 < X → HasDerivAt f (κ * X ^ (κ - 1) * (2 + Real.sin (2 * Real.pi *
      Real.log X / Real.log c)) + X ^ κ * (Real.cos (2 * Real.pi * Real.log X / Real.log c) *
      (2 * Real.pi * X⁻¹ / Real.log c))) X := fun X hX => by
    have h1 := Real.hasDerivAt_rpow_const (p := κ) (Or.inl hX.ne')
    have hθ := ((Real.hasDerivAt_log hX.ne').const_mul (2 * Real.pi)).div_const (Real.log c)
    exact h1.mul (hθ.sin.const_add 2)
  set X₂ := Real.exp (Real.log c / 4) with hX₂
  have hX₂0 : 0 < X₂ := Real.exp_pos _
  have hθ₂ : 2 * Real.pi * Real.log X₂ / Real.log c = Real.pi / 2 := by
    rw [hX₂, Real.log_exp]; field_simp; ring
  have hd1 : HasDerivAt f (κ * 2 + 2 * Real.pi / Real.log c) 1 := by simpa using hd 1 one_pos
  refine ⟨fun X hX => ?_, _, _, X₂, hX₂0, hd1, hd X₂ hX₂0, ?_, ?_, ?_⟩
  · simp only [f]
    rw [Real.mul_rpow hc.le hX.le, Real.log_mul hc.ne' hX.ne']
    have : 2 * Real.pi * (Real.log c + Real.log X) / Real.log c =
        2 * Real.pi * Real.log X / Real.log c + 2 * Real.pi := by field_simp; ring
    rw [this, Real.sin_add_two_pi]
    ring
  · simp only [f, Real.log_one, mul_zero, zero_div, Real.sin_zero, Real.one_rpow, add_zero,
      mul_one]
    field_simp
  · simp only [f, hθ₂, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_mul, mul_zero, add_zero]
    rw [Real.rpow_sub_one hX₂0.ne']
    have : X₂ ^ κ ≠ 0 := (Real.rpow_pos_of_pos hX₂0 _).ne'
    field_simp
  · intro h
    have : Real.pi / Real.log c = 0 := by linarith
    rcases div_eq_zero_iff.1 this with h' | h'
    · exact Real.pi_ne_zero h'
    · exact hlc h'

/-- HM, Appendix A.2, p. 71: Cobb–Douglas technical progress is always labour-augmenting:
`Z(BK)^α(AL)^{1−α} = ZK^α(ÃL)^{1−α}` with `Ã = AB^{α/(1−α)}` (all positive, `α ≠ 1`). -/
theorem a2_labour_augmenting {Z A B K L α : ℝ} (hA : 0 < A) (hB : 0 < B) (hK : 0 < K)
    (hL : 0 < L) (hα : α ≠ 1) :
    Z * (B * K) ^ α * (A * L) ^ (1 - α) = Z * K ^ α * (A * B ^ (α / (1 - α)) * L) ^ (1 - α) := by
  have h1α : (1 : ℝ) - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα)
  have hBp : 0 < B ^ (α / (1 - α)) := Real.rpow_pos_of_pos hB _
  rw [Real.mul_rpow hB.le hK.le, Real.mul_rpow hA.le hL.le,
    Real.mul_rpow (mul_pos hA hBp).le hL.le, Real.mul_rpow hA.le hBp.le, ← Real.rpow_mul hB.le,
    div_mul_cancel₀ α h1α]
  ring

/-- HM, (A.2.2), p. 72: if the marginal rate of substitution `m(C) = u₂/u₁` is homogeneous of
degree one in consumption (`m(gC) = g m(C)` for `g > 0`, as required along a balanced path), then
`m(C) = C p` with `p = m(1)`, i.e. `u₂/u₁ = C p(1 − L)`. -/
theorem eq_A_2_2 {m : ℝ → ℝ} (hm : ∀ g C, 0 < g → 0 < C → m (g * C) = g * m C) :
    ∀ C, 0 < C → m C = C * m 1 := fun C hC => by
  simpa using hm C 1 hC one_pos

/-- HM, (A.2.3)–(A.2.7), pp. 72–73 (from AKMM, (12.A.1)–(12.A.2)): fix a leisure level and let
`u = u(·, 1 − L)` have `u₁ > 0` and `u₁₁` on `(0, ∞)`. If the Euler ratio is the same at every
consumption level on every balanced path (for every growth factor `1 + γ > 0` there is `M` with
`u₁((1 + γ)C) = Mu₁(C)`), then for some `η`: `Cu₁₁/u₁ = −η` (A.2.3), `u₁ = u₁(1)C^{−η}`
(A.2.6), and (A.2.7) `u = u₁(1)C^{1−η}/(1 − η) + v₂` (`η ≠ 1`) or `u₁(1) ln C + u(1)`
(`η = 1`). -/
theorem eq_A_2_7 {u u1 u11 : ℝ → ℝ} (hu : ∀ c, 0 < c → HasDerivAt u (u1 c) c)
    (hu1 : ∀ c, 0 < c → HasDerivAt u1 (u11 c) c) (hpos : ∀ c, 0 < c → 0 < u1 c)
    (hbgp : ∀ γ, -1 < γ → ∃ M, ∀ c, 0 < c → u1 ((1 + γ) * c) = M * u1 c) :
    ∃ η, (∀ c, 0 < c → c * u11 c / u1 c = -η) ∧ (∀ c, 0 < c → u1 c = u1 1 * c ^ (-η)) ∧
      (η = 1 → ∀ c, 0 < c → u c = u1 1 * Real.log c + u 1) ∧
      (η ≠ 1 → ∃ v₂, ∀ c, 0 < c → u c = u1 1 * c ^ (1 - η) / (1 - η) + v₂) :=
  AKMM.LaborSupply.eq_12_A_2 hu hu1 hpos hbgp

/-- HM, (1.39) and (A.2.7), pp. 36, 73–74, **"only if"** (from AKMM `eq_12_37_only_if`): within
the class `u = v₁(ℓ)C^{1−η(ℓ)}/(1 − η(ℓ)) + v₂(ℓ)` (leisure `ℓ ∈ (0, 1)`, `v₁ > 0`,
`η(ℓ) ≠ 1`, all differentiable), if the marginal rate of substitution is homogeneous of degree
one in `C` at every leisure level, then `η` and `v₂` are constant: `u` is
`C^{1−η}v₁(ℓ)/(1 − η)` up to an additive constant, the form (1.39). -/
theorem eq_1_39_only_if {a s b a' s' b' : ℝ → ℝ} {Ul : ℝ → ℝ → ℝ}
    (ha : ∀ l ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt a (a' l) l)
    (hs : ∀ l ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt s (s' l) l)
    (hb : ∀ l ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt b (b' l) l)
    (hapos : ∀ l ∈ Set.Ioo (0 : ℝ) 1, 0 < a l) (hs1 : ∀ l ∈ Set.Ioo (0 : ℝ) 1, s l ≠ 1)
    (hUl : ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ C, 0 < C →
      HasDerivAt (fun x => a x * C ^ (1 - s x) / (1 - s x) + b x) (Ul l C) l)
    (hhom : ∀ l ∈ Set.Ioo (0 : ℝ) 1, ∀ g, 0 < g → ∀ C, 0 < C →
      Ul l (g * C) * (a l * C ^ (-s l)) = g * Ul l C * (a l * (g * C) ^ (-s l))) :
    ∃ η v₂, ∀ l ∈ Set.Ioo (0 : ℝ) 1, s l = η ∧ b l = v₂ :=
  AKMM.LaborSupply.eq_12_37_only_if ha hs hb hapos hs1 hUl hhom

/-- HM, (1.39), p. 36, **"if"** (from AKMM `kpr_homog`): for `u = C^{1−η}v(ℓ)/(1 − η)`
(`η ≠ 1`) or `ln C + v(ℓ)`, scaling consumption by `g > 0` multiplies `u₁` by `g^{−η}` (so the
Euler ratio is constant along a balanced path) and the marginal rate of substitution `u₂/u₁` by
`g` (so it grows with the wage at constant hours). -/
theorem eq_1_39_if {η g C l : ℝ} {v v' : ℝ → ℝ} (hg : 0 < g) (hC : 0 < C)
    (hU : AKMM.LaborSupply.kprUC η v C l ≠ 0) :
    AKMM.LaborSupply.kprUC η v (g * C) l = g ^ (-η) * AKMM.LaborSupply.kprUC η v C l ∧
      AKMM.LaborSupply.kprUl η v' (g * C) l / AKMM.LaborSupply.kprUC η v (g * C) l =
        g * (AKMM.LaborSupply.kprUl η v' C l / AKMM.LaborSupply.kprUC η v C l) := by
  obtain ⟨h1, h2⟩ := AKMM.LaborSupply.kpr_homog (σ := η) (v := v) (v' := v') (l := l) hg hC
  refine ⟨h1, ?_⟩
  rw [h1, h2]
  have hp : g ^ (-η) ≠ 0 := (Real.rpow_pos_of_pos hg _).ne'
  have he : g ^ (1 - η) = g * g ^ (-η) := by
    rw [sub_eq_add_neg, Real.rpow_add hg, Real.rpow_one]
  rw [he]
  field_simp

end HM.BasicModels
